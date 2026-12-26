#!/usr/bin/env python3
"""Regenerate the lists that `scripts/Audit.lean` and `scripts/ChallengeDefs.lean` hold.

* The `import all` lines: every module of the library and of the package SetModel, and for the audit
  also the Solution, never the Challenge.
* `paperResults` of the audit: every declaration of the library whose docstring names a claim of the
  paper by its label in backticks and parentheses, such as (`thm:5.3`), in the order of
  `docs/DerivedModel/paper_routes.tsv`.

Run from the root of the project. With `--check`, write nothing and fail if a list is not current.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LABEL = re.compile(r"\(`((?:thm|lem|prop|cor|rem|fn|text|claim):[^`\s]+)`\)")
KINDS = {"thm": "Theorem ", "lem": "Lemma ", "prop": "Proposition ", "cor": "Corollary ",
         "rem": "Remark ", "fn": "Footnote ", "text": "", "claim": "Claim "}
DECL = re.compile(r"\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected|public)\s+)*"
                  r"(?:theorem|lemma|def|structure)\s+(\S+)")


def modules(base: Path, root: str) -> list[str]:
    files = (base / root).rglob("*.lean")
    return sorted(str(f.relative_to(base).with_suffix("")).replace("/", ".") for f in files)


def import_block(solution: bool) -> list[str]:
    mods = modules(ROOT, "DerivedModel")
    if solution:
        mods = sorted(mods + ["DerivedModel.Solution"])
    mods += modules(ROOT / ".lake/packages/SetModel", "SetModel")
    return [f"import all {m}" for m in mods]


def replace_imports(text: str, block: list[str]) -> str:
    lines = text.split("\n")
    where = [i for i, line in enumerate(lines) if line.startswith("import all ")]
    first = where[0]
    keep = [line for line in lines if not line.startswith("import all ")]
    return "\n".join(keep[:first] + block + keep[first:])


def claims() -> dict[str, list[str]]:
    """The declarations of each label."""
    found: dict[str, list[str]] = {}
    for path in sorted((ROOT / "DerivedModel").rglob("*.lean")):
        text = path.read_text()
        for m in re.finditer(r"/--(.*?)-/", text, re.S):
            labels = LABEL.findall(m.group(1))
            if not labels:
                continue
            decl = DECL.match(text, m.end())
            if not decl:
                sys.exit(f"{path}: no declaration after the docstring of {labels}")
            stack: list[str] = []
            for line in text[: m.start()].split("\n"):
                if s := re.match(r"(?:namespace|section)\b\s*(\S*)", line):
                    stack.append(s.group(1) if line.startswith("namespace") else "")
                elif re.match(r"end\b", line) and stack:
                    stack.pop()
            name = ".".join([s for s in stack if s] + [decl.group(1)])
            if decl.group(1).startswith("_root_."):
                name = decl.group(1).removeprefix("_root_.")
            for label in labels:
                found.setdefault(label, []).append(name)
    return found


def result_list() -> str:
    found = claims()
    order: list[str] = []
    for line in (ROOT / "docs/DerivedModel/paper_routes.tsv").read_text().split("\n"):
        cells = line.split("\t")
        if line and not line.startswith("#") and cells[0] in found and cells[0] not in order:
            order.append(cells[0])
    order += sorted(set(found) - set(order))
    rows = []
    for label in order:
        kind, rest = label.split(":", 1)
        shown = KINDS[kind] + (rest.replace("-", " ") if kind in ("text", "claim") else rest)
        for i, name in enumerate(found[label]):
            tag = shown if i == 0 else f"{shown} ({i + 1})"
            rows.append(f'("{tag}", ``{name})')
    return "  [" + ",\n   ".join(rows) + "]"


def main() -> None:
    check = "--check" in sys.argv[1:]
    stale = []
    for name, solution in (("Audit.lean", True), ("ChallengeDefs.lean", False)):
        path = ROOT / "scripts" / name
        text = path.read_text()
        new = replace_imports(text, import_block(solution))
        if solution:
            head = "meta def paperResults : List (String × Name) :=\n"
            i = new.index(head) + len(head)
            j = new.index("]\n", i) + 1
            new = new[:i] + result_list() + new[j:]
        if new != text:
            stale.append(name)
            if not check:
                path.write_text(new)
    if check and stale:
        sys.exit("not current: " + ", ".join(stale) + " (run scripts/sync_audit.py)")
    print("current" if not stale else "updated: " + ", ".join(stale))


if __name__ == "__main__":
    main()
