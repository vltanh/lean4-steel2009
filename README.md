# The derived model theorem

[![Lean Action CI](../../actions/workflows/lean_action_ci.yml/badge.svg)](../../actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of J. R. Steel, *The derived model theorem* (Logic Colloquium '06, Lecture
Notes in Logic 32, 2009, pp. 280 to 327, [doi](https://doi.org/10.1017/CBO9780511605321.014)). Let `λ`
be a limit of Woodin cardinals, and let `G` be generic for the collapse `Col(ω, <λ)`. Woodin's theorem
says that the derived model `L(ℝ*, Hom*)` satisfies `AD⁺`. Here `ℝ*` is the set of the reals of the
models `V[G↾α]`, `α < λ`, and `Hom*` is the set of the sets `p[T] ∩ ℝ*`, for the trees `T` in these models
that are `λ`-absolutely complemented there. The theorem is one of the main links between large cardinals
and determinacy.

The theorems, propositions, lemmas and corollaries of the paper are proved, and so are the theorems of
other authors that its proofs use. No result is assumed. Where the printed statement is false, the
corrected statement is proved. Lemma 8.3 has an additional hypothesis, which is not needed under `AD⁺`,
and Theorem 9.2 has `AD⁺` as its base theory. Theorem 7.2, the converse of the derived model theorem, is
quoted in the paper without a proof. It is proved here for countable models of `AD⁺`, except in one case:
all sets of reals are Suslin and `Θ` is regular in `L(P(ℝ))`. Steel and Trang describe this case as open;
other authors state the theorem for it without a proof.

## Status

| Section | Content | Status |
| --- | --- | --- |
| 2 | Homogeneous trees, universally Baire sets | proved; 2.6, 2.10, 2.19 and 2.20 with a missing hypothesis |
| 3 | Projections, the class `Hom_{<λ}` | proved |
| 4 | Weakly homogeneous sets from Woodin and strong cardinals | proved; the sketch in Remark 4.2 is not formalized |
| 5 | Tree production, scales in `Hom_{<λ}` | proved; 5.5(2) without its second description |
| 6 | Generic absoluteness | proved; the facts about mice are not formalized |
| 7 | The derived model theorem | proved; 7.5 with missing hypotheses, 7.2 with one case left out |
| 8 | The scale property of `Σ²₁`, homogeneity under `AD` | proved; 8.2 for a set as a parameter in a corrected form, 8.3 with a bound for the witnesses, which is not needed under `AD⁺` |
| 9 | `AD_ℝ` in derived models | proved; 9.2 with `AD⁺` as the base theory |

## Main results

The theorems in bold are in the [Challenge](palomar/DerivedModel/Challenge.lean), which states them with
all definitions and without reference to the rest of the project.

| Paper | Lean | Statement |
| --- | --- | --- |
| **7.1** (Woodin) | [`theorem7_1`](DerivedModel/Section7/Theorem7_1.lean#L51) | If `λ` is a limit of Woodin cardinals, then `L(ℝ*, Hom*)` satisfies `AD⁺`, and `Hom*` is the set of its Suslin and co-Suslin sets of reals |
| **9.3** (Woodin) | [`theorem9_3`](DerivedModel/Section9/Theorem9_3.lean#L168) | If `λ` is also a limit of `<λ`-strong cardinals, then all sets of reals of the derived model are in `Hom*`, and it satisfies `AD_ℝ` |
| **5.3** (Steel) | [`theorem5_3`](DerivedModel/Section5/Theorem5_3.lean#L183) | If `λ` is a limit of Woodin cardinals, then every set in `Hom_{<λ}` has a scale in `Hom_{<λ}` |
| 5.2 (Woodin) | [`theorem5_2`](DerivedModel/Section5/TreeProduction.lean#L146) | The tree production lemma |
| 7.2 (Woodin) | [`theorem7_2`](DerivedModel/Section7/Theorem7_2.lean#L181) | The Suslin and co-Suslin sets of a model of `AD⁺` form the set `Hom*` of a derived model, unless all sets of reals are Suslin and `Θ` is regular in `L(P(ℝ))` |
| 7.4, 7.6 (Woodin) | [`lemma7_4`](DerivedModel/Section7/Lemma7_4.lean#L29), [`lemma7_6`](DerivedModel/Section7/Lemma7_6.lean#L65) | Reflection to `Hom_{<λ}`, by a stationary tower ultrapower whose reals are `ℝ*` |
| 8.1, 8.4 (Woodin) | [`theorem8_1`](DerivedModel/Section8/Theorem8_1.lean#L71), [`remark8_4`](DerivedModel/Section8/Remark8_4.lean#L76) | Under `AD⁺`, the scale property and the basis theorem for `Σ²₁`, and the reflection of `Σ₁` statements of `L(P(ℝ))` to some `L_α(P_β(ℝ))` with `α, β < Θ` |
| 8.5 (Martin) | [`theorem8_5`](DerivedModel/Section8/Measures.lean#L73) | Under `AD` and `DC_ℝ`, the Suslin and co-Suslin sets are the homogeneously Suslin sets |

The setting is a countable model `V` of ZFC, which need not be well-founded, so that generic filters
exist. A first-order sentence that holds in all countable models of ZFC is a theorem of ZFC, and by the
forcing theorem the statements about all generic extensions are such sentences about `V`. The Challenge
defines `V[G]`, `ℝ*` and `Hom*` by their properties, and its first theorems say that these determine them.
The report compares its statements with the printed ones.

## What the audit found

| Finding | Item |
| --- | --- |
| Lemma 8.2 is false for a set `A` as a parameter. Goldberg and Hathaway showed this, with the set of the reals outside HOD ([arXiv 2505.01393](https://arxiv.org/abs/2505.01393), Remark 6.2). Their counterexample is checked in Lean ([`not_scaleProperty_coOD`](DerivedModel/Section8/Lemma8_2Counterexample.lean#L427)), and so is one with a countable set ([`not_scaleProperty_countable`](DerivedModel/Section8/Lemma8_2Counterexample.lean#L462)) | E28 |
| Theorem 9.3 uses that lemma. The theorem holds, by a form of the lemma relative to a homogeneity system | E36 |
| The two descriptions of the ultrapower in Lemma 5.5(2) are not equivalent. The paper uses only the correct one | E18 |
| With Definition 2.11 as printed, Proposition 2.13 and Theorems 4.1 and 4.4 fail for a trivial tree. The condition of 2.13 is the notion that the paper uses | E4 |
| The proof of Lemma 8.7 does not give clause (b). The lemma holds for another function | E32 |
| The sketch of a second proof in Remark 4.2 has a gap, which Schlutzenberg and Steel report ([arXiv 2406.02727](https://arxiv.org/abs/2406.02727), Remark 1.4) | E11 |
| Remark 2.6, Proposition 2.10, Lemma 2.19, Theorem 2.20 and Lemma 7.5 need a hypothesis that is not stated | E2, E3, E6, E23 |

The main theorems hold as printed. The full list, with counterexamples and corrections, is in the
[report](docs/DerivedModel/REPORT.md), Sections 3 to 5. The proofs follow the paper's arguments, except
where a step fails or has no meaning in the formal setting: Section 7 of the report lists each departure
with its reason.

## Trust

- The library builds without `sorry`, and every declaration depends only on the axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The script [`scripts/Audit.lean`](scripts/Audit.lean) checks this and fails otherwise.
- Comparator, with Lean's kernel and the independent kernel NanoDa, checks that the
  [Solution](palomar/DerivedModel/Solution.lean) proves the statements of the Challenge.
- [`scripts/route_check.py`](scripts/route_check.py) compares the results that each formal proof uses with those that the paper's
  proof cites. Each difference is recorded with its reason in
  [`docs/DerivedModel/route_differences.tsv`](docs/DerivedModel/route_differences.tsv).
- AI agents wrote the statements and the proofs. Other agents reviewed the statements, the proofs and the
  findings against the published pages. No person has reviewed them.

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DerivedModel/comparator.json
```

The toolchain is in [`lean-toolchain`](lean-toolchain). The project requires Mathlib and
[SetModel](https://github.com/formal-set-theory/lean4-set-model), a library of set theory in models of ZF and ZFC:
forcing, Woodin cardinals, the stationary tower, universally Baire sets and determinacy. Both are pinned.
Comparator needs `bubblewrap`.

## Layout

| Path | Content |
| --- | --- |
| [`DerivedModel/Basic`](DerivedModel/Basic) | general theory that does not depend on the paper: finite sequences, `Σ₁` relations, the hereditarily countable sets, hulls, forcing extensions |
| [`DerivedModel/Sharp`](DerivedModel/Sharp) | the theory of the sharps for sets of reals: indiscernibles, uniqueness, existence, the relation to the Wadge order |
| [`DerivedModel/Section2`](DerivedModel/Section2) to [`DerivedModel/Section9`](DerivedModel/Section9) | the paper, by section |
| [`DerivedModel/MainResults.lean`](DerivedModel/MainResults.lean) | the main theorems in the form of the Challenge |
| [`palomar/DerivedModel`](palomar/DerivedModel) | the files for the [Palomar registry](https://palomar-registry.org): Challenge, Solution, Comparator configuration, metadata |
| [`docs/DerivedModel`](docs/DerivedModel) | the report, the credits, and the tables of the route check |
| [`scripts`](scripts) | the audit, the generator of the Challenge, and the checks of the documents |

## Related work

- **Other proofs.** Steel (2007) proves Theorem 7.1 without the stationary tower. Neeman's chapter in the
  *Handbook of Set Theory* (2010) proves determinacy in `L(ℝ)`. Larson, Sargsyan and Wilson (2025) prove a
  form of Theorem 9.3 for a larger derived model.
- **Corrections.** Goldberg and Hathaway on Lemma 8.2, and Schlutzenberg and Steel on Remark 4.2, as above.
- **Formalizations.** No other formalization of the derived model theorem was found. Manthe formalizes
  Borel determinacy in Lean 4.

The [report](docs/DerivedModel/REPORT.md) has the history of the theorem, the later work with links, and
open directions, in Sections 10 and 11.

## Credits

- The-Anh Vu-Le asked for the formalization and maintains it.
- Claude Opus 5.6, in Claude Code, wrote the Lean code and the documents, by the procedure of the skill
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper).
- [CREDITS.md](docs/DerivedModel/CREDITS.md) says how the work was done, with dates and figures.

The licence is Apache-2.0 ([LICENSE](LICENSE)).
