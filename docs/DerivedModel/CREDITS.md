# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main
  session and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version
  4.8.3, commit `0d03686`.
- Review: no person has reviewed the statements or the proofs. Sub-agents other than the writers (Claude
  Opus 5.6) checked the statements, the proofs, the findings and the account of the literature.

## First formalization (2026-12-26)

How it was made:

- The main session read the paper, chose the setting (models of ZF and ZFC over the library
  [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model)), and wrote the definitions, the
  statements, the table of the paper's routes and the Challenge.
- Two sub-agents compared the statements with the printed pages before the proofs were written. Their
  reports led to corrected statements, among them those of Lemma 2.19, Theorem 2.20 and Lemma 7.5.
- Sub-agents wrote the proofs, each for a group of results of the paper, and proved the theorems of
  other authors that the paper cites. The main session assigned the work, read the results, compared
  every statement with the reviewed version, and checked the axioms.
- Other sub-agents compared the finished proofs with the printed ones, and the proofs of cited theorems
  with their sources. Proofs that left the paper's argument without need were written again along the
  printed argument. This concerned, among others, Lemma 5.1, Theorem 5.2, Theorem 5.3, Lemma 7.4,
  Theorem 8.5, Theorem 9.3 and the existence of sharps in footnote 15.
- One sub-agent proved that Lemma 8.2 fails for a set as a parameter. The search of the literature
  then showed that Goldberg and Hathaway had published a counterexample, which is also proved here.
- One sub-agent checked all findings about the paper against the printed pages. It rejected or corrected
  several entries, and the docstrings and two proofs that rested on them were changed.
- One sub-agent searched the literature and wrote that part of the report. Another one checked it.
- One sub-agent then sorted the general files into layers, renamed declarations, merged lemmas that were
  proved twice, and removed hypotheses that no proof uses. The main session compared the statements
  before and after each round.
- Two sub-agents that had written nothing checked the report, the README, the metadata and the Challenge
  against the paper and the code. Their corrections are in the documents.
- The main session ran the build, the audit, the route check and Comparator on the final commits.

Figures, from the request (26 December 2026, 11:47 PST) to the commit that completes the report (17:01
PST), taken from the session transcripts:

- elapsed time: 5.2 hours;
- sub-agents: 40, at most 20 at the same time, with 41.0 hours of working time in total;
- work of the sub-agents: 9,601 tool calls; tokens: 15.8 million output, 74.8 million input, 1,245
  million cache reads;
- work of the main session: 836 tool calls; tokens: 0.85 million output, 4.05 million input, 132 million
  cache reads;
- model calls: 6,758, all to `claude-opus-5-6`.

The figures leave out the publication and Palomar's preflight, which came after the report.
