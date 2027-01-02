# Audit of the paper and the formalization

Paper: J. R. Steel, *The derived model theorem*, in Logic Colloquium '06, Lecture Notes in Logic 32,
Cambridge University Press, 2009, pp. 280 to 327, [doi 10.1017/CBO9780511605321.014](https://doi.org/10.1017/CBO9780511605321.014).
The audit was made against the published version. No TeX source is public, and page numbers take the
place of source lines. Section, result and page numbers are those of the published version.

Status of the formalization:

- *Proved.* The theorems, propositions, lemmas and corollaries of Sections 2 to 9, and the claims in
  remarks, footnotes and running text, except those that Section 9 lists. Lemma 8.3 and Theorem 9.2 have
  a condition that the paper does not state (Section 4). Theorem 7.2, which the paper quotes without a
  proof, is proved except when all sets of reals of the model are Suslin and `Θ` is regular in its
  `L(P(ℝ))`.
- *Prior work.* The theorems of other authors that the proofs use are proved in this library or in the
  library SetModel (Section 2). No theorem has an unproved result as a hypothesis.
- *Corrections.* Some printed statements are false or leave a condition open. The corrected statements
  are proved (Sections 3, 4 and 6). The main theorems, 7.1, 9.3 and 5.3, hold as printed.
- *Proofs.* They follow the printed arguments, except at the steps that Section 7 lists.
- *Checks.* The library builds without `sorry`. The script [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The route check compares
  the results that each proof uses with those that the paper's proof cites (Section 8). Comparator
  accepts the Solution for the Challenge, with Lean's kernel and with NanoDa.
- *Review.* AI agents other than the writers compared the statements, the proofs and the findings with
  the published pages. No person has reviewed them.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | *In statements.* 5.5(2): the second description of the ultrapower is wrong (E18)<br>8.2 is false for general `A`, as Goldberg and Hathaway show; it holds for `A = ∅` and relative to a homogeneity system (E28)<br>With Definition 2.11 as printed, 2.13, 4.1 and 4.4 fail for a trivial tree; the condition of 2.13 is the right notion (E4)<br>*In steps of proofs, each with a repair.* 2.5: the tree is not closed under restrictions (E1)<br>2.19: the relation `R` can be ill-founded (E7)<br>Start of Section 3 and 5.3: Theorem 3.1 speaks of the complement (E8)<br>4.4: `κ` has to reflect `T` too (E13)<br>4.5: `S` is a proper class (E14)<br>5.1: `π` is not an isomorphism (E16)<br>5.2: the wrong condition is named (E17)<br>7.7: the chain starts too low (E24)<br>7.6: the hull is not a model of ZFC (E25)<br>7.4, Case 2: language and complexity of the sharps (E26)<br>7.4, Claim 1: `C` and `D` are exchanged (E27)<br>8.7: the constructed `F` does not satisfy (b), and the condition on `f` in (c) is too weak (E32)<br>8.2: the good function belongs to `φ`, not to `¬φ` (E34)<br>9.3: the collapse goes up to `j(λ)` (E37) |
| Gaps | 2.12: disjoint sets of measure one (E5)<br>3.6: base case (E9)<br>3.7: amount of determinacy (E10)<br>4.2: the sketch by the extender algebra, a gap reported by Schlutzenberg and Steel (E11)<br>4.3: uncountable `Y` (E12)<br>4.6: closure of `M` (E15)<br>5.6(2): needs 3.7 (E19)<br>5.3: size of `γ` (E20)<br>Footnote 7: not a special case of its sentence (E21)<br>7.1: theorems about models of AD are applied in `V` (E22)<br>8.3: one bound for the witnesses (E29)<br>8.6: well-foundedness of the ultrapower (E31)<br>8.8: one bound for all measures (E33)<br>9.3: the relativization to `A` (E36) |
| Missing hypotheses | 2.6: a measurable cardinal that is at least `κ` (E2)<br>2.10: the measurable cardinal is at least `κ` (E3)<br>2.19 and 2.20: `θ ≥ κ` (E6)<br>7.5: closure under pairs, and smaller conditions (E23)<br>8.4: `OD` is meant in `L(P(ℝ))` (E30)<br>9.2: no base theory is named (E35)<br>7.2, quoted without a proof: the case that all sets of reals are Suslin and `Θ` is regular in `L(P(ℝ))` is not covered (Section 4) |
| Redundant hypotheses | 4.5: `M` closed under `ω`-sequences<br>4.2: `U ∈ X`<br>5.1: a clause of the definition of generic correctness, and a clause of the relation `A` in the proof<br>5.5: `δ` is Woodin<br>5.6(1) for weak systems: the condition on the system<br>6.2, for a Cohen real: `λ` is a limit of Woodin cardinals<br>7.4, Claim 4: `δ` is a successor Woodin cardinal<br>8.8: the condition on `Y` |
| Use of cited results | Theorem 3.1 (Martin, Steel) is used for a set where it speaks of the complement (E8)<br>The theorems of footnotes 10 and 11 are about models of AD and are used in `V` (E22) |

## 2. Results from prior work and how the paper uses them

The paper cites theorems of other authors in its numbered statements, in footnotes and in the running text. No such theorem is assumed. The ones with a statement in the paper are proved in the section of the library where the paper has them, and the general theory is in the library SetModel, at the commit that [`lake-manifest.json`](../../lake-manifest.json) fixes. References in square brackets are those of the paper.

### Proved in this library

| Result | Where the paper uses it | Source | Theorem in Lean | Argument |
| --- | --- | --- | --- | --- |
| Theorem 2.7: homogeneous games are determined (p. 283) | Projective determinacy after Corollary 3.4, Theorem 3.7, Theorem 7.1 | Martin [4] | [`theorem2_7`](../../DerivedModel/Section2/Proposition2_5.lean#L183) | Martin's: the auxiliary closed game for the tree of Proposition 2.5; the measures integrate the strategy of the opponent ([`IsHomogFor.isDet`](../../DerivedModel/Section2/Proposition2_5Games.lean#L78)) |
| Lemma 2.19 and Theorem 2.20: the Martin-Solovay tree (p. 287) | Corollary 2.21, Sections 3, 5 and 7 | Martin, Solovay [5]; the paper has a proof | [`lemma2_19`](../../DerivedModel/Section2/MartinSolovay.lean#L124), [`theorem2_20`](../../DerivedModel/Section2/MartinSolovay.lean#L196) | The paper's, with the repairs E6 and E7 |
| Provably `Δ¹₂` sets are universally Baire (p. 286) | An example, not used later | Solovay | [`provablyDelta12_isUBk`](../../DerivedModel/Section2/ProvablyDelta.lean#L167) | Shoenfield trees for the two `Σ¹₂` definitions |
| Universally Baire sets are Lebesgue measurable and have the property of Baire (p. 286) | Remark 6.4 | Feng, Magidor, Woodin [1] | [`regularity_of_isUBk`](../../DerivedModel/Section2/Regularity.lean#L40) | Random and Cohen forcing |
| Theorem 3.1: `ms(μ̄, θ)` is homogeneous (p. 288) | Remark 3.2, Corollary 3.3, Theorems 3.6, 5.3 and 9.3, the equality `Hom_{<λ} = UB_λ` | Martin, Steel [6] | [`theorem3_1`](../../DerivedModel/Section3/Theorem3_1.lean#L95), [`theorem3_1_proj`](../../DerivedModel/Section3/Theorem3_1.lean#L68) | The construction of [6] in the form of Neeman's chapter [9], Exercise 5.28, for a whole family of systems at once ([`exists_homSys_family`](../../DerivedModel/Section3/MartinSteelFamilies.lean#L451)) |
| The construction of Theorem 3.1 is continuous in `μ̄` (p. 288) | Remark 3.2. The paper uses the construction, beyond the statement of 3.1 | Martin, Steel [6] | [`remark3_2_continuous`](../../DerivedModel/Section3/Theorem3_1.lean#L47) | The same construction: the measure at `s` depends on the measures at the restrictions of `s` only |
| The Wadge order is well-founded (p. 289) | Theorem 3.7 | Martin | [`IsLimWoodin.exists_wadge`](../../DerivedModel/Section3/ClosureWadge.lean#L288) | Martin's proof for one descending sequence of sets in `Hom_κ`, with the determinacy that is available there (E10) |
| The scale of the leftmost branches (p. 301) | Theorem 5.3 | Standard | [`isScale_leftmost`](../../DerivedModel/Section5/LeftmostScale.lean#L150) | Direct |
| `j(ν) = ν ∩ M` for normal ultrafilters (p. 298) | The model for Lemma 5.5 | Standard | [`normal_ultrafilters`](../../DerivedModel/Section5/NormalUltrafilters.lean#L298) | Direct |
| Sets that are Suslin in a larger model of AD give AD⁺ (p. 305) | Remark after Theorem 7.1 | Stated without a source | [`adPlus_of_suslin`](../../DerivedModel/Section7/Reflection.lean#L225) | Uniformization gives dependent choice, the third periodicity theorem of Moschovakis and a cone measure give Ordinal Determinacy, and the trees give `∞`-Borel codes |
| Footnote 7: a model whose sets of reals are in `Hom_{<λ}` satisfies AD⁺ (p. 305) | Remark after Theorem 7.1 | Stated without a source | [`footnote7`](../../DerivedModel/Section7/Footnote7.lean#L47) | From the derived model, see E21 |
| Footnote 10: `∞`-Borel codes are local (p. 306) | Theorem 7.1 | Woodin | `AD.exists_local_code` | P. B. Larson, *Extensions of the Axiom of Determinacy*, Section 8.2 and Theorem 8.17 |
| Footnote 11: games on ordinals with a Suslin and co-Suslin payoff are determined, and Suslin sets are `∞`-Borel (p. 307) | Theorem 7.1 | Moschovakis [8], Woodin; folklore, see [2] | `AD.not_ctrOD`, `AD.not_ctrBo` | From `AD.isDet_of_scs` and `IsSuslin.exists_code` of SetModel |
| Footnote 15: `C^♯` exists if some set of reals is not in `L(C, ℝ)` (p. 313) | Lemma 7.4, Claim 1 | Steel, Van Wesep [12]; Kechris, Woodin | [`exists_isSharp_of_not_inL`](../../DerivedModel/Sharp/Existence.lean#L357) | The sketch of the footnote: a normal ultrafilter on a partition cardinal above `Θ` of `L(C, ℝ)` (`exists_isNU`), its completeness for families indexed by reals, Rowbottom's theorem, and the remarkable character of the indiscernibles |
| Theorem 7.2: converse of the derived model theorem (p. 305) | No proof uses it | Woodin; the paper has no proof | [`theorem7_2`](../../DerivedModel/Section7/Theorem7_2.lean#L181), [`theorem7_2_extension`](../../DerivedModel/Section7/Theorem7_2.lean#L110), [`theorem7_2_extension_singular`](../../DerivedModel/Section7/Theorem7_2Singular.lean#L99), [`theorem7_2_lambda`](../../DerivedModel/Section7/Theorem7_2.lean#L201) | See below |
| Theorem 8.1: `Σ²₁` under AD⁺ (p. 314) | No proof uses it; Lemma 8.2 takes its place | Woodin; the paper has no proof | [`theorem8_1`](../../DerivedModel/Section8/Theorem8_1.lean#L71) | Lemma 8.2 with the reflection hypothesis [`scsReflection_of_adPlus`](../../DerivedModel/Section8/Theorem8_1.lean#L64). That one follows from the argument of the reflection theorem of SetModel and from the comparison of models in T. M. Wilson's thesis (Theorems 3.6.5 and 3.7.1), with types over a tree in place of the envelope |
| Remark 8.4: `Σ₁` reflection in `L(P(ℝ))` (p. 316) | No proof uses it, as the paper says | Woodin; the paper has no proof | [`remark8_4`](../../DerivedModel/Section8/Remark8_4.lean#L76), [`remark8_4_od`](../../DerivedModel/Section8/Remark8_4.lean#L101) | See below |
| Theorem 8.5: homogeneous trees and Suslin, co-Suslin sets (p. 316) | Lemma 8.2, Theorem 9.1 | Martin [7] | [`theorem8_5`](../../DerivedModel/Section8/Measures.lean#L73) | From left to right the Martin-Solovay tree, as the paper says ([`IsHomogFor.scs`](../../DerivedModel/Section8/MeasuresSuslin.lean#L157)). From right to left the proof of Martin and Steel [7], Theorem 1.1, in the authors' preprint of December 2, 2002 ([`exists_isHomogFor_of_scs`](../../DerivedModel/Section8/Theorem8_5Tree.lean#L360)), with repairs, see below |
| Theorem 8.6: measures on ordinals are ordinal definable (p. 317) | Lemma 8.7 | Kunen; the paper has a proof | [`theorem8_6`](../../DerivedModel/Section8/Measures.lean#L92) | The paper's, with the repair E31 |
| Footnotes 18 and 19, Lemma 8.7: the measures from a strong partition cardinal (pp. 317 to 319) | Lemmas 8.7 and 8.8 | Martin; the paper has a proof | [`footnote19`](../../DerivedModel/Section8/PartitionFlip.lean#L191), [`lemma8_7_bounded`](../../DerivedModel/Section8/Measures.lean#L107), [`lemma8_7`](../../DerivedModel/Section8/Measures.lean#L141) | The paper's, with the repairs E32 |
| Theorem 9.1: `AD_ℝ` from Suslin sets (p. 324) | Theorem 9.3, the equivalence after Theorem 9.2 | Martin, Woodin | [`theorem9_1`](../../DerivedModel/Section9/Theorem9_1.lean#L67) | A variant of Larson's book, Theorem 13.1, with Theorem 8.5 and with ranks of positions in place of the auxiliary games of his Lemma 13.17 |
| Theorem 9.2: Suslin sets from `AD_ℝ` (p. 324) | The equivalence after it | Woodin | [`theorem9_2`](../../DerivedModel/Section9/Theorem9_1.lean#L115), [`adr_iff_suslin`](../../DerivedModel/Section9/Theorem9_1.lean#L128) | The game of Larson's book, Theorems 11.6 and 11.10. The base theory is AD⁺ (E35) |
| Lemma 9.4: a `Π²₁(A)` relation without definable uniformization (p. 324) | Corollary 9.5 | Kechris, Solovay; the paper has a proof | [`lemma9_4`](../../DerivedModel/Section9/Lemma9_4.lean#L239), [`exists_no_od_scale`](../../DerivedModel/Section9/Lemma9_4.lean#L249) | The paper's |

Statements that the paper leaves to the reader have proofs too: [`proposition2_10`](../../DerivedModel/Section2/WeakHomogeneity.lean#L308), [`proposition2_12`](../../DerivedModel/Section2/WeakHomogeneity.lean#L396), [`footnote2`](../../DerivedModel/Section2/WeakHomogeneity.lean#L120), [`footnote3`](../../DerivedModel/Section2/MartinSolovay.lean#L87), [`isClosed_HSys`](../../DerivedModel/Section8/Lemma8_8.lean#L58) and [`exists_isDelta21_of_pair`](../../DerivedModel/Section8/Lemma8_2Basis.lean#L487) (footnote 24).

**Theorem 7.2.** `M` is a countable model of AD⁺, `Γ` is the set of its Suslin and co-Suslin sets of reals, and `L(ℝ, Γ)` of `M` is isomorphic to a derived model of a model `N`, with `ℝ` sent to `ℝ∗` and `Γ` to `Hom∗`. The theorem has one hypothesis that the paper does not have: some set of reals of `M` is not Suslin, or `Θ` is singular in `L(P(ℝ))` of `M`.

- *Some set of reals is not Suslin.* An inner model `W` of `M` is generated by a set that codes the largest class of Suslin sets. The Prikry forcing of P. Koellner and W. H. Woodin, *Large cardinals from determinacy* (Theorems 6.2, 6.20 and 6.21), over `W` gives a model `N` in which `ω₁` of `M` is a limit of Woodin cardinals and `ℝ` is `ℝ∗`. The inclusion `Γ ⊆ Hom∗` comes from sections of one tree. The inclusion `Hom∗ ⊆ Γ` comes from Theorem 5.2, Lemma 7.6 and a comparison in the Wadge order. This last argument is not taken from a source; Steel and Trang refer to unpublished notes for the statement.
- *All sets of reals are Suslin and `Θ` is singular in `L(P(ℝ))`.* This is a theorem of J. Steel and N. Trang, *AD⁺, derived models, and Σ₁-reflection* (Theorem 3). The forcing here is a Prikry forcing over `L(P(ℝ))` whose terms are pairs of a countable set of ordinals and an `ω`-sequence of degrees, and Theorem 8.5 gives the trees. Steel and Trang have one forcing notion for cofinality `ω` and one for uncountable cofinality, and the terms of both are countable sets of sets of ordinals. A set in `Hom∗` outside `L(P(ℝ))` would give an elementary embedding of `L(P(ℝ))` into itself, where Steel and Trang derive a sharp for this model.
- *The model `N`.* `N` is isomorphic to a class `L(X)` of a generic extension of `M`, and the isomorphism sends `λ` to `ω₁` of `M`: [`theorem7_2_extension`](../../DerivedModel/Section7/Theorem7_2.lean#L110), and [`theorem7_2_extension_singular`](../../DerivedModel/Section7/Theorem7_2Singular.lean#L99) for singular `Θ`. For singular `Θ` this uses a theorem of Woodin on the hereditarily ordinal definable sets of a model `L(F)`, with the proof that Larson's book gives (*Extensions of the Axiom of Determinacy*, Theorem 10.7 and Lemma 10.8). By [`theorem7_2_lambda`](../../DerivedModel/Section7/Theorem7_2.lean#L201) every such isomorphism has this property. This is the remark after the theorem on p. 305.
- *The excluded case.* All sets of reals of `M` are Suslin and `Θ` is regular in `L(P(ℝ))` of `M`. By Theorems 9.1 and 9.2 the first condition is `AD_ℝ`. The condition on `Θ` is about `L(P(ℝ))`, so the case can contain models in which `Θ` itself is singular. The sources disagree about this case. The converse of the derived model theorem is stated for all models of AD⁺ and `V = L(P(ℝ))`, without a printed proof, by Koellner and Woodin (Theorem 8.13, where they say that the proof generalizes the one of Theorem 6.20), by P. B. Larson, *An introduction to AD⁺* (Theorem 3.15), by R. Ketchersid, *More structural consequences of AD* (Section 7, where item (4) says that `Hom∗` is the set of the Suslin sets of `M`), and by D. Levinson, N. Trang and T. Wilson, *More derived models in PFA* (introduction). Steel and Trang write: "It's not known whether V is actually a derived model in this case" (Remark 4). The derived model of Koellner, Woodin and Larson is formed with a larger class of sets of reals than `Hom∗`. By Y. Zhu, *Realizing an AD⁺ model as a derived model of a premouse* (Theorem 1.1), `Hom∗` is the set of the Suslin and co-Suslin sets of that model, so their statement would give the one of the paper.

**Remark 8.4.** If every function from the reals to `Θ` is bounded, then the collapse of a hull reflects the statement ([`sigma1_reflection_of_bounded`](../../DerivedModel/Section8/Remark8_4Level.lean#L234)), as in Steel and Trang, Lemmas 12 and 13. This covers the models in which some set of reals is not Suslin ([`ADPlus.bounded_of_not_isSuslin`](../../DerivedModel/Section8/Remark8_4Regular.lean#L205)) and, by passing to `L(P(ℝ))`, those with regular `Θ` there. In the remaining case `L(P(ℝ))` is a derived model, and a minimal counterexample gives a smaller one ([`rfl8_of_forall_isSuslin_of_inL`](../../DerivedModel/Section8/Remark8_4Singular.lean#L71)), along Lemmas 27 to 32 of Steel and Trang for both cofinalities. The proof of their Lemma 31 uses an inclusion that is equivalent to its conclusion and for which they give no argument. Here the conclusion comes from a comparison of least levels, as in Claim 4 of the proof of Lemma 7.4 (`sealedTow_of_rflCtr`).

**Theorem 8.5.** Two steps of the preprint of Martin and Steel do not hold as printed, and the Lean proof repairs them.

- The proof that the measures are compatible (p. 10) uses the equivalence at the end of p. 3 for the norms at a finite sequence and at its one-step extensions. The implication from left to right fails. The strategy is constructed directly instead ([`GmHyp.gmM_coh`](../../DerivedModel/Section8/Theorem8_5Compatibility.lean#L271)).
- The empty set gets measure one on p. 4 if no element of `A∗` extends the finite code `ρ`. The set `A` is replaced by one for which every finite code has an extension (`dnS`).

The bound `κ < Θ` is not in the preprint. It holds because the values of the norms are an image of the reals ([`AD.exists_pnm_bound`](../../DerivedModel/Section8/Theorem8_5Norms.lean#L247)).

### Proved in SetModel

| Result | Where the paper uses it | Source | Theorem in SetModel | Argument |
| --- | --- | --- | --- | --- |
| Elastic sets below a Woodin cardinal | Inside Theorem 3.1 | Martin, Steel [6]; Neeman [9] | `HasStrongEmb.wd` | Types are stretched by the strong embeddings of the Woodin cardinal |
| The generic ultrapower by `ℚ_{<δ}` at a Woodin cardinal `δ` is well-founded | Theorems 4.1 and 5.2, Lemma 5.5, Section 7 | Woodin [13]; Larson [3] | `Generic.exists_isCollapse` | A condition of the filter captures a descending sequence |
| This ultrapower is closed under countable sequences, and it has the reals of the extension | The same places | Woodin [13]; Larson [3] | `Generic.IsCollapse.exists_eq_of_isFn` | Capturing of antichains |
| Elementary submodels that capture the predense sets of a sequence of towers | Lemma 7.6, Sublemma 7.7 | The paper has a proof | `exists_captureChain`, `exists_dc_tasks`, `StatO.fodor` | A chain of end extensions; dependent choice with tasks; Fodor's lemma |
| Small forcing preserves Woodin cardinals | Sections 3, 6, 7 and 9 | Standard | `Generic.hasStrongEmb_chk` | The embeddings extend to the generic extension |
| Symmetric collapse of a chain of generic filters | Lemmas 7.4 and 7.5 | Standard | `IsChain.exists_collapse` | Universality of the collapse, applied along the chain |
| Coding Lemma | Theorems 8.5 and 8.6, Lemma 8.8 | Moschovakis | `AD.coding`, `AD.exists_cds`, `AD.isImR_power` | The uniform form, by the recursion theorem |
| Turing cones | Theorem 8.6 | Martin | `Cn.dich` | Martin's |
| Every ultrafilter on an ordinal below `Θ` is generated by a function on the degrees | Theorem 8.6 | Kunen | `AD.exists_gen` | The one that the paper prints on p. 317 |
| Strong partition cardinals are cofinal in `Θ` | Lemmas 8.7 and 8.8 | Kechris, Kleinberg, Moschovakis, Woodin | `AD.exists_isPC` | Martin's game for the partition relation, with a uniform coding of functions |
| Partition measures and their projections | Lemma 8.7 | Martin | `isUltOn_pm`, `pm_restrict` | The argument of footnote 19 |
| Wadge's lemma and the well-foundedness of the Wadge order under AD | Sections 7, 8 and 9 | Wadge; Martin, Monk | `AD.wadge`, `AD.isWadgeWo` | The Wadge game; flip sets |
| Dependent choice in `L(C, ℝ)` | Inside Theorem 7.2 | Standard | `dc_inL` | From dependent choice for the reals, since every set is given by a real and ordinals |
| Determinacy of games on ordinals with a Suslin and co-Suslin payoff | Footnote 11 | Moschovakis [8], Woodin | `AD.isDet_of_scs` | Under AD and dependent choice for the reals |
| Second periodicity theorem for semiscales | Inside Theorem 8.5 | Moschovakis | `AD.isSemiscale_pnm` | Moschovakis' |
| Under AD and dependent choice, a homogeneity system for the set of the reals `x` such that `(x, y)` is in the given homogeneous set for no `y` | Lemma 8.8 | Martin; the paper has the proof | `NexHyp.isSys`, `AD.SS_nex` | The step for the real quantifier in the proof of Lemma 8.8, with a strong partition measure |
| Suslin sets have `∞`-Borel codes | Footnote 11 | Folklore, see [2] | `IsSuslin.exists_code` | A code that searches for a branch of the tree |
| Models with Woodin cardinals from AD | Inside Theorem 7.2 | Koellner, Woodin | `AD.cone_woodin`, `AD.exists_woodinModel` | Generation of Woodin cardinals from degrees; Prikry forcing through the degrees |
| A good tree on the largest Suslin cardinal, and reflection to Suslin and co-Suslin witnesses | Inside Theorems 7.2 and 8.1 | Kechris, Moschovakis; Woodin | `SuslinTop.exists_isGT`, `reflectsGood_SCS` | Types over the tree |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Generic filters over countable models; the forcing theorem | Throughout | `exists_generic`, `Generic.realize_iff` |
| Iterations, quotients and uniqueness of generic extensions | Sections 3 to 9 | `Generic.exists_iteration`, `Generic.exists_quotient`, `IsGenExt.exists_equiv` |
| Absoluteness of `x ∈ p[T]`, by the absoluteness of well-foundedness | Throughout | `EndEmb.mem_proj_iff` |
| Mostowski's collapse | Sections 5 and 7 | `exists_collapse` |
| A transitive set that reflects all formulas in an elementary extension | Lemma 7.6 | `exists_reflecting_extension` |
| Shoenfield's tree for `Σ¹₂` sets | Lemma 5.1 | `S1.exists_shoenfieldTree` |
| Under AD every ultrafilter is countably complete | Section 8 | `AD.ult_countable` |
| Embeddings for a strong cardinal come from extenders, and `j(κ) > η` can be arranged (Kunen) | Theorem 9.3 | [`StrongAt.exists_witnessesStrong`](../../DerivedModel/Section9/Theorem9_3Extender.lean#L443) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Theorem 2.7 (Martin [4]) | After 3.4, 7.1 | Yes |
| Martin's proof that the Wadge order is well-founded | 3.7 | Yes, but the determinacy that the paper claims for it is not available for a fixed `κ₀`. The proof needs less (E10) |
| Theorem 2.20 (Martin, Solovay [5]) | 3.6 | It is applied to a tree that satisfies the condition of 2.13 and need not be weakly homogeneous via its system. A repair is at hand (E4, E9) |
| Theorem 3.1 (Martin, Steel [6]) | Start of Section 3, 5.3 | It is used for a set where it speaks of the complement. The conclusions hold (E8) |
| Theorem 3.1 | 3.2, 3.3, 3.6, 9.3 | Yes |
| Footnotes 10 and 11 (Woodin; Moschovakis [8]) | 7.1 | The theorems are about models of AD and are applied in a model of choice. They can be applied in the derived model (E22) |
| Footnote 15 (Steel, Van Wesep [12]) | 7.4, Claim 1 | Yes, with a name for `C` in the language of the sharp (E26) |
| Theorem 8.5 (Martin [7]) | 8.2, 9.1 | Yes |
| Theorem 8.6 (Kunen) | 8.7 | Yes; for the printed proof see E31 |
| Theorem 9.1 (Martin, Woodin) | The equivalence on p. 324, 9.3 | Yes |
| Theorem 9.2 (Woodin) | The equivalence on p. 324 | The base theory is not named. The application is to derived models, which satisfy AD⁺ (E35) |
| Basic facts on the stationary tower ([3], [13]) | Sections 4, 5 and 7 | Yes |
| Theorems 7.2 and 8.1, Remark 8.4 (Woodin) | No proof uses them | Not applicable |

These citations only give context: Neeman [9], Steel [10], [11] and Woodin [14] on other proofs and on the history, the theorem of Windszus after Proposition 2.5, and Martin's theorem that `AD_ℝ` makes the trees on `ω × κ` weakly homogeneous (p. 290).

## 3. Errors and gaps in the paper

Page numbers are those of the published version. "In Lean" and "on paper" say how a counterexample is checked. A result holds as printed unless its item says otherwise.

### E1. Proposition 2.5, proof (p. 283)

The proof puts `(s, u) ∈ T ⇔ u ∈ Z^{dom s} ∧ ∀x ⊇ s (x ∉ A ⇒ u ∈ B^x_{dom s})`. This set need not be closed under restrictions, so it need not be a tree:

- nothing says that `u↾m` is in `B^x_m` for `m < dom s`;
- `s↾m` has more extensions `x` than `s`.

Correct version: `(s, u) ∈ T` if and only if for all `m ≤ dom s` and all `x ⊇ s↾m`, `x ∉ A` implies `u↾m ∈ B^x_m`. The rest of the proof applies to this tree. Lean uses it in [`proposition2_5`](../../DerivedModel/Section2/Proposition2_5.lean#L55).

### E2. Remark 2.6 (p. 283)

The paper calls the set of the well-founded towers in `Y^ω` homogeneous, "the homogeneity system over `Y` being simply the identity function". This needs corrections.

- The last measure of a sequence of length `n` has dimension `n - 1`, and Definition 2.2 asks for dimension `n`. A change of the index repairs this.
- A sequence in `Y^ω` that is not a tower must get an ill-founded tower. This needs a measurable cardinal that is at least `κ`, see Section 4. Footnote 4 (p. 288) touches the point: "One must intersect with the set of all towers in order to apply Remark 2.6".

Lean: [`remark2_6`](../../DerivedModel/Section2/Proposition2_5.lean#L81) gives the tree inside the closed set of the towers, without a measurable cardinal, and [`remark2_6_homogeneous`](../../DerivedModel/Section2/Proposition2_5.lean#L144) gives the homogeneity with one.

### E3. Proposition 2.10 (p. 284)

The hypothesis is "If there is a measurable cardinal". The equivalence for `κ` needs a measurable cardinal that is at least `κ`, see Section 4. Lean: [`proposition2_10`](../../DerivedModel/Section2/WeakHomogeneity.lean#L308).

### E4. Definitions 2.8 and 2.11 with Proposition 2.13 (pp. 284 to 285)

Definition 2.8 asks that a weak homogeneity system is injective, and clause 2 of Definition 2.11 asks that each `μ_s` concentrates on some `T_{s↾k}`. With both, Proposition 2.13 fails from right to left. Let `T` be the tree of the pairs `(0^n, 0^n)` on `ω × {0}`, and let `σ` be the set of the principal measures at the sequences `0^n`. Then `σ` is as in 2.13. If `T` were weakly homogeneous via `μ̄`, then for `s = ⟨1⟩` and `s = ⟨2⟩` the only nonempty section `T_{s↾k}` would be `T_∅ = {∅}`. So both measures would be the principal measure at `∅`, against injectivity. (On paper.)

The proof of 2.13 sets `μ_s = ν_{dom(s)}`. This function is not injective, and it does not depend on the values of `s`, so `W_μ̄` is all of `ω^ω` or empty, and clause 1 of Definition 2.11 fails in general. Without injectivity the proof is repaired by `μ_s = ν_{dom(s)}` if this measure concentrates on the section `T_{s↾k}` for its dimension `k`, and otherwise the principal measure at `∅`. So the notion that the paper uses for trees is the condition of 2.13. Theorems 4.1 and 4.4 hold for it, and the tree above refutes them only for the literal Definition 2.11. For sets of reals nothing changes, as footnote 2 (p. 284) says.

Lean: [`IsWHVia`](../../DerivedModel/Section2/Defs.lean#L174) is Definition 2.11 as printed, [`IsWHTree`](../../DerivedModel/Section2/Defs.lean#L187) is the condition of 2.13, and [`isWHTree_omega_iff`](../../DerivedModel/Section2/WeakHomogeneity.lean#L468) is 2.13. [`theorem4_1`](../../DerivedModel/Section4/Statements.lean#L61) and [`theorem4_4`](../../DerivedModel/Section4/Statements.lean#L206) are stated with [`IsWHTree`](../../DerivedModel/Section2/Defs.lean#L187).

### E5. Proposition 2.12 (p. 285)

"Parallel to Proposition 2.5 we have" the tree for a weak homogeneity system. The parallel proof needs one more step: the sets of measure one for different measures are chosen pairwise disjoint, so that a branch of the tree determines the measures of its tower. The injectivity of Definition 2.8 gives different measures, and so disjoint sets, for different `s`. Lean: [`proposition2_12`](../../DerivedModel/Section2/WeakHomogeneity.lean#L396).

### E6. Lemma 2.19 and Theorem 2.20, statements (p. 287)

The lemma asks for `θ ≥ |Z|⁺` and the theorem for `θ > |T|⁺`. These cardinals can be collapsed by a `<κ`-generic extension, and then both results fail. They hold with the additional condition `θ ≥ κ`, which follows from the printed one if `|Z| ≥ κ` (for the theorem, if `|T| ≥ κ`).

Counterexample (on paper). Let `Y = ω`, and let `(t_k)` enumerate `ω^{<ω}` so that initial segments come first. For `x ∈ ω^ω` let `Tr_x` be the tree of the `t_k` such that `x(j) = 0` for all `t_j ⊆ t_k`. Whether `t_k ∈ Tr_x` depends on `x↾(k+1)` only. Define `μ̄` as follows:

- if `s` has length `k + 1`, `t_k ≠ ∅` and `t_k ∈ Tr_s`, then `μ_s` is principal at the sequence of the `s↾(j+1)` for the nonempty `t_j ⊆ t_k`;
- for every other nonempty `s`, `μ_s` is principal at a sequence of length one that is used for `s` only;
- `μ_∅` is principal at `∅`.

This is a weak homogeneity system with countable support `Z`, it is `κ`-complete for every `κ`, and `W_μ̄` is the set of the `x` for which `Tr_x` is ill-founded. Let `θ = ω₁ = |Z|⁺`, `κ > ω₁`, and let `G` collapse `ω₁`. In `V[G]` there is an `x` for which `Tr_x` is well-founded of rank greater than `ω₁^V`. So `x ∉ W_{μ̄∗}`. The maps between ultrapowers by principal measures are the identity, so a branch of `ms(μ̄, θ)_x` would give an order-reversing map from the nonempty nodes of `Tr_x` into `ω₁^V`, against the rank. So `x ∉ p[ms(μ̄, θ)]`, and the lemma fails. For the theorem take the countable tree of 2.12, `θ = ω₂`, `κ > ω₂` and a collapse of `ω₂`.

Lean: [`lemma2_19`](../../DerivedModel/Section2/MartinSolovay.lean#L124) and [`theorem2_20`](../../DerivedModel/Section2/MartinSolovay.lean#L196) have the hypothesis `κ ⊆ θ`.

### E7. Lemma 2.19, proof (p. 287)

"Then letting `(k, u)R(l, v) ⇔ k > l ∧ u ∈ B_k ∧ v ∈ B_l ∧ v ⊆ u`, we have that `R` is wellfounded." This can fail. If the measures `μ_{x↾k}`, `k ≥ 1`, are different principal measures of dimension one, then no tower contains two of them, no condition is put on `B_k`, and the pairs `(k, u)` with fixed `u ∈ Z¹` form a descending sequence. (On paper.)

`R` has to require in addition:

- `μ_{x↾k}` projects to `μ_{x↾l}`;
- all restrictions of `u` are in the sets that belong to their measures, because the dimensions along a descending sequence can skip values.

With these conditions the proof works. Lean: [`IsWHomog.mem_projM_wmsTree_of_notMem`](../../DerivedModel/Section2/MartinSolovayWeak.lean#L362), used in [`lemma2_19`](../../DerivedModel/Section2/MartinSolovay.lean#L124).

### E8. Start of Section 3 (pp. 287 to 288) and Theorem 5.3, proof (p. 301)

The claim that "any `δ⁺`-weakly homogeneous set is `<δ`-homogeneous" does not follow from Theorem 3.1, which gives the homogeneity of the projection of `ms(μ̄, θ)`, that is, of the complement of the set. The same step is on p. 301: "`S` is `δ₀⁺`-weakly homogeneous by Theorem 4.1, and hence `γ₀`-homogeneous by Theorem 3.1".

Correct version: universally Baire sets are closed under complements, so Theorem 4.1 applies to the complement, and Theorem 3.1 then gives the homogeneity of the set itself. The equality `Hom_{<λ} = UB_λ` and Theorem 5.3 are not affected. Lean: [`IsWHomK.isHomK_compl`](../../DerivedModel/Section3/Theorem3_1.lean#L103), [`mem_homLt_of_isUBk`](../../DerivedModel/Section5/Theorem5_3.lean#L162), [`homLt_eq_uBk`](../../DerivedModel/Section4/Statements.lean#L173).

### E9. Theorem 3.6, proof (p. 289)

"For `φ` `Σ¹₁`, we use the given trees for the `A`." A `Σ¹₁` formula in the predicate `A` has a real quantifier and can use both `A` and its complement, so the trees for `A` are not enough. The induction has to start at the atomic formulas, and the step for `¬∃w` then covers the `Σ¹₁` formulas. Lean: [`theorem3_6_trees`](../../DerivedModel/Section3/Closure.lean#L108).

### E10. Theorem 3.7, proof (p. 289)

The proof says "we have projective-in-`A₀` determinacy". The set `A₀` is `κ₀`-homogeneous for some `κ₀ < λ`, and the results of Section 3 give one more level of the projective hierarchy over `A₀` for each Woodin cardinal below `κ₀`. There may be finitely many of these. Martin's proof uses a fixed finite number of levels, so it is enough to take `κ₀` above enough Woodin cardinals. Lean: [`theorem3_7`](../../DerivedModel/Section3/Closure.lean#L158).

### E11. Remark 4.2 (pp. 291 to 292)

The remark sketches a second proof of Theorem 4.1, with the extender algebra at `δ` and iterations that make reals generic. To make do with a provable form of iterability it says: "In the extender algebra, use only identities induced by `T`-strong extenders with critical point above `κ`." F. Schlutzenberg and J. R. Steel, *Stationary tower free homogeneously Suslin scales* ([arXiv 2406.02727](https://arxiv.org/abs/2406.02727), preprint, Remark 1.4, p. 2), report a gap at this step, "for which a repair is not obvious".

- Theorem 4.1 starts from `δ⁺`-absolutely complementing trees on `ω × Z`. By Definition 2.15 these project to complements after forcing with any poset of size at most `δ`, and the gap does not concern them. The hypothesis of Schlutzenberg and Steel is the same: "a pair of `(δ + 1)`-absolutely complementing trees".
- The proof of Theorem 4.1 replaces them by subtrees of size `δ`, on `ω × δ`, and says of these only that they "are forced in `ℚ_{<δ}` to project to complements" (p. 290). Schlutzenberg and Steel read the sketch in the same way: its `T` and `U` are "chosen as substructures" of the given trees, are on `ω × δ`, and project to complements in the extensions by the full extender algebra at `δ`.
- The restricted identities give another algebra, which depends on these subtrees. Nothing in the sketch shows that the subtrees project to complements in its extensions. Schlutzenberg and Steel say that a failure "seems possible" and "breaks the argument". They give no example of a failure.
- They name a further issue. The sketch passes to the least `δ` that is Woodin in `L(V_δ, T)`, and it is not clear that the parts of the trees below this `δ` project to complements in the extensions by the extender algebra of that model.

In the proof of their Lemma 2.3 they avoid the problem with other trees, for which they use Theorem 4.1 at a second Woodin cardinal.

The printed proof of Theorem 4.1 is not affected, nor is the claim of the remark that the measures in a countable hull witness the weak homogeneity of `T`. Lean: [`remark4_2`](../../DerivedModel/Section4/Statements.lean#L106) derives this claim from the proof of Theorem 4.1, and the sketch is not formalized.

### E12. Remark 4.3 (p. 292)

"Theorem 4.1 also holds for trees `T` and `U` on `Y × Z`, where `|Y| < δ`. Both proofs generalize easily." For uncountable `Y` the printed proof of 4.1 does not carry over directly, because a point of `i(Y)^ω` need not come from a point of `Y^ω`. The statement holds by a reflection to countable subsets of `Y` and of the set of measures. Lean: [`remark4_3`](../../DerivedModel/Section4/Statements.lean#L140).

### E13. Theorem 4.4, proof (p. 292)

The cardinal `κ` is chosen to be `S`-reflecting, and `j` satisfies `j(S) ∩ V_λ = S ∩ V_λ`. The proof also uses that `j(T)` and `T` agree on `V_λ`: in the computation of `ν(T_s) = 1` and in the definition of the measures `Σ_{λ,j}`. So `κ` has to reflect `S` and `T` together. Such a `κ` exists, since `δ` is Woodin. Lean: [`theorem4_4`](../../DerivedModel/Section4/Statements.lean#L206).

### E14. Theorem 4.5, proof (p. 293)

The definition of the tree `S` has slips, which do not affect the theorem.

- Only `α₀` is bounded, by `j(κ)⁺`. An ordinal `α_e` is free if `m(e)` does not concentrate on the section of `j(T∗)`, so `S` is a proper class. One bound for all `α_e` repairs this.
- The enumeration `m` is only "onto". If `m(e) = m(i)` with `i < e` is a measure that concentrates on the section, then the definition asks for `α_e < α_i`, and the branch at the end of the proof has `α_e = α_i`. The enumeration has to be one to one.

The term "`λ`-strong" is not defined. The proof uses `κ < λ < j(κ)`, which is part of the usual definition. Lean: [`theorem4_5`](../../DerivedModel/Section4/Strong.lean#L93), where [`WitnessesStrong`](../../palomar/DerivedModel/Challenge.lean#L812) contains `λ < j(κ)`.

### E15. Corollary 4.6, proof (p. 294)

The proof applies Theorem 4.5, which asks that `M` is closed under `ω`-sequences, and the corollary assumes only that `κ` is `λ`-strong. The closure cannot always be arranged: if `λ` has cofinality `ω`, then `V_λ ⊆ M` and closure under `ω`-sequences give `V_{λ+1} ⊆ M`. This fails for the least `κ` that is `λ`-strong for some `λ > κ` with `λ = |V_λ|` and `cof(λ) = ω`: an extender for the `λ`-strength is a subset of `V_λ` up to coding, so it would be in `M`, and by elementarity there would be a smaller such `κ`. (On paper.) The corollary holds, because Theorem 4.5 does not need the closure (Section 5). Lean: [`corollary4_6`](../../DerivedModel/Section4/Strong.lean#L118).

### E16. Lemma 5.1, proof (p. 296)

"`π` is an isomorphism between `(ω, E_y, 0, 1)` and `(X, ∈, κ, a∗)`". By clause (c), `π(2k + 2) = F(π ∘ u_k)`, so `π` is not one to one if `F` takes a value twice, and for `a∗ = κ` already `π(0) = π(1)`. Two numbers with the same value have the same `E_y`-predecessors. Then `(ω, E_y)` is not isomorphic to a transitive set, `y` does not satisfy `A(x, y)`, and `T` has no branch. (On paper.)

Correct version: `y` codes a relation whose quotient by "the same predecessors" is isomorphic to the transitive set `N`. The rest of the proof works with this coding. Lean: [`lemma5_1`](../../DerivedModel/Section5/TreeProduction.lean#L80).

### E17. Theorem 5.2, proof (pp. 296 to 297)

If `p[U_κ]` and `p[T_α]` meet in a generic extension, then they meet in `V`, "and this easily contradicts condition (1)". Condition (1) is not what is contradicted. In `V` the two projections are `{x : ¬φ(x, a)}` and `{x : φ(x, a)}` by the choice of the trees, so they are disjoint. A slip without consequences. Lean: [`theorem5_2`](../../DerivedModel/Section5/TreeProduction.lean#L146).

### E18. Lemma 5.5(2) (p. 298)

The ultrapower `Ult∗(M, μ∗)` is formed with "all `f : I → M` such that `f ∈ V[G]`, or equivalently, all `f : I → M` such that `f ∈ V`". The two are not equivalent. The model `M` contains all reals of `V[G]`, and `ℚ_{<δ}` adds reals. A constant function whose value is a real of `M` outside `V` agrees with no function of `V` on a nonempty set. (On paper.)

The description by the functions of `V[G]` is right, and the paper uses only this one. The functions of `V` suffice for the values in `V`. Lean: [`lemma5_5_2`](../../DerivedModel/Section5/Homogeneity.lean#L85), [`lemma5_5_2_ground`](../../DerivedModel/Section5/Homogeneity.lean#L147).

### E19. Corollary 5.6(2) (p. 301)

"This follows at once from the last lemma." If `ω₁ ≤ cof(λ) < δ`, then `j(λ) > λ`, and the lemma gives a homogeneity system in `M` with the completeness `j(κ)` for each `κ < λ` only. To get from there into `j(Hom_{<λ})` one needs a single `γ < λ` with `Hom_γ = Hom_{<λ}`, which is Theorem 3.7. Lean: [`corollary5_6_2`](../../DerivedModel/Section5/Corollary5_6.lean#L146).

### E20. Theorem 5.3, proof (p. 301)

`γ` is "a strong limit cardinal of cofinality `> δ₂`", and `T` is the Martin-Solovay tree up to `γ` of a system with support `Z`. For `p[T] = B` the cardinal has to be larger than `|Z|` as well. If `γ` is at most the completeness of the measures, then `p[T]` is empty. A larger `γ` with the same properties repairs this. Lean: [`theorem5_3`](../../DerivedModel/Section5/Theorem5_3.lean#L183).

### E21. Footnote 7 (p. 305)

The sentence in the text is about models `M` whose sets of reals are Suslin in a model `N` of AD with the same reals. The footnote continues: "In particular, if every set of reals in `M` is `Hom_{<λ}`, then `M ⊨ AD⁺`." This is not the case `N = V`, since `V` satisfies choice. The footnote is true, by way of the derived model at `λ` and Theorem 7.1. Lean: [`footnote7`](../../DerivedModel/Section7/Footnote7.lean#L47).

### E22. Theorem 7.1, proof, with footnotes 10 and 11 (pp. 306 to 307)

The proof says: "the fact that there are no `Hom_{<λ}` counterexamples `B` to Ordinal Determinacy or the assertion that every set of reals is `∞`-Borel follows from the fact that every `Hom_{<λ}` set has a `Hom_{<λ}` scale, together with `Hom_{<λ}`-determinacy." The theorem on the determinacy of ordinal games (footnote 11) is about models of AD, and so is the bound for the size of `∞`-Borel codes (footnote 10). Here they are applied in `V`, a model of choice, and no local version is given.

Repair along the lines of the paper: prove AD in `L(ℝ∗, Hom∗)` first, apply the two theorems there to `B∗`, which has a scale in `Hom∗` by Theorem 5.3, and return to `B` by Lemma 7.3. That Suslin sets are `∞`-Borel needs no determinacy. Lean: [`not_ctr_of_mem_HomLt`](../../DerivedModel/Section7/Theorem7_1ADPlus.lean#L41), used in [`theorem7_1`](../../DerivedModel/Section7/Theorem7_1.lean#L51).

### E23. Lemma 7.5 (pp. 307 to 308)

(2) does not imply (1). The main defect is that (2) does not say that `X` is closed under pairs: if neither of `HC∗_G` and `HC∗_{G'}` contains the other, then their union satisfies (2) and is not of the form `HC∗_H`. Section 4 lists the conditions that are needed.

The proof has the same defect: "we have by hypothesis that `y_n` is `<λ`-generic over `N`, and hence over `N[G↾α_n]`". Two sets that are generic over `N` need not have a common generic extension. With closure under pairs one applies the hypothesis to the pair of `y_n` and `G↾α_n`. The sets to which the paper applies the lemma satisfy all conditions. Lean: [`lemma7_5`](../../DerivedModel/Section7/GenericUltrapower.lean#L250).

### E24. Sublemma 7.7, proof (p. 309)

The chain `Y_n` starts with `γ₀ = ⋃{η | η < δ and η is Woodin}`, and `Y_{n+1}` agrees with `Y_n` on `V_{γ_n}` only. This `γ₀` can be too small.

- If all Woodin cardinals below `δ` are smaller than the rank of `⋃b`, then `Y_{n+1} ∩ ⋃b = Y_n ∩ ⋃b` does not follow.
- If there is a largest Woodin cardinal `η` below `δ`, then `γ₀ = η`. A maximal antichain of `ℚ_{<η}` is a subset of `V_η` and not an element, so `Y_{n+1}` can contain an antichain that `Y_n` does not contain and that is not captured.

Correct version: start above the rank of `⋃b` and strictly above the Woodin cardinals below `δ`. Lean: [`sublemma7_7`](../../DerivedModel/Section7/GenericUltrapower.lean#L283).

### E25. Lemma 7.6, proof (p. 309)

"Let `θ = α + ω`, and let `α, λ ∈ X ≺ V_θ`". The collapse `N` of `X` is then not a model of ZFC, but Lemma 7.5 is stated for models of ZFC, and Corollary 5.6 is applied in `N`. It is enough to take a `θ` for which `V_θ` satisfies a sufficiently large finite part of ZFC. Lean: [`exists_towerHull`](../../DerivedModel/Section7/Lemma7_6Hull.lean#L201).

### E26. Lemma 7.4, sharps in Case 2 (pp. 312 to 313)

Slips in the treatment of `C^♯`, without consequences for the lemma.

- `C^♯` is a type "in the language of set theory expanded by names for each `x ∈ ℝ∗`" (p. 312). The language also needs a name for `C`, since Claim 3 uses that the sets of reals in `L(C, ℝ)` are reducible to `C^♯`.
- "The relation `X = Y^♯` on sets of reals is uniformly `Π¹₁` in `X, Y`" (p. 313): read for all sets of reals this is false. Let `V = L[U]` for a normal measure `U`, let `V[c]` be the extension by a Cohen real, and let `X` be the sharp of `ℝ` in `V[c]`. Then `X ∩ V` is in `V` by the homogeneity of the forcing, and a `Π¹₁` formula that holds for `X` and `ℝ` in `V[c]` holds for `X ∩ V` and `ℝ` in `V`. So `L(ℝ)` would have the same theory in both models. But "every real is ordinal definable" is true in the `L(ℝ)` of `V` and false in the `L(ℝ)` of `V[c]`. (On paper.) Claim 2 needs only that one formula over `(HC, ∈, X, Y)` defines the relation in all models.

Lean: [`IsSharp`](../../DerivedModel/Sharp/Defs.lean#L108) has a name for `C`, and [`exists_formula_isSharp`](../../DerivedModel/Sharp/Formula.lean#L94) gives the formula.

### E27. Lemma 7.4, Claim 1 (p. 313)

The proof begins with "let `D ∈ Hom∗` be such that `C ∉ L(D, ℝ∗)`". The argument uses the converse, `D ∉ L(C, ℝ∗)`: "clearly `D` is not Wadge-reducible to either `C` or `ℝ∗ \ C`". The existence of such a `D` is not argued. It follows from the hypothesis of Case 2: otherwise `Hom∗ ⊆ L(C, ℝ∗)`, so `L(ℝ∗, Hom∗) = L(C, ℝ∗)`, and Case 1 applies. Lean: [`Case2.exists_not_inL`](../../DerivedModel/Section7/Lemma7_4Sharp.lean#L105), [`claim7_4_1`](../../DerivedModel/Section7/Lemma7_4Sharp.lean#L166).

### E28. Lemma 8.2 (p. 315)

"Then for any Suslin-co-Suslin set `A`: (1) The pointclass `Σ²₁(A)` has the Scale Property, and (2) Every `Σ²₁(A)` collection of sets of reals has a `Δ²₁(A)` member." The paper does not define `Σ²₁(A)`. Theorem 8.1 (p. 314) speaks of a "lightface `Σ²₁` collection", and the proof (pp. 322 to 323) uses definitions from ordinals only. So `A` is read as a predicate, and no real parameters are allowed. In this reading both conclusions are false.

*The counterexample of Goldberg and Hathaway.* G. Goldberg and D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD* ([arXiv 2505.01393](https://arxiv.org/abs/2505.01393), version 3, Remark 6.2; J. Symbolic Logic, 2026, [doi 10.1017/jsl.2026.10290](https://doi.org/10.1017/jsl.2026.10290)), show that conclusion (2) is false. They take for `A` the set of the reals that are not in HOD and for the collection the set of the scales on `A`, and work under AD⁺, `AD_ℝ` and DC. The same set refutes conclusion (1), because a scale on `A` with relations in `Σ²₁(A)` would be ordinal definable. It does so in every model of AD and `DC_ℝ`: a well-ordered set of reals is countable there, so the complement of `A` is countable, and `A` is Suslin and co-Suslin. Lean: [`not_scaleProperty_coOD`](../../DerivedModel/Section8/Lemma8_2Counterexample.lean#L427).

So the sentence after the lemma, "it follows at once that if `L(ℝ∗, Hom∗)` is a derived model, and `A ∈ Hom∗`, then ...", is false in every derived model.

*A countable counterexample.* Under AD and `DC_ℝ` there is also a countable set `A`, a Turing degree, for which both conclusions fail. None of its elements is ordinal definable from `A`:

- Suppose that every degree `d` has an element that is ordinal definable from `d`, and let `g(d)` be the first one. By Martin's theorem on cones, `g` has a constant value `x` on a cone. A degree in this cone that is strictly above `x` does not contain `x`, a contradiction.
- Conclusion (2) fails for the collection of the sets `{x}`, `x ∈ A`.
- Conclusion (1) fails for the set `A` itself, since the leftmost branch of the tree of a scale would be an element of `A` that is ordinal definable from `A`.

*Real parameters.* If real parameters are allowed, then countable sets are harmless. Both conclusions fail for another set `A` in every model of AD and `DC_ℝ` in which all sets of reals are Suslin.

The countable counterexample, its form for derived models and the form with real parameters are [`not_scaleProperty_countable`](../../DerivedModel/Section8/Lemma8_2Counterexample.lean#L462), [`derivedM_not_scaleProperty_countable`](../../DerivedModel/Section8/Lemma8_2CounterexampleDerived.lean#L62) and [`not_scaleProperty_real_parameters`](../../DerivedModel/Section8/Lemma8_2RealParameters.lean#L215).

What holds:

- The lemma for `A = ∅`, by the printed proof: [`lemma8_2`](../../DerivedModel/Section8/Lemma8_2.lean#L146).
- For `A = S_ν̄`, trees for the `Σ²₁(A)` sets and members of the `Σ²₁(A)` collections that are ordinal definable from the homogeneity system `ν̄`: [`lemma8_2_relative`](../../DerivedModel/Section8/Lemma8_2.lean#L171). Goldberg and Hathaway (Fact 6.1) state a similar form for (2), with scales on `A` and its complement as parameters.
- Conclusion (1) for sets `A` that define a homogeneity system of their own: [`lemma8_2_coded`](../../DerivedModel/Section8/Lemma8_2.lean#L115).

The later use of the lemma for general `A` is E36.

### E29. Lemma 8.3 (pp. 315 to 316)

The following points of the proof need more.

- *One bound for the witnesses.* In (1) ⇒ (2) the tree of the scale has to be ordinal definable in one `L(A, ℝ)`, and in (2) ⇒ (1) one set of reals has to verify `p[T] ⊆ U`. Both need a single bound below `Θ` for the Wadge ranks of the witnesses. It exists if `Θ` is regular. Under AD⁺ the equivalence holds for every `Θ`. Under AD and `DC_ℝ` alone the bound follows from a positive answer to question (18) of P. B. Larson, *Extensions of the Axiom of Determinacy*, which is open.
- *The first norm.* "It is then easy to check that `ψ₀` is a `Σ²₁`-norm." To compare `x` with `y` one has to say of the smaller tuples that they do not serve `y`. If the tree of such a tuple has `y` in its projection, this means that some other element of the projection is not in `U`, which is a `Π²₁` condition. With a bound for the witnesses as the first component of the norm the comparison is `Σ²₁`.
- *The clause "for some (equivalently all) `A` such that `|A|_w = α`".* This is right for `β ≥ ω`. For finite `β` the set `A` can be definable over `L_β(A, ℝ)`, against footnote 17.

Lean: [`lemma8_3`](../../DerivedModel/Section8/Lemma8_3.lean#L63) has the bound as a hypothesis, [`lemma8_3_of_regular`](../../DerivedModel/Section8/Lemma8_3.lean#L97) is the case of regular `Θ`, and [`lemma8_3_adPlus`](../../DerivedModel/Section8/Lemma8_3ADPlus.lean#L48) is the case of AD⁺.

### E30. Remark 8.4, the consequence (p. 316)

"It follows at once that for any `A ⊆ ℝ`, `A ∈ OD ⇔ ∃B ⊆ ℝ (A ∈ OD^{L(B,ℝ)})`." The reflection statement before it is about `L(P(ℝ))`, so `OD` has to be read in `L(P(ℝ))`. In a larger model with the same sets of reals `OD` may be a larger class. Lean: [`remark8_4_od`](../../DerivedModel/Section8/Remark8_4.lean#L101) assumes `V = L(P(ℝ))`.

### E31. Theorem 8.6, proof (p. 317)

"But since `f` maps into `κ`, `[f]_ν` 'is' an ordinal." This needs that the functions from the Turing degrees to `κ` are well-founded modulo the cone measure. These functions are coded by sets of reals, not by reals, so `DC_ℝ` does not give it directly. It does so for functions whose prewellorders have a fixed Wadge rank, since these are an image of the reals. With the Wadge rank as an additional parameter of the definition the proof goes through. Lean: [`theorem8_6`](../../DerivedModel/Section8/Measures.lean#L92).

### E32. Lemma 8.7, proof (pp. 317 to 319)

- *Clause (b).* The proof shows only that `F(μ)` projects to `F(ν)` if `μ` projects to `ν`, and the `F` that it constructs does not satisfy the converse. For the principal measure `μ` at `⟨ξ⟩`, the measure `F(μ)` is generated by the sets `C∗` for closed unbounded `C`, for every `ξ`. So two different principal measures of dimension one have the same image. (On paper.) The lemma holds for another `F`, which codes the measures `μ_i` into the coordinates. The application in Lemma 8.8 needs only the direction that the paper proves.
- *Clause (c).* The proof asks of `f : T → C∗` that "`C∗ ∩ (f(u), f(v))` has order type at least `κ⁺`" for `u <_bk v` in `T`, and concludes that some `g ∈ [C∗]^{W_n}` agrees with `f` on `T ∩ W_n`. The condition is too weak. Let `T` contain `⟨0⟩` and all `⟨0, k⟩`, `k < ω`, but not `⟨0, ω⟩`, and let `f(⟨0, k⟩)` and `f(⟨0⟩)` be the elements of `C∗` with the indices `κ⁺·k` and `κ⁺·ω`. No element of `C∗` is above all `f(⟨0, k⟩)` and below `f(⟨0⟩)`, so `g` has no value at `⟨0, ω⟩`. (On paper.) The function `f` has to leave `κ⁺` elements of `C∗` between the supremum of the `f(u)`, `u <_bk v`, and `f(v)`, and such an `f` exists.

Lean: [`lemma8_7`](../../DerivedModel/Section8/Measures.lean#L141); the function of the paper is in [`lemma8_7_bounded`](../../DerivedModel/Section8/Measures.lean#L107).

### E33. Lemma 8.8, proof (pp. 320 to 321)

Lemma 8.7 gives a bound for each measure separately. The proof uses one ordinal for several measures in two places.

- In the step for negations, `F` maps all of `Z` into the measures on one ordinal (p. 320).
- In the step for quantifiers, `β` is defined from one system, and `σ` has to map into `h¹_{meas(β)}` for one `β` that serves all systems (p. 321).

The bounds exist, because there are fewer than `Θ` measures in `Z` and the ordinals in question are images of the reals uniformly in the measure. Lean: [`lemma8_7_bounded`](../../DerivedModel/Section8/Measures.lean#L107), [`lemma8_8`](../../DerivedModel/Section8/Lemma8_8.lean#L171).

### E34. Lemma 8.2, proof (p. 322)

Slips in the definition of the tree, which do not affect the lemma for `A = ∅`.

- `π` is called "the OD good function for `¬φ` given by Lemma 8.8". The displays after it, "`∃μ̄ ∈ H¹_Y (π∗(μ̄)_x` is illfounded`)`", are right for the good function for `φ`. The end of the proof (p. 323) uses the function in this way.
- The descending chains are sought "below the image of `λ`", where the measures in `Z` are measures on `λ`. The argument for the Martin-Solovay tree (p. 286) gives the bound `λ⁺`. A strong partition cardinal above `λ`, as in the proof of Lemma 8.8, also works.

Lean: [`lemma8_2`](../../DerivedModel/Section8/Lemma8_2.lean#L146).

### E35. Theorem 9.2 (p. 324)

"If `AD_ℝ` holds, then all sets of reals are Suslin." The base theory is not named. ZF with dependent choice is enough (Larson, *Extensions of the Axiom of Determinacy*, Theorem 12.12), and so is AD⁺, which holds in the models to which the paper applies the theorem. Over ZF the statement is open: it implies that `AD_ℝ` gives the determinacy of games on ordinals below `Θ`, which is Question (4) of the same book. Lean: [`theorem9_2`](../../DerivedModel/Section9/Theorem9_1.lean#L115) assumes AD⁺.

### E36. Theorem 9.3, proof for general `A` (p. 325)

"We shall give the proof for `A = ∅`; the proof in general is a simple relativization of the one we give." The proof begins with "By Lemma 8.2, `U` has a `Σ²₁` scale in `L(ℝ∗, Hom∗)`", and for general `A ∈ Hom∗` the relativized lemma is false (E28).

The theorem holds. The proof needs only a tree for `U` that belongs to an extension by a part of the collapse, and a tree that is ordinal definable from a homogeneity system for `A` is enough. Lean: [`mem_Homstar_of_isSigma21`](../../DerivedModel/Section9/Theorem9_3.lean#L142), by [`lemma8_2_relative`](../../DerivedModel/Section8/Lemma8_2.lean#L171).

### E37. Theorem 9.3, proof (p. 326)

The statement about `p[j(T)]` in `M[g][h]` "is phrased as a statement about the collapse up to `λ` over `M[g][h]`". By the elementarity of `j` it is a statement about the collapse up to `j(λ)`, and the proof does not say that `j(λ) = λ`. If `j` is given by an extender in `V_λ` and `cof(λ) ≠ κ`, then `j(λ) = λ`, and the sentence is right as printed. In general, Lemma 7.4 for `j(λ)` gives the same conclusion, so the slip has no consequences. Lean: [`StrongAt.exists_witness`](../../DerivedModel/Section9/Theorem9_3Trees.lean#L194).

### E38. Typos

| Page | Printed | Correct |
| --- | --- | --- |
| 280 | the section numbers in the outline | one higher |
| 281 | `dim(μ) = n` in the definition of a tower | `dim(μ_n) = n` |
| 281 | "Finally, author has published" | "the author has published" |
| 281 | `μ_{x↾n}(A_n) = 1` | `μ_n(A_n) = 1` |
| 282 | `κ ∈ 0R` | `κ ∈ OR` |
| 282 | `Y^{<ω}` in Definitions 2.3 and 2.4, for the points and the sets | `Y^ω` |
| 284 | "to each `x ∈ Y`" | `x ∈ Y^ω` |
| 284 | `Y^ω × Z^ω` in the text after 2.10 | `Y^ω × ω^ω` |
| 285 | "such that which is" | "which is" |
| 286 | "a homogeneity systems" | "a homogeneity system" |
| 288 | "in that finite bits" | "in that only finite bits" |
| 289 | `(HC^{V[G]}, ∈, A)` in 3.6 | `(HC^{V[G]}, ∈, A^{V[G]})` |
| 289 | `p[S] = ∃^ℝ p[T_{φ,δ⁺}]` | `T_{ψ,δ⁺}` |
| 290 | `N ⊆ Ult(V, G)` | `N = Ult(V, G) ⊆ V[G]` |
| 290 | `Z(x, f)` | `Σ(x, f)` |
| 290 | an end mark before the claim | none |
| 291 | "Choose `λ < κ`" | `κ < λ` |
| 291 | `X < V_θ` | `X ≺ V_θ` |
| 291 | `i(T_x)` | `i(T)_x` |
| 291 | `σ(i(Ū))` | `τ(i(Ū))` |
| 291 | `(x, f) ∈ p[...]` | `(x, f) ∈ [...]` |
| 292 | "an embedding `k : M → N` (with extender) in `N`" | "in `M`" |
| 292 | `σ = {ν∗ \| ν ∈ meas_κ(V_κ)}`, and `ν` for `ν(μ)` before it | `σ = {ν(μ)∗ \| μ ∈ meas_κ(V_κ)}` |
| 293 | "Let a `m : ω → j''meas_κ(κ^{<ω})` be an enumeration" | "Let `m : ω → j''meas_κ(κ^{<ω})` be an enumeration" |
| 293 | "in `V` of `V[G]`" | "in `V` or `V[G]`" |
| 293 | `m(e)` concentrates on `κ^n` | `j(κ)^n` |
| 293 | `m(e)(j(T∗)_s) = 1` | the section at the restriction of `s` to the dimension of `m(e)` |
| 294 | `\|u\|_{T∗_x}` | `\|u\|_{j(T∗)_x}` |
| 294 | "a measure in `j''σ`" | `j''meas_κ(κ^{<ω})` |
| 294 | `Col(ω, 2^{2^k a})` in 4.6 | `Col(ω, 2^{2^κ})` |
| 295 | a tree `S` on `ω × κ` | on `ω × ω × κ` |
| 295 | `dom u_n ⊂ n` | `ran u_n ⊂ n` |
| 295, 297 | `(φ, a, k)`-generically correct | `(φ, a, κ)` |
| 295 | "generic overN" | "generic over `N`" |
| 296 | "see appendix" | there is no appendix |
| 296 | `V[G]` in the conclusion of 5.2 | `V[g]` |
| 297 | "In `V[G]`, for `A ⊆ I` put" | `V[g]` |
| 298 | "for `μ`-a.e. `i`" in the proof of 5.4 | `ν`-a.e. |
| 298 | "let `μ` be the measure given by" in 5.5(3) | `ν` |
| 298, 301 | `M ⊆ Ult(V, G)` | `M = Ult(V, G) ⊆ V[G]` |
| 299 | "for all `u ∈ I`" in the claim | `u ∈ B` |
| 300 | `[h_f ∘ j(p)]_{j(ν)}` | modulo `j(μ)` |
| 300 | "let `X = [f]`" | `x = [f]` |
| 302 | "where `λ` be" | "where `λ` is" |
| 303 | "the the generic embedding" | "is the generic embedding" |
| 303 | "the formula `(Σ²₁)^{Hom_{<λ}}` formula" | "the `(Σ²₁)^{Hom_{<λ}}` formula" |
| 305 | `Hom∗ = {A∗ \| ∃α < λ \| A ∈ ...}` | parentheses for the second bar |
| 305 | "every set in `M`" before 7.2 | "every set of reals in `M`" |
| 306 | "no `Hom_{<λ}` sets `B` such that `(HC^V, ∈, B) ⊨ φ`" | `⊨ ¬φ` |
| 306 | `HC∗_G` | defined on p. 307 only |
| 307 | "a strong limit cardinals" | "a strong limit cardinal" |
| 308 | "a `ℚ_{<λ}`-generic `G`" in 7.6 | `G ⊆ ℚ_{<λ}`, as the text before 7.6 says |
| 308 | "adding `y`" | `y_n` |
| 309 | `N^{Col(ω,α)}` | `N^{Col(ω,ᾱ)}` |
| 310 | "`Ult(V, G)` is in fact fully wellfounded" | `Ult(N, G)` |
| 310 | `σ ∘ ∞_G` | `σ ∘ i_G` |
| 310 | `λ` in "fix `η < λ`" and in `Hom_{<λ}` | `λ̄` |
| 310 | `Ult(N, ℚ_{<δ})` | `Ult(N, G ∩ ℚ_{<δ})` |
| 311 | "There is an `C∗`" | "a `C∗`" |
| 311 | "if `γ₀ =` is the least" | "if `γ₀` is the least" |
| 312 | an end mark after the first paragraph of Case 2 | none |
| 313 | "Since `Hom∗` under Wadge reducibility" | "is closed under" |
| 313 | "wellfounded part of `Ult(N, G)`", `i_G : N → Ult(N[g], G)` | `N[g]` for `N` |
| 313 | "dersired", "is `A_x ∈ U`" | "desired", "if `A_x ∈ U`" |
| 314 | `{A \| A <_w C` | closing brace |
| 314 | "show that that `B`" | "show that `B`" |
| 314 | "induced by `⊆ ℚ_{<λ}`" | `G ⊆ ℚ_{<λ}` |
| 314 | "that just as in" | "then just as in" |
| 315 | "definabilty", "then definition" | "definability", "the definition" |
| 318 | `σ(𝒜) = 1` | `σ_W(𝒜) = 1` |
| 318 | `⟨[f↾κ⁰]_{μ₀}, ..., [f↾κ^i]_{μ_i}⟩` in the proof of (b) | the first entry is `[f↾κ¹]_{μ₁}` |
| 318 | `f↾κ^i ∈ [C∗]^{W_i}` | `f↾W_i ∈ [C∗]^{W_i}` |
| 319 | "order type ¡ `κ⁺`" | `< κ⁺` |
| 319 | the definition of `H^k_Y` | closing brace |
| 320 | "accomodate" | "accommodate" |
| 320 | `φ(v₁, ..., v_{n-1})` in footnote 20 | `v₀` |
| 320 | "the lemma for `φ` and `ρ`" | `ψ` and `ρ` |
| 320 | "perturbation of `π`" | of the identity |
| 321 | "simplicty" | "simplicity" |
| 321 | "Fix `F` ... be" | "Let `F` ... be" |
| 321 | the star of `σ∗` on the line | superscript |
| 321 | `[f_{u_n}]` as the last entry | `[f_{u_k}]` |
| 321 | `[β]^k` | `β^k` |
| 321 | `ν_{(s,t)}` in the definition of `β` | `ν∗_{(s,t)}` |
| 321 | `C` "contain all the clubs" | "be contained in" |
| 322 | a tree on `ω × β` in the proof of 8.8 | `ω × γ` |
| 322 | `∃B ⊆ ℝx ∈ ¬φ^B` | `∃B ⊆ ℝ (x ∈ (¬φ)^B)` |
| 322 | `Ult(V, π∗(μ̄))` | `Ult(V, π∗(μ̄)_z)` |
| 323 | "For the we can" | "For then we can" |
| 323 | `OD^{L(A,R)}` | `OD^{L(A,ℝ)}` |
| 323 | "a tree `ω × γ`" | "a tree on `ω × γ`" |
| 324 | "an well-known", "`= Hom∗`,so" | "a well-known", a space |
| 325 | `η = V_η` | `η = \|V_η\|` |
| 325 | "But the `f ∈ L(B, ℝ∗)`" | "But then" |

## 4. Missing hypotheses

The statements of the table are false without the condition. If only a proof uses an unstated condition, the item is a gap in Section 3.

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Remark 2.6 (E2) | A measurable cardinal that is at least `κ` | Without one, every `κ`-complete measure is principal and every tower of such measures is well-founded. So `Y^ω` is its only `κ`-homogeneous subset, but not every sequence in `Y^ω` is a tower. On paper | [`remark2_6_homogeneous`](../../DerivedModel/Section2/Proposition2_5.lean#L144), hypothesis `hm` |
| Proposition 2.10 (E3) | The measurable cardinal is at least `κ` | Without one, only the whole space is `κ`-homogeneous, and its projection is `Y^ω`. But `{x : x(0) = 0}` is `κ`-weakly homogeneous, see below. On paper | [`proposition2_10`](../../DerivedModel/Section2/WeakHomogeneity.lean#L308), hypothesis `hm` |
| Lemma 2.19, Theorem 2.20 (E6) | `θ ≥ κ` | A countable system of principal measures and a collapse of `θ`, see E6. On paper | [`lemma2_19`](../../DerivedModel/Section2/MartinSolovay.lean#L124), [`theorem2_20`](../../DerivedModel/Section2/MartinSolovay.lean#L196), hypothesis `hκθ` |
| Lemma 7.5 (E23) | `X` is closed under pairs | The union of `HC∗_G` and `HC∗_{G'}` for generic `G`, `G'`, neither containing the other. On paper | [`lemma7_5`](../../DerivedModel/Section7/GenericUltrapower.lean#L250) |
| Lemma 7.5 (E23) | `X ⊆ V_λ` | All sets that are empty or have a counting in some `N[G↾α]`: this set contains `{λ}`. On paper | [`lemma7_5`](../../DerivedModel/Section7/GenericUltrapower.lean#L250) |
| Lemma 7.5 (E23) | `\|V_α\| < λ` for all `α < λ` | `λ = ℶ_ω` in `N`: (1) does not imply (2), since `V_{ω+ω}` has size `λ` and is not in `HC∗_G`. On paper | [`lemma7_5`](../../DerivedModel/Section7/GenericUltrapower.lean#L250) |
| Lemma 7.5 (E23) | `λ > ω` and `X ≠ ∅` | Degenerate: the empty set satisfies (2). For `λ = ω` the set `HC∗_G` is the `HC` of `N`, and its intersection with `V_{ω+ω}` satisfies (2) too. On paper | [`lemma7_5`](../../DerivedModel/Section7/GenericUltrapower.lean#L250) |

In Lemma 7.5 the counting of clause (2) is read for nonempty `y`, since no function maps `ω` onto `∅`.

The weak homogeneity system for `{x : x(0) = 0}` in 2.10: for `s(0) = 0` let `μ_s` be principal at the sequence `⟨s↾1, ..., s⟩`, for other nonempty `s` principal at the sequence `⟨s⟩` of length one, and `μ_∅` principal at `∅`. An infinite tower exists exactly for `x(0) = 0`. In Lean, [`isWHomK_projM`](../../DerivedModel/Section2/WeakHomogeneity.lean#L344) shows that the projections of closed subsets of `Y^ω × ω^ω` are `κ`-weakly homogeneous, and [`IsHomK.eq_funcs_of_no_measurable`](../../DerivedModel/Section2/Closure.lean#L199) that without measurable cardinals the whole space is the only homogeneous set.

Lemma 7.5 is applied in the paper with `λ` a limit of Woodin cardinals of `N`, which satisfies the condition on `|V_α|`.

The Lean statements of the following results have a condition that the paper does not state, and no counterexample without it is claimed.

- Lemma 8.3: one bound for the witnesses of each formula (E29).
- The consequence of Remark 8.4: `V = L(P(ℝ))`, which makes the intended reading of `OD` explicit (E30).
- Theorem 9.2 and the equivalence after it: AD⁺ as the base theory (E35).
- Theorem 7.2, which the paper quotes without proof for every model `M` of AD⁺: the case that all sets of reals of `M` are Suslin and `Θ` is regular in `L(P(ℝ))` is left out. For this case Koellner and Woodin, *Large cardinals from determinacy* (Theorem 8.13), and Larson, *An introduction to AD⁺* (Theorem 3.15), state the converse of the derived model theorem without a proof, and Steel and Trang, *AD⁺, derived models, and Σ₁-reflection* (Remark 4), say that it is not known. The case of singular `Θ` is covered. Lean: [`theorem7_2`](../../DerivedModel/Section7/Theorem7_2.lean#L181).

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 4.5 | `M` is closed under `ω`-sequences | Left out in [`theorem4_5`](../../DerivedModel/Section4/Strong.lean#L93) |
| Remark 4.2 | `U ∈ X` | Left out in [`remark4_2`](../../DerivedModel/Section4/Statements.lean#L106) |
| Lemma 5.1, proof | In the definition of `A(x, y)`: the model `N` coded by `y` satisfies the `Σ₅` consequences of ZFC | Left out in [`CodA`](../../DerivedModel/Section5/TreeProductionSearch.lean#L242) |
| Lemma 5.1 | `σ''X` is a `Σ_n`-elementary submodel of `V`; this clause of generic correctness holds for club many `X` | Left out in [`Correct`](../../DerivedModel/Section5/Defs.lean#L59) |
| Lemma 5.5 | `δ` is Woodin; the proofs use only that the generic ultrapower is well-founded and that `ℚ_{<δ}` has size at most `δ` | Kept in [`lemma5_5_1`](../../DerivedModel/Section5/Homogeneity.lean#L51), [`lemma5_5_2`](../../DerivedModel/Section5/Homogeneity.lean#L85), [`lemma5_5_claim`](../../DerivedModel/Section5/Homogeneity.lean#L60), [`lemma5_5_3`](../../DerivedModel/Section5/Homogeneity.lean#L162), as in the paper |
| Corollary 5.6(1) for weak homogeneity systems (p. 301) | The measures form a weak homogeneity system in `V[G]` | Left out in [`corollary5_6_1_weak`](../../DerivedModel/Section5/Corollary5_6.lean#L63) |
| Remark 6.2, for the extension by a Cohen real | `λ` is a limit of Woodin cardinals | Left out in [`remark6_2`](../../DerivedModel/Section6/Statements.lean#L48) |
| Lemma 7.4, Claim 4 | `δ` is a successor Woodin cardinal; a Woodin cardinal below `λ` is enough | [`claim7_4_4`](../../DerivedModel/Section7/Lemma7_4Claim4.lean#L395) is stated for every Woodin cardinal below `λ` |
| Lemma 8.8 | The elements of `Y` are countably complete measures; the homogeneity systems over `Y` have this property | Kept in [`lemma8_8`](../../DerivedModel/Section8/Lemma8_8.lean#L171), as in the paper |

## 6. How the formalization reads the paper

### Setting

- *Universes.* The universe `V` of the paper is a structure for the language of set theory that satisfies ZF or ZFC (`IsZF V`, `IsZFC V`). Separation and replacement hold for the first-order formulas with parameters. The membership relation can be ill-founded, and `ω`, finite sequences, ordinals and trees are those of the model. The theorems for transitive models are special cases.
- *Generic extensions.* A generic filter is a subset of the poset outside `V`, and `V[G]` is another model with an embedding of `V` as a transitive class. Statements about generic extensions are made for countable `V`, where every condition belongs to a generic filter. A clause "in all generic extensions by posets of size less than `κ`" then says the same as the corresponding clause on the forcing relation.
- *Theorems of ZFC.* A sentence that holds in all countable models of ZFC is a consequence of ZFC (`models_of_countable`). By the forcing theorem a statement about all generic extensions of `V` is a sentence about `V`. So the restriction to countable models loses nothing for the statements of the paper that are sentences about `V`. A claim about consistency is stated for models: [`exists_model_adr`](../../DerivedModel/Section9/Theorem9_3.lean#L185) turns a countable model with the large cardinals of Theorem 9.3 into a countable model of `ZF + AD_ℝ`.
- *Classes.* A class is a definable predicate with parameters, and an elementary embedding of the universe is a definable operation that preserves every formula ([`ClassEmb`](../../palomar/DerivedModel/Challenge.lean#L802)). Elementarity is stated with the satisfaction relation of the structure, so it is one statement and not a scheme.

### Definitions

- *Measures.* `meas κ Z` is the paper's `meas_κ(Z)`, the set of the `κ`-additive ultrafilters on `Z^{<ω}`, and `meas₁ Z` is `meas(Z)`, with countable additivity. In a model of AD the same definitions are used. `HomLt λ Y` is the intersection of the `Hom_κ` for the ordinals `κ < λ`, which is `Hom_{<λ}` of the paper for limit cardinals `λ`.
- *Weakly homogeneous trees.* [`IsWHVia`](../../DerivedModel/Section2/Defs.lean#L174) is Definition 2.11 as printed, with an injective system. [`IsWHTree`](../../DerivedModel/Section2/Defs.lean#L187) is the condition of Proposition 2.13. The first implies the second ([`IsWHVia.isWHTree`](../../DerivedModel/Section2/WeakHomogeneity.lean#L437)), and the converse fails (E4). For trees, "`κ`-weakly homogeneous" is read as [`IsWHTree`](../../DerivedModel/Section2/Defs.lean#L187), which is what the proofs of the paper use. For sets of reals the two notions agree ([`isWHomK_iff_exists_tree`](../../DerivedModel/Section2/WeakHomogeneity.lean#L415)).
- *Absolute complements.* `AbsCompl κ X Y Z T U` speaks about the generic extensions of `V` by posets of size less than `κ`. `Continues κ G A B` says that `B` is `A^{V[G]}`.
- *Ultrapowers.* The ordinals `[f]_μ` in the Martin-Solovay tree are ranks in the internal well-founded order of the functions modulo `μ`, so no class ultrapower is formed.
- *Woodin cardinals.* `IsWoodin δ` uses elementary embeddings `V_θ → N` with `N` transitive, which are sets of the model.
- *Strong cardinals.* In `WitnessesStrong κ λ M J` the operation `J` is an elementary embedding of `V` in a transitive class `M` with critical point `κ`, `λ < J(κ)` and `V_λ ⊆ M`. The paper does not define "`λ`-strong". The clause `λ < J(κ)` is part of the usual definition and is used in the proof of Theorem 4.5. `IsStrongCard κ` asks this for arbitrarily large `λ`, and `IsLtStrong λ κ`, the "`<λ`-strong" of Theorem 9.3, asks it for every `η < λ`. For a limit `λ` of inaccessible cardinals neither the clause `η < J(κ)` nor the definability of the embedding restricts the second notion ([`StrongAt.exists_witnessesStrong`](../../DerivedModel/Section9/Theorem9_3Extender.lean#L443)).
- *Generic correctness.* [`Correct`](../../DerivedModel/Section5/Defs.lean#L59) in Lemma 5.1 leaves out one clause of the paper, which holds for club many hulls (Section 5).
- *Suslin sets and `Θ`.* A set of reals is Suslin if it is the projection of a tree on `ω × α` for some ordinal `α`. `SCS` is "Suslin and co-Suslin". `IsTheta θ` says that `θ` is the least ordinal, not `0`, that is not an image of the reals.
- *AD⁺.* [`ADPlus`](../../palomar/DerivedModel/Challenge.lean#L753) has the clauses of p. 305: AD, dependent choice for relations on the reals, Ordinal Determinacy, and `∞`-Borel codes for all sets of reals. Ordinal Determinacy is about the games on every nonzero `λ < Θ` with the payoff `f⁻¹(A)`, for continuous `f : λ^ω → ω^ω` and `A ⊆ ℝ`. `ADR` is the determinacy of the games on the reals.
- *Pointclasses.* `IsSigma21 A U` says that for some formula `φ` a real `x` is in `U` if and only if `(HC, ∈, A, B) ⊨ φ[x]` for some `B ⊆ ℝ`. No parameters are allowed besides the predicate `A`. The paper does not define `Σ²₁(A)`; Theorem 8.1 speaks of lightface collections, and the proof of Lemma 8.2 uses definitions from ordinals only. [`not_scaleProperty_real_parameters`](../../DerivedModel/Section8/Lemma8_2RealParameters.lean#L215) treats the reading with real parameters. [`HasScale21`](../../DerivedModel/Section8/Defs.lean#L54) asks that the relations `≤∗` and `<∗` of the scale are `Σ²₁(A)` uniformly in the index of the norm. A set of triples `(n, x, y)` is coded by one set of reals.
- *Ordinal definability.* `IsOD P z` says that `z` is definable in the model from ordinals and `P`. `ODIn B P z` is the paper's `z ∈ OD_{L(B,ℝ)}(P)`, and it includes that `P` belongs to `L(B, ℝ)`. The relation `R` of Lemma 9.4 therefore ranges over the models `L(B, ℝ)` that contain `A`. In the consequence of Remark 8.4 the word `OD` is meant in `L(P(ℝ))` (E30).
- *Truth in `HC`.* [`HCSat`](../../DerivedModel/Basic/HCStructure.lean#L47) is truth in `(HC, ∈, A₀, ..., A_k)`. The language `L∗` of Lemma 8.8 is given by formulas about reals (`RF`).
- *The model `M_ω`.* Remarks 6.2 to 6.4 and the beginning of Section 7 are about the minimal model `M_ω`. The statements are proved for every model with the property that the paper takes from `M_ω`: every real is `(Σ²₁)^{Hom_{<λ}}` in a countable ordinal ([`RealsSigHom`](../../DerivedModel/Section6/Defs.lean#L31)).
- *Corollary 4.7.* The hypothesis is that there are `n + 1` strong cardinals that are at most `κ`, and the levels of the projective hierarchy are shifted accordingly. In part (c) the common reals of two extensions are reals of a common inner model. For well-founded `V` it is enough that they have the same digits ([`corollary4_7c_wf`](../../DerivedModel/Section4/StrongCardinals.lean#L339)).

### The derived model in the library and in the Challenge

In the library `Rstar G` and `Homstar G` are sets of the constructed extension `V[G]`, and `DerivedM G` is the class `L(ℝ∗, Hom∗)` in it. The Challenge states the main theorems for an arbitrary generic extension, with definitions that a reader can check without the construction.

- `IsGenExt G W i`: `W` is a model with `V` as a transitive class (`i` is the inclusion) and with `G` as an element, and it is the only transitive class of itself that satisfies ZFC and contains `V` and `G`. Such a `W` exists over a countable `V` ([`exists_genExt`](../../palomar/DerivedModel/Challenge.lean#L901)), and it is unique up to isomorphism over `V` ([`genExt_unique`](../../palomar/DerivedModel/Challenge.lean#L906)).
- [`IsInterm`](../../palomar/DerivedModel/Challenge.lean#L856): `U` is the intermediate model `V[J↾α]`, with its inclusion in `W`.
- [`IsRStar`](../../palomar/DerivedModel/Challenge.lean#L865), [`IsHomStar`](../../palomar/DerivedModel/Challenge.lean#L880): the definitions of `ℝ∗` and `Hom∗` on p. 304, with `λ`-absolutely complemented trees of the intermediate models. The two sets exist and are unique ([`exists_star`](../../palomar/DerivedModel/Challenge.lean#L912)).
- `DM r h` is the class `L(r, h)` of `W`.

| Printed statement | Statement in the Challenge |
| --- | --- |
| Theorem 7.1: (1) `L(ℝ∗, Hom∗) ⊨ AD⁺`; (2) `Hom∗` is the set of the `A ⊆ ℝ∗` that are Suslin and co-Suslin in `L(ℝ∗, Hom∗)` | [`theorem7_1`](../../DerivedModel/Section7/Theorem7_1.lean#L51): for a limit `λ` of Woodin cardinals, `DM r h` is a model of ZF with AD⁺, and `A ∈ h` if and only if `A` is a set of reals of `DM r h` that is Suslin and co-Suslin there. This is (1) and (2) |
| Theorem 9.3: if `λ` is also a limit of `<λ`-strong cardinals, then `P(ℝ∗) ∩ L(ℝ∗, Hom∗) = Hom∗`, and `L(ℝ∗, Hom∗) ⊨ AD_ℝ` | [`theorem9_3`](../../DerivedModel/Section9/Theorem9_3.lean#L168): the sets of reals of `DM r h` are the elements of `h`, and `DM r h` satisfies `ADR`. These are the two printed clauses |
| Theorem 5.3: every `Hom_{<λ}` set has a `Hom_{<λ}` scale | [`theorem5_3`](../../DerivedModel/Section5/Theorem5_3.lean#L183): every `A ∈ Hom_{<λ}` has a scale `ψ` for which the relation "`ψ_n(x) ≤ ψ_n(y)`" of `(n, x, y)`, with `x, y ∈ A`, is in `Hom_{<λ}` as a set of reals ([`scaleRel`](../../palomar/DerivedModel/Challenge.lean#L788)) |

The library proves these forms from the ones for the constructed extension: [`main_exists_star`](../../DerivedModel/MainResults.lean#L209), [`main_theorem7_1`](../../DerivedModel/MainResults.lean#L222), [`main_theorem9_3`](../../DerivedModel/MainResults.lean#L245).

### Corrected statements

A statement of the paper is changed only where the printed one is false or leaves a condition open. Theorem 7.2 is proved with one case left out.

| Result | Statement in Lean | Reason |
| --- | --- | --- |
| Remark 2.6 | [`remark2_6`](../../DerivedModel/Section2/Proposition2_5.lean#L81): a tree that projects, among the towers, to the countably complete ones, with sections of measure one. [`remark2_6_homogeneous`](../../DerivedModel/Section2/Proposition2_5.lean#L144): homogeneity, with a measurable cardinal that is at least `κ` | E2 |
| Theorem 2.7 | [`theorem2_7`](../../DerivedModel/Section2/Proposition2_5.lean#L183): `Y` is nonempty, because a strategy in a game on the empty set is not defined | Degenerate case |
| Proposition 2.10 | [`proposition2_10`](../../DerivedModel/Section2/WeakHomogeneity.lean#L308): the measurable cardinal is at least `κ` | E3 |
| Proposition 2.13, Theorems 4.1 and 4.4, Remark 4.3 | [`isWHTree_omega_iff`](../../DerivedModel/Section2/WeakHomogeneity.lean#L468), [`theorem4_1`](../../DerivedModel/Section4/Statements.lean#L61), [`theorem4_4`](../../DerivedModel/Section4/Statements.lean#L206), [`remark4_3`](../../DerivedModel/Section4/Statements.lean#L140): for the notion [`IsWHTree`](../../DerivedModel/Section2/Defs.lean#L187) | E4 |
| Lemma 2.19, Theorem 2.20 | [`lemma2_19`](../../DerivedModel/Section2/MartinSolovay.lean#L124), [`theorem2_20`](../../DerivedModel/Section2/MartinSolovay.lean#L196): `θ ≥ κ` | E6 |
| Lemma 5.5(2) | [`lemma5_5_2`](../../DerivedModel/Section5/Homogeneity.lean#L85): functions of `V[G]`. [`lemma5_5_2_ground`](../../DerivedModel/Section5/Homogeneity.lean#L147): functions of `V` suffice for values in `V` | E18 |
| Theorem 7.2 | [`theorem7_2`](../../DerivedModel/Section7/Theorem7_2.lean#L181): without the case that all sets of reals are Suslin and `Θ` is regular in `L(P(ℝ))` | Section 2 |
| Lemma 7.5 | [`lemma7_5`](../../DerivedModel/Section7/GenericUltrapower.lean#L250): `X ⊆ V_λ` is closed under pairs, `∅ ∈ X`, `λ` is uncountable, and `\|V_α\| < λ` for all `α < λ`; the first clause of (2) has a generic filter `h ∈ X` with `y ∈ N[h]` | E23 |
| Lemma 8.2 | [`lemma8_2`](../../DerivedModel/Section8/Lemma8_2.lean#L146): for `A = ∅`. [`lemma8_2_relative`](../../DerivedModel/Section8/Lemma8_2.lean#L171): relative to a homogeneity system for `A` | E28 |
| Lemma 8.3 | [`lemma8_3`](../../DerivedModel/Section8/Lemma8_3.lean#L63): for each formula one set of reals bounds the witnesses. [`lemma8_3_adPlus`](../../DerivedModel/Section8/Lemma8_3ADPlus.lean#L48): no such condition under AD⁺ | E29 |
| Remark 8.4, consequence | [`remark8_4_od`](../../DerivedModel/Section8/Remark8_4.lean#L101): `V = L(P(ℝ))` | E30 |
| Theorem 9.2 and the equivalence after it | [`theorem9_2`](../../DerivedModel/Section9/Theorem9_1.lean#L115), [`adr_iff_suslin`](../../DerivedModel/Section9/Theorem9_1.lean#L128): the base theory is AD⁺ | E35 |

## 7. Departures from the paper's proofs

The formal proofs follow the printed ones, except at the steps of this table. Where the paper has no proof, as for Theorems 7.2 and 8.1, Remarks 6.4 and 8.4 and Footnote 7, Section 2 names the source or the docstring gives the argument. A departure is made only where the printed step does not hold or has a gap that cannot be closed along its lines, or where it has no meaning for the models of Section 6.

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Proposition 2.5 ([`proposition2_5`](../../DerivedModel/Section2/Proposition2_5.lean#L55)) | The condition for `(s, u) ∈ T` is imposed at `dom s` | It is imposed at every `m ≤ dom s` | The printed set is not closed under restrictions | E1 |
| Remark 2.6 ([`remark2_6`](../../DerivedModel/Section2/Proposition2_5.lean#L81), [`remark2_6_homogeneous`](../../DerivedModel/Section2/Proposition2_5.lean#L144)) | The identity function is the homogeneity system | A tree is built by the construction of Proposition 2.5 inside the closed set of the towers. For the homogeneity a measurable cardinal gives ill-founded towers outside it | The identity is not a homogeneity system: its measures have the wrong dimension, and a sequence that is not a tower has no measures | E2 |
| Lemma 2.19 ([`lemma2_19`](../../DerivedModel/Section2/MartinSolovay.lean#L124)) | The relation `R` compares pairs `(k, u)` by the length and by extension | `R` also asks that the measures project to each other and that all restrictions lie in the chosen sets | The printed `R` can be ill-founded | E7 |
| Remark 3.2 ([`remark3_2`](../../DerivedModel/Section3/Closure.lean#L42)) | The complement is homogeneous by the system of Remark 2.6 | The measure at a tower is transferred to the length of the tower, and sequences that are not towers get countably complete towers | The system of Remark 2.6 is not a homogeneity system | E2 |
| Theorem 3.6 ([`theorem3_6_trees`](../../DerivedModel/Section3/Closure.lean#L108)), base case | The induction starts at `Σ¹₁` formulas, with the given trees for `A` | It starts at the atomic formulas; the sets for these and for conjunctions are in `Hom_{<λ}`, and Lemma 3.5 applies | The trees for `A` do not settle `Σ¹₁` formulas in `A` | E9 |
| Theorem 3.6, quantifier step | Theorem 2.20 is applied to the tree `S` | It is applied to the tree of Proposition 2.12 for the same system, and Lemma 3.5 compares the two trees ([`IsWHTree.isAbsCompl`](../../DerivedModel/Section2/MartinSolovay.lean#L211)) | `S` need not be weakly homogeneous via its system | E4 |
| Theorem 3.7 ([`theorem3_7`](../../DerivedModel/Section3/Closure.lean#L158)) | Determinacy of all sets that are projective in `A₀` | `κ₀` is above enough Woodin cardinals for the games of Martin's proof, and each set is compared with the next one and with its complement ([`IsLimWoodin.exists_wadge`](../../DerivedModel/Section3/ClosureWadge.lean#L288)) | The homogeneity of `A₀` for one `κ₀ < λ` need not give projective determinacy in `A₀` | E10 |
| Remark 4.2 ([`remark4_2`](../../DerivedModel/Section4/Statements.lean#L106)) | A sketch with the extender algebra and genericity iterations | A countable elementary submodel contains the countable witness that the proof of Theorem 4.1 gives | The sketch has a gap, reported by Schlutzenberg and Steel | E11 |
| Remark 4.3 ([`remark4_3`](../../DerivedModel/Section4/Statements.lean#L140)) | "Both proofs generalize easily" | The measure `μ_s` is chosen from the closure of `s` under a function on finite sets ([`WoodinData.exists_closure`](../../DerivedModel/Section4/WoodinCountable.lean#L359)) | For uncountable `Y` the claim in the proof of Theorem 4.1 covers only points with values in `j''Y` | E12 |
| Theorem 4.4 ([`theorem4_4`](../../DerivedModel/Section4/Statements.lean#L206)) | `κ` reflects `S` | `κ` reflects `S` and the tree | The proof uses that `j(T)` agrees with `T` on `V_λ` | E13 |
| Theorem 4.5 ([`theorem4_5`](../../DerivedModel/Section4/Strong.lean#L93)) | Only `α₀` is bounded in the nodes of the complement | One ordinal bounds all `α_e` | The printed tree is a proper class | E14 |
| Lemma 5.1 ([`lemma5_1`](../../DerivedModel/Section5/TreeProduction.lean#L80)) | `y` codes the hull by an isomorphism; `u_i` has its domain in `i` | `y` codes the hull by a relation whose quotient is the collapse; `u_i` has its values below `i` | The printed `π` need not be one to one, and clause (c) uses the values of `u_i` | E16 |
| Theorem 5.3 ([`theorem5_3`](../../DerivedModel/Section5/Theorem5_3.lean#L183)) | `γ` is a strong limit cardinal of cofinality greater than `δ₂` | `γ` is also larger than the support of the system | The projection of `ms(μ̄, γ)` is the complement only for large `γ` | E20 |
| Corollary 5.6(2) ([`corollary5_6_2`](../../DerivedModel/Section5/Corollary5_6.lean#L146)) | "This follows at once from the last lemma" | Theorem 3.7 gives one cardinal below `λ` at which homogeneity suffices | `j` can be discontinuous at `λ` | E19 |
| Theorem 7.1 ([`theorem7_1`](../../DerivedModel/Section7/Theorem7_1.lean#L51)), clauses of AD⁺ | The theorems of footnotes 10 and 11 are applied in `V[G↾α]` to a set `B ∈ Hom_{<λ}` | They are applied in `L(ℝ∗, Hom∗)` to `B∗`, and Lemma 7.3 brings the result back ([`not_ctr_of_mem_HomLt`](../../DerivedModel/Section7/Theorem7_1ADPlus.lean#L41)) | The theorems are about models of AD | E22 |
| Lemma 7.5 ([`lemma7_5`](../../DerivedModel/Section7/GenericUltrapower.lean#L250)), from (2) to (1) | The next element `y_n` of `X` is generic over `N[G↾α_n]` | The pair of `y_n` and the last filter is in an extension by a filter in `X`. This gives a chain of filters, and `IsChain.exists_collapse` gives `G` along the chain | Two sets that are generic over `N` need not lie in one generic extension of `N` | E23 |
| Sublemma 7.7 ([`sublemma7_7`](../../DerivedModel/Section7/GenericUltrapower.lean#L283)) | The chain preserves the hull below the supremum of the smaller Woodin cardinals | It preserves the hull up to a level above the rank of `b` and above every smaller Woodin cardinal | The printed level is too low | E24 |
| Lemma 7.6 ([`lemma7_6`](../../DerivedModel/Section7/Lemma7_6.lean#L65)) | The hull is taken in `V_{α+ω}` | It is taken in a stage that is elementary in the universe; such a stage exists in an elementary extension ([`exists_towerHull`](../../DerivedModel/Section7/Lemma7_6Hull.lean#L201)) | The collapse has to be a model of ZFC for Lemma 7.5 and Corollary 5.6 | E25 |
| Lemma 7.6, transfer to `V` | `Σ¹₁` correctness, for all clauses together | `Σ¹₁` absoluteness for an explicit countable system of clauses. The clause on `Hom∗` is proved after the transfer, by the paper's argument | The universe can be ill-founded | Representation |
| Lemma 7.4 ([`lemma7_4_case1_claim_collapse`](../../DerivedModel/Section7/Lemma7_4Collapse.lean#L210), [`IsRestr.exists_symPair`](../../DerivedModel/Section7/Lemma7_4Compare.lean#L270)) | Lemma 7.5 gives a filter over `V` with the same `ℝ∗` | The construction of Lemma 7.5 is applied directly, by `IsChain.exists_collapse` | Lemma 7.5 is about a countable transitive set `N`, and here the extension of the universe takes its place | Representation |
| Lemmas 8.2 and 8.3 ([`lemma8_2`](../../DerivedModel/Section8/Lemma8_2.lean#L146), [`lemma8_3`](../../DerivedModel/Section8/Lemma8_3.lean#L63)) | The first norm of the scale compares trees `T` with `p[T] ⊆ U` | Bounds for the witnesses and for the data come before this norm ([`scaleProperty_of_bounded_trees`](../../DerivedModel/Section8/Lemma8_3.lean#L30)) | One set of reals has to witness `p[T] ⊆ U` for all smaller trees, so that the norm relations are `Σ²₁` | E29 |
| Theorem 8.6 ([`theorem8_6`](../../DerivedModel/Section8/Measures.lean#L92)) | `μ` is defined from the ordinal `[f]_ν` | `[f]_ν` is computed among the functions of the same Wadge rank, and this rank is a further parameter | Dependent choice for the reals does not give the well-foundedness for all functions on the degrees | E31 |
| Lemma 8.7 ([`lemma8_7`](../../DerivedModel/Section8/Measures.lean#L141)) | `F(μ)` is the measure `σ_W` transferred by the partition cardinal | Each coordinate also codes the index of a projection of `μ` in the enumeration of Theorem 8.6. The function of the paper is in [`lemma8_7_bounded`](../../DerivedModel/Section8/Measures.lean#L107) | The printed `F` does not satisfy clause (b) from right to left | E32 |
| Lemma 8.8 ([`lemma8_8`](../../DerivedModel/Section8/Lemma8_8.lean#L171)) | Lemma 8.7 gives a bound for each measure | One bound for all measures of `Z`, by [`lemma8_7_bounded`](../../DerivedModel/Section8/Measures.lean#L107) | The function `σ` needs one `β` for all systems | E33 |
| Theorem 9.3 for `A ≠ ∅` ([`mem_Homstar_of_isSigma21`](../../DerivedModel/Section9/Theorem9_3.lean#L142)) | Lemma 8.2 for `A` gives the tree for `U` | Theorem 8.5 gives a homogeneity system for `A`, and [`lemma8_2_relative`](../../DerivedModel/Section8/Lemma8_2.lean#L171) gives the tree | Lemma 8.2 is false for general `A` | E28, E36 |
| Theorem 9.3 ([`StrongAt.exists_witness`](../../DerivedModel/Section9/Theorem9_3Trees.lean#L194)) | The collapse over `M[g][h]` goes up to `λ` | It goes up to `j(λ)` | Elementarity of `j` gives the statement for `j(λ)` | E37 |

Slips and small gaps that the formal proofs repair within the printed argument are not in the table: E5, E8, E15, E17, E27 and E34.

Differences of form in the proof of Lemma 8.8, with the same argument: the induction runs over systems on `ω` whose real codes the free variables; the atomic formulas define closed relations; a conjunction is a quantifier over a real whose first digit chooses the conjunct, as the paper suggests on p. 320; and the good function `π` is read off at the end.

Several proofs use a result that the paper uses without a citation, for example the equality `Hom_{<λ} = UB_λ`, the closure of `Hom_{<λ}` under continuous preimages, or the description of `Hom∗` by the sets `A∗`. These are not departures. The file [`docs/DerivedModel/route_differences.tsv`](route_differences.tsv) lists them with the reasons.

## 8. What each result depends on

The table comes from [`scripts/Audit.lean`](../../scripts/Audit.lean). It follows the results that the paper states without a
complete proof: Theorems 2.7, 3.1, 7.2, 8.1, 8.5, 9.1 and 9.2 and Remark 8.4. It lists the results whose
proofs use one of them, and stops there: what such a theorem itself uses is in its own row. The results
of the paper that are not in the table use none of them. Every result depends only on the axioms
[`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Remark 3.2 | [`remark3_2`](../../DerivedModel/Section3/Closure.lean#L42) | Theorem 3.1 (Martin, Steel) |
| Corollary 3.3 | [`corollary3_3`](../../DerivedModel/Section3/Theorem3_1.lean#L184) | Theorem 3.1 (Martin, Steel) |
| Corollary 3.4 | [`corollary3_4`](../../DerivedModel/Section3/Closure.lean#L53), [`HomLt.sdiff`](../../DerivedModel/Section3/ClosureHom.lean#L84), [`HomLt.exRl`](../../DerivedModel/Section3/ClosureHom.lean#L101) | Theorem 3.1 (Martin, Steel) |
| Projective determinacy (p. 288) | [`pd_of_isLimWoodin`](../../DerivedModel/Section3/Closure.lean#L59) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Projective determinacy in extensions (p. 288) | [`pd_ext`](../../DerivedModel/Section3/Closure.lean#L64) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Singletons in `Hom_{<λ}` (p. 289) | [`HomLt.singleton`](../../DerivedModel/Section3/ClosureHom.lean#L175) | Theorem 3.1 (Martin, Steel) |
| Codes of sequences in `Hom_{<λ}` (p. 289) | [`exists_code_HomLt`](../../DerivedModel/Section3/Closure.lean#L76), [`HomLt.exists_code`](../../DerivedModel/Section3/ClosureHom.lean#L180), [`exists_isExtn_sct`](../../DerivedModel/Section3/ClosureTransfer.lean#L55) | Theorem 3.1 (Martin, Steel) |
| The trees for formulas in the proof of Theorem 3.6 (p. 289) | [`theorem3_6_trees`](../../DerivedModel/Section3/Closure.lean#L108), [`hasTrees_real`](../../DerivedModel/Section3/ClosureReal.lean#L241) | Theorem 3.1 (Martin, Steel) |
| Theorem 3.6 | [`theorem3_6`](../../DerivedModel/Section3/Closure.lean#L125), [`IsExtn.hcSat_iff`](../../DerivedModel/Section3/ClosureTransfer.lean#L170) | Theorem 3.1 (Martin, Steel) |
| Theorem 3.6 for finitely many sets (p. 289) | [`theorem3_6_params`](../../DerivedModel/Section3/Closure.lean#L139) | Theorem 3.1 (Martin, Steel) |
| Theorem 3.7 | [`theorem3_7`](../../DerivedModel/Section3/Closure.lean#L158) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| `Hom_{<λ} = UB_λ` (p. 288) | [`homLt_eq_uBk`](../../DerivedModel/Section4/Statements.lean#L173) | Theorem 3.1 (Martin, Steel) |
| Theorem 5.3 | [`theorem5_3`](../../DerivedModel/Section5/Theorem5_3.lean#L183) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Corollary 5.6, part (2) | [`corollary5_6_2`](../../DerivedModel/Section5/Corollary5_6.lean#L146) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Theorem 6.1 | [`theorem6_1`](../../DerivedModel/Section6/Correctness.lean#L232), [`exists_UR_iff_ext`](../../DerivedModel/Section6/RealCorrectness.lean#L42) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Remark 6.3 | [`remark6_3`](../../DerivedModel/Section6/Statements.lean#L62) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Remark 6.4 | [`not_isUBk_realLt`](../../DerivedModel/Section6/OrderAbsoluteness.lean#L59), [`remark6_4`](../../DerivedModel/Section6/Statements.lean#L71) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Remark 6.4, necessity of correctness | [`remark6_4_necessary`](../../DerivedModel/Section6/Statements.lean#L104) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| A wellorder of the reals in `L(ℝ, Hom_{<λ})` (p. 304) | [`exists_wellorder_of_realsSigHom`](../../DerivedModel/Section6/Statements.lean#L128) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Failure of AD in `L(ℝ, Hom_{<λ})` (p. 304) | [`not_ad_of_realsSigHom`](../../DerivedModel/Section6/Statements.lean#L136) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Remark 6.6, the example of a measurable cardinal | [`remark6_6_sharp`](../../DerivedModel/Section6/Remark6_6.lean#L79) | Theorem 3.1 (Martin, Steel) |
| Remark 6.6, generic absoluteness | [`remark6_6_implication`](../../DerivedModel/Section6/Remark6_6.lean#L145) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Remark 6.6 | [`remark6_6`](../../DerivedModel/Section6/Remark6_6.lean#L158) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Remark 6.6, the reduction as a map on formulas | [`remark6_6_reduction`](../../DerivedModel/Section6/Remark6_6.lean#L199) | Theorem 3.1 (Martin, Steel) |
| Remark 6.6, one formula for the truth in `L(ℝ)` | [`remark6_6_truth`](../../DerivedModel/Section6/Remark6_6.lean#L173) | Theorem 3.1 (Martin, Steel) |
| The sets `A∗` (p. 305) | [`mem_Homstar_iff_exists_isStar`](../../DerivedModel/Section7/Reflection.lean#L74) | Theorem 3.1 (Martin, Steel) |
| Footnote 7 | [`footnote7`](../../DerivedModel/Section7/Footnote7.lean#L47) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Lemma 7.3 | [`hcSat_star_iff`](../../DerivedModel/Section7/Reflection.lean#L149), [`lemma7_3`](../../DerivedModel/Section7/Reflection.lean#L208) | Theorem 3.1 (Martin, Steel) |
| Theorem 7.1 | [`theorem7_1`](../../DerivedModel/Section7/Theorem7_1.lean#L51) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Theorem 7.2 | [`theorem7_2`](../../DerivedModel/Section7/Theorem7_2.lean#L181) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel), Theorem 8.5 (Martin), Theorem 9.1 (Martin, Woodin) |
| The model of Theorem 7.2 in a generic extension (p. 305) | [`theorem7_2_extension`](../../DerivedModel/Section7/Theorem7_2.lean#L110), [`theorem7_2_extension_singular`](../../DerivedModel/Section7/Theorem7_2Singular.lean#L99) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel), Theorem 8.5 (Martin), Theorem 9.1 (Martin, Woodin) |
| Lemma 7.6 | [`lemma7_6`](../../DerivedModel/Section7/Lemma7_6.lean#L65), [`TowerStage.π_incl₂`](../../DerivedModel/Section7/Lemma7_6Systems.lean#L188) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| `AD⁺` in the models `L(C, ℝ∗)` (p. 312) | [`adPlus_LCD`](../../DerivedModel/Section7/Lemma7_4Models.lean#L163) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Lemma 7.4 | [`lemma7_4`](../../DerivedModel/Section7/Lemma7_4.lean#L29) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Corollary 7.8 | [`corollary7_8`](../../DerivedModel/Section7/Lemma7_4.lean#L42) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Theorem 8.1 | [`theorem8_1`](../../DerivedModel/Section8/Theorem8_1.lean#L71) | Theorem 8.5 (Martin) |
| Lemma 8.2 | [`lemma8_2`](../../DerivedModel/Section8/Lemma8_2.lean#L146) | Theorem 8.5 (Martin) |
| Lemma 8.2, relative form | [`lemma8_2_relative`](../../DerivedModel/Section8/Lemma8_2.lean#L171) | Theorem 8.5 (Martin) |
| Lemma 8.2, form for sets that code their system | [`lemma8_2_coded`](../../DerivedModel/Section8/Lemma8_2.lean#L115) | Theorem 8.5 (Martin) |
| The counterexample of Goldberg and Hathaway in derived models (E28) | [`derivedM_not_scaleProperty_coOD`](../../DerivedModel/Section8/Lemma8_2CounterexampleDerived.lean#L45) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| The countable counterexample to Lemma 8.2 in derived models (E28) | [`derivedM_not_scaleProperty_countable`](../../DerivedModel/Section8/Lemma8_2CounterexampleDerived.lean#L62) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| The scale property in derived models (p. 315) | [`derivedM_scaleProperty`](../../DerivedModel/Section8/Lemma8_2.lean#L215) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel), Theorem 8.5 (Martin) |
| Lemma 8.3, under AD⁺ | [`lemma8_3_adPlus`](../../DerivedModel/Section8/Lemma8_3ADPlus.lean#L48) | Theorem 8.1 (Woodin), Theorem 8.5 (Martin) |
| Remark 8.4 | [`remark8_4`](../../DerivedModel/Section8/Remark8_4.lean#L76) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel), Theorem 8.5 (Martin), Theorem 9.1 (Martin, Woodin) |
| Remark 8.4, consequence for OD | [`remark8_4_od`](../../DerivedModel/Section8/Remark8_4.lean#L101) | Remark 8.4 (Woodin) |
| Theorem 9.1 | [`theorem9_1`](../../DerivedModel/Section9/Theorem9_1.lean#L67) | Theorem 8.5 (Martin) |
| `AD_ℝ` and Suslin sets (p. 324) | [`adr_iff_suslin`](../../DerivedModel/Section9/Theorem9_1.lean#L128) | Theorem 9.1 (Martin, Woodin), Theorem 9.2 (Woodin) |
| `AD_ℝ` in derived models (p. 324) | [`adr_derivedM_iff`](../../DerivedModel/Section9/Theorem9_3.lean#L46) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel), Theorem 9.1 (Martin, Woodin), Theorem 9.2 (Woodin) |
| `L(ℝ∗, Hom∗) = L(B, ℝ∗)` (p. 324) | [`derivedM_eq_inL`](../../DerivedModel/Section9/Theorem9_3.lean#L55) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Corollary 9.5 | [`corollary9_5`](../../DerivedModel/Section9/Theorem9_3.lean#L66) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel) |
| Theorem 9.3 | [`theorem9_3`](../../DerivedModel/Section9/Theorem9_3.lean#L168) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel), Theorem 8.5 (Martin), Theorem 9.1 (Martin, Woodin) |
| The consistency strength of `AD_ℝ` (p. 324) | [`exists_model_adr`](../../DerivedModel/Section9/Theorem9_3.lean#L185) | Theorem 2.7 (Martin), Theorem 3.1 (Martin, Steel), Theorem 8.5 (Martin), Theorem 9.1 (Martin, Woodin) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each formal proof uses with those
that the paper's proof cites, which [`docs/DerivedModel/paper_routes.tsv`](paper_routes.tsv) lists. Every proof uses the
results that the paper's proof cites, except for the differences in
[`docs/DerivedModel/route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

*Results of others that the paper mentions.*

- The theorem of Windszus, a stronger form of Proposition 2.5 (p. 283).
- Martin's theorem that `AD_ℝ` implies that every tree on `ω × κ` is weakly homogeneous (p. 290). It is the historical origin of Section 4.
- The case of Theorem 7.2 in which all sets of reals of `M` are Suslin and `Θ` is regular in `L(P(ℝ))` (p. 305). Section 2 has the reasons. The equivalence that the paper draws from Theorems 7.1 and 7.2, between the pointclasses of the Suslin and co-Suslin sets of models of AD⁺ and those of derived models, follows from [`theorem7_1`](../../DerivedModel/Section7/Theorem7_1.lean#L51) and [`theorem7_2`](../../DerivedModel/Section7/Theorem7_2.lean#L181) outside this case.
- The generalized derived model of footnote 9, and Woodin's theorem that the generalized derived models are the models of AD⁺ (p. 305). The definition has a question mark in the paper, and the paper has no proof.
- The converse of the consistency result: the consistency of `ZF + AD_ℝ` implies that of ZFC with a cardinal `λ` as in Theorem 9.3 (p. 324). The paper announces it without a proof. The direction that the paper proves is [`exists_model_adr`](../../DerivedModel/Section9/Theorem9_3.lean#L185). Section 10 names a published proof of the converse.

*Inner model theory.* The library has no theory of mice.

- The facts about `M_ω` in Remark 6.2 (p. 303): the iteration strategies of its countable levels are in `Hom_{<λ}`, and so every real of `M_ω` is `(Σ²₁)^{Hom_{<λ}}` in a countable ordinal. The second fact is the hypothesis [`RealsSigHom`](../../DerivedModel/Section6/Defs.lean#L31) of the theorems for Remarks 6.2 to 6.4 and for the beginning of Section 7: [`remark6_2`](../../DerivedModel/Section6/Statements.lean#L48), [`remark6_3`](../../DerivedModel/Section6/Statements.lean#L62), [`remark6_4`](../../DerivedModel/Section6/Statements.lean#L71), [`remark6_4_necessary`](../../DerivedModel/Section6/Statements.lean#L104), [`exists_wellorder_of_realsSigHom`](../../DerivedModel/Section6/Statements.lean#L128), [`not_ad_of_realsSigHom`](../../DerivedModel/Section6/Statements.lean#L136). The consistency claim of Remark 6.4, that a `(Σ²₁)^{Hom_{<λ}}` set can be outside `Hom_{<λ}`, rests on the same fact.
- The second statement of Remark 6.2, on `ω₁`-iteration strategies for the mice that contain a given real.
- Remark 6.5, which generalizes the preceding remarks to other mice and states a guess about superstrong cardinals (p. 304).
- "This much generic absoluteness fails in `M_ω`" (Remark 6.6). [`remark6_6_fails`](../../DerivedModel/Section6/AbsolutenessFails.lean#L83) proves this for every model in which each real is ordinal definable in `L(ℝ)`. That `M_ω` has this property is not proved.
- The derived model of `M_ω` is `L(ℝ∗)`, with `Hom∗ = (Δ²₁)^{L(ℝ∗)}` (p. 323).

*Remarks without a precise statement or a proof.*

- That many consequences of being Suslin in a larger model of AD are theorems of AD⁺ (p. 305).
- The remark on a systematic correspondence between the large cardinals of `V` and the determinacy of the derived model (p. 323).
- The sketch of a proof of Theorem 4.1 with the extender algebra in Remark 4.2, with its refinement by a provable form of iterability (pp. 291 f.), and the claim of Remark 4.3 for this second proof. The sketch has a gap (E11). What the remark claims about the measures in a countable hull is [`remark4_2`](../../DerivedModel/Section4/Statements.lean#L106).
- The suggestion that partial homogeneity systems would remove the measurable cardinal from Proposition 2.10 (p. 284).
- In Remark 6.6: that large cardinals beyond infinitely many Woodin cardinals give more sets in `Hom_{<λ}` (p. 304), of which [`remark6_6_sharp`](../../DerivedModel/Section6/Remark6_6.lean#L79) proves the example of a measurable cardinal above `λ`; that stronger large cardinals give reductions for stronger languages, and the consequence of the `Ω`-conjecture. The reduction of the theory of `L(ℝ)` to the `(Σ²₁)^{Hom_{<λ}}` truths is [`remark6_6_reduction`](../../DerivedModel/Section6/Remark6_6.lean#L199), as a map on formulas. The computability of this map is not part of the statement.
- That `Ult(V, G)` can be ill-founded for a generic `G ⊆ ℚ_{<λ}` (p. 308). The proof of Theorem 7.1 avoids the question by Lemma 7.6.
- That the relation `X = Y^♯` is `Π¹₁` (p. 313). Read for all sets of reals this is false, by the argument in E26. The proof uses only that one formula defines the relation, which is [`exists_formula_isSharp`](../../DerivedModel/Sharp/Formula.lean#L94).
- Footnotes 22 and 23, on a proof of Lemma 8.8 through an iteration and on the use of AD in its steps (p. 320).
- Footnote 16 and the other remarks on the history of the results.

The questions that the paper leaves open, the closure of `Hom_κ` under unions (p. 282) and the additional axioms of AD⁺ (footnote 8), are in Section 11.

## 10. The paper in the literature

The search was made on 26 December 2026, on arXiv, Crossref, the web, the pages of the authors and
the Internet Archive. It covers the works that prove or claim something about a statement of the
paper, and every correction that was found. Works that only cite the paper as a reference for
standard facts are left out. Where a source could not be opened, the entry says what it rests on.

*Numbering.* The author's [web version](https://math.berkeley.edu/~steel/papers/dm.pdf) of 29 May
2008 numbers the sections from 0. Its Lemma 7.2 is Lemma 8.2 of the published paper, and its
Remark 3.2 is Remark 4.2. Many later works cite the published volume with the numbers of the web
version. Quotations below keep the numbers of their source, with the published number after them.

### Before the paper

The paper presents a theorem of Woodin and says so in its first sentence. It dates the theorem to
the middle of the 1980s and says that it had been treated only in informal lecture notes (p. 280).
The results that its proofs use are described in Section 2.

**Homogeneous trees.**

- The notion is implicit in Martin's proof that a measurable cardinal gives the determinacy of
  analytic games ([Fund. Math. 66, 1970](https://doi.org/10.4064/fm-66-3-287-291)). It was first
  isolated by Martin and Kechris.
- Martin and Solovay construct the tree for the complement of a weakly homogeneous tree
  ([Ann. of Math. 89, 1969](https://doi.org/10.2307/1970813)).
- Feng, Magidor and Woodin isolate the universally Baire sets
  ([MSRI Publ. 26, 1992](https://doi.org/10.1007/978-1-4613-9754-0_15)).
- Under determinacy, Kechris builds homogeneous trees for projective sets from partition relations
  ([LNM 839, 1981](https://resolver.caltech.edu/CaltechAUTHORS:20130531-110245492)).

The attributions to Martin, Kechris, Solovay, Feng, Magidor and Woodin are those of Steel's
introduction to Part I of the first volume of the Cabal Seminar
([2008](https://doi.org/10.1017/cbo9780511546488.002), read in the [author's version of
2006](https://math.berkeley.edu/~steel/papers/cbl.sept06.pdf)).

**Determinacy from large cardinals.**

- Martin and Steel prove projective determinacy from Woodin cardinals. They announce it in
  [PNAS 85, 1988](https://pmc.ncbi.nlm.nih.gov/articles/PMC282021/) and prove it in
  [J. Amer. Math. Soc. 2, 1989](https://doi.org/10.1090/s0894-0347-1989-0955605-x). Their theorem
  on complements of weakly homogeneous sets is Theorem 3.1 of the paper.
- Woodin shows that, if there is a supercompact cardinal, then every set of reals in L(ℝ) is the
  projection of a weakly homogeneous tree. With the theorem of Martin and Steel, L(ℝ) satisfies AD
  ([PNAS 85, 1988](https://pmc.ncbi.nlm.nih.gov/articles/PMC282022/)).
- Neeman's handbook chapter (listed below) attributes to Woodin the proof of AD in L(ℝ) from
  infinitely many Woodin cardinals with a measurable cardinal above them, by stationary tower
  forcing.
- Neeman announces another proof of determinacy in L(ℝ) ([Bull. Symbolic Logic 1,
  1995](https://doi.org/10.2307/421159), read in the
  [abstract](https://www.math.ucla.edu/~ineeman/optimal.htm)). Steel's note of 2007, described
  below, dates Neeman's iterations that make reals generic to the middle of the 1990s. They need
  less iterability than Woodin's, and they take the place of the stationary tower.

**The derived model theorem.** Steel dates Woodin's proof to "perhaps 1986 or 1987" in the
[note of 2007](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf). That note
also reports a proof of the case L(ℝ*) by the author, from the early 1990s, with fine structural
mice and without the stationary tower.

**Homogeneity and AD_ℝ.**

- Theorem 8.5, that under AD the homogeneously Suslin sets are the Suslin and co-Suslin sets, is a
  theorem of Martin. Its proof is in Martin and Steel,
  [*The tree of a Moschovakis scale is homogeneous*](https://doi.org/10.1017/cbo9780511546488.021)
  (Cabal Seminar, Vol. I, 2008).
- Section 4 of the paper derives its method from Martin's proof that AD_ℝ makes every tree on
  ω × κ weakly homogeneous, and calls this proof unpublished. Page 324 calls Theorems 9.1 and 9.2
  unpublished. The paper does not mention Martin and Woodin,
  [*Weakly homogeneous trees*](https://doi.org/10.1017/cbo9780511546488.022), printed in the same
  volume as its own reference [7], a year before the paper. That article could not be opened.
  Larson's book of 2023 (below) gives Theorem 9.1 as a theorem that Martin and Woodin proved
  independently, and says that its section on weakly homogeneous trees overlaps with the article.

**What the paper adds.** The main theorems are older than the paper. What it adds is a connected
written proof of them: the tree production lemma, the reflection to Hom_{<λ} sets (Lemma 7.4), the
scale property of Σ²₁ in derived models, and AD_ℝ from cardinals that are limits of Woodin cardinals
and of <λ-strong cardinals. It credits to its author Theorem 5.3, Lemma 8.7, Lemma 8.8 and the
argument for Lemma 7.6, and it gives Theorem 3.7 and Corollary 5.6 as results of Woodin and the
author, independently.

### Concurrent work

The paper says that it was written in the fall of 2002 and circulated informally. The author's
publications page listed it as "unpublished notes", with a link, on [15 December
2002](https://web.archive.org/web/20021215083914/http://math.berkeley.edu:80/~steel/papers/Publications.html).
The oldest archived file is dated 6 January 2003. Its numbered statements are those of the version
of 2008.

No independent proof of the paper's main theorems was found within a year of these dates. The
closest works are these:

- Martin and Steel, *The tree of a Moschovakis scale is homogeneous*, has the date
  [2 December 2002](https://math.berkeley.edu/~steel/papers/ad.hom.ps). It shares an author with the
  paper and is its source for Theorem 8.5, so it is not independent. This preprint has errors, which
  [`theorem8_5`](../../DerivedModel/Section8/Measures.lean#L73) repairs: the equivalence at the end of p. 3, used on p. 10, fails from left to right,
  and the remark on p. 4 that the empty set does not have measure one fails for a finite code that no
  element of A* extends. The published text was not compared.
- Neeman, *Optimal proofs of determinacy II*
  ([J. Math. Log. 2, November 2002](https://doi.org/10.1142/s0219061302000175)), proves a general
  lemma that derives determinacy from Woodin cardinals. Its
  [abstract](https://www.math.ucla.edu/~ineeman/optimal2.htm), the only part that was read, applies
  the lemma to the classes ⅁^(n)(<ω²-Π¹₁), which lie inside the projective hierarchy, and does not
  mention derived models.
- Larson, *The stationary tower* ([AMS, 2004](https://doi.org/10.1090/ulect/032)), consists of notes
  on a course by Woodin and appeared about a year and a half after the paper was posted. The paper
  says that much of its Sections 2, 3 and 4 is also in Section 3.3 of the book. Steel's note of 2007
  says that the book does not prove the derived model theorem. The book could not be opened.

### Since the paper

#### Corrections

**Lemma 8.2 for a set A as a parameter.** Goldberg and Hathaway, *On (Σ²₁)^uB absoluteness between V
and HOD* (first version [arXiv 2505.01393](https://arxiv.org/abs/2505.01393), 2 May 2025; published
online in [J. Symbolic Logic](https://doi.org/10.1017/jsl.2026.10290), 11 December 2026), say that
the lemma is wrong. Their reference [20] is the paper. Remark 6.2, pp. 19 to 20 of the third arXiv
version, reads in part:

> The Σ²₁ Basis Theorem, without the parameter B is proved in Theorem 7.1 of [20]. It is claimed
> there that the version with the parameter follows by a similar proof. However, unfortunately the
> generalized version stated in Lemma 7.2 of [20] is not right. There it is claimed that we can find
> some A ∈ S that is Δ²₁(B). We will now show a counterexample to this claimed result: […]

- Their counterexample assumes ZF + AD⁺ + AD_ℝ + DC. It takes for B the set of the reals that are
  not in HOD, and for S the collection of the scales on B. They state it against conclusion (2) of
  Lemma 8.2. The same set refutes conclusion (1), because a scale on B with relations in Σ²₁(B)
  would also be ordinal definable.
- Their set works in every model of AD and dependent choice for the reals, so in every derived model,
  since the set of the reals in HOD is countable there ([`not_scaleProperty_coOD`](../../DerivedModel/Section8/Lemma8_2Counterexample.lean#L427)).
- Section 3 has a second counterexample, a countable set none of whose elements is ordinal definable
  from it ([`not_scaleProperty_countable`](../../DerivedModel/Section8/Lemma8_2Counterexample.lean#L462)), and a form with real parameters
  ([`not_scaleProperty_real_parameters`](../../DerivedModel/Section8/Lemma8_2RealParameters.lean#L215)).
- Their Fact 6.1, which they attribute to Woodin, is a corrected form: under AD⁺, a nonempty
  collection that is Σ²₁ in B has a member that is Δ²₁ in a pair of scales on B and its complement.
  They write: "we think that the proof of the fact above is unpublished". [`lemma8_2_relative`](../../DerivedModel/Section8/Lemma8_2.lean#L171) is a
  similar form, with a homogeneity system for the set in place of the scales.
- They add that the false statement is repeated in Theorem A.10(3) of Sargsyan,
  *Hod mice and the mouse set conjecture* ([Mem. Amer. Math. Soc. 236,
  2015](https://doi.org/10.1090/memo/1111)). The memoir could not be opened.

The journal text could not be opened either. The quotation is from the third arXiv version, posted
on 16 November 2026.

Wilson's [thesis](https://www.math.uci.edu/~twilson/thesis.pdf) (Berkeley, 2012) uses the printed
form. The proof of Proposition 3.8.1 (p. 57) says that for A ∈ Hom* the class Σ²₁(A) of the derived
model "is inductive-like; in particular, it has the scale property", and cites the paper for the
facts about derived models. The counterexample applies to this sentence. Whether the
proposition can be proved without it has not been examined here.

**The sketch in Remark 4.2.** Schlutzenberg and Steel, *Stationary tower free homogeneously Suslin
scales* ([arXiv 2406.02727](https://arxiv.org/abs/2406.02727), June 2024, preprint), report a gap in
the proof of Theorem 4.1 that Remark 4.2 sketches with the extender algebra. Their reference [6] is
the paper, their Theorem 1.3 is Theorem 4.1, and B_δ is the extender algebra at δ. Remark 1.4, p. 2:

> In [6, Remark 3.2] there is a sketch of another alleged proof of Theorem 1.3, also stationary
> tower free, in which this sort of iterability is claimed. However, the first author noticed a gap
> in that argument, for which a repair is not obvious.

The sketch says: "In the extender algebra, use only identities induced by T-strong extenders with
critical point above κ." As the authors read it, T and U are subtrees on ω × δ of the given trees, and
project to complements in the extensions by B_δ. The restricted identities give another algebra
B_{T,U,δ}, which depends on T and U, so that "it seems possible that T, U do not project to
complements in extensions by B_{T,U,δ}, which breaks the argument". They give no example of a failure.
They name a further issue, with the least δ that is Woodin in the model built from the trees. In the
proof of their Lemma 2.3 they avoid the problem with other trees. By their Remark 1.7, Schlutzenberg
noticed it and told Steel about it in 2017.

The gap does not concern the given trees of Theorem 4.1, the proof of that theorem that the paper
prints, or the claim of the remark on the measures in a countable hull, which [`remark4_2`](../../DerivedModel/Section4/Statements.lean#L106) derives
from that proof. Section 3 lists it.

**The converse consistency result on p. 324.** The paper says that its author has proved that AD_ℝ
is equiconsistent with a limit of Woodin cardinals and of <λ-strong cardinals. The version of
January 2003 says "Woodin has shown" at this place. Müller (below) writes that approximations to the
converse are due to Woodin, and the full converse to Steel, using Woodin's work.

No erratum by the author was found, and no remark in a later work on Lemma 2.19, Theorem 2.20,
Lemma 7.5 or Lemma 8.3.

#### Other proofs of the paper's results

- Steel, *A stationary-tower-free proof of the derived model theorem* ([Contemp. Math. 425,
  2007](https://doi.org/10.1090/conm/425/08113)), proves Theorem 7.1 with iteration trees and
  genericity iterations. On Woodin's stronger version he writes: "We do not know whether our proof
  here gives that stronger result as well." Schlutzenberg and Steel point out that the proof "still
  made implicit use of the stationary tower", through Theorem 5.3.
- Schlutzenberg and Steel (the preprint above) claim a proof of Theorem 5.3 without the stationary
  tower, which would remove this last use.
- Zhou, [*A complete stationary-tower-free proof of the derived model
  theorem*](https://dmg.tuwien.ac.at/sandramueller/documents/MScTheses/Zhou.pdf) (notes of a research
  project supervised by S. Müller, 2025, unpublished), writes out the details of Steel's note.
- Neeman, *Determinacy in L(ℝ)* ([Handbook of Set Theory,
  2010](https://doi.org/10.1007/978-1-4020-5764-9_23)), gives a self-contained proof of AD in L(ℝ)
  without the stationary tower. It refers to the paper for the derived model theorem.
- Steel and Trang, [*AD⁺, derived models, and
  Σ₁-reflection*](https://math.berkeley.edu/~steel/papers/AD+reflection.pdf) (unpublished notes,
  2010), treat the reflection behind Theorem 8.1 and Remark 8.4: if V = L(P(ℝ)) and AD holds, then
  AD⁺ is equivalent to the reflection of Σ₁ statements to the Suslin and co-Suslin sets. For models
  with a largest Suslin cardinal, some steps are in other unpublished notes to which they refer. They
  use Lemma 8.2 only without a parameter, where it is correct.
- Larson, *Extensions of the Axiom of Determinacy* ([AMS,
  2023](https://doi.org/10.1090/ulect/078)), gives proofs of Theorem 8.6, following the paper, of
  Theorem 9.1, and of Theorem 9.2 under AD⁺ (its Theorem 13.18). Its list of questions is used in
  Section 11.
- Larson, Sargsyan and Wilson, *A model of the axiom of determinacy in which every set of reals is
  universally Baire* ([Forum Math. Sigma 13, 2025](https://doi.org/10.1017/fms.2025.10053)), prove
  Theorem 9.3 for the larger model of footnote 9. This is their Section 9, "mostly an exposition" of a
  theorem of Woodin, with a proof based on an unpublished one by Steel. The <λ-strong cardinals enter
  in one lemma, and the Woodin cardinals in the rest of the argument. Under the hypotheses of Theorem
  9.3 the larger model is L(ℝ*, Hom*).
- Müller, *The consistency strength of determinacy when all sets are universally Baire* ([Adv. Math.
  481, 2025](https://doi.org/10.1016/j.aim.2025.110548)), gives as Corollary 1.4 a proof of Steel's
  converse from p. 324.

#### Extensions

- *The larger derived model.* Footnote 9 proposes the union of the models of AD⁺ in V(ℝ*). Koellner
  and Woodin, *Large cardinals from determinacy* ([Handbook of Set Theory,
  2010](https://doi.org/10.1007/978-1-4020-5764-9_24)), state as Theorem 8.12 that L(Γ, ℝ*)
  satisfies AD⁺, where Γ is the set of the A in V(ℝ*) such that L(A, ℝ*) satisfies AD⁺. They do not
  prove it there. Larson, Sargsyan and Wilson cite Woodin, *Suitable extender models I*
  ([J. Math. Log. 10, 2010](https://doi.org/10.1142/s021906131000095x)), Theorem 31, which could not
  be opened.
- *The converse, Theorem 7.2.* Koellner and Woodin (Theorem 8.13) and Larson, *An introduction to
  AD⁺* ([IMS Lecture Notes, 2025](https://doi.org/10.1142/9789819806584_0008), Theorem 3.15), state
  it without proof for all models of AD⁺ of the form L(P(ℝ)). So do the paper itself, for a
  generalized derived model of Woodin (p. 305), and the introduction of Steel's note of 2007. Steel
  and Trang prove the case that all sets of reals are Suslin and Θ is singular.
  They refer to other notes for the case of a largest Suslin cardinal, and write about the remaining
  case: "It's not known whether V is actually a derived model in this case" (Remark 4). [`theorem7_2`](../../DerivedModel/Section7/Theorem7_2.lean#L181)
  covers the cases that Steel and Trang call proved. Zhu, *Realizing an AD⁺ model as a derived model
  of a premouse* ([Ann. Pure Appl. Logic 166, 2015](https://doi.org/10.1016/j.apal.2015.05.002)),
  assumes AD⁺, V = L(P(ℝ)) and that no inner model with all the reals satisfies AD_ℝ + "Θ is
  regular". In a forcing extension V is then a derived model of a premouse if Θ has uncountable
  cofinality, and embeds elementarily into one if Θ has cofinality ω (Theorem 1.3).
- *Universally Baire sets in models of determinacy.* The main theorem of Larson, Sargsyan and Wilson
  starts from a limit of Woodin cardinals that is also a limit of strong cardinals. A generalization
  of the derived model gives a model of ZF + AD_ℝ in which every set of reals is universally Baire.
  Müller proves that this hypothesis is optimal (Corollary 1.3). Sargsyan, *AD_ℝ implies that all sets
  of reals are Θ universally Baire* ([Arch. Math. Logic 60,
  2021](https://doi.org/10.1007/s00153-020-00731-w)), builds such models from determinacy.
- *Derived models of mice.* Steel, *Derived models associated to mice*
  ([2008](https://doi.org/10.1142/9789812794055_0003)), studies these models, their Solovay sequence
  and the capturing of their Σ²₁ truths by mice, with partial results on the mouse set conjecture.
  Remarks 6.2 to 6.5 of the paper touch on the same questions. Schlutzenberg and Steel, *Σ₁ gaps as
  derived models and correctness of mice* ([arXiv 2307.08856](https://arxiv.org/abs/2307.08856), 2023,
  preprint), present levels of L(ℝ) as derived models of premice.
- *Derived models with θ₀ < Θ*, where θ₀ is the first member of the Solovay sequence. Sargsyan,
  *Translation procedures in descriptive inner model theory* ([Contemp. Math. 690,
  2017](https://doi.org/10.1090/conm/690/13869)), assumes a stationary class of limits of Woodin
  cardinals whose derived models have this property. He obtains a model with a proper class of Woodin
  cardinals and a strong cardinal.
- *Stronger determinacy in derived models.*
  - Wilson's thesis states AD_ℝ + DC at a limit δ of Woodin cardinals that is δ⁺-strongly compact (see
    the remark above on its proof).
  - Levinson, Trang and Wilson ([arXiv 2602.16854](https://arxiv.org/abs/2602.16854), 2026, preprint)
    claim AD_ℝ at an indestructibly weakly compact limit of Woodin cardinals.
  - Sargsyan's survey, *Descriptive inner model theory* ([Bull. Symbolic Logic 19,
    2013](https://doi.org/10.2178/bsl.1901010)), obtains a model of AD_ℝ + "Θ is regular" inside a
    derived model from a hypothesis on an inaccessible limit δ of Woodin and of <δ-strong cardinals
    (Theorem 2.17). It announces that the two are equiconsistent, by joint work with Zhu (Theorem
    2.18).
  - Gappo and Sargsyan ([Proc. Amer. Math. Soc. 150, 2022](https://doi.org/10.1090/proc/15741)) obtain
    AD_ℝ + "Θ is regular" at an inaccessible limit of Woodin cardinals in a self-iterable universe.
  - Müller and Sargsyan, *Towards a generic absoluteness theorem for Chang models* ([Adv. Math. 476,
    2025](https://doi.org/10.1016/j.aim.2025.110357)), assume a proper class of Woodin cardinals and a
    supercompact cardinal κ. They realize the model of the universally Baire sets, after a collapse
    and any further forcing, as a derived model of an iterate of V. With a theorem of Woodin they
    conclude that the derived model at κ satisfies AD_ℝ + "Θ is regular".
- *Beyond sets of reals.* Gappo, Müller and Sargsyan
  ([J. Math. Log. 26, online April 2025](https://doi.org/10.1142/s0219061325500072); arXiv 2307.08607,
  2023) extend the derived model of a hod mouse by sequences of ordinals and by supercompactness
  measures.

### Formalizations

No formalization of the paper or of the derived model theorem was found in any system, and none of
homogeneously Suslin sets, universally Baire sets or the stationary tower outside the library that
this work uses. The survey rests on papers, repository descriptions and file names. No code was
opened.

- *SetModel* ([repository](https://github.com/formal-set-theory/lean4-set-model), Lean 4) is the library that
  this work is built on. It has the same author. It covers first-order models of ZF and ZFC,
  definability, large cardinals, forcing, stationary towers, universally Baire sets and determinacy.
- *lean4-ultimate-l* ([repository](https://github.com/formal-set-theory/lean4-ultimate-l), Lean 4, same
  author) formalizes Poveda, *The failure of the Ultimate-L conjecture*
  ([arXiv 2612.36019](https://arxiv.org/abs/2612.36019), December 2026, preprint), over SetModel. By
  its README it proves a form of Corollary 5.6 for the theorem that the preprint calls Tower Sealing.
- *Determinacy.* Manthe formalizes Martin's theorem on Borel games in Lean 4
  ([Ann. Formalized Math. 2, 2026](https://doi.org/10.46298/afm.15202)). The article says that no
  class beyond the closed sets had been treated before in a proof assistant.
- *PaperLib* of [Formal Papers](https://github.com/google-deepmind/formal-papers) (Lean 4) has a
  directory with files on Borel and analytic determinacy, Jensen's hierarchy, premice and iteration
  trees. Its README says that the material was generated by AI systems, that mistakes are to be
  expected, and that some theorems of the literature are stated as axioms. A file name therefore does
  not show that a theorem is proved.
- *Open Lean statements.* The [Lean eval problems](https://lean-lang.org/eval/problems/) contain,
  without proof, the [theorem of Martin and
  Steel](https://lean-lang.org/eval/problems/martin_steel_projective_determinacy/) and [Woodin's
  theorem on L(ℝ)](https://lean-lang.org/eval/problems/woodin_constructible_reals_determinacy/).
- *Forcing.* Han and van Doorn prove the independence of the continuum hypothesis in Lean 3 with
  Boolean-valued models ([CPP 2020](https://doi.org/10.1145/3372885.3373826)). Gunther, Pagano,
  Sánchez Terraf and Steinberg formalize generic extensions of countable transitive models in
  Isabelle/ZF ([Ann. Pure Appl. Logic 175, 2024](https://doi.org/10.1016/j.apal.2024.103413)).
  Neither treats large cardinals of the kind used here.

## 11. What's next

### Open directions

#### Σ²₁(A) for a set A

- *Aim.* Under AD⁺, let φ and ψ be scales on A and on its complement. Every nonempty Σ²₁(A)
  collection has a member that is Δ²₁(φ, ψ), and every Σ²₁(A) set has a scale whose relations are
  Σ²₁(φ, ψ). The first half is Fact 6.1 of Goldberg and Hathaway.
- *What is there.* [`lemma8_2_relative`](../../DerivedModel/Section8/Lemma8_2.lean#L171) gives a member, and a tree for each set, that are ordinal
  definable from a homogeneity system ν for A. [`lemma8_2_coded`](../../DerivedModel/Section8/Lemma8_2.lean#L115) gives the scale property when A
  defines such a system itself.
- *To prove.* A homogeneity system for A that is ordinal definable from φ and ψ, with support below
  Θ. Then a passage from "ordinal definable from φ and ψ" to Δ²₁(φ, ψ), as in the proof of
  Lemma 8.2.
- *Obstacle.* [`theorem8_5`](../../DerivedModel/Section8/Measures.lean#L73) says only that a homogeneous tree exists. For the aim, the construction of
  Martin and Steel has to be followed step by step, with each choice of a real or of a strategy
  replaced by a definition.
- *Later work.* No published proof is known to Goldberg and Hathaway. Trang's
  [thesis](https://sites.math.unt.edu/~ntrang/thesis.pdf) (2013, Theorem 1.1.5) states another form,
  as unpublished work of Woodin: under AD⁺ and V = L(P(ℝ)), the class Σ²₁(A) with real parameters has
  the scale property if a Suslin cardinal lies between the Wadge rank of A and θ_A.

#### Is every model of AD⁺ a derived model?

- *Aim.* Theorem 7.2 for a model of AD⁺ in which all sets of reals are Suslin and Θ is regular in
  L(P(ℝ)): its L(P(ℝ)) is a derived model of some model of ZFC in a forcing extension.
- *What is there.* [`theorem7_2`](../../DerivedModel/Section7/Theorem7_2.lean#L181) covers all other countable models of AD⁺. If some set of reals is not
  Suslin, the proof uses a Prikry forcing through the degrees, after Koellner and Woodin. If all sets
  of reals are Suslin and Θ is singular in L(P(ℝ)), it follows Steel and Trang
  ([`theorem7_2_extension_singular`](../../DerivedModel/Section7/Theorem7_2Singular.lean#L99)) and uses an unbounded function from the reals to Θ, which does not
  exist for regular Θ.
- *Obstacle.* The sources disagree. The paper (Theorem 7.2 and p. 305), Koellner and Woodin, Larson,
  and Steel in 2007 state the theorem without this restriction. Koellner and Woodin say only that the
  proof generalizes that of their Theorem 6.20. Steel and Trang say that the case is not known, and
  report a weaker theorem of Woodin: V embeds elementarily into a derived model of HOD. The theorem of
  Zhu in Section 10 excludes the case by its hypothesis. The first step is to find out whether a proof
  exists.

#### The larger derived model, with and without the stationary tower

- *Aim.* For a limit λ of Woodin cardinals, let Γ be the set of the A in V(ℝ*) such that L(A, ℝ*)
  satisfies AD⁺. Then L(Γ, ℝ*) satisfies AD⁺.
- *In Lean.* This is the natural next theorem after [`theorem7_1`](../../DerivedModel/Section7/Theorem7_1.lean#L51). A complete written proof has to be
  found first. Koellner and Woodin state the theorem without proof, and the source that Larson,
  Sargsyan and Wilson cite was not available for this survey. Sargsyan's survey of 2013 (Theorem 2.12)
  says that the proof is unpublished, and that notes of Zhu, *The derived model theorem II*, contain
  it in full. These are unpublished notes of 2010 on lectures of Woodin. An [archived page of the
  University of Münster](http://web.archive.org/web/20151115200253/http://wwwmath.uni-muenster.de:80/logik/Personen/rds/core_model_induction_and_hod_mice_2.html)
  lists them, but the file itself was not found.
- *Without the stationary tower.* Schlutzenberg and Steel write in 2024: "there is still no known
  proof of the Woodin's improved derived model theorem which avoids the stationary tower." Gappo and
  Müller ([arXiv 2601.03749](https://arxiv.org/abs/2601.03749), 2026, preprint) claim such a proof
  for a related model, L(ℝ, μ_{<ω₁}).
- *Obstacle.* The sets in Hom* have trees in the models V[G↾α], and the known proofs move these
  trees. A set in Γ outside Hom* is not Suslin and co-Suslin in V(ℝ*), so it has no such pair of
  trees.

#### Lemma 8.3 without AD⁺

- *Aim.* The equivalence of Lemma 8.3 under AD and dependent choice for the reals, as printed.
- *What is there.* [`lemma8_3`](../../DerivedModel/Section8/Lemma8_3.lean#L63) assumes that the witnesses of each formula have one bound below Θ in
  the Wadge order. The assumption holds if Θ is regular. [`lemma8_3_adPlus`](../../DerivedModel/Section8/Lemma8_3ADPlus.lean#L48) has no assumption on Θ.
- *To prove.* The bound for singular Θ. It follows from a positive answer to question (18) of
  Larson's book (p. 158): "Does AD imply that each pointclass Σ²₁(A) is ∀^{ω^ω}-closed?" (with real
  parameters).
- *Obstacle.* A counterexample would be a model of AD in which AD⁺ fails, and none is known.

#### AD⁺ from AD, and Theorem 9.2

- *Aim.* Footnote 8 asks whether ZF + AD proves the other axioms of AD⁺. Theorem 9.2 raises a
  special case, since it is printed without a base theory: does AD_ℝ alone imply that all sets of
  reals are Suslin? [`theorem9_2`](../../DerivedModel/Section9/Theorem9_1.lean#L115) assumes AD⁺.
- *State.* The first question is open according to Larson's book (questions (1) to (3)), and
  Koellner and Woodin conjecture a positive answer (Conjecture 8.11).
- *To prove for Theorem 9.2.* By the results that Larson quotes in question (4), AD_ℝ gives
  dependent choice for the reals and makes all sets of reals ∞-Borel. What remains is
  <Θ-Determinacy. If all sets of reals are Suslin, it holds. If it holds, then so does AD⁺, and
  Theorem 9.2 applies.
- *Obstacle.* The case that Θ has cofinality ω. For uncountable cofinality Larson proves that all
  sets of reals are Suslin (Theorem 12.12).

#### Reflection for Hom_{<λ} sets inside V

- *Aim.* The step of Theorem 7.1 with footnote 11 inside V: from the determinacy and the scales of
  the Hom_{<λ} sets, derive that no such set is a counterexample to the clauses of AD⁺.
- *What is there.* The formal proof goes through the derived model and back by Lemma 7.4.
- *To prove.* Local versions of the theorems of determinacy that footnote 11 uses, with payoff sets
  in Hom_{<λ} and without AD for all sets.
- *Obstacle.* The cited theorems assume AD in the whole model, while V satisfies the axiom of
  choice. Each game in their proofs has to be shown to have a Hom_{<λ} payoff. No source with the
  local versions was found.

#### Unions of homogeneously Suslin sets

- *Aim.* Page 282: is Hom_κ closed under finite unions, provably in ZFC?
- *Known cases.* At a limit λ of Woodin cardinals Hom_{<λ} is closed under complements (Corollary
  3.4) and countable intersections (p. 282), hence under unions. Koepke and Schindler ([Arch. Math.
  Logic 45, 2006](https://doi.org/10.1007/s00153-005-0301-3); arXiv math/0305265, 2003) show that
  all homogeneously Suslin sets are coanalytic if 0^long does not exist, so there the answer is
  positive for a measurable cardinal κ. Schlutzenberg, *Homogeneously Suslin sets in tame mice*
  ([J. Symb. Logic 77, 2012](https://doi.org/10.2178/jsl.7704040), known from its abstract), shows the
  same in the mouse 0^¶. In M_ω every homogeneously Suslin set is <λ-homogeneously Suslin for the
  supremum λ of the Woodin cardinals, so the answer is positive there for κ < λ.
- *Obstacle.* A homogeneity system assigns one tower of measures to each real. For an intersection
  the product of the towers works. For a union, one tower has to be well-founded exactly when at
  least one of the given towers is.
- *Later work.* No answer was found.

#### Definable reals and generic absoluteness

- *Aim.* Remark 6.5 guesses that arbitrarily large superstrong cardinals are consistent with the
  statement that every real is (Σ²₁)^{Hom_{<λ}} from a countable ordinal, for all limits λ of Woodin
  cardinals.
- *Later work.* If V = Ultimate L, then every real is ordinal definable in L(A, ℝ) for some
  universally Baire set A. This is Lemma 9.4 of Goldberg and Hathaway, the first step in their proof
  of a theorem of Woodin (Theorem 9.11).
- *Obstacle.* The lemma gives ordinal definability in place of a definition from a countable
  ordinal, and it needs a model of V = Ultimate L with such cardinals. Poveda
  ([arXiv 2612.36019](https://arxiv.org/abs/2612.36019), December 2026, preprint) claims that
  V = Ultimate L excludes supercompact cardinals. The claim does not concern superstrong cardinals
  alone. The approach by mice needs iterability at the level of superstrong cardinals.
- *Remark 6.6* describes a consequence of Woodin's Ω conjecture. Goldberg and Hathaway (Section 8)
  use this conjecture as a hypothesis, and no published proof or refutation was found.

#### Large cardinals and determinacy in derived models

- *Aim.* Section 9 speaks of "a systematic, detailed correspondence, much of which has yet to be
  mapped out".
- *Settled.* The first step beyond the paper, AD_ℝ and the limits of Woodin and <λ-strong cardinals:
  Theorem 9.3 in one direction and Müller's Corollary 1.4 in the other. The next one, for models of AD
  in which all sets of reals are universally Baire, is Müller's Corollary 1.3.
- *Next statement.* Conjecture 1.4 of Gappo, Müller and Sargsyan: at a Woodin limit of Woodin
  cardinals, the derived model with all sequences of ordinals of length ω added satisfies AD_ℝ + "Θ
  is regular". Weaker forms hold in a hod mouse, by Sargsyan and by these authors.
- *Obstacle.* Gappo and Sargsyan write that no way is known to obtain a model of AD_ℝ + "Θ is regular"
  from a Woodin limit of Woodin cardinals without hod mice. Their own proof assumes a self-iterable
  universe. Two theorems of Woodin give the theory from a supercompact cardinal:
  - in the derived model at a limit δ of Woodin cardinals above a δ-supercompact cardinal, where
    Gappo, Müller and Sargsyan know of no written proof;
  - in the derived model at a supercompact cardinal, where Müller and Sargsyan cite preprints that
    were not found.
- *In Lean.* The part that uses only the methods of the paper is the proof of Theorem 9.3 by Larson,
  Sargsyan and Wilson for the larger model. It depends on the direction on the larger derived model
  above.

#### Questions of the paper that later work settles

- The converse of the consistency result of Section 9 has a published proof (Müller, Corollary 1.4).
- The reflection in Remark 8.4 has a written proof in the notes of Steel and Trang, and [`remark8_4`](../../DerivedModel/Section8/Remark8_4.lean#L76)
  proves it for every model of AD⁺. The consequence for ordinal definability, whose proof the paper
  leaves open, is [`remark8_4_od`](../../DerivedModel/Section8/Remark8_4.lean#L101). It needs V = L(P(ℝ)) (Section 3).
- The definition that footnote 9 proposes is the larger derived model above.
- The purpose of the sketch in Remark 4.2, a proof of Theorem 4.1 without the stationary tower, is
  reached by another argument (Steel 2007, Theorem 1.2).
