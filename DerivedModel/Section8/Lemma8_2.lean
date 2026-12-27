module

public import DerivedModel.Section7.Lemma7_4
public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section8.Lemma8_2Basis
public import DerivedModel.Section8.Lemma8_2Model
public import DerivedModel.Section8.Lemma8_2Union
public import DerivedModel.Section8.Lemma8_3
public import DerivedModel.Section8.Lemma8_8
public import DerivedModel.Section8.MeasuresSuslin

/-!
# The scale property of `Σ²₁` in derived models

Lemma 8.2 of J. R. Steel, *The derived model theorem*, and its application to derived models.

The paper states the lemma for `Σ²₁(A)`, for every Suslin and co-Suslin set `A`, proves it for `Σ²₁`
and leaves the generalization to the reader. It does not define `Σ²₁(A)`. In the lightface reading,
which is the one of Theorem 8.1(2) and of the proof, the general statement is false: see
`DerivedModel/Section8/Lemma8_2Counterexample.lean`. `lemma8_2` is the case `A = ∅`, and
`lemma8_2_relative` is the form for `Σ²₁(A)` that the argument gives: definability from ordinals and
a homogeneity system for `A`, in place of definability from ordinals and `A`.

G. Goldberg and D. Hathaway show, under `ZF + AD⁺ + AD_ℝ + DC`, that conclusion (2) fails for
`A = ℝ \ HOD` with the collection of its scales. The same set refutes conclusion (1), and `AD` and
dependent choice for the reals are enough (`not_scaleProperty_coOD`). The file above has a second
example, with a countable set (`not_scaleProperty_countable`).

## References

* G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD*, arXiv 2505.01393v3, Fact
  6.1 and Remark 6.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- A sentence with the predicates `∅`, `B` and `C`, for the sections `B` and `C` of a set `D` of
reals, is given by a real formula for `D`. -/
theorem exists_real_pair (φ : (LP 3).BoundedFormula Empty 0) : ∃ ψ :
    RF 0, ∀ (A : ZModel.{u}) (D : A), D ⊆ Rl A →
    (ψ.Real D ![] ↔ HCSat ![∅, secR D (num 0), secR D (num 1)] φ ![]) := by
  obtain ⟨χ, hχ⟩ := HP.subst.{u} φ (fun A (E : Fin 2 → A) => ![∅, E 0, E 1]) fun i {m} j => by
    fin_cases i
    exacts [HP.false.congr fun _ _ _ => iff_of_false (notMem_empty _) not_false,
      .pred 0 j, .pred 1 j]
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSatR.{u} χ
  refine ⟨ψ, fun A D hD => ?_⟩
  rw [← hψ A D ![] hD fun i => i.elim0]
  refine Iff.trans ⟨fun ⟨c, _, h⟩ => ?_, fun h => ⟨![], fun i => i.elim0, h⟩⟩ (hχ A _ ![]).symm
  rwa [show c = ![] from funext fun i => i.elim0] at h

/-- **An ordinal definable member.** Assume `AD⁺` and the reflection hypothesis, and let the set `A`
of reals be Suslin and co-Suslin and given by stages with the parameter `p`. If
`(HC, ∈, A, B, C) ⊨ φ` for some sets `B` and `C` of reals, then this is true for the sections of
some set `D` of reals that is ordinal definable from `p` in some `L(G, ℝ)`. -/
theorem exists_odIn_pair (h : ADPlus W) (hr : SCSReflection W) {A p E B C : W} (hA : SCS A)
    (hE : IsStgCode A p E)
    (φ : (LP 3).BoundedFormula Empty 0) (hB : B ⊆ Rl W) (hC : C ⊆ Rl W)
      (h1 : HCSat ![A, B, C] φ ![]) :
    ∃ G D, G ⊆ Rl W ∧ D ⊆ Rl W ∧ ODIn G p D ∧ HCSat ![A, secR D (num 0), secR D (num 1)] φ ![] := by
  obtain ⟨χ, hχ⟩ := exists_pair_formula.{u} φ
  have h0 : cstR ∅ ∈ Rl W := cstR_mem empty_mem_omega
  obtain ⟨D, hD, h2⟩ := hr.at_real χ hA (C := glB B C) glB_subset h0
    ((hχ ⟨W⟩ A (glB B C) (cstR ∅) h0).2 (by rwa [secR_glB_zero hB, secR_glB_one hC]))
  obtain ⟨G, -, -, -, hG, -, -, -, -, -, -, h3⟩ := exists_innerTree h.ad h.dc hE χ hD h0 h2
  obtain ⟨D', hD', h4, h5⟩ := h3 rfl
  exact ⟨G, D', hG, hD', h4, (hχ ⟨W⟩ A D' (cstR ∅) h0).1 h5⟩

/-- Under `AD` and dependent choice for the reals, the set `S_ν` of a homogeneity system `ν` with a
support below `Θ` is Suslin and co-Suslin: its complement is Suslin by the Martin-Solovay tree, and
it is the complement of the set of the system `F ∘ ν`, for the function `F` of Lemma 8.7. -/
theorem scs_of_isHomog (h : AD W) (hdc : DCon (Rl W)) {θ κ ν : W} (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hν : IsHomog omega omega κ ν) : SCS (homS omega ν) := by
  obtain ⟨F, -, hF1, hF2, hF3, hF4, hF5⟩ := lemma8_7_bounded h hdc hθ hκ
  have hF : IsFlip κ θ F := ⟨hF1, hF3, hF4, hF5⟩
  have hY : ∀ s, s ∈ FinSeq (omega : W) → app ν s ∈ repl omega fun i =>
    app ν (ofCod i) := fun s hs =>
    (mem_repl).2 ⟨cod s, cod_mem hs, by rw [ofCod_cod hs]⟩
  obtain ⟨β, hβ, h1⟩ := hF2 (repl omega fun i => app ν (ofCod i)) (fun μ hμ => by
      obtain ⟨i, -, rfl⟩ := (mem_repl).1 hμ
      exact hν.func.app_mem (ofCod_mem i))
    ⟨omega, hθ.omega_mem, repl_leC_of_leC_ord isOrd_omega (leC_of_subset (Subset.refl _))⟩
  have hβs := hθ.1.1 _ hβ
  have hb := fun s hs => h1 _ (hY s hs)
  have h2 : IsHomog omega omega β (flipS F β ν) := isHomog_of_isSys h
    (isSys_flipS hF hν hβs hb) dom_flipS
  refine ⟨?_, AD.isSuslin_compl_homS h hdc hθ hκ hν⟩
  rw [show homS omega ν = Rl W \ homS omega (flipS F β ν) from SetModel.ext fun x => ?_]
  · exact AD.isSuslin_compl_homS h hdc hθ hβ h2
  · rw [mem_sdiff, ← mem_SS_iff_homS hν, ← mem_SS_iff_homS h2]
    constructor
    · intro hx
      have hxR : x ∈ Rl W := mem_Rl.2 (mem_homS.1 ((mem_SS_iff_homS hν).1 hx)).1
      exact ⟨hxR, fun h3 => (mem_SS_flipS hF hν hβs hb h hxR).1 h3 hx⟩
    · exact fun ⟨hxR, h3⟩ => by_contra fun h4 => h3 ((mem_SS_flipS hF hν hβs hb h hxR).2 h4)

/-- **The scale property of `Σ²₁(A)` for a set that defines a homogeneity system of its own**
(`lem:8.2-coded`). Assume `AD⁺` and the reflection hypothesis, and let `A` be Suslin and co-Suslin.
Suppose that some set `B` of reals codes `A` as in `IsStgCode A A B`: in every model `L(F, ℝ)` that
contains `B`, the set `A` can be used in the induction of Lemma 8.8 with `A` as the only parameter.
This holds, for example, if `A = S_ν` in these models for a homogeneity system `ν` with a support
below `Θ` that is ordinal definable from `A` there. Then `Σ²₁(A)` has the scale property.

This is conclusion (1) of Lemma 8.2 for these sets `A`, in the lightface reading. For a general
Suslin and co-Suslin set `A` the hypothesis can fail, because a homogeneity system for `A` need not
be ordinal definable from `A`. The form `lemma8_2_relative` takes the system as a parameter. -/
theorem lemma8_2_coded (h : ADPlus W) (hr : SCSReflection W) {A B : W} (hA : SCS A)
    (hc : IsStgCode A A B) : ScaleProperty A := by
  refine scaleProperty_of_bounded_trees h.ad h.dc hA.subset fun φ x hx ⟨C, hC, h1⟩ => ?_
  obtain ⟨D, hD, h2⟩ := hr.at_real φ hA hC hx h1
  obtain ⟨G, δ, T, F, hG, hδ, hT, hTo, hF, hxT, h3, -⟩ :=
    exists_innerTree h.ad h.dc hc φ hD hx h2
  exact ⟨δ, T, G, F, hδ, hT, hxT, hG, hTo, hF, h3⟩

/-- **Lemma 8.2** (`lem:8.2`) (Woodin). Assume `AD⁺` and the reflection hypothesis. The pointclass
`Σ²₁` has the scale property, and every nonempty `Σ²₁` collection of sets of reals has a `Δ²₁`
member.

The paper states this for `Σ²₁(A)` and every Suslin and co-Suslin set `A` of reals. In the lightface
reading that is false. G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD* (arXiv
2505.01393v3, Remark 6.2), show under `ZF + AD⁺ + AD_ℝ + DC` that conclusion (2) fails for
`A = ℝ \ HOD` with the collection of its scales. The same set refutes conclusion (1), and `AD` and
dependent choice for the reals are enough (`not_scaleProperty_coOD`). Both conclusions also fail for
some countable set `A` without an element that is ordinal definable from `A`
(`not_scaleProperty_countable`). For a set `A` that is given by a homogeneity system,
`lemma8_2_relative` holds.

The proof is the one of the paper. For a Suslin and co-Suslin witness with a homogeneity system `ν`
in some `L(G, ℝ)`, Lemma 8.8 gives a tree that searches for a real, a homogeneity system and a
descending sequence in the ultrapowers of the system for the negation (`exists_innerTree`). These
trees give the scales by Lemma 8.3, and the leftmost branch over `0` gives an ordinal definable
member of a projective collection. The `Δ²₁` member is the first one in a wellorder that compares a
common bound of the Wadge rank and the definition first
(`DerivedModel/Section8/Lemma8_2Basis.lean`).

Departure from the paper: Lemma 8.3 is used in the form with bounded witnesses,
`scaleProperty_of_bounded_trees`. -/
theorem lemma8_2 (h : ADPlus W) (hr : SCSReflection W) : ScaleProperty (∅ : W) ∧
    ∀ S : W → Prop, Sigma21Coll ∅ S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 ∅ B := by
  have h0 : SCS (∅ : W) := isOpenR_empty.scs
  have hc := isStgCode_empty h.ad h.dc
  refine ⟨lemma8_2_coded h hr h0 hc, fun S hS ⟨B, hB⟩ => ?_⟩
  obtain ⟨φ, hφ⟩ := hS
  obtain ⟨hBR, C, hC, h1⟩ := (hφ B).1 hB
  obtain ⟨G, D, hG, hD, hDo, h2⟩ := exists_odIn_pair h hr h0 hc φ hBR hC h1
  obtain ⟨ψ, hψ⟩ := exists_real_pair.{u} φ
  obtain ⟨E, hE, h3, h4⟩ := hDo.exists_isDelta21 h.ad h.dc hG hD ((hψ ⟨W⟩ D hD).2 h2)
  exact exists_isDelta21_of_pair hφ h4 ((hψ ⟨W⟩ E hE).1 h3)

/-- **Lemma 8.2 for `Σ²₁(A)`** (`lem:8.2-relative`). Assume `AD⁺` and the reflection hypothesis, and
let `A = S_ν` for a homogeneity system `ν` with support `κ < Θ`. Every `Σ²₁(A)` set of reals is the
projection of a tree on some `ω × γ` that is ordinal definable from `ν`, and every nonempty `Σ²₁(A)`
collection of sets of reals has a member that is ordinal definable from `ν`.

The trees for the elements of the set are those of `lemma8_2`, with `ν` as a parameter, and their
amalgamation is the tree for the set (`exists_isOD_tree_of_local`).

With `A` alone as the parameter both conclusions of Lemma 8.2 fail for `A = ℝ \ HOD`, under `AD` and
dependent choice for the reals (`not_scaleProperty_coOD`). G. Goldberg, D. Hathaway, *On (Σ²₁)^uB
absoluteness between V and HOD* (arXiv 2505.01393v3), show under `ZF + AD⁺ + AD_ℝ + DC` that
conclusion (2) fails for this set (Remark 6.2), and state conclusion (2) under `ZF + AD⁺` with scales
on the set and on its complement as the parameters (Fact 6.1). -/
theorem lemma8_2_relative (h : ADPlus W) (hr : SCSReflection W) {θ κ ν : W} (hθ : IsTheta θ)
    (hκ : κ ∈ θ) (hν : IsHomog omega omega κ ν) :
    (∀ U, IsSigma21 (homS omega ν) U →
      ∃ γ T, IsOrd γ ∧ IsTreeOn T γ ∧ U = proj T γ ∧ IsOD ν T) ∧
    ∀ S : W → Prop, Sigma21Coll (homS omega ν) S → (∃ B, S B) → ∃ B, S B ∧ IsOD ν B := by
  have h0 := scs_of_isHomog h.ad h.dc hθ hκ hν
  obtain ⟨E, hc⟩ := exists_isStgCode_homS h.ad hθ hκ hν
  refine ⟨fun U hU => ?_, fun S hS ⟨B, hB⟩ => ?_⟩
  · have hUo : IsOD ν U := (IsOD.op₁ (F := fun _ ν => homS omega ν) (by prove_up)
      (.self ν)).trans hU.isOD
    obtain ⟨φ, hφ⟩ := hU
    refine exists_isOD_tree_of_local hUo fun x hx => ?_
    obtain ⟨hxR, C, hC, h1⟩ := (hφ x).1 hx
    obtain ⟨D, hD, h2⟩ := hr.at_real φ h0 hC hxR h1
    obtain ⟨G, δ, T, F, hG, hδ, hT, hTo, -, hxT, h3, -⟩ := exists_innerTree h.ad h.dc hc φ hD hxR h2
    refine ⟨δ, T, hδ, hT, hTo.isOD h.ad h.dc hG, hxT, fun y hy => ?_⟩
    obtain ⟨D, -, hD, h4⟩ := h3 y hy
    exact (hφ y).2 ⟨mem_Rl.2 (mem_proj.1 hy).1, D, hD, h4⟩
  · obtain ⟨φ, hφ⟩ := hS
    obtain ⟨hBR, C, hC, h1⟩ := (hφ B).1 hB
    obtain ⟨G, D, hG, -, hDo, h2⟩ := exists_odIn_pair h hr h0 hc φ hBR hC h1
    have hs : ∀ i, secR D i ⊆ Rl W := fun _ _ hy => ((mem_sep).1 hy).1
    refine ⟨_, (hφ _).2 ⟨hs _, _, hs _, h2⟩, ?_⟩
    exact .op₁ (F := fun _ D => secR D (num 0)) (by unfold secR; prove_up) (hDo.isOD h.ad h.dc hG)

section DerivedModels

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- Every derived model satisfies the reflection hypothesis of Lemma 8.2: its Suslin and co-Suslin
sets are the sets in `Hom*`. -/
theorem scsReflection_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    SCSReflection (DerivedM G) := fun φ A hA hA' hB => by
  obtain ⟨-, h1⟩ := theorem7_1 hl G
  obtain ⟨B, hB, h2⟩ := corollary7_8 hl G ((h1 _).2 ⟨A, rfl, hA, hA'⟩) φ hB
  obtain ⟨B', h3, h4, h5⟩ := (h1 _).1 hB
  obtain rfl : B' = B := Subtype.ext h3
  exact ⟨B', h4, h5, h2⟩

/-- The conclusions (1) and (2) of Theorem 8.1 hold in every derived model. (`text:derived-scale`)

The paper states this for `Σ²₁(A)` and every `A ∈ Hom*`. In every derived model that is false for
the set `ℝ \ HOD` of the model (`derivedM_not_scaleProperty_coOD`) and for some countable
`A ∈ Hom*` (`derivedM_not_scaleProperty_countable`). -/
theorem derivedM_scaleProperty (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ScaleProperty (∅ : DerivedM G) ∧
      ∀ S : DerivedM G → Prop, Sigma21Coll ∅ S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 ∅ B :=
  lemma8_2 (theorem7_1 hl G).1 (scsReflection_derivedM hl G)

end DerivedModels

end DerivedModel
