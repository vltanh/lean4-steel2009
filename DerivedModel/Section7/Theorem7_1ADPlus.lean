module

public import DerivedModel.Section7.Theorem7_1Borel
public import DerivedModel.Section7.Theorem7_1Homstar

/-!
# `AD⁺` in the derived model

The first part of Theorem 7.1 of J. R. Steel, *The derived model theorem* (p. 306 to 307), from the
determinacy of all sets of reals and dependent choice (`Theorem7_1Determinacy.lean`).

* `not_ctr_of_mem_HomLt`: no set in `Hom_{<l}` of `V[G ↾ α]` codes a counterexample to Ordinal
  Determinacy or to the statement that every set of reals is `∞`-Borel.
* `adPlus_derivedM`: the derived model satisfies `AD⁺`. A counterexample to one of these two axioms
  in the derived model gives by Lemma 7.4 a set in `Hom_{<l}` that codes one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

/-- **There are no counterexamples in `Hom_{<l}`** (p. 306 to 307). No set in `Hom_{<l}` of
`V[G ↾ α]` codes a counterexample to Ordinal Determinacy (`CtrOD`) or to the statement that every
set of reals is `∞`-Borel (`CtrBo`).

Departure from the paper: the paper derives this from `Hom_{<l}`-determinacy and the scales of
Theorem 5.3, and refers to the theorem of Moschovakis and Woodin on games on ordinals and to the
fact that Suslin sets are `∞`-Borel (footnote 11). The theorem on games is about models of AD. So is
the locality of `∞`-Borel codes (footnote 10), which is needed because `CtrBo B` excludes only codes
of a bounded size. But `V[G ↾ α]` is a model of choice. Here the theorems are applied in
`L(ℝ*, Hom*)`, which satisfies AD and dependent choice for the reals (`ad_derivedM`,
`dcon_derivedM`), to the set `B*`, which is Suslin and co-Suslin there by Theorem 5.3
(`scs_of_mem_Homstar`), and Lemma 7.3 gives the claim for `B`. -/
theorem not_ctr_of_mem_HomLt (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {B : K.Ext}
    (hB : B ∈ HomLt (K.chkEmb l) omega) : ¬ CtrOD B ∧ ¬ CtrBo B := by
  obtain ⟨B', h1, h2⟩ := exists_isStar hl hα h hB
  have hW := ad_derivedM hl G
  have hD := dcon_derivedM hl G
  have hS := scs_of_mem_Homstar hl h1
  exact (UR.isStar_iff₀ (P := fun _ E => ¬ CtrOD E ∧ ¬ CtrBo E) (.and UR.ctrOD.not UR.ctrBo.not)
    hl hα h hB h2).2 ⟨hW.not_ctrOD hD hS, hW.not_ctrBo hD hS⟩

/-- **`AD⁺` in the derived model.** The failure of an axiom for a set of reals is a statement about
`(HC*, ∈, B)`, by the Coding Lemma and the locality of `∞`-Borel codes. So by Lemma 7.4 there is a
set in `Hom_{<l}` that codes a failure, which is impossible: for the first two axioms by Theorem 2.7
and by the axiom of choice (`ad_derivedM`, `dcon_derivedM`), for the other two by
`not_ctr_of_mem_HomLt`. -/
theorem adPlus_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) : ADPlus (DerivedM G) := by
  have hW := ad_derivedM hl G
  have hD := dcon_derivedM hl G
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  refine ⟨hW, hD, fun θ m f A hθ hm hm0 hf hA => ?_, fun A hA => ?_⟩
  · by_contra hdet
    obtain ⟨E, hE, h1⟩ := hW.exists_ctrOD (hθ.isOrd.mem hm) (hθ.isImR hm hm0) hm0 hf hA hdet
    obtain ⟨B, hB, h2⟩ := UR.exists_mem_HomLt (P := fun _ E => CtrOD E) UR.ctrOD hl h0 h hE h1
    exact (not_ctr_of_mem_HomLt hl h0 h hB).1 h2
  · by_contra hn
    obtain ⟨E, hE, h1⟩ := hW.exists_ctrBo hD hA hn
    obtain ⟨B, hB, h2⟩ := UR.exists_mem_HomLt (P := fun _ E => CtrBo E) UR.ctrBo hl h0 h hE h1
    exact (not_ctr_of_mem_HomLt hl h0 h hB).2 h2

end DerivedModel
