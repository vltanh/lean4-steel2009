module

public import DerivedModel.Section7.ADPlusTransfer
public import DerivedModel.Section7.Theorem7_2Inner
public import DerivedModel.Section8.Remark8_4Level

/-!
# The model `L(P(ℝ))` if all sets of reals are Suslin

Let `V` be a model of `AD⁺` in which every set of reals is Suslin. The model `L(P(ℝ))` has the same
sets of reals and the same `Θ`, it satisfies `AD⁺`, and every set of reals is Suslin in it.

* `Rfl8 θ A φ`: the conclusion of the reflection theorem for the set `A` of reals and the formula
  `φ`.
* `exists_wr_of_wadgeClosed`: the sets `P` in this conclusion are the sets `P_β(ℝ)` with `β < Θ`.
* `InL.map_Rl_power`, `InL.map_power_Rl`, `InL.exists_theta`: the reals, the sets of reals and `Θ`.
* `isSuslin_inner`, `adPlus_inner`: Suslin sets and `AD⁺`.
* `Rfl8.of_inner`: the reflection theorem in `L(P(ℝ))` gives the one in `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The conclusion of the reflection theorem: `φ` holds at `A` and `P` in `L_α(P)`, where `α < Θ`
and `P` is a set of sets of reals that is closed under Wadge reducibility, contains `A` and is not
all of `P(ℝ)`. -/
def Rfl8 (θ A : V) (φ : L.BoundedFormula Empty 2) : Prop :=
  ∃ α P, α ∈ θ ∧ P ⊆ power (Rl V) ∧ P ≠ power (Rl V) ∧
    (∀ B C, C ∈ P → B ⊆ Rl V → WLe B C → B ∈ P) ∧ A ∈ P ∧ RIn (Lv P α) φ ![A, P]

/-- **The sets `P_β(ℝ)`.** Under `AD⁺`, a set `P` of sets of reals that is closed under Wadge
reducibility and is not all of `P(ℝ)` is the set of the sets of reals of Wadge rank less than `β`,
for some `β < Θ`. The Wadge order is the one in which a set is also reducible to the sets that
reduce its complement. -/
theorem exists_wr_of_wadgeClosed (hV : ADPlus V) {θ P : V} (hθ : IsTheta θ) (hP : P ⊆ power (Rl V))
    (hn : P ≠ power (Rl V)) (hc : ∀ B C, C ∈ P → B ⊆ Rl V → WLe B C → B ∈ P) :
    ∃ β, β ∈ θ ∧ ∀ B, B ∈ P ↔ B ⊆ Rl V ∧ wr B ∈ β := by
  have hw := hV.ad.isWadgeWo hV.dc
  obtain ⟨C, hC, hCP⟩ : ∃ C, C ⊆ Rl V ∧ C ∉ P := by
    by_contra hx
    push Not at hx
    exact hn (SetModel.ext fun B => ⟨hP B, fun hB => hx B (mem_power.1 hB)⟩)
  obtain ⟨β, -, ⟨D, hD, hDP, rfl⟩, hmin⟩ := (isOrd_wr C).exists_least
    (P := fun β => ∃ D : V, D ⊆ Rl V ∧ D ∉ P ∧ β = wr D) ⟨C, hC, hCP, rfl⟩
  refine ⟨wr D, hw.wr_mem_theta hθ hD, fun B =>
    ⟨fun hB => ⟨mem_power.1 (hP B hB), ?_⟩, fun ⟨hB, h⟩ => ?_⟩⟩
  · exact (hw.wr_mem_iff (mem_power.1 (hP B hB)) hD).2 fun h => hDP (hc D B hB hD h)
  · by_contra hBP
    exact hmin _ h ⟨B, hB, hBP, rfl⟩

theorem _root_.SetModel.InL.of_subset_Rl {B : V} (hB : B ⊆ Rl V) : InL (power (Rl V)) B :=
  (inL_self _).mem (mem_power.2 hB)

theorem _root_.SetModel.InL.map_Rl_power : InL.emb (power (Rl V)) (Rl _) = Rl V :=
  (InL.emb (power (Rl V))).map_Rl_eq fun x hx => ⟨⟨x, (InL.of_subset_Rl (Subset.refl _)).mem hx⟩, rfl⟩

theorem _root_.SetModel.InL.map_power_Rl :
    InL.emb (power (Rl V)) (power (Rl _)) = power (Rl V) := by
  refine SetModel.ext fun B => ?_
  rw [(InL.emb (power (Rl V))).mem_map, mem_power]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have h1 := (InL.emb (power (Rl V))).subset_iff.2 (mem_power.1 hB)
    rwa [InL.map_Rl_power] at h1
  · intro hB
    refine ⟨⟨B, InL.of_subset_Rl hB⟩, mem_power.2 ((InL.emb (power (Rl V))).subset_iff.1 ?_), rfl⟩
    rw [InL.map_Rl_power]; exact hB

/-- The model `L(P(ℝ))` has the same `Θ`. -/
theorem _root_.SetModel.InL.exists_theta {θ : V} (hθ : IsTheta θ) :
    ∃ t, IsTheta t ∧ InL.emb (power (Rl V)) t = θ := by
  obtain ⟨t, ht⟩ := InL.exists_ord (power (Rl V)) hθ.1
  have hR := InL.map_Rl_power (V := V)
  refine ⟨t, ⟨(InL.emb _).isOrd_iff.1 (ht ▸ hθ.1), fun α => ?_⟩, ht⟩
  rw [← (InL.emb (power (Rl V))).mem_iff, ht, hθ.2, (InL.emb (power (Rl V))).isOrd_iff]
  refine and_congr_right fun hα => or_congr ?_ ⟨fun h => ?_, (InL.emb _).isImR hR⟩
  · rw [← (InL.emb (power (Rl V))).map_empty, (InL.emb (power (Rl V))).eq_iff]
  · obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm ((InL.emb _).isOrd_iff.2 hα)).1 h
    obtain ⟨g', α', hg', h1, -⟩ := exists_isNm_of_submodel (e := InL.emb (power (Rl V))) hR
      (R := ⟨nmR g, InL.of_subset_Rl (nmR_subset g)⟩) hg rfl
    exact (InL.emb (power (Rl V))).inj h1 ▸ hg'.isImR

/-- Suslin sets of reals are Suslin in `L(P(ℝ))`. -/
theorem isSuslin_inner (hAD : AD V) {E : classSub (InL (power (Rl V)))}
    (hE : IsSuslin (InL.emb (power (Rl V)) E)) : IsSuslin E := by
  obtain ⟨κ, T, hκ, hω, hI, hT, h⟩ := hE.exists_tree_isImR
  obtain ⟨k, rfl⟩ := InL.exists_ord (power (Rl V)) hκ
  have hR := InL.map_Rl_power (V := V)
  have hk : IsOrd k := (InL.emb _).isOrd_iff.1 hκ
  have hkI : IsImR k := by
    obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm hκ).1 hI
    obtain ⟨g', α', hg', h1, -⟩ := exists_isNm_of_submodel (e := InL.emb (power (Rl V))) hR
      (R := ⟨nmR g, InL.of_subset_Rl (nmR_subset g)⟩) hg rfl
    exact (InL.emb (power (Rl V))).inj h1 ▸ hg'.isImR
  obtain ⟨T', hT', h1⟩ := ((InL.emb _).isSus_iff_of_AD hR hAD hk hkI
    ((InL.emb (power (Rl V))).subset_iff.1 (by rwa [EndEmb.map_omega]))).1 ⟨T, hT, h⟩
  exact ⟨T', k, hk, hT', h1⟩

/-- If every set of reals is Suslin, then `AD⁺` holds in `L(P(ℝ))`. -/
theorem adPlus_inner (hV : ADPlus V) (hS : ∀ E, E ⊆ Rl V → IsSuslin E) :
    ADPlus (classSub (InL (power (Rl V)))) := by
  have hR := InL.map_Rl_power (V := V)
  refine adPlus_of_noCtr fun E hE => (noCtr_iff_of_emb _ hR).1 ?_
  have h1 : InL.emb (power (Rl V)) E ⊆ Rl V := by
    have := (InL.emb (power (Rl V))).subset_iff.2 hE
    rwa [hR] at this
  exact hV.noCtr h1 ⟨hS _ h1, hS _ fun x hx => (mem_sdiff.1 hx).1⟩

/-- **The reflection theorem in `L(P(ℝ))` gives the one in `V`.** -/
theorem Rfl8.of_inner {t A : classSub (InL (power (Rl V)))} {φ : L.BoundedFormula Empty 2} (h : Rfl8 t A φ) :
    Rfl8 (InL.emb (power (Rl V)) t) (InL.emb (power (Rl V)) A) φ := by
  obtain ⟨α, P, hα, hP, hPn, hW, hA, h⟩ := h
  have hR := InL.map_Rl_power (V := V)
  have hp := InL.map_power_Rl (V := V)
  refine ⟨InL.emb _ α, InL.emb _ P, (InL.emb _).mem_iff.2 hα, ?_, ?_, ?_, (InL.emb _).mem_iff.2 hA, ?_⟩
  · have := (InL.emb (power (Rl V))).subset_iff.2 hP
    rwa [hp] at this
  · exact fun h1 => hPn ((InL.emb _).inj (h1.trans hp.symm))
  · intro B C hC hB h1
    obtain ⟨C, hC', rfl⟩ := (InL.emb (power (Rl V))).mem_map.1 hC
    obtain ⟨B, rfl⟩ : ∃ B', InL.emb (power (Rl V)) B' = B := ⟨⟨B, InL.of_subset_Rl hB⟩, rfl⟩
    refine (InL.emb _).mem_iff.2 (hW B C hC' ((InL.emb (power (Rl V))).subset_iff.1 ?_)
      (((InL.emb _).wLe_iff hR).1 h1))
    rw [hR]; exact hB
  · have h1 := ((InL.emb (power (Rl V))).rIn_iff φ _).2 h
    rw [EndEmb.map_Lv] at h1
    convert h1 using 1
    funext i
    fin_cases i <;> rfl

end DerivedModel
