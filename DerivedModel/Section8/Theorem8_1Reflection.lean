module

public import DerivedModel.Section8.Lemma8_2
public import DerivedModel.Section8.Lemma8_3Formulas
public import DerivedModel.Section8.Theorem8_1Setting

/-!
# Reflection of `Σ²₁` facts to Suslin and co-Suslin sets

* `exists_real_jn2`: a sentence about `(HC, ∈, A, B)` is a real sentence about the set `jn2 A B`.
* `exists_scs_hcSat`: let `M` be a transitive submodel of `W` with the same reals, of the form `L(C, ℝ)`, that
  satisfies AD and DC and has a good tree for its largest Suslin cardinal. A `Σ²₁` fact about a set that is Suslin
  and co-Suslin in `M`, with a witness in `M`, has a Suslin and co-Suslin witness in `W`.
* `exists_code_scs`: a Suslin and co-Suslin set and a witness belong to all submodels with the same reals that
  contain a certain set of reals.
* `scsReflection_of_submodels`: the reflection hypothesis of Lemma 8.2 holds if every set `D` of reals belongs to a
  submodel as above, unless all sets of reals are Suslin.

The argument is not the one of Steel and Trang, who refer to unpublished notes for the case of a largest Suslin
cardinal. It is that of the reflection theorem of the library, with the comparison of Wilson's thesis, in which types
over a tree take the place of the envelope.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 1.
* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of California,
  Berkeley, 2012, Theorems 3.6.5 and 3.7.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Sections

variable {V : Type u} [L.Structure V] [IsZF V] {A B : V}

theorem cstR_zero_ne_one : (cstR (num 0) : V) ≠ cstR (num 1) := fun h => by
  have h1 : ∀ i : ℕ, app (cstR (num i) : V) ∅ = num i := fun i => app_lam empty_mem_omega
  exact absurd (num_inj ((h1 0).symm.trans ((congrArg (fun x => app x ∅) h).trans (h1 1)))) (by decide)

/-- The section `0` of `jn2 A B` is `A`. -/
theorem sct_jn2_zero (hA : A ⊆ Rl V) : DerivedModel.secR (jn2 A B) (num 0) = A :=
  SetModel.ext fun z => by
    have h0 : (cstR (num 0) : V) ∈ Rl V := cstR_mem (num_mem_omega _)
    rw [DerivedModel.secR, mem_sep]
    constructor
    · rintro ⟨hz, h⟩
      have h1 := ((mem_sep).1 h).2
      rw [evn_jn h0 hz, odd_jn h0 hz] at h1
      exact h1.elim (fun h => h.2) fun h => absurd h.1 cstR_zero_ne_one
    · intro h
      have hz := hA z h
      exact ⟨hz, (mem_sep).2 ⟨jn_mem h0 hz, .inl ⟨evn_jn h0 hz, by rw [odd_jn h0 hz]; exact h⟩⟩⟩

/-- The section `1` of `jn2 A B` is `B`. -/
theorem sct_jn2_one (hB : B ⊆ Rl V) : DerivedModel.secR (jn2 A B) (num 1) = B :=
  SetModel.ext fun z => by
    have h0 : (cstR (num 1) : V) ∈ Rl V := cstR_mem (num_mem_omega _)
    rw [DerivedModel.secR, mem_sep]
    constructor
    · rintro ⟨hz, h⟩
      have h1 := ((mem_sep).1 h).2
      rw [evn_jn h0 hz, odd_jn h0 hz] at h1
      exact h1.elim (fun h => absurd h.1.symm cstR_zero_ne_one) fun h => h.2
    · intro h
      have hz := hB z h
      exact ⟨hz, (mem_sep).2 ⟨jn_mem h0 hz, .inr ⟨evn_jn h0 hz, by rw [odd_jn h0 hz]; exact h⟩⟩⟩

/-- The relation `ψ_n(x) ≤ ψ_n(y)` of a semiscale is coded by a set of reals. -/
theorem exists_codesRel {ψ : V} (hψ : IsSemiscale ψ B) : ∃ R, R ⊆ Rl V ∧ CodesRel R ψ B := by
  have hB := hψ.sub
  refine ⟨sep (Rl V) fun w => app (app ψ (app (evn w) ∅)) (evn (odd w)) ⊆
    app (app ψ (app (evn w) ∅)) (odd (odd w)), fun _ h => ((mem_sep).1 h).1, fun n x y hn hx hy => ?_⟩
  have h1 := cstR_mem hn
  have h2 := jn_mem (hB x hx) (hB y hy)
  have h3 : app (cstR n) ∅ = n := app_lam empty_mem_omega
  rw [mem_sep, and_iff_right (jn_mem h1 h2), evn_jn h1 h2, odd_jn h1 h2, h3, evn_jn (hB x hx) (hB y hy),
    odd_jn (hB x hx) (hB y hy)]

end Sections

theorem map_sct₂ {M W : Type u} [L.Structure M] [L.Structure W] [IsZF M] [IsZF W] (j : EndEmb M W)
    (hR : j (Rl M) = Rl W) (E : M) (k : ℕ) : j (DerivedModel.secR E (num k)) = DerivedModel.secR (j E) (num k) := by
  rw [DerivedModel.secR, DerivedModel.secR, j.map_sep (P' := fun y => jn (cstR (num k)) y ∈ j E) fun y hy => ?_, hR]
  rw [← j.map_num, ← j.map_cstR, ← j.map_jn (cstR_mem (num_mem_omega _)) hy, j.mem_iff]

/-- **A sentence about `(HC, ∈, A, B)` is a real sentence** about the set `jn2 A B`. -/
theorem exists_real_jn2 (φ : (LP 2).BoundedFormula Empty 0) : ∃ ψ : RF 0,
    ∀ (V : ZModel.{u}) (A B : V), A ⊆ Rl V → B ⊆ Rl V → (HCSat ![A, B] φ ![] ↔ ψ.Real (jn2 A B) ![]) := by
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSatR.{u} φ
  refine ⟨ψ, fun V A B hA hB => ?_⟩
  rw [← hψ V (jn2 A B) ![] (jn2_subset A B) fun i => i.elim0]
  have h1 : (fun i : Fin 2 => DerivedModel.secR (jn2 A B) (num i)) = ![A, B] := by
    funext i
    fin_cases i
    · exact sct_jn2_zero hA
    · exact sct_jn2_one hB
  rw [h1]
  constructor
  · exact fun h => ⟨![], fun i => i.elim0, h⟩
  · rintro ⟨c, -, h⟩
    rwa [show (![] : Fin 0 → HC V) = c from funext fun i => i.elim0]

/-- A set of reals that is Suslin and co-Suslin in a transitive submodel with the same reals is Suslin and
co-Suslin. -/
theorem scs_map {M W : Type u} [L.Structure M] [L.Structure W] [IsZF M] [IsZF W] (j : EndEmb M W)
    (hR : j (Rl M) = Rl W) {B : M} (hB : SCS B) : SCS (j B) := by
  have hsus : ∀ {B}, IsSuslin B → IsSuslin (j B) := fun {B} ⟨T, α, hα, hT, h⟩ =>
    ⟨j T, j α, j.isOrd_iff.2 hα, j.isTreeOn hT, by rw [h, j.map_proj hR hT hα]⟩
  refine ⟨hsus hB.1, ?_⟩
  have h2 := hsus hB.2
  rwa [j.map_sdiff, hR] at h2

/-- **A set of reals that codes a Suslin and co-Suslin set and another set.** Let `A` be Suslin and co-Suslin and
`B` a set of reals. There is a set `D` of reals such that every transitive submodel with the same reals that
contains `D` contains `A` and `B`, and `A` is Suslin and co-Suslin in it. -/
theorem exists_code_scs {W : Type u} [L.Structure W] [IsZF W] (hc : CCRl W) {A B : W} (hA : SCS A)
    (hB : B ⊆ Rl W) : ∃ D, D ⊆ Rl W ∧ ∀ (M : Type u) [L.Structure M] [IsZF M] (j : EndEmb M W),
      j (Rl M) = Rl W → CCRl M → (∃ D', j D' = D) → ∃ A' B', j A' = A ∧ j B' = B ∧ SCS A' ∧ B' ⊆ Rl M := by
  obtain ⟨ψ₀, h0⟩ := (isSuslin_iff_exists_isSemiscale hc).1 hA.1
  obtain ⟨ψ₁, h1⟩ := (isSuslin_iff_exists_isSemiscale hc).1 hA.2
  obtain ⟨R₀, hR₀, hc₀⟩ := exists_codesRel h0
  obtain ⟨R₁, hR₁, hc₁⟩ := exists_codesRel h1
  refine ⟨jn2 (jn2 A B) (jn2 R₀ R₁), jn2_subset _ _, fun M _ _ j hR hcM ⟨D, hD⟩ => ?_⟩
  have h2 : j (DerivedModel.secR (DerivedModel.secR D (num 0)) (num 0)) = A := by
    rw [map_sct₂ j hR, map_sct₂ j hR, hD, sct_jn2_zero (jn2_subset _ _), sct_jn2_zero hA.subset]
  have h3 : j (DerivedModel.secR (DerivedModel.secR D (num 0)) (num 1)) = B := by
    rw [map_sct₂ j hR, map_sct₂ j hR, hD, sct_jn2_zero (jn2_subset _ _), sct_jn2_one hB]
  have h4 : j (DerivedModel.secR (DerivedModel.secR D (num 1)) (num 0)) = R₀ := by
    rw [map_sct₂ j hR, map_sct₂ j hR, hD, sct_jn2_one (jn2_subset _ _), sct_jn2_zero hR₀]
  have h5 : j (DerivedModel.secR (DerivedModel.secR D (num 1)) (num 1)) = R₁ := by
    rw [map_sct₂ j hR, map_sct₂ j hR, hD, sct_jn2_one (jn2_subset _ _), sct_jn2_one hR₁]
  refine ⟨_, _, h2, h3, ⟨?_, ?_⟩, fun _ h => ((mem_sep).1 h).1⟩
  · obtain ⟨ψ, hψ, -⟩ := j.exists_isSemiscale hR (R := DerivedModel.secR (DerivedModel.secR D (num 1)) (num 0))
      (h2.symm ▸ h0) (by rw [h2, h4]; exact hc₀)
    exact hψ.isSuslin hcM
  · have h6 : j (Rl M \ DerivedModel.secR (DerivedModel.secR D (num 0)) (num 0)) = Rl W \ A := by
      rw [j.map_sdiff, hR, h2]
    obtain ⟨ψ, hψ, -⟩ := j.exists_isSemiscale hR (R := DerivedModel.secR (DerivedModel.secR D (num 1)) (num 1))
      (h6.symm ▸ h1) (by rw [h6, h5]; exact hc₁)
    exact hψ.isSuslin hcM

/-- **Reflection of `Σ²₁` facts through a submodel `L(C, ℝ)` with a good tree.** -/
theorem exists_scs_hcSat {M W : Type u} [L.Structure M] [L.Structure W] [IsZF M] [IsZF W] (j : EndEmb M W)
    (hR : j (Rl M) = Rl W) (hAD : AD M) (hDC : DC M) (hgen : ∃ C, C ⊆ Rl M ∧ ∀ x, InL (opair C (Rl M)) x)
    (hT : ∃ (e : Fin 5 → ℕ) (κ T : M), IsGT e κ T (trS T κ) ∧ Last κ T) (φ : (LP 2).BoundedFormula Empty 0)
    {A B : M} (hA : SCS A) (hB : B ⊆ Rl M) (h : HCSat ![j A, j B] φ ![]) :
    ∃ B, B ⊆ Rl W ∧ SCS B ∧ HCSat ![j A, B] φ ![] := by
  obtain ⟨ψ, hψ⟩ := exists_real_jn2.{u} φ
  have hsub : ∀ {B : M}, B ⊆ Rl M → j B ⊆ Rl W := fun hB => hR ▸ j.subset_iff.2 hB
  have key : ∀ B : M, B ⊆ Rl M → (HCSat ![j A, j B] φ ![] ↔ ψ.Real (jn2 A B) ![]) := fun B hB => by
    rw [hψ ⟨W⟩ (j A) (j B) (hsub hA.subset) (hsub hB), ← real₀_iff j hR, map_jn2 j hR]
  obtain ⟨C, hC, hgen⟩ := hgen
  obtain ⟨E, hE, h1⟩ := exists_scs hAD hDC hC hgen hT ψ hA hB ((key B hB).1 h)
  exact ⟨j E, hsub hE.subset, scs_map j hR hE, (key E hE.subset).2 h1⟩

/-- **The reflection hypothesis of Lemma 8.2** holds in a model of AD if either all sets of reals are Suslin, or every
set of reals belongs to a transitive submodel `L(C, ℝ)` with the same reals that satisfies AD and DC and has a good
tree for its largest Suslin cardinal. -/
theorem scsReflection_of_submodels {W : Type u} [L.Structure W] [IsZF W] (hAD : AD W)
    (h : ∀ E, E ⊆ Rl W → ¬ IsSuslin E → ∀ D, D ⊆ Rl W →
      ∃ (M : Type u) (_ : L.Structure M) (_ : IsZF M) (j : EndEmb M W), j (Rl M) = Rl W ∧ AD M ∧ DC M ∧
        (∃ C, C ⊆ Rl M ∧ ∀ x, InL (opair C (Rl M)) x) ∧
        (∃ (e : Fin 5 → ℕ) (κ T : M), IsGT e κ T (trS T κ) ∧ Last κ T) ∧ ∃ D', j D' = D) :
    SCSReflection W := by
  rintro φ A - hA ⟨B, hB, hφ⟩
  by_cases hS : ∀ E, E ⊆ Rl W → IsSuslin E
  · exact ⟨B, hB, ⟨hS B hB, hS _ fun x hx => (mem_sdiff.1 hx).1⟩, hφ⟩
  · push Not at hS
    obtain ⟨E, hE, hE'⟩ := hS
    obtain ⟨D, hD, h1⟩ := exists_code_scs hAD.ccRl hA hB
    obtain ⟨M, _, _, j, hR, h2, h3, h4, h5, h6⟩ := h E hE hE' D hD
    obtain ⟨A', B', rfl, rfl, h7, h8⟩ := h1 M j hR h2.ccRl h6
    exact exists_scs_hcSat j hR h2 h3 h4 h5 φ h7 h8 hφ

end DerivedModel
