module

public import DerivedModel.Section8.Remark8_4SDefs
public import DerivedModel.Section8.Remark8_4Level

/-!
# Levels over the sets below one set of reals

Let `C` be a set of reals and `segW C` the set of the sets of reals strictly below `C` in the Wadge
order. Each element of a level `L_ζ(segW C)` is definable from `C`, a real and ordinals, so the
levels have elementary hulls that are images of the reals.

* `exists_level_iff_inL`: the existence of a level over `segW C` with a given property is absolute
  between `L(C, ℝ)` and `V`.
* `exists_level_lt_theta`: if a level over `segW C` satisfies a formula, then a level `L_ζ(segW C)`
  with `ζ < Θ` does.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Absoluteness -/

section Absolute

variable {V : Type u} [L.Structure V] [IsZF V] {C : V}

/-- The existence of a level over the sets below `C` with a given property is absolute between
`L(C, ℝ)` and `V`. -/
theorem exists_level_iff_inL (χ : L.BoundedFormula Empty 2)
    (A : classSub (InL (opair C (Rl V)))) :
    (∃ ζ, IsOrd ζ ∧ RIn (Lv (segW (InL.set C)) ζ) χ ![A, segW (InL.set C)]) ↔
      ∃ ζ, IsOrd ζ ∧ RIn (Lv (segW C) ζ) χ ![(A : V), segW C] := by
  let e := InL.emb (opair C (Rl V))
  have h0 : e (segW (InL.set C)) = segW C := map_segW e (InL.coe_Rl C)
  have key : ∀ ζ : classSub (InL (opair C (Rl V))),
      RIn (Lv (segW C) (e ζ)) χ ![(A : V), segW C] ↔
        RIn (Lv (segW (InL.set C)) ζ) χ ![A, segW (InL.set C)] := fun ζ => by
    have h1 : e (Lv (segW (InL.set C)) ζ) = Lv (segW C) (e ζ) := by
      rw [EndEmb.map_Lv, h0]
    rw [← h1, ← e.rIn_iff]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i
    · rfl
    · exact h0.symm
  constructor
  · rintro ⟨ζ, hζ, h⟩
    exact ⟨e ζ, e.isOrd_iff.2 hζ, (key ζ).2 h⟩
  · rintro ⟨ζ, hζ, h⟩
    obtain ⟨ζ', rfl⟩ := InL.exists_ord (opair C (Rl V)) hζ
    exact ⟨ζ', e.isOrd_iff.1 hζ, (key ζ').1 h⟩

end Absolute

/-! ### Levels below `Θ` -/

section Bound

variable {V : Type u} [L.Structure V] [IsZF V] {A C θ : V}

/-- **Levels below `Θ`.** If a level over the set of the sets below `C` satisfies a formula, then
there is such a level `L_ζ(segW C)` with `ζ < Θ`: the collapse of a hull of a larger level that is
an image of the reals. -/
theorem exists_level_lt_theta (hθ : IsTheta θ) (hC : C ⊆ Rl V) (hA : A ∈ segW C) {χ : L.BoundedFormula Empty 2}
    (h : ∃ ζ, IsOrd ζ ∧ RIn (Lv (segW C) ζ) χ ![A, segW C]) :
    ∃ ζ, ζ ∈ θ ∧ RIn (Lv (segW C) ζ) χ ![A, segW C] := by
  let X : V := segW C
  obtain ⟨N, γ, hN, hNL, hAN, hXN, -, hγN, hc⟩ :=
    exists_level_collapse (E := X) ((inL_self X).mem hA) (inL_self X) h
  have h0N : (∅ : V) ∈ N := hN.empty_mem ⟨_, hXN⟩
  have hXR : ∀ {B}, B ∈ X → B ⊆ Rl V := fun hB => (mem_segW.1 hB).1.subset
  -- the hull
  let T : V := sep N fun z => z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X
  have hT : ∀ z, z ∈ T ↔ z ∈ N ∧ (z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X) := fun z => mem_sep
  have hTt : IsTrans T := fun y hy z hz => by
    obtain ⟨h6, h7⟩ := (hT y).1 hy
    refine (hT z).2 ⟨hN _ h6 _ hz, ?_⟩
    rcases h7 with h7 | h7 | h7
    · exact .inl (isTrans_Vs isOrd_omega y h7 z hz)
    · exact .inl (Rl_subset_Vs_omega h7 z hz)
    · exact .inr (.inl (hXR h7 z hz))
  let D : V := sep N fun z => (z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X) ∨ z = X ∨ z = γ
  have hD : ∀ z, z ∈ D ↔ z ∈ N ∧ ((z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X) ∨ z = X ∨ z = γ) := fun z => mem_sep
  have hXI : IsImR X := (isImR_wLe hC).of_subset (fun B hB => (mem_sep).2
    ⟨mem_power.2 (hXR hB), (mem_segW.1 hB).1⟩) ⟨A, hA⟩
  have hDI : IsImR D := by
    refine (((isImR_Vs_omega.union isImR_Rl).union hXI).union (isImR_upair X γ)).of_subset (fun z hz => ?_)
      ⟨X, (hD X).2 ⟨hXN, .inr (.inl rfl)⟩⟩
    rw [mem_union, mem_union, mem_union, mem_upair]
    have h6 := ((hD z).1 hz).2
    tauto
  obtain ⟨H, hDH, hHN, hHI, hHW⟩ := exists_closed_isImR (N := N) (P := D)
    (Wit := fun c s r => rkWit N (opair C r) c s) (fun c s r => rkWit_mem h0N _ _ _) hDI fun z hz => ((hD z).1 hz).1
  have hS : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq H → (s ∈ Sat H c ↔ s ∈ Sat N c) :=
    mem_Sat_iff_of_witness hHN fun c hc s hs ⟨y, hy, h6⟩ => by
      obtain ⟨r, hr, h7⟩ := isODR_of_inL hC ((inL_segW C).trans (hNL y hy))
      exact ⟨_, hHW c hc s hs r hr, rkWit_spec hy h7 h6⟩
  have hTH : T ⊆ H := fun z hz => hDH _ ((hD z).2 ⟨((hT z).1 hz).1, .inl ((hT z).1 hz).2⟩)
  have hXT : X ⊆ T := fun z hz => (hT z).2 ⟨hN _ hXN _ hz, .inr (.inr hz)⟩
  have hcX : col H X = X := col_eq_self hTt hTH hXT
  have hcA : col H A = A := col_eq_self hTt hTH (hTt _ (hXT _ hA))
  obtain ⟨ζ, hζ, h1⟩ := hc θ hθ H hHN hHI hS (hTH _ (hXT _ hA)) (hDH _ ((hD _).2 ⟨hXN, .inr (.inl rfl)⟩))
    (hDH _ ((hD _).2 ⟨hγN, .inr (.inr rfl)⟩))
  rw [hcX, hcA] at h1
  exact ⟨ζ, hζ, h1⟩

end Bound

end DerivedModel
