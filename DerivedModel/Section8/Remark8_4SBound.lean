module

public import DerivedModel.Section8.Remark8_4SDefs
public import DerivedModel.Section8.Remark8_4Level

/-!
# Levels over the sets below one set of reals

Let `C` be a set of reals and `wlow C` the set of the sets of reals strictly below `C` in the Wadge order. Each element
of a level `L_ζ(wlow C)` is definable from `C`, a real and ordinals, so the levels have elementary hulls that are images
of the reals.

* `EndEmb.map_wlow`: the function `wlow` is absolute between models with the same reals.
* `inL_wlow`: the set `wlow C` belongs to `L(C, ℝ)`.
* `exists_level_iff_inL`: the existence of a level over `wlow C` with a given property is absolute between `L(C, ℝ)` and
  `V`.
* `exists_level_lt_theta`: if a level over `wlow C` satisfies a formula, then a level `L_ζ(wlow C)` with `ζ < Θ` does.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Absoluteness -/

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

/-- The set of the sets of reals strictly below `C` is the same in two models with the same reals. -/
theorem _root_.SetModel.EndEmb.map_wlow (e : EndEmb W U) (hR : e (Rl W) = Rl U) (C : W) :
    e (wlow C) = wlow (e C) := SetModel.ext fun D => by
  rw [e.mem_map]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_wlow.1 hB
    exact mem_wlow.2 ⟨hR ▸ e.subset_iff.2 h1, (e.wLe_iff hR).2 h2, fun h => h3 ((e.wLe_iff hR).1 h)⟩
  · intro hD
    obtain ⟨h1, h2, h3⟩ := mem_wlow.1 hD
    obtain ⟨a, ha, -, rfl⟩ := h2.exists_rd
    obtain ⟨a', -, rfl⟩ := e.mem_map.1 (hR ▸ ha)
    have h4 : rd (e C) (e a') = e (rd C a') := (e.map_rd hR C a').symm
    rw [h4] at h2 h3 ⊢
    exact ⟨_, mem_wlow.2 ⟨rd_subset _ _, (e.wLe_iff hR).1 h2, fun h => h3 ((e.wLe_iff hR).2 h)⟩, rfl⟩

variable {V : Type u} [L.Structure V] [IsZF V] {C : V}

theorem coe_wlow_inL (C : V) :
    ((wlow (InL.set C) : classSub (InL (opair C (Rl V)))) : V) = wlow C :=
  EndEmb.map_wlow (InL.emb (opair C (Rl V))) (InL.coe_Rl C) (InL.set C)

theorem inL_wlow (C : V) : InL (opair C (Rl V)) (wlow C) := by
  rw [← coe_wlow_inL]; exact (wlow (InL.set C)).2

/-- The existence of a level over the sets below `C` with a given property is absolute between `L(C, ℝ)` and `V`. -/
theorem exists_level_iff_inL (χ : L.BoundedFormula Empty 2)
    (A : classSub (InL (opair C (Rl V)))) :
    (∃ ζ, IsOrd ζ ∧ RIn (Lv (wlow (InL.set C)) ζ) χ ![A, wlow (InL.set C)]) ↔
      ∃ ζ, IsOrd ζ ∧ RIn (Lv (wlow C) ζ) χ ![(A : V), wlow C] := by
  let e := InL.emb (opair C (Rl V))
  have key : ∀ ζ : classSub (InL (opair C (Rl V))),
      RIn (Lv (wlow C) (e ζ)) χ ![(A : V), wlow C] ↔
        RIn (Lv (wlow (InL.set C)) ζ) χ ![A, wlow (InL.set C)] := fun ζ => by
    have h1 : e (Lv (wlow (InL.set C)) ζ) = Lv (wlow C) (e ζ) := by
      rw [EndEmb.map_Lv]; exact congrArg (Lv · (e ζ)) (coe_wlow_inL C)
    rw [← h1, ← e.rIn_iff]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i
    · rfl
    · exact (coe_wlow_inL C).symm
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

/-- **Levels below `Θ`.** If a level over the set of the sets below `C` satisfies a formula, then there is such a level
`L_ζ(wlow C)` with `ζ < Θ`: the collapse of a hull of a larger level that is an image of the reals. -/
theorem exists_level_lt_theta (hθ : IsTheta θ) (hC : C ⊆ Rl V) (hA : A ∈ wlow C) {χ : L.BoundedFormula Empty 2}
    (h : ∃ ζ, IsOrd ζ ∧ RIn (Lv (wlow C) ζ) χ ![A, wlow C]) :
    ∃ ζ, ζ ∈ θ ∧ RIn (Lv (wlow C) ζ) χ ![A, wlow C] := by
  classical
  let X : V := wlow C
  let e := InL.emb X
  have hL := InL.forall_base X
  obtain ⟨a, ha⟩ : ∃ a, e a = A := ⟨⟨A, InL.base X |>.2.mem hA⟩, rfl⟩
  obtain ⟨γ, hγ, h1⟩ : ∃ γ, IsOrd γ ∧ RIn (Lv (InL.base X) γ) χ ![a, InL.base X] := by
    obtain ⟨ζ, hζ, h1⟩ := h
    obtain ⟨γ, rfl⟩ := InL.exists_ord X hζ
    refine ⟨γ, e.isOrd_iff.1 hζ, (e.rIn_iff χ _).1 ?_⟩
    rw [e.map_Lv]
    change RIn (Lv X (e γ)) χ _
    convert h1 using 1
    funext i; fin_cases i
    · exact ha
    · rfl
  -- a level `N` in which this is expressed by a formula `ψ`
  obtain ⟨ψ, -, -, hψ, hψ'⟩ := (s1_level χ).exists_rIn
  obtain ⟨t, ht⟩ := hψ' ⟨classSub (InL X)⟩ ![a, InL.base X, γ] ⟨hγ, h1⟩
  obtain ⟨ν, hν, h3⟩ := InL.exists_level_of_fin (X := InL.base X) ![a, InL.base X, γ, t] fun i => hL _
  have h4 := ht _ (isTrans_Lv (InL.base X) ν)
    (fun i => by fin_cases i <;> [exact h3 0; exact h3 1; exact h3 2]) (h3 3)
  obtain ⟨N, hNe⟩ : ∃ N : V, N = Lv X (e ν) := ⟨_, rfl⟩
  have he : e (Lv (InL.base X) ν) = N := by rw [EndEmb.map_Lv, hNe]; rfl
  have hN : IsTrans N := hNe ▸ isTrans_Lv _ _
  have h5 : RIn N ψ ![A, X, e γ] := by
    have h6 := (e.rIn_iff ψ _).2 h4
    rw [he] at h6
    convert h6 using 1
    funext i; fin_cases i <;> [exact ha.symm; rfl; rfl]
  have hm : ∀ {x : classSub (InL X)}, x ∈ Lv (InL.base X) ν → e x ∈ N :=
    fun {x} hx => by rw [← he]; exact e.mem_iff.2 hx
  have haN : A ∈ N := ha ▸ hm (h3 0)
  have hXN : X ∈ N := hm (h3 1)
  have hγN : e γ ∈ N := hm (h3 2)
  have h0N : (∅ : V) ∈ N := hN.empty_mem ⟨_, hXN⟩
  -- the hull and its collapse
  let T : V := sep N fun z => z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X
  have hT : ∀ z, z ∈ T ↔ z ∈ N ∧ (z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X) := fun z => mem_sep
  have hTt : IsTrans T := fun y hy z hz => by
    obtain ⟨h6, h7⟩ := (hT y).1 hy
    refine (hT z).2 ⟨hN _ h6 _ hz, ?_⟩
    rcases h7 with h7 | h7 | h7
    · exact .inl (isTrans_Vs isOrd_omega y h7 z hz)
    · exact .inl (Rl_subset_Vs_omega h7 z hz)
    · exact .inr (.inl ((mem_wlow.1 h7).1 z hz))
  let D : V := sep N fun z => (z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X) ∨ z = X ∨ z = e γ
  have hD : ∀ z, z ∈ D ↔ z ∈ N ∧ ((z ∈ Vs (omega : V) ∨ z ∈ Rl V ∨ z ∈ X) ∨ z = X ∨ z = e γ) := fun z => mem_sep
  have hXI : IsImR X := (isImR_wLe hC).of_subset (fun B hB => (mem_sep).2
    ⟨mem_power.2 (mem_wlow.1 hB).1, (mem_wlow.1 hB).2.1⟩) ⟨A, hA⟩
  have hDI : IsImR D := by
    refine (((isImR_Vs_omega.union isImR_Rl).union hXI).union (isImR_upair X (e γ))).of_subset (fun z hz => ?_)
      ⟨X, (hD X).2 ⟨hXN, .inr (.inl rfl)⟩⟩
    rw [mem_union, mem_union, mem_union, mem_upair]
    have h6 := ((hD z).1 hz).2
    tauto
  obtain ⟨H, hDH, hHN, hHI, hHW⟩ := exists_closed_isImR (N := N) (P := D)
    (Wit := fun c s r => rkWit N (opair C r) c s) (fun c s r => rkWit_mem h0N _ _ _) hDI fun z hz => ((hD z).1 hz).1
  have hS : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq H → (s ∈ Sat H c ↔ s ∈ Sat N c) :=
    mem_Sat_iff_of_witness hHN fun c hc s hs ⟨y, hy, h6⟩ => by
      obtain ⟨r, hr, h7⟩ := isODR_of_inL hC ((inL_wlow C).trans ⟨e ν, e.isOrd_iff.2 hν, hNe ▸ hy⟩)
      exact ⟨_, hHW c hc s hs r hr, rkWit_spec hy h7 h6⟩
  have hTV : TV H N := .of_sat hHN hHI.nonempty hS
  have hTH : T ⊆ H := fun z hz => hDH _ ((hD z).2 ⟨((hT z).1 hz).1, .inl ((hT z).1 hz).2⟩)
  have hXT : X ⊆ T := fun z hz => (hT z).2 ⟨hN _ hXN _ hz, .inr (.inr hz)⟩
  have hcX : col H X = X := col_eq_self hTt hTH hXT
  have hcA : col H A = A := col_eq_self hTt hTH (hTt _ (hXT _ hA))
  have haH : A ∈ H := hTH _ (hXT _ hA)
  have hXH : X ∈ H := hDH _ ((hD _).2 ⟨hXN, .inr (.inl rfl)⟩)
  have hγH : e γ ∈ H := hDH _ ((hD _).2 ⟨hγN, .inr (.inr rfl)⟩)
  have h6 : RIn (clp H) ψ ![A, X, col H (e γ)] := by
    have h7 := (hTV.rIn hN ψ (c := ![A, X, e γ])
      fun i => by fin_cases i <;> [exact haH; exact hXH; exact hγH]).2 h5
    convert h7 using 1
    funext i; fin_cases i <;> [exact hcA.symm; exact hcX.symm; rfl]
  have hγc : col H (e γ) ∈ clp H := mem_clp.2 ⟨_, hγH, rfl⟩
  obtain ⟨h7, h8⟩ := hψ ⟨V⟩ (clp H) ![A, X, col H (e γ)] (isTrans_clp H) (fun i => by
    fin_cases i
    · exact mem_clp.2 ⟨_, haH, hcA.symm⟩
    · exact mem_clp.2 ⟨_, hXH, hcX.symm⟩
    · exact hγc) h6
  have hcI : IsImR (clp H) := hHI.image (F := col H) (fun z hz => mem_clp.2 ⟨z, hz, rfl⟩)
    fun y hy => let ⟨z, hz, h⟩ := mem_clp.1 hy; ⟨z, hz, h.symm⟩
  refine ⟨col H (e γ), (hθ.2 _).2 ⟨h7, ?_⟩, h8⟩
  by_cases h9 : col H (e γ) = ∅
  · exact .inl h9
  · exact .inr (hcI.of_subset (isTrans_clp H _ hγc) (nonempty_iff.1 h9))

end Bound

end DerivedModel
