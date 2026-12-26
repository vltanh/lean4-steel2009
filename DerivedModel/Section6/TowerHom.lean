module

public import DerivedModel.Section6.RealCorrectness

/-!
# `Hom_{<l}` of a generic extension by the countable tower

Remark 6.3 of J. R. Steel, *The derived model theorem*. Let `δ` be a Woodin cardinal below the limit
`l` of Woodin cardinals, `J` generic for `ℚ_{<δ}`, and `j : V → N` the generic embedding.

* `exists_new_real_tower`: the extension `V[J]` has a new real.
* `IdxOf.map`: an index defines the same real in a larger model with the same reals.
* `homLt_ne_towJ`: if every real of `V` is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal, then
  `Hom_{<l}` of `V[J]` is not `j(Hom_{<l})`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- An index defines the same real in an end extension with the same reals. -/
theorem IdxOf.map {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    (he : ∀ y, y ∈ Rl U → ∃ x, y = e x) {H a x : W} (ha : a ∈ Rl W) (h : IdxOf H a x) :
    IdxOf (e H) (e a) (e x) := by
  obtain ⟨φ, hφ⟩ := UR.unRel.{u}
  have key : ∀ E y : W, y ∈ Rl W → (UnRel (e E) (e a) (e y) ↔ UnRel E a y) := fun E y hy => by
    have h1 := hφ ⟨U⟩ (e E) (fun i => e (![a, y] i)) fun i => by
      fin_cases i
      exacts [e.mem_Rl_iff.2 ha, e.mem_Rl_iff.2 hy]
    have h2 := hφ ⟨W⟩ E ![a, y] fun i => by
      fin_cases i
      exacts [ha, hy]
    exact h1.trans ((RF.real_endEmb e he φ _).trans h2.symm)
  intro y hy
  obtain ⟨y, rfl⟩ := he y hy
  have hy' := e.mem_Rl_iff.1 hy
  rw [e.eq_iff, ← h y hy']
  constructor
  · rintro ⟨E, hE, h1⟩
    obtain ⟨E, hE', rfl⟩ := e.mem_map.1 hE
    exact ⟨E, hE', (key E y hy').1 h1⟩
  · rintro ⟨E, hE, h1⟩
    exact ⟨e E, e.mem_iff.2 hE, (key E y hy').2 h1⟩

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l δ : V}
  {hlim : IsLim δ} {J : Generic (towerQ δ hlim)} {π : (J.uf (.countable hlim)).Ult → J.Ext}

omit [Countable V] in
/-- The extension by the countable tower has a new real: the reals of `V` are countable in it. -/
theorem exists_new_real_tower (hδ : IsWoodin δ) (J : Generic (towerQ δ hlim)) :
    ∃ x, x ∈ Rl J.Ext ∧ ∀ y, x ≠ J.chkEmb y := by
  by_contra hcon
  push Not at hcon
  have hω : (omega : V) ∈ δ := hδ.1.2.1
  have h1 : Rl V ∈ Vs δ := isTrans_mem_Vs hlim (fun x hx => mem_power.2 (mem_Rl.1 hx).1)
    (power_mem_Vs hlim (prod_mem_Vs hlim (ord_mem_Vs hlim hω) (ord_mem_Vs hlim hω)))
  have h2 : Rl J.Ext ⊆ J.chkEmb (Rl V) := fun x hx => by
    obtain ⟨y, rfl⟩ := hcon x hx
    exact J.chkEmb.mem_iff.2 (J.chkEmb.mem_Rl_iff.1 hx)
  exact not_power_leC omega ((power_omega_leC_Rl.trans (leC_of_subset h2)).trans
    (J.chk_leC_omega hδ.hasStrongEmb h1))

/-- **Remark 6.3.** If every real of `V` is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal, then this
holds in the generic ultrapower `N` for `j(Hom_{<l})`. The models `N` and `V[J]` have the same
reals, and it is false in `V[J]` for `Hom_{<l}` by footnote 5. -/
theorem homLt_ne_towJ (hl : IsLimWoodin l) (h : RealsSigHom l) (hδ : IsWoodin δ) (hδl : δ ∈ l)
    (hπ : J.IsCollapse (.countable hlim) π) :
    HomLt (J.chkEmb l) omega ≠ towJ J π (HomLt l omega) := fun hne => by
  obtain ⟨x, hx, hnew⟩ := exists_new_real_tower hδ J
  have h1 : UP.{u} fun A (c : Fin 1 → A) => ∀ x, x ∈ Rl A → ∃ a, a ∈ Rl A ∧ IsIdx a ∧ IdxOf (c 0) a x := by
    prove_up
  have h2 := (up_j_iff h1 (J.uf (.countable hlim)) ![HomLt l omega]).2 fun x hx => h.exists_index hl hx
  have he : ∀ y, y ∈ Rl J.Ext → ∃ x, y = hπ.emb x := fun y hy =>
    let ⟨x, h⟩ := exists_real_of_isCollapse hδ hπ hy; ⟨x, h.symm⟩
  obtain ⟨x, rfl⟩ := he x hx
  obtain ⟨a, ha, ⟨α, hα, hαO⟩, h3⟩ := h2 x (hπ.emb.mem_Rl_iff.1 hx)
  have h4 := h3.map hπ.emb he ha
  refine absurd (exists_chk_of_index hl (sizeLt_towerQ hδ hδl hlim) J (hπ.emb.mem_Rl_iff.2 ha)
    ⟨hπ.emb α, ?_, hπ.emb.isOrd_iff.2 hαO⟩ hx ?_) fun ⟨y, hy⟩ => hnew y hy
  · rw [← hπ.emb.map_odd]; exact hα.map hπ.emb
  · rw [hne]; exact h4

end DerivedModel
