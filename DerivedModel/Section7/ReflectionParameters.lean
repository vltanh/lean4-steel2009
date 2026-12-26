module

public import DerivedModel.Section3.ClosureTransfer

/-!
# Theorem 3.6 with hereditarily countable parameters

Theorem 3.6 of J. R. Steel, *The derived model theorem*, for formulas whose parameters are
hereditarily countable sets. The parameters are replaced by reals that code them.

* `IsCo.wfr`, `NodeCode.map`: a code of a hereditarily countable set in the sense of `NodeCode`
  codes the same set in larger models.
* `hcSat_iff_ext`: if `B` is the extension `A^{V[G]}` of `A ∈ Hom_{<l}` in a `<l`-generic extension
  `V[G]`, then `(HC, ∈, A)` is an elementary substructure of `(HC^{V[G]}, ∈, B)`, for finitely many
  sets `A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- A relation on `ω` that has a collapse is well-founded. -/
theorem IsCo.wfr {W : Type u} [L.Structure W] [IsZF W] {z c : W} (h : IsCo z c) : WFR z := by
  rintro ⟨d, hd, hz⟩
  have hd := mem_Rl.1 hd
  have h0 : (app c (app d ∅)) ∈ repl omega fun m => app c (app d m) :=
    (mem_repl).2 ⟨∅, empty_mem_omega, rfl⟩
  obtain ⟨y, hy, hmin⟩ := IsZ.foundation _ ⟨_, h0⟩
  obtain ⟨m, hm, rfl⟩ := (mem_repl).1 hy
  exact hmin _ ((h _ (hd.app_mem hm) _).2 ⟨_, hd.app_mem (succ_mem_omega hm), hz m hm, rfl⟩)
    ((mem_repl).2 ⟨succ m, succ_mem_omega hm, rfl⟩)

/-- A code of a hereditarily countable set codes the same set in larger models. -/
theorem NodeCode.map {W N : Type u} [L.Structure W] [L.Structure N] [IsZF W] [IsZF N] (e : EndEmb W N)
    {z x : W} (h : NodeCode z x) : NodeCode (e z) (e x) := by
  obtain ⟨hz, -, c, hc, rfl⟩ := h
  have hr : ∀ {i j}, NodeRel (e z) (e j) (e i) ↔ NodeRel z j i := fun {i j} => by
    rw [NodeRel, NodeRel, ← e.map_pr, ← e.map_app, ← e.map_empty, e.eq_iff]
  have h1 : IsCo (e z) (e c) := fun i hi w => by
    rw [← e.map_omega] at hi
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    rw [← e.map_app]
    constructor
    · intro hw
      obtain ⟨w, hw', rfl⟩ := e.mem_map.1 hw
      obtain ⟨j, hj, h2, rfl⟩ := (hc i hi' w).1 hw'
      exact ⟨e j, by rw [← e.map_omega]; exact e.mem_iff.2 hj, hr.2 h2, e.map_app _ _⟩
    · rintro ⟨j, hj, h2, rfl⟩
      rw [← e.map_omega] at hj
      obtain ⟨j, hj', rfl⟩ := e.mem_map.1 hj
      rw [← e.map_app]
      exact e.mem_iff.2 ((hc i hi' _).2 ⟨j, hj', hr.1 h2, rfl⟩)
  exact ⟨e.mem_Rl_iff.2 hz, h1.wfr, e c, h1, by rw [← e.map_empty, ← e.map_app]⟩

variable {V : Type u} [L.Structure V] [IsZFC V] {l : V}

/-- **Theorem 3.6 with hereditarily countable parameters.** If `B_i = A_i^{V[G]}` for
`A_i ∈ Hom_{<l}` and a `<l`-generic extension `V[G]`, then `(HC, ∈, A)` is an elementary
substructure of `(HC^{V[G]}, ∈, B)`. -/
theorem hcSat_iff_ext (hl : IsLimWoodin l) {ℙ : ForcingNotion V} {G : Generic ℙ} (hℙ : SizeLt ℙ.P l)
    {k n : ℕ} {A : Fin k → V} {B : Fin k → G.Ext} (h : ∀ i, IsExtn l G (A i) (B i))
    (φ : (LP k).BoundedFormula Empty n) (c : Fin n → HC V) (d : Fin n → HC G.Ext)
    (hcd : ∀ i, (d i).1 = G.chkEmb (c i).1) : HCSat A φ c ↔ HCSat B φ d := by
  obtain ⟨E, E', h1, h2, h3⟩ := exists_isExtn_sct hl hℙ h
  obtain ⟨ψ, hψ⟩ := exists_real_on_codes.{u} φ
  choose z hz using fun i => (c i).2.exists_nodeCode
  have h4 := hψ ⟨V⟩ E z c hz
  have h5 := hψ ⟨G.Ext⟩ E' (fun i => G.chkEmb (z i)) d fun i => hcd i ▸ (hz i).map G.chkEmb
  rw [show (fun i : Fin k => secR E (num i)) = A from funext h2] at h4
  rw [show (fun i : Fin k => secR E' (num i)) = B from funext h3] at h5
  exact h4.trans ((h1.real_iff hl hℙ ψ fun i => (hz i).1).symm.trans h5.symm)

end DerivedModel
