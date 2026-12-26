module

public import SetModel

/-!
# One formula defines the evaluation of names

The function `ev g t`, the value of the name `t` for the set `g` of conditions, is defined by the
same formula in all models of ZF (`UT.ev`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem mem_evStep {V : Type u} [L.Structure V] [IsZF V] {g t h z : V} : z ∈ evStep g t h ↔
    (t = chk (psnd t) ∧ z ∈ psnd t) ∨ (¬ t = chk (psnd t) ∧ t = nm (psnd t) ∧
      z ∈ repl (sep (dom (psnd t)) fun c => ∃ s, s ∈ g ∧ opair c s ∈ psnd t) (app h)) := by
  unfold evStep
  by_cases h1 : t = chk (psnd t)
  · rw [ite_eq_left h1]
    exact ⟨fun h => .inl ⟨h1, h⟩, fun h => h.elim (fun h => h.2) fun h => (h.1 h1).elim⟩
  · rw [ite_eq_right h1]
    by_cases h2 : t = nm (psnd t)
    · rw [ite_eq_left h2]
      exact ⟨fun h => .inr ⟨h1, h2, h⟩, fun h => h.elim (fun h => (h1 h.1).elim) fun h => h.2.2⟩
    · rw [ite_eq_right h2]
      exact ⟨fun h => (notMem_empty _ h).elim, fun h => h.elim (fun h => (h1 h.1).elim)
        fun h => (h2 h.2.1).elim⟩

@[defnu] protected theorem UT.evStep (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => evStep (f A c) (g A c) (h A c) := by
  have hf' := hf.comp_init
  have hg' := hg.comp_init
  have hh' := hh.comp_init
  exact .of_mem (UP.congr (by prove_up) fun A c => mem_evStep)

@[defnu] protected theorem UT.ev (hf : UT f) (hg : UT g) : UT fun A c => ev (f A c) (g A c) := by
  unfold SetModel.ev; prove_up

end DerivedModel
