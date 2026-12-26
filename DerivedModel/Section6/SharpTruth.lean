module

public import DerivedModel.Basic.SharpClass

/-!
# The sharp of the reals and truth in `L(ℝ)`

Let `B` be the sharp of `ℝ`. The real that codes the natural number `0`, a formula and finitely many reals belongs to
`B` if and only if the formula is true in `L(ℝ)` at these reals (`exists_sharp_number`). This is the case of
`IsSharp.mem_iff_rC` for formulas without the parameter `(∅, ℝ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

open Sharp

theorem inL_opair_empty {V : Type u} [L.Structure V] [IsZF V] (X : V) : InL (opair ∅ X) = InL X := by
  have h1 : InL X (opair ∅ X) := by
    have h2 := (InL.emb X).map_opair ∅ ⟨X, inL_self X⟩
    rw [EndEmb.map_empty] at h2
    exact h2 ▸ (opair ∅ (⟨X, inL_self X⟩ : classSub (InL X))).property
  exact funext fun x => propext ⟨InL.trans h1, InL.trans (inL_right ∅ X)⟩

/-- **The sharp of `ℝ` and truth in `L(ℝ)`.** For every formula `φ` there is a natural number `K`
such that in all models of ZF in which the sharp `B` of `ℝ` exists, `φ` is true in `L(ℝ)` at the
reals `x` if and only if the real that codes `0`, `K` and `x` is in `B`. -/
theorem exists_sharp_number {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ K : ℕ, ∀ {V : Type u} [L.Structure V] [IsZF V] {B : V}, IsSharp ∅ B →
      ∀ x : Fin n → classSub (InL (Rl V)), (∀ i, (x i : V) ∈ Rl V) →
        (mk ∅ (mk (num K) (en fun i => (x i : V))) ∈ B ↔ φ.Realize Empty.elim x) := by
  have hφ : UP.{u} fun A (c : Fin 3 → A) => φ.Realize Empty.elim fun j : Fin n => dc j (c 1) :=
    UP.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩
      (t := fun j A c => dc j (c 1)) fun j => (S1T.dc j (.var 1)).ut
  obtain ⟨ψ, hψ⟩ := hφ
  obtain ⟨K, hK⟩ := Nb.code.{u} ψ
  refine ⟨K, fun {V} _ _ {B} hB x hx => ?_⟩
  have hr : en (fun i => (x i : V)) ∈ Rl V := en_mem (cstR_mem empty_mem_omega) (fun _ _ => jn_mem) hx
  rw [hB.mem_iff_rC (hK ⟨V⟩) hr]
  have h1 : InL (opair ∅ (Rl V)) (en fun i => (x i : V)) := (inL_right ∅ (Rl V)).mem hr
  let c : Fin 3 → classSub (InL (opair ∅ (Rl V))) :=
    ![⟨_, inL_self _⟩, ⟨_, h1⟩, ⟨∅, inL_left _ _⟩]
  have h2 : (![opair ∅ (Rl V), en fun i => (x i : V), ∅] : Fin 3 → V) = fun i => (c i : V) := by
    funext i; fin_cases i <;> rfl
  have h3 : (fun j : Fin n => ((dc j (c 1) : classSub (InL (opair ∅ (Rl V)))) : V)) = fun j => (x j : V) :=
    funext fun j => (s1t_map (f := fun _ (d : Fin 1 → _) => dc j (d 0)) (S1T.dc j (.var 0))
      (InL.emb (opair ∅ (Rl V))) ![⟨_, h1⟩]).trans (dc_en hx j)
  rw [h2, rC_iff, ← hψ ⟨_⟩ c, ← rC_iff φ x]
  refine (rC_iff φ fun j : Fin n => dc j (c 1)).symm.trans ?_
  rw [h3, inL_opair_empty]

end DerivedModel
