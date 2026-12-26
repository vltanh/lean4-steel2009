module

public import DerivedModel.Basic.SharpClass
public import SetModel.OrdinalDefinability.HOD

/-!
# The sharp of the reals and truth in `L(ℝ)`

Let `B` be the sharp of `ℝ`, and let `φ` be a formula. Finitely many reals `y` are given by one real `r`, their code.
The formula `atReal τ φ` says that there are `y` with `τ(r, y)` and `φ(y)`. Here `τ` says that `r` is a code of `y`, and
it does not depend on `φ`. The real that codes the natural number `0`, the number of the formula `atReal τ φ` and the
real `r` belongs to `B` if and only if `φ` is true in `L(ℝ)` at the reals that `r` codes (`exists_sharp_number`).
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

/-- The formula `∃ y_0, …, y_{n-1}, ψ`, where the `y_j` are the variables of `ψ` after the first three. -/
def exLast : ∀ n : ℕ, L.BoundedFormula Empty (3 + n) → L.BoundedFormula Empty 3
  | 0, ψ => ψ
  | n + 1, ψ => exLast n ψ.ex

theorem realize_exLast {A : Type u} [L.Structure A] (c : Fin 3 → A) : ∀ {n : ℕ} (ψ : L.BoundedFormula Empty (3 + n)),
    (exLast n ψ).Realize Empty.elim c ↔ ∃ y : Fin n → A, ψ.Realize Empty.elim (Fin.append c y)
  | 0, ψ => by
    have h1 : ∀ y : Fin 0 → A, Fin.append c y = c := fun y => funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
      rw [Fin.append_left]; rfl
    simp only [h1, exLast, exists_const]
  | n + 1, ψ => by
    rw [exLast, realize_exLast c ψ.ex]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.1 hy
      exact ⟨Fin.snoc y a, by rwa [Fin.append_snoc]⟩
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, BoundedFormula.realize_ex.2 ⟨y (Fin.last n), ?_⟩⟩
      rwa [← Fin.append_snoc, Fin.snoc_init_self]

/-- The formula `∃ y_0, …, y_{n-1}, τ(X, r, s, y) ∧ φ(y)` with the free variables `X`, `r`, `s`. -/
def atReal {n : ℕ} (τ : L.BoundedFormula Empty (3 + n)) (φ : L.BoundedFormula Empty n) : L.BoundedFormula Empty 3 :=
  exLast n (τ ⊓ (φ.liftAt 3 0).castLE (Nat.add_comm n 3).le)

theorem realize_atReal {A : Type u} [L.Structure A] {n : ℕ} (τ : L.BoundedFormula Empty (3 + n))
    (φ : L.BoundedFormula Empty n) (c : Fin 3 → A) : (atReal τ φ).Realize Empty.elim c ↔
      ∃ y : Fin n → A, τ.Realize Empty.elim (Fin.append c y) ∧ φ.Realize Empty.elim y := by
  rw [atReal, realize_exLast]
  refine exists_congr fun y => ?_
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_castLE_of_eq (Nat.add_comm n 3),
    BoundedFormula.realize_liftAt (Nat.zero_le n)]
  refine and_congr_right fun _ => iff_of_eq (congrArg _ (funext fun j => ?_))
  have h1 : Fin.cast (Nat.add_comm n 3) (Fin.addNat j 3) = Fin.natAdd 3 j := by
    ext; simp [Nat.add_comm]
  simp only [Function.comp_apply, Nat.not_lt_zero, ite_false, h1, Fin.append_right]

/-- One formula `τ` says in all models that the real `r` codes the finite sequence `y`. -/
theorem exists_decode (n : ℕ) : ∃ τ : L.BoundedFormula Empty (3 + n), ∀ (A : ZModel.{u}) (c : Fin 3 → A)
    (y : Fin n → A), τ.Realize Empty.elim (Fin.append c y) ↔ ∀ j : Fin n, y j = dc j (c 1) := by
  obtain ⟨τ, hτ⟩ : UP.{u} fun A (d : Fin (3 + n) → A) => ∀ j : Fin n, d (Fin.natAdd 3 j) = dc j (d (Fin.castAdd n 1)) :=
    UP.forall_fin fun j => .eq (.var _) (S1T.dc j (.var _)).ut
  refine ⟨τ, fun A c y => (hτ A _).symm.trans ?_⟩
  simp only [Fin.append_right, Fin.append_left]

/-- **The sharp of `ℝ` and truth in `L(ℝ)`.** There are formulas `τ n`, one for each number `n` of free variables, with
the following property. Let `φ` be a formula with `n` free variables, and let `K` be the number of the formula
`atReal (τ n) φ`. In all models of ZF in which the sharp `B` of `ℝ` exists, `φ` is true in `L(ℝ)` at the reals `x` if and
only if the real that codes `0`, `K` and `x` is in `B`. -/
theorem exists_sharp_number : ∃ τ : ∀ n : ℕ, L.BoundedFormula Empty (3 + n),
    ∀ {V : Type u} [L.Structure V] [IsZF V] {B : V}, IsSharp ∅ B → ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (K : ℕ),
      (hfe (num K) : V) = code (atReal (τ n) φ) → ∀ x : Fin n → classSub (InL (Rl V)), (∀ i, (x i : V) ∈ Rl V) →
        (mk ∅ (mk (num K) (en fun i => (x i : V))) ∈ B ↔ φ.Realize Empty.elim x) := by
  choose τ hτ using exists_decode.{u}
  refine ⟨τ, fun {V} _ _ {B} hB {n} φ K hK x hx => ?_⟩
  have hr : en (fun i => (x i : V)) ∈ Rl V := en_mem (cstR_mem empty_mem_omega) (fun _ _ => jn_mem) hx
  rw [hB.mem_iff_rC hK hr]
  have h1 : InL (opair ∅ (Rl V)) (en fun i => (x i : V)) := (inL_right ∅ (Rl V)).mem hr
  let c : Fin 3 → classSub (InL (opair ∅ (Rl V))) :=
    ![⟨_, inL_self _⟩, ⟨_, h1⟩, ⟨∅, inL_left _ _⟩]
  have h2 : (![opair ∅ (Rl V), en fun i => (x i : V), ∅] : Fin 3 → V) = fun i => (c i : V) := by
    funext i; fin_cases i <;> rfl
  have h3 : (fun j : Fin n => ((dc j (c 1) : classSub (InL (opair ∅ (Rl V)))) : V)) = fun j => (x j : V) :=
    funext fun j => (s1t_map (f := fun _ (d : Fin 1 → _) => dc j (d 0)) (S1T.dc j (.var 0))
      (InL.emb (opair ∅ (Rl V))) ![⟨_, h1⟩]).trans (dc_en hx j)
  rw [h2, rC_iff, realize_atReal]
  have h4 : (∃ y, (τ n).Realize Empty.elim (Fin.append c y) ∧ φ.Realize Empty.elim y) ↔
      φ.Realize Empty.elim fun j : Fin n => dc j (c 1) :=
    ⟨fun ⟨y, h5, h6⟩ => (funext ((hτ n ⟨_⟩ c y).1 h5) : y = _) ▸ h6,
      fun h5 => ⟨_, (hτ n ⟨_⟩ c _).2 fun _ => rfl, h5⟩⟩
  rw [h4, ← rC_iff φ x]
  refine (rC_iff φ fun j : Fin n => dc j (c 1)).symm.trans ?_
  rw [h3, inL_opair_empty]

end DerivedModel
