module

public import DerivedModel.Section2.Defs

/-!
# Provably `Δ¹₂` sets are universally Baire

The remark after Definition 2.16 of J. R. Steel, *The derived model theorem* (p. 286): every
provably-in-ZFC `Δ¹₂` set of reals is `κ`-universally Baire for all `κ`.

## Formulas

A `Σ¹₂` formula (`Sigma12`) is given in Kleene's normal form

  `φ(x, a) : ∃ y ∈ ω^ω, ∀ z ∈ ω^ω, ∃ n ∈ ω, ρ(x ↾ n, a ↾ n, y ↾ n, z ↾ n)`,

where `ρ` is a relation on finite sequences that a bounded formula of set theory defines with the
parameter `V_ω`. So `ρ` is an arithmetical relation, and all recursive relations are of this form. The
set of the reals with `φ(x, a)` is `φ.set a`. One syntactic object gives a set of reals in each model of
set theory. The class of the sets does not change if the matrix of the formula is an arbitrary
arithmetical formula, by the normal form theorem, and it is the class of the lightface `Σ¹₂` sets
for formulas `ρ` that do not use `a`.

The hypothesis "`φ` and `ψ` define complementary sets, provably in ZFC" is stated semantically: for
all reals `x` and `a` of every model of ZFC exactly one of `φ(x, a)` and `ψ(x, a)` holds. By the
completeness theorem and the theorem of Löwenheim and Skolem the models with a universe in one fixed
`Type u` are enough. The generic extensions of `V` are among them.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- A `Σ¹₂` formula in normal form: the matrix is a bounded formula `ρ(w, r, b, s, t)`, where `w`
stands for `V_ω` and the other variables for finite sequences of natural numbers. -/
structure Sigma12 where
  /-- The matrix of the formula. -/
  matrix : L.BoundedFormula Empty 5
  bounded : IsDelta0 matrix

namespace Sigma12

variable (φ : Sigma12)

/-- The formula holds at the reals `x` and `a` of the model `M`:
`∃ y ∀ z ∃ n ρ(x ↾ n, a ↾ n, y ↾ n, z ↾ n)`. -/
def Holds {M : Type u} [L.Structure M] [IsZF M] (x a : M) : Prop :=
  ∃ y, y ∈ Rl M ∧ ∀ z, z ∈ Rl M → ∃ n, n ∈ (omega : M) ∧
    φ.matrix.Realize Empty.elim ![Vs omega, rst x n, rst a n, rst y n, rst z n]

/-- The `Σ¹₂(a)` set `{x : φ(x, a)}` of reals. -/
noncomputable def set {M : Type u} [L.Structure M] [IsZF M] (a : M) : M :=
  sep (Rl M) fun x => φ.Holds x a

@[defnu] protected theorem _root_.SetModel.UP.sigma12Holds {n : ℕ}
    {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => φ.Holds (f A c) (g A c) := by
  have h : UP.{u} fun A (c : Fin 5 → A) => φ.matrix.Realize Empty.elim c := ⟨_, fun _ _ => Iff.rfl⟩
  have h1 : ∀ {m : ℕ} {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f₁ → UT f₂ → UT f₃ →
      UT f₄ → UP fun A c =>
        φ.matrix.Realize Empty.elim ![Vs omega, f₁ A c, f₂ A c, f₃ A c, f₄ A c] :=
    fun {m f₁ f₂ f₃ f₄} h₁ h₂ h₃ h₄ =>
      (h.subst (t := ![fun A _ => Vs omega, f₁, f₂, f₃, f₄]) fun i => by
        fin_cases i
        · exact UT.Vs UT.omega
        all_goals assumption).congr fun A c => iff_of_eq (congrArg _ (funext fun i => by
          fin_cases i <;> rfl))
  have h2 := @h1
  unfold Sigma12.Holds
  exact .ex (.and (by prove_up) (.all (.imp (by prove_up) (.ex (.and (by prove_up)
    (h2 (by prove_up) (by prove_up) (by prove_up) (by prove_up)))))))

theorem mem_set {M : Type u} [L.Structure M] [IsZF M] {x a : M} :
    x ∈ φ.set a ↔ x ∈ Rl M ∧ φ.Holds x a := by
  have h : UP.{u} fun A (c : Fin 2 → A) => φ.Holds (c 0) (c 1) :=
    UP.sigma12Holds φ (UT.var 0) (UT.var 1)
  exact mem_sep (h := DP.comp₂ (h.dp ⟨M⟩) (by prove_def) (by prove_def))

end Sigma12

/-- The formulas `φ` and `ψ` define complementary sets of reals, provably in ZFC: in every model of
ZFC, for each real `a`, a real satisfies exactly one of `φ(x, a)` and `ψ(x, a)`. -/
def ProvablyCompl (φ ψ : Sigma12) : Prop :=
  ∀ (M : Type u) [L.Structure M] [IsZFC M] (x a : M), x ∈ Rl M → a ∈ Rl M →
    (φ.Holds x a ↔ ¬ ψ.Holds x a)

/-- Every provably-in-ZFC `Δ¹₂` set of reals is `κ`-universally Baire for all `κ`: if the `Σ¹₂`
formulas `φ` and `ψ` define complementary sets, provably in ZFC, then `{x : φ(x, a)}` is
`κ`-universally Baire for every real `a` and every cardinal `κ`. (`text:provably-delta12`) -/
theorem provablyDelta12_isUBk {φ ψ : Sigma12} (h : ProvablyCompl.{u} φ ψ) {V : Type u}
    [L.Structure V] [IsZFC V] {a κ : V} (ha : a ∈ Rl V) (hκ : IsCard κ) :
    IsUBk κ omega (φ.set a) := by
  sorry

end DerivedModel
