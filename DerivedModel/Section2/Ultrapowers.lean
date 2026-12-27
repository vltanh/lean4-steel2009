module

public import DerivedModel.Section2.Defs

/-!
# Ultrapowers by measures and by towers of measures

For an ultrafilter `μ ∈ V` on the set `I`, `MUlt I μ` is the ultrapower `Ult(V, μ)`, formed with the
functions of `V` with domain `I`. For a tower `μ = ⟨μ_n : n < ω⟩` of measures on `Z`, the elements
of the direct limit `Ult(V, ⟨μ_n⟩)` are given by pairs `(n, f)`, where `f` represents an element of
`Ult(V, μ_n)`. `MemT` is the membership relation of the direct limit for such pairs, and `TowerWF`
says that it has no descending sequence in `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The functions of `V` with domain `I`. -/
def Fnc (I : V) : Type u := {f : V // IsFn f I}

/-- The functions `f` and `g` are equal at `μ`-almost all `i ∈ I`. -/
def EqU (I μ f g : V) : Prop := sep I (fun i => app f i = app g i) ∈ μ

/-- `f(i) ∈ g(i)` for `μ`-almost all `i ∈ I`. -/
def MemU (I μ f g : V) : Prop := sep I (fun i => app f i ∈ app g i) ∈ μ

@[defn] protected theorem DP.eqU {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => EqU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold EqU; prove_def

@[defn] protected theorem DP.memU {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => MemU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold MemU; prove_def

/-- The ultrapower `Ult(V, μ)`: the classes `[f]_μ` of the functions of `V` with domain `I`. -/
def MUlt (I μ : V) : Type u := Quot fun f g : Fnc I => EqU I μ f.1 g.1

/-- The element `[f]_μ` of the ultrapower. -/
def MUlt.mk {I : V} (μ : V) (f : Fnc I) : MUlt I μ := Quot.mk _ f

/-- Membership in the ultrapower. -/
def MUlt.Mem {I μ : V} (x y : MUlt I μ) : Prop :=
  ∃ f g : Fnc I, x = .mk μ f ∧ y = .mk μ g ∧ MemU I μ f.1 g.1

instance (I μ : V) : L.Structure (MUlt I μ) where
  funMap f := f.elim
  RelMap | .mem => fun w => (w 0).Mem (w 1)

/-- The function `f*(u) = f(u ↾ m)` on `Z^{<ω}`. -/
noncomputable def pull (Z m f : V) : V := lam (FinSeq Z) fun u => app f (rst u m)

/-- The pair `(n, f)` is an element of the pair `(m, g)` in the ultrapower by the tower `μ`: for some
`k` with `n, m ≤ k`, `f(u ↾ n) ∈ g(u ↾ m)` for `μ_k`-almost all `u`. -/
def MemT (Z μ n f m g : V) : Prop := ∃ k, k ∈ (omega : V) ∧ n ⊆ k ∧ m ⊆ k ∧
  MemU (FinSeq Z) (app μ k) (pull Z n f) (pull Z m g)

/-- The ultrapower `Ult(V, ⟨μ_n : n < ω⟩)` by a tower is well-founded in the sense of `V`: there are no
sequences `⟨n_i⟩` of natural numbers and `⟨f_i⟩` of functions on `Z^{<ω}` in `V` for which the elements
of the ultrapower that are given by the pairs `(n_i, f_i)` form a descending sequence. -/
def TowerWF (Z μ : V) : Prop := ¬ ∃ k f, IsFunc k omega omega ∧ IsFn f omega ∧
  (∀ i, i ∈ (omega : V) → IsFn (app f i) (FinSeq Z)) ∧
    ∀ i, i ∈ (omega : V) → MemT Z μ (app k (succ i)) (app f (succ i)) (app k i) (app f i)

end DerivedModel
