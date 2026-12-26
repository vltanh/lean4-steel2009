module

public import DerivedModel.Section3.Defs

/-!
# Generic correctness, and scales

* For a generic filter `J` on the countable tower `ℚ_{<δ}` and the collapse `π` of the
  generic ultrapower, `towJ J π a` is the value `j(a)` of the generic embedding `j : V → M ⊆ V[J]`.
* `InHk κ x`: the set `x` belongs to `H_κ`: its transitive closure has size less than `κ`.
* `Correct φ a κ X`: the countable set `X` is `(φ, a, κ)`-generically correct (Section 5 of J. R.
  Steel, *The derived model theorem*).
* `IsSigmaF n φ`: the formula `φ` is `Σ_n`. `SigmaElem n M σ`: the function `σ` is a
  `Σ_n`-elementary embedding of the transitive set `M` in the universe.
* `IsScale ψ A`: the sequence `ψ` of norms is a scale on the set `A` of reals. `scaleRel ψ A` is the
  relation `ψ_n(x) ≤ ψ_n(y)` between numbers `n` and members `x`, `y` of `A`, coded by reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The formula `φ` of the language of set theory is `Σ_n`: a `Σ₀` formula is bounded, and a
`Σ_{n+1}` formula is a block of existential quantifiers before the negation of a `Σ_n` formula. -/
inductive IsSigmaF : ℕ → ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop
  | zero {k : ℕ} {φ : L.BoundedFormula Empty k} : IsDelta0 φ → IsSigmaF 0 φ
  | neg {n k : ℕ} {φ : L.BoundedFormula Empty k} : IsSigmaF n φ → IsSigmaF (n + 1) φ.not
  | ex {n k : ℕ} {φ : L.BoundedFormula Empty (k + 1)} : IsSigmaF (n + 1) φ → IsSigmaF (n + 1) φ.ex

variable [IsZF V]

/-- The set `x` belongs to `H_κ`. -/
def InHk (κ x : V) : Prop := SizeLt (tc x) κ

/-- The function `σ : M → V` is a `Σ_n`-elementary embedding in the universe. -/
def SigmaElem (n : ℕ) (M σ : V) : Prop := IsFn σ M ∧
  ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), IsSigmaF n φ → ∀ c : Fin k → V, (∀ i, c i ∈ M) →
    (RIn M φ c ↔ φ.Realize Empty.elim fun i => app σ (c i))

/-- The filter `g` is `N`-generic on the poset `(P, R)` of the transitive set `N`. -/
def IsGenOver (N P R g : V) : Prop := g ⊆ P ∧ (∀ p q, p ∈ g → Le P R p q → q ∈ g) ∧
  (∀ p q, p ∈ g → q ∈ g → ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q) ∧
    ∀ D, D ∈ N → (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ g

/-- The countable set `X`, with `κ, a ∈ X`, is `(φ, a, κ)`-generically correct: if `c` is the
transitive collapse of `X`, onto `N`, then for all posets `P ∈ H_{c(κ)}^N`, all `N`-generic filters
`g` on `P` and all reals `x ∈ N[g]`, `N[g] ⊨ φ[x, c(a)]` if and only if `V ⊨ φ[x, a]`. The paper
asks in addition that `X` is a `Σ_n` elementary submodel of `V`. In Lemma 5.1 this clause can be
left out: club many countable `X ⊆ M` are elementary submodels of `M`, and then `σ''X` is a `Σ_n`
elementary submodel of `V`, because `σ` is `Σ_{n+5}`-elementary. -/
def Correct (φ : L.BoundedFormula Empty 2) (a κ X : V) : Prop :=
  X ≼ᶜ omega ∧ κ ∈ X ∧ a ∈ X ∧ ∃ N c, IsTrans N ∧ IsFunc c X N ∧ (∀ y, y ∈ N → ∃ x, x ∈ X ∧ app c x = y) ∧
    (∀ x y, x ∈ X → y ∈ X → (x ∈ y ↔ app c x ∈ app c y)) ∧
      ∀ P R g, opair P R ∈ N → IsPoset P R → (∃ f α, f ∈ N ∧ α ∈ app c κ ∧ IsInj f (tc P) α) →
        IsGenOver N P R g → ∀ x, x ∈ Rl V → x ∈ repl N (ev g) →
          (RIn (repl N (ev g)) φ ![x, app c a] ↔ φ.Realize Empty.elim ![x, a])

/-- The sequence `ψ` of norms is a scale on the set `A` of reals: it is a semiscale, and its norms
are lower semicontinuous. -/
structure IsScale (ψ A : V) : Prop extends IsSemiscale ψ A where
  lsc : ∀ s x, IsFunc s omega A → x ∈ Rl V → ConvR s x →
    (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) → ∀ m, m ∈ (omega : V) →
      ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i →
        app (app ψ m) x ⊆ app (app ψ m) (app s i)

/-- The relation `ψ_n(x) ≤ ψ_n(y)` for `x, y ∈ A`, as a set of reals: the code of `(n, x, y)` is any
real `jn z (jn x y)` with `z(0) = n`. -/
noncomputable def scaleRel (ψ A : V) : V := sep (Rl V) fun w =>
  evn (odd w) ∈ A ∧ odd (odd w) ∈ A ∧
    app (app ψ (app (evn w) ∅)) (evn (odd w)) ⊆ app (app ψ (app (evn w) ∅)) (odd (odd w))

end Defs

section Tower

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {hl : IsLim δ}

/-- The value `j(a)` of the generic embedding `j : V → M ⊆ V[J]`, where `π` is the collapse of the
generic ultrapower by `J`. -/
noncomputable def towJ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext) (a : V) :
    J.Ext := π ((J.uf (.countable hl)).j a)

end Tower

end DerivedModel
