module

public import SetModel

/-!
# The hereditarily countable sets with additional predicates

* `LP k`: the first-order language of set theory with `k` additional unary predicate symbols.
* `HC V`: the hereditarily countable sets of the model `V`, those with a countable transitive
  closure.
* `HCSat A φ c`: the formula `φ` of `LP k` is true at `c` in the structure
  `(HC, ∈, A_0, …, A_{k-1})`, where the `i`-th predicate symbol is interpreted by `A_i ∩ HC`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The relation symbols of the language of set theory with `k` unary predicate symbols. -/
inductive RelP (k : ℕ) : ℕ → Type
  | mem : RelP k 2
  | pred (i : Fin k) : RelP k 1

/-- The language of set theory with `k` unary predicate symbols. -/
def LP (k : ℕ) : Language.{0, 0} := ⟨fun _ => Empty, RelP k⟩

variable {V : Type u} [L.Structure V] [IsZF V] {k n : ℕ}

/-- The set `x` is hereditarily countable: its transitive closure is countable. -/
def IsHC (x : V) : Prop := tc x ≼ᶜ omega

variable (V) in
/-- The hereditarily countable sets of the model `V`. -/
def HC : Type u := {x : V // IsHC x}

/-- The structure `(HC, ∈, A_0, …, A_{k-1})`. -/
@[instance_reducible] def hcStr (A : Fin k → V) : (LP k).Structure (HC V) where
  funMap f := f.elim
  RelMap | .mem => fun w => (w 0).1 ∈ (w 1).1
         | .pred i => fun w => (w 0).1 ∈ A i

/-- The formula `φ` is true at `c` in the structure `(HC, ∈, A_0, …, A_{k-1})`. -/
def HCSat (A : Fin k → V) (φ : (LP k).BoundedFormula Empty n) (c : Fin n → HC V) : Prop :=
  letI := hcStr A
  φ.Realize Empty.elim c

/-- Hereditarily countable sets given by the reals `x_0, …, x_{n-1}`, for formulas about reals. The
statement `φ(x)` is true in `(HC, ∈, A)`. -/
def HCSatR (A : Fin k → V) (φ : (LP k).BoundedFormula Empty n) (x : Fin n → V) : Prop :=
  ∃ c : Fin n → HC V, (∀ i, (c i).1 = x i) ∧ HCSat A φ c

end DerivedModel
