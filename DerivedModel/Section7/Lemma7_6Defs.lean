module

public import DerivedModel.Section7.GenericUltrapower

/-!
# Reals and ordinals of an ultrapower in an outer model

The notions in the statement of Lemma 7.6 of J. R. Steel, *The derived model theorem*.

* `RealOf G i d x`: the real `d` of an ultrapower `Ult(V, G)` and the real `x` of an outer model of
  `V` are the same function on `ω`. `SetOf G i D B`: the set `D` of reals of the ultrapower and the
  set `B` have the same elements.
* `HasInitial G i α F`: the ordinal `α` belongs to the well-founded part of the ultrapower: the
  map `F` sends the ordinals up to `α` to an initial segment of the ordinals of the ultrapower, and
  its restriction to the functions in any set of `V` belongs to the outer model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] (G : TowerUF V)

/-- The real `d` of the ultrapower is the real `x` of the model `U ⊇ V`. -/
def RealOf (i : EndEmb V U) (d : G.Ult) (x : U) : Prop := d ∈ Rl G.Ult ∧ x ∈ Rl U ∧
  ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → (app x (i n) = i m ↔ app d (G.j n) = G.j m)

/-- The set `D` of reals of the ultrapower has the same elements as the set `B` of the model
`U ⊇ V`. -/
def SetOf (i : EndEmb V U) (D : G.Ult) (B : U) : Prop := D ⊆ Rl G.Ult ∧
  (∀ x, x ∈ B → ∃ d, RealOf G i d x) ∧ ∀ d x, RealOf G i d x → (d ∈ D ↔ x ∈ B)

/-- The map `F` sends the ordinals up to `α` to an initial segment of the ordinals of the
ultrapower, and it is amenable to the model `U ⊇ V`. -/
structure HasInitial (i : EndEmb V U) (α : V) (F : V → G.Ult) : Prop where
  mem_iff : ∀ β, β ∈ succ α → ∀ u, u ∈ F β ↔ ∃ γ, γ ∈ β ∧ u = F γ
  amenable : ∀ S : V, ∃ g : U, ∀ f : G.Fnc, f.val ∈ S → ∀ β, β ∈ succ α →
    (opair (i f.val) (i β) ∈ g ↔ G.cls f = F β)

end Defs

end DerivedModel
