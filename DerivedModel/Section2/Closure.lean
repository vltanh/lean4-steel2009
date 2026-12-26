module

public import DerivedModel.Section2.Defs

/-!
# Closure properties of the homogeneous sets

The closure properties of `Hom^Y_κ` that are stated after Definition 2.4 of J. R. Steel, *The derived
model theorem*, and the remarks on models without measurable cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y X A : V}

/-- The function `f : X^ω → Y^ω` is continuous. -/
def IsCtsYX (X Y f : V) : Prop := IsFunc f (funcs omega X) (funcs omega Y) ∧
  ∀ x k, x ∈ funcs omega X → k ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ ∀ x', x' ∈ funcs omega X →
    rst x' m = rst x m → rst (app f x') k = rst (app f x) k

/-- `Hom_κ` is closed downward under continuous reducibility. (`text:wadge`) -/
theorem IsHomK.preimage {f : V} (h : IsHomK κ Y A) (hf : IsCtsYX X Y f) :
    IsHomK κ X (pre (funcs omega X) f A) := by
  sorry

/-- `Hom^Y_κ` is closed under countable intersections. (`text:intersections`) -/
theorem IsHomK.iInter {F : V} (hF : IsFn F omega) (h : ∀ n, n ∈ (omega : V) → IsHomK κ Y (app F n)) :
    IsHomK κ Y (sep (funcs omega Y) fun x => ∀ n, n ∈ (omega : V) → x ∈ app F n) := by
  sorry

/-- The cardinal `κ` is measurable: it is uncountable and carries a nonprincipal `κ`-additive
measure. -/
def IsMeasurable (κ : V) : Prop := IsCard κ ∧ omega ∈ κ ∧ ∃ U, IsMeas κ κ U ∧ ∀ α, upair α α ∉ U

/-- If there are no measurable cardinals, then `Y^ω` is the only homogeneous subset of `Y^ω`. (`text:no-measurables`) -/
theorem IsHomK.eq_funcs_of_no_measurable (h0 : ∀ κ : V, ¬ IsMeasurable κ) (h : IsHomK κ Y A) :
    A = funcs omega Y := by
  sorry

/-- **Closure under complements is not provable in ZFC** (`text:no-complement`): if ZFC has a countable model, then it has a
model in which the class of homogeneous sets of reals is not closed under complements. -/
theorem exists_not_closed_compl [Countable V] :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (_ : Countable W),
      ∃ A : W, (∃ κ, IsHomK κ omega A) ∧ ¬ ∃ κ, IsHomK κ omega (Rl W \ A) := by
  sorry

end DerivedModel
