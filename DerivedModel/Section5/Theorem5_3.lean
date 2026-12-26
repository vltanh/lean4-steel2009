module

public import DerivedModel.Section5.Defs
public import DerivedModel.Section7.Defs

/-!
# Scales on homogeneous sets

Theorem 5.3 of J. R. Steel, *The derived model theorem*: every set in `Hom_{<λ}`, `λ` a limit of Woodin
cardinals, has a scale in `Hom_{<λ}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l : V}

/-- **Theorem 5.3** (`thm:5.3`) (Steel). If `l` is a limit of Woodin cardinals, then every set in `Hom_{<l}` has a
scale whose relation is in `Hom_{<l}`. -/
theorem theorem5_3 [Countable V] (hl : IsLimWoodin l) {A : V} (hA : A ∈ HomLt l omega) :
    ∃ ψ, IsScale ψ A ∧ scaleRel ψ A ∈ HomLt l omega := by
  sorry

end DerivedModel
