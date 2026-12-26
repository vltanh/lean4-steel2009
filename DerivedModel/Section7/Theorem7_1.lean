module

public import DerivedModel.Section7.Defs

/-!
# The derived model theorem

Theorem 7.1 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- The reals of the derived model are the elements of `ℝ*`. -/
theorem coe_mem_Rl_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (x : DerivedM G) :
    x ∈ Rl (DerivedM G) ↔ (x : G.Ext) ∈ Rstar G := by
  sorry

/-- **Theorem 7.1** (`thm:7.1`) (Woodin, the derived model theorem). Let `l` be a limit of Woodin cardinals, and
let `L(ℝ*, Hom*)` be a derived model at `l`. Then `L(ℝ*, Hom*)` satisfies `AD⁺`, and `Hom*` is the set
of the sets `A ⊆ ℝ*` that are Suslin and co-Suslin in `L(ℝ*, Hom*)`. -/
theorem theorem7_1 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ADPlus (DerivedM G) ∧ ∀ A : G.Ext, A ∈ Homstar G ↔
      ∃ B : DerivedM G, (B : G.Ext) = A ∧ B ⊆ Rl (DerivedM G) ∧ SCS B := by
  sorry

end DerivedModel
