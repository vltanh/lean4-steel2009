module

public import DerivedModel.Section2.Closure
public import DerivedModel.Section2.Proposition2_5

/-!
# Weak homogeneity

Propositions 2.10, 2.12 and 2.13 of J. R. Steel, *The derived model theorem*, with the remarks on weak
homogeneity systems.

* `pairs Y`: a sequence in `(Y × ω)^ω` stands for a pair in `Y^ω × ω^ω`; `fstS Y z` is its first
  component.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ κ' Y Z μ A T : V}

/-- The first component of a sequence of pairs. -/
noncomputable def fstS (z : V) : V := lam omega fun n => pfst (app z n)

/-- A function from `Y^{<ω}` to the `κ`-additive measures, not necessarily injective or closed under
projections (footnote 2). -/
def IsWFun (κ Y Z μ : V) : Prop := IsFunc μ (FinSeq Y) (meas₁ Z) ∧
  ∀ s, s ∈ FinSeq Y → app μ s ∈ meas κ Z

/-- **Footnote 2** (`fn:2`). If a weak homogeneity system were any function from `Y^{<ω}` to `meas(Z)`, the
same class of sets `W_μ` would result. -/
theorem footnote2 (h : IsWFun κ Y Z μ) : IsWHomK κ Y (whomS Y Z μ) := by
  sorry

/-- The consequences of Definition 2.8 in footnote 2: `μ_∅` is principal, of dimension `0`, and the
sequences `⟨i_k⟩` that witness `x ∈ W_μ` start with `0` and are strictly increasing. (`fn:2-increasing`) -/
theorem footnote2_increasing (h : IsWHomog κ Y Z μ) {x i : V} (hx : x ∈ funcs omega Y)
    (hi : i ∈ Rl V) (ht : IsTower Z omega (subTwr μ x i)) :
    IsDim Z (app μ ∅) ∅ ∧ app i ∅ = ∅ ∧
      ∀ k l, l ∈ (omega : V) → k ∈ l → app i k ∈ app i l := by
  sorry

/-- **Proposition 2.10** (`prop:2.10`). Let there be a measurable cardinal that is at least `κ`. The set `A ⊆ Y^ω`
is `κ`-weakly homogeneous if and only if there is a `κ`-homogeneous set `B ⊆ Y^ω × ω^ω` with
`x ∈ A ↔ ∃ y, (x, y) ∈ B` for all `x`. -/
theorem proposition2_10 (hκ : IsCard κ) (hm : ∃ κ₁, κ ⊆ κ₁ ∧ IsMeasurable κ₁)
    (hA : A ⊆ funcs omega Y) : IsWHomK κ Y A ↔ ∃ B, IsHomK κ (prod Y omega) B ∧
      ∀ x, x ∈ A ↔ ∃ z, z ∈ B ∧ x = fstS z := by
  sorry

/-- The remark after Proposition 2.10: the projection of a closed subset of `Y^ω × Z^ω`, for countable
`Z`, is weakly homogeneous. (`text:closed-projection`) -/
theorem isWHomK_projM (hT : IsTr Y Z T) (hZ : Z ≼ᶜ omega) :
    IsWHomK κ Y (projM T Y Z) := by
  sorry

/-- **Proposition 2.12** (`prop:2.12`). A `|Y|⁺`-complete weak homogeneity system `μ` over `Y` with support `Z` has a
tree `T` on `Y × Z` that is weakly homogeneous via `μ`. -/
theorem proposition2_12 (hκ' : IsPlusOf Y κ') (h : IsWHomog κ' Y Z μ) :
    ∃ T, IsWHVia κ' Y Z T μ ∧ ∀ κ, IsWHomog κ Y Z μ → IsWHVia κ Y Z T μ := by
  sorry

/-- For `κ > |Y|`, a set is `κ`-homogeneous if and only if it is `κ`-homogeneously Suslin. (`text:homogeneous-iff-tree`) -/
theorem isHomK_iff_exists_tree (hκ : IsCard κ) (hY : SizeLt Y κ) :
    IsHomK κ Y A ↔ ∃ Z T, IsHomTree κ Y Z T ∧ A = projM T Y Z := by
  sorry

/-- For `κ > |Y|`, a set is `κ`-weakly homogeneous if and only if it is `κ`-weakly homogeneously
Suslin. (`text:weakly-homogeneous-iff-tree`) -/
theorem isWHomK_iff_exists_tree (hκ : IsCard κ) (hY : SizeLt Y κ) :
    IsWHomK κ Y A ↔ ∃ Z T μ, IsWHVia κ Y Z T μ ∧ A = projM T Y Z := by
  sorry

/-- A tree that is `κ`-weakly homogeneous via a system is `κ`-weakly homogeneous. (`text:via-implies-tree`) -/
theorem IsWHVia.isWHTree (h : IsWHVia κ Y Z T μ) : IsWHTree κ Y Z T := by
  sorry

/-- **Proposition 2.13** (`prop:2.13`). A tree `T` on `ω × Z` is `κ`-weakly homogeneous if and only if there is a
countable set `σ` of `κ`-additive measures such that `x ∈ p[T]` if and only if there is a countably
complete tower of measures `μ_n ∈ σ` with `μ_n(T_{x ↾ n}) = 1` for all `n`. -/
theorem isWHTree_omega_iff (hT : IsTr omega Z T) :
    IsWHTree κ omega Z T ↔ ∃ σ, σ ⊆ meas κ Z ∧ σ ⊆ meas₁ Z ∧ σ ≼ᶜ omega ∧ ∀ x, x ∈ Rl V →
      (x ∈ projM T omega Z ↔ ∃ t, IsFunc t omega σ ∧ IsTower Z omega t ∧ CtblComplete t ∧
        ∀ n, n ∈ (omega : V) → sect Z T (rst x n) ∈ app t n) := by
  sorry

/-- The projection of a `κ`-weakly homogeneous tree is a `κ`-weakly homogeneous set. (`text:tree-projection`) -/
theorem IsWHTree.isWHomK (h : IsWHTree κ Y Z T) : IsWHomK κ Y (projM T Y Z) := by
  sorry

end DerivedModel
