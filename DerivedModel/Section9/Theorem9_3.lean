module

public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section9.Defs

/-!
# Derived models of `AD_ℝ`

Theorem 9.3 of J. R. Steel, *The derived model theorem*, with Corollary 9.5 and the consistency of
`AD_ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- The derived model satisfies `AD_ℝ` if and only if all its sets of reals are in `Hom*`.
(`text:adr-iff`) -/
theorem adr_derivedM_iff (hl : IsLimWoodin l) (G : Generic (levyCol l)) : ADR (DerivedM G) ↔
    ∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G := by
  sorry

/-- If a set `B` of reals of the derived model is not in `Hom*`, then every set in `Hom*` is Wadge
reducible to `B` in the derived model, and `L(ℝ*, Hom*) = L(B, ℝ*)`. (`text:homstar-initial`) -/
theorem derivedM_eq_inL (hl : IsLimWoodin l) (G : Generic (levyCol l)) {B : DerivedM G}
    (hB : B ⊆ Rl (DerivedM G)) (hB' : (B : G.Ext) ∉ Homstar G) :
    (∀ A : DerivedM G, (A : G.Ext) ∈ Homstar G → WLe A B) ∧
      ∀ x : DerivedM G, InL (opair B (Rl (DerivedM G))) x := by
  sorry

/-- **Corollary 9.5** (`cor:9.5`). In a derived model `L(ℝ*, Hom*)` every set of reals is in `Hom*`
if and only if for every `A ∈ Hom*`, every `Σ²₁(A)` set of reals is in `Hom*`. -/
theorem corollary9_5 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    (∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G) ↔
      ∀ A U : DerivedM G, (A : G.Ext) ∈ Homstar G → IsSigma21 A U → (U : G.Ext) ∈ Homstar G := by
  sorry

/-- **Theorem 9.3** (`thm:9.3`) (Woodin). Let `l` be a limit of Woodin cardinals and of `<l`-strong
cardinals. In a derived model `L(ℝ*, Hom*)` at `l` every set of reals is in `Hom*`, so `L(ℝ*, Hom*)`
satisfies `AD_ℝ`. -/
theorem theorem9_3 (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    (G : Generic (levyCol l)) :
    (∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G) ∧ ADR (DerivedM G) := by
  sorry

/-- The consistency consequence of Theorem 9.3: a countable model of ZFC with a limit of Woodin
cardinals and of `<l`-strong cardinals gives a countable model of `ZF + AD_ℝ`.
(`text:consistency-adr`) -/
theorem exists_model_adr (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZF W), Countable W ∧ ADR W := by
  sorry

end DerivedModel
