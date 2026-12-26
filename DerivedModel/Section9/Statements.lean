module

public import DerivedModel.Section4.Strong
public import DerivedModel.Section8.Defs

/-!
# Derived models of `AD_ℝ`

Section 9 of J. R. Steel, *The derived model theorem*.

* `ADR W` is the axiom `AD_ℝ`: every game of length `ω` in which two players choose reals is
  determined.
* `IsLtStrong l κ`: the cardinal `κ` is `<l`-strong.
* `NotOD A x y` is the relation `R(x, y)` of Lemma 9.4: `y` is not ordinal definable from `A` and `x`
  in any `L(B, ℝ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable (W : Type u) [L.Structure W] [IsZF W]

/-- The axiom `AD_ℝ`: all games on the reals are determined. -/
def ADR : Prop := ∀ A : W, A ⊆ funcs omega (Rl W) → IsDet (Rl W) evs A

variable {W}

/-- The cardinal `κ < l` is `<l`-strong: it is `η`-strong for all `η < l`, by embeddings in classes that
are closed under `ω`-sequences. For a limit `l` of Woodin cardinals the closure is no restriction: the
ultrapower by an extender of length `η'` is closed under `ω`-sequences for `η' ∈ (η, l)` of uncountable
cofinality. -/
def IsLtStrong (l κ : W) : Prop := κ ∈ l ∧ IsCard κ ∧ ∀ η, η ∈ l →
  ∃ (M : W → Prop) (J : W → W), WitnessesStrong κ η M J ∧ OmegaClosed M

/-- The real `y` is not ordinal definable from `A` and the real `x` in any model `L(B, ℝ)`. -/
def NotOD (A x y : W) : Prop := y ∈ Rl W ∧ ∀ B, B ⊆ Rl W → ¬ ODIn B (opair A x) y

/-- The set `U` of reals is `Π²₁(A)`. -/
def IsPi21 (A U : W) : Prop := IsSigma21 A (Rl W \ U)

end Defs

section AD

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Theorem 9.1** (`thm:9.1`) (Martin, Woodin). Assume `AD`. If every set of reals is Suslin, then `AD_ℝ`
holds. -/
theorem theorem9_1 (h : AD W) (hS : ∀ A : W, A ⊆ Rl W → IsSuslin A) : ADR W := by
  sorry

/-- **Theorem 9.2** (`thm:9.2`) (Woodin). Under `AD⁺`, if `AD_ℝ` holds, then every set of reals is Suslin.

The paper quotes this result without naming the base theory. Over ZF it would give that `AD_ℝ` implies
`AD⁺`, which is listed as open in P. Larson, *Extensions of the Axiom of Determinacy*. The derived
models, to which the paper applies the theorem, satisfy `AD⁺`. -/
theorem theorem9_2 (hW : ADPlus W) (h : ADR W) : ∀ A : W, A ⊆ Rl W → IsSuslin A := by
  sorry

/-- Under `AD⁺`, the axiom `AD_ℝ` is equivalent to the statement that every set of reals is Suslin.
(`text:adr-suslin`) -/
theorem adr_iff_suslin (hW : ADPlus W) : ADR W ↔ ∀ A : W, A ⊆ Rl W → IsSuslin A := by
  sorry

/-- **Lemma 9.4** (`lem:9.4`) (Kechris, Solovay). Assume `AD` and dependent choice for the reals, and let `A` be a
set of reals. The relation `R(x, y)`: "`y` is not ordinal definable from `A` and `x` in any `L(B, ℝ)`"
(a) is `Π²₁(A)`, (b) is total, and (c) has no uniformization that is ordinal definable from `A` and a
real in some `L(B, ℝ)`. -/
theorem lemma9_4 (h : AD W) (hdc : DCon (Rl W)) {A : W} (hA : A ⊆ Rl W) :
    IsPi21 A (sep (Rl W) fun z => NotOD A (evn z) (odd z)) ∧
      (∀ x, x ∈ Rl W → ∃ y, NotOD A x y) ∧
        ¬ ∃ f B x₀, IsFunc f (Rl W) (Rl W) ∧ B ⊆ Rl W ∧ x₀ ∈ Rl W ∧ ODIn B (opair A x₀) f ∧
          ∀ x, x ∈ Rl W → NotOD A x (app f x) := by
  sorry

/-- For every set `A` of reals there is a `Π²₁(A)` set with no scale that is ordinal definable from `A`
and a real in some `L(B, ℝ)`. (`text:no-od-scale`) -/
theorem exists_no_od_scale (h : AD W) (hdc : DCon (Rl W)) {A : W} (hA : A ⊆ Rl W) :
    ∃ U, IsPi21 A U ∧ U ⊆ Rl W ∧ ¬ ∃ ψ B x₀, IsScale ψ U ∧ B ⊆ Rl W ∧ x₀ ∈ Rl W ∧
      ODIn B (opair A x₀) ψ := by
  sorry

end AD

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- The derived model satisfies `AD_ℝ` if and only if all its sets of reals are in `Hom*`. (`text:adr-iff`) -/
theorem adr_derivedM_iff (hl : IsLimWoodin l) (G : Generic (levyCol l)) : ADR (DerivedM G) ↔
    ∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G := by
  sorry

/-- If a set `B` of reals of the derived model is not in `Hom*`, then every set in `Hom*` is Wadge reducible
to `B` in the derived model, and `L(ℝ*, Hom*) = L(B, ℝ*)`. (`text:homstar-initial`) -/
theorem derivedM_eq_inL (hl : IsLimWoodin l) (G : Generic (levyCol l)) {B : DerivedM G}
    (hB : B ⊆ Rl (DerivedM G)) (hB' : (B : G.Ext) ∉ Homstar G) :
    (∀ A : DerivedM G, (A : G.Ext) ∈ Homstar G → WLe A B) ∧
      ∀ x : DerivedM G, InL (opair B (Rl (DerivedM G))) x := by
  sorry

/-- **Corollary 9.5** (`cor:9.5`). In a derived model `L(ℝ*, Hom*)` every set of reals is in `Hom*` if and only if
for every `A ∈ Hom*`, every `Σ²₁(A)` set of reals is in `Hom*`. -/
theorem corollary9_5 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    (∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G) ↔
      ∀ A U : DerivedM G, (A : G.Ext) ∈ Homstar G → IsSigma21 A U → (U : G.Ext) ∈ Homstar G := by
  sorry

/-- **Theorem 9.3** (`thm:9.3`) (Woodin). Let `l` be a limit of Woodin cardinals and of `<l`-strong cardinals. In a
derived model `L(ℝ*, Hom*)` at `l` every set of reals is in `Hom*`, so `L(ℝ*, Hom*)` satisfies
`AD_ℝ`. -/
theorem theorem9_3 (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    (G : Generic (levyCol l)) :
    (∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G) ∧ ADR (DerivedM G) := by
  sorry

/-- The consistency consequence of Theorem 9.3: a countable model of ZFC with a limit of Woodin
cardinals and of `<l`-strong cardinals gives a countable model of `ZF + AD_ℝ`. (`text:consistency-adr`) -/
theorem exists_model_adr (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZF W), Countable W ∧ ADR W := by
  sorry

end DerivedModel
