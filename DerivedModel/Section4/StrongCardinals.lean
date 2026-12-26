module

public import DerivedModel.Section4.Strong

/-!
# Absoluteness from strong cardinals

Corollaries 4.7 and 4.8 of J. R. Steel, *The derived model theorem*.

* `sigU V n` is the universal `Σ¹_{n+1}` set: the real `z` codes the pair of a code `e` and a real `x`,
  and `e` codes a closed set of pairs of reals by a continuous function (`cf`). Every `Σ¹_{n+1}` set of
  reals, with real parameters, is a section of `sigU V n`.
* `IsStrongCard κ`: the cardinal `κ` is `l`-strong for arbitrarily large `l`, by embeddings in classes
  that are closed under `ω`-sequences.
* `HasStrongs n κ`: there are `n` strong cardinals that are at most `κ`.
* `IsInfUB A`: the set `A` of reals is `κ`-universally Baire for all `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable (V : Type u) [L.Structure V] [IsZF V]

/-- The universal `Σ¹_{n+1}` set of reals. -/
noncomputable def sigU : ℕ → V
  | 0 => sep (Rl V) fun z => ∃ y, y ∈ Rl V ∧ ∀ k, k ∈ (omega : V) →
      app (cf (evn z) (jn (odd z) y)) k = ∅
  | n + 1 => sep (Rl V) fun z => ∃ y, y ∈ Rl V ∧ jn (evn z) (jn (odd z) y) ∉ sigU n

variable {V}

/-- The set `A` of reals is `Σ¹_{n+1}` in a real parameter. -/
def IsSig (n : ℕ) (A : V) : Prop :=
  ∃ e, e ∈ Rl V ∧ A = sep (Rl V) fun x => jn e x ∈ sigU V n

/-- The set `A` of reals is `∞`-universally Baire. -/
def IsInfUB (A : V) : Prop := ∀ κ, IsCard κ → IsUBk κ omega A

/-- The cardinal `κ` is strong. -/
def IsStrongCard (κ : V) : Prop := IsCard κ ∧ ∀ α, IsOrd α → ∃ l, α ∈ l ∧ IsCardOf (Vs l) l ∧
  ∃ (M : V → Prop) (J : V → V), WitnessesStrong κ l M J ∧ OmegaClosed M

/-- There are `n` strong cardinals that are at most `κ`. -/
def HasStrongs (n : ℕ) (κ : V) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, IsStrongCard (f i) ∧ f i ⊆ κ

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {κ l μ : V}

/-- **Corollary 4.7(a)** (`cor:4.7a`) (Woodin). Let there be `n + 1` strong cardinals that are at most `κ`. In
`V^{Col(ω, 2^(2^κ))}` there is for every `η` a tree `T` that projects to the universal `Σ¹_{n+4}` set
in every `<η`-generic extension. -/
theorem corollary4_7a {n : ℕ} (hκ : IsCard κ) (h : HasStrongs (n + 1) κ)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) (η : G.Ext) (hη : IsCard η) :
    ∃ Y T : G.Ext, IsTr omega Y T ∧ ∀ (ℙ : ForcingNotion G.Ext), SizeLt ℙ.P η →
      ∀ H : Generic ℙ, projM (H.chkEmb T) omega (H.chkEmb Y) = sigU H.Ext (n + 3) := by
  sorry

/-- **Corollary 4.7(b)** (`cor:4.7b`) (Woodin). In `V^{Col(ω, 2^(2^κ))}` all `Σ¹_{n+3}` sets are `∞`-universally
Baire, if there are `n + 1` strong cardinals that are at most `κ`. -/
theorem corollary4_7b {n : ℕ} (hκ : IsCard κ) (h : HasStrongs (n + 1) κ)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) (A : G.Ext)
    (hA : IsSig (n + 2) A) : IsInfUB A := by
  sorry

/-- **Corollary 4.7(c)** (`cor:4.7c`) (Woodin). Two generic extensions of `V^{Col(ω, 2^(2^κ))}` satisfy the same
`Σ¹_{n+4}` formulas at their common reals, if there are `n + 1` strong cardinals that are at most `κ`.
The common real is given as `x` in one extension and as `y` in the other, with the same digits. -/
theorem corollary4_7c {n : ℕ} (hκ : IsCard κ) (h : HasStrongs (n + 1) κ)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) {ℙ ℚ : ForcingNotion G.Ext}
    (H : Generic ℙ) (K : Generic ℚ) {x : H.Ext} {y : K.Ext} (hx : x ∈ Rl H.Ext) (hy : y ∈ Rl K.Ext)
    (hxy : ∀ n m : G.Ext, n ∈ (omega : G.Ext) → m ∈ (omega : G.Ext) →
      (app x (H.chkEmb n) = H.chkEmb m ↔ app y (K.chkEmb n) = K.chkEmb m)) :
    x ∈ sigU H.Ext (n + 3) ↔ y ∈ sigU K.Ext (n + 3) := by
  sorry

/-- **Corollary 4.8** (`cor:4.8`). If there are infinitely many strong cardinals below `l`, then in
`V^{Col(ω, l)}` projective formulas are absolute for all further set forcing. -/
theorem corollary4_8 (hl : IsCard l)
    (h : ∀ n : ℕ, ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, IsStrongCard (f i) ∧ f i ∈ l)
    (G : Generic (colOm l)) {ℙ : ForcingNotion G.Ext} (H : Generic ℙ) {n : ℕ} (φ : RF n)
    (x : Fin n → G.Ext) (hx : ∀ i, x i ∈ Rl G.Ext) :
    φ.Real ∅ x ↔ φ.Real ∅ fun i => H.chkEmb (x i) := by
  sorry

end DerivedModel
