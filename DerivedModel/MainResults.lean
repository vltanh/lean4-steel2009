module

public import DerivedModel.Section5.Homogeneity
public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section9.Statements
public import SetModel.Forcing.GenericExtension

/-!
# The main results

The main results of J. R. Steel, *The derived model theorem*, for an arbitrary generic extension
`W = V[J]`, given by its defining property `IsGenExt`. The sections of the library prove them for the
constructed extensions.

* `IsInterm J i α k e`: the model `U`, with the embedding `k` of `V`, is the extension `V[J ↾ α]`, where
  `J ↾ α = J ∩ Col(ω, <α)`, and `e` is its inclusion in `W = V[J]`.
* `IsRStar l J i r`: the set `r` of `W` is `ℝ*`, the set of the reals that belong to `V[J ↾ α]` for
  some `α < l`.
* `AbsComplE κ X Y Z T U`: the trees `T` on `X × Y` and `U` on `X × Z` are `κ`-absolute complements.
* `IsHomStar l J i r h`: the set `h` of `W` is `Hom*`, the set of the sets `p[T] ∩ ℝ*`, for the trees `T`
  of some `V[J ↾ α]`, `α < l`, that are `l`-absolutely complemented there.
* `DM r h` is the model `L(r, h)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The model `U`, with the embedding `k` of `V`, is the generic extension of `V` by the filter
`J ∩ Col(ω, <α)`, and `e` embeds it over `V` as a transitive class in the extension `W` of `V`. -/
structure IsInterm {W : Type u} [L.Structure W] (J : Set V) (i : V → W) (α : V) {U : Type u}
    [L.Structure U] (k : V → U) (e : U → W) : Prop where
  ext : IsGenExt {p | p ∈ J ∧ p ∈ colP α} U k
  mem_iff : ∀ x y, e x ∈ e y ↔ x ∈ y
  trans : ∀ x w, w ∈ e x → ∃ y, w = e y
  over : ∀ x, e (k x) = i x

/-- The set `r` of `W = V[J]` is `ℝ*`: its elements are the reals that belong to `V[J ↾ α]` for some
`α < l`. -/
def IsRStar {W : Type u} [L.Structure W] [IsZFC W] (l : V) (J : Set V) (i : V → W) (r : W) : Prop :=
  ∀ x, x ∈ r ↔ x ∈ Rl W ∧ ∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (k : V → U)
    (e : U → W), IsInterm J i α k e ∧ ∃ y, x = e y

/-- The trees `T` on `X × Y` and `U` on `X × Z` are `κ`-absolute complements: `p[T] = X^ω \ p[U]`
holds in every generic extension of `V` by a poset of size less than `κ`. -/
def AbsComplE (κ X Y Z T U : V) : Prop := IsTr X Y T ∧ IsTr X Z U ∧
  ∀ P R, IsPoset P R → SizeLt P κ → ∀ G, IsGen P R G →
    ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
      projM (i T) (i X) (i Y) = funcs omega (i X) \ projM (i U) (i X) (i Z)

/-- The set `h` of `W = V[J]` is `Hom*`: its elements are the sets `p[T] ∩ ℝ*`, where `T` is a tree on
some `ω × Y` that belongs to `V[J ↾ α]` for some `α < l` and is `l`-absolutely complemented there. -/
def IsHomStar {W : Type u} [L.Structure W] [IsZFC W] (l : V) (J : Set V) (i : V → W) (r h : W) :
    Prop :=
  ∀ A, A ∈ h ↔ ∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (k : V → U) (e : U → W),
    IsInterm J i α k e ∧ ∃ Y T Z S, AbsComplE (k l) omega Y Z T S ∧
      A = projM (e T) omega (e Y) ∩ r

/-- The derived model `L(ℝ*, Hom*)`. -/
def DM {W : Type u} [L.Structure W] [IsZF W] (r h : W) : L.Substructure W :=
  classSub (InL (opair r h))

end Defs

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u}
  [L.Structure W] [IsZFC W] {i : V → W}

/-- The sets `ℝ*` and `Hom*` exist in `V[J]` and are unique. -/
theorem main_exists_star (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) :
    ∃ r h, IsRStar l J i r ∧ IsHomStar l J i r h ∧ (∀ r', IsRStar l J i r' → r' = r) ∧
      ∀ h', IsHomStar l J i r h' → h' = h := by
  sorry

/-- **Theorem 7.1** (Woodin, the derived model theorem) for an arbitrary generic extension. Let `l` be
a limit of Woodin cardinals. A derived model `L(ℝ*, Hom*)` at `l` satisfies `AD⁺`, and `Hom*` is the set
of its sets of reals that are Suslin and co-Suslin in it. -/
theorem main_theorem7_1 (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i)
    {r h : W} (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) : ∃ _ : IsZF (DM r h),
      ADPlus (DM r h) ∧ ∀ A : W, A ∈ h ↔ ∃ B : DM r h, (B : W) = A ∧ B ⊆ Rl (DM r h) ∧ SCS B := by
  sorry

/-- **Theorem 9.3** (Woodin) for an arbitrary generic extension. Let `l` be a limit of Woodin cardinals
and of cardinals that are `<l`-strong. In a derived model at `l` every set of reals is in `Hom*`, and
the derived model satisfies `AD_ℝ`. -/
theorem main_theorem9_3 (hl : IsLimWoodin l)
    (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) (hJ : IsGen (colP l) (colR l) J)
    (hW : IsGenExt J W i) {r h : W} (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) :
    ∃ _ : IsZF (DM r h), (∀ A : DM r h, A ⊆ Rl (DM r h) ↔ (A : W) ∈ h) ∧ ADR (DM r h) := by
  sorry

end DerivedModel
