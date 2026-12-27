module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section2.Defs

/-!
# Names for sets of reals, and projective determinacy

* `IsPlus δ κ`: `κ` is the least cardinal above `δ`.
* `Continues κ G A B`: the set `B` of reals of `V[G]` is `A^{V[G]}`, that is, `p[T]^{V[G]}` for a
  `κ`-absolutely complemented tree `T` with `p[T] = A` in `V`.
* `IsProj A`: the set `A` of reals is projective. `PD W`: projective determinacy.
* `exRl A`, `allRl A`: the sets `∃^ℝ A = {x : ∃ y, (x, y) ∈ A}` and `∀^ℝ A`, for a set `A` of reals that
  codes a binary relation by the pairing `jn`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The cardinal `κ` is the successor cardinal `δ⁺`. -/
def IsPlus (δ κ : V) : Prop := IsCard κ ∧ δ ∈ κ ∧ ∀ α, α ∈ κ → α ≼ᶜ δ

/-- The set `B` is `A^{V[G]}`: the projection in `V[G]` of a `κ`-absolutely complemented tree of `V`
that projects to `A` in `V`. -/
def Continues (κ : V) {ℙ : ForcingNotion V} (G : Generic ℙ) (A : V) (B : G.Ext) : Prop :=
  ∃ Y T, IsAbsCompl κ omega Y T ∧ A = projM T omega Y ∧
    B = projM (G.chkEmb T) omega (G.chkEmb Y)

/-- The set `{x : ∃ y, (x, y) ∈ A}` of reals. -/
noncomputable def exRl (A : V) : V := sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A

/-- The set `{x : ∀ y, (x, y) ∈ A}` of reals. -/
noncomputable def allRl (A : V) : V := sep (Rl V) fun x => ∀ y, y ∈ Rl V → jn x y ∈ A

/-- The set `A` of reals is projective: it belongs to every set of sets of reals that contains the
closed sets and is closed under complements and under `∃^ℝ`. A closed set consists of the reals whose
finite initial segments belong to some set `T`. -/
def IsProj (A : V) : Prop := ∀ C : V,
  (∀ T : V, sep (Rl V) (fun x => ∀ n, n ∈ (omega : V) → rst x n ∈ T) ∈ C) →
    (∀ B : V, B ∈ C → Rl V \ B ∈ C) → (∀ B : V, B ∈ C → exRl B ∈ C) → A ∈ C

variable (V) in
/-- **Projective determinacy**: the games on `ω` with a projective payoff set are determined. -/
def PD : Prop := ∀ A : V, IsProj A → IsDet omega evs A

end DerivedModel
