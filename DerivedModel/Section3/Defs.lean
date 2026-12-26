module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section2.Defs

/-!
# Names for sets of reals, and projective determinacy

* `IsPlus δ κ`: `κ` is the least cardinal above `δ`.
* `Continues κ G A B`: the set `B` of reals of `V[G]` is `A^{V[G]}`, that is, `p[T]^{V[G]}` for a
  `κ`-absolutely complemented tree `T` with `p[T] = A` in `V`.
* `PD W`: projective determinacy. The projective sets are those defined over the reals by a real
  formula with real parameters.
* `exR A`, `allR A`: the sets `∃^ℝ A = {x : ∃ y, (x, y) ∈ A}` and `∀^ℝ A`, for a set `A` of reals that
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

variable (V) in
/-- **Projective determinacy.** -/
def PD : Prop := ∀ (n : ℕ) (φ : RF (n + 1)) (c : Fin n → V), (∀ i, c i ∈ Rl V) →
  IsDet omega evs (sep (Rl V) fun x => φ.Real ∅ (Fin.snoc c x))

/-- The set `{x : ∃ y, (x, y) ∈ A}` of reals. -/
noncomputable def exR (A : V) : V := sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A

/-- The set `{x : ∀ y, (x, y) ∈ A}` of reals. -/
noncomputable def allR (A : V) : V := sep (Rl V) fun x => ∀ y, y ∈ Rl V → jn x y ∈ A

end DerivedModel
