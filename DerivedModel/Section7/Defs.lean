module

public import DerivedModel.Basic.ExternalSeparation
public import DerivedModel.Section2.Defs

/-!
# The derived model

The definitions of Section 7 of J. R. Steel, *The derived model theorem*. Let `l` be a limit of
Woodin cardinals of the model `V`, and let `G` be a `V`-generic filter on `Col(ω, <l)`.

* `IsLimWoodin l`: the ordinal `l` is a limit of Woodin cardinals.
* `gRestr G α` is the filter `G ↾ α = G ∩ Col(ω, <α)`, as a set of `V[G]`, and `IsRestr G K` says
  that the generic filter `K` on `Col(ω, <α)` is `G ↾ α`. Its extension embeds in `V[G]`
  (`IsRestr.emb`).
* `Rstar G` is the set `ℝ*` of the reals that belong to `V[G ↾ α]` for some `α < l`.
* `Homstar G` is the set `Hom*` of the sets `p[T] ∩ ℝ*`, where `T` is a tree in `V[G ↾ α]`, `α < l`,
  that is `l`-absolutely complemented in `V[G ↾ α]`.
* `DerivedM G` is the derived model `L(ℝ*, Hom*)`.
* `IsInfBorel A`: the set `A` of reals has an `∞`-Borel code. `OrdDet W` is Ordinal Determinacy.
  `ADPlus W` is the theory `AD⁺`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Theories

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The set `A` of reals is `∞`-Borel. -/
def IsInfBorel (A : W) : Prop := ∃ S l i, IsCode S l ∧ i ∈ l ∧ cdA S i = A

variable (W) in
/-- **Ordinal Determinacy.** For every nonzero `l < Θ`, every continuous `f : l^ω → ω^ω` and every
set `A` of reals, the game on `l` with the payoff set `f⁻¹(A)` is determined. -/
def OrdDet : Prop := ∀ θ l f A : W, IsTheta θ → l ∈ θ → l ≠ ∅ → IsCtsM l f → A ⊆ Rl W →
  IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)

variable (W) in
/-- The theory `AD⁺`: the axiom of determinacy, dependent choice for relations on the reals, Ordinal
Determinacy, and the statement that every set of reals is `∞`-Borel. -/
structure ADPlus : Prop where
  ad : AD W
  dc : DCon (Rl W)
  ordDet : OrdDet W
  infBorel : ∀ A : W, A ⊆ Rl W → IsInfBorel A

end Theories

variable {V : Type u} [L.Structure V]

/-- The ordinal `l` is a limit of Woodin cardinals. -/
def IsLimWoodin [IsZF V] (l : V) : Prop :=
  IsLim l ∧ ∀ α, α ∈ l → ∃ δ, δ ∈ l ∧ α ∈ δ ∧ IsWoodin δ

variable [Countable V] [IsZFC V] {l : V}

/-- The filter `G ↾ α = G ∩ Col(ω, <α)`, as a set of `V[G]`. -/
noncomputable def gRestr (G : Generic (levyCol l)) (α : V) : G.Ext := G.gen ∩ G.chkEmb (colP α)

/-- The generic filter `K` on `Col(ω, <α)` is `G ↾ α`. -/
noncomputable def IsRestr (G : Generic (levyCol l)) {α : V} (K : Generic (levyCol α)) : Prop :=
  IsImg G.chkEmb K (gRestr G α)

/-- The embedding of `V[G ↾ α]` in `V[G]`. -/
noncomputable def IsRestr.emb {G : Generic (levyCol l)} {α : V} {K : Generic (levyCol α)}
    (h : IsRestr G K) : EndEmb K.Ext G.Ext := IsImg.emb h

/-- The set `ℝ*` of the reals of the symmetric collapse: those that belong to `V[G ↾ α]` for some
`α < l`. -/
noncomputable def Rstar (G : Generic (levyCol l)) : G.Ext :=
  extSep (Rl G.Ext) fun x => ∃ α, α ∈ l ∧ InExt G.chkEmb (gRestr G α) x

/-- The set `A` of `V[G]` is `p[T] ∩ ℝ*` for a tree `T` on some `ω × Y` that belongs to `V[G ↾ α]`
for some `α < l` and is `l`-absolutely complemented there. -/
noncomputable def IsHomstar (G : Generic (levyCol l)) (A : G.Ext) : Prop :=
  ∃ α, α ∈ l ∧ ∃ (K : Generic (levyCol α)) (h : IsRestr G K) (Y T : K.Ext),
    IsAbsCompl (K.chkEmb l) omega Y T ∧ A = proj (h.emb T) (h.emb Y) ∩ Rstar G

/-- The set `Hom*`. -/
noncomputable def Homstar (G : Generic (levyCol l)) : G.Ext :=
  extSep (power (Rstar G)) (IsHomstar G)

/-- The derived model `L(ℝ*, Hom*)`. -/
noncomputable abbrev DerivedM (G : Generic (levyCol l)) : L.Substructure G.Ext :=
  classSub (InL (opair (Rstar G) (Homstar G)))

end DerivedModel
