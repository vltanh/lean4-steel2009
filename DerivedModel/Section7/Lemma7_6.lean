module

public import DerivedModel.Section7.GenericUltrapower

/-!
# Generic ultrapowers with the reals of a symmetric collapse

Lemma 7.6 and Theorem 7.2 of J. R. Steel, *The derived model theorem*.

* `TowerUF.RealOf d x`: the real `d` of an ultrapower `Ult(V, G)` and the real `x` of an outer model of
  `V` are the same function on `ω`. `TowerUF.SetOf D B`: the set `D` of reals of the ultrapower and the
  set `B` have the same elements.
* `TowerUF.HasInitial i α F`: the ordinal `α` belongs to the well-founded part of the ultrapower: the
  map `F` sends the ordinals up to `α` to an initial segment of the ordinals of the ultrapower, and
  its restriction to the functions in any set of `V` belongs to the outer model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] (G : TowerUF V)

/-- The real `d` of the ultrapower is the real `x` of the model `U ⊇ V`. -/
def RealOf (i : EndEmb V U) (d : G.Ult) (x : U) : Prop := d ∈ Rl G.Ult ∧ x ∈ Rl U ∧
  ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → (app x (i n) = i m ↔ app d (G.j n) = G.j m)

/-- The set `D` of reals of the ultrapower has the same elements as the set `B` of the model
`U ⊇ V`. -/
def SetOf (i : EndEmb V U) (D : G.Ult) (B : U) : Prop := D ⊆ Rl G.Ult ∧
  (∀ x, x ∈ B → ∃ d, RealOf G i d x) ∧ ∀ d x, RealOf G i d x → (d ∈ D ↔ x ∈ B)

/-- The map `F` sends the ordinals up to `α` to an initial segment of the ordinals of the ultrapower,
and it is amenable to the model `U ⊇ V`. -/
structure HasInitial (i : EndEmb V U) (α : V) (F : V → G.Ult) : Prop where
  mem_iff : ∀ β, β ∈ succ α → ∀ u, u ∈ F β ↔ ∃ γ, γ ∈ β ∧ u = F γ
  amenable : ∀ S : V, ∃ g : U, ∀ f : G.Fnc, f.val ∈ S → ∀ β, β ∈ succ α →
    (opair (i f.val) (i β) ∈ g ↔ G.cls f = F β)

end Defs

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α b : V}

/-- **Lemma 7.6** (`lem:7.6`) (Woodin). Let `l` be a limit of Woodin cardinals, `H` generic for `Col(ω, <l)`, `α` an
ordinal and `b ∈ ℚ_{<l}`. In a generic extension of `V[H]` there is an ultrafilter `g ∋ b` on the
tower `ℚ_{<l}` such that
(a) `g ∩ ℚ_{<δ}` is `V`-generic for every successor Woodin cardinal `δ < l` with `⋃b ∈ V_δ`,
(b) `α` is in the well-founded part of `Ult(V, g)`, and
(c) the reals of `Ult(V, g)` are the elements of `ℝ*`, and `Hom*` is an initial segment of
`i_g(Hom_{<l})` in the Wadge order.

The filter `g` need not be generic for `ℚ_{<l}`: the paper uses only the genericity of (a). -/
theorem lemma7_6 (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hα : IsOrd α) (hb : b ∈ condQ l) :
    ∃ (ℍ : ForcingNotion H.Ext) (K : Generic ℍ) (g : K.Ext) (G : TowerUF V),
      let i : EndEmb V K.Ext := K.chkEmb.comp H.chkEmb
      (∀ a, a ∈ G.J ↔ a ∈ condQ l ∧ i a ∈ g) ∧ b ∈ G.J ∧
      (∀ δ (hδ : IsLim δ), δ ∈ l → IsSuccWoodin δ → sUnion b ∈ Vs δ →
        ∃ J : Generic (towerQ δ hδ), ∀ a, a ∈ J ↔ a ∈ G.J ∧ a ∈ condQ δ) ∧
      (∃ F, HasInitial G i α F) ∧
      (∀ d, d ∈ Rl G.Ult → ∃ x, RealOf G i d x) ∧
      (∀ x, x ∈ Rl K.Ext → ((∃ d, RealOf G i d x) ↔ ∃ y, y ∈ Rstar H ∧ x = K.chkEmb y)) ∧
      (∀ A, A ∈ Homstar H → ∃ D, D ∈ G.j (HomLt l omega) ∧ SetOf G i D (K.chkEmb A)) ∧
      ∀ A D D', A ∈ Homstar H → SetOf G i D (K.chkEmb A) → D' ∈ G.j (HomLt l omega) → WLe D' D →
        ∃ A', A' ∈ Homstar H ∧ SetOf G i D' (K.chkEmb A') := by
  sorry

/-- **Theorem 7.2** (`thm:7.2`) (Woodin). Let `M` be a countable model of `AD⁺`, and let `Γ` be the set of the sets
of reals that are Suslin and co-Suslin in `M`. If some set of reals of `M` is not Suslin, then `L(ℝ, Γ)`
of `M` is a derived model of a model `N`: there are a model `N` of ZFC, a limit `l` of Woodin cardinals
of `N`, a generic filter `G` on `Col(ω, <l)`, and an isomorphism of `L(ℝ, Γ)` with the derived model of
`N` given by `G`.

The paper states the theorem, without proof, for every model `M` of `AD⁺`. If all sets of reals of `M` are
Suslin, it says that `L(P(ℝ))` of `M` is a derived model. This is reported as open for regular `Θ` by
Steel and Trang, *AD⁺, derived models, and Σ₁-reflection*, Remark 4. -/
theorem theorem7_2 {M : Type u} [L.Structure M] [IsZF M] [Countable M] (h : ADPlus M)
    (hS : ∃ A : M, A ⊆ Rl M ∧ ¬ IsSuslin A) {Γ : M}
    (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl M ∧ SCS A) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : IsZFC N) (_ : Countable N) (l : N)
      (G : Generic (levyCol l)), IsLimWoodin l ∧
        Nonempty (classSub (InL (opair (Rl M) Γ)) ≃[L] DerivedM G) := by
  sorry

end DerivedModel
