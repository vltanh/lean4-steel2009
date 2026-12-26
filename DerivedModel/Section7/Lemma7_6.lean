module

public import DerivedModel.Section7.Lemma7_6Ultrafilter

/-!
# Generic ultrapowers with the reals of a symmetric collapse

Lemma 7.6 of J. R. Steel, *The derived model theorem*: for a limit `l` of Woodin cardinals and a generic
filter `H` on `Col(ω, <l)`, an extension of `V[H]` has an ultrafilter on the tower `ℚ_{<l}` such that the
reals of the ultrapower are the elements of `ℝ*`. The notions `RealOf`, `SetOf` and `HasInitial` of the
statement are defined in `Lemma7_6Defs`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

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

end DerivedModel
