module

public import DerivedModel.Section7.Lemma7_6Homstar

/-!
# Generic ultrapowers with the reals of a symmetric collapse

Lemma 7.6 of J. R. Steel, *The derived model theorem*: for a limit `l` of Woodin cardinals and a generic
filter `H` on `Col(ω, <l)`, an extension of `V[H]` has an ultrafilter on the tower `ℚ_{<l}` such that the
reals of the ultrapower are the elements of `ℝ*`. The notions `RealOf`, `SetOf` and `HasInitial` of the
statement are defined in `Lemma7_6Defs`.

The steps of the proof, in the order of the paper:

* The hull `X ≺ V_θ` of Sublemma 7.7 and its collapse `N`: `exists_towerHull`, in `Lemma7_6Hull`.
* The filter `G = {a : π''⋃a ∈ π(a)}` over `N`, the embedding of `Ult(N, G)` in `V_θ` and the filter `H` given
  by Lemma 7.5: `TowerHull.isPair`, in `Lemma7_6Matching` and `Lemma7_6Solution`.
* `Σ¹₁` absoluteness: the properties of `G` and `H` are the clauses of a system of finitary conditions
  (`IsPair`, `cl76`, in `Lemma7_6Clauses`, `Lemma7_6System` and `Lemma7_6Values`). A solution in one model
  gives one in every model where the parameters are countable: `solForced_of_satCl`, in `Lemma7_6Transfer`.
* Homogeneity of `Col(ω, <l)`: the existence of `G` for one `H` gives it for every `H`: `hasSol`,
  `exists_pair`, in `Lemma7_6Transfer`.
* The clauses (a) and (b) and the reals of `Ult(V, G)`: `exists_tower_ultrafilter`, in
  `Lemma7_6Ultrafilter`.
* The set `Hom*`: the embeddings `σ` and `i_{γ,δ}` in `Lemma7_6Stages`, the equality
  `i_{γ,δ}(A) = A^{V[G ∩ ℚ_{<δ}]}` (`TowerStage.π_incl₂`) in `Lemma7_6Systems`, and the inclusion
  `Hom* ⊆ i_G(Hom_{<l})` (`TowerReals.homstar_subset`) in `Lemma7_6Homstar`. The paper does not prove that
  `Hom*` is an initial segment; `TowerReals.homstar_initial` derives it from Corollary 5.6(2).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α b : V}

/-- **Lemma 7.6** (`lem:7.6`) (Woodin). Let `l` be a limit of Woodin cardinals, `H` generic for
`Col(ω, <l)`, `α` an ordinal and `b ∈ ℚ_{<l}`. In a generic extension of `V[H]` there is an
ultrafilter `g ∋ b` on the tower `ℚ_{<l}` such that
(a) `g ∩ ℚ_{<δ}` is `V`-generic for every successor Woodin cardinal `δ < l` with `⋃b ∈ V_δ`,
(b) `α` is in the well-founded part of `Ult(V, g)`, and
(c) the reals of `Ult(V, g)` are the elements of `ℝ*`, and `Hom*` is an initial segment of
`i_g(Hom_{<l})` in the Wadge order.

The filter `g` need not be generic for `ℚ_{<l}` (p. 308): the paper uses only the genericity of (a).
The order `WLe` allows complements, `D' ≤ D` or `D' ≤ ℝ \ D`, so the last clause is stronger than for
the order of continuous reducibility. The paper proves only the inclusion `Hom* ⊆ i_g(Hom_{<l})`.

Departures from the paper:
* The paper takes the hull `X` in `V_{α+ω}`. Its collapse is not a model of ZFC, which Lemma 7.5 and
  Corollary 5.6 ask of `N`. Here `X` is a hull in a stage `V_θ` that is an elementary submodel of the
  universe. Such a stage exists in an elementary extension of `V` (`exists_towerHull`), and the
  statement that is transferred by `Σ¹₁` absoluteness passes from there to `V`.
* The universe can be ill-founded, so `Σ¹₁` absoluteness is applied to an explicit countable system of
  finitary clauses.
* The order of two steps differs. The paper proves the clause on `Hom*` for the collapse `N` of the
  hull and transfers it to `V` with the other clauses. The clause follows from (a) and the equality of
  the reals, and the paper's argument for it is applied here to `V`, `H` and `g`, after the transfer. -/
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
  obtain ⟨ℍ, K, g, G, h1, h2, h3, h4, h5, h6⟩ := exists_tower_ultrafilter hl H hα hb
  have h : TowerReals G l (K.chkEmb.comp H.chkEmb) g (K.chkEmb (Rstar H)) := by
    refine ⟨h1, fun β hβ => ?_, h5, fun x hx => (h6 x hx).trans K.chkEmb.mem_map.symm⟩
    obtain ⟨δ, hβδ, hδ⟩ := exists_goodWd hl (mem_condQ.1 hb).1 hβ
    obtain ⟨J, hJ⟩ := h3 δ hδ.isLim hδ.1 hδ.2.1 hδ.2.2
    exact ⟨δ, hδ.1, hβδ, exists_towerStage hδ.isWoodin hδ.isLim hJ⟩
  exact ⟨ℍ, K, g, G, h1, h2, h3, h4, h5, h6, fun A hA => h.homstar_subset hl hA,
    fun A D D' hA hD hD' hDD => h.homstar_initial hl hA hD hD' hDD⟩

end DerivedModel
