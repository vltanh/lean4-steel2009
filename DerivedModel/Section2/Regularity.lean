module

public import DerivedModel.Section2.RegularityCategory
public import DerivedModel.Section2.RegularityLebesgue

/-!
# Regularity properties of universally Baire sets

The remark after Definition 2.16 of J. R. Steel, *The derived model theorem* (p. 286): each
`(2^ℵ₀)⁺`-universally Baire set of reals is Lebesgue measurable and has the property of Baire. The
reals are the elements of `ω^ω`.

Lebesgue measurability (`IsLebMeas`, in `RegularityDefs.lean`) refers to the product measure on
`ω^ω` in which each coordinate has the value `n` with probability `2^{-(n+1)}`. The property of
Baire is `HasBP (Rl V) (opR V)` of the library, for the topology `opR V` of `ω^ω`.

## The proof

The paper refers to Feng, Magidor and Woodin for the proof. Let `T` and `U` be trees whose
projections are complementary in the extensions by posets of size at most `2^ω`, with `A = p[T]`.

* `RegularityForcing.lean`: for a poset of sets of reals and a `σ`-ideal with a countable chain
  condition, the trees decide membership in `A` by the forcing relation, outside a set in the ideal.
* `RegularityCategory.lean`: the poset of the basic open sets and the ideal of the meager sets.
* `RegularityArith.lean`, `RegularityMeasure.lean`, `RegularityCode.lean`,
  `RegularityLebesgue.lean`: the poset of the closed sets of positive measure and the ideal of the
  null sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- Every `(2^ℵ₀)⁺`-universally Baire set of reals is Lebesgue measurable and has the property of
Baire. Here `c` is the cardinal `2^ℵ₀` and `κ = c⁺`. (`text:regularity`) -/
theorem regularity_of_isUBk {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {c κ A : V}
    (_hc : IsCard c) (h1 : power omega ≼ᶜ c) (_h2 : c ≼ᶜ power omega) (hκ : IsPlus c κ)
    (hA : IsUBk κ omega A) : IsLebMeas A ∧ HasBP (Rl V) (opR V) A := by
  obtain ⟨Y, T, ⟨Z, U, hT, hU, hTU⟩, rfl⟩ := hA
  have h : ∀ ℙ : ForcingNotion V, ℙ.P ≼ᶜ power omega → ∀ G : Generic ℙ,
      proj (G.chkEmb T) (G.chkEmb Y) = Rl G.Ext \ proj (G.chkEmb U) (G.chkEmb Z) :=
      fun ℙ hℙ G => by
    have h3 := hTU ℙ ⟨c, hκ.2.1, hℙ.trans h1⟩ G
    rwa [G.chkEmb.map_omega, projM_omega, projM_omega] at h3
  rw [projM_omega]
  exact ⟨isLebMeas_of_trees hT hU h, hasBP_of_trees hT hU
    (h _ (nbP_leC.trans (leC_of_subset fun _ hn => mem_power.2 (mem_omega_subset hn))))⟩

end DerivedModel
