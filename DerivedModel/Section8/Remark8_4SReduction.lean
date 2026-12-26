module

public import DerivedModel.Section8.Remark8_4SSealing

/-!
# There is no counterexample to the reflection theorem

* `HomModel.sealedLt`: if `V` is a counterexample, then `Hom_{<l}` is sealed in the model of a `HomModel` for `V`.
* `rflCtr_inL_homLt`: then `L(Hom_{<l})` of this model is a counterexample.
* `RflCtr.exists_unbounded`: in a counterexample some function from the reals to `Θ` is unbounded.
* `not_rflCtr`: there is no countable counterexample. The model `Hom_{<l}` belongs to `HC` of `V`, so a minimal
  counterexample is impossible.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 31 and 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {φ : L.BoundedFormula Empty 2}

/-- In a counterexample some function from the reals to `Θ` is unbounded. -/
theorem RflCtr.exists_unbounded (hφ : IsSigma1 φ) (h : RflCtr φ V) :
    ∃ θ f : V, IsTheta θ ∧ IsFunc f (Rl V) θ ∧ ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β := by
  obtain ⟨A, hA, h1, h2⟩ := h.ctr
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  by_contra hn
  push Not at hn
  refine h2 θ hθ (sigma1_reflection_of_bounded (h.adPlus.ad.isWadgeWo h.adPlus.dc) hθ (fun f hf => ?_) hA hφ
    ⟨⟨A, h.inL A⟩, ⟨_, h.inL _⟩, rfl, rfl, ?_⟩)
  · exact hn θ f hθ hf
  · refine (StrongHomClass.realize_boundedFormula (classTop h.inL) φ).1 ?_
    convert h1 using 1
    funext i
    fin_cases i <;> rfl

variable [Countable V]

/-- **Sealing in the model of a counterexample.** Let `V` be a counterexample for `φ`, and let `M` be a `HomModel` for `V`
in which a tree gives the set of the counterexample. Then `Hom_{<l}` is sealed.

If the equality fails for a generic filter `G`, then a condition forces this. By `HomModel.exists_ext` there is a filter
that contains the condition and whose extension is the model of a `HomModel` for `V`. A second application, to a condition
of the tower, gives `LeastFor` in the extension by the tower, and `towJ_homLt_eq_of_leastFor` applies. -/
theorem HomModel.sealedLt (M : HomModel V) (hφ : IsSigma1 φ) (h : RflCtr φ V) {A : V} (hA : A ⊆ Rl V)
    (h1 : φ.Realize Empty.elim ![A, power (Rl V)]) (h2 : ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ) {Y T : M.N}
    (hT : M.Star Y T A) : SealedLt M.l := by
  sorry

/-- **`L(Hom_{<l})` is a counterexample.** Its sets of reals are the elements of `Hom_{<l}`, by
`SealedLt.mem_homLt_of_inL`. That it satisfies `AD⁺` and that its sets of reals are Suslin are statements about a level
over `Hom_{<l}`, which hold because the embedding of Lemma 7.6 sends this level to a level of `V`. The rest is
`HomModel.leastFor_of_rflCtr`. -/
theorem HomModel.rflCtr_inL_homLt (M : HomModel V) (hφ : IsSigma1 φ) (h : RflCtr φ V) {A : V} (hA : A ⊆ Rl V)
    (h1 : φ.Realize Empty.elim ![A, power (Rl V)]) (h2 : ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ) {Y T : M.N}
    (hT : M.Star Y T A) : RflCtr φ (classSub (InL (HomLt M.l omega))) := by
  sorry

/-- The set `Hom_{<l}` of `N` belongs to `HC` of `V`, and `L(Hom_{<l})` is the same in `N` and in `V`. -/
theorem HomModel.exists_isHC_homLt (M : HomModel V) :
    ∃ P : V, IsHC P ∧ Nonempty (classSub (InL (HomLt M.l omega)) ≃[L] classSub (InL P)) := by
  sorry

/-- Isomorphic models are counterexamples for the same formulas. -/
theorem RflCtr.of_equiv {W : Type u} [L.Structure W] [IsZF W] (e : V ≃[L] W) (h : RflCtr φ V) : RflCtr φ W := by
  sorry

/-- **There is no countable counterexample.** -/
theorem not_rflCtr (hφ : IsSigma1 φ) : ¬ RflCtr φ V := fun h0 => by
  obtain ⟨W, _, _, _, h, hmin⟩ := exists_minimal_rflCtr h0
  obtain ⟨θ, f, hθ, hf, hfu⟩ := h.exists_unbounded hφ
  obtain ⟨M₀⟩ := exists_homModel h.adPlus h.inL h.sus hθ hf hfu
  obtain ⟨A, hA, h1, h2⟩ := h.ctr
  obtain ⟨M, Y, T, hT⟩ := M₀.exists_star hA
  obtain ⟨P, hP, ⟨e⟩⟩ := M.exists_isHC_homLt
  exact hmin P hP ((M.rflCtr_inL_homLt hφ h hA h1 h2 hT).of_equiv e)

end DerivedModel
