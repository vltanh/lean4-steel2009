module

public import DerivedModel.Section8.Remark8_4SLevels
public import DerivedModel.Section8.Remark8_4SSealing

/-!
# There is no counterexample to the reflection theorem

* `rfl8_of_forall_bounded`: the reflection theorem for a model of `V = L(P(ℝ))` in which every function from the reals
  to `Θ` is bounded.
* `RflCtr.exists_unbounded`: so in a counterexample some function from the reals to `Θ` is unbounded.
* `HomModel.sealedLt`: if `V` is a counterexample, then `Hom_{<l}` is sealed in the model of a `HomModel` for `V`.
* `rflCtr_inL_homLt`: then `L(Hom_{<l})` of this model is a counterexample.
* `UP.rflCtr`: one formula says in all models that the model is a counterexample.
* `not_rflCtr_of_countable`, `not_rflCtr`: there is no counterexample. In a countable one `Hom_{<l}` belongs to `HC` of
  `V`, so a minimal counterexample is impossible.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 31 and 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Reflection for bounded functions -/

section Bounded

variable {W : Type u} [L.Structure W] [IsZF W]

/-- If every set is in `L(X)`, then truth in `L(X)` is truth in the universe. -/
theorem realize_classTop {X : W} (hL : ∀ x : W, InL X x) {φ : L.BoundedFormula Empty 2} {a p : W}
    (h : φ.Realize Empty.elim ![a, p]) :
    φ.Realize Empty.elim (![⟨a, hL a⟩, ⟨p, hL p⟩] : Fin 2 → classSub (InL X)) := by
  refine (StrongHomClass.realize_boundedFormula (classTop hL) φ).1 ?_
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- Reflection in a model of `V = L(P(ℝ))` in which every function from the reals to `Θ` is bounded. -/
theorem rfl8_of_forall_bounded (hW : ADPlus W) (hL : ∀ x : W, InL (power (Rl W)) x) {θ A : W}
    (hθ : IsTheta θ) (hb : ∀ f, IsFunc f (Rl W) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl W → app f x ∈ β)
    (hA : A ⊆ Rl W) {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ)
    (h : φ.Realize Empty.elim ![A, power (Rl W)]) : Rfl8 θ A φ :=
  sigma1_reflection_of_bounded (hW.ad.isWadgeWo hW.dc) hθ hb hA hφ
    ⟨⟨A, hL A⟩, ⟨_, hL _⟩, rfl, rfl, realize_classTop hL h⟩

end Bounded

variable {V : Type u} [L.Structure V] [IsZF V] {φ : L.BoundedFormula Empty 2}

/-- In a counterexample some function from the reals to `Θ` is unbounded. -/
theorem RflCtr.exists_unbounded (hφ : IsSigma1 φ) (h : RflCtr φ V) :
    ∃ θ f : V, IsTheta θ ∧ IsFunc f (Rl V) θ ∧ ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β := by
  obtain ⟨A, hA, h1, h2⟩ := h.ctr
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  by_contra hn
  push Not at hn
  exact h2 θ hθ (rfl8_of_forall_bounded h.adPlus h.inL hθ (fun f hf => hn θ f hθ hf) hA hφ h1)

/-! ### One formula for the counterexamples -/

theorem UP.rflCtr (φ : L.BoundedFormula Empty 2) : UP.{u} fun A (_ : Fin 0 → A) => RflCtr φ A := by
  have h1 : UP.{u} fun M (_ : Fin 0 → M) => ((∀ A : M, A ⊆ Rl M → IsDet omega evs A) ∧ DCon (Rl M) ∧
      (∀ θ l f A : M, IsTheta θ → l ∈ θ → l ≠ ∅ → IsCtsM l f → A ⊆ Rl M →
        IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)) ∧
      ∀ A : M, A ⊆ Rl M → ∃ S l i, IsCode S l ∧ i ∈ l ∧ cdA S i = A) ∧ (∀ x : M, InL (power (Rl M)) x) ∧
      (∀ E : M, E ⊆ Rl M → IsSuslin E) ∧ ∃ A : M, A ⊆ Rl M ∧ φ.Realize Empty.elim ![A, power (Rl M)] ∧
        ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ := by
    unfold InL IsSuslin IsTreeOn proj IsBranch Rfl8; prove_up
  exact h1.congr fun M _ => ⟨fun h => ⟨⟨h.adPlus.ad, h.adPlus.dc, h.adPlus.ordDet, h.adPlus.infBorel⟩, h.inL, h.sus,
    h.ctr⟩, fun h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Isomorphic models are counterexamples for the same formulas. -/
theorem RflCtr.of_equiv {W : Type u} [L.Structure W] [IsZF W] (e : V ≃[L] W) (h : RflCtr φ V) : RflCtr φ W :=
  ((UP.rflCtr.{u} φ).map_iff e.toElementaryEmbedding ![]).2 h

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

/-- The set `Hom_{<l}` of `N` belongs to `HC` of `V`, and `L(Hom_{<l})` is the same in `N` and in `V`. The set is an
element of a level of `N` below `l`, and these levels are countable sets of `V`. -/
theorem HomModel.exists_isHC_homLt (M : HomModel V) :
    ∃ P : V, IsHC P ∧ Nonempty (classSub (InL (HomLt M.l omega)) ≃[L] classSub (InL P)) := by
  have hl := M.lim.1
  have hω := isOrd_omega (V := M.N)
  have h1 : HomLt M.l omega ∈ Vs (succ (succ (succ (omega : M.N)))) := by
    rw [Vs_succ hω.succ.succ, Vs_succ hω.succ, Vs_succ hω, mem_power]
    exact fun A hA => mem_power.2 fun x hx => mem_power.2 (Rl_subset_Vs_omega ((mem_HomLt.1 hA).1 x hx))
  have hξ : succ (succ (succ (omega : M.N))) ∈ M.l := hl.succ_mem (hl.succ_mem (hl.succ_mem M.lim.omega_mem))
  obtain ⟨R, hR, hRe⟩ := M.level.level _ hξ
  obtain ⟨P, hP, hPe⟩ := M.G.chkEmb.mem_map.1 (hRe ▸ (M.f.comp M.H.chkEmb).mem_iff.2 h1)
  have hRt : IsTrans R := M.G.chkEmb.isTrans_iff.1 (hRe ▸ (M.f.comp M.H.chkEmb).isTrans_iff.2
    (isTrans_Vs (hl.1.mem hξ)))
  obtain ⟨F, -⟩ := exists_outer_equiv (M.f.comp M.H.chkEmb) M.G.chkEmb (fun α hα => by
    obtain ⟨β, rfl⟩ := M.ord_f α hα
    obtain ⟨γ, rfl⟩ := M.H.exists_eq_chk_of_isOrd (M.f.isOrd_iff.1 hα)
    exact ⟨γ, rfl⟩) (fun α hα => M.G.exists_eq_chk_of_isOrd hα) hPe
  exact ⟨P, (leC_of_subset (tc_subset hRt (hRt P hP))).trans hR, ⟨F⟩⟩

/-- **There is no countable counterexample.** -/
theorem not_rflCtr_of_countable (hφ : IsSigma1 φ) : ¬ RflCtr φ V := fun h0 => by
  obtain ⟨W, _, _, _, h, hmin⟩ := exists_minimal_rflCtr h0
  obtain ⟨θ, f, hθ, hf, hfu⟩ := h.exists_unbounded hφ
  obtain ⟨M₀⟩ := exists_homModel h.adPlus h.inL h.sus hθ hf hfu
  obtain ⟨A, hA, h1, h2⟩ := h.ctr
  obtain ⟨M, Y, T, hT⟩ := M₀.exists_star hA
  obtain ⟨P, hP, ⟨e⟩⟩ := M.exists_isHC_homLt
  exact hmin P hP ((M.rflCtr_inL_homLt hφ h hA h1 h2 hT).of_equiv e)

/-- **There is no counterexample.** A counterexample has a countable elementary submodel, which is a counterexample. -/
theorem not_rflCtr {W : Type u} [L.Structure W] [IsZF W] (hφ : IsSigma1 φ) : ¬ RflCtr φ W := fun h => by
  obtain ⟨M, hM, -⟩ := exists_countable_sub (s := (∅ : Set W)) (by simp)
  exact not_rflCtr_of_countable (V := M) hφ (((UP.rflCtr.{u} φ).map_iff M.subtype ![]).1 h)

end DerivedModel
