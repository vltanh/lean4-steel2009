module

public import DerivedModel.Section4.WoodinTowers

/-!
# Homogeneity systems with support an ordinal

* `cimg_cimg`: the image of a measure under `u ↦ e ∘ u` and back is the measure itself, if `e` is
  injective.
* `IsHomog.exists_ordinal_support`: for each homogeneity system there is one with the same
  homogeneous set whose support is an ordinal. In a generic extension, this is a set of the ground
  model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z Z' e e' μ : V}

/-- The image of `μ` under `u ↦ e ∘ u`, and then under `u ↦ e' ∘ u`, is `μ`, if `e'` is a left
inverse of `e`. -/
theorem cimg_cimg (he : ∀ y, y ∈ Z → app e y ∈ Z') (he' : ∀ y, y ∈ Z' → app e' y ∈ Z)
    (h : ∀ y, y ∈ Z → app e' (app e y) = y) (hμ : IsUltOn (FinSeq Z) μ) :
    cimg Z' Z e' (cimg Z Z' e μ) = μ := by
  refine (IsUltOn.eq_of_subset hμ (isUltOn_cimg he' (isUltOn_cimg he hμ)) fun A hA => ?_).symm
  have hAZ := hμ.sub A hA
  refine mem_cimg.2 ⟨hAZ, ?_⟩
  refine (ae_img_iff (P := fun u => cmp e' u ∈ A) hμ (cimg_ae he hμ)).2 ?_
  refine ae_mono hμ ((mem_iff_ae hAZ).1 hA) fun u hu hu' => ?_
  have h1 := isFunc_of_mem_FinSeq hu
  have h2 := WT.isFunc_cmp he h1
  have h3 := WT.isFunc_cmp he' h2
  have h4 : cmp e' (cmp e u) = u := h3.isFn.ext h1.isFn fun i hi => by
    rw [app_cmp_of_isFunc h2 hi, app_cmp_of_isFunc h1 hi, h _ (h1.app_mem hi)]
  rwa [h4]

/-- The image of a homogeneity system under an injective function on its support. -/
theorem IsHomog.exists_support (h : IsHomog κ Y Z μ) (he : ∀ y, y ∈ Z → app e y ∈ Z')
    (he' : ∀ y, y ∈ Z' → app e' y ∈ Z) (hinv : ∀ y, y ∈ Z → app e' (app e y) = y) :
    ∃ μ', IsHomog κ Y Z' μ' ∧ homS Y μ' = homS Y μ := by
  let μ' : V := lam (FinSeq Y) fun s => cimg Z Z' e (app μ s)
  have hv : ∀ {s}, s ∈ FinSeq Y → app μ' s = cimg Z Z' e (app μ s) := fun hs => app_lam hs
  have hu : ∀ {s}, s ∈ FinSeq Y → IsUltOn (FinSeq Z) (app μ s) := fun hs => (h.app_mem hs).ult
  have hμ' : IsHomog κ Y Z' μ' := by
    refine ⟨isFunc_lam fun s hs => mem_meas₁.2 ((h.app_mem hs).cimg he), fun s hs => ?_,
      fun s hs => ?_, fun s t hs ht hst => ?_⟩
    · rw [hv hs]; exact mem_meas.2 ((h.isMeasOn hs).cimg he)
    · rw [hv hs]; exact isDim_cimg he (hu hs) (h.dim s hs)
    · rw [hv hs, hv ht]; exact projects_cimg he (hu ht) (hu hs) (h.proj s t hs ht hst)
  refine ⟨μ', hμ', SetModel.ext fun x => ?_⟩
  rw [mem_homS, mem_homS]
  refine and_congr_right fun hx => ?_
  have hT := h.isMeasTower hx
  have h1 : ∀ n, n ∈ (omega : V) →
      app (lam omega fun n => cimg Z Z' e (app (twr μ x) n)) n = app (twr μ' x) n := fun n hn => by
    rw [show app (lam omega fun n => cimg Z Z' e (app (twr μ x) n)) n = _ from app_lam hn,
      app_twr hn, app_twr hn, hv (hx.rst_mem_FinSeq hn)]
  constructor
  · intro hc
    refine (ctblComplete_cimg he' (hμ'.isMeasTower hx) hc).congr fun n hn => ?_
    rw [show app (lam omega fun n => cimg Z' Z e' (app (twr μ' x) n)) n = _ from app_lam hn,
      ← h1 n hn, show app (lam omega fun n => cimg Z Z' e (app (twr μ x) n)) n = _ from app_lam hn,
      cimg_cimg he he' hinv (hT.isUltOn hn)]
  · intro hc
    exact (ctblComplete_cimg he hT hc).congr h1

/-- Each homogeneous set has a homogeneity system whose support is an ordinal. -/
theorem IsHomog.exists_ordinal_support (h : IsHomog κ Y Z μ) :
    ∃ α μ', IsOrd α ∧ IsHomog κ Y α μ' ∧ homS Y μ' = homS Y μ := by
  by_cases h0 : Z = ∅
  · subst h0; exact ⟨∅, μ, isOrd_empty, h, rfl⟩
  · obtain ⟨z₀, hz₀⟩ : ∃ z, z ∈ Z := by
      by_contra hno; exact h0 (eq_empty_iff.2 fun z hz => hno ⟨z, hz⟩)
    obtain ⟨α, hα, ⟨e, he⟩, -⟩ := exists_card Z
    obtain ⟨e', -, he'⟩ := exists_fn (R := fun a z => z ∈ Z ∧ ∀ y, y ∈ Z → app e y = a → z = y) α
      fun a _ => by
        by_cases h1 : ∃ y, y ∈ Z ∧ app e y = a
        · obtain ⟨y, hy, rfl⟩ := h1
          exact ⟨y, hy, fun y' hy' h2 => he.2 _ _ hy hy' h2.symm⟩
        · exact ⟨z₀, hz₀, fun y hy h2 => (h1 ⟨y, hy, h2⟩).elim⟩
    obtain ⟨μ', h1, h2⟩ := h.exists_support (e := e) (e' := e') (fun y hy => he.1.app_mem hy)
      (fun a ha => (he' a ha).1) fun y hy => (he' _ (he.1.app_mem hy)).2 y hy rfl
    exact ⟨α, μ', hα.1, h1, h2⟩

end DerivedModel
