module

public import DerivedModel.Section4.StrongClass
public import DerivedModel.Section6.FlipOrder
public import DerivedModel.Section6.RealOrder

/-!
# The wellorder of the reals in `L(ℝ, Hom_{<l})`

Let `l` be a limit of Woodin cardinals such that every real is `(Σ²₁)^{Hom_{<l}}` in a countable
ordinal. The order `RealLt Hom_{<l}` of the reals is given by a real formula and by the set
`Hom_{<l}`, so it has the same meaning in every transitive model that contains the reals and
`Hom_{<l}` (`realLt_iff_of_emb`). Therefore the model `L(ℝ, Hom_{<l})` has a wellorder of its reals
(`exists_isWellOn_inner`). A wellorder of the reals contradicts AD (`not_ad_of_isWellOn`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The order of the reals that is given by a set `H` of sets of reals is the same in all transitive
models with the same reals. -/
theorem realLt_iff_of_emb {W V : Type u} [L.Structure W] [L.Structure V] [IsZF W] [IsZF V] (e : EndEmb W V)
    (he : ∀ x, x ∈ Rl V → ∃ a, e a = x) {H x y : W} (hx : x ∈ Rl W) (hy : y ∈ Rl W) :
    RealLt (e H) (e x) (e y) ↔ RealLt H x y := by
  obtain ⟨ψ, hψ⟩ := UR.realLtBy.{u}
  have h1 : ∀ C, RealLtBy (e C) (e x) (e y) ↔ RealLtBy C x y := fun C => by
    have h2 : ∀ i, ![x, y] i ∈ Rl W := fun i => by fin_cases i <;> assumption
    have h3 : (fun i => e (![x, y] i)) = ![e x, e y] := by funext i; fin_cases i <;> rfl
    refine (hψ ⟨V⟩ (e C) ![e x, e y] fun i => ?_).trans (Iff.trans ?_ (hψ ⟨W⟩ C ![x, y] h2).symm)
    · rw [← h3]; exact e.mem_Rl_iff.2 (h2 i)
    · rw [← h3]; exact RF.real_endEmb e (fun y hy => (he y hy).imp fun _ h => h.symm) ψ ![x, y]
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨C, hC', rfl⟩ := e.mem_map.1 hC
    exact ⟨C, hC', (h1 C).1 h⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨e C, e.mem_iff.2 hC, (h1 C).2 h⟩

/-- A model of AD has no wellorder of the reals. -/
theorem not_ad_of_isWellOn {W : Type u} [L.Structure W] [IsZF W] {R : W} (hR : IsWellOn R (Rl W)) : ¬ AD W := by
  intro h
  let B : W := sep (Rl W) fun z => opair (evn z) (odd z) ∈ R
  have hB : ∀ x y, x ∈ Rl W → y ∈ Rl W → (jn x y ∈ B ↔ opair x y ∈ R) := fun x y hx hy => by
    have h1 : jn x y ∈ B ↔ jn x y ∈ Rl W ∧ opair (evn (jn x y)) (odd (jn x y)) ∈ R := mem_sep
    rw [h1, evn_jn hx hy, odd_jn hx hy, and_iff_right (jn_mem hx hy)]
  refine h.false_of_flip (S := flipO B) fun n hn z hz h0 =>
    flip_flipO (fun S hS h1 => ?_) (fun x y hx hy => ?_) hn hz h0
  · obtain ⟨m, hm, h2⟩ := hR.2.2 S hS h1
    exact ⟨m, hm, fun y hy h3 => h2 y hy ((hB y m (hS y hy) (hS m hm)).1 h3)⟩
  · rw [hB x y hx hy, hB y x hy hx]
    exact hR.2.1 x hx y hy

/-- The model `L(ℝ, Hom_{<l})` has a wellorder of its reals. -/
theorem exists_isWellOn_inner {V : Type u} [L.Structure V] [IsZFC V] {l : V} (hl : IsLimWoodin l)
    (h : RealsSigHom l) : ∃ R : classSub (InL (opair (Rl V) (HomLt l omega))), IsWellOn R (Rl _) := by
  let W := classSub (InL (opair (Rl V) (HomLt l omega)))
  let e : EndEmb W V := InL.emb _
  let H : W := ⟨HomLt l omega, inL_right _ _⟩
  have he : ∀ x, x ∈ Rl V → ∃ a, e a = x := fun x hx =>
    ⟨⟨x, (inL_left (Rl V) (HomLt l omega)).mem hx⟩, rfl⟩
  have hRl : e (Rl W) = Rl V := EndEmb.map_Rl_eq e he
  have h1 : ∀ x y, x ∈ Rl W → y ∈ Rl W → (RealLt H x y ↔ RealLt (HomLt l omega) (e x) (e y)) := fun x y hx hy =>
    (realLt_iff_of_emb e he (H := H) hx hy).symm
  let R : W := sep (prod (Rl W) (Rl W)) fun p => RealLt H (pfst p) (psnd p)
  have hR : ∀ x y, x ∈ Rl W → y ∈ Rl W → (opair x y ∈ R ↔ RealLt (HomLt l omega) (e x) (e y)) := fun x y hx hy => by
    have h2 : opair x y ∈ R ↔ opair x y ∈ prod (Rl W) (Rl W) ∧ RealLt H (pfst (opair x y)) (psnd (opair x y)) :=
      mem_sep
    rw [h2, opair_mem_prod, pfst_opair, psnd_opair, h1 x y hx hy, and_iff_right ⟨hx, hy⟩]
  have hr : ∀ {x}, x ∈ Rl W → e x ∈ Rl V := fun hx => e.mem_Rl_iff.2 hx
  refine ⟨R, fun x hx y hy z hz h2 h3 => ?_, fun x hx y hy => ?_, fun S hS h0 => ?_⟩
  · rw [hR _ _ hx hy] at h2
    rw [hR _ _ hy hz] at h3
    exact (hR _ _ hx hz).2 (realLt_trans hl h (hr hx) (hr hy) (hr hz) h2 h3)
  · rw [hR _ _ hx hy, hR _ _ hy hx]
    exact (realLt_total hl h (hr hx) (hr hy)).imp_right (.imp_left fun h => e.inj h)
  · obtain ⟨x, hx⟩ := h0
    obtain ⟨m, hm, h2⟩ := exists_realLt_min hl h (S := e S) (hRl ▸ e.subset_iff.2 hS) ⟨e x, e.mem_iff.2 hx⟩
    obtain ⟨m, hm', rfl⟩ := e.mem_map.1 hm
    exact ⟨m, hm', fun y hy h3 => h2 (e y) (e.mem_iff.2 hy) ((hR _ _ (hS y hy) (hS m hm')).1 h3)⟩

end DerivedModel
