module

public import DerivedModel.Basic.SharpExistenceClub
public import DerivedModel.Basic.SharpExistenceLevels
public import SetModel.Determinacy.ExistsPartitionCardinals

/-!
# Existence of sharps

The theorem `exists_isSharp_of_not_inL`: under `AD` and dependent choice for the reals, `C^#` exists
if some set of reals is not in `L(C, ℝ)`.

The source is the sketch in J. R. Steel, *The derived model theorem*, p. 313, footnote 15. The steps
of the sketch are the following.

* `Sharp.exists_code_of_inL`: every set of reals in `L(C, ℝ)` is Wadge reducible to `D`.
* `Sharp.theta_inL_mem`: so `Θ` of `L(C, ℝ)` is below `Θ`. The ordinals below `Θ` of `L(C, ℝ)` have
  norms in `L(C, ℝ)` whose prewellorders are coded by sets of reals, hence by one real each.
* A measurable cardinal `κ` between them, with a normal ultrafilter `U`. A partition cardinal has
  one (`AD.exists_isPC`, `Sharp.exists_isNU`): the sets that contain the suprema of the increasing
  `ω`-sequences from a club.
* The key is that `U` is `ℝ`-complete over `L(C, ℝ)` (`Sharp.IsAbv.real_complete`). The reason is
  that in `L(C, ℝ)` a function from `κ` to the sets of reals, or to the elements of a level below
  `κ`, has fewer than `κ` values (`Sharp.IsAbv.sizeLt_repl_Rl`, `Sharp.IsAbv.sizeLt_repl`). The
  steps below use the completeness in this form.

The sketch gets the indiscernibles from the ultrafilter "in the usual way". These are the following
steps.

* Rowbottom's theorem: one set in `U` is homogeneous for the sequences of all finite lengths
  (`Sharp.IsNU.homog`).
* The sequence is remarkable (`Sharp.IsLrg.isRem`). The value of a term below an indiscernible is a
  function of the later indices with fewer than `κ` values, so it is constant.
* The passage from the sequences of the elements of the homogeneous set to the class of
  indiscernibles of `C^#` (`Sharp.isSharp_of_isRem`).

The definition of `C^#` by levels needs one more step, which the sketch does not mention: the levels
`L_δ(C, ℝ)` at the indiscernibles are models of ZF and form an elementary chain
(`Sharp.IsAbv.exists_club_elem`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

/-! ### Absoluteness of terms -/

section Emb

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
include e

theorem tr_emb {X v n k r : W} : Tr (e X) (e v) (e n) (e k) (e r) ↔ Tr X v n k r :=
  (D1.tr (n := 5) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).endEmb_iff e ![X, v, n, k, r]

theorem fv_emb {X v n t : W} : e (Fv X v n t) = Fv (e X) (e v) (e n) (e t) :=
  ((D1.eq (n := 5) (.var 0) (S1T.fv (.var 1) (.var 2) (.var 3) (.var 4))).endEmb_iff e
    ![Fv X v n t, X, v, n, t]).2 rfl

theorem mix_emb {n d p v : W} : e (mix n d p v) = mix (e n) (e d) (e p) (e v) := by
  classical
  unfold mix
  refine e.map_lam (fun k _ => ?_) (.ite (by prove_def) (by prove_def) (by prove_def))
    (.ite (by prove_def) (by prove_def) (by prove_def))
  by_cases h : k ∈ d
  · rw [ite_eq_left h, ite_eq_left (e.mem_iff.2 h), e.map_app]
  · rw [ite_eq_right h, ite_eq_right (mt e.mem_iff.1 h), e.map_app]

theorem mixFv_emb {X α n t d p v : W} :
    e (mixFv X α n t d p v) = mixFv (e X) (e α) (e n) (e t) (e d) (e p) (e v) := by
  classical
  unfold mixFv
  rw [← e.map_succ, ← mix_emb e, ← fv_emb e, ← e.map_Lv]
  by_cases h : Fv X (mix (succ n) d p v) n t ∈ Lv X α
  · rw [ite_eq_left h, ite_eq_left (e.mem_iff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt e.mem_iff.1 h)]

/-- The functions from a natural number to a set are the same in both models. -/
theorem funcs_emb {n Y : W} (hn : n ∈ (omega : W)) : e (funcs n Y) = funcs (e n) (e Y) := e.eq_of fun f => by
  rw [SetModel.mem_funcs]
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := e.exists_fin_func hn h
    exact ⟨g, SetModel.mem_funcs.2 hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact e.isFunc_iff.2 (SetModel.mem_funcs.1 hg)

omit [IsZF W] [IsZF U] in
theorem isClub_emb {l E : W} (h : IsClub l E) : IsClub (e l) (e E) := by
  refine ⟨e.subset_iff.2 h.1, e.forall_mem.2 fun α hα => ?_, e.forall_mem.2 fun α hα h0 h1 => ?_⟩
  · obtain ⟨β, hβ, h2⟩ := h.2.1 α hα
    exact ⟨e β, e.mem_iff.2 hβ, e.mem_iff.2 h2⟩
  · obtain ⟨z', hz'⟩ := h0
    obtain ⟨z, hz, rfl⟩ := e.mem_map.1 hz'
    refine e.mem_iff.2 (h.2.2 α hα ⟨z, hz⟩ fun β hβ => ?_)
    obtain ⟨γ', h2, h3, h4⟩ := h1 _ (e.mem_iff.2 hβ)
    obtain ⟨γ, hγ, rfl⟩ := e.mem_map.1 h2
    exact ⟨γ, hγ, e.mem_iff.1 h3, e.mem_iff.1 h4⟩

theorem isReg_of_emb {κ : W} (h : IsReg (e κ)) : IsReg κ := by
  refine ⟨e.isLim_iff.1 h.1, fun α hα f hf => ?_⟩
  obtain ⟨β', hβ', h1⟩ := h.2 _ (e.mem_iff.2 hα) (e f) (e.isFunc_iff.2 hf)
  obtain ⟨β, hβ, rfl⟩ := e.mem_map.1 hβ'
  exact ⟨β, hβ, fun ξ hξ => e.mem_iff.1 (by rw [e.map_app]; exact h1 _ (e.mem_iff.2 hξ))⟩

theorem sizeLt_emb {x κ : W} (h : SizeLt x κ) : SizeLt (e x) (e κ) :=
  let ⟨α, hα, h1⟩ := h; ⟨e α, e.mem_iff.2 hα, e.leC h1⟩

end Emb

variable {V : Type u} [L.Structure V] [IsZF V] {A B C D κ θ : V}

/-! ### Theta of `L(C, ℝ)` -/

/-- Every set of reals in `L(C, ℝ)` is Wadge reducible to a set of reals that is not in `L(C, ℝ)`.
-/
theorem exists_code_of_inL (hAD : AD V) (hD : D ⊆ Rl V) (h : ¬ InL (opair C (Rl V)) D) (hA : A ⊆ Rl V)
    (hi : InL (opair C (Rl V)) A) : ∃ c, c ∈ Rl V ∧ A = sep (Rl V) fun z => cf c z ∈ D := by
  rcases hAD.wadge hA hD with ⟨f, hf, h1⟩ | ⟨f, hf, h1⟩
  · obtain ⟨c, hc, h2⟩ := exists_code_cts hf
    refine ⟨c, hc, SetModel.ext fun z => ?_⟩
    rw [h1, mem_pre, mem_sep]
    exact and_congr_right fun hz => by rw [h2 z hz]
  · refine (h (h1 ▸ inL_pre ?_ hf)).elim
    obtain ⟨b, hb, h4⟩ := inL_sep (X := opair C (Rl V)) (a := Rl V) (c := ![A])
      (P := fun A c => ¬ c 1 ∈ c 0) (.not (.mem (.var _) (.var _))) (inL_right _ _)
      (fun j => by fin_cases j; exact hi)
    rwa [show Rl V \ A = b from SetModel.ext fun z => by rw [mem_sdiff, h4]; exact Iff.rfl]

/-- **`Θ` of `L(C, ℝ)` is below `Θ`** if some set of reals is not in `L(C, ℝ)`. -/
theorem theta_inL_mem (hAD : AD V) (hD : D ⊆ Rl V) (h : ¬ InL (opair C (Rl V)) D) (hθ : IsTheta θ)
    {θ' : classSub (InL (opair C (Rl V)))} (hθ' : IsTheta θ') : (θ' : V) ∈ θ := by
  let e := InL.emb (opair C (Rl V))
  have hR : e (Rl _) = Rl V := InL.coe_Rl C
  let N : V → V → Prop := fun c β => ∃ g, SetModel.IsNm (Rl V) g (succ β) ∧ nmR g = sep (Rl V) fun z => cf c z ∈ D
  have h1 : ∀ {c β}, N c β → sUnion (sep (e θ') (N c)) = β ∨ β ∉ e θ' := fun {c β} hβ => by
    by_cases h2 : β ∈ e θ'
    · refine .inl (SetModel.ext fun z => ?_)
      rw [mem_sUnion]
      constructor
      · rintro ⟨β', hβ', hz⟩
        obtain ⟨g, hg, h3⟩ := hβ
        obtain ⟨-, g', hg', h4⟩ := (mem_sep).1 hβ'
        rwa [succ_inj (hg.unique_of_nmR hg' (h3.trans h4.symm)).2]
      · exact fun hz => ⟨β, (mem_sep).2 ⟨h2, hβ⟩, hz⟩
    · exact .inr h2
  refine hθ.mem_of_isImR (e.isOrd_iff.2 hθ'.1) (isImR_Rl.of_cover (T := e θ')
    ⟨e omega, e.mem_iff.2 hθ'.omega_mem⟩ (F := fun c => sUnion (sep (e θ') (N c))) (e.forall_mem.2 fun β hβ => ?_))
  have hβ' := hθ'.isLim.2.2 β hβ
  obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm (hθ'.1.mem hβ')).1 (hθ'.isImR hβ' (succ_ne_empty β))
  have hg' := e.isNm_iff.2 hg
  rw [hR, e.map_succ] at hg'
  have h2 : e (nmR g) = nmR (e g) := by
    have h3 : e (nmR g) = sep (e (Rl _)) fun w => app (e g) (evn w) ⊆ app (e g) (odd w) :=
      e.map_sep fun w _ => by rw [← e.map_evn, ← e.map_odd, ← e.map_app, ← e.map_app, e.subset_iff]
    rwa [hR] at h3
  obtain ⟨c, hc, h3⟩ := exists_code_of_inL hAD hD h (A := nmR (e g)) (fun z hz => ((mem_sep).1 hz).1)
    (h2 ▸ (nmR g).property)
  exact ⟨c, hc, (h1 ⟨e g, hg', h3⟩).resolve_right fun h4 => h4 (e.mem_iff.2 hβ)⟩

/-! ### The theorem -/

/-- In `L(C, ℝ)` a partition cardinal of `V` above `Θ` of `L(C, ℝ)` satisfies the conditions of
`IsAbv`. -/
theorem isAbv_inL (hAD : AD V) (hdc : DCon (Rl V)) (hC : C ⊆ Rl V)
    {κ θ : classSub (InL (opair C (Rl V)))} (hκ : IsPC (κ : V)) (hθ : IsTheta θ) (hθκ : θ ∈ κ) :
    IsAbv (opair (InL.set C) (Rl _)) κ := by
  let e := InL.emb (opair C (Rl V))
  have hx : ∀ x, x ∈ Rl V → ∃ y, e y = x := fun x hx => InL.exists_real C hx
  have hR : e (Rl _) = Rl V := InL.coe_Rl C
  have hreg : IsReg κ := isReg_of_emb e hκ.1
  refine .of_inL (e.subset_iff.1 (by rw [hR]; exact hC)) (InL.forall_set C)
    ((e.ad hx hAD).isWadgeWo (e.dcon_Rl hx hdc))
    (hreg.smallCard (e.mem_iff.1 (by rw [e.map_omega]; exact hκ.2.1))) ⟨θ, hθ, hθκ⟩ fun γ hγ h => ?_
  refine hκ.not_leC_power (e.mem_iff.2 hγ) ((e.leC h).trans (leC_of_subset (e.forall_mem.2 fun s hs => ?_)))
  exact mem_power.2 (e.subset_iff.2 (mem_power.1 hs))

section Transfer

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
  {X κ : W} {C μ : U}

/-- The set of the reals that code a formula and a real such that the formula is true at the real
and at the sequence `u`, whose length is `n + 1`. -/
noncomputable def tySet (X n u : U) : U := sep (Rl U) fun z => Sharp.Tr X u n (tg z) (odd z)

omit [L.Structure W] [IsZF W] in
theorem mem_tySet {X n u z : U} : z ∈ tySet X n u ↔ z ∈ Rl U ∧ Sharp.Tr X u n (tg z) (odd z) := by
  unfold tySet; exact mem_sep

omit [L.Structure W] [IsZF W] in
@[defn] theorem _root_.SetModel.DT.sharpTySet {m : ℕ} {f₁ f₂ f₃ : (Fin m → U) → U} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => tySet (f₁ c) (f₂ c) (f₃ c) := by unfold tySet; prove_def

theorem exists_nat_emb {n : U} (hn : n ∈ (omega : U)) : ∃ m, m ∈ (omega : W) ∧ n = e m :=
  e.mem_map.1 (by rwa [e.map_omega])

theorem IsAbv.funcs_leC (h : IsAbv X κ) {n : W} (hn : n ∈ (omega : W)) : funcs (succ n) κ ≼ᶜ κ :=
  (leC_of_subset fun _ hf => mem_FinSeq.2 ⟨_, succ_mem_omega hn, SetModel.mem_funcs.1 hf⟩).trans
    (FinSeq_leC_ord h.isOrd (h.isOrd.1 _ h.small.2.1))

/-- There are fewer than `κ` types of increasing sequences of the length `n + 1`. -/
theorem IsAbv.sizeLt_tySet (h : IsAbv X κ) (hR : e (Rl W) = Rl U) {n : U} (hn : n ∈ (omega : U)) :
    SizeLt (repl (funcs (succ n) (e κ)) (tySet (e X) n)) (e κ) := by
  obtain ⟨m, hm, rfl⟩ := exists_nat_emb e hn
  have h1 := sizeLt_emb e (h.sizeLt_repl_Rl (h.funcs_leC hm) (T := tySet X m)
    fun u _ z hz => (mem_tySet.1 hz).1)
  rwa [e.map_repl (F' := tySet (e X) (e m)) fun u _ => ?_, funcs_emb e (succ_mem_omega hm), e.map_succ] at h1
  have h2 : e (tySet X m u) = sep (e (Rl W)) fun z => Sharp.Tr (e X) (e u) (e m) (tg z) (odd z) :=
    e.map_sep fun z _ => by rw [← e.map_tg, ← e.map_odd]; exact tr_emb e
  rwa [hR] at h2

/-- A club of elementary levels that are models of ZF, in the larger model. -/
theorem IsAbv.exists_club_elem_emb (h : IsAbv X κ) : ∃ E, IsClub (e κ) E ∧ ∀ δ, δ ∈ E →
    IsZFs (Lv (e X) δ) ∧ ∀ c, c ∈ Vs (omega : U) → ∀ s, s ∈ FinSeq (Lv (e X) δ) →
      (s ∈ Sat (Lv (e X) δ) c ↔ s ∈ Sat (Lv (e X) (e κ)) c) := by
  obtain ⟨E, hE, hel⟩ := h.exists_club_elem
  refine ⟨e E, isClub_emb e hE, e.forall_mem.2 fun δ hδ => ?_⟩
  obtain ⟨-, -, h1, h2⟩ := hel δ hδ
  rw [← e.map_Lv, ← e.map_Lv, ← e.map_Vs_omega, ← e.map_FinSeq]
  refine ⟨e.isZFs_iff.2 h1, e.forall_mem.2 fun c hc => e.forall_mem.2 fun s hs => ?_⟩
  rw [← e.map_Sat, ← e.map_Sat, e.mem_iff, e.mem_iff]
  exact h2 c hc s hs

/-- The functions that are given by terms with values in a level have fewer than `κ` values. -/
theorem IsAbv.sizeLt_mixFv (h : IsAbv X κ) {m t α d p : W} (hm : m ∈ (omega : W)) (hα : α ∈ κ) :
    SizeLt (repl (funcs (succ (e m)) (e κ)) (mixFv (e X) (e α) (e m) (e t) (e d) (e p))) (e κ) := by
  classical
  have hY : IsSml κ (Lv X α ∪ upair (Lv X α) (Lv X α)) :=
    h.sml_union (h.sml_Lv hα) (.of_sizeLt (h.small.singleton _))
  have hF : ∀ {A : Type u} [L.Structure A] [IsZF A] (X α n t d p : A),
      DT fun c : Fin 1 → A => mixFv X α n t d p (c 0) := fun X α n t d p =>
    .ite (by prove_def) (by prove_def) (by prove_def)
  have h1 := sizeLt_emb e (h.sizeLt_repl (h.funcs_leC hm) hY (F := mixFv X α m t d p) (fun u _ => by
    unfold mixFv
    split_ifs with h2
    · exact mem_union.2 (.inl h2)
    · exact mem_union.2 (.inr (mem_upair.2 (.inl rfl)))) (hF _ _ _ _ _ _))
  rwa [e.map_repl (F' := mixFv (e X) (e α) (e m) (e t) (e d) (e p)) (fun u _ => mixFv_emb e) (hF _ _ _ _ _ _)
    (hF _ _ _ _ _ _), funcs_emb e (succ_mem_omega hm), e.map_succ] at h1

/-- **The key of footnote 15.** A normal ultrafilter of the larger model is `ℝ`-complete over the
inner model: if the function `x ↦ A_x` is in the inner model and every set `A_x` is in the
ultrafilter, then the intersection of these sets is in the ultrafilter. The function that maps `α`
to the set of the reals `x` with `α ∉ A_x` has fewer than `κ` values, so it is constant almost
everywhere, and its value is empty. -/
theorem IsAbv.real_complete (h : IsAbv X κ) (hR : e (Rl W) = Rl U) (hμ : IsNU (e κ) μ) {A : W}
    (hA : ∀ x, x ∈ Rl U → app (e A) x ∈ μ) :
    sep (e κ) (fun α => ∀ x, x ∈ Rl U → α ∈ app (e A) x) ∈ μ := by
  let T : U → U := fun α => sep (Rl U) fun x => α ∉ app (e A) x
  have hT : DT fun c : Fin 1 → U => T (c 0) := by prove_def
  have h1 := sizeLt_emb e (h.sizeLt_repl_Rl (.refl _)
    (T := fun α => sep (Rl W) fun x => α ∉ app A x) fun α _ x hx => ((mem_sep).1 hx).1)
  rw [e.map_repl (F' := T) fun α _ => ?_] at h1
  · obtain ⟨ξ, -, h2⟩ := hμ.const (f := lam (e κ) T) (SmallCard.subset (fun z hz => by
      obtain ⟨α, hα, rfl⟩ := (mem_repl).1 hz
      rw [app_lam hα]; exact (mem_repl hT).2 ⟨α, hα, rfl⟩) h1)
    have h3 : ∀ {α}, α ∈ sep (e κ) (fun α => app (lam (e κ) T) α = ξ) → α ∈ e κ ∧ T α = ξ :=
      fun {α} hα => by
        obtain ⟨h4, h5⟩ := (mem_sep).1 hα
        exact ⟨h4, by rwa [app_lam h4] at h5⟩
    refine hμ.ult.up _ _ h2 (fun α hα => ?_) fun z hz => ((mem_sep).1 hz).1
    obtain ⟨h4, h5⟩ := h3 hα
    refine (mem_sep).2 ⟨h4, fun x hx => by_contra fun h6 => ?_⟩
    refine hμ.ult.disjoint h2 (hA x hx) fun β hβ hβ' => ?_
    have h7 : x ∈ T β := by rw [(h3 hβ).2, ← h5]; exact (mem_sep).2 ⟨hx, h6⟩
    exact ((mem_sep).1 h7).2 hβ'
  · have h2 : e (sep (Rl W) fun x => α ∉ app A x) = sep (e (Rl W)) fun x => e α ∉ app (e A) x :=
      e.map_sep fun x _ => by rw [← e.map_app, e.mem_iff]
    rwa [hR] at h2

/-- The functions that are given by terms are constant on the increasing sequences of the elements
of sets in the ultrafilter. -/
theorem IsAbv.isHmg (h : IsAbv X κ) (hR : e (Rl W) = Rl U) (hκ : SmallCard (e κ))
    (hμ : IsNU (e κ) μ) : IsHmg (e κ) (e X) (· ∈ μ) := fun n hn t' ht' α' hα' p' hp' d' hd' => by
  classical
  obtain ⟨m, hm, rfl⟩ := exists_nat_emb e hn
  obtain ⟨t, -, rfl⟩ := e.mem_map.1 (hR.symm ▸ ht')
  obtain ⟨α, hα, rfl⟩ := e.mem_map.1 hα'
  have hp : IsFunc p' (e (succ m)) (e κ) := by rwa [e.map_succ]
  obtain ⟨p, -, rfl⟩ := e.exists_fin_func (succ_mem_omega hm) hp
  obtain ⟨d, rfl⟩ : ∃ d, d' = e d := by
    have h1 : d' ∈ e (power (succ m)) := by
      rw [e.map_power_of_fins (self_mem_fins (succ_mem_omega hm)), e.map_succ]; exact mem_power.2 hd'
    obtain ⟨d, -, h2⟩ := e.mem_map.1 h1
    exact ⟨d, h2⟩
  let F : U → U → U := fun k u => if k = e m then mixFv (e X) (e α) (e m) (e t) (e d) (e p) u else ∅
  have hF : DT fun c : Fin 2 → U => F (c 0) (c 1) := .ite (by prove_def)
    (.ite (by prove_def) (by prove_def) (by prove_def)) (by prove_def)
  have hF1 : F (e m) = mixFv (e X) (e α) (e m) (e t) (e d) (e p) := funext fun u => ite_eq_left rfl
  have hFk : ∀ k, DT fun c : Fin 1 → U => F k (c 0) := fun k =>
    hF.subst (t := ![fun _ => k, fun c => c 0]) fun j => by fin_cases j; exacts [.const _, .var 0]
  obtain ⟨S, hS, h2⟩ := hμ.homog hκ hF fun k hk => by
    by_cases h1 : k = e m
    · subst h1
      rw [hF1]; exact h.sizeLt_mixFv e hm hα
    · refine SmallCard.subset (y := upair ∅ ∅) (fun z hz => ?_) (hκ.singleton ∅)
      obtain ⟨u, -, rfl⟩ := (mem_repl (hFk k)).1 hz
      exact mem_upair.2 (.inl (ite_eq_right h1))
  by_cases h0 : ∃ u, IncS u (succ (e m)) S
  · obtain ⟨u, hu⟩ := h0
    exact ⟨S, F (e m) u, hS, fun u' hu' => by rw [← hF1]; exact h2 _ hn u' hu' u hu⟩
  · exact ⟨S, ∅, hS, fun u' hu' => (h0 ⟨u', hu'⟩).elim⟩

/-- **The sharp from a normal ultrafilter.** Let `W` be an inner model with the same reals that
contains the pair `(C, ℝ)`. If `κ` has a normal ultrafilter and `W` satisfies the conditions of
`IsAbv` for `(C, ℝ)` and `κ`, then `C^#` exists. -/
theorem IsAbv.exists_isSharp (h : IsAbv X κ) (hR : e (Rl W) = Rl U) (hκ : SmallCard (e κ))
    (hμ : IsNU (e κ) μ) (hdc : DCon (Rl U)) (hC : C ⊆ Rl U) (hX : e X = opair C (Rl U)) :
    ∃ B, IsSharp C B := by
  obtain ⟨S₁, hS₁, hconst⟩ := hμ.homog hκ (F := tySet (e X)) (by prove_def) fun n hn =>
    h.sizeLt_tySet e hR hn
  obtain ⟨E, hE, hel⟩ := h.exists_club_elem_emb e
  have hhom := h.isHmg e hR hκ hμ
  rw [hX] at hconst hel hhom
  have hS := hμ.ult.inter _ _ hS₁ (hμ.of_isClub hκ hE)
  have hSκ := hμ.ult.sub _ hS
  have hL := hμ.isLrg hκ
  -- the type of the elements of the homogeneous set
  let B : U := sep (Rl U) fun y => ∃ u, IncS u (succ (tg y)) (S₁ ∩ E) ∧
    Sharp.Tr (opair C (Rl U)) u (tg y) (tg (odd y)) (odd (odd y))
  have hB : ∀ {y}, y ∈ B ↔ y ∈ Rl U ∧ ∃ u, IncS u (succ (tg y)) (S₁ ∩ E) ∧
    Sharp.Tr (opair C (Rl U)) u (tg y) (tg (odd y)) (odd (odd y)) := mem_sep
  have hloc : ∀ i, IncS i (e κ) (S₁ ∩ E) → IsLoc C (Rl U) B (e κ) i := fun i hi => by
    have hiO : ∀ ξ, ξ ∈ e κ → IsOrd (app i ξ) := fun ξ hξ => hκ.isOrd.mem (hSκ _ (hi.app_mem hξ))
    have hiE : ∀ {ξ}, ξ ∈ e κ → app i ξ ∈ E := fun hξ => (mem_inter.1 (hi.app_mem hξ)).2
    refine IsInd.isLoc ⟨hL.lim, hi.1.isFn, hiO, fun η hη ξ hξ => hi.mono hξ hη, fun ξ hξ => (hel _ (hiE hξ)).1,
      fun η hη ξ hξ k hk q hq => ?_, fun y hy v hv => ?_⟩
    · rw [(hel _ (hiE (hκ.isOrd.trans hξ hη))).2 k hk q hq, (hel _ (hiE hη)).2 k hk q
        (FinSeq_mono (Lv_mono ((hiO η hη).1 _ (hi.mono hξ hη))) q hq)]
    · have hn := SetModel.tg_mem hy
      have h1 := hv.cmp hi (isOrd_of_mem_omega (succ_mem_omega hn)).1
      rw [hB, and_iff_right hy]
      refine ⟨fun ⟨u, hu, h2⟩ => ?_, fun h2 => ⟨_, h1, h2⟩⟩
      have h3 : odd y ∈ tySet (opair C (Rl U)) (tg y) u := mem_tySet.2 ⟨odd_mem hy, h2⟩
      rw [hconst _ hn u (hu.subset fun z hz => (mem_inter.1 hz).1) _
        (h1.subset fun z hz => (mem_inter.1 hz).1)] at h3
      exact (mem_tySet.1 h3).2
  obtain ⟨i, hi⟩ := hL.enum _ hS
  refine ⟨B, isSharp_of_isRem hdc hC (fun y hy => (hB.1 hy).1) (fun β hβ hβω => ?_) (hloc i hi)
    (hL.isRem hS hloc hhom hi)⟩
  refine (hβ.1.mem_or_subset hκ.isOrd).resolve_right fun h1 => ?_
  exact hκ.1.isCard.2 _ hκ.2.1 ((leC_of_subset h1).trans hβω)

end Transfer

end Sharp

open Sharp in
/-- **Existence of sharps** (`fn:15`). Assume `AD` and dependent choice for the reals. If some set
`D` of reals is not in `L(C, ℝ)`, then `C^#` exists. J. R. Steel, *The derived model theorem*,
p. 313, states this under `AD⁺`, and footnote 15 has a sketch of the proof from `AD` and dependent
choice for the reals. The proof follows the sketch. -/
theorem exists_isSharp_of_not_inL {V : Type u} [L.Structure V] [IsZF V] {C D : V} (hAD : AD V)
    (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (hD : D ⊆ Rl V) (h : ¬ InL (opair C (Rl V)) D) : ∃ B, IsSharp C B := by
  let e := InL.emb (opair C (Rl V))
  have hR : e (Rl _) = Rl V := InL.coe_Rl C
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  obtain ⟨θ', hθ'⟩ := exists_isTheta (V := classSub (InL (opair C (Rl V))))
  obtain ⟨κ, -, hθκ, hκ, -⟩ := hAD.exists_isPC hθ (theta_inL_mem hAD hD h hθ hθ')
  obtain ⟨κ', rfl⟩ := InL.exists_ord (opair C (Rl V)) hκ.smallCard.isOrd
  obtain ⟨μ, hμ⟩ := exists_isNU hκ
  exact (isAbv_inL hAD hdc hC hκ hθ' (e.mem_iff.1 hθκ)).exists_isSharp e hR hκ.smallCard hμ hdc hC
    (by rw [e.map_opair, hR]; rfl)

end DerivedModel
