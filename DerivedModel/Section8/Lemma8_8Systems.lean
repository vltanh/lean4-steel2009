module

public import DerivedModel.Section8.Lemma8_8Local

/-!
# Operations on homogeneity systems under `AD` and dependent choice for the reals

This file supports Lemma 8.8 of J. R. Steel, *The derived model theorem*.

* `isHomog_of_isSys`, `isSys_of_isHomog`, `mem_SS_iff_homS`: under `AD` the total systems of
  ultrafilters over `ω` (`IsSys`) are the homogeneity systems over `ω` (`IsHomog`), and they define
  the same sets.
* `pbS e M ν`: the system `s ↦ ν_{e(s)}`, for a map `e` of finite sequences that preserves the
  length and commutes with restrictions. `isHomog_pbS`, `mem_homS_pbS`. The maps `dcS`, between the
  sequences of numbers and the sequences of `1`-tuples, and `enS`, which sends a sequence of
  `n`-tuples of numbers to an initial segment of the real whose sections are the members of the
  tuple, are of this kind.
* `SS_nex_of_dcon`: the operator "there is no `y`" on systems, with dependent choice for two sets
  that are images of the reals in place of the axiom of dependent choice.
* `flipS F β ν`: the system `s ↦ F(ν_s)`, for the function `F` of Lemma 8.7, with the measures
  restricted to `β^{<ω}`. `isSys_flipS`, `mem_SS_flipS`: it is a system for the complement.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {κ β θ l ρ ν ν' s u x y k Y Y' Z D F μ : V}

/-! ### Systems of ultrafilters and homogeneity systems -/

/-- Under `AD` every ultrafilter is countably additive. -/
theorem AD.isMeasOn₁ (h : AD V) {I U : V} (hU : IsUltOn I U) : IsMeasOn₁ I U where
  ult := hU
  add G hG hGc := by
    obtain ⟨f, -, h1, h2⟩ := exists_enum_omega I hGc
    refine ae_mono hU (h.ult_countable hU fun k hk => (h1 k hk).elim (hG _) fun h3 =>
      h3 ▸ hU.top_mem)
      fun i _ hi A hA => ?_
    obtain ⟨k, hk, rfl⟩ := h2 A hA
    exact hi k hk

theorem isHomog_of_isSys (h : AD V) (hν : IsSys κ ν) (hd : dom ν = FinSeq omega) :
    IsHomog omega omega κ ν := by
  have h1 : ∀ s, s ∈ FinSeq (omega : V) → IsMeasOn₁ (FinSeq κ) (app ν s) := fun s hs =>
    AD.isMeasOn₁ h (hν.ult s (hd ▸ hs)).1
  have h2 : ∀ s, s ∈ FinSeq (omega : V) → IsDim κ (app ν s) (dom s) := fun s hs =>
    ⟨dom_mem_omega hs, (hν.ult s (hd ▸ hs)).2⟩
  refine ⟨hd ▸ hν.isFn.isFunc fun s hs => mem_meas₁.2 (h1 s (hd ▸ hs)), fun s hs =>
    meas₁_subset_meas (Subset.refl _) _ (mem_meas₁.2 (h1 s hs)), h2, fun s t hs ht hst => ?_⟩
  obtain ⟨h3, h4⟩ := (FinSeq_subset_iff hs ht).1 hst
  refine projects_of (h1 t ht).ult (h1 s hs).ult (h2 t ht) (h2 s hs) h3 fun A hA => ?_
  rcases mem_succ.1 (mem_succ_of_subset (dom_mem_omega hs) (dom_mem_omega ht) h3) with h5 | h5
  · rw [h4] at hA
    exact hν.coh t (hd ▸ ht) _ h5 A hA
  · rw [h5, rst_dom_self ht] at h4
    subst h4
    refine (h1 s hs).ult.sep_of ((h1 s hs).ult.inter _ _ hA (h2 s hs).2) (by prove_def)
      fun u hu => ?_
    obtain ⟨hu, hu'⟩ := mem_inter.1 hu
    rwa [rst_mem_pw_self hu']

theorem isSys_of_isHomog (hν : IsHomog k omega κ ν) : IsSys κ ν ∧ dom ν = FinSeq omega := by
  have hd := hν.func.dom_eq
  refine ⟨⟨⟨_, hν.func.isFn, Subset.refl _⟩, hd ▸ empty_mem_FinSeq _, fun s i hs hi => ?_,
    fun s hs => ?_,
    fun s hs i hi X hX => ?_⟩, hd⟩ <;> rw [hd] at hs
  · rw [hd]; exact rst_mem_FinSeq_of_mem_omega hs (mem_omega_of_mem (dom_mem_omega hs) hi)
  · exact ⟨(hν.app_mem hs).ult, (hν.dim s hs).2⟩
  · have hi' := mem_omega_of_mem (dom_mem_omega hs) hi
    have h1 := rst_mem_FinSeq_of_mem_omega hs hi'
    have h2 := hν.dim _ h1
    rw [dom_rst hs (subset_of_mem_omega (dom_mem_omega hs) hi)] at h2
    exact ((hν.proj_rst hs hi').mem_iff (hν.app_mem hs).ult (hν.app_mem h1).ult h2
      ((hν.app_mem h1).ult.sub X hX)).1 hX

/-- The set of a system in the two senses. -/
theorem mem_SS_iff_homS (hν : IsHomog k omega κ ν) : x ∈ SS ν ↔ x ∈ homS omega ν := by
  obtain ⟨h1, hd⟩ := isSys_of_isHomog hν
  rw [mem_SS, mem_homS, mem_Rl]
  refine and_congr_right fun hx => ?_
  rw [and_iff_right fun m hm => hd ▸ hx.rst_mem_FinSeq hm]
  exact (hν.isMeasTower hx).ctblComplete_iff_cc.symm

/-! ### Change of the nodes -/

/-- The system `s ↦ ν_{e(s)}` on the set `M` of nodes. -/
noncomputable def pbS (e : V → V) (M ν : V) : V := lam M fun s => app ν (e s)

section PullBack

variable {e : V → V} (he : DT fun c : Fin 1 → V => e (c 0))
  (h1 : ∀ s, s ∈ FinSeq Y' → e s ∈ FinSeq Y ∧ dom (e s) = dom s ∧
    ∀ i, i ∈ succ (dom s) → e (rst s i) = rst (e s) i)
include he h1

omit h1 in
theorem dt_app_comp : DT fun c : Fin 1 → V => app ν (e (c 0)) := by
  have h2 : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => e (f c) := fun hf =>
    he.subst (t := fun _ => _) fun _ => hf
  prove_def

omit h1 in
theorem app_pbS (hs : s ∈ FinSeq Y') : app (pbS e (FinSeq Y') ν) s = app ν (e s) :=
  app_lam hs (dt_app_comp he)

theorem isHomog_pbS (hν : IsHomog k Y Z ν) : IsHomog k Y' Z (pbS e (FinSeq Y') ν) := by
  have h2 : DT fun c : Fin 1 → V => app ν (e (c 0)) := dt_app_comp he
  refine ⟨(isFn_lam _ h2).isFunc fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s t hs ht hst => ?_⟩
  · rw [app_lam hs h2]; exact hν.func.app_mem (h1 s hs).1
  · rw [app_pbS he hs]; exact hν.compl _ (h1 s hs).1
  · rw [app_pbS he hs, ← (h1 s hs).2.1]; exact hν.dim _ (h1 s hs).1
  · rw [app_pbS he hs, app_pbS he ht]
    obtain ⟨h3, h4⟩ := (FinSeq_subset_iff hs ht).1 hst
    refine hν.proj _ _ (h1 s hs).1 (h1 t ht).1 ?_
    rw [h4, (h1 t ht).2.2 _ (mem_succ_of_subset (dom_mem_omega hs) (dom_mem_omega ht) h3)]
    exact rst_subset

omit h1 in
theorem mem_homS_pbS (hx : IsFunc x omega Y') (hy : IsFunc y omega Y)
    (h2 : ∀ m, m ∈ (omega : V) → e (rst x m) = rst y m) :
    x ∈ homS Y' (pbS e (FinSeq Y') ν) ↔ y ∈ homS Y ν := by
  rw [mem_homS, mem_homS, and_iff_right hx, and_iff_right hy]
  have h3 : ∀ m, m ∈ (omega : V) → app (twr (pbS e (FinSeq Y') ν) x) m = app (twr ν y) m :=
    fun m hm => by
    rw [app_twr hm, app_twr hm, app_pbS he (hx.rst_mem_FinSeq hm), h2 m hm]
  exact ⟨fun h => h.congr h3, fun h => h.congr fun m hm => (h3 m hm).symm⟩

end PullBack

/-! ### The operator "there is no `y`" -/

theorem projMs_subset_nexR (h : NexHyp κ l ρ ν) (hDC : DCon (prod omega (funcs (FinSeq κ) l))) :
    proj (SetModel.ms κ l ρ D ν) ρ ⊆ nexR D (SS ν) := fun x hx => by
  obtain ⟨hx, a, ha, hb⟩ := mem_proj.1 hx
  refine mem_nexR.2 ⟨mem_Rl.2 hx, fun ⟨y, hy, hxy⟩ => ?_⟩
  obtain ⟨hyR, hyd, hyc⟩ := mem_SS.1 hy
  have hyf := mem_Rl.1 hyR
  have hdx : ∀ {m}, m ∈ (omega : V) → dom (rst x m) = m :=
    fun hm => (hx.rst (mem_omega_subset hm)).dom_eq
  have hdy : ∀ {m}, m ∈ (omega : V) → dom (rst y m) = m :=
    fun hm => (hyf.rst (mem_omega_subset hm)).dom_eq
  refine (h.sys.isCohSeq hyf hyd).not_descending (l := l)
    (fun m hm => by rw [app_lam hm]; exact h.ulp _ (hyd m hm)) hDC hyc
    (a := lam omega fun m => app a (cod (rst y m))) fun m hm => ?_
  have hsm := succ_mem_omega hm
  rw [app_lam hm, app_lam hsm, app_lam hm, app_lam hsm]
  have hu := hyd _ hsm
  have huF := h.sys.mem_FinSeq hu
  have hN := succ_mem_omega (cod_mem huF)
  have hmu : m ∈ dom (rst y (succ m)) := by rw [hdy hsm]; exact mem_succ.2 (.inr rfl)
  have hr : rst (rst y (succ m)) m = rst y m := rst_rst fun z hz => mem_succ.2 (.inl hz)
  have hlt := cod_rst_lt huF hmu
  rw [hr] at hlt
  have h1 : rst y (succ m) ∈ Alv D ν (rst x (succ (cod (rst y (succ m))))) :=
    (mem_Alv_rst h.sys hN (hdx hN)).2 ⟨hu, mem_succ.2 (.inr rfl), by rw [hdy hsm]; exact hxy _ hsm⟩
  have h2 : rst y m ∈ Alv D ν (rst x (succ (cod (rst y (succ m))))) :=
    (mem_Alv_rst h.sys hN (hdx hN)).2 ⟨hyd m hm, mem_succ.2 (.inl hlt), by
      rw [hdy hm]; exact hxy _ hm⟩
  have h3 := ((SetModel.opair_mem_ms.1 (hb _ hN)).2.2 _ h1).2 m hmu (by rwa [hr])
  have hNs := mem_omega_subset hN
  rwa [hr, ha.app_rst hNs (mem_succ.2 (.inr rfl)), ha.app_rst hNs (mem_succ.2 (.inl hlt))] at h3

theorem nexR_subset_SSnex (h : NexHyp κ l ρ ν) (hAD : AD V) (hDC : DCon (prod omega (power l)))
    (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hD : IsPairTree D) : nexR D (SS ν) ⊆ SS (nex κ l ρ D ν) := fun x hx => by
  obtain ⟨hxR, hxy⟩ := mem_nexR.1 hx
  have hx := mem_Rl.1 hxR
  have hdx : ∀ {m}, m ∈ (omega : V) → dom (rst x m) = m :=
    fun hm => (hx.rst (mem_omega_subset hm)).dom_eq
  have hxF : ∀ {m}, m ∈ (omega : V) → rst x m ∈ FinSeq (omega : V) := fun hm => hx.rst_mem_FinSeq hm
  have hκO := h.isOrd
  -- the tree of the nodes that can be extended to a real `y`, and a witness for it
  have hSm : ∀ {u}, u ∈ sep (dom ν) (fun u => opair (rst x (dom u)) u ∈ D) ↔
      u ∈ dom ν ∧ opair (rst x (dom u)) u ∈ D := mem_sep
  generalize sep (dom ν) (fun u => opair (rst x (dom u)) u ∈ D) = S at hSm
  obtain ⟨A, hA⟩ := hAD.exists_isWit hθ hκ h.sys (S := S) (fun u hu => (hSm.1 hu).1)
      (fun u hu k hk => by
      obtain ⟨h1, h2⟩ := hSm.1 hu
      have huF := h.sys.mem_FinSeq h1
      have h3 := hD _ _ h2 k hk
      rw [rst_rst ((isOrd_of_mem_omega (mem_FinSeq_dom huF).1).1 k hk)] at h3
      refine hSm.2 ⟨h.sys.restr u k h1 hk, ?_⟩
      rwa [(rst_mem_FinSeq huF (mem_succ.2 (.inl hk))).2]) fun y hy hyS hc =>
        hxy ⟨y, mem_SS.2 ⟨hy, fun m hm => (hSm.1 (hyS m hm)).1, hc⟩, fun m hm => by
      have h1 := (hSm.1 (hyS m hm)).2
      rwa [((mem_Rl.1 hy).rst (mem_omega_subset hm)).dom_eq] at h1⟩
  have hW := hA.isWellOn_wT h.sys hκO
  refine h.isSys.mem_SS_iff.2 ⟨hxR, fun m hm => by rw [dom_nex]; exact hxF hm, fun B hB => ?_⟩
  -- clubs for the given sets, and their intersection
  obtain ⟨Cf, -, hCf⟩ :=
      hDC.exists_omega (P := fun m C =>
        IsClub l C ∧ ∀ f, OfType (bkR κ) (nS κ D ν (rst x m)) C f →
          nPhi κ l D ν (rst x m) f ∈ app B m) fun m hm => by
    obtain ⟨-, C, hC, h1⟩ := mem_pm.1 ((mem_app_nex (hxF hm)).1 (hB m hm)).2
    exact ⟨C, mem_power.2 hC.1, hC, fun f hf => ((mem_sep).1 (h1 f hf)).2⟩
  have hl := h.pc.smallCard
  have hC := isClub_family hl hl.omega_lt (C := fun m => app Cf m) (by prove_def) fun m hm =>
    (hCf m hm).1
  obtain ⟨g, hg⟩ := exists_agree (S := fun m => nS κ D ν (rst x m)) hl h.pc.2.2.1 (bkR_trans hκO)
    wT_subset hW ⟨κ, h.mem, (leC_of_subset wT_subset).trans (seqP_leC hκO h.sub)⟩ (by prove_def)
    (fun _ _ => nS_subset) (fun m hm => h.isWellOn (hxF hm)) (fun _ _ => h.sizeLt) hC
  have hgF : ∀ {m}, m ∈ (omega : V) → app g m ∈ funcs (nS κ D ν (rst x m)) l :=
    fun hm => (hg _ hm).1.mem_funcs hl hC.1
  have hgB : ∀ {m}, m ∈ (omega : V) → nPhi κ l D ν (rst x m) (app g m) ∈ app B m := fun {m} hm =>
    (hCf m hm).2 _ ((hg m hm).1.mono fun α hα => ((mem_sep).1 hα).2 m hm)
  -- the values do not depend on `m`
  have key : ∀ {m j i}, m ∈ (omega : V) → j ∈ (omega : V) → i ∈ m → i ∈ j →
      app (nPhi κ l D ν (rst x m) (app g m)) i = app (nPhi κ l D ν (rst x j) (app g j)) i :=
      fun {m j i} hm hj him hij => by
    have hAl : ∀ {k u}, k ∈ (omega : V) →
        (u ∈ Alv D ν (rst x k) ↔ u ∈ dom ν ∧ cod u ∈ k ∧ opair (rst x (dom u)) u ∈ D) :=
        fun hk => mem_Alv_rst h.sys hk (hdx hk)
    by_cases h1 : ∃ u, u ∈ Alv D ν (rst x m) ∧ cod u = i
    · obtain ⟨u, hu, rfl⟩ := h1
      obtain ⟨h2, -, h3⟩ := (hAl hm).1 hu
      have hu' := (hAl hj).2 ⟨h2, hij, h3⟩
      rw [NexHyp.app_nPhi h.sys hu, NexHyp.app_nPhi h.sys hu',
        (h.ulp u h2).ur_eq_iff (h.section_mem (hgF hm) u) (h.section_mem (hgF hj) u)]
      refine (h.ulp u h2).ult.sep_of (hA.wT_section_mem h.sys (hSm.2 ⟨h2, h3⟩))
        (by prove_def) fun t ht => ?_
      obtain ⟨ht, h4⟩ := (mem_sep).1 ht
      have h5 := wT_subset _ h4
      rw [app_lam ht, app_lam ht]
      exact (hg m hm).2 j hj _ h4 (opair_mem_nS.2 ⟨h5, hu⟩) (opair_mem_nS.2 ⟨h5, hu'⟩)
    · push Not at h1
      rw [NexHyp.app_nPhi_of_dead (by rwa [hdx hm]) h1,
        NexHyp.app_nPhi_of_dead (by rwa [hdx hj]) fun u hu h2 => ?_]
      obtain ⟨h3, -, h4⟩ := (hAl hj).1 hu
      exact h1 u ((hAl hm).2 ⟨h3, h2 ▸ him, h4⟩) h2
  have hnF : ∀ {m}, m ∈ (omega : V) → IsFunc (nPhi κ l D ν (rst x m) (app g m)) m ρ :=
      fun {m} hm => by
    have h1 := (mem_FinSeq_dom (h.nPhi_mem (hxF hm) (hgF hm))).2
    rwa [NexHyp.dom_nPhi, hdx hm] at h1
  have hT : IsFunc (lam omega fun i => app (nPhi κ l D ν (rst x (succ i)) (app g (succ i))) i) omega
      ρ := (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact (hnF (succ_mem_omega hi)).app_mem (mem_succ.2 (.inr rfl))
  refine ⟨_, hT, fun m hm => ?_⟩
  have h1 : rst (lam omega fun i => app (nPhi κ l D ν (rst x (succ i)) (app g (succ i))) i) m =
      nPhi κ l D ν (rst x m) (app g m) :=
    (hT.rst (mem_omega_subset hm)).ext (hnF hm) fun i hi => by
      have hiω := mem_omega_subset hm i hi
      rw [hT.app_rst (mem_omega_subset hm) hi, app_lam hiω]
      exact key (succ_mem_omega hiω) hm (mem_succ.2 (.inr rfl)) hi
  rw [h1]; exact hgB hm

/-- **The operator "there is no `y`" on systems**, with dependent choice for the sets for which it
is used. -/
theorem SS_nex_of_dcon (hN : NexHyp κ l ρ ν) (hAD : AD V)
    (hD1 : DCon (prod omega (funcs (FinSeq κ) l)))
    (hD2 : DCon (prod omega (power l))) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hD : IsPairTree D) :
    SS (nex κ l ρ D ν) = nexR D (SS ν) :=
  SetModel.ext fun x => ⟨fun hx => projMs_subset_nexR hN hD1 x (hN.SS_nex_subset_proj x hx),
    fun hx => nexR_subset_SSnex hN hAD hD2 hθ hκ hD x hx⟩

/-! ### The function of Lemma 8.7 on systems -/

/-- The properties of the function `F` of Lemma 8.7 that are used for systems with support `κ`: it
sends measures on `κ^{<ω}` to measures on `θ^{<ω}`, preserves the dimension and the projections, and
exchanges countably complete towers with the others. -/
structure IsFlip (κ θ F : V) : Prop where
  func : IsFunc F (meas₁ κ) (meas₁ θ)
  dim : ∀ μ n, μ ∈ meas₁ κ → (IsDim κ μ n ↔ IsDim θ (app F μ) n)
  proj : ∀ μ ν, μ ∈ meas₁ κ → ν ∈ meas₁ κ → Projects κ μ ν → Projects θ (app F μ) (app F ν)
  flip : ∀ t, IsFunc t omega (meas₁ κ) → IsMeasTower κ omega t →
    (CtblComplete t ↔ ¬ CtblComplete (lam omega fun n => app F (app t n)))

/-- The system `s ↦ F(ν_s)`, with the measures restricted to `β^{<ω}`. -/
noncomputable def flipS (F β ν : V) : V := lam (FinSeq omega) fun s =>
  sep (power (FinSeq β)) fun X => X ∈ app F (app ν s)

theorem isUltOn_restr {I A U : V} (h : IsUltOn I U) (hA : A ∈ U) :
    IsUltOn A (sep (power A) fun X => X ∈ U) := by
  have hm : ∀ X, X ∈ sep (power A) (fun X => X ∈ U) ↔ X ⊆ A ∧ X ∈ U := fun X => by
    rw [mem_sep, mem_power]
  have hAI := h.sub A hA
  refine ⟨fun X hX => ((hm X).1 hX).1, fun X X' hX h1 h2 => ?_, fun X X' hX hX' => ?_,
    fun X hX => ?_,
    fun h0 => h.ne ((hm _).1 h0).2⟩
  · exact (hm _).2 ⟨h2, h.up _ _ ((hm X).1 hX).2 h1 fun z hz => hAI z (h2 z hz)⟩
  · exact (hm _).2 ⟨fun z hz => ((hm X).1 hX).1 z (mem_inter.1 hz).1,
      h.inter _ _ ((hm X).1 hX).2 ((hm X').1 hX').2⟩
  · refine (h.dich X fun z hz => hAI z (hX z hz)).imp (fun h1 => (hm _).2 ⟨hX, h1⟩) fun h1 =>
      (hm _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, ?_⟩
    refine h.up _ _ (h.inter _ _ hA h1) (fun z hz => ?_) fun z hz => hAI z (mem_sdiff.1 hz).1
    obtain ⟨h2, h3⟩ := mem_inter.1 hz
    exact mem_sdiff.2 ⟨h2, (mem_sdiff.1 h3).2⟩

section Flip

variable (hF : IsFlip κ θ F) (hν : IsHomog omega omega κ ν) (hβ : β ⊆ θ)
  (hb : ∀ s, s ∈ FinSeq (omega : V) → FinSeq β ∈ app F (app ν s))
include hF hν hβ hb

omit hF hν hβ hb in
theorem mem_app_flipS {X : V} (hs : s ∈ FinSeq (omega : V)) :
    X ∈ app (flipS F β ν) s ↔ X ⊆ FinSeq β ∧ X ∈ app F (app ν s) := by
  rw [flipS, app_lam hs, mem_sep, mem_power]

omit hF hν hβ hb in
theorem dom_flipS : dom (flipS F β ν) = FinSeq omega := (isFn_lam _).dom_eq

theorem isSys_flipS : IsSys β (flipS F β ν) := by
  have hm : ∀ s, s ∈ FinSeq (omega : V) → app ν s ∈ meas₁ κ := fun s hs => hν.func.app_mem hs
  have hU : ∀ s, s ∈ FinSeq (omega : V) → IsUltOn (FinSeq θ) (app F (app ν s)) := fun s hs =>
    (mem_meas₁.1 (hF.func.app_mem (hm s hs))).ult
  have hD : ∀ s, s ∈ FinSeq (omega : V) → IsDim θ (app F (app ν s)) (dom s) := fun s hs =>
    (hF.dim _ _ (hm s hs)).1 (hν.dim s hs)
  have hsub := FinSeq_mono hβ
  refine ⟨⟨_, isFn_lam _, Subset.refl _⟩, ?_, fun s i hs hi => ?_, fun s hs => ?_,
    fun s hs i hi X hX => ?_⟩
  · rw [dom_flipS]; exact empty_mem_FinSeq _
  all_goals rw [dom_flipS] at hs
  · rw [dom_flipS]; exact rst_mem_FinSeq_of_mem_omega hs (mem_omega_of_mem (dom_mem_omega hs) hi)
  · refine ⟨?_, (mem_app_flipS hs).2 ⟨fun _ hu => ((mem_sep).1 hu).1, ?_⟩⟩
    · rw [flipS, app_lam hs]; exact isUltOn_restr (hU s hs) (hb s hs)
    · refine (hU s hs).up _ _ ((hU s hs).inter _ _ (hb s hs) (hD s hs).2)
        (fun u hu => ?_) fun u hu =>
        hsub u ((mem_sep).1 hu).1
      obtain ⟨h1, h2⟩ := mem_inter.1 hu
      exact (mem_sep).2 ⟨h1, (mem_pw.1 h2).2⟩
  · have hi' := mem_omega_of_mem (dom_mem_omega hs) hi
    have h1 := rst_mem_FinSeq_of_mem_omega hs hi'
    obtain ⟨h3, h4⟩ := (mem_app_flipS h1).1 hX
    have h2 := hD _ h1
    rw [dom_rst hs (subset_of_mem_omega (dom_mem_omega hs) hi)] at h2
    have h5 := ((hF.proj _ _ (hm s hs) (hm _ h1) (hν.proj_rst hs hi')).mem_iff (hU s hs)
      (hU _ h1) h2
      ((hU _ h1).sub X h4)).1 h4
    refine (mem_app_flipS hs).2 ⟨fun _ hu => ((mem_sep).1 hu).1, ?_⟩
    refine (hU s hs).up _ _ ((hU s hs).inter _ _ (hb s hs) h5) (fun u hu => ?_) fun u hu =>
        hsub u ((mem_sep).1 hu).1
    obtain ⟨h6, h7⟩ := mem_inter.1 hu
    exact (mem_sep).2 ⟨h6, ((mem_sep).1 h7).2⟩

/-- **The negation.** The system `flipS F β ν` defines the complement of the set of `ν`. -/
theorem mem_SS_flipS (h : AD V) (hx : x ∈ Rl V) : x ∈ SS (flipS F β ν) ↔ x ∉ SS ν := by
  have h1 := isHomog_of_isSys h (isSys_flipS hF hν hβ hb) dom_flipS
  have hx' := mem_Rl.1 hx
  rw [mem_SS_iff_homS h1, mem_SS_iff_homS hν, mem_homS, mem_homS, and_iff_right hx',
    and_iff_right hx']
  have h2 := hν.isMeasTower hx'
  have hr : ∀ m, m ∈ (omega : V) → rst x m ∈ FinSeq (omega : V) := fun m hm => hx'.rst_mem_FinSeq hm
  rw [hF.flip _ ((isFn_twr _ _).isFunc fun m hm => by
    rw [app_twr hm]; exact hν.func.app_mem (hr m hm)) h2, not_not]
  constructor
  · intro h3 A hA
    obtain ⟨f, hf, h4⟩ := h3 (lam omega fun m => app A m ∩ FinSeq β) fun m hm => by
      have h5 := hA m hm
      rw [app_lam hm, app_twr hm] at h5
      rw [app_lam hm, app_twr hm, mem_app_flipS (hr m hm)]
      exact ⟨fun _ hu => (mem_inter.1 hu).2, (mem_meas₁.1 (hF.func.app_mem
        (hν.func.app_mem (hr m hm)))).ult.inter _ _ h5 (hb _ (hr m hm))⟩
    exact ⟨f, hf, fun m hm => by
      have h5 := h4 m hm
      rw [app_lam hm] at h5
      exact (mem_inter.1 h5).1⟩
  · intro h3 A hA
    exact h3 A fun m hm => by
      have h5 := hA m hm
      rw [app_twr hm, mem_app_flipS (hr m hm)] at h5
      rw [app_lam hm, app_twr hm]; exact h5.2

end Flip

/-! ### Sequences of tuples of numbers -/

/-- The sequence of the `1`-tuples of the members of a sequence of numbers. -/
noncomputable def dcS (s : V) : V := lam (dom s) fun i => lam (succ ∅) fun _ => app s i

/-- The sequence of numbers that a sequence of `n`-tuples of numbers gives: an initial segment of
the real whose section `i` is given by the `i`-th members of the tuples. -/
noncomputable def enS (s : V) : V := lam (dom s) fun m => app (app s (prr (succ m))) (prl (succ m))

@[defn] protected theorem DT.dcS {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c =>
    dcS (f c) := by
  unfold DerivedModel.dcS; prove_def

@[defn] protected theorem DT.enS {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c =>
    enS (f c) := by
  unfold DerivedModel.enS; prove_def

@[defn] protected theorem DT.flipS {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) :
    DT fun c => flipS (f c) (g c) (h c) := by unfold DerivedModel.flipS; prove_def

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.dcS (hf : UT f) : UT fun A c => dcS (f A c) := by
  unfold DerivedModel.dcS; prove_up

@[defnu] protected theorem UT.enS (hf : UT f) : UT fun A c => enS (f A c) := by
  unfold DerivedModel.enS; prove_up

@[defnu] protected theorem UT.flipS (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => flipS (f A c) (g A c) (h A c) := by unfold DerivedModel.flipS; prove_up

end Uniform

theorem isFn_dcS (s : V) : IsFn (dcS s) (dom s) := isFn_lam _

theorem app_dcS {i : V} (hi : i ∈ dom s) : app (dcS s) i = lam (succ ∅) fun _ =>
    app s i := app_lam hi

theorem isFn_enS (s : V) : IsFn (enS s) (dom s) := isFn_lam _

theorem app_enS {m : V} (hm : m ∈ dom s) :
    app (enS s) m = app (app s (prr (succ m))) (prl (succ m)) := app_lam hm

theorem dcS_spec : ∀ s, s ∈ FinSeq (omega : V) → dcS s ∈ FinSeq (funcs (num 1 : V) omega) ∧
    dom (dcS s) = dom s ∧ ∀ i, i ∈ succ (dom s) → dcS (rst s i) = rst (dcS s) i := by
  intro s hs
  have hf := isFunc_of_mem_FinSeq hs
  have h1 : IsFunc (dcS s) (dom s) (funcs (num 1 : V) omega) := isFunc_lam fun i hi =>
    mem_funcs.2 (isFunc_lam fun _ _ => hf.app_mem hi)
  refine ⟨mem_FinSeq.2 ⟨_, dom_mem_omega hs, h1⟩, h1.dom_eq, fun i hi => ?_⟩
  have hi' : i ⊆ dom s := (mem_succ.1 hi).elim (subset_of_mem_omega (dom_mem_omega hs)) fun h =>
    h ▸ Subset.refl _
  refine IsFn.ext (x := i) ?_ (h1.rst hi').isFn fun j hj => ?_
  · have h2 := isFn_dcS (rst s i)
    rwa [dom_rst hs hi'] at h2
  · rw [h1.app_rst hi' hj, app_dcS (by rwa [dom_rst hs hi']), app_dcS (hi' j hj)]
    exact lam_congr fun _ _ => hf.app_rst hi' hj

/-- The members of the tuple with the number `j` and the place `i`, for `m + 1 = ⟨i, j⟩`. -/
theorem exists_pr_succ {m : V} (hm : m ∈ (omega : V)) : ∃ i j, i ∈ (omega : V) ∧ j ∈ (omega : V) ∧
    succ m = pr i j ∧ prl (succ m) = i ∧ prr (succ m) = j ∧ j ∈ succ m := by
  obtain ⟨i, j, hi, hj, h⟩ := exists_pr (succ_mem_omega hm) (succ_ne_empty m)
  exact ⟨i, j, hi, hj, h, by rw [h, prl_pr hi hj], by rw [h, prr_pr hi hj], h ▸ (mem_pr hi hj).2⟩

theorem app_tuple_mem {f i : V} (hf : IsFunc f k omega) : app f i ∈ (omega : V) := by
  by_cases h : i ∈ k
  · exact hf.app_mem h
  · rw [app_eq_empty_of_notMem (by rwa [hf.dom_eq])]; exact empty_mem_omega

theorem enS_spec : ∀ s, s ∈ FinSeq (funcs k (omega : V)) → enS s ∈ FinSeq (omega : V) ∧
    dom (enS s) = dom s ∧ ∀ i, i ∈ succ (dom s) → enS (rst s i) = rst (enS s) i := fun s hs => by
  have hf := isFunc_of_mem_FinSeq hs
  have hd := dom_mem_omega hs
  -- the number of the tuple is not above `m`
  have hj : ∀ {m n}, n ∈ (omega : V) → m ∈ n → prr (succ m) ∈ n := fun {m n} hn hm => by
    obtain ⟨i, j, -, -, -, -, h1, h2⟩ := exists_pr_succ (mem_omega_of_mem hn hm)
    rw [h1]
    rcases mem_succ.1 h2 with h2 | rfl
    exacts [(isOrd_of_mem_omega hn).trans h2 hm, hm]
  have h1 : IsFunc (enS s) (dom s) omega := isFunc_lam fun m hm =>
    app_tuple_mem (mem_funcs.1 (hf.app_mem (hj hd hm)))
  refine ⟨mem_FinSeq.2 ⟨_, hd, h1⟩, h1.dom_eq, fun i hi => ?_⟩
  have hi' : i ⊆ dom s := (mem_succ.1 hi).elim (subset_of_mem_omega hd) fun h => h ▸ Subset.refl _
  have hiω : i ∈ (omega : V) := (mem_succ.1 hi).elim (mem_omega_of_mem hd) fun h => h ▸ hd
  refine IsFn.ext (x := i) ?_ (h1.rst hi').isFn fun m hm => ?_
  · have h2 := isFn_enS (rst s i)
    rwa [dom_rst hs hi'] at h2
  · rw [h1.app_rst hi' hm, app_enS (by rwa [dom_rst hs hi']), app_enS (hi' m hm),
      hf.app_rst hi' (hj hiω hm)]

/-- The branch of `1`-tuples that a real gives. -/
theorem exists_dcS_branch (hx : x ∈ Rl V) : ∃ z, IsFunc z omega (funcs (num 1) (omega : V)) ∧
    tupR 1 z 0 = x ∧
    (∀ m, m ∈ (omega : V) → dcS (rst x m) = rst z m) ∧
      ∀ z', IsFunc z' omega (funcs (num 1) (omega : V)) → tupR 1 z' 0 = x → z' = z := by
  have hx' := mem_Rl.1 hx
  have h0 : (num 0 : V) ∈ (succ ∅ : V) := mem_succ.2 (.inr rfl)
  have hz : IsFunc (lam omega fun i => lam (succ ∅) fun _ => app x i) omega
    (funcs (num 1) (omega : V)) :=
    isFunc_lam fun i hi => mem_funcs.2 (isFunc_lam fun _ _ => hx'.app_mem hi)
  refine ⟨_, hz, ?_, fun m hm => ?_, fun z' hz' h1 => ?_⟩
  · have h2 : IsFunc (tupR 1 (lam omega fun i => lam (succ ∅) fun _ => app x i) 0) omega omega :=
      isFunc_lam fun i hi => by
        rw [app_lam hi]; exact app_tuple_mem (mem_funcs.1 (hz.app_mem hi) |> fun h => by
          rwa [app_lam hi] at h)
    refine h2.ext hx' fun i hi => ?_
    rw [tupR, app_lam hi, app_lam hi]; exact app_lam h0
  · have hs := hx'.rst_mem_FinSeq hm
    have hd := dom_rst_branch hx' hm
    refine IsFn.ext (x := m) ?_ (hz.rst (mem_omega_subset hm)).isFn fun i hi => ?_
    · have h2 := isFn_dcS (rst x m)
      rwa [hd] at h2
    · rw [hz.app_rst (mem_omega_subset hm) hi, app_lam (mem_omega_of_mem hm hi),
        app_dcS (by rwa [hd])]
      exact lam_congr fun _ _ => hx'.app_rst (mem_omega_subset hm) hi
  · refine hz'.ext hz fun i hi => ?_
    rw [app_lam hi]
    refine (mem_funcs.1 (hz'.app_mem hi)).isFn.ext (isFn_lam _) fun j hj => ?_
    obtain rfl : j = ∅ := (mem_succ.1 hj).resolve_left (notMem_empty j)
    rw [← h1]
    refine Eq.trans ?_ (app_lam (F := fun _ => app (tupR 1 z' 0) i) h0).symm
    exact (app_lam (F := fun m => app (app z' m) ∅) hi).symm

/-- The real whose first sections are the members of an `n`-tuple of reals. -/
theorem exists_enS_branch {n : ℕ} {z : V} (hz : IsFunc z omega (funcs (num n) (omega : V))) :
    ∃ y, y ∈ Rl V ∧ (∀ m, m ∈ (omega : V) → enS (rst z m) = rst y m) ∧
      ∀ i : Fin n, sc y (num i) = tupR n z i := by
  have hv : ∀ m, m ∈ (omega : V) → app (app z (prr (succ m))) (prl (succ m)) ∈ (omega : V) :=
    fun m hm => by
    obtain ⟨i, j, -, hj, -, -, h1, -⟩ := exists_pr_succ hm
    rw [h1]; exact app_tuple_mem (mem_funcs.1 (hz.app_mem hj))
  have hy := isFunc_lam (F := fun m => app (app z (prr (succ m))) (prl (succ m))) hv
  refine ⟨_, mem_Rl.2 hy, fun m hm => ?_, fun i => ?_⟩
  · have hs := hz.rst_mem_FinSeq hm
    have hd := dom_rst_branch hz hm
    refine IsFn.ext (x := m) ?_ (hy.rst (mem_omega_subset hm)).isFn fun i hi => ?_
    · have h2 := isFn_enS (rst z m)
      rwa [hd] at h2
    · have hiω := mem_omega_of_mem hm hi
      obtain ⟨a, b, -, -, -, -, h1, h2⟩ := exists_pr_succ hiω
      have h3 : prr (succ i) ∈ m := by
        rw [h1]
        rcases mem_succ.1 h2 with h2 | rfl
        exacts [(isOrd_of_mem_omega hm).trans h2 hi, hi]
      rw [hy.app_rst (mem_omega_subset hm) hi, app_lam hiω, app_enS (by rwa [hd]),
        hz.app_rst (mem_omega_subset hm) h3]
  · refine Rl_ext (sc_mem (mem_Rl.2 hy) (num_mem_omega _)) (mem_Rl.2 (isFunc_lam fun m hm =>
      app_tuple_mem (mem_funcs.1 (hz.app_mem hm)))) fun j hj => ?_
    obtain ⟨m, hm, h1⟩ := (omega_cases (pr_mem (num_mem_omega (V := V) i) hj)).resolve_left
      (pr_ne (num_mem_omega _) hj)
    rw [app_sc (num_mem_omega _) hj hm h1.symm, app_lam hm, ← h1, prr_pr (num_mem_omega _) hj,
      prl_pr (num_mem_omega _) hj]
    exact (app_lam (F := fun m => app (app z m) (num i)) hj).symm

end DerivedModel
