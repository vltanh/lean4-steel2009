module

public import DerivedModel.Section2.ClosureMeasures

/-!
# The tree of a weak homogeneity system

The construction for Proposition 2.12 of J. R. Steel, *The derived model theorem*. Let `μ` be a weak
homogeneity system over `Y` with support `Z` whose measures are closed under intersections of
`|Y|` sets. The measures are pairwise different, so there are pairwise disjoint sets `C_s` with
`μ_s(C_s) = 1`. They are shrunk by sets that witness the incompleteness of the towers
`⟨μ_{x ↾ i_k}⟩` for the points `x` outside `W_μ`, and made coherent under projections. The tree `T`
consists of the pairs `(r, u)` such that `u` belongs to the set for some `s ⊇ r` for which `μ_s` has
dimension `dom u = dom r`.

* `IsMeasOn₁.ae_ball_FinSeq`, `IsMeasOn₁.ae_ball_Rl`: a countably additive measure that is
  `κ`-additive for some `κ > |Y|` is closed under the intersections of families that are indexed by
  `Y^{<ω}` or by the reals.
* `IsWHomog.exists_disjoint`: pairwise disjoint sets of measure one for the measures of a system.
* `IsWHomog.exists_witness`: sets `B_s` such that no `f` has `f ↾ n ∈ B_{x ↾ i_n}` for all `n`, if
  `⟨μ_{x ↾ i_n}⟩` is a tower and `x ∉ W_μ`.
* `IsWHomog.exists_tree`: the tree.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-! ### Families that are indexed by finite sequences and by reals -/

section Families

variable [IsZFC V] {κ I U Y : V} {P : V → V → Prop}

theorem IsMeasOn₁.ae_ball_FinSeq (h₁ : IsMeasOn₁ I U) (h : IsMeasOn κ I U) (hY : SizeLt Y κ)
    (h1 : ∀ s, s ∈ FinSeq Y → sep I (P s) ∈ U)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep I (fun i => ∀ s, s ∈ FinSeq Y → P s i) ∈ U := by
  rcases leC_total Y omega with h2 | h2
  · exact h₁.ae_ball (FinSeq_leC h2) h1 hP
  · exact h.ae_ball' (.mono (FinSeq_leC_self h2) hY) h1 hP

theorem IsMeasOn₁.ae_ball_Rl (h₁ : IsMeasOn₁ I U) (h1 : ∀ x, x ∈ Rl V → sep I (P x) ∈ U)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep I (fun i => ∀ x, x ∈ Rl V → P x i) ∈ U := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  exact h₁.ae_ball_funcs ((isMeasOn_omega1_iff hκ).2 h₁) hκ.1 (hκ.sizeLt_iff.2 (LeC.refl _)) h1 hP

end Families

section Tree

variable [IsZFC V] {κ κ' Y Z μ x i s : V}

/-! ### Disjoint sets and witnesses of incompleteness -/

/-- **Pairwise disjoint sets.** The measures `μ_s` are pairwise different, and closed under
intersections that are indexed by `Y^{<ω}`. -/
theorem IsWHomog.exists_disjoint (h : IsWHomog κ Y Z μ) (hY : SizeLt Y κ) :
    ∃ C, (∀ s, s ∈ FinSeq Y → app C s ∈ app μ s) ∧
      ∀ s t u, s ∈ FinSeq Y → t ∈ FinSeq Y → u ∈ app C s → u ∈ app C t → s = t := by
  have hU : ∀ s, s ∈ FinSeq Y → IsUltOn (FinSeq Z) (app μ s) := fun s hs => (h.app_mem hs).ult
  -- a set `d(s, t)` in `μ_s` and not in `μ_t`
  obtain ⟨d, -, hd⟩ := exists_fn (R := fun p A => pfst p ≠ psnd p →
      A ∈ app μ (pfst p) ∧ A ∉ app μ (psnd p)) (prod (FinSeq Y) (FinSeq Y)) fun p hp => by
    obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]
    by_cases h1 : ∃ A, A ∈ app μ s ∧ A ∉ app μ t
    · obtain ⟨A, hA⟩ := h1; exact ⟨A, fun _ => hA⟩
    · refine ⟨∅, fun h2 => (h2 (h.inj.2 s t hs ht ?_)).elim⟩
      exact IsUltOn.eq_of_subset (hU s hs) (hU t ht) fun A hA => not_not.1 fun h3 => h1 ⟨A, hA, h3⟩
  have hd' : ∀ {s t}, s ∈ FinSeq Y → t ∈ FinSeq Y → s ≠ t →
      app d (opair s t) ∈ app μ s ∧ app d (opair s t) ∉ app μ t := fun {s t} hs ht hst => by
    have h1 := hd _ (opair_mem_prod.2 ⟨hs, ht⟩)
    rw [pfst_opair, psnd_opair] at h1; exact h1 hst
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, s ∈ FinSeq Y →
      app C s = sep (FinSeq Z) fun u => ∀ t, t ∈ FinSeq Y → t ≠ s →
      u ∈ app d (opair s t) ∧ u ∉ app d (opair t s) := ⟨lam (FinSeq Y) _, fun s hs => app_lam hs⟩
  have hm : ∀ {s u}, s ∈ FinSeq Y → (u ∈ app C s ↔ u ∈ FinSeq Z ∧ ∀ t, t ∈ FinSeq Y → t ≠ s →
      u ∈ app d (opair s t) ∧ u ∉ app d (opair t s)) := fun hs => by rw [hC _ hs, mem_sep]
  refine ⟨C, fun s hs => ?_, fun s t u hs ht h1 h2 => ?_⟩
  · rw [hC s hs]
    refine (h.app_mem hs).ae_ball_FinSeq (h.isMeasOn hs) hY (P := fun t u => t ≠ s →
      u ∈ app d (opair s t) ∧ u ∉ app d (opair t s)) fun t ht => ?_
    by_cases hts : t = s
    · exact ae_of_forall (hU s hs) fun u _ h1 => (h1 hts).elim
    · have h1 := (hd' hs ht (Ne.symm hts)).1
      have h2 := hd' ht hs hts
      have h3 := (mem_iff_ae ((hU s hs).sub _ h1)).1 h1
      have h4 := (ae_not_iff (hU s hs) (P := fun u => u ∈ app d (opair t s))).2 fun h4 =>
        h2.2 ((mem_iff_ae ((hU t ht).sub _ h2.1)).2 h4)
      exact ae_mono (hU s hs) (ae_and (hU s hs) h3 h4) fun u _ h5 _ => h5
  · by_contra hst
    exact (((hm ht).1 h2).2 s hs hst).2 (((hm hs).1 h1).2 t ht (Ne.symm hst)).1

/-- **Witnesses of incompleteness.** There are sets `B_s` with `μ_s(B_s) = 1` such that for
`x ∉ W_μ` and a tower `⟨μ_{x ↾ i_n}⟩` no `f` has `f ↾ n ∈ B_{x ↾ i_n}` for all `n`. The set `B_s` is
an intersection over all `x` and `i`. -/
theorem IsWHomog.exists_witness (h : IsWHomog κ Y Z μ) (hκ : IsOrd κ) (hY : SizeLt Y κ) :
    ∃ B, (∀ s, s ∈ FinSeq Y → app B s ∈ app μ s) ∧ ∀ x i, IsFunc x omega Y →
      x ∉ whomS Y Z μ → IsFunc i omega omega → IsMeasTower Z omega (subTwr μ x i) →
        ¬ ∃ f, IsFn f omega ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app B (rst x (app i n)) := by
  obtain ⟨w, -, hw⟩ := exists_fn (R := fun p A => ¬ CtblComplete (subTwr μ (pfst p) (psnd p)) →
      (∀ n, n ∈ (omega : V) → app A n ∈ app (subTwr μ (pfst p) (psnd p)) n) ∧
        ¬ ∃ f, IsFn f omega ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app A n)
      (prod (funcs omega Y) (Rl V)) fun p _ => by
    by_cases h1 : CtblComplete (subTwr μ (pfst p) (psnd p))
    · exact ⟨∅, fun h2 => (h2 h1).elim⟩
    · have h2 := h1
      unfold CtblComplete at h2
      push Not at h2
      obtain ⟨A, hA, h3⟩ := h2
      exact ⟨A, fun _ => ⟨hA, fun ⟨f, hf, h4⟩ => let ⟨n, hn, h5⟩ := h3 f hf; h5 (h4 n hn)⟩⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ s, s ∈ FinSeq Y → app B s = sep (FinSeq Z) fun u =>
      ∀ x, x ∈ funcs omega Y → ∀ i, i ∈ Rl V → ∀ n, n ∈ (omega : V) →
        ¬ CtblComplete (subTwr μ x i) → rst x (app i n) = s → u ∈ app (app w (opair x i)) n :=
    ⟨lam (FinSeq Y) _, fun s hs => app_lam hs⟩
  have hm : ∀ {s u}, s ∈ FinSeq Y → (u ∈ app B s ↔
      u ∈ FinSeq Z ∧ ∀ x, x ∈ funcs omega Y → ∀ i, i ∈ Rl V → ∀ n, n ∈ (omega : V) →
        ¬ CtblComplete (subTwr μ x i) → rst x (app i n) = s → u ∈ app (app w (opair x i)) n) :=
    fun hs => by rw [hB _ hs, mem_sep]
  refine ⟨B, fun s hs => ?_, fun x i hx hxW hi hT ⟨f, hf, h1⟩ => ?_⟩
  · have hMs := h.app_mem hs
    have hUs := hMs.ult
    rw [hB s hs]
    refine hMs.ae_ball_funcs (h.isMeasOn hs) hκ hY (P := fun x u => ∀ i, i ∈ Rl V → ∀ n,
      n ∈ (omega : V) → ¬ CtblComplete (subTwr μ x i) → rst x (app i n) = s →
        u ∈ app (app w (opair x i)) n) fun x hx => ?_
    refine hMs.ae_ball_Rl (P := fun i u => ∀ n, n ∈ (omega : V) →
      ¬ CtblComplete (subTwr μ x i) → rst x (app i n) = s →
        u ∈ app (app w (opair x i)) n) fun i hi => ?_
    refine hMs.ae_ball (LeC.refl _) (P := fun n u => ¬ CtblComplete (subTwr μ x i) →
      rst x (app i n) = s → u ∈ app (app w (opair x i)) n) fun n hn => ?_
    by_cases h1 : ¬ CtblComplete (subTwr μ x i) ∧ rst x (app i n) = s
    · have h2 := hw _ (opair_mem_prod.2 ⟨hx, hi⟩)
      rw [pfst_opair, psnd_opair] at h2
      have h3 := (h2 h1.1).1 n hn
      rw [app_subTwr hn, h1.2] at h3
      exact ae_of_mem hUs h3 fun u hu _ _ => hu
    · exact ae_of_forall hUs fun u _ h2 h3 => (h1 ⟨h2, h3⟩).elim
  · have h2 : ¬ CtblComplete (subTwr μ x i) := fun h2 => hxW (mem_whomS.2 ⟨hx, i, hi, hT, h2⟩)
    have h3 := hw _ (opair_mem_prod.2 ⟨mem_funcs.2 hx, mem_Rl.2 hi⟩)
    rw [pfst_opair, psnd_opair] at h3
    exact (h3 h2).2 ⟨f, hf, fun n hn => ((hm (hx.rst_mem_FinSeq (hi.app_mem hn))).1 (h1 n hn)).2 x
      (mem_funcs.2 hx) i (mem_Rl.2 hi) n hn h2 rfl⟩

/-! ### The tree -/

/-- **The tree of a weak homogeneity system** that is `κ`-complete for some `κ > |Y|`: there is a
tree `T` on `Y × Z` that is weakly homogeneous via the system. -/
theorem IsWHomog.exists_tree (h : IsWHomog κ Y Z μ) (hκ : IsOrd κ) (hY : SizeLt Y κ) :
    ∃ T, IsWHVia κ Y Z T μ := by
  have hU : ∀ {s}, s ∈ FinSeq Y → IsUltOn (FinSeq Z) (app μ s) := fun hs => (h.app_mem hs).ult
  obtain ⟨C, hC, hCd⟩ := h.exists_disjoint hY
  obtain ⟨B, hB, hBw⟩ := h.exists_witness hκ hY
  -- the coherent sets
  have hH : ∃ H, (∀ s, s ∈ FinSeq Y → app H s ∈ app μ s) ∧ ∀ s u, s ∈ FinSeq Y →
      (u ∈ app H s ↔ u ∈ FinSeq Z ∧ ∀ r, r ∈ FinSeq Y → r ⊆ s → ∀ m, m ∈ (omega : V) →
        Projects Z (app μ s) (app μ r) → IsDim Z (app μ r) m →
          rst u m ∈ app C r ∧ rst u m ∈ app B r) := by
    refine ⟨lam (FinSeq Y) fun s => sep (FinSeq Z) fun u => ∀ r, r ∈ FinSeq Y → r ⊆ s → ∀ m,
      m ∈ (omega : V) → Projects Z (app μ s) (app μ r) → IsDim Z (app μ r) m →
        rst u m ∈ app C r ∧ rst u m ∈ app B r, fun s hs => ?_, fun s u hs => by
          rw [app_lam hs, mem_sep]⟩
    rw [app_lam hs]
    refine (h.app_mem hs).ae_ball_FinSeq (h.isMeasOn hs) hY (P := fun r u => r ⊆ s → ∀ m,
      m ∈ (omega : V) → Projects Z (app μ s) (app μ r) → IsDim Z (app μ r) m →
        rst u m ∈ app C r ∧ rst u m ∈ app B r) fun r hr => ?_
    by_cases h1 : Projects Z (app μ s) (app μ r)
    · obtain ⟨m, -, -, -, hm, -⟩ := id h1
      have h2 := (h1.mem_iff (hU hs) (hU hr) hm ((hU hr).sub _ (hC r hr))).1 (hC r hr)
      have h3 := (h1.mem_iff (hU hs) (hU hr) hm ((hU hr).sub _ (hB r hr))).1 (hB r hr)
      refine ae_mono (hU hs) (ae_and (hU hs) h2 h3) fun u _ h4 _ m' _ _ hm' => ?_
      obtain rfl := hm.unique (hU hr) hm'
      exact h4
    · exact ae_of_forall (hU hs) fun u _ _ m _ h2 => (h1 h2).elim
  obtain ⟨H, hH, hHm⟩ := hH
  -- the projection of `μ_s` to dimension `k`
  have hproj : ∀ {s n k}, s ∈ FinSeq Y → IsDim Z (app μ s) n → k ∈ (omega : V) → k ⊆ n →
      ∃ r, r ∈ FinSeq Y ∧ r ⊆ s ∧ Projects Z (app μ s) (app μ r) ∧ IsDim Z (app μ r) k :=
    fun {s n k} hs hn hk hkn => by
      have h1 := projects_mprj (hU hs) hn hk hkn
      obtain ⟨i, hi, h2⟩ := h.proj s _ hs (mem_meas₁.2 ((h.app_mem hs).mprj hk)) h1
      refine ⟨rst s i, rst_mem_FinSeq_of_mem_omega hs hi, rst_subset, ?_, ?_⟩
      · rw [h2]; exact h1
      · rw [h2]; exact isDim_mprj (hU hs) hn hk hkn
  -- the sets are coherent
  have hcoh : ∀ {s r n k u}, s ∈ FinSeq Y → r ∈ FinSeq Y → r ⊆ s → IsDim Z (app μ s) n →
      IsDim Z (app μ r) k → Projects Z (app μ s) (app μ r) → u ∈ app H s → rst u k ∈ app H r := by
    intro s r n k u hs hr hrs hn hk hp hu
    obtain ⟨h1, h2⟩ := (hHm s u hs).1 hu
    refine (hHm r _ hr).2 ⟨rst_mem_FinSeq_of_mem_omega h1 hk.1, fun q hq hqr m hm hpq hdm => ?_⟩
    rw [rst_rst (hpq.dim_subset (hU hr) (hU hq) hk hdm)]
    exact h2 q hq (Subset.trans hqr hrs) m hm (hp.trans (hU hs) (hU hr) (hU hq) hpq) hdm
  have hdimd : ∀ {s n}, s ∈ FinSeq Y → IsDim Z (app μ s) n → n ⊆ dom s := fun {s n} hs hn => by
    obtain ⟨m, hm, h1⟩ := h.dim s hs
    rwa [hn.unique (hU hs) h1]
  -- the tree
  obtain ⟨T, hTs, hT⟩ : ∃ T, T ⊆ prod (FinSeq Y) (FinSeq Z) ∧ ∀ r u,
      opair r u ∈ T ↔ (r ∈ FinSeq Y ∧ u ∈ FinSeq Z) ∧ dom r = dom u ∧
      ∃ s, s ∈ FinSeq Y ∧ r ⊆ s ∧ IsDim Z (app μ s) (dom u) ∧ u ∈ app H s :=
    ⟨sep (prod (FinSeq Y) (FinSeq Z)) fun p => dom (pfst p) = dom (psnd p) ∧
      ∃ s, s ∈ FinSeq Y ∧ pfst p ⊆ s ∧ IsDim Z (app μ s) (dom (psnd p)) ∧ psnd p ∈ app H s,
      fun _ hz => ((mem_sep).1 hz).1, fun r u => by
        rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]⟩
  have hTr : IsTr Y Z T := by
    refine ⟨fun z hz => ?_, fun r u k hz hk => ?_⟩
    · have hz' : z ∈ prod (FinSeq Y) (FinSeq Z) := hTs z hz
      obtain ⟨r, u, -, -, rfl⟩ := mem_prod.1 hz'
      obtain ⟨⟨h1, h2⟩, h3, -⟩ := (hT r u).1 hz
      exact ⟨dom u, dom_mem_omega h2, r, u, h3 ▸ isFunc_of_mem_FinSeq h1, isFunc_of_mem_FinSeq h2,
        rfl⟩
    · obtain ⟨⟨hr, hu⟩, hd, s, hs, hrs, hdim, huH⟩ := (hT r u).1 hz
      have hdu := dom_mem_omega hu
      rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega hdu) with h1 | h1
      · have hku := subset_of_mem_omega hdu h1
        obtain ⟨q, hq, hqs, hpq, hqd⟩ := hproj hs hdim hk hku
        have hdu' := dom_rst hu hku
        have hdr' := dom_rst hr (hd ▸ hku)
        refine (hT _ _).2 ⟨⟨rst_mem_FinSeq_of_mem_omega hr hk, rst_mem_FinSeq_of_mem_omega hu hk⟩,
          hdr'.trans hdu'.symm, q, hq, ?_, hdu'.symm ▸ hqd, hcoh hs hq hqs hdim hqd hpq huH⟩
        -- `r ↾ k` and `q` are initial segments of `s`
        have h2 := (FinSeq_subset_iff hr hs).1 hrs
        have h3 := (FinSeq_subset_iff hq hs).1 hqs
        have h4 : k ⊆ dom q := hdimd hq hqd
        rw [h2.2, rst_rst (hd ▸ hku), ← rst_rst h4, ← h3.2]
        exact rst_subset
      · rw [rst_eq_self_of_subset hr (hd ▸ h1), rst_eq_self_of_subset hu h1]; exact hz
  have hself : ∀ {s n u}, s ∈ FinSeq Y → IsDim Z (app μ s) n → u ∈ app H s → dom u = n →
      u ∈ app C s ∧ u ∈ app B s := fun {s n u} hs hn hu hd => by
    obtain ⟨h1, h2⟩ := (hHm s u hs).1 hu
    have h3 := h2 s hs (Subset.refl s) n hn.1 (.refl (hU hs) hn) hn
    rwa [← hd, rst_dom_self h1] at h3
  have hlarge : ∀ {s n}, s ∈ FinSeq Y → IsDim Z (app μ s) n → sect Z T (rst s n) ∈ app μ s :=
    fun {s n} hs hn => by
      refine (hU hs).up _ _ ((hU hs).inter _ _ (hH s hs) hn.2) (fun u hu => ?_) sect_subset
      obtain ⟨h1, h2⟩ := mem_inter.1 hu
      obtain ⟨h3, h4⟩ := mem_pw.1 h2
      refine mem_sect.2 ⟨h3, (hT _ _).2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hn.1, h3⟩, ?_, s, hs,
        rst_subset, h4.symm ▸ hn, h1⟩⟩
      rw [dom_rst hs (hdimd hs hn), h4]
  refine ⟨T, hTr, h, SetModel.ext fun x => ?_, fun s hs => ?_⟩
  · rw [mem_projM_iff_sect]
    constructor
    · rintro ⟨hx, f, hf, hfT⟩
      by_contra hxW
      -- the sequence `c(n)` for which `f ↾ n` is in the set for `c(n)`
      obtain ⟨c, hcF, hc'⟩ := exists_fn (R := fun n s => s ∈ FinSeq Y ∧ rst x n ⊆ s ∧
          IsDim Z (app μ s) n ∧ rst f n ∈ app H s) (omega : V) fun n hn => by
        obtain ⟨-, -, s, hs, h1, h2, h3⟩ := (hT _ _).1 (mem_sect.1 (hfT n hn)).2
        rw [dom_rst_branch hf hn] at h2
        exact ⟨s, hs, h1, h2, h3⟩
      have hst : ∀ {m n}, m ∈ (omega : V) → n ∈ (omega : V) → m ⊆ n →
          app c m ⊆ app c n ∧ Projects Z (app μ (app c n)) (app μ (app c m)) := by
        intro m n hm hn hmn
        obtain ⟨h1, h2, h3, h4⟩ := hc' n hn
        obtain ⟨h1', h2', h3', h4'⟩ := hc' m hm
        obtain ⟨q, hq, hqs, hpq, hqd⟩ := hproj h1 h3 hm hmn
        have h5 := hcoh h1 hq hqs h3 hqd hpq h4
        rw [rst_rst hmn] at h5
        have hd := dom_rst_branch hf hm
        have h6 := hCd q (app c m) _ hq h1' (hself hq hqd h5 hd).1 (hself h1' h3' h4' hd).1
        exact h6 ▸ ⟨hqs, hpq⟩
      have hcx : ∀ {n}, n ∈ (omega : V) → app c n = rst x (dom (app c n)) := fun {n} hn => by
        have h1 := (hc' n hn).1
        obtain ⟨N, hN, h2, h3⟩ := exists_omega_max (dom_mem_omega h1) hn
        have h4 := (hc' N hN).1
        have h5 := (FinSeq_subset_iff h1 h4).1 (hst hn hN (subset_of_mem_omega hN h3)).1
        have h6 := (FinSeq_subset_iff (hx.rst_mem_FinSeq hN) h4).1 (hc' N hN).2.1
        rw [dom_rst_branch hx hN] at h6
        rw [← rst_rst h2, h6.2, rst_rst h2]; exact h5.2
      have hi : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => dom (app c n)) n = dom (app c n) :=
        fun hn => app_lam hn
      have hi' : IsFunc (lam omega fun n => dom (app c n)) omega (omega : V) :=
        (isFn_lam _).isFunc fun n hn => by rw [hi hn]; exact dom_mem_omega (hc' n hn).1
      have hsub : ∀ {n}, n ∈ (omega : V) →
          app (subTwr μ x (lam omega fun n => dom (app c n))) n = app μ (app c n) := fun hn => by
        rw [app_subTwr hn, hi hn, ← hcx hn]
      refine hBw x _ hx hxW hi' (isMeasTower_of_succ fun n hn => ?_) ⟨f, hf.isFn, fun n hn => ?_⟩
      · have hs := succ_mem_omega hn
        rw [hsub hn, hsub hs]
        exact ⟨h.app_mem (hc' n hn).1, (hc' n hn).2.2.1, (hst hn hs (subset_succ_self n)).2⟩
      · rw [hi hn, ← hcx hn]
        exact (hself (hc' n hn).1 (hc' n hn).2.2.1 (hc' n hn).2.2.2 (dom_rst_branch hf hn)).2
    · intro hxW
      obtain ⟨hx, i, hi, hTw, hCC⟩ := mem_whomS.1 hxW
      have hsF : ∀ {n}, n ∈ (omega : V) → rst x (app i n) ∈ FinSeq Y := fun hn =>
        hx.rst_mem_FinSeq (hi.app_mem hn)
      have hdim : ∀ {n}, n ∈ (omega : V) → IsDim Z (app μ (rst x (app i n))) n := fun hn => by
        have h1 := hTw.isDim hn
        rwa [app_subTwr hn] at h1
      obtain ⟨f, hf, h1⟩ := hTw.ctblComplete_iff.1 hCC
        (lam omega fun n => sect Z T (rst (rst x (app i n)) n)) fun n hn => by
          rw [app_lam hn, app_subTwr hn]; exact hlarge (hsF hn) (hdim hn)
      refine ⟨hx, f, hf, fun n hn => ?_⟩
      have h2 := h1 n hn
      have h3 := hdimd (hsF hn) (hdim hn)
      rw [dom_rst_branch hx (hi.app_mem hn)] at h3
      rwa [app_lam hn, rst_rst h3] at h2
  · obtain ⟨n, -, hn⟩ := h.dim s hs
    exact ⟨n, hn.1, hlarge hs hn⟩

end Tree

end DerivedModel
