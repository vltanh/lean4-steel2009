module

public import DerivedModel.Section3.ClosureHom

/-!
# The illfounded towers in `Y^ω`

The proof of Remark 3.2 of J. R. Steel, *The derived model theorem*: for a set `Y ⊆ meas_γ(Z)` with
`|Y| < δ < γ`, `δ` a Woodin cardinal, the set of the illfounded towers in `Y^ω` is `κ`-homogeneous
for all `κ < δ`.

* `IsLstTwr Z s d`: the number `d` is `0`, or `s ↾ (d + 1)` is a tower on `Z`. `lstM Z s d`: the
  measure `s(d)`, or the principal measure at `∅` for `d = 0`.
* `IsSlow.mem_homS_of_projects`: a point of `X^ω` belongs to the set of a slow system, if one
  measure projects to all measures along the point.
* `isHomK_not_illfounded`: the complement of the set of the illfounded towers in `Y^ω` is
  `γ`-homogeneous.
* `isHomK_illfounded`: Remark 3.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {Z d e m r s : V}

/-- The number `d` is `0`, or `d < dom s` and `s ↾ (d + 1)` is a tower of measures on `Z`. -/
def IsLstTwr (Z s d : V) : Prop := d = ∅ ∨ (d ∈ dom s ∧ IsMeasTower Z (succ d) s)

@[defn] protected theorem DP.isLstTwr {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsLstTwr (f c) (g c) (h c) := by
  unfold DerivedModel.IsLstTwr; prove_def

/-- The measure `s(d)`, or the principal measure at `∅` for `d = 0`. If `s ↾ (d + 1)` is a tower, it
is `s(d)` in both cases. -/
noncomputable def lstM (Z s d : V) : V := by
  classical exact if d = ∅ then prin (FinSeq Z) ∅ else app s d

theorem lstM_empty : lstM Z s ∅ = prin (FinSeq Z) ∅ := ite_eq_left rfl

theorem lstM_of_ne (h : d ≠ ∅) : lstM Z s d = app s d := ite_eq_right h

/-- The measures of a tower. -/
theorem lstM_of_isMeasTower (h : IsMeasTower Z (succ d) s) (hd : d ∈ (omega : V)) :
    lstM Z s e = app s e := by
  by_cases h0 : e = ∅
  · rw [h0, lstM_empty, h.zero (empty_mem_succ hd)]
  · exact lstM_of_ne h0

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V] {δ γ κ X Y Z D d e l m r s t x ν : V}

/-- If `d` is `0` or `s ↾ (d + 1)` is a tower, then the measure `lstM Z s d` is countably additive,
has the dimension `d` and projects to the measures `lstM Z s e` for `e ≤ d`. -/
theorem IsLstTwr.spec (h : IsLstTwr Z s d) (hd : d ∈ (omega : V)) :
    IsMeasOn₁ (FinSeq Z) (lstM Z s d) ∧ IsDim Z (lstM Z s d) d ∧
      ∀ e, e ∈ (omega : V) → e ⊆ d → Projects Z (lstM Z s d) (lstM Z s e) := by
  rcases h with rfl | ⟨-, h⟩
  · have h1 : IsMeasOn₁ (FinSeq Z) (prin (FinSeq Z) ∅) := isMeasOn₁_prin (empty_mem_FinSeq Z)
    have h2 : IsDim Z (prin (FinSeq Z) ∅) ∅ := (isDim_zero_iff h1.ult).2 rfl
    rw [lstM_empty]
    refine ⟨h1, h2, fun e _ he => ?_⟩
    rw [Subset.antisymm he fun z hz => absurd hz (notMem_empty z), lstM_empty]
    exact .refl h1.ult h2
  · have h1 : d ∈ succ d := mem_succ.2 (.inr rfl)
    rw [lstM_of_isMeasTower h hd]
    obtain ⟨h2, h3, h4⟩ := h.2 d h1
    refine ⟨h2, h3, fun e he hed => ?_⟩
    rw [lstM_of_isMeasTower h hd]
    exact h4 e hed he

/-- Restrictions. -/
theorem isLstTwr_rst_iff (hr : IsFn r (dom r)) (hm : m ∈ (omega : V)) (hmr : m ⊆ dom r) :
    IsLstTwr Z (rst r m) d ↔ d = ∅ ∨ (d ∈ m ∧ IsMeasTower Z (succ d) r) := by
  have hdm : dom (rst r m) = m := by
    rw [dom_rst_inter]
    exact SetModel.ext fun i => by rw [mem_inter]; exact ⟨fun h => h.2, fun h => ⟨hmr i h, h⟩⟩
  rw [IsLstTwr, hdm]
  refine or_congr_right (and_congr_right fun hd => ?_)
  have h1 : ∀ i, i ∈ succ d → app (rst r m) i = app r i := fun i hi =>
    hr.app_rst hmr (succ_subset_of_mem hm hd i hi)
  have h2 := isOrd_of_mem_omega (succ_mem_omega (mem_omega_of_mem hm hd))
  exact ⟨fun h => h.congr_lt h2 fun i hi => (h1 i hi).symm, fun h => h.congr_lt h2 h1⟩

theorem lstM_rst (hr : IsFn r (dom r)) (hmr : m ⊆ dom r) (hd : d = ∅ ∨ d ∈ m) :
    lstM Z (rst r m) d = lstM Z r d := by
  by_cases h0 : d = ∅
  · rw [h0, lstM_empty, lstM_empty]
  · rw [lstM_of_ne h0, lstM_of_ne h0, hr.app_rst hmr (hd.resolve_left h0)]

/-- A point of `X^ω` belongs to the set of a slow system, if one countably additive measure projects
to all measures along the point: almost every `u` for this measure gives a thread. -/
theorem IsSlow.mem_homS_of_projects (h : IsSlow κ X Z l D) (hx : IsFunc x omega X)
    (hν : IsMeasOn₁ (FinSeq Z) ν)
    (hp : ∀ n, n ∈ (omega : V) → Projects Z ν (app l (rst x n))) :
    x ∈ homS X (slowSys X Z l D) := by
  have hs : ∀ {n}, n ∈ (omega : V) → rst x n ∈ FinSeq X := fun hn => hx.rst_mem_FinSeq hn
  refine (h.isHomog.mem_homS_iff hx).2 fun A hA => ?_
  have h1 : sep (FinSeq Z) (fun u => ∀ n, n ∈ (omega : V) →
      slowS D (rst x n) (rst u (app D (rst x n))) ∈ app A n) ∈ ν :=
    hν.ae_ball (LeC.refl _)
      (P := fun n u => slowS D (rst x n) (rst u (app D (rst x n))) ∈ app A n) fun n hn => by
    have h2 := (h.ae_iff (hs hn)).1 ((mem_iff_ae
      ((h.isHomog.app_mem (hs hn)).ult.sub _ (hA n hn))).1 (hA n hn))
    exact ((hp n hn).ae_iff hν.ult (h.meas₁ _ (hs hn)).ult (h.dim _ (hs hn))).1 h2
  obtain ⟨u, hu, h2⟩ := ae_exists hν.ult h1
  refine ⟨lam omega fun i => rst u (app D (rst x (succ i))), (isFn_lam _).isFunc fun i hi => ?_,
    fun n hn => ?_⟩
  · rw [app_lam hi]
    exact rst_mem_FinSeq_of_mem_omega hu (h.mem_omega (hs (succ_mem_omega hi)))
  · have h3 := h2 n hn
    rw [rst_lam (by prove_def) (mem_omega_subset hn)]
    convert h3 using 1
    rw [slowS, dom_rst_branch hx hn]
    refine lam_congr fun i hi => ?_
    have h4 := succ_subset_of_mem hn hi
    have h5 := h.mono (hs hn) (succ_mem_omega (mem_omega_of_mem hn hi))
    rw [rst_rst h4] at h5 ⊢
    rw [rst_rst h5]

/-- **The set of the towers that are not illfounded, together with the sequences that are not
towers, is homogeneous.** Let `Y ⊆ meas_κ(Z)`. For `s ∈ Y^{<ω}` let `d` be the greatest number such
that `d = 0` or `s ↾ (d + 1)` is a tower. The measure at `s` is `s(d)`, transferred to the length
`dom s`, or a principal measure if `d = 0`. If `t` is a tower, the measures along `t` give a
countably complete tower if and only if `t` is countably complete. If `t` is not a tower, the
numbers `d` are bounded, so one measure projects to all measures along `t`. -/
theorem isHomK_not_illfounded (hY : Y ⊆ meas κ Z) : IsHomK κ Y (funcs omega Y \
    sep (funcs omega Y) fun t => IsMeasTower Z omega t ∧ ¬ CtblComplete t) := by
  obtain ⟨D, -, hD⟩ := exists_fn (R := fun s d => d ∈ (omega : V) ∧ d ⊆ dom s ∧ IsLstTwr Z s d ∧
    ∀ m, m ∈ (omega : V) → m ⊆ dom s → IsLstTwr Z s m → m ⊆ d) (FinSeq Y) fun s hs =>
      exists_greatest (P := fun d => IsLstTwr Z s d) (dom_mem_omega hs) (.inl rfl)
  obtain ⟨l, -, hl'⟩ := exists_fn (R := fun s ν => (app D s = ∅ → ν = prin (FinSeq Z) ∅) ∧
    (app D s ≠ ∅ → ν = app s (app D s))) (FinSeq Y) fun s _ =>
      ⟨lstM Z s (app D s), fun h => by rw [h, lstM_empty], fun h => lstM_of_ne h⟩
  have hl : ∀ {s}, s ∈ FinSeq Y → app l s = lstM Z s (app D s) := fun {s} hs => by
    by_cases h : app D s = ∅
    · rw [(hl' s hs).1 h, h, lstM_empty]
    · rw [(hl' s hs).2 h, lstM_of_ne h]
  -- the number and the measure at `r ↾ m`, in terms of `r`
  have hr : ∀ {r m}, IsFn r (dom r) → m ∈ (omega : V) → m ⊆ dom r → rst r m ∈ FinSeq Y →
      IsLstTwr Z r (app D (rst r m)) ∧ app l (rst r m) = lstM Z r (app D (rst r m)) :=
    fun {r m} h1 hm hmr hs => by
      have h2 := (isLstTwr_rst_iff h1 hm hmr).1 (hD _ hs).2.2.1
      exact ⟨h2.imp_right fun h => ⟨hmr _ h.1, h.2⟩,
        by rw [hl hs, lstM_rst h1 hmr (h2.imp_right And.left)]⟩
  have hS : IsSlow κ Y Z l D := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s m hs hm => ?_⟩
    · rw [hl hs]; exact ((hD s hs).2.2.1.spec (hD s hs).1).1
    · by_cases h : app D s = ∅
      · rw [(hl' s hs).1 h]; exact isMeasOn_prin (empty_mem_FinSeq Z) κ
      · rw [(hl' s hs).2 h]
        exact mem_meas.1 (hY _ ((isFunc_of_mem_FinSeq hs).app_mem
          ((hD s hs).2.2.1.resolve_left h).1))
    · rw [hl hs]; exact ((hD s hs).2.2.1.spec (hD s hs).1).2.1
    · obtain ⟨h1, -, h2, h3⟩ := hD s hs
      rw [hl hs]
      rcases rst_cases hs hm with h4 | ⟨-, h4⟩
      · have hs' := rst_mem_FinSeq_of_mem_omega hs hm
        obtain ⟨h5, h6⟩ := hr (isFunc_of_mem_FinSeq hs).isFn hm h4 hs'
        obtain ⟨h7, h8, -⟩ := hD _ hs'
        rw [h6]
        exact (h2.spec h1).2.2 _ h7 (h3 _ h7
          (Subset.trans h8 (dom_subset rst_subset)) h5)
      · rw [h4, hl hs]; exact (h2.spec h1).2.2 _ h1 (Subset.refl _)
  refine ⟨_, _, hS.isHomog, SetModel.ext fun t => ?_⟩
  by_cases ht : IsFunc t omega Y
  swap
  · exact ⟨fun h => (ht (mem_funcs.1 (mem_sdiff.1 h).1)).elim, fun h => (ht (mem_homS.1 h).1).elim⟩
  have hdt : dom t = omega := ht.dom_eq
  have hs : ∀ {n}, n ∈ (omega : V) → rst t n ∈ FinSeq Y := fun hn => ht.rst_mem_FinSeq hn
  have hrt : ∀ {n}, n ∈ (omega : V) → IsLstTwr Z t (app D (rst t n)) ∧
      app l (rst t n) = lstM Z t (app D (rst t n)) := fun hn =>
    hr (hdt.symm ▸ ht.isFn) hn (hdt.symm ▸ mem_omega_subset hn) (hs hn)
  rw [mem_sdiff, mem_sep, and_iff_right (mem_funcs.2 ht), and_iff_right (mem_funcs.2 ht)]
  by_cases hT : IsMeasTower Z omega t
  · have hT' : ∀ {m}, m ∈ (omega : V) → IsMeasTower Z (succ m) t := fun hm =>
      ⟨mem_omega_subset (succ_mem_omega hm), fun k hk =>
        hT.2 k (mem_omega_of_mem (succ_mem_omega hm) hk)⟩
    rw [hS.mem_homS_iff ht hT (fun n hn => ?_) fun m hm => ⟨succ m, succ_mem_omega hm, ?_⟩]
    · tauto
    · rw [(hrt hn).2, lstM_of_isMeasTower (hT' (hD _ (hs hn)).1) (hD _ (hs hn)).1]
    · have h1 := succ_mem_omega hm
      refine (hD _ (hs h1)).2.2.2 m hm ?_ ((isLstTwr_rst_iff (hdt.symm ▸ ht.isFn) h1
        (hdt.symm ▸ mem_omega_subset h1)).2 (.inr ⟨mem_succ.2 (.inr rfl), hT' hm⟩))
      rw [dom_rst_branch ht h1]; exact subset_succ_self m
  · refine iff_of_true (fun h => hT h.1) ?_
    obtain ⟨N, hN, h1⟩ : ∃ N, N ∈ (omega : V) ∧ ∀ n, n ∈ (omega : V) → app D (rst t n) ⊆ N := by
      by_contra h1
      push Not at h1
      refine hT ⟨Subset.refl _, fun n hn => ?_⟩
      obtain ⟨m, hm, h2⟩ := h1 n hn
      have hd := (hD _ (hs hm)).1
      rcases (hrt hm).1 with h3 | ⟨-, h3⟩
      · exact absurd (fun z hz => absurd (h3 ▸ hz) (notMem_empty z)) h2
      · refine h3.2 n (mem_succ.2 (.inl ?_))
        exact ((isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hd)).resolve_right h2
    obtain ⟨d, hd, -, ⟨n₀, hn₀, rfl⟩, h2⟩ := exists_greatest
      (P := fun d => ∃ n, n ∈ (omega : V) ∧ app D (rst t n) = d) hN
      ⟨∅, empty_mem_omega, Subset.antisymm (by
        have h2 := (hD _ (hs empty_mem_omega)).2.1
        rwa [dom_rst_branch ht empty_mem_omega] at h2) fun z hz => absurd hz (notMem_empty z)⟩
    refine hS.mem_homS_of_projects ht (hS.meas₁ _ (hs hn₀)) fun n hn => ?_
    rw [(hrt hn₀).2, (hrt hn).2]
    exact ((hrt hn₀).1.spec hd).2.2 _ (hD _ (hs hn)).1
      (h2 _ (hD _ (hs hn)).1 (h1 n hn) ⟨n, hn, rfl⟩)

/-- The proof of Remark 3.2 (`remark3_2`): the complement of the set of the illfounded towers is
`γ`-homogeneous, hence `δ⁺`-weakly homogeneous, and Theorem 3.1 applies to it. -/
theorem isHomK_illfounded (hδ : IsWoodin δ) (hγ : IsCard γ) (h : δ ∈ γ) (hY : Y ⊆ meas γ Z)
    (hY' : SizeLt Y δ) (hκ : κ ∈ δ) :
    IsHomK κ Y (sep (funcs omega Y) fun t => IsMeasTower Z omega t ∧ ¬ CtblComplete t) := by
  obtain ⟨δ', hδ'⟩ := exists_isPlus hδ.isCard.1 (hδ.isCard.1.1 _ hδ.1.2.1)
  have hγ' : δ' ⊆ γ := (hγ.1.mem_or_subset hδ'.1.1).resolve_left fun h1 =>
    hγ.2 δ h (hδ'.2.2 γ h1)
  have h1 := ((isHomK_not_illfounded hY).mono hγ').isWHomK.isHomK_compl hδ hδ' hY' hκ
  rwa [sdiff_sdiff_of_subset fun t ht => ((mem_sep).1 ht).1] at h1

end DerivedModel
