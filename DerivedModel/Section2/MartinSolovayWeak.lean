module

public import DerivedModel.Section2.MartinSolovayTrees
public import DerivedModel.Section2.WeakHomogeneityTree

/-!
# The projection of the Martin-Solovay tree of a weak homogeneity system

The combinatorial part of Lemma 2.19 of J. R. Steel, *The derived model theorem*, in one model of
ZFC: if `μ` is a weak homogeneity system over `Y` with support `Z`, and the ordinal `θ` does not
inject into `Z`, then the projection of `ms(μ, θ)` is `Y^ω \ W_μ`.

## Main statements

* `IsWHomog.projM_wmsTree`: the projection of `ms(μ, θ)` is `Y^ω \ W_μ`.
* `IsWHomog.projM_wmsTree_of_large`: the same for an ordinal `θ` that does not inject into a set `S`
  that has measure one for all measures of the system. The set `S = Z^{<ω}` gives Lemma 2.19 for
  infinite `Z`, and the second coordinates of the elements of a tree `T` give
  `IsWHVia.projM_wmsTree`, which is the form for Theorem 2.20.
* `IsWHomog.notMem_projM_wmsTree`: one inclusion, for every `θ`.
* `IsWHomog.mem_projM_wmsTree_of_notMem`: the branch over a point outside of `W_μ`.
* `MS.mem_projM_wmsTree_of_fns`: functions `f_k` that descend along the projections between the
  measures `μ_{x ↾ k}` give a branch of `ms(μ, θ)` over `x`.
* `IsWHomog.exists_thin`, `IsWHomog.exists_thread`: the sets `C_k` of measure one without a common
  thread, and the thread that a descending sequence of the relation of the proof gives.
* `MS.exists_konig`, `IsWHomog.mem_whomS_of_fin`: König's lemma, and `W_μ = Y^ω` for finite `Z`.
* `IsWHomog.rst_inj_branch`, `IsWHomog.isMeasOn₁_rst`, `IsWHomog.subset_of_projects`,
  `IsWHomog.dim_mem_dim`, `IsWHomog.isDim_zero`, `IsWHomog.omega_leC_of_large`,
  `MS.exists_rst_rst`: the measures `μ_{x ↾ k}` along a point `x`.

Finite supports `Z` are a case of their own. A set of measure one for all measures `μ_{x ↾ k}` is
infinite, and it is countable for finite `Z`. A countable ordinal `θ` injects into it, although `θ`
does not inject into `Z`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

open MS

universe u

/-! ### The measures along a point -/

section Along

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z T μ θ x i j k m n d : V}

/-- The restrictions of `x ↾ k` are restrictions of `x`. -/
theorem MS.exists_rst_rst (hx : IsFunc x omega Y) (hk : k ∈ (omega : V)) (hj : j ∈ (omega : V)) :
    ∃ i, i ∈ (omega : V) ∧ i ⊆ k ∧ rst (rst x k) j = rst x i := by
  rcases omega_total hj hk with h | h
  · exact ⟨j, hj, h, rst_rst h⟩
  · refine ⟨k, hk, Subset.refl k, rst_eq_self_of_subset (hx.rst_mem_FinSeq hk) ?_⟩
    rwa [dom_rst_branch hx hk]

theorem IsWHomog.rst_inj_branch (h : IsWHomog κ Y Z μ) (hx : IsFunc x omega Y)
    (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (he : app μ (rst x i) = app μ (rst x j)) :
    i = j := by
  rw [← dom_rst_branch hx hi, h.inj.2 _ _ (hx.rst_mem_FinSeq hi) (hx.rst_mem_FinSeq hj) he,
    dom_rst_branch hx hj]

theorem IsWHomog.isMeasOn₁_rst (h : IsWHomog κ Y Z μ) (hx : IsFunc x omega Y)
    (hk : k ∈ (omega : V)) : IsMeasOn₁ (FinSeq Z) (app μ (rst x k)) :=
  h.app_mem (hx.rst_mem_FinSeq hk)

/-- If `μ_{x ↾ k}` projects to `μ_{x ↾ j}`, then `j ≤ k`. -/
theorem IsWHomog.subset_of_projects (h : IsWHomog κ Y Z μ) (hx : IsFunc x omega Y)
    (hk : k ∈ (omega : V)) (hj : j ∈ (omega : V))
    (hp : Projects Z (app μ (rst x k)) (app μ (rst x j))) : j ⊆ k := by
  obtain ⟨i, hi, h1⟩ := h.proj _ _ (hx.rst_mem_FinSeq hk)
    (mem_meas₁.2 (h.isMeasOn₁_rst hx hj)) hp
  obtain ⟨l, hl, hlk, h2⟩ := exists_rst_rst hx hk hi
  rw [h2] at h1
  exact h.rst_inj_branch hx hl hj h1 ▸ hlk

/-- If `μ_{x ↾ k}` projects to `μ_{x ↾ j}` for `j < k`, then the dimension increases. -/
theorem IsWHomog.dim_mem_dim (h : IsWHomog κ Y Z μ) (hx : IsFunc x omega Y)
    (hk : k ∈ (omega : V)) (hjk : j ∈ k) (hp : Projects Z (app μ (rst x k)) (app μ (rst x j)))
    (hm : IsDim Z (app μ (rst x j)) m) (hn : IsDim Z (app μ (rst x k)) n) : m ∈ n := by
  have hj := mem_omega_of_mem hk hjk
  have h1 := h.isMeasOn₁_rst hx hk
  have h2 := h.isMeasOn₁_rst hx hj
  refine (isOrd_of_mem_omega hm.1).mem_of_subset (isOrd_of_mem_omega hn.1)
    (hp.dim_subset h1.ult h2.ult hn hm) fun e => ?_
  subst e
  exact mem_irrefl k (h.rst_inj_branch hx hj hk (hp.eq_of_dim_eq h1.ult h2.ult hn hm) ▸ hjk)

/-- The projection of the tree `ms(μ, θ)` of a weak homogeneity system is disjoint from `W_μ`, for
every ordinal `θ`: a branch is a descending sequence of ordinals along each tower. -/
theorem IsWHomog.notMem_projM_wmsTree (h : IsWHomog κ Y Z μ) (hx : x ∈ whomS Y Z μ) :
    x ∉ projM (wmsTree Y Z μ θ) Y (msB Y Z μ θ) := fun h1 => by
  obtain ⟨hxf, i, hi, ht, hc⟩ := mem_whomS.1 hx
  obtain ⟨-, a, -, -, ha⟩ := mem_projM_wmsTree.1 h1
  refine ht.not_isDescT (a := lam omega fun n => app a (app i n)) hc ⟨isFn_lam _, fun n hn => ?_⟩
  have hn' := succ_mem_omega hn
  have hp := ht.projects hn' (subset_succ n) hn
  have hd := ht.isDim hn
  have hd' := ht.isDim hn'
  rw [app_subTwr hn, app_subTwr hn'] at *
  rw [app_lam hn, app_lam hn']
  have hin := hi.app_mem hn
  have hin' := hi.app_mem hn'
  refine ha _ _ ((isOrd_of_mem_omega hin).mem_of_subset (isOrd_of_mem_omega hin')
    (h.subset_of_projects hxf hin' hin hp) fun e => ?_) hin' hp
  rw [e] at hd
  have h2 := hd.unique (h.isMeasOn₁_rst hxf hin').ult hd'
  have h3 : n ∈ succ n := mem_succ.2 (.inr rfl)
  rw [← h2] at h3; exact mem_irrefl n h3

/-- **Branches from functions.** Let `f_k : Z^{<ω} → θ` be functions such that
`f_k(u) < f_m(u ↾ d)` for almost all `u` with respect to `μ_{x ↾ k}`, whenever `m < k` and
`μ_{x ↾ k}` projects to `μ_{x ↾ m}`, of dimension `d`. Then the ordinals `[f_k]` form a branch of
`ms(μ, θ)` over `x`. -/
theorem MS.mem_projM_wmsTree_of_fns (hμ : ∀ s, s ∈ FinSeq Y → IsMeasOn₁ (FinSeq Z) (app μ s))
    (h0 : IsDim Z (app μ ∅) ∅) (hθ : IsOrd θ) (hx : IsFunc x omega Y) {f : V}
    (hf : ∀ k, k ∈ (omega : V) → IsFunc (app f k) (FinSeq Z) θ)
    (hd : ∀ m k d, m ∈ k → k ∈ (omega : V) → Projects Z (app μ (rst x k)) (app μ (rst x m)) →
      IsDim Z (app μ (rst x m)) d →
        sep (FinSeq Z) (fun u => app (app f k) u ∈ app (app f m) (rst u d)) ∈ app μ (rst x k)) :
    x ∈ projM (wmsTree Y Z μ θ) Y (msB Y Z μ θ) := by
  have hμx : ∀ k, k ∈ (omega : V) → IsMeasOn₁ (FinSeq Z) (app μ (rst x k)) := fun k hk =>
    hμ _ (hx.rst_mem_FinSeq hk)
  have ha : ∀ {k}, k ∈ (omega : V) →
      app (lam omega fun k => uord (FinSeq Z) (app μ (rst x k)) θ (app f k)) k =
        uord (FinSeq Z) (app μ (rst x k)) θ (app f k) := fun hk => app_lam hk
  refine mem_projM_wmsTree.2 ⟨hx, lam omega fun k => uord (FinSeq Z) (app μ (rst x k)) θ (app f k),
    (isFn_lam _).isFunc fun k hk => ?_, ?_, fun m k hm hk hp => ?_⟩
  · rw [ha hk]
    refine mem_msB.2 (.inr ⟨_, hx.rst_mem_FinSeq hk, ?_⟩)
    rw [uord_mem_iff (hμx k hk) hθ hθ.succ (hf k hk) (isFunc_const (mem_succ.2 (.inr rfl)))]
    exact ae_of_forall (hμx k hk).ult fun u hu => by rw [app_lam hu]; exact (hf k hk).app_mem hu
  · have h1 := hf _ empty_mem_omega
    rw [ha empty_mem_omega, rst_empty, (isDim_zero_iff (hμ _ (empty_mem_FinSeq Y)).ult).1 h0,
      uord_prin (empty_mem_FinSeq Z) hθ h1]
    exact h1.app_mem (empty_mem_FinSeq Z)
  · have hm' := mem_omega_of_mem hk hm
    obtain ⟨d, -, -, -, hdm, -⟩ := id hp
    rw [ha hk, ha hm', uord_mem_piMap_iff (hμx k hk) (hμx m hm') hp hdm hθ hθ (hf m hm') (hf k hk)]
    exact hd m k d hm hk hp hdm

theorem IsWHomog.isDim_zero (h : IsWHomog κ Y Z μ) : IsDim Z (app μ ∅) ∅ := by
  obtain ⟨n, hn, h1⟩ := h.dim ∅ (empty_mem_FinSeq Y)
  have h2 : dom (∅ : V) = ∅ := (mem_pw.1 (mem_pw_zero (Z := Y).2 rfl)).2
  rw [h2] at hn
  rwa [eq_empty_iff.2 fun z hz => notMem_empty z (hn z hz)] at h1

end Along


/-! ### The branch over a point outside of `W_μ` -/

section Branch

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z T μ θ x i j k m n d : V}

theorem MS.omega_subset_total (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) : m ⊆ n ∨ n ⊆ m := by
  rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn) with h | h
  · exact .inl (subset_of_mem_omega hn h)
  · exact .inr h

/-- A definable family of subsets of `J`, as a function on `I`. -/
theorem MS.exists_fam {I J : V} {Q : V → V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    ∃ C, IsFn C I ∧ ∀ k, k ∈ I → app C k = sep J (Q k) ∧
      ∀ u, u ∈ app C k ↔ u ∈ J ∧ Q k u := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  refine ⟨lam I fun k => sep J (Q k), isFn_lam _, fun k hk => ⟨app_lam hk, fun u => ?_⟩⟩
  rw [app_lam hk]; exact mem_sep

/-- **Sets without a common thread.** If `x` is not in `W_μ`, then there are sets `C_k` of measure
one for `μ_{x ↾ k}` such that no `y ∈ Z^ω` follows them along a tower: for each tower
`⟨μ_{x ↾ t(n)} : n < ω⟩` there is `m` such that `y ↾ m` is not a restriction of an element of
`C_{t(n)}` for any `n ≥ m`. -/
theorem IsWHomog.exists_thin (h : IsWHomog κ Y Z μ) (hx : IsFunc x omega Y)
    (hxW : x ∉ whomS Y Z μ) : ∃ C, (∀ k, k ∈ (omega : V) → app C k ∈ app μ (rst x k)) ∧
      ∀ t y, IsFunc t omega omega → IsMeasTower Z omega (subTwr μ x t) → IsFunc y omega Z →
        ¬ ∀ m, m ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ m ⊆ n ∧
          ∃ u, u ∈ app C (app t n) ∧ rst u m = rst y m := by
  obtain ⟨A, -, hA⟩ := exists_fn (R := fun t B => IsMeasTower Z omega (subTwr μ x t) →
      (∀ n, n ∈ (omega : V) → app B n ∈ app μ (rst x (app t n))) ∧
        ∀ f, IsFunc f omega Z → ¬ ∀ n, n ∈ (omega : V) → rst f n ∈ app B n)
      (funcs omega omega) fun t ht => by
    by_cases h1 : IsMeasTower Z omega (subTwr μ x t)
    · have h2 : ¬ CtblComplete (subTwr μ x t) := fun h2 =>
        hxW (mem_whomS.2 ⟨hx, t, mem_funcs.1 ht, h1, h2⟩)
      rw [h1.ctblComplete_iff] at h2
      push Not at h2
      obtain ⟨B, hB, h3⟩ := h2
      refine ⟨B, fun _ => ⟨fun n hn => ?_, fun f hf h4 => ?_⟩⟩
      · have h4 := hB n hn; rwa [app_subTwr hn] at h4
      · obtain ⟨n, hn, h5⟩ := h3 f hf; exact h5 (h4 n hn)
    · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  obtain ⟨C, -, hC⟩ := exists_fam (I := omega) (J := FinSeq Z) (Q := fun k u =>
    ∀ t, t ∈ Rl V → (IsMeasTower Z omega (subTwr μ x t) → ∀ n, n ∈ (omega : V) →
      app t n = k → ∀ m, m ∈ succ n → rst u m ∈ app (app A t) m))
  refine ⟨C, fun k hk => ?_, fun t y ht h1 hy h2 => ?_⟩
  · rw [(hC k hk).1]
    have hμk := h.isMeasOn₁_rst hx hk
    refine hμk.ae_ball_Rl (P := fun t u => IsMeasTower Z omega (subTwr μ x t) →
      ∀ n, n ∈ (omega : V) → app t n = k → ∀ m, m ∈ succ n → rst u m ∈ app (app A t) m)
      fun t ht => ?_
    replace ht := mem_Rl.1 ht
    by_cases h1 : IsMeasTower Z omega (subTwr μ x t)
    swap
    · exact ae_of_forall hμk.ult fun u _ h2 => (h1 h2).elim
    have h2 := (hA t (mem_funcs.2 ht) h1).1
    refine ae_mono (P := fun u => ∀ n, n ∈ (omega : V) → app t n = k →
      ∀ m, m ∈ succ n → rst u m ∈ app (app A t) m) hμk.ult ?_ fun u _ h3 _ => h3
    refine hμk.ae_ball (LeC.refl _) (P := fun n u => app t n = k →
      ∀ m, m ∈ succ n → rst u m ∈ app (app A t) m) fun n hn => ?_
    by_cases h3 : app t n = k
    swap
    · exact ae_of_forall hμk.ult fun u _ h4 => (h3 h4).elim
    refine ae_mono (P := fun u => ∀ m, m ∈ succ n → rst u m ∈ app (app A t) m) hμk.ult ?_
      fun u _ h4 _ => h4
    refine hμk.ae_ball (leC_of_subset fun m hm => mem_omega_of_mem (succ_mem_omega hn) hm)
      (P := fun m u => rst u m ∈ app (app A t) m) fun m hm => ?_
    have hm' := mem_omega_of_mem (succ_mem_omega hn) hm
    have hmn : m ⊆ n := by
      rcases mem_succ.1 hm with h4 | rfl
      · exact subset_of_mem_omega hn h4
      · exact Subset.refl _
    have h4 := h1.projects hn hmn hm'
    have h5 := h1.isDim hm'
    rw [app_subTwr hn, app_subTwr hm', h3] at h4
    rw [app_subTwr hm'] at h5
    have h6 := h.isMeasOn₁_rst hx (ht.app_mem hm')
    exact (h4.mem_iff hμk.ult h6.ult h5 (h6.ult.sub _ (h2 m hm'))).1 (h2 m hm')
  · refine (hA t (mem_funcs.2 ht) h1).2 y hy fun m hm => ?_
    obtain ⟨n, hn, hmn, u, hu, h3⟩ := h2 m hm
    rw [← h3]
    refine (((hC _ (ht.app_mem hn)).2 u).1 hu).2 t (mem_Rl.2 ht) h1 n hn rfl m (mem_succ.2 ?_)
    rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn) with h4 | h4
    · exact .inl h4
    · exact .inr (Subset.antisymm hmn h4)

/-- **A descending sequence gives a tower with a thread.** Let `k_0 < k_1 < ...` be such that
`μ_{x ↾ k_{n+1}}` projects to `μ_{x ↾ k_n}`, and let `u_n ∈ C_{k_n}` be a chain of finite sequences
of the dimensions of these measures. The union `y` of the `u_n` follows the sets `C_k` along the
tower of the projections of the measures `μ_{x ↾ k_n}`. -/
theorem IsWHomog.exists_thread (h : IsWHomog κ Y Z μ) (hx : IsFunc x omega Y) {C K U : V}
    (hK : ∀ n, n ∈ (omega : V) → app K n ∈ (omega : V))
    (hU : ∀ n, n ∈ (omega : V) → app U n ∈ app C (app K n) ∧ app U n ∈ FinSeq Z ∧
      IsDim Z (app μ (rst x (app K n))) (dom (app U n)))
    (hs : ∀ n, n ∈ (omega : V) → app K n ∈ app K (succ n) ∧
      Projects Z (app μ (rst x (app K (succ n)))) (app μ (rst x (app K n))) ∧
      app U n = rst (app U (succ n)) (dom (app U n))) :
    ∃ t y, IsFunc t omega omega ∧ IsMeasTower Z omega (subTwr μ x t) ∧ IsFunc y omega Z ∧
      ∀ m, m ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ m ⊆ n ∧
        ∃ u, u ∈ app C (app t n) ∧ rst u m = rst y m := by
  have hM : ∀ {n}, n ∈ (omega : V) → IsMeasOn₁ (FinSeq Z) (app μ (rst x (app K n))) := fun hn =>
    h.isMeasOn₁_rst hx (hK _ hn)
  -- the dimensions increase
  have hd : ∀ n, n ∈ (omega : V) → n ⊆ dom (app U n) := fun n hn =>
    omega_induction (P := fun n => n ⊆ dom (app U n)) (by prove_def) (fun z hz =>
      (notMem_empty z hz).elim) (fun n hn ih => fun z hz => by
        have h1 := h.dim_mem_dim hx (hK _ (succ_mem_omega hn)) (hs n hn).1 (hs n hn).2.1
          (hU n hn).2.2 (hU _ (succ_mem_omega hn)).2.2
        have h2 := subset_of_mem_omega (hU _ (succ_mem_omega hn)).2.2.1 h1
        rcases mem_succ.1 hz with h3 | rfl
        · exact h2 z (ih z h3)
        · rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega (hU _ hn).2.2.1) with
            h4 | h4
          · exact h2 _ h4
          · rwa [← Subset.antisymm ih h4] at h1) hn
  -- the later members of the sequence project to the earlier ones
  have hp : ∀ n, n ∈ (omega : V) → ∀ m, m ⊆ n → m ∈ (omega : V) →
      Projects Z (app μ (rst x (app K n))) (app μ (rst x (app K m))) ∧
        app U m = rst (app U n) (dom (app U m)) ∧ dom (app U m) ⊆ dom (app U n) := fun n hn =>
    omega_induction (P := fun n => ∀ m, m ⊆ n → m ∈ (omega : V) →
      Projects Z (app μ (rst x (app K n))) (app μ (rst x (app K m))) ∧
        app U m = rst (app U n) (dom (app U m)) ∧ dom (app U m) ⊆ dom (app U n)) (by prove_def)
      (fun m hm hm' => by
        obtain rfl : m = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (hm z hz)
        exact ⟨.refl (hM hm').ult (hU _ hm').2.2,
          (rst_eq_self_of_subset (hU _ hm').2.1 (Subset.refl _)).symm, Subset.refl _⟩)
      (fun n hn ih m hm hm' => by
        have hn' := succ_mem_omega hn
        rcases (isOrd_of_mem_omega hm').mem_or_subset (isOrd_of_mem_omega hn') with h1 | h1
        · have h2 : m ⊆ n := by
            rcases mem_succ.1 h1 with h2 | rfl
            · exact subset_of_mem_omega hn h2
            · exact Subset.refl _
          obtain ⟨h3, h4, h5⟩ := ih m h2 hm'
          obtain ⟨-, h6, h7⟩ := hs n hn
          have h8 := h6.dim_subset (hM hn').ult (hM hn).ult (hU _ hn').2.2 (hU _ hn).2.2
          refine ⟨h6.trans (hM hn').ult (hM hn).ult (hM hm').ult h3, ?_, fun z hz => h8 z (h5 z hz)⟩
          rw [h7, rst_rst h5] at h4; exact h4
        · obtain rfl := Subset.antisymm hm h1
          exact ⟨.refl (hM hm').ult (hU _ hm').2.2,
            (rst_eq_self_of_subset (hU _ hm').2.1 (Subset.refl _)).symm, Subset.refl _⟩) hn
  -- the union of the chain
  have hr : ∀ {m n}, m ∈ (omega : V) → n ∈ (omega : V) → m ⊆ dom (app U n) →
      rst (app U n) m = rst (app U m) m := fun {m n} hm hn hmn => by
    rcases omega_subset_total hm hn with h1 | h1
    · rw [(hp n hn m h1 hm).2.1, rst_rst (hd m hm)]
    · rw [(hp m hm n h1 hn).2.1, rst_rst hmn]
  obtain ⟨y, hy, hyr⟩ := exists_branch_of_chain (Z := Z) (c := lam omega fun n => rst (app U n) n)
    fun n hn => by
      have hn' := succ_mem_omega hn
      have h1 : n ⊆ dom (app U (succ n)) := fun z hz => hd _ hn' z (subset_succ n z hz)
      rw [app_lam hn, app_lam hn', rst_rst (subset_succ n), hr hn hn' h1]
      exact ⟨rst_mem_pw (mem_pw.2 ⟨(hU n hn).2.1, rfl⟩) hn (hd n hn), rfl⟩
  -- the tower of the projections
  obtain ⟨t, ht, ht'⟩ := exists_fn (R := fun m j => j ∈ (omega : V) ∧
      app μ (rst x j) = mprj Z m (app μ (rst x (app K m)))) omega fun m hm => by
    obtain ⟨i, hi, h1⟩ := h.proj _ _ (hx.rst_mem_FinSeq (hK m hm))
      (mem_meas₁.2 ((hM hm).mprj hm)) (projects_mprj (hM hm).ult (hU m hm).2.2 hm (hd m hm))
    obtain ⟨j, hj, -, h2⟩ := exists_rst_rst hx (hK m hm) hi
    exact ⟨j, hj, h2 ▸ h1⟩
  have htf : IsFunc t omega omega := ht.isFunc fun m hm => (ht' m hm).1
  have hMt : ∀ {m n}, m ∈ (omega : V) → n ∈ (omega : V) → m ⊆ dom (app U n) →
      app μ (rst x (app t m)) = mprj Z m (app μ (rst x (app K n))) := fun {m n} hm hn hmn => by
    rw [(ht' m hm).2]
    rcases omega_subset_total hm hn with h1 | h1
    · exact Projects.eq_mprj (hM hn).ult ((hM hm).mprj hm).ult ((hp n hn m h1 hm).1.trans
        (hM hn).ult (hM hm).ult ((hM hm).mprj hm).ult
        (projects_mprj (hM hm).ult (hU m hm).2.2 hm (hd m hm)))
        (isDim_mprj (hM hm).ult (hU m hm).2.2 hm (hd m hm))
    · exact (Projects.eq_mprj (hM hm).ult ((hM hn).mprj hm).ult ((hp m hm n h1 hn).1.trans
        (hM hm).ult (hM hn).ult ((hM hn).mprj hm).ult
        (projects_mprj (hM hn).ult (hU n hn).2.2 hm hmn))
        (isDim_mprj (hM hn).ult (hU n hn).2.2 hm hmn)).symm
  have hdt : ∀ {m}, m ∈ (omega : V) → IsDim Z (app μ (rst x (app t m))) m := fun {m} hm => by
    rw [(ht' m hm).2]; exact isDim_mprj (hM hm).ult (hU m hm).2.2 hm (hd m hm)
  have hMtm : ∀ {m}, m ∈ (omega : V) → IsMeasOn₁ (FinSeq Z) (app μ (rst x (app t m))) := fun hm =>
    h.isMeasOn₁_rst hx (htf.app_mem hm)
  refine ⟨t, y, htf, isMeasTower_of_succ fun n hn => ?_, hy, fun m hm => ?_⟩
  · have hn' := succ_mem_omega hn
    rw [app_subTwr hn, app_subTwr hn']
    have h1 : n ⊆ dom (app U (succ n)) := fun z hz => hd _ hn' z (subset_succ n z hz)
    refine ⟨hMtm hn, hdt hn, Projects.of_subset (hM hn').ult (hMtm hn').ult (hMtm hn).ult ?_ ?_
      (hdt hn') (hdt hn) (subset_succ n)⟩
    · rw [hMt hn' hn' (hd _ hn')]
      exact projects_mprj (hM hn').ult (hU _ hn').2.2 hn' (hd _ hn')
    · rw [hMt hn hn' h1]; exact projects_mprj (hM hn').ult (hU _ hn').2.2 hn h1
  · obtain ⟨h1, -, h2⟩ := hU m hm
    refine ⟨dom (app U m), h2.1, hd m hm, app U m, ?_, ?_⟩
    · have h3 := hMt h2.1 hm (Subset.refl _)
      rw [← Projects.eq_mprj (hM hm).ult (hM hm).ult (.refl (hM hm).ult h2) h2] at h3
      rwa [h.rst_inj_branch hx (htf.app_mem h2.1) (hK m hm) h3]
    · rw [hyr m hm, app_lam hm]

/-- A set `S` that has measure one for all measures `μ_{x ↾ k}` is infinite: these measures are
pairwise different, and on a finite or countable set they are principal. -/
theorem IsWHomog.omega_leC_of_large (h : IsWHomog κ Y Z μ) (hx : IsFunc x omega Y) {S : V}
    (hS : ∀ k, k ∈ (omega : V) → S ∈ app μ (rst x k)) : omega ≼ᶜ S := by
  refine (leC_total omega S).elim id fun h1 => ?_
  obtain ⟨g, hg, h2⟩ := exists_fn (R := fun k a => a ∈ S ∧ app μ (rst x k) = prin (FinSeq Z) a)
    omega fun k hk => by
      have hM := h.isMeasOn₁_rst hx hk
      obtain ⟨a, ha, h3⟩ := hM.ae_bex h1 (P := fun j i => i = j)
        (ae_of_mem hM.ult (hS k hk) fun i hi => ⟨i, hi, rfl⟩)
      refine ⟨a, ha, eq_prin_of_mem hM.ult (hM.ult.up _ _ h3 (fun i hi => ?_) fun i hi => ?_)⟩
      · rw [((mem_sep).1 hi).2]; simp
      · rw [mem_upair, or_self] at hi; exact hi ▸ hM.ult.sub _ (hS k hk) a ha
  exact ⟨g, hg.isFunc fun k hk => (h2 k hk).1, fun i j hi hj e =>
    h.rst_inj_branch hx hi hj (by rw [(h2 i hi).2, (h2 j hj).2, e])⟩

/-- **The branch over a point outside of `W_μ`** (the proof of Lemma 2.19), from a set `S` that has
measure one for all measures `μ_{x ↾ k}`, and an ordinal `θ` that does not inject into `S`. The
pairs `(k, u)` with `u ∈ C_k`, for sets `C_k ⊆ S` without a common thread, are ordered by
`(l, v) < (k, u)` if and only if `k < l`, `μ_{x ↾ l}` projects to `μ_{x ↾ k}` and `u` is a
restriction of `v`. The ranks `f_k(u)` of the pairs `(k, u)` represent the ordinals of the branch.

Departure from the paper: the paper does not ask that `μ_{x ↾ l}` projects to `μ_{x ↾ k}`. Without
this condition a descending sequence does not give a tower, and the relation can be ill-founded. -/
theorem IsWHomog.mem_projM_wmsTree_of_notMem (h : IsWHomog κ Y Z μ) (hθ : IsOrd θ)
    (hx : IsFunc x omega Y) {S : V} (hS : ∀ k, k ∈ (omega : V) → S ∈ app μ (rst x k))
    (hθS : ¬ θ ≼ᶜ S) (hxW : x ∉ whomS Y Z μ) :
    x ∈ projM (wmsTree Y Z μ θ) Y (msB Y Z μ θ) := by
  have hSZ : S ⊆ FinSeq Z :=
    (h.isMeasOn₁_rst hx empty_mem_omega).ult.sub _ (hS _ empty_mem_omega)
  have hω := h.omega_leC_of_large hx hS
  have h0 : ∅ ∈ θ := (isOrd_empty.mem_or_subset hθ).resolve_right fun h1 =>
    hθS (leC_of_subset fun z hz => (notMem_empty z (h1 z hz)).elim)
  obtain ⟨C, hCS, hC, hthin⟩ : ∃ C, (∀ k, k ∈ (omega : V) → app C k ⊆ S) ∧
      (∀ k, k ∈ (omega : V) → app C k ∈ app μ (rst x k)) ∧
      ∀ t y, IsFunc t omega omega → IsMeasTower Z omega (subTwr μ x t) → IsFunc y omega Z →
        ¬ ∀ m, m ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ m ⊆ n ∧
          ∃ u, u ∈ app C (app t n) ∧ rst u m = rst y m := by
    obtain ⟨C, hC, hthin⟩ := h.exists_thin hx hxW
    refine ⟨lam omega fun k => app C k ∩ S, fun k hk => ?_, fun k hk => ?_,
      fun t y ht h1 hy h2 => hthin t y ht h1 hy fun m hm => ?_⟩
    · rw [app_lam hk]; exact fun z hz => (mem_inter.1 hz).2
    · rw [app_lam hk]; exact (h.isMeasOn₁_rst hx hk).ult.inter _ _ (hC k hk) (hS k hk)
    · obtain ⟨n, hn, h3, u, hu, h4⟩ := h2 m hm
      rw [app_lam (ht.app_mem hn)] at hu
      exact ⟨n, hn, h3, u, (mem_inter.1 hu).1, h4⟩
  let R : V → V → Prop := fun q p => (pfst p ∈ pfst q ∧
    Projects Z (app μ (rst x (pfst q))) (app μ (rst x (pfst p))) ∧
      psnd p = rst (psnd q) (dom (psnd p))) ∧
    (psnd p ∈ app C (pfst p) ∧ IsDim Z (app μ (rst x (pfst p))) (dom (psnd p))) ∧
    psnd q ∈ app C (pfst q) ∧ IsDim Z (app μ (rst x (pfst q))) (dom (psnd q))
  have hRd : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def
  have hno : ¬ ∃ f, IsFunc f omega (prod omega S) ∧
      ∀ n, n ∈ (omega : V) → R (app f (succ n)) (app f n) := by
    rintro ⟨f, hf, h1⟩
    have hK : ∀ {n}, n ∈ (omega : V) →
        app (lam omega fun n => pfst (app f n)) n = pfst (app f n) := fun hn => app_lam hn
    have hU : ∀ {n}, n ∈ (omega : V) →
        app (lam omega fun n => psnd (app f n)) n = psnd (app f n) := fun hn => app_lam hn
    have hf' : ∀ {n}, n ∈ (omega : V) →
        pfst (app f n) ∈ (omega : V) ∧ psnd (app f n) ∈ FinSeq Z := fun hn => by
      obtain ⟨k, u, hk, hu, e⟩ := mem_prod.1 (hf.app_mem hn)
      rw [e, pfst_opair, psnd_opair]; exact ⟨hk, hSZ u hu⟩
    obtain ⟨t, y, ht, h2, hy, h3⟩ := h.exists_thread hx (C := C)
      (K := lam omega fun n => pfst (app f n)) (U := lam omega fun n => psnd (app f n))
      (fun n hn => by rw [hK hn]; exact (hf' hn).1)
      (fun n hn => by
        rw [hK hn, hU hn]; exact ⟨(h1 n hn).2.1.1, (hf' hn).2, (h1 n hn).2.1.2⟩)
      (fun n hn => by
        rw [hK hn, hU hn, hK (succ_mem_omega hn), hU (succ_mem_omega hn)]; exact (h1 n hn).1)
    exact hthin t y ht h2 hy h3
  obtain ⟨c, hc, h1⟩ := exists_rank_lt (S := prod omega S) (R := R)
    (fun B hB hne => exists_min_of_no_desc hno hRd hB hne) hθ
    (fun h2 => hθS (h2.trans ((prod_leC hω (LeC.refl S)).trans (square_leC hω)))) hRd
  have hmem : ∀ {k u}, k ∈ (omega : V) → u ∈ S → opair k u ∈ prod omega S :=
    fun hk hu => opair_mem_prod.2 ⟨hk, hu⟩
  have hf : ∀ {k}, k ∈ (omega : V) → app (lam omega fun k => lam (FinSeq Z) fun u =>
      app c (opair k u)) k = lam (FinSeq Z) fun u => app c (opair k u) := fun hk => app_lam hk
  refine mem_projM_wmsTree_of_fns (fun s hs => h.app_mem hs) h.isDim_zero hθ hx
    (f := lam omega fun k => lam (FinSeq Z) fun u => app c (opair k u)) (fun k hk => ?_)
    fun m k d hm hk hp hd => ?_
  · rw [hf hk]
    refine isFunc_lam fun u _ => ?_
    by_cases hu : u ∈ S
    · exact hc.app_mem (hmem hk hu)
    · rwa [app_eq_empty_of_notMem (by rw [hc.dom_eq]; exact fun h2 => hu (opair_mem_prod.1 h2).2)]
  · have hm' := mem_omega_of_mem hk hm
    have hMk := h.isMeasOn₁_rst hx hk
    have hMm := h.isMeasOn₁_rst hx hm'
    obtain ⟨e, he⟩ := hMk.exists_isDim
    have hde := hp.dim_subset hMk.ult hMm.ult he hd
    have h2 := (hp.mem_iff hMk.ult hMm.ult hd (hMm.ult.sub _ (hC m hm'))).1 (hC m hm')
    rw [hf hk, hf hm']
    refine ae_mono (P := fun u => (u ∈ pw Z e ∧ u ∈ app C k) ∧ rst u d ∈ app C m) hMk.ult
      (ae_and hMk.ult (ae_and hMk.ult ?_ ?_) h2) fun u hu hu' => ?_
    · exact (mem_iff_ae (hMk.ult.sub _ he.2)).1 he.2
    · exact (mem_iff_ae (hMk.ult.sub _ (hC k hk))).1 (hC k hk)
    · obtain ⟨⟨h3, h4⟩, h5⟩ := hu'
      have h6 := (mem_pw.1 h3).2
      have h7 : dom (rst u d) = d := dom_rst hu (h6 ▸ hde)
      rw [app_lam hu, app_lam (rst_mem_FinSeq_of_mem_omega hu hd.1)]
      refine h1 _ _ (hmem hm' (hCS m hm' _ h5)) (hmem hk (hCS k hk _ h4)) ?_
      simp only [R, pfst_opair, psnd_opair]
      rw [h7, h6]
      exact ⟨⟨hm, hp, rfl⟩, ⟨h5, hd⟩, h4, he⟩

/-- **The projection of `ms(μ, θ)`** is the complement of `W_μ`, if `θ` does not inject into a set
`S` that has measure one for all measures of the system. -/
theorem IsWHomog.projM_wmsTree_of_large (h : IsWHomog κ Y Z μ) (hθ : IsOrd θ) {S : V}
    (hS : ∀ s, s ∈ FinSeq Y → S ∈ app μ s) (hθS : ¬ θ ≼ᶜ S) :
    projM (wmsTree Y Z μ θ) Y (msB Y Z μ θ) = funcs omega Y \ whomS Y Z μ := by
  refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_funcs.2 (mem_projM.1 hx).1, fun h1 =>
    h.notMem_projM_wmsTree h1 hx⟩, fun hx => ?_⟩
  obtain ⟨hx, hxW⟩ := mem_sdiff.1 hx
  have hx' := mem_funcs.1 hx
  exact h.mem_projM_wmsTree_of_notMem hθ hx' (fun k hk => hS _ (hx'.rst_mem_FinSeq hk)) hθS hxW

/-- **The projection of `ms(μ, θ)` for a tree `T` that is weakly homogeneous via `μ`**, and an
ordinal `θ` that does not inject into `T`: the complement of `W_μ`. The second coordinates of the
elements of `T` form a set of measure one for all measures of the system. -/
theorem IsWHVia.projM_wmsTree (h : IsWHVia κ Y Z T μ) (hθ : IsOrd θ) (hT : ¬ θ ≼ᶜ T) :
    projM (wmsTree Y Z μ θ) Y (msB Y Z μ θ) = funcs omega Y \ whomS Y Z μ := by
  refine h.sys.projM_wmsTree_of_large hθ (S := repl T psnd) (fun s hs => ?_)
    fun h1 => hT (h1.trans (repl_leC _))
  have hM := h.sys.app_mem hs
  obtain ⟨k, -, h1⟩ := h.large s hs
  refine hM.ult.up _ _ h1 (fun u hu => ?_) fun u hu => ?_
  · have h2 := mem_repl_of_mem (F := psnd) (mem_sect.1 hu).2
    rwa [psnd_opair] at h2
  · obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hu
    obtain ⟨n, hn, s, t, -, ht, rfl⟩ := h.tree.1 p hp
    rw [psnd_opair]; exact mem_FinSeq.2 ⟨n, hn, ht⟩

end Branch

/-! ### Finite supports -/

section Finite

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z μ θ x k m n v : V}

/-- A definable relation that holds for almost all natural numbers, for each element of a finite
set, holds for them uniformly. -/
theorem MS.exists_bound_fin {Q : V → V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) {X s : V} (hs : s ∈ fins X)
    (h : ∀ z, z ∈ X → ∃ n, n ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → n ∈ k → Q z k) :
    ∃ n, n ∈ (omega : V) ∧ ∀ z k, z ∈ s → k ∈ (omega : V) → n ∈ k → Q z k := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  refine fins_induction (P := fun s => ∃ n, n ∈ (omega : V) ∧
    ∀ z k, z ∈ s → k ∈ (omega : V) → n ∈ k → Q z k)
    ⟨∅, empty_mem_omega, fun z _ hz => (notMem_empty z hz).elim⟩ (fun s a _ ha ih => ?_) hs
  obtain ⟨n, hn, h1⟩ := ih
  obtain ⟨m, hm, h2⟩ := h a ha
  have key : ∀ {i j : V}, i ⊆ j → j ∈ (omega : V) → i ∈ (omega : V) → ∀ {k}, k ∈ (omega : V) →
      j ∈ k → i ∈ k := fun {i j} hij hj hi {k} hk hjk =>
    (isOrd_of_mem_omega hi).mem_of_subset_of_mem (isOrd_of_mem_omega hk) hij hjk
  rcases omega_subset_total hn hm with h3 | h3
  · refine ⟨m, hm, fun z k hz hk hmk => ?_⟩
    rcases mem_union.1 hz with h4 | h4
    · exact h1 z k h4 hk (key h3 hm hn hk hmk)
    · rw [mem_upair, or_self] at h4; subst h4; exact h2 k hk hmk
  · refine ⟨n, hn, fun z k hz hk hmk => ?_⟩
    rcases mem_union.1 hz with h4 | h4
    · exact h1 z k h4 hk hmk
    · rw [mem_upair, or_self] at h4; subst h4; exact h2 k hk (key h3 hn hm hk hmk)

/-- **König's lemma.** If `Z` is finite and `u_0, u_1, ...` are distinct elements of `Z^{<ω}`, then
all restrictions of some `y ∈ Z^ω` are restrictions of members of the sequence. -/
theorem MS.exists_konig (hZ : Z ∈ fins Z) {u : V} (hu : IsFunc u omega (FinSeq Z))
    (hi : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → app u i = app u j → i = j) :
    ∃ y, IsFunc y omega Z ∧ ∀ n, n ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧
      n ⊆ dom (app u k) ∧ rst (app u k) n = rst y n := by
  -- `v` is a restriction of infinitely many members of the sequence
  let P : V → Prop := fun v => ∀ n, n ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ n ∈ k ∧
    dom v ⊆ dom (app u k) ∧ rst (app u k) (dom v) = v
  have hPd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => by prove_def
  have hS : ∀ v, v ∈ sep (FinSeq Z) P ↔ v ∈ FinSeq Z ∧ P v := fun v => mem_sep (hPd (.var 0))
  have hstep : ∀ v, v ∈ FinSeq Z → P v → ∃ w, w ∈ FinSeq Z ∧ P w ∧ dom w = succ (dom v) ∧
      v = rst w (dom v) := fun v hv hP => by
    have hd := dom_mem_omega hv
    -- one value at `dom v` occurs infinitely often
    have h1 : ∃ z, z ∈ Z ∧ ∀ n, n ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ n ∈ k ∧
        dom v ∈ dom (app u k) ∧ rst (app u k) (dom v) = v ∧ app (app u k) (dom v) = z := by
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn, h1⟩ := exists_bound_fin (Q := fun z k => dom v ∈ dom (app u k) →
        rst (app u k) (dom v) = v → app (app u k) (dom v) ≠ z) (by prove_def) hZ hcon
      obtain ⟨k, hk, hnk, h2, h3⟩ := hP n hn
      obtain ⟨l, hl, hkl, h4, h5⟩ := hP k hk
      have hnl : n ∈ l := (isOrd_of_mem_omega hl).1 k hkl n hnk
      have h6 : ∀ {j}, j ∈ (omega : V) → n ∈ j → dom v ⊆ dom (app u j) →
          rst (app u j) (dom v) = v → app u j = v := fun {j} hj hnj h7 h8 => by
        have h9 := dom_mem_omega (hu.app_mem hj)
        rcases (isOrd_of_mem_omega hd).mem_or_subset (isOrd_of_mem_omega h9) with h10 | h10
        · exact (h1 _ j ((isFunc_of_mem_FinSeq (hu.app_mem hj)).app_mem h10) hj hnj h10 h8 rfl).elim
        · rw [← h8, rst_eq_self_of_subset (hu.app_mem hj) h10]
      have h7 := hi k l hk hl ((h6 hk hnk h2 h3).trans (h6 hl hnl h4 h5).symm)
      exact mem_irrefl l (h7 ▸ hkl)
    obtain ⟨z, -, h1⟩ := h1
    obtain ⟨k, hk, -, h2, h3, h4⟩ := h1 ∅ empty_mem_omega
    have hsub : ∀ {j}, j ∈ (omega : V) → dom v ∈ dom (app u j) → succ (dom v) ⊆ dom (app u j) :=
      fun {j} hj h5 i hi => by
        rcases mem_succ.1 hi with h6 | rfl
        · exact subset_of_mem_omega (dom_mem_omega (hu.app_mem hj)) h5 i h6
        · exact h5
    have hdw := dom_rst (hu.app_mem hk) (hsub hk h2)
    refine ⟨rst (app u k) (succ (dom v)), rst_mem_FinSeq_of_mem_omega (hu.app_mem hk)
      (succ_mem_omega hd), fun n hn => ?_, hdw, ?_⟩
    · obtain ⟨l, hl, hnl, h5, h6, h7⟩ := h1 n hn
      refine ⟨l, hl, hnl, hdw.symm ▸ hsub hl h5, ?_⟩
      rw [hdw]
      have h8 := (mem_pw_iff (succ_mem_omega hd)).1
        (rst_mem_pw (mem_pw.2 ⟨hu.app_mem hl, rfl⟩) (succ_mem_omega hd) (hsub hl h5))
      have h9 := (mem_pw_iff (succ_mem_omega hd)).1
        (rst_mem_pw (mem_pw.2 ⟨hu.app_mem hk, rfl⟩) (succ_mem_omega hd) (hsub hk h2))
      refine h8.isFn.ext h9.isFn fun i hi => ?_
      have hfl := (isFunc_of_mem_FinSeq (hu.app_mem hl)).isFn
      have hfk := (isFunc_of_mem_FinSeq (hu.app_mem hk)).isFn
      rw [hfl.app_rst (hsub hl h5) hi, hfk.app_rst (hsub hk h2) hi]
      rcases mem_succ.1 hi with h10 | rfl
      · have e1 := congrArg (fun w => app w i) (h6.trans h3.symm)
        rwa [hfl.app_rst (subset_of_mem_omega (dom_mem_omega (hu.app_mem hl)) h5) h10,
          hfk.app_rst (subset_of_mem_omega (dom_mem_omega (hu.app_mem hk)) h2) h10] at e1
      · rw [h7, h4]
    · rw [rst_rst (subset_succ _), h3]
  have h0 : (∅ : V) ∈ sep (FinSeq Z) P := (hS _).2 ⟨empty_mem_FinSeq Z, fun n hn => by
    have h1 : dom (∅ : V) = ∅ := (mem_pw.1 (mem_pw_zero (Z := Z).2 rfl)).2
    rw [h1]
    exact ⟨succ n, succ_mem_omega hn, mem_succ.2 (.inr rfl), fun z hz => (notMem_empty z hz).elim,
      rst_empty _⟩⟩
  obtain ⟨c, hc, hc0, h1⟩ := exists_dc (R := fun _ v w => dom w = succ (dom v) ∧ v = rst w (dom v))
    (by prove_def) h0 fun n _ v hv => by
      obtain ⟨w, hw, h1, h2⟩ := hstep v ((hS v).1 hv).1 ((hS v).1 hv).2
      exact ⟨w, (hS w).2 ⟨hw, h1⟩, h2⟩
  have hcd : ∀ n, n ∈ (omega : V) → dom (app c n) = n := fun n hn =>
    omega_induction (P := fun n => dom (app c n) = n) (by prove_def)
      (by rw [hc0]; exact (mem_pw.1 (mem_pw_zero (Z := Z).2 rfl)).2)
      (fun n hn ih => by rw [(h1 n hn).1, ih]) hn
  obtain ⟨y, hy, h2⟩ := exists_branch_of_chain (Z := Z) (c := c) fun n hn => by
    have h3 := (h1 n hn).2
    rw [hcd n hn] at h3
    exact ⟨mem_pw.2 ⟨((hS _).1 (hc.app_mem hn)).1, hcd n hn⟩, h3⟩
  refine ⟨y, hy, fun n hn => ?_⟩
  obtain ⟨k, hk, -, h3, h4⟩ := ((hS _).1 (hc.app_mem hn)).2 ∅ empty_mem_omega
  rw [hcd n hn] at h3 h4
  exact ⟨k, hk, h3, by rw [h2 n hn, h4]⟩

/-- If the support `Z` is finite, then `W_μ = Y^ω`: the measures `μ_{x ↾ k}` are principal, and by
König's lemma they contain a tower. -/
theorem IsWHomog.mem_whomS_of_fin (h : IsWHomog κ Y Z μ) (hZ : Z ∈ fins Z)
    (hx : IsFunc x omega Y) : x ∈ whomS Y Z μ := by
  have hZω : Z ≼ᶜ omega := (leC_total Z omega).resolve_right (not_omega_leC_of_mem_fins hZ)
  obtain ⟨u, hu, hu'⟩ := exists_fn (R := fun k v => v ∈ FinSeq Z ∧
    app μ (rst x k) = prin (FinSeq Z) v) omega fun k hk =>
      (h.isMeasOn₁_rst hx hk).exists_eq_prin (FinSeq_leC hZω)
  have huf : IsFunc u omega (FinSeq Z) := hu.isFunc fun k hk => (hu' k hk).1
  obtain ⟨y, hy, h1⟩ := exists_konig hZ huf fun i j hi hj e => h.rst_inj_branch hx hi hj (by
    rw [(hu' i hi).2, (hu' j hj).2, e])
  obtain ⟨t, ht, ht'⟩ := exists_fn (R := fun n i => i ∈ (omega : V) ∧
      app μ (rst x i) = prin (FinSeq Z) (rst y n)) omega fun n hn => by
    obtain ⟨k, hk, h2, h3⟩ := h1 n hn
    have hMk := h.isMeasOn₁_rst hx hk
    have hd : IsDim Z (app μ (rst x k)) (dom (app u k)) := by
      refine ⟨dom_mem_omega (huf.app_mem hk), ?_⟩
      rw [(hu' k hk).2, mem_prin]
      exact ⟨fun z hz => (mem_pw.1 hz).1, mem_pw.2 ⟨huf.app_mem hk, rfl⟩⟩
    obtain ⟨i, hi, h4⟩ := h.proj _ _ (hx.rst_mem_FinSeq hk) (mem_meas₁.2 (hMk.mprj hn))
      (projects_mprj hMk.ult hd hn h2)
    obtain ⟨j, hj, -, h5⟩ := exists_rst_rst hx hk hi
    exact ⟨j, hj, by rw [← h5, h4, (hu' k hk).2, mprj_prin (huf.app_mem hk), h3]⟩
  have htf : IsFunc t omega omega := ht.isFunc fun n hn => (ht' n hn).1
  have hyn : ∀ {n}, n ∈ (omega : V) → rst y n ∈ FinSeq Z := fun hn => hy.rst_mem_FinSeq hn
  have hdim : ∀ {n}, n ∈ (omega : V) → IsDim Z (prin (FinSeq Z) (rst y n)) n := fun {n} hn =>
    ⟨hn, mem_prin.2 ⟨fun z hz => (mem_pw.1 hz).1, rst_branch_mem_pw hy hn⟩⟩
  have htw : IsMeasTower Z omega (subTwr μ x t) := isMeasTower_of_succ fun n hn => by
    have hn' := succ_mem_omega hn
    rw [app_subTwr hn, app_subTwr hn', (ht' n hn).2, (ht' _ hn').2]
    refine ⟨isMeasOn₁_prin (hyn hn), hdim hn, ?_⟩
    have h2 := projects_mprj (isMeasOn₁_prin (hyn hn')).ult (hdim hn') hn (subset_succ n)
    rwa [mprj_prin (hyn hn'), rst_rst (subset_succ n)] at h2
  exact mem_whomS.2 ⟨hx, t, htf, htw, htw.ctblComplete_of_prin fun n hn =>
    ⟨rst y n, hyn hn, by rw [app_subTwr hn, (ht' n hn).2]⟩⟩

/-- **The projection of `ms(μ, θ)`** for a weak homogeneity system `μ` with support `Z` and an
ordinal `θ` that does not inject into `Z`: the complement of `W_μ`. -/
theorem IsWHomog.projM_wmsTree (h : IsWHomog κ Y Z μ) (hθ : IsOrd θ) (hZ : ¬ θ ≼ᶜ Z) :
    projM (wmsTree Y Z μ θ) Y (msB Y Z μ θ) = funcs omega Y \ whomS Y Z μ := by
  rcases mem_fins_or_omega_leC Z with h1 | h1
  · refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have hx' := (mem_projM.1 hx).1
      exact (h.notMem_projM_wmsTree (h.mem_whomS_of_fin h1 hx') hx).elim
    · obtain ⟨hx, hxW⟩ := mem_sdiff.1 hx
      exact (hxW (h.mem_whomS_of_fin h1 (mem_funcs.1 hx))).elim
  · refine h.projM_wmsTree_of_large hθ (fun s hs => ?_) (not_leC_FinSeq hZ h1)
    obtain ⟨n, hn⟩ := (h.app_mem hs).exists_isDim
    exact (h.app_mem hs).ult.up _ _ hn.2 (fun u hu => (mem_pw.1 hu).1) (Subset.refl _)

end Finite

end DerivedModel
