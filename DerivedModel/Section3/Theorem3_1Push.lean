module

public import DerivedModel.Section3.Theorem3_1Systems

/-!
# From the trees of Martin and Steel to the Martin-Solovay trees

Let `T` be weakly homogeneous via `μ`, and let `(t, u)` be an element of the tree `msT` of the library
for the system of `Theorem3_1Systems.lean`. The functions `u_i` have values in a set `c`, and their
values descend almost everywhere along the predecessors. The ordinals `[rk ∘ u_i]`, in the
ultrapowers by the measures `μ_{s ↾ i}`, `s = d ∘ t`, form an element of `ms(μ, θ)`, for `θ ≥ rk(c)`.

* `ordM Z μ b s u`: the sequence of the ordinals `[rk ∘ u_i]`. `rst_ordM`: it commutes with
  restriction. `ordM_congr`: it depends only on the measures at the restrictions of `s`.
* `ae_desc`: the ranks descend along all projections, not only along the predecessors.
* `ordM_mem_wms`: `(s, ordM Z μ (rk c) s u) ∈ ms(μ, θ)`.
* `cmp_mem_projM_wms`: the map on branches.
* `IsWHomog.notMem_whomS`: `p[ms(μ, θ)] ∩ W_μ = ∅`.
* `isTr_wms_of_subset`: `ms(μ, θ)` is a tree on `Y × β` for each `β` that contains its ordinals.
* `pshO Y Z F β μ b e m`: the images of the measures `m_{e ∘ s}` under the maps `ordM`.
  `isHomogFor_pshO`: for the measures `m` of Martin and Steel they are a homogeneity system for
  `ms(μ, θ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {Y Z F μ μ' b s t u x y k i D c : V}

/-- The function `f ↦ rk(u_i(f))` on `Z^{<ω}`. -/
noncomputable def rkF (Z u i : V) : V := lam (FinSeq Z) fun f => rk (app (app u i) f)

/-- The sequence of the ordinals `[rk ∘ u_i]` in the ultrapowers by the measures `μ_{s ↾ i}`. -/
noncomputable def ordM (Z μ b s u : V) : V :=
  lam (dom s) fun i => uord (FinSeq Z) (app μ (rst s i)) b (rkF Z u i)

@[defn] protected theorem DT.rkF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => rkF (f c) (g c) (h c) := by unfold DerivedModel.rkF; prove_def

@[defn] protected theorem DT.ordM {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => ordM (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.ordM; prove_def

theorem app_rkF {f : V} (hf : f ∈ FinSeq Z) : app (rkF Z u i) f = rk (app (app u i) f) :=
  app_lam (F := fun f => rk (app (app u i) f)) hf

theorem isFunc_rkF (hu : app u i ∈ funcs (FinSeq Z) c) : IsFunc (rkF Z u i) (FinSeq Z) (rk c) :=
  isFunc_lam fun _ hf => rk_mem ((mem_funcs.1 hu).app_mem hf)

theorem isFn_ordM (hs : IsFunc s D Y) : IsFn (ordM Z μ b s u) D := hs.dom_eq ▸ isFn_lam _

theorem app_ordM (hs : IsFunc s D Y) (hi : i ∈ D) : app (ordM Z μ b s u) i =
    uord (FinSeq Z) (app μ (rst s i)) b (rkF Z u i) :=
  app_lam (F := fun i => uord (FinSeq Z) (app μ (rst s i)) b (rkF Z u i)) (hs.dom_eq.symm ▸ hi)

theorem rst_ordM (hs : IsFunc s D Y) (hu : IsFunc u D F) (hk : k ∈ (omega : V)) (hkD : k ⊆ D) :
    rst (ordM Z μ b s u) k = ordM Z μ b (rst s k) (rst u k) :=
  ((isFn_ordM hs).rst hkD).ext (isFn_ordM (hs.rst hkD)) fun i hi => by
    rw [(isFn_ordM hs).app_rst hkD hi, app_ordM hs (hkD i hi), app_ordM (hs.rst hkD) hi,
      rst_rst (subset_of_mem_omega hk hi), rkF, rkF, hu.app_rst hkD hi]

theorem ordM_congr (h : ∀ i, i ∈ dom s → app μ (rst s i) = app μ' (rst s i)) :
    ordM Z μ b s u = ordM Z μ' b s u := by
  rw [ordM, ordM]
  refine (isFn_lam _).ext (isFn_lam _) fun i hi => ?_
  rw [app_lam (F := fun i => uord (FinSeq Z) (app μ (rst s i)) b (rkF Z u i)) hi,
    app_lam (F := fun i => uord (FinSeq Z) (app μ' (rst s i)) b (rkF Z u i)) hi, h i hi]

theorem rst_mem_of_mem_omega (hs : s ∈ FinSeq Z) (hk : k ∈ (omega : V)) : rst s k ∈ FinSeq Z := by
  rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega (dom_mem_omega hs)) with h | h
  · exact (rst_mem_FinSeq hs (mem_succ.2 (.inl h))).1
  · rwa [rst_eq_self_of_subset hs h]

end ZF

section ZFC

variable [IsZFC V] {κ θ δ' S Y Z F T μ d s t u x y k i m j D c : V}

/-- **The ranks descend along all projections.** If `(t, u)` is in the tree `msT`, `s = d ∘ t`, and
`μ_{s ↾ k}` projects to `μ_{s ↾ m}`, of dimension `j`, for `m < k < dom s`, then
`rk(u_k(f)) < rk(u_m(f ↾ j))` for almost all `f`. -/
theorem ae_desc (h : IsWHVia κ Y Z T μ) (hd : IsFunc d S Y)
    (htu : opair t u ∈ msT (sysΓ S Z d T) (sysN S d μ) (sysL S Z d μ) S F) (hk : k ∈ dom t) :
    ∀ m j, m ∈ k → Projects Z (app μ (rst (cmp d t) k)) (app μ (rst (cmp d t) m)) →
      IsDim Z (app μ (rst (cmp d t) m)) j →
        sep (FinSeq Z) (fun f => rk (app (app u k) f) ∈ rk (app (app u m) (rst f j))) ∈
          app μ (rst (cmp d t) k) := by
  obtain ⟨D, hD, htf, huf, hst⟩ := mem_msT.1 htu
  obtain rfl : dom t = D := htf.dom_eq
  have ht : t ∈ FinSeq S := mem_FinSeq.2 ⟨_, hD, htf⟩
  have hs : cmp d t ∈ FinSeq Y := cmpS_mem ht hd
  have hds : dom (cmp d t) = dom t := dom_cmpS t
  have hsS : ∀ {i}, i ∈ dom t → rst (cmp d t) i ∈ FinSeq Y ∧ dom (rst (cmp d t) i) = i :=
    fun hi => rst_mem_FinSeq hs (hds.symm ▸ mem_succ.2 (.inl hi))
  have hO := isOrd_of_mem_omega hD
  refine mem_induction (P := fun k => k ∈ dom t → ∀ m j, m ∈ k →
    Projects Z (app μ (rst (cmp d t) k)) (app μ (rst (cmp d t) m)) →
      IsDim Z (app μ (rst (cmp d t) m)) j →
        sep (FinSeq Z) (fun f => rk (app (app u k) f) ∈ rk (app (app u m) (rst f j))) ∈
          app μ (rst (cmp d t) k)) (by prove_def) (fun k ih hk m j hm hp hj => ?_) k hk
  have hm' : m ∈ dom t := hO.1 _ hk _ hm
  obtain ⟨hsk, hdk⟩ := hsS hk
  obtain ⟨hsm, hdm⟩ := hsS hm'
  have hUk := (h.sys.app_mem hsk).ult
  have hUm := (h.sys.app_mem hsm).ult
  have hk0 : k ≠ ∅ := fun e => notMem_empty _ (e ▸ hm)
  have htk := rst_mem_FinSeq ht (mem_succ.2 (.inl hk))
  have e1 : cmp d (rst t k) = rst (cmp d t) k := cmp_rst_sys ht (mem_succ.2 (.inl hk))
  -- the predecessor
  obtain ⟨hl, hpl, k', hdl, hdk'⟩ := h.sys.prdI_spec hsk fun e => by
    rw [e, dom_empty] at hdk; exact hk0 hdk.symm
  have e2 : app (sysL S Z d μ) (rst t k) = prdI Z μ (rst (cmp d t) k) := by
    rw [app_sysL htk.1, e1]
  generalize hle : prdI Z μ (rst (cmp d t) k) = l at hl hpl hdl e2
  rw [hdk] at hl
  have hl' : l ∈ dom t := hO.1 _ hk _ hl
  have hkω := mem_omega_of_mem hD hk
  have e3 : rst (rst (cmp d t) k) l = rst (cmp d t) l := rst_rst (subset_of_mem_omega hkω hl)
  rw [e3] at hpl hdl
  obtain ⟨hsl, hdl'⟩ := hsS hl'
  have hUl := (h.sys.app_mem hsl).ult
  -- the condition of the tree at `k`
  have h1 : sep (FinSeq Z) (fun f => rk (app (app u k) f) ∈ rk (app (app u l) (rst f k'))) ∈
      app μ (rst (cmp d t) k) := by
    obtain ⟨X, hX, h2⟩ := hst k hk hk0
    rw [app_sysN htk.1, e1] at hX
    refine ae_mono hUk (ae_and hUk ((mem_iff_ae (hUk.sub _ hX)).1 hX) hdk'.ae_dom)
      fun f _ hf' => ?_
    obtain ⟨g, h3, h4⟩ := h2 f hf'.1
    rw [e2] at h4
    obtain ⟨-, -, k₁, -, h5, rfl, -⟩ := mem_sysΓ.1 h3
    obtain rfl : k' = k₁ := succ_inj (hf'.2.symm.trans h5)
    exact rk_mem h4
  have hds' : ∀ {i}, i ∈ dom t → i ∈ succ (dom (cmp d t)) := fun hi =>
    hds.symm ▸ mem_succ.2 (.inl hi)
  have hjk : j ⊆ k' := by
    have h2 := hp.dim_subset hUk hUm hdk' hj
    rcases mem_succ.1 (mem_succ_of_subset hj.1 hdk'.1 h2) with h3 | h3
    · rcases mem_succ.1 h3 with h4 | rfl
      exacts [subset_of_mem_omega hdl.1 h4, Subset.refl _]
    · subst h3
      have h4 := h.sys.rst_inj hs (hds' hm') (hds' hk) (hp.eq_of_dim_eq hUk hUm hdk' hj)
      exact (mem_irrefl m (by rw [← h4] at hm; exact hm)).elim
  by_cases hml : m = l
  · subst hml
    rwa [hj.unique hUm hdl]
  have hpm : Projects Z (app μ (rst (cmp d t) l)) (app μ (rst (cmp d t) m)) :=
    hpl.of_subset hUk hUl hUm hp hdl hj hjk
  have hml' : m ∈ l := by
    obtain ⟨i, hi, h2⟩ := h.sys.proj _ _ hsl (mem_meas₁.2 (h.sys.app_mem hsm)) hpm
    have hlω := mem_omega_of_mem hD hl'
    rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hlω) with h3 | h3
    · rw [rst_rst (subset_of_mem_omega hlω h3)] at h2
      exact h.sys.rst_inj hs (hds' (hO.1 _ hl' _ h3)) (hds' hm') h2 ▸ h3
    · rw [rst_eq_self_of_subset hsl (hdl'.symm ▸ h3)] at h2
      exact (hml (h.sys.rst_inj hs (hds' hl') (hds' hm') h2).symm).elim
  have h2 := (hpl.ae_iff hUk hUl hdl).1 (ih l hl hl' m j hml' hpm hj)
  refine ae_mono hUk (ae_and hUk h1 h2) fun f _ hf => ?_
  have h3 := hf.2
  rw [rst_rst hjk] at h3
  exact (isOrd_rk _).1 _ h3 _ hf.1

/-- **The map to the Martin-Solovay tree.** -/
theorem ordM_mem_wms (h : IsWHVia κ Y Z T μ) (hd : IsFunc d S Y) (hθ : IsOrd θ)
    (hc : rk c ⊆ θ)
    (htu : opair t u ∈
      msT (sysΓ S Z d T) (sysN S d μ) (sysL S Z d μ) S (funcs (FinSeq Z) c)) :
    opair (cmp d t) (ordM Z μ (rk c) (cmp d t) u) ∈ wms Y Z μ θ := by
  obtain ⟨D, hD, htf, huf, -⟩ := mem_msT.1 htu
  obtain rfl : dom t = D := htf.dom_eq
  have ht : t ∈ FinSeq S := mem_FinSeq.2 ⟨_, hD, htf⟩
  have hs : cmp d t ∈ FinSeq Y := cmpS_mem ht hd
  have hsf := isFunc_cmpS htf hd
  have hds : dom (cmp d t) = dom t := dom_cmpS t
  have hsS : ∀ {i}, i ∈ dom t → rst (cmp d t) i ∈ FinSeq Y := fun hi =>
    (rst_mem_FinSeq hs (hds.symm ▸ mem_succ.2 (.inl hi))).1
  have hg : ∀ {i}, i ∈ dom t → IsFunc (rkF Z u i) (FinSeq Z) (rk c) := fun hi =>
    isFunc_rkF (huf.app_mem hi)
  have ha := fun {i} (hi : i ∈ dom t) =>
    app_ordM (Z := Z) (μ := μ) (b := rk c) (u := u) hsf hi
  have hO := isOrd_of_mem_omega hD
  refine opair_mem_wms.2 ⟨⟨hs, mem_FinSeq.2 ⟨_, hD, (isFn_ordM hsf).isFunc fun i hi => ?_⟩⟩,
    ?_, fun h0 => ?_, fun m k hm hk hp => ?_⟩
  · rw [ha hi]
    refine mem_msB.2 (.inr ⟨_, hsS hi, ?_⟩)
    refine (uord_mem_iff (h.sys.app_mem (hsS hi)) (isOrd_rk c) hθ.succ (hg hi)
      (isFunc_const (mem_succ.2 (.inr rfl)))).2
        (ae_of_forall (h.sys.app_mem (hsS hi)).ult fun f hf => ?_)
    rw [app_lam hf]; exact hc _ ((hg hi).app_mem hf)
  · rw [(isFn_ordM hsf).dom_eq, hds]
  · rw [hds] at h0
    rw [ha h0, rst_empty, h.sys.app_empty, uord_prin (empty_mem_FinSeq Z) (isOrd_rk c) (hg h0)]
    exact hc _ ((hg h0).app_mem (empty_mem_FinSeq Z))
  · rw [hds] at hk
    have hm' := hO.1 _ hk _ hm
    obtain ⟨j, hj⟩ := (h.sys.app_mem (hsS hm')).exists_isDim
    rw [ha hk, ha hm']
    refine (uord_mem_piMap_iff (h.sys.app_mem (hsS hk)) (h.sys.app_mem (hsS hm')) hp hj
      (isOrd_rk c) (isOrd_rk c) (hg hm') (hg hk)).2 ?_
    refine ae_mono (h.sys.app_mem (hsS hk)).ult (ae_and (h.sys.app_mem (hsS hk)).ult
      (ae_desc h hd htu hk m j hm hp hj) (ae_of_forall (Q := fun f => rst f j ∈ FinSeq Z)
        (h.sys.app_mem (hsS hk)).ult fun f hf => rst_mem_of_mem_omega hf hj.1)) fun f hf h1 => ?_
    rw [app_rkF hf, app_rkF h1.2]; exact h1.1

/-- The map to the Martin-Solovay tree on branches. -/
theorem cmp_mem_projM_wms (h : IsWHVia κ Y Z T μ) (hd : IsFunc d S Y) (hθ : IsOrd θ)
    (hc : rk c ⊆ θ)
    (hx : x ∈ projM (msT (sysΓ S Z d T) (sysN S d μ) (sysL S Z d μ) S (funcs (FinSeq Z) c)) S
      (funcs (FinSeq Z) c)) : cmp d x ∈ projM (wms Y Z μ θ) Y (msB Y Z μ θ) := by
  obtain ⟨hx, y, hy, h1⟩ := mem_projM.1 hx
  have hx' := isFunc_cmpS hx hd
  have h2 : ∀ n, n ∈ (omega : V) →
      opair (rst (cmp d x) n) (rst (ordM Z μ (rk c) (cmp d x) y) n) ∈ wms Y Z μ θ := fun n hn => by
    have hnω := mem_omega_subset hn
    rw [rst_ordM hx' hy hn hnω, rst_cmpS hx hnω]
    exact ordM_mem_wms h hd hθ hc (h1 n hn)
  exact mem_projM.2 ⟨hx', _, isFunc_of_rst (isFn_ordM hx') fun n hn =>
    (opair_mem_wms.1 (h2 n hn)).1.2, h2⟩

/-- **`p[ms(μ, θ)] ∩ W_μ = ∅`**: a branch of `ms(μ, θ)` over `x` descends along each tower of measures
`μ_{x ↾ i_k}`, so that none of these towers is countably complete. -/
theorem IsWHomog.notMem_whomS (h : IsWHomog κ Y Z μ)
    (hx : x ∈ projM (wms Y Z μ θ) Y (msB Y Z μ θ)) : x ∉ whomS Y Z μ := fun hW => by
  obtain ⟨hx, a, ha, h1⟩ := mem_projM.1 hx
  obtain ⟨-, i, hi, hT, hC⟩ := mem_whomS.1 hW
  obtain ⟨-, -, h2⟩ := footnote2_increasing h (mem_funcs.2 hx) (mem_funcs.2 hi) hT
  refine hT.not_isDescT hC (a := lam omega fun k => app a (app i k)) ⟨isFn_lam _, fun k hk => ?_⟩
  have hk' := succ_mem_omega hk
  have hi1 := hi.app_mem hk
  have hi2 := hi.app_mem hk'
  have hi3 := succ_mem_omega hi2
  have h3 := h2 k (succ k) hk' (mem_succ.2 (.inr rfl))
  have hsub := mem_omega_subset hi3
  have hd : dom (rst x (succ (app i (succ k)))) = succ (app i (succ k)) := dom_rst_branch hx hi3
  have h4 : app i (succ k) ∈ succ (app i (succ k)) := mem_succ.2 (.inr rfl)
  have h5 : app i k ∈ succ (app i (succ k)) := mem_succ.2 (.inl h3)
  have hs3 := subset_of_mem_omega hi3 h4
  have hs4 := subset_of_mem_omega hi3 h5
  have h6 := (opair_mem_wms.1 (h1 _ hi3)).2.2.2 (app i k) (app i (succ k)) h3 (by rw [hd]; exact h4)
  rw [rst_rst hs3, rst_rst hs4, ha.app_rst hsub h4, ha.app_rst hsub h5] at h6
  rw [app_lam (F := fun k => app a (app i k)) hk, app_lam (F := fun k => app a (app i k)) hk',
    app_subTwr hk, app_subTwr hk']
  refine h6 ?_
  have h7 := hT.projects hk' (subset_succ k) hk
  rwa [app_subTwr hk, app_subTwr hk'] at h7

/-! ### The tree and the images of the measures -/

/-- `ms(μ, θ)` is a tree on `Y × β` for each set `β` that contains the ordinals of the tree. -/
theorem isTr_wms_of_subset {β : V} (hβ : msB Y Z μ θ ⊆ β) : IsTr Y β (wms Y Z μ θ) := by
  refine ⟨fun z hz => ?_, fun s a k h1 hk => ?_⟩
  · obtain ⟨s, a, rfl, ⟨hs, ha⟩, hd, -⟩ := mem_wms.1 hz
    have h1 := isFunc_of_mem_FinSeq ha
    rw [hd] at h1
    exact ⟨_, dom_mem_omega hs, s, a, isFunc_of_mem_FinSeq hs,
      h1.isFn.isFunc fun i hi => hβ _ (h1.app_mem hi), rfl⟩
  · obtain ⟨⟨hs, ha⟩, hd, h0, h2⟩ := opair_mem_wms.1 h1
    rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega (dom_mem_omega hs))
      with h3 | h3
    swap
    · rwa [rst_eq_self_of_subset hs h3, rst_eq_self_of_subset ha (hd.symm ▸ h3)]
    have hks := subset_of_mem_omega (dom_mem_omega hs) h3
    obtain ⟨h4, h5⟩ := rst_mem_FinSeq hs (mem_succ.2 (.inl h3))
    obtain ⟨h6, h7⟩ := rst_mem_FinSeq ha (mem_succ.2 (.inl (hd.symm ▸ h3)))
    have haf := isFunc_of_mem_FinSeq ha
    rw [hd] at haf
    refine opair_mem_wms.2 ⟨⟨h4, h6⟩, h7.trans h5.symm, fun h8 => ?_, fun m j hm hj hp => ?_⟩
    · rw [h5] at h8
      rw [haf.app_rst hks h8]; exact h0 (hks _ h8)
    · rw [h5] at hj
      have hjk := subset_of_mem_omega hk hj
      have hmk := hjk _ hm
      rw [rst_rst hjk, rst_rst (subset_of_mem_omega hk hmk)] at hp ⊢
      rw [haf.app_rst hks hj, haf.app_rst hks hmk]
      exact h2 m j hm (hks _ hj) hp

/-- The measures on the sections of `ms(μ, θ)`: the images of the measures `m_{e ∘ s}` of the tree
`msT` under the maps `ordM`. -/
noncomputable def pshO (Y Z F β μ b e m : V) : V := lam (FinSeq Y) fun s =>
  img (FinSeq F) (FinSeq β) (ordM Z μ b s) (app m (cmp e s))

@[defn] protected theorem DT.pshO {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DT fun c => pshO (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  unfold DerivedModel.pshO img; prove_def

theorem app_pshO {β b e : V} (hs : s ∈ FinSeq Y) : app (pshO Y Z F β μ b e m) s =
    img (FinSeq F) (FinSeq β) (ordM Z μ b s) (app m (cmp e s)) :=
  app_lam (F := fun s => img (FinSeq F) (FinSeq β) (ordM Z μ b s) (app m (cmp e s))) hs
    (by unfold img; prove_def)

/-- **The images of the measures of Martin and Steel are a homogeneity system for `ms(μ, θ)`.** The
hypothesis `hr` says that the sequences outside of `p[T]` are in the projection of the tree `msT`. -/
theorem isHomogFor_pshO {κ' β e : V} (h : IsWHVia κ' Y Z T μ) (hd : IsFunc d S Y)
    (he : IsFunc e Y S) (hde : ∀ y, y ∈ Y → app d (app e y) = y) (hθ : IsOrd θ) (hc : rk c ⊆ θ)
    (hκ : IsLim κ) (hω : omega ∈ κ) (hβ : msB Y Z μ θ ⊆ β)
    (hm : IsHomSys κ (FinSeq (funcs (FinSeq Z) c)) S (funcs (FinSeq Z) c)
      (msT (sysΓ S Z d T) (sysN S d μ) (sysL S Z d μ) S (funcs (FinSeq Z) c)) m)
    (hr : ∀ x, IsFunc x omega S → cmp d x ∉ projM T Y Z → x ∈
      projM (msT (sysΓ S Z d T) (sysN S d μ) (sysL S Z d μ) S (funcs (FinSeq Z) c)) S
        (funcs (FinSeq Z) c)) :
    IsHomogFor κ Y β (wms Y Z μ θ) (pshO Y Z (funcs (FinSeq Z) c) β μ (rk c) e m) := by
  have hT := isTr_wms_of_subset (Y := Y) (Z := Z) (μ := μ) (θ := θ) hβ
  generalize hF : funcs (FinSeq Z) c = F at hm hr ⊢
  have hes : ∀ {s}, s ∈ FinSeq Y → cmp e s ∈ FinSeq S := fun hs => cmpS_mem hs he
  have hdes : ∀ {s}, s ∈ FinSeq Y → cmp d (cmp e s) = s := fun hs =>
    cmpS_cmpS (isFunc_of_mem_FinSeq hs) he hde
  have hM : ∀ {s}, s ∈ FinSeq Y → IsMeas κ (FinSeq F) (app m (cmp e s)) := fun hs =>
    isMeas_of_isCM (hm.cm _ (hes hs)) hκ hω
  -- almost all `u` have a value in the tree
  have hae : ∀ {s}, s ∈ FinSeq Y → sep (FinSeq F) (fun u => IsFunc u (dom s) F ∧
      opair s (ordM Z μ (rk c) s u) ∈ wms Y Z μ θ) ∈ app m (cmp e s) := fun {s} hs => by
    refine ae_mono (hM hs).ult (hm.large _ (hes hs)) fun u _ h1 => ?_
    subst hF
    have h2 := ordM_mem_wms h hd hθ hc h1
    rw [hdes hs] at h2
    obtain ⟨D, -, h3, h4, -⟩ := mem_msT.1 h1
    obtain rfl : dom s = D := (dom_cmpS (f := e) s).symm.trans h3.dom_eq
    exact ⟨h4, h2⟩
  have hJ : ∀ {s}, s ∈ FinSeq Y → sep (FinSeq F) (fun u => ordM Z μ (rk c) s u ∈ FinSeq β) ∈
      app m (cmp e s) := fun hs =>
    ae_mono (hM hs).ult (hae hs) fun u _ h1 => (hT.of_mem h1.2).2.1
  have hΨ : ∀ {s}, s ∈ FinSeq Y → IsMeas κ (FinSeq β)
      (app (pshO Y Z F β μ (rk c) e m) s) := fun hs => by
    rw [app_pshO hs]; exact (hM hs).image (hJ hs)
  have hiff : ∀ {s}, s ∈ FinSeq Y → ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) →
      (sep (FinSeq β) P ∈ app (pshO Y Z F β μ (rk c) e m) s ↔
        sep (FinSeq F) (fun u => P (ordM Z μ (rk c) s u)) ∈ app m (cmp e s)) := fun hs P hP => by
    rw [app_pshO hs]; exact ae_img_iff (hM hs).ult (hJ hs) hP
  have hdim : ∀ {s}, s ∈ FinSeq Y → IsDim β (app (pshO Y Z F β μ (rk c) e m) s) (dom s) :=
    fun {s} hs => ⟨dom_mem_omega hs, (hiff hs (by prove_def)).2
      (ae_of_forall (hM hs).ult fun u _ => (isFn_ordM (isFunc_of_mem_FinSeq hs)).dom_eq)⟩
  have hsys : IsHomog κ Y β (pshO Y Z F β μ (rk c) e m) := by
    have hfn : IsFn (pshO Y Z F β μ (rk c) e m) (FinSeq Y) :=
      isFn_lam _ (by unfold img; prove_def)
    refine ⟨hfn.isFunc fun s hs => mem_meas₁.2 ((hΨ hs).isMeas₁ hω),
      fun s hs => mem_meas.2 (hΨ hs), fun s hs => hdim hs, fun s t hs ht hst => ?_⟩
    obtain ⟨h1, h2⟩ := (FinSeq_subset_iff hs ht).1 hst
    rcases (isOrd_of_mem_omega (dom_mem_omega hs)).mem_or_subset
      (isOrd_of_mem_omega (dom_mem_omega ht)) with h3 | h3
    swap
    · obtain rfl : s = t := by
        rw [h2]; exact rst_eq_self_of_subset ht h3
      exact .refl (hΨ hs).ult (hdim hs)
    refine projects_of (hΨ ht).ult (hΨ hs).ult (hdim ht) (hdim hs) h1 fun A hA => ?_
    have h4 := (hiff hs (by prove_def)).1 ((mem_iff_ae ((hΨ hs).ult.sub _ hA)).1 hA)
    have h5 : cmp e s = rst (cmp e t) (dom s) := by
      rw [rst_cmpS (isFunc_of_mem_FinSeq ht) h1, ← h2]
    rw [h5] at h4
    have h6 := hm.coh _ (hes ht) (dom s) (by rwa [dom_cmpS]) _ h4
    refine (hiff ht (by prove_def)).2 (ae_mono (hM ht).ult (ae_and (hM ht).ult h6 (hae ht))
      fun u _ h7 => ?_)
    rw [rst_ordM (isFunc_of_mem_FinSeq ht) h7.2.1 (dom_mem_omega hs) h1, ← h2]
    exact ((mem_sep).1 h7.1).2
  have hlarge : ∀ s, s ∈ FinSeq Y → sect β (wms Y Z μ θ) s ∈
      app (pshO Y Z F β μ (rk c) e m) s := fun s hs =>
    (hiff hs (by prove_def)).2 (ae_mono (hM hs).ult (hae hs) fun u _ h1 => h1.2)
  refine ⟨hT, hsys, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩, hlarge⟩
  · obtain ⟨hx, y, hy, h1⟩ := mem_projM.1 hx
    have hx1 : x ∈ projM (wms Y Z μ θ) Y (msB Y Z μ θ) :=
      mem_projM.2 ⟨hx, y, isFunc_of_rst hy.isFn fun k hk => (opair_mem_wms.1 (h1 k hk)).1.2, h1⟩
    have hx2 := h.sys.notMem_whomS hx1
    rw [← h.proj_eq] at hx2
    have hxe := isFunc_cmpS hx he
    have hx3 : cmp d (cmp e x) = x := cmpS_cmpS hx he hde
    have hcc := hm.cc _ hxe (mem_projM.1 (hr _ hxe (by rwa [hx3]))).2
    refine mem_homS.2 ⟨hx, (hsys.isTower hx).ctblComplete_iff_cc.2 fun A hA => ?_⟩
    have hB : ∀ {k}, k ∈ (omega : V) → app (lam omega fun k => sep (FinSeq F) fun u =>
        ordM Z μ (rk c) (rst x k) u ∈ app A k) k = sep (FinSeq F) fun u =>
          ordM Z μ (rk c) (rst x k) u ∈ app A k := fun hk =>
      app_lam (F := fun k => sep (FinSeq F) fun u => ordM Z μ (rk c) (rst x k) u ∈ app A k) hk
    obtain ⟨w, hw, k₀, hk₀, h2⟩ := hcc _ fun k hk => by
      have hxk := (Nodes.mem_seq hx hk).1
      have h3 := hA k hk
      rw [app_twr hk] at h3
      have h4 := (hiff hxk (by prove_def)).1 ((mem_iff_ae ((hΨ hxk).ult.sub _ h3)).1 h3)
      rw [hB hk, app_lam (F := fun k => app m (rst (cmp e x) k)) hk,
        rst_cmpS hx (mem_omega_subset hk)]
      exact h4
    refine ⟨ordM Z μ (rk c) x w, isFn_ordM hx, k₀, hk₀, fun k hk hkk => ?_⟩
    have h3 := h2 k hk hkk
    rw [hB hk] at h3
    rw [rst_ordM hx hw hk (mem_omega_subset hk)]
    exact ((mem_sep).1 h3).2
  · have hx' := (mem_homS.1 hx).1
    obtain ⟨f, hf, h1⟩ := (hsys.mem_homS_iff hx').1 hx
      (lam omega fun k => sect β (wms Y Z μ θ) (rst x k)) fun k hk => by
        rw [app_lam (F := fun k => sect β (wms Y Z μ θ) (rst x k)) hk]
        exact hlarge _ (Nodes.mem_seq hx' hk).1
    refine mem_projM_iff_sect.2 ⟨hx', f, hf, fun k hk => ?_⟩
    have h2 := h1 k hk
    rwa [app_lam (F := fun k => sect β (wms Y Z μ θ) (rst x k)) hk] at h2

end ZFC

end DerivedModel
