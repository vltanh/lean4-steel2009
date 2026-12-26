module

public import DerivedModel.Section8.Theorem8_5Game
public import SetModel.Suslin.TypeSemiscale

/-!
# The Moschovakis scale on the codes of functions into a set

The hypotheses `GmHyp` for the proof of Theorem 8.5 of J. R. Steel, *The derived model theorem*. Let
`A` be a Suslin and co-Suslin set of reals such that every finite code has an extension in `A*`.
Second periodicity (`AD.isSemiscale_pnm`) turns the semiscale of a tree for `A` into a semiscale on
`A*`. Its norms are those of the games of D. A. Martin and J. R. Steel, *The tree of a Moschovakis
scale is homogeneous*, on p. 3 of the authors' preprint of December 2, 2002, up to the index: the
source gives the game at a finite sequence `u` the norm `φ_{dom(u)}` of `A`, and here it has the norm
`φ_m` for the code `m` of `u`. The later norms refine the earlier ones, so the argument is the same.
The values of the norms are below an ordinal less than `Θ`; the source has no such bound.

* `lpS A`: the set of the reals that code a pair `σ`, `x` with `σ*(x) ∈ A`. `allR_lpS`: the set `A*`
  is the set of the `σ` such that this holds for all `x`. `lpN φ A`: the norms `φ` as norms on
  `lpS A`, and `isSemiscale_lpN`: they form a semiscale.
* `tlR k x`: the real `x` without its first `k` digits. `pLe_lpN_iff`: the second player wins the
  game of second periodicity, in which the players choose the digits after the finite sequence `u`,
  if and only if the second player wins the game `Gle`, in which they choose extensions of `u`.
* `AD.exists_pnm_bound`: the values of the norms of second periodicity are below one ordinal
  `l < Θ`, because the pairs of a number and a real are mapped onto them.
* `exists_gmHyp`: the hypotheses.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set of the reals that code a pair `σ`, `x` with `σ*(x) ∈ A`. -/
noncomputable def lpS (A : V) : V := sep (Rl V) fun w => lpa (evn w) (odd w) ∈ A

@[defn] protected theorem DT.lpS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => lpS (f c) := by
  unfold DerivedModel.lpS; prove_def

/-- The norms on `lpS A` that are given by the norms `φ` on `A` at the point `σ*(x)`. -/
noncomputable def lpN (φ A : V) : V :=
  lam omega fun m => lam (lpS A) fun w => app (app φ m) (lpa (evn w) (odd w))

@[defn] protected theorem DT.lpN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => lpN (f c) (g c) := by unfold DerivedModel.lpN; prove_def

/-- The real `x` without its first `k` digits. -/
noncomputable def tlR (k x : V) : V := lam omega fun i => app x (adn k i)

@[defn] protected theorem DT.tlR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => tlR (f c) (g c) := by unfold DerivedModel.tlR; prove_def

end Defs

variable {V : Type u} [L.Structure V] [IsZF V] {A θ φ Q a f i j k m s w x y z α β σ τ : V}

/-! ### The norms on the pairs -/

theorem mem_lpS : w ∈ lpS A ↔ w ∈ Rl V ∧ lpa (evn w) (odd w) ∈ A := mem_sep

theorem jn_mem_lpS (hσ : σ ∈ Rl V) (hx : x ∈ Rl V) : jn σ x ∈ lpS A ↔ lpa σ x ∈ A := by
  rw [mem_lpS, evn_jn hσ hx, odd_jn hσ hx, and_iff_right (jn_mem hσ hx)]

theorem allR_lpS (A : V) : allR (lpS A) = stA A := SetModel.ext fun σ => by
  rw [mem_allR, mem_stA]
  exact and_congr_right fun hσ => forall₂_congr fun x hx => jn_mem_lpS hσ hx

theorem app_lpN (hm : m ∈ (omega : V)) (hw : w ∈ lpS A) :
    app (app (lpN φ A) m) w = app (app φ m) (lpa (evn w) (odd w)) := by
  rw [lpN, app_lam hm, app_lam hw]

theorem app_lpN_jn (hm : m ∈ (omega : V)) (hσ : σ ∈ stA A) (hx : x ∈ Rl V) :
    app (app (lpN φ A) m) (jn σ x) = app (app φ m) (lpa σ x) := by
  obtain ⟨hσ, h1⟩ := mem_stA.1 hσ
  rw [app_lpN hm ((jn_mem_lpS hσ hx).2 (h1 x hx)), evn_jn hσ hx, odd_jn hσ hx]

/-- The values `σ_i*(x_i)` converge to `σ*(x)` if the pairs converge. -/
theorem convR_lpa (hs : IsFunc s omega (Rl V)) (hw : w ∈ Rl V) (h : ConvR s w) :
    ConvR (lam omega fun i => lpa (evn (app s i)) (odd (app s i))) (lpa (evn w) (odd w)) := by
  have ho : IsFunc (lam omega fun i => odd (app s i)) omega (Rl V) :=
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact odd_mem (hs.app_mem hi)
  have hoc : ConvR (lam omega fun i => odd (app s i)) (odd w) := fun k hk => by
    obtain ⟨N, hN, h1⟩ := h _ (succ_mem_omega (dbl_mem hk))
    exact ⟨N, hN, fun i hi hNi => by rw [app_lam hi, app_odd hk, app_odd hk, h1 i hi hNi]⟩
  intro k hk
  have hk' := succ_mem_omega hk
  have hj := encn_mem (odd_mem hw) hk'
  obtain ⟨N, hN, h1⟩ := hoc.exists_rst ho (odd_mem hw) hk'
  obtain ⟨M, hM, h2⟩ := h _ (dbl_mem hj)
  obtain ⟨K, hK, h3, h4⟩ := exists_omega_max hN hM
  refine ⟨K, hK, fun i hi hKi => ?_⟩
  have h5 := h1 i hi (Subset.trans h3 hKi)
  rw [app_lam hi] at h5
  rw [app_lam hi, app_lpa _ _ hk, app_lpa _ _ hk, encn_congr (odd_mem (hs.app_mem hi)) (odd_mem hw) hk' h5,
    app_evn hj, app_evn hj, h2 i hi (Subset.trans ((isOrd_of_mem_omega hK).1 _ h4) hKi)]

/-- **A semiscale on `A` gives a semiscale on the set of the pairs `σ`, `x` with `σ*(x) ∈ A`.** -/
theorem isSemiscale_lpN (h : IsSemiscale φ A) : IsSemiscale (lpN φ A) (lpS A) where
  sub _ hw := (mem_lpS.1 hw).1
  isFn m hm := by rw [lpN, app_lam hm]; exact isFn_lam _
  isOrd m w hm hw := by rw [app_lpN hm hw]; exact h.isOrd m _ hm (mem_lpS.1 hw).2
  lim s w hs hw hsw hc := by
    refine mem_lpS.2 ⟨hw, h.lim (lam omega fun i => lpa (evn (app s i)) (odd (app s i))) _
      ((isFn_lam _).isFunc fun i hi => ?_)
      (lpa_mem (evn_mem hw) (odd_mem hw))
      (convR_lpa (hs.isFn.isFunc fun i hi => (mem_lpS.1 (hs.app_mem hi)).1) hw hsw) fun m hm => ?_⟩
    · rw [app_lam hi]; exact (mem_lpS.1 (hs.app_mem hi)).2
    · obtain ⟨N, hN, h1⟩ := hc m hm
      refine ⟨N, hN, fun i hi hNi => ?_⟩
      have h2 := h1 i hi hNi
      rw [app_lpN hm (hs.app_mem hi), app_lpN hm (hs.app_mem hN)] at h2
      rw [app_lam hi, app_lam hN]; exact h2

/-! ### The digits after a finite sequence -/

theorem app_tlR (k x : V) (hi : i ∈ (omega : V)) : app (tlR k x) i = app x (adn k i) := app_lam hi

theorem tlR_mem (hk : k ∈ (omega : V)) (hx : x ∈ Rl V) : tlR k x ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact (mem_Rl.1 hx).app_mem (adn_mem hk hi))

theorem ctn_tlR (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : ctn (encn x k) (tlR k x) = x :=
  ctn_eq hx hk fun _ hi => (app_tlR k x hi).symm

theorem nrm_adn_lt (hj : j ∈ (omega : V)) (h : i ∈ j) : adn k i ∈ adn k j := by
  refine omega_induction (P := fun j => i ∈ j → adn k i ∈ adn k j) (by prove_def)
    (fun h => (notMem_empty _ h).elim) (fun j hj ih h => ?_) hj h
  rw [adn_succ _ hj]
  rcases mem_succ.1 h with h | rfl
  · exact mem_succ.2 (.inl (ih h))
  · exact mem_succ.2 (.inr rfl)

theorem nrm_adn_lt_succ_iff (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) :
    adn k i ∈ succ (adn k j) ↔ i ∈ succ j := by
  rw [mem_succ, mem_succ]
  constructor
  · intro h
    rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega hj) with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · have h2 := nrm_adn_lt (k := k) hi h1
      rcases h with h | h
      · exact (mem_asymm h h2).elim
      · exact (mem_irrefl _ (h ▸ h2)).elim
  · exact fun h => h.imp (nrm_adn_lt hj) fun h => congrArg (adn k) h

/-- The digits of `x` up to the place `k + i` determine the digits of its tail up to `i`. -/
theorem rst_tlR (hk : k ∈ (omega : V)) (hi : i ∈ (omega : V)) (hx : x ∈ Rl V) (hy : y ∈ Rl V)
    (h : rst x (succ (adn k i)) = rst y (succ (adn k i))) :
    rst (tlR k x) (succ i) = rst (tlR k y) (succ i) := by
  have hi' := succ_mem_omega hi
  rw [rst_real_iff hx hy (succ_mem_omega (adn_mem hk hi))] at h
  rw [rst_real_iff (tlR_mem hk hx) (tlR_mem hk hy) hi']
  intro j hj
  have hjω := mem_omega_of_mem hi' hj
  rw [app_tlR k x hjω, app_tlR k y hjω, h _ ((nrm_adn_lt_succ_iff hjω hi).2 hj)]

/-- The digits of `β` up to `i` determine the digits of `ctn (encn z k) β` up to `k + i`. -/
theorem rst_ctn (hz : z ∈ Rl V) (hk : k ∈ (omega : V)) (hi : i ∈ (omega : V)) (hα : α ∈ Rl V)
    (hβ : β ∈ Rl V) (h : rst α (succ i) = rst β (succ i)) :
    rst (ctn (encn z k) α) (succ (adn k i)) = rst (ctn (encn z k) β) (succ (adn k i)) := by
  have hn := succ_mem_omega (adn_mem hk hi)
  obtain ⟨h1, h2, h3⟩ := ctn_spec hz hk hα
  obtain ⟨h4, h5, h6⟩ := ctn_spec hz hk hβ
  rw [rst_real_iff hα hβ (succ_mem_omega hi)] at h
  rw [rst_real_iff h1 h4 hn]
  intro j hj
  rcases adn_cases hk (mem_omega_of_mem hn hj) with h7 | ⟨l, hl, rfl⟩
  · exact (rst_real_iff h1 h4 hk).1 (h2.trans h5.symm) j h7
  · rw [h3 l hl, h6 l hl, h l ((nrm_adn_lt_succ_iff hl hi).1 hj)]

/-! ### The two games -/

/-- **The game of second periodicity for the pairs is the game `Gle`.** In the first one the players
choose the digits after the finite sequence with the code `m`, in the second one extensions of this
sequence. -/
theorem pLe_lpN_iff (hm : m ∈ (omega : V)) (hσ : σ ∈ stA A) (hτ : τ ∈ stA A) :
    PLe (lpN φ A) m σ τ ↔ Gle φ m σ τ := by
  classical
  obtain ⟨z, k, hz, hk, rfl⟩ := exists_encn hm
  have hcR : ∀ {α}, α ∈ Rl V → ctn (encn z k) α ∈ Rl V := fun hα => (ctn_spec hz hk hα).1
  have hce : ∀ {α}, α ∈ Rl V → encn (ctn (encn z k) α) k = encn z k := fun hα =>
    encn_congr (hcR hα) hz hk (ctn_spec hz hk hα).2.1
  rw [pLe_iff_exists_isLip]
  constructor
  · rintro ⟨f, hf, h⟩
    let G : V → V := fun x => if encn x k = encn z k then ctn (encn z k) (app f (tlR k x)) else x
    have hGd : DT fun c : Fin 1 → V => G (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
    have hG : ∀ {x}, x ∈ Rl V → app (lam (Rl V) G) x = G x := fun hx => app_lam hx hGd
    have hfR : ∀ {x}, x ∈ Rl V → app f (tlR k x) ∈ Rl V := fun hx => hf.1.app_mem (tlR_mem hk hx)
    have hG1 : ∀ {x}, encn x k = encn z k → G x = ctn (encn z k) (app f (tlR k x)) :=
      fun h => ite_eq_left h
    have hG2 : ∀ {x}, encn x k ≠ encn z k → G x = x := fun h => ite_eq_right h
    have hGR : ∀ {x}, x ∈ Rl V → G x ∈ Rl V := fun {x} hx => by
      by_cases h1 : encn x k = encn z k
      · rw [hG1 h1]; exact hcR (hfR hx)
      · rwa [hG2 h1]
    -- the first `k` digits are not changed
    have hlow : ∀ {x j}, x ∈ Rl V → j ∈ k → app (G x) j = app x j := fun {x j} hx hj => by
      by_cases h1 : encn x k = encn z k
      · rw [hG1 h1]
        exact (rst_real_iff (hcR (hfR hx)) hx hk).1
          ((ctn_spec hz hk (hfR hx)).2.1.trans (encn_inj hx hz hk hk h1).2.symm) j hj
      · rw [hG2 h1]
    refine ⟨lam (Rl V) G, isLip_of_digits ((isFn_lam _ hGd).isFunc fun x hx => by
      rw [hG hx]; exact hGR hx) fun x y j hx hy hj h1 => ?_, fun x j hx hj h1 => ?_⟩
    · have h2 := (rst_real_iff hx hy (succ_mem_omega hj)).1 h1
      have hjj : j ∈ succ j := mem_succ.2 (.inr rfl)
      rw [hG hx, hG hy]
      rcases adn_cases hk hj with h3 | ⟨i, hi, rfl⟩
      · rw [hlow hx h3, hlow hy h3, h2 j hjj]
      · have h3 : encn x k = encn y k := encn_congr' hk fun l hl =>
          h2 l (mem_succ.2 (.inl (subset_adn k hi l hl)))
        by_cases h4 : encn x k = encn z k
        · rw [hG1 h4, hG1 (h3 ▸ h4), (ctn_spec hz hk (hfR hx)).2.2 i hi, (ctn_spec hz hk (hfR hy)).2.2 i hi]
          exact (rst_real_iff (hfR hx) (hfR hy) (succ_mem_omega hi)).1 (hf.2 _ _ _ (tlR_mem hk hx)
            (tlR_mem hk hy) (succ_mem_omega hi) (rst_tlR hk hi hx hy h1)) i (mem_succ.2 (.inr rfl))
        · rw [hG2 h4, hG2 (h3 ▸ h4), h2 _ hjj]
    · obtain ⟨rfl, -⟩ := encn_inj hx hz hj hk h1
      have h2 := h _ (tlR_mem hk hx)
      rw [← h1, ctn_tlR hx hk, h1, app_lpN_jn hm hσ hx,
        app_lpN_jn hm hτ (hcR (hfR hx))] at h2
      rw [hG hx, hG1 h1]
      exact ⟨hce (hfR hx), h2⟩
  · rintro ⟨f, hf, h⟩
    have hfc : ∀ {α}, α ∈ Rl V → app f (ctn (encn z k) α) ∈ Rl V := fun hα => hf.1.app_mem (hcR hα)
    have h1 : ∀ {α}, α ∈ Rl V → app (lam (Rl V) fun α => tlR k (app f (ctn (encn z k) α))) α =
        tlR k (app f (ctn (encn z k) α)) := fun hα => app_lam hα
    refine ⟨lam (Rl V) fun α => tlR k (app f (ctn (encn z k) α)), isLip_of_digits
      ((isFn_lam _).isFunc fun α hα => by rw [h1 hα]; exact tlR_mem hk (hfc hα))
      fun α β i hα hβ hi h2 => ?_, fun α hα => ?_⟩
    · rw [h1 hα, h1 hβ]
      exact (rst_real_iff (tlR_mem hk (hfc hα)) (tlR_mem hk (hfc hβ)) (succ_mem_omega hi)).1
        (rst_tlR hk hi (hfc hα) (hfc hβ) (hf.2 _ _ _ (hcR hα) (hcR hβ)
          (succ_mem_omega (adn_mem hk hi)) (rst_ctn hz hk hi hα hβ h2))) i (mem_succ.2 (.inr rfl))
    · obtain ⟨h2, h3⟩ := h _ k (hcR hα) hk (hce hα)
      have h4 : ctn (encn z k) (tlR k (app f (ctn (encn z k) α))) = app f (ctn (encn z k) α) := by
        have h5 := ctn_tlR (hfc hα) hk
        rwa [h2] at h5
      rw [h1 hα, h4, app_lpN_jn hm hσ (hcR hα), app_lpN_jn hm hτ (hfc hα)]
      exact h3

/-! ### The bound -/

/-- **The bound for the norms.** The values of the norms of second periodicity are below one ordinal
`l < Θ`: the set of the values is an ordinal, and the pairs of a number and a real are mapped onto
it. -/
theorem AD.exists_pnm_bound (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hφ : IsSemiscale φ Q)
    (h0 : ∃ σ, σ ∈ allR Q) :
    ∃ l, l ∈ θ ∧ ∀ m σ, m ∈ (omega : V) → σ ∈ allR Q → app (app (pnm φ Q) m) σ ∈ l := by
  have hm : ∀ γ, γ ∈ repl (prod omega (allR Q)) (fun p => app (app (pnm φ Q) (pfst p)) (psnd p)) ↔
      ∃ p, p ∈ prod omega (allR Q) ∧ γ = app (app (pnm φ Q) (pfst p)) (psnd p) := fun γ => mem_repl
  have hv : ∀ m σ, m ∈ (omega : V) → σ ∈ allR Q → app (app (pnm φ Q) m) σ ∈
      repl (prod omega (allR Q)) (fun p => app (app (pnm φ Q) (pfst p)) (psnd p)) := fun m σ hmω hσ =>
    (hm _).2 ⟨opair m σ, opair_mem_prod.2 ⟨hmω, hσ⟩, by rw [pfst_opair, psnd_opair]⟩
  refine ⟨_, hθ.mem_of_isImR ⟨fun γ hγ δ hδ => ?_, fun γ hγ => ?_⟩
    ((isImR_omega.prod (isImR_Rl.of_subset (fun x hx => (mem_allR.1 hx).1) h0)).image
      (F := fun p => app (app (pnm φ Q) (pfst p)) (psnd p)) (fun p hp => (hm _).2 ⟨p, hp, rfl⟩)
      fun γ hγ => let ⟨p, hp, h1⟩ := (hm γ).1 hγ; ⟨p, hp, h1.symm⟩), hv⟩
  all_goals
    obtain ⟨p, hp, rfl⟩ := (hm γ).1 hγ
    obtain ⟨m, σ, hmω, hσ, rfl⟩ := mem_prod.1 hp
    obtain ⟨α, hα, -⟩ := h.exists_isNm_pnm hdc hφ hmω
    rw [pfst_opair, psnd_opair] at *
  · obtain ⟨τ, hτ, rfl⟩ := hα.2.2 δ (hα.1.trans hδ (hα.2.1.app_mem hσ))
    exact hv m τ hmω hτ
  · exact (hα.isOrd_app hσ).1

/-- **The hypotheses of the construction hold** for a Suslin and co-Suslin set `A` such that every
finite code has an extension in `A*`. -/
theorem exists_gmHyp (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hA : SCS A)
    (hd : ∀ z k, z ∈ Rl V → k ∈ (omega : V) → ∃ σ, σ ∈ stA A ∧ rst σ k = rst z k) :
    ∃ φ Θ l S κ, l ∈ θ ∧ GmHyp A φ Θ l S κ := by
  obtain ⟨⟨T, δ, hδ, -, rfl⟩, S, κ, hκ, hS, hAS⟩ := hA
  have hs : IsSemiscale (tsc T δ) (proj T δ) := isSemiscale_tsc hδ
  have hmono : ∀ m k u v, m ∈ (omega : V) → k ∈ (omega : V) → m ⊆ k → u ∈ proj T δ → v ∈ proj T δ →
      app (app (tsc T δ) k) u ⊆ app (app (tsc T δ) k) v →
        app (app (tsc T δ) m) u ⊆ app (app (tsc T δ) m) v :=
    fun _ _ _ _ hm hk hmk hu hv => tsc_mono hδ hm hk hmk hu hv
  have hc := isSemiscale_lpN hs
  have hn := h.isSemiscale_pnm hdc hc fun m k u v hm hk hmk hu hv h1 => by
    rw [app_lpN hk hu, app_lpN hk hv] at h1
    rw [app_lpN hm hu, app_lpN hm hv]
    exact hmono m k _ _ hm hk hmk (mem_lpS.1 hu).2 (mem_lpS.1 hv).2 h1
  obtain ⟨σ₀, hσ₀, -⟩ := hd _ ∅ (cstR_mem empty_mem_omega) empty_mem_omega
  obtain ⟨l, hl, hlb⟩ := AD.exists_pnm_bound h hdc hθ hc ⟨σ₀, by rwa [allR_lpS]⟩
  have hle : ∀ m σ τ, m ∈ (omega : V) → σ ∈ allR (lpS (proj T δ)) → τ ∈ allR (lpS (proj T δ)) →
      (app (app (pnm (lpN (tsc T δ) (proj T δ)) (lpS (proj T δ))) m) σ ⊆
        app (app (pnm (lpN (tsc T δ) (proj T δ)) (lpS (proj T δ))) m) τ ↔ Gle (tsc T δ) m σ τ) :=
    fun m σ τ hm hσ hτ => (h.pnm_subset_iff hdc hc hm hσ hτ).trans
      (pLe_lpN_iff hm (allR_lpS (proj T δ) ▸ hσ) (allR_lpS (proj T δ) ▸ hτ))
  rw [allR_lpS] at hn hlb hle
  exact ⟨tsc T δ, pnm (lpN (tsc T δ) (proj T δ)) (lpS (proj T δ)), l, S, κ, hl,
    { ad := h, dc := hdc, semi := hs, mono := hmono, ordS := hκ, tree := hS, compl := hAS, ext := hd,
      ord := hθ.isOrd.mem hl, norm := hn, mem := hlb, le_iff := hle }⟩

end DerivedModel
