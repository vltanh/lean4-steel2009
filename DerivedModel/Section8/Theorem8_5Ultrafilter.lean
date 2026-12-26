module

public import DerivedModel.Section8.Theorem8_5Witness

/-!
# The homogeneity measures are ultrafilters

Claims 1 and 2 in the proof of Theorem 1.1 of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is
homogeneous*, for Theorem 8.5 of J. R. Steel, *The derived model theorem*.

* `mix₂ N h h' σ ψ`: the amalgamation of the codes `σ` and `ψ`, with embeddings that have disjoint ranges.
  `wtn_mix₂_cases`, `gle_mix₂_left`, `gle_mix₂_right`, `mix₂_mem_stA`.
* `GmHyp.gmM_dich`: Claim 1. `GmHyp.gmM_inter`: Claim 2 for two sets. `GmHyp.isUltOn_gmM`.
* `GmHyp.sect_mem_gmM`: the measure `μ_ρ` concentrates on the section of the tree at `ρ`.

Departure from the source: Claim 2 is proved for two sets. The countable additivity holds for all ultrafilters
under `AD` (`AD.ult_countable`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A φ Θ l S κ N X Y P Q R d e f h h' i j k m x y ρ σ σ' τ τ' ψ ψ' : V}

/-! ### The amalgamation of two codes -/

theorem Tle.trans (hκ : IsOrd κ) (hN : N ∈ (omega : V)) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (hR : IsFunc R omega (prod omega κ)) (h : Tle κ N P Q)
    (h' : Tle κ N Q R) : Tle κ N P R := fun i hi hd hPR => by
  rcases exists_first_diff hP hQ hi with h1 | ⟨j, hj, h1, h2⟩
  · refine (h i hi hd h1).trans hκ (hP.app_mem hi) (hQ.app_mem hi) (hR.app_mem hi) (h' i hi ?_ (h1 ▸ hPR))
    rwa [← encn_congr' hi (fsq_congr hP hQ hi h1)]
  · have hjω := mem_omega_of_mem hi hj
    have hji := subset_of_mem_nat hi hj
    have h3 := rst_eq_of_mem hji hPR
    have h4 : app P j = app R j := by
      rw [← hP.app_rst (mem_omega_subset hi) hj, hPR, hR.app_rst (mem_omega_subset hi) hj]
    have h5 : InDm N (encn (fsq P) j) := hd.of_subset hN (encn_mem (fsq_mem hP) hi)
      (encn_mem (fsq_mem hP) hjω) (encn_subset_encn (fsq_mem hP) hi hjω hji)
    refine (h2 (Ple.antisymm hκ (hP.app_mem hjω) (hQ.app_mem hjω) (h j hjω h5 h1) ?_)).elim
    rw [h4]
    refine h' j hjω ?_ (h1 ▸ h3)
    rwa [← encn_congr' hjω (fsq_congr hP hQ hjω h1)]

/-- If `P` and `Q` agree up to the exit `e` of `P`, and the first component of `P` is smaller at `e`, then `P`
is below `Q` up to the exit. -/
theorem tle_of_exit (hN : N ∈ (omega : V)) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (he : IsEx N (fsq P) e) (h : rst P e = rst Q e)
    (h' : app (fsq P) e ∈ app (fsq Q) e) : Tle κ N P Q := fun i hi hd hPQ => by
  have hs := mem_omega_subset he.1
  rcases (nat_subset_iff hi he.1).1 ((he.dm hN (fsq_mem hP) hi).1 hd) with h1 | rfl
  · left; rw [← hP.app_rst hs h1, h, hQ.app_rst hs h1]
  · rw [app_fsq hP hi, app_fsq hQ hi] at h'
    obtain ⟨a, b, ha, hb, h1⟩ := mem_prod.1 (hP.app_mem hi)
    obtain ⟨a', b', ha', hb', h2⟩ := mem_prod.1 (hQ.app_mem hi)
    rw [h1, h2, pfst_opair, pfst_opair] at h'
    rw [h1, h2]
    exact .inr (opair_mem_lexR.2 ⟨⟨⟨ha, hb⟩, ha', hb'⟩, .inl (opair_mem_memR.2 ⟨ha, ha', h'⟩)⟩)

/-- The amalgamation of the codes `σ` and `ψ` over a finite code of length `N`. The code `σ` gives the default
values, and it is embedded by `embR N h`. The code `ψ` is embedded by `embR N h'`. -/
noncomputable def mix₂ (N h h' σ ψ : V) : V := mix N h' (mix N h σ σ) ψ

@[defn] protected theorem DT.mix₂ {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) : DT fun c => mix₂ (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.mix₂; prove_def

section Mix

variable (hN : N ∈ (omega : V)) (hh : IsSh N h) (hh' : IsSh N h')
include hN hh hh'

theorem mix₂_mem (hσ : σ ∈ Rl V) (hψ : ψ ∈ Rl V) : mix₂ N h h' σ ψ ∈ Rl V :=
  mix_mem hN hh' (mix_mem hN hh hσ hσ) hψ

theorem app_mix₂_low (hj : j ∈ N) : app (mix₂ N h h' σ ψ) j = app σ j := by
  rw [mix₂, app_mix_low hN hh' hN hj, app_mix_low hN hh hN hj]

theorem app_mix₂_congr (hσ : σ ∈ Rl V) (hσ' : σ' ∈ Rl V) (hψ : ψ ∈ Rl V) (hψ' : ψ' ∈ Rl V)
    (hj : j ∈ (omega : V)) (h1 : ∀ i, i ∈ succ j → app σ i = app σ' i)
    (h2 : ∀ i, i ∈ j → app ψ i = app ψ' i) :
    app (mix₂ N h h' σ ψ) j = app (mix₂ N h h' σ' ψ') j :=
  app_mix_congr hN hh' hψ hψ' hj (app_mix_congr hN hh hσ hσ' hj (h1 j (mem_succ.2 (.inr rfl)))
    fun i hi => h1 i (mem_succ.2 (.inl hi))) h2

variable (hσ : σ ∈ Rl V) (hψ : ψ ∈ Rl V) (hσψ : ∀ i, i ∈ N → app σ i = app ψ i)
include hσ hψ hσψ

/-- A witness for the amalgamation comes from a witness for `σ` or from a witness for `ψ` that is smaller at
the exit. -/
theorem wtn_mix₂_cases (hP : Wtn S κ (mix₂ N h h' σ ψ) P) :
    (∃ Q, Wtn S κ σ Q ∧ Tle κ N Q P) ∨
    ∃ Q e, Wtn S κ ψ Q ∧ IsEx N (fsq Q) e ∧ rst Q e = rst P e ∧ app (fsq Q) e ∈ app (fsq P) e := by
  have h1 : ∀ i, i ∈ N → app (mix N h σ σ) i = app ψ i := fun i hi => by
    rw [app_mix_low hN hh hN hi, hσψ i hi]
  rcases wtn_mix_cases hN hN (Subset.refl _) hh' hψ h1 hP with h2 | ⟨Q, e, hQ, he, -, h3, -, h4⟩
  · left
    rcases wtn_mix_cases hN hN (Subset.refl _) hh hσ (fun _ _ => rfl) h2 with h2 | ⟨Q, e, hQ, he, -, h3, -, h4⟩
    · exact ⟨P, h2, .refl⟩
    · exact ⟨Q, hQ, tle_of_exit hN hQ.1 hP.1 he h3 h4⟩
  · exact .inr ⟨Q, e, hQ, he, h3, h4⟩

theorem mix₂_mem_stA (h1 : σ ∈ stA A) (h2 : ψ ∈ stA A) : mix₂ N h h' σ ψ ∈ stA A :=
  mix_mem_stA hN hN (Subset.refl _) hh' (mix_mem hN hh hσ hσ) hψ
    (fun i hi => by rw [app_mix_low hN hh hN hi, hσψ i hi])
    (mix_mem_stA hN hN (Subset.refl _) hh hσ hσ (fun _ _ => rfl) h1 h1) h2

omit hσ in
theorem mem_stA_of_mix₂ (h1 : mix₂ N h h' σ ψ ∈ stA A) : ψ ∈ stA A :=
  mem_stA_of_mix hN hN (Subset.refl _) hh' hψ
    (fun i hi => by rw [app_mix_low hN hh hN hi, hσψ i hi]) h1

omit hσ in
theorem gle_mix₂_right (hm : InDm N m) : Gle φ m ψ (mix₂ N h h' σ ψ) :=
  gle_mix hN hN (Subset.refl _) hh' hψ (fun i hi => by rw [app_mix_low hN hh hN hi, hσψ i hi]) hm

omit hψ hσψ in
theorem gle_mix₂_left (hd : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → app h i ≠ app h' j)
    (hm : InDm N m) : Gle φ m σ (mix₂ N h h' σ ψ) := by
  refine ⟨_, isLip_embR (N := N) hh, fun x k hx hk hxk => ?_⟩
  obtain ⟨e, he⟩ := exists_isEx hN hx
  have h2 : lpa (mix₂ N h h' σ ψ) (embR N h x) = lpa σ x := by
    rw [mix₂, lpa_mix_of_notMem hN hh' (embR_mem hh.func hx) fun y hy h3 => ?_,
      lpa_mix_embR hN hh hN (Subset.refl _) hσ (fun _ _ => rfl) hx]
    obtain ⟨e', he'⟩ := exists_isEx hN hy
    have h4 : e = e' := by
      have h5 := he'.embR hN hh' hy
      rw [h3] at h5
      exact (he.embR hN hh hx).unique h5 hN (embR_mem hh.func hx)
    subst h4
    refine hd _ _ ((mem_Rl.1 hx).app_mem he.1) ((mem_Rl.1 hy).app_mem he.1) ?_
    rw [← app_emb_of_isEx h he, ← app_emb_of_isEx h' he', h3]
  rw [app_lam hx, h2]
  refine ⟨?_, Subset.refl _⟩
  rw [← hxk] at hm ⊢
  have h1 := (he.dm hN hx hk).1 hm
  exact encn_congr' hk fun i hi => app_emb_of_ne h hN hx he (mem_omega_of_mem hk hi) fun h2 =>
    mem_irrefl e (h1 e (h2 ▸ hi))

end Mix

/-! ### The claims -/

theorem thS_mem (H : GmHyp A φ Θ l S κ) (hN : N ∈ (omega : V)) (hσ : σ ∈ stA A) : thS Θ N σ ∈ FinSeq l :=
  mem_FinSeq.2 ⟨N, hN, (isFn_lam _).isFunc fun m hm => by
    rw [app_lam hm]; exact H.mem m σ (mem_omega_of_mem hN hm) hσ⟩

theorem mem_omega_dom (hρ : ρ ∈ FinSeq (omega : V)) : dom ρ ∈ (omega : V) := by
  obtain ⟨n, hn, h⟩ := mem_FinSeq.1 hρ
  rwa [h.dom_eq]

/-- Every finite code has an extension in `A*`. -/
theorem GmHyp.exists_ext (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    ∃ σ, σ ∈ stA A ∧ rst σ (dom ρ) = ρ := by
  obtain ⟨k, hk, h⟩ := mem_FinSeq.1 hρ
  have hs := mem_omega_subset hk
  have hz : IsFunc (lam omega (app ρ)) omega (omega : V) := (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]
    by_cases h1 : i ∈ k
    · exact h.app_mem h1
    · rw [app_eq_empty_of_notMem (h.dom_eq.symm ▸ h1)]; exact empty_mem_omega
  obtain ⟨σ, hσ, h1⟩ := H.ext _ k (mem_Rl.2 hz) hk
  refine ⟨σ, hσ, ?_⟩
  rw [h.dom_eq, h1]
  exact (hz.rst hs).ext h fun i hi => by rw [hz.app_rst hs hi, app_lam (hs i hi)]

/-- The second player wins by copying the moves of the first player. -/
theorem GmHyp.sect_mem_gmM (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    sect l (thT A Θ l) ρ ∈ gmM A Θ l S κ ρ := by
  have hN := mem_omega_dom hρ
  refine mem_gmM.2 ⟨sect_subset, _, isLip_id, fun σ hσ h => ?_⟩
  rw [app_lam hσ]
  refine ⟨h, fun P hP => ⟨P, hP, .refl⟩, fun h1 => ⟨fun _ _ _ => Subset.refl _, ?_⟩⟩
  have h2 := thS_mem H hN h1
  exact mem_sect.2 ⟨h2, (mem_sep).2 ⟨opair_mem_prod.2 ⟨hρ, h2⟩, σ, dom ρ, h1, hN, by rw [h]⟩⟩

theorem GmHyp.empty_notMem_gmM (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    ∅ ∉ gmM A Θ l S κ ρ := fun h => by
  obtain ⟨-, f, -, h1⟩ := mem_gmM.1 h
  obtain ⟨σ, hσ, h2⟩ := H.exists_ext hρ
  exact notMem_empty _ ((h1 σ (mem_stA.1 hσ).1 h2).2.2 hσ).2

theorem gmM_up (h : X ∈ gmM A Θ l S κ ρ) (hXY : X ⊆ Y) (hY : Y ⊆ FinSeq l) : Y ∈ gmM A Θ l S κ ρ := by
  obtain ⟨-, f, hf, h1⟩ := mem_gmM.1 h
  exact mem_gmM.2 ⟨hY, f, hf, fun σ hσ h2 => ⟨(h1 σ hσ h2).1, (h1 σ hσ h2).2.1, fun h3 =>
    ⟨((h1 σ hσ h2).2.2 h3).1, hXY _ ((h1 σ hσ h2).2.2 h3).2⟩⟩⟩

/-- The payoff of the first player in the game `G_ρ(X)`. -/
noncomputable def gmP (A Θ S κ ρ X : V) : V := sep (Rl V) fun w => rst (evn w) (dom ρ) = ρ ∧
  (rst (odd w) (dom ρ) = ρ → ¬ Win A Θ S κ (dom ρ) X (evn w) (odd w))

@[defn] protected theorem DT.gmP {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => gmP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold DerivedModel.gmP; prove_def

theorem jn_mem_gmP (hσ : σ ∈ Rl V) (hτ : τ ∈ Rl V) : jn σ τ ∈ gmP A Θ S κ ρ X ↔ rst σ (dom ρ) = ρ ∧
    (rst τ (dom ρ) = ρ → ¬ Win A Θ S κ (dom ρ) X σ τ) := by
  rw [gmP, mem_sep, and_iff_right (jn_mem hσ hτ), evn_jn hσ hτ, odd_jn hσ hτ]

/-- **Claim 1.** If the first player wins `G_ρ(X)` with the strategy `C`, then the second player wins the game
for the complement. The answer `τ` to `σ` amalgamates `σ` and `C(τ)`. -/
theorem GmHyp.gmM_dich (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) (hX : X ⊆ FinSeq l) :
    X ∈ gmM A Θ l S κ ρ ∨ FinSeq l \ X ∈ gmM A Θ l S κ ρ := by
  have hN := mem_omega_dom hρ
  obtain ⟨N, hNe⟩ : ∃ N, N = dom ρ := ⟨_, rfl⟩
  rw [← hNe] at hN
  rcases (H.ad (gmP A Θ S κ ρ X) fun _ h => ((mem_sep).1 h).1).lip with ⟨C, hC, hC1⟩ | ⟨f, hf, h1⟩
  · right
    have hC2 : ∀ τ, τ ∈ Rl V → app C τ ∈ Rl V := fun τ hτ => hC.1.app_mem hτ
    obtain ⟨h, h', hh, hh', hd⟩ := exists_isSh_pair hN
    obtain ⟨f, hf, hfix⟩ := exists_isLip_fix (G := fun σ τ => mix₂ N h h' σ (app C τ))
      (fun σ τ hσ hτ => mix₂_mem hN hh hh' hσ (hC2 τ hτ))
      (fun σ σ' τ τ' k hσ hσ' hτ hτ' hk h1 h2 => app_mix₂_congr hN hh hh' hσ hσ' (hC2 τ hτ) (hC2 τ' hτ') hk h1
        fun i hi => (rst_real_iff (hC2 τ hτ) (hC2 τ' hτ') (succ_mem_omega hk)).1
          (hC.2 τ τ' k hτ hτ' hk ((rst_real_iff hτ hτ' hk).2 h2)) i (mem_succ.2 (.inl hi)))
    refine mem_gmM.2 ⟨fun _ h => (mem_sdiff.1 h).1, f, hf, fun σ hσ hσρ => ?_⟩
    have hτ := hf.1.app_mem hσ
    have h2 := hfix σ hσ
    obtain ⟨τ, hτe⟩ : ∃ τ, τ = app f σ := ⟨_, rfl⟩
    rw [← hτe] at hτ h2 ⊢
    obtain ⟨ψ, hψe⟩ : ∃ ψ, ψ = app C τ := ⟨_, rfl⟩
    have hψ : ψ ∈ Rl V := hψe ▸ hC2 τ hτ
    have h3 := (jn_mem_gmP (hC2 τ hτ) hτ).1 (hC1 τ hτ)
    rw [← hψe] at h2 h3
    rw [← hNe] at h3 hσρ ⊢
    have h4 : rst τ N = ρ := by
      rw [← hσρ]; exact (rst_real_iff hτ hσ hN).2 fun i hi => by rw [h2, app_mix₂_low hN hh hh' hi]
    have h5 := h3.2 h4
    have hσψ : ∀ i, i ∈ N → app σ i = app ψ i := (rst_real_iff hσ hψ hN).1 (hσρ.trans h3.1.symm)
    -- a leftmost witness for `τ` comes from `σ`
    have h6 : ∀ P, Wtn S κ τ P → (∀ Q, Wtn S κ τ Q → Lle κ P Q) → ∃ Q, Wtn S κ σ Q ∧ Tle κ N Q P := by
      intro P hP hP1
      rcases wtn_mix₂_cases hN hh hh' hσ hψ hσψ (h2 ▸ hP) with h6 | ⟨Q, e, hQ, he, h7, h8⟩
      · exact h6
      · refine (h5 ⟨fun R hR => ⟨Q, hQ, (tle_of_exit hN hQ.1 hP.1 he h7 h8).trans_lle H.ordS hN hQ.1 hP.1 hR.1
          (hP1 R hR)⟩, fun h9 => ((H.mem_stA_iff hψ).1 h9 ⟨Q, hQ⟩).elim⟩).elim
    have h7 : ∀ P, Wtn S κ τ P → ∃ Q, Wtn S κ σ Q ∧ Tle κ N Q P := fun P hP => by
      obtain ⟨P0, hP0, h8⟩ := exists_leftmost_wtn H.ordS hτ ⟨P, hP⟩
      obtain ⟨Q, hQ, h9⟩ := h6 P0 hP0 h8
      exact ⟨Q, hQ, h9.trans_lle H.ordS hN hQ.1 hP0.1 hP.1 (h8 P hP)⟩
    refine ⟨h4, h7, fun hσA => ?_⟩
    have hτA : τ ∈ stA A := (H.mem_stA_iff hτ).2 fun ⟨P, hP⟩ => by
      obtain ⟨Q, hQ, -⟩ := h7 P hP
      exact (H.mem_stA_iff hσ).1 hσA ⟨Q, hQ⟩
    have hψA : ψ ∈ stA A := mem_stA_of_mix₂ hN hh hh' hψ hσψ (h2 ▸ hτA)
    refine ⟨fun m hm hmN => (H.le_iff m σ τ hm hσA hτA).2 (h2 ▸ gle_mix₂_left hN hh hh' hσ hd hmN),
      mem_sdiff.2 ⟨thS_mem H hN hτA, fun h8 => h5 ⟨fun P hP => ((H.mem_stA_iff hτ).1 hτA ⟨P, hP⟩).elim,
        fun _ => ⟨fun m hm hmN => (H.le_iff m ψ τ hm hψA hτA).2
          (h2 ▸ gle_mix₂_right hN hh hh' hψ hσψ hmN), h8⟩⟩⟩⟩
  · left
    refine mem_gmM.2 ⟨hX, f, hf, fun σ hσ hσρ => ?_⟩
    have h2 := h1 σ hσ
    rw [jn_mem_gmP hσ (hf.1.app_mem hσ), and_iff_right hσρ] at h2
    exact by_contra fun h3 => h2 fun h4 h5 => h3 ⟨h4, h5⟩

/-- **Claim 2**, for two sets. The answer `τ` to `σ` amalgamates the answers of the two strategies to the
amalgamation of `σ` and `τ`. -/
theorem GmHyp.gmM_inter (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) (hX : X ∈ gmM A Θ l S κ ρ)
    (hY : Y ∈ gmM A Θ l S κ ρ) : X ∩ Y ∈ gmM A Θ l S κ ρ := by
  have hN := mem_omega_dom hρ
  obtain ⟨N, hNe⟩ : ∃ N, N = dom ρ := ⟨_, rfl⟩
  obtain ⟨hXl, f₀, hf₀, hX1⟩ := mem_gmM.1 hX
  obtain ⟨-, f₁, hf₁, hY1⟩ := mem_gmM.1 hY
  rw [← hNe] at hN hX1 hY1
  obtain ⟨h, h', hh, hh', hd⟩ := exists_isSh_pair hN
  have hm := fun {σ τ : V} (hσ : σ ∈ Rl V) (hτ : τ ∈ Rl V) => mix₂_mem hN hh hh' hσ hτ
  have hm₀ := fun {σ τ : V} (hσ : σ ∈ Rl V) (hτ : τ ∈ Rl V) => hf₀.1.app_mem (hm hσ hτ)
  have hm₁ := fun {σ τ : V} (hσ : σ ∈ Rl V) (hτ : τ ∈ Rl V) => hf₁.1.app_mem (hm hσ hτ)
  obtain ⟨f, hf, hfix⟩ := exists_isLip_fix
    (G := fun σ τ => mix₂ N h h' (app f₀ (mix₂ N h h' σ τ)) (app f₁ (mix₂ N h h' σ τ)))
    (fun σ τ hσ hτ => hm (hm₀ hσ hτ) (hm₁ hσ hτ))
    (fun σ σ' τ τ' k hσ hσ' hτ hτ' hk h1 h2 => by
      have hk' := succ_mem_omega hk
      have h3 : rst (mix₂ N h h' σ τ) (succ k) = rst (mix₂ N h h' σ' τ') (succ k) :=
        (rst_real_iff (hm hσ hτ) (hm hσ' hτ') hk').2 fun i hi => by
          have h4 : ∀ j, j ∈ i → j ∈ k := fun j hj => (mem_succ.1 hi).elim
            (fun h5 => (isOrd_of_mem_omega hk).trans hj h5) fun h5 => h5 ▸ hj
          exact app_mix₂_congr hN hh hh' hσ hσ' hτ hτ' (mem_omega_of_mem hk' hi) (fun j hj =>
            h1 j ((mem_succ.1 hj).elim (fun h5 => mem_succ.2 (.inl (h4 j h5))) fun h5 => h5 ▸ hi))
            fun j hj => h2 j (h4 j hj)
      exact app_mix₂_congr hN hh hh' (hm₀ hσ hτ) (hm₀ hσ' hτ') (hm₁ hσ hτ) (hm₁ hσ' hτ') hk
        ((rst_real_iff (hm₀ hσ hτ) (hm₀ hσ' hτ') hk').1 (hf₀.2 _ _ _ (hm hσ hτ) (hm hσ' hτ') hk' h3))
        fun i hi => (rst_real_iff (hm₁ hσ hτ) (hm₁ hσ' hτ') hk').1
          (hf₁.2 _ _ _ (hm hσ hτ) (hm hσ' hτ') hk' h3) i (mem_succ.2 (.inl hi)))
  refine mem_gmM.2 ⟨fun z hz => hXl z (mem_inter.1 hz).1, f, hf, fun σ hσ hσρ => ?_⟩
  have hτ := hf.1.app_mem hσ
  have h2 := hfix σ hσ
  obtain ⟨τ, hτe⟩ : ∃ τ, τ = app f σ := ⟨_, rfl⟩
  rw [← hτe] at hτ h2 ⊢
  obtain ⟨ϕ, hϕe⟩ : ∃ ϕ, ϕ = mix₂ N h h' σ τ := ⟨_, rfl⟩
  have hϕ : ϕ ∈ Rl V := hϕe ▸ hm hσ hτ
  rw [← hNe] at hσρ ⊢
  have h3 : rst ϕ N = ρ := by
    rw [← hσρ]; exact (rst_real_iff hϕ hσ hN).2 fun i hi => by rw [hϕe, app_mix₂_low hN hh hh' hi]
  obtain ⟨h4, hW₀⟩ := hX1 ϕ hϕ h3
  obtain ⟨h5, hW₁⟩ := hY1 ϕ hϕ h3
  have hψ₀ := hf₀.1.app_mem hϕ
  have hψ₁ := hf₁.1.app_mem hϕ
  rw [← hϕe] at h2
  obtain ⟨ψ₀, he₀⟩ : ∃ ψ, ψ = app f₀ ϕ := ⟨_, rfl⟩
  obtain ⟨ψ₁, he₁⟩ : ∃ ψ, ψ = app f₁ ϕ := ⟨_, rfl⟩
  rw [← he₀] at h2 h4 hW₀ hψ₀
  rw [← he₁] at h2 h5 hW₁ hψ₁
  have h01 : ∀ i, i ∈ N → app ψ₀ i = app ψ₁ i := (rst_real_iff hψ₀ hψ₁ hN).1 (h4.trans h5.symm)
  have h6 : rst τ N = ρ := by
    rw [← h4]; exact (rst_real_iff hτ hψ₀ hN).2 fun i hi => by rw [h2, app_mix₂_low hN hh hh' hi]
  have hστ : ∀ i, i ∈ N → app σ i = app τ i := (rst_real_iff hσ hτ hN).1 (hσρ.trans h6.symm)
  have ht := fun {P Q R : V} (hP : IsFunc P omega (prod omega κ)) (hQ : IsFunc Q omega (prod omega κ))
    (hR : IsFunc R omega (prod omega κ)) => Tle.trans (N := N) H.ordS hN hP hQ hR
  -- a witness for `τ` is not smaller than some witness for `ϕ`
  have h7 : ∀ P, Wtn S κ τ P → ∃ R, Wtn S κ ϕ R ∧ Tle κ N R P := by
    intro P hP
    rcases wtn_mix₂_cases hN hh hh' hψ₀ hψ₁ h01 (h2 ▸ hP) with ⟨Q, hQ, h7⟩ | ⟨Q, e, hQ, he, h7, h8⟩
    · obtain ⟨R, hR, h8⟩ := hW₀.1 Q hQ
      exact ⟨R, hR, ht hR.1 hQ.1 hP.1 h8 h7⟩
    · obtain ⟨R, hR, h9⟩ := hW₁.1 Q hQ
      exact ⟨R, hR, ht hR.1 hQ.1 hP.1 h9 (tle_of_exit hN hQ.1 hP.1 he h7 h8)⟩
  have h8 : ∀ P, Wtn S κ τ P → ∃ Q, Wtn S κ σ Q ∧ Tle κ N Q P := by
    intro P hP
    obtain ⟨P0, hP0, h8⟩ := exists_leftmost_wtn H.ordS hτ ⟨P, hP⟩
    obtain ⟨R, hR, h9⟩ := h7 P0 hP0
    rcases wtn_mix₂_cases hN hh hh' hσ hτ hστ (hϕe ▸ hR) with ⟨Q, hQ, h10⟩ | ⟨Q, e, hQ, he, h10, h11⟩
    · exact ⟨Q, hQ, (ht hQ.1 hR.1 hP0.1 h10 h9).trans_lle H.ordS hN hQ.1 hP0.1 hP.1 (h8 P hP)⟩
    · have h12 := h9.trans_lle H.ordS hN hR.1 hP0.1 hQ.1 (h8 Q hQ) e he.1
        (by rw [← encn_congr' he.1 (fsq_congr hQ.1 hR.1 he.1 h10)]; exact he.2.1) h10.symm
      have h13 := h12.subset_fst (hQ.1.app_mem he.1)
      rw [← app_fsq hR.1 he.1, ← app_fsq hQ.1 he.1] at h13
      exact (mem_irrefl _ (h13 _ h11)).elim
  refine ⟨h6, h8, fun hσA => ?_⟩
  have hτA : τ ∈ stA A := (H.mem_stA_iff hτ).2 fun ⟨P, hP⟩ => by
    obtain ⟨Q, hQ, -⟩ := h8 P hP
    exact (H.mem_stA_iff hσ).1 hσA ⟨Q, hQ⟩
  have hϕA : ϕ ∈ stA A := hϕe ▸ mix₂_mem_stA hN hh hh' hσ hτ hστ hσA hτA
  have hψ₀A : ψ₀ ∈ stA A := (H.mem_stA_iff hψ₀).2 fun ⟨P, hP⟩ => by
    obtain ⟨Q, hQ, -⟩ := hW₀.1 P hP
    exact (H.mem_stA_iff hϕ).1 hϕA ⟨Q, hQ⟩
  have hψ₁A : ψ₁ ∈ stA A := mem_stA_of_mix₂ hN hh hh' hψ₁ h01 (h2 ▸ hτA)
  have hτϕ : ∀ m, m ∈ (omega : V) → InDm N m → app (app Θ m) τ ⊆ app (app Θ m) ϕ := fun m hm hmN =>
    (H.le_iff m τ ϕ hm hτA hϕA).2 (hϕe ▸ gle_mix₂_right hN hh hh' hτ hστ hmN)
  have h₀ : ∀ m, m ∈ (omega : V) → InDm N m → app (app Θ m) ψ₀ ⊆ app (app Θ m) τ := fun m hm hmN =>
    (H.le_iff m ψ₀ τ hm hψ₀A hτA).2 (h2 ▸ gle_mix₂_left hN hh hh' hψ₀ hd hmN)
  have h₁ : ∀ m, m ∈ (omega : V) → InDm N m → app (app Θ m) ψ₁ ⊆ app (app Θ m) τ := fun m hm hmN =>
    (H.le_iff m ψ₁ τ hm hψ₁A hτA).2 (h2 ▸ gle_mix₂_right hN hh hh' hψ₁ h01 hmN)
  refine ⟨fun m hm hmN => Subset.trans ((H.le_iff m σ ϕ hm hσA hϕA).2
    (hϕe ▸ gle_mix₂_left hN hh hh' hσ hd hmN))
      (Subset.trans ((hW₀.2 hϕA).1 m hm hmN) (h₀ m hm hmN)), mem_inter.2 ⟨?_, ?_⟩⟩
  · have h9 : thS Θ N τ = thS Θ N ψ₀ := lam_congr fun m hmN =>
      Subset.antisymm (Subset.trans (hτϕ m (mem_omega_of_mem hN hmN) (.inr hmN))
        ((hW₀.2 hϕA).1 m (mem_omega_of_mem hN hmN) (.inr hmN))) (h₀ m (mem_omega_of_mem hN hmN) (.inr hmN))
    rw [h9]; exact (hW₀.2 hϕA).2
  · have h9 : thS Θ N τ = thS Θ N ψ₁ := lam_congr fun m hmN =>
      Subset.antisymm (Subset.trans (hτϕ m (mem_omega_of_mem hN hmN) (.inr hmN))
        ((hW₁.2 hϕA).1 m (mem_omega_of_mem hN hmN) (.inr hmN))) (h₁ m (mem_omega_of_mem hN hmN) (.inr hmN))
    rw [h9]; exact (hW₁.2 hϕA).2

theorem GmHyp.isUltOn_gmM (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    IsUltOn (FinSeq l) (gmM A Θ l S κ ρ) where
  sub _ hZ := (mem_gmM.1 hZ).1
  up _ _ hZ h1 h2 := gmM_up hZ h1 h2
  inter _ _ hZ hZ' := H.gmM_inter hρ hZ hZ'
  dich _ hZ := H.gmM_dich hρ hZ
  ne := H.empty_notMem_gmM hρ

end DerivedModel
