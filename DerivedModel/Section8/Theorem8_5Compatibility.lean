module

public import DerivedModel.Section8.Theorem8_5Witness

/-!
# The homogeneity measures are compatible

Claim 3 in the proof of Theorem 1.1 of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is
homogeneous*, for Theorem 8.5 of J. R. Steel, *The derived model theorem*: if `ρ ↾ k` is an initial segment of
the finite code `ρ`, then `μ_ρ` projects to `μ_{ρ ↾ k}`.

Let `f` be a winning strategy of the second player in the game for `ρ ↾ k`. In the game for `ρ` the second player
answers `σ` by the amalgamation `mix k h σ (f σ)`, where `h` has its values above the length of `ρ`.

* `exists_wtn_lle_mix`: if each witness for the embedded code `b` is above a witness for the default code `d`, up to
  the exit from the domain, then each witness for the amalgamation is above a witness for `d`.
* `gle_of_mix`: the amalgamation is below `b` in the relations `Gle φ m` for the elements `m` of the domain of
  `ρ ↾ k`, if `d` is below `b` in these relations.
* `gle_mix_of_notInDm`: `d` is below the amalgamation in the relations `Gle φ m` for the numbers `m < dom ρ` that
  are not in the domain of `ρ ↾ k`.
* `GmHyp.gmM_coh`: Claim 3.

Departure from the source: the authors' preprint of December 2, 2002 uses on p. 10 that
`θ_u(σ) ≤ θ_u(τ)` implies that for every `i` there is `j` with `θ_{u⌢i}(σ) ≤ θ_{u⌢j}(τ)` (p. 3). This
implication fails, because the game for `u⌢i` has a finer norm in its payoff. Here the strategy for the game
at `u` is given directly (`gle_of_mix`): the second player copies the moves of the first player until the run
leaves the domain of `ρ ↾ k`, and then uses the inverse of the embedding, or a winning strategy at the node at
which the run leaves the domain.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]
  {A φ Θ l S κ N N' P X b d e h i k m v x y y' ρ σ τ : V}

/-! ### The inverse of the embedding -/

/-- The real `x` with the digit `e` replaced by `v`. -/
theorem exists_replace_digit (hx : x ∈ Rl V) (he : e ∈ (omega : V)) (hv : v ∈ (omega : V)) :
    ∃ z, z ∈ Rl V ∧ app z e = v ∧ ∀ i, i ∈ (omega : V) → i ≠ e → app z i = app x i := by
  obtain ⟨z, hz, h⟩ := exists_fn_of_unique (R := fun i w => (i = e ∧ w = v) ∨ (i ≠ e ∧ w = app x i)) (omega : V)
    (fun i _ => (em (i = e)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩)
    (fun i _ v v' h7 h8 => by
      rcases h7 with ⟨h7, rfl⟩ | ⟨h7, rfl⟩ <;> rcases h8 with ⟨h8, rfl⟩ | ⟨h8, rfl⟩
      exacts [rfl, (h8 h7).elim, (h7 h8).elim, rfl]) (by prove_def)
  have h1 : app z e = v := ((h e he).resolve_right fun h => h.1 rfl).2
  have h2 : ∀ i, i ∈ (omega : V) → i ≠ e → app z i = app x i := fun i hi hie =>
    ((h i hi).resolve_left fun h => hie h.1).2
  refine ⟨z, mem_Rl.2 (hz.isFunc fun i hi => ?_), h1, h2⟩
  by_cases h3 : i = e
  · rw [h3, h1]; exact hv
  · rw [h2 i hi h3]; exact (mem_Rl.1 hx).app_mem hi

section Shift

variable (hN : N ∈ (omega : V)) (hh : IsSh N' h)
include hN hh

theorem embR_injective (hy : y ∈ Rl V) (hy' : y' ∈ Rl V) (h1 : embR N h y = embR N h y') : y = y' := by
  obtain ⟨e, he⟩ := exists_isEx hN hy
  refine Rl_ext hy hy' fun i hi => ?_
  rcases nat_mem_or_subset he.1 (succ_mem_omega hi) with h2 | h2
  · exact (embR_inj_on hN hh hy hy' he (succ_mem_omega hi) h2 fun j _ => by rw [h1]).2 i (mem_succ.2 (.inr rfl))
  · exact (embR_inj_on hN hh hy hy' he (succ_mem_omega he.1) (mem_succ.2 (.inr rfl)) fun j _ => by rw [h1]).2 i
      (mem_succ.2 (.inl (h2 i (mem_succ.2 (.inr rfl)))))

/-- The digits up to `k` of a value of the embedding determine the digits up to `k` of the argument, if `k` is not
before the exit. -/
theorem exists_embR_congr (hy : y ∈ Rl V) (he : IsEx N y e) (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) (hek : e ⊆ k)
    (h1 : ∀ i, i ∈ succ k → app (embR N h y) i = app x i) :
    ∃ z, z ∈ Rl V ∧ embR N h z = x ∧ app z k = app y k := by
  obtain ⟨z, hz, h2, h3⟩ := exists_replace_digit hx he.1 ((mem_Rl.1 hy).app_mem he.1)
  have h4 : ∀ i, i ∈ succ k → app y i = app z i := fun i hi => by
    have hi' := mem_omega_of_mem (succ_mem_omega hk) hi
    by_cases h5 : i = e
    · rw [h5, h2]
    · rw [h3 i hi' h5, ← h1 i hi, app_emb_of_ne h hN hy he hi' h5]
  have hek' : e ∈ succ k := mem_succ.2 ((nat_subset_iff he.1 hk).1 hek)
  have h5 : IsEx N z e := he.congr fun i hi => h4 i ((mem_succ.1 hi).elim
    (fun h => mem_succ.2 (.inl (hek i h))) fun h => h ▸ hek')
  refine ⟨z, hz, Rl_ext (embR_mem hh.func hz) hx fun i hi => ?_, (h4 k (mem_succ.2 (.inr rfl))).symm⟩
  by_cases h6 : i = e
  · subst h6; rw [app_emb_of_isEx h h5, h2, ← h1 i hek', app_emb_of_isEx h he]
  · rw [app_emb_of_ne h hN hz h5 hi h6, h3 i hi h6]

end Shift

/-! ### The amalgamation and the embedded code -/

section Mix

variable (hN : N ∈ (omega : V)) (hN' : N' ∈ (omega : V)) (hNN : N ⊆ N') (hh : IsSh N' h)
include hN hN' hNN hh

/-- **The amalgamation is below the embedded code.** Let the default code `d` be below the code `b` in the relations
`Gle φ m` for all elements `m` of the domain. Then the amalgamation is below `b` in these relations. The second
player copies the moves of the first player up to the exit `e` from the domain. If the run is in the range of the
embedding, then the answer is its inverse image. If not, then the second player uses a winning strategy at the node
`x ↾ e` for the codes `d` and `b`. -/
theorem gle_of_mix (hmono : ∀ m k u v, m ∈ (omega : V) → k ∈ (omega : V) → m ⊆ k → u ∈ A → v ∈ A →
      app (app φ k) u ⊆ app (app φ k) v → app (app φ m) u ⊆ app (app φ m) v)
    (hd : d ∈ stA A) (hb : b ∈ stA A) (hdb : ∀ i, i ∈ N → app d i = app b i)
    (h1 : ∀ m, InDm N m → Gle φ m d b) (hmN : InDm N m) : Gle φ m (mix N h d b) b := by
  have hdR := (mem_stA.1 hd).1
  have hbR := (mem_stA.1 hb).1
  have hs : ∀ {k : V}, k ∈ succ k := mem_succ.2 (.inr rfl)
  -- the winning strategies at the elements of the domain
  obtain ⟨g, -, hg⟩ := exists_fn_of_mem_omega (R := fun j f => InDm N j → IsLip f ∧ ∀ x k, x ∈ Rl V →
      k ∈ (omega : V) → encn x k = j → encn (app f x) k = j ∧
        app (app φ j) (lpa d x) ⊆ app (app φ j) (lpa b (app f x)))
    (succ_mem_omega hN) (fun j _ => by
      by_cases h2 : InDm N j
      · obtain ⟨f, hf⟩ := h1 j h2; exact ⟨f, fun _ => hf⟩
      · exact ⟨∅, fun h3 => (h2 h3).elim⟩) (by prove_def)
  replace hg : ∀ j, InDm N j → IsLip (app g j) ∧ ∀ x k, x ∈ Rl V →
      k ∈ (omega : V) → encn x k = j → encn (app (app g j) x) k = j ∧
        app (app φ j) (lpa d x) ⊆ app (app φ j) (lpa b (app (app g j) x)) := fun j hj => by
    refine hg j ?_ hj
    rcases hj with rfl | hj
    · exact empty_mem_succ hN
    · exact mem_succ.2 (.inl hj)
  -- the strategy for the amalgamation
  obtain ⟨F, hF, hF'⟩ := exists_fn_of_unique (R := fun x y => (y ∈ Rl V ∧ embR N h y = x) ∨
      ((∀ y', y' ∈ Rl V → embR N h y' ≠ x) ∧ ∃ e, IsEx N x e ∧ y = app (app g (encn x e)) x)) (Rl V)
    (fun x hx => by
      by_cases h2 : ∃ y, y ∈ Rl V ∧ embR N h y = x
      · obtain ⟨y, h2⟩ := h2; exact ⟨y, .inl h2⟩
      · obtain ⟨e, he⟩ := exists_isEx hN hx
        exact ⟨_, .inr ⟨fun y hy h3 => h2 ⟨y, hy, h3⟩, e, he, rfl⟩⟩)
    (fun x hx y y' h2 h3 => by
      rcases h2 with ⟨h2, h4⟩ | ⟨h2, e, he, rfl⟩ <;> rcases h3 with ⟨h3, h5⟩ | ⟨h3, e', he', rfl⟩
      · exact embR_injective hN hh h2 h3 (h4.trans h5.symm)
      · exact (h3 y h2 h4).elim
      · exact (h2 y' h3 h5).elim
      · rw [he.unique he' hN hx]) (by prove_def)
  have hFR : ∀ x, x ∈ Rl V → app F x ∈ Rl V := fun x hx => by
    rcases hF' x hx with ⟨h2, -⟩ | ⟨-, e, he, h2⟩
    · exact h2
    · rw [h2]; exact (hg _ he.2.1).1.1.app_mem hx
  have hlow : ∀ x e i, x ∈ Rl V → IsEx N x e → i ∈ e → app (app F x) i = app x i := fun x e i hx he hi => by
    rcases hF' x hx with ⟨h2, h3⟩ | ⟨-, e', he', h2⟩
    · obtain ⟨e', he'⟩ := exists_isEx hN h2
      have h4 := he'.embR hN hh h2
      rw [h3] at h4
      obtain rfl := he.unique h4 hN hx
      have h5 := app_emb_of_ne h hN h2 he' (mem_omega_of_mem he.1 hi) fun h => mem_irrefl i (h.symm ▸ hi)
      rw [h3] at h5; exact h5.symm
    · obtain rfl := he.unique he' hN hx
      have h3 := ((hg _ he.2.1).2 x e hx he.1 rfl).1
      rw [← h2] at h3
      exact (rst_real_iff (hFR x hx) hx he.1).1 (encn_inj (hFR x hx) hx he.1 he.1 h3).2 i hi
  refine ⟨F, isLip_of_digits (hF.isFunc hFR) fun x x' k hx hx' hk h2 => ?_, fun x k hx hk hxk => ?_⟩
  · obtain ⟨e, he⟩ := exists_isEx hN hx
    have h3 := (rst_real_iff hx hx' (succ_mem_omega hk)).1 h2
    rcases nat_mem_or_subset hk he.1 with hke | hek
    · -- before the exit
      have h4 : InDm N (encn x' (succ k)) := by
        rw [← encn_congr' (succ_mem_omega hk) h3, he.dm hN hx (succ_mem_omega hk)]
        exact fun z hz => (mem_succ.1 hz).elim (subset_of_mem_nat he.1 hke z) fun h => h ▸ hke
      obtain ⟨e', he'⟩ := exists_isEx hN hx'
      rw [hlow x e k hx he hke, hlow x' e' k hx' he' ((he'.dm hN hx' (succ_mem_omega hk)).1 h4 k hs), h3 k hs]
    · have he' : IsEx N x' e := he.congr fun i hi => h3 i ((mem_succ.1 hi).elim
        (fun h => mem_succ.2 (.inl (hek i h))) fun h => h ▸ mem_succ.2 ((nat_subset_iff he.1 hk).1 hek))
      -- the inverse images agree
      have key : ∀ x x' y, x ∈ Rl V → x' ∈ Rl V → IsEx N x e → (∀ i, i ∈ succ k → app x i = app x' i) →
          y ∈ Rl V → embR N h y = x → ∃ z, z ∈ Rl V ∧ embR N h z = x' ∧ app z k = app y k :=
        fun x x' y hx hx' he h3 hy h4 => by
          obtain ⟨e₁, he₁⟩ := exists_isEx hN hy
          have h5 := he₁.embR hN hh hy
          rw [h4] at h5
          obtain rfl := he.unique h5 hN hx
          exact exists_embR_congr hN hh hy he₁ hx' hk hek fun i hi => by rw [h4]; exact h3 i hi
      rcases hF' x hx with ⟨h4, h5⟩ | ⟨h4, e₁, he₁, h5⟩
      · obtain ⟨z, hz, h6, h7⟩ := key x x' _ hx hx' he h3 h4 h5
        rcases hF' x' hx' with ⟨h8, h9⟩ | ⟨h8, -⟩
        · rw [embR_injective hN hh h8 hz (h9.trans h6.symm), h7]
        · exact (h8 z hz h6).elim
      · obtain rfl := he.unique he₁ hN hx
        rcases hF' x' hx' with ⟨h8, h9⟩ | ⟨h8, e₂, he₂, h9⟩
        · obtain ⟨z, hz, h6, -⟩ := key x' x _ hx' hx he' (fun i hi => (h3 i hi).symm) h8 h9
          exact (h4 z hz h6).elim
        · obtain rfl := he'.unique he₂ hN hx'
          have h10 : encn x e = encn x' e := encn_congr' he.1 fun i hi => h3 i (mem_succ.2 (.inl (hek i hi)))
          rw [h5, h9, ← h10]
          have hL := (hg _ he.2.1).1
          exact (rst_real_iff (hL.1.app_mem hx) (hL.1.app_mem hx') (succ_mem_omega hk)).1
            (hL.2 _ _ _ hx hx' (succ_mem_omega hk) h2) k hs
  · obtain ⟨e, he⟩ := exists_isEx hN hx
    rw [← hxk] at hmN
    have hke := (he.dm hN hx hk).1 hmN
    refine ⟨by rw [encn_congr' hk fun i hi => hlow x e i hx he (hke i hi), hxk], ?_⟩
    rcases hF' x hx with ⟨h2, h3⟩ | ⟨h2, e', he', h3⟩
    · have h4 := lpa_mix_embR hN hh hN' hNN hbR hdb h2
      rw [h3] at h4
      rw [h4]; exact Subset.refl _
    · obtain rfl := he.unique he' hN hx
      rw [lpa_mix_of_notMem hN hh hx h2]
      have h4 := ((hg _ he.2.1).2 x e hx he.1 rfl).2
      rw [← h3] at h4
      rw [← hxk]
      exact hmono _ _ _ _ (encn_mem hx hk) (encn_mem hx he.1) (encn_subset_encn hx he.1 hk hke)
        ((mem_stA.1 hd).2 x hx) ((mem_stA.1 hb).2 _ (hFR x hx)) h4

omit hNN in
/-- **The default code is below the amalgamation** in the relations `Gle φ m` for the numbers `m < N'` that are not in
the domain. The second player copies the moves of the first player. The payoff for `ρ` asks for this inequality, and
p. 10 of the preprint does not mention it. -/
theorem gle_mix_of_notInDm (hmN : ¬ InDm N m) (hm : m ∈ N') : Gle φ m d (mix N h d b) := by
  refine ⟨_, isLip_id, fun x k hx hk hxk => ?_⟩
  rw [app_lam hx]
  refine ⟨hxk, ?_⟩
  rw [lpa_mix_of_notMem hN hh hx fun y hy h1 => ?_]
  · exact Subset.refl _
  · obtain ⟨e, he⟩ := exists_isEx hN hy
    have h2 := he.embR hN hh hy
    rw [h1] at h2
    have hek : e ∈ k := (nat_mem_or_subset he.1 hk).resolve_right fun h3 =>
      hmN (hxk ▸ (h2.dm hN hx hk).2 h3)
    have h3 := digit_mem_encn hx hk hek
    rw [hxk, ← h1, app_emb_of_isEx h he] at h3
    exact mem_irrefl _ (hh.le _ ((mem_Rl.1 hy).app_mem he.1) _ ((isOrd_of_mem_omega hN').trans h3 hm))

/-- **Witnesses for the amalgamation.** If each witness for `b` is above a witness for `d` up to the exit from the
domain, then each witness for the amalgamation is above a witness for `d`. -/
theorem exists_wtn_lle_mix (hκ : IsOrd κ) (hb : b ∈ Rl V) (hdb : ∀ i, i ∈ N → app d i = app b i)
    (h1 : ∀ P, Wtn S κ b P → ∃ Q, Wtn S κ d Q ∧ Tle κ N Q P) (hP : Wtn S κ (mix N h d b) P) :
    ∃ Q, Wtn S κ d Q ∧ Lle κ Q P := by
  rcases wtn_mix_cases hN hN' hNN hh hb hdb hP with h2 | ⟨P', e, hP', he, -, h3, h4, h5⟩
  · exact ⟨P, h2, fun _ _ _ => .inl rfl⟩
  obtain ⟨Q, hQ, h6⟩ := h1 P' hP'
  refine ⟨Q, hQ, fun i hi h7 => ?_⟩
  have hD : ∀ i, i ∈ (omega : V) → i ⊆ e → rst Q i = rst P' i → Ple κ (app Q i) (app P' i) := fun i hi hie h8 => by
    refine h6 i hi ?_ h8
    rw [encn_congr' hi (fsq_congr hQ.1 hP'.1 hi h8)]
    exact (he.dm hN (fsq_mem hP'.1) hi).2 hie
  -- at the exit the pair of `P'` is strictly smaller
  have h8 : app P' e ≠ app P e := fun h9 => by
    rw [app_fsq hP'.1 he.1, app_fsq hP.1 he.1, h9] at h5; exact mem_irrefl _ h5
  have h9 : Ple κ (app P' e) (app P e) := by
    rw [← zpS_fsq_snq hP'.1, ← zpS_fsq_snq hP.1, app_zpS _ _ he.1, app_zpS _ _ he.1, h4]
    exact ple_of_subset ((mem_Rl.1 (fsq_mem hP'.1)).app_mem he.1) ((mem_Rl.1 (fsq_mem hP.1)).app_mem he.1)
      (hP.isFunc_snq.app_mem he.1) (subset_of_mem_nat ((mem_Rl.1 (fsq_mem hP.1)).app_mem he.1) h5)
  have hω := fun {P : V} (hP : IsFunc P omega (prod omega κ)) => hP.app_mem he.1
  rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega he.1) with h10 | rfl | h10
  · have h11 : app P' i = app P i := by
      rw [← hP'.1.app_rst (mem_omega_subset he.1) h10, h3, hP.1.app_rst (mem_omega_subset he.1) h10]
    have h12 := subset_of_mem_nat he.1 h10
    rw [← h11]
    exact hD i hi h12 (h7.trans (rst_eq_of_subset h12 h3).symm)
  · exact (hD i hi (Subset.refl _) (h7.trans h3.symm)).trans hκ (hω hQ.1) (hω hP'.1) (hω hP.1) h9
  · have h11 : app Q e = app P e := by
      rw [← hQ.1.app_rst (mem_omega_subset hi) h10, h7, hP.1.app_rst (mem_omega_subset hi) h10]
    have h12 := hD e he.1 (Subset.refl _)
      ((rst_eq_of_subset (subset_of_mem_nat hi h10) h7).trans h3.symm)
    rw [h11] at h12
    exact (h8 (h9.antisymm hκ (hω hP'.1) (hω hP.1) h12)).elim

end Mix

/-! ### Claim 3 -/

/-- **Claim 3.** -/
theorem GmHyp.gmM_coh (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) (hk : k ∈ succ (dom ρ))
    (hX : X ∈ gmM A Θ l S κ (rst ρ k)) :
    sep (FinSeq l) (fun u => rst u k ∈ X) ∈ gmM A Θ l S κ ρ := by
  obtain ⟨hN', hρ'⟩ := mem_FinSeq_dom hρ
  have hkω := mem_omega_of_mem (succ_mem_omega hN') hk
  have hkN : k ⊆ dom ρ := (nat_subset_iff hkω hN').2 (mem_succ.1 hk)
  have hdk : dom (rst ρ k) = k := (hρ'.rst hkN).dom_eq
  obtain ⟨hXl, f, hf, hfw⟩ := mem_gmM.1 hX
  rw [hdk] at hfw
  obtain ⟨h, -, hh, -, -⟩ := exists_isSh_pair hN'
  have hfR : ∀ {σ}, σ ∈ Rl V → app f σ ∈ Rl V := fun hσ => hf.1.app_mem hσ
  have hmR : ∀ σ, σ ∈ Rl V → mix k h σ (app f σ) ∈ Rl V := fun σ hσ => mix_mem hkω hh hσ (hfR hσ)
  refine mem_gmM.2 ⟨fun u hu => ((mem_sep).1 hu).1, lam (Rl V) fun σ => mix k h σ (app f σ),
    isLip_of_digits ((isFn_lam _).isFunc fun σ hσ => by rw [app_lam hσ]; exact hmR σ hσ)
      fun σ σ' j hσ hσ' hj h1 => ?_, fun σ hσ hσρ => ?_⟩
  · have h2 := (rst_real_iff hσ hσ' (succ_mem_omega hj)).1 h1
    have h3 := (rst_real_iff (hfR hσ) (hfR hσ') (succ_mem_omega hj)).1 (hf.2 _ _ _ hσ hσ' (succ_mem_omega hj) h1)
    rw [app_lam hσ, app_lam hσ']
    exact app_mix_congr hkω hh (hfR hσ) (hfR hσ') hj (h2 j (mem_succ.2 (.inr rfl)))
      fun i hi => h3 i (mem_succ.2 (.inl hi))
  rw [app_lam hσ]
  obtain ⟨b, hb⟩ : ∃ b, b = app f σ := ⟨_, rfl⟩
  have hσk : rst σ k = rst ρ k := by rw [← hσρ, rst_rst hkN]
  obtain ⟨h1, h2, h3⟩ := hfw σ hσ hσk
  have hbR := hfR hσ
  rw [← hb] at h1 h2 h3 hbR ⊢
  have hσb : ∀ i, i ∈ k → app σ i = app b i := (rst_real_iff hσ hbR hkω).1 (hσk.trans h1.symm)
  have hτR := mix_mem hkω hh hσ hbR
  refine ⟨?_, fun P hP => ?_, fun hσA => ?_⟩
  · rw [(rst_real_iff hτR hσ hN').2 fun i hi => app_mix_low hkω hh hN' hi, hσρ]
  · obtain ⟨Q, hQ, h4⟩ := exists_wtn_lle_mix hkω hN' hkN hh H.ordS hbR hσb h2 hP
    exact ⟨Q, hQ, h4.tle⟩
  obtain ⟨h4, h5⟩ := h3 hσA
  have hbA : b ∈ stA A := (H.mem_stA_iff hbR).2 fun ⟨P, hP⟩ => by
    obtain ⟨Q, hQ, -⟩ := h2 P hP
    exact (H.mem_stA_iff hσ).1 hσA ⟨Q, hQ⟩
  have hτA := mix_mem_stA hkω hN' hkN hh hσ hbR hσb hσA hbA
  have hω : ∀ {N m : V}, N ∈ (omega : V) → InDm N m → m ∈ (omega : V) := fun hN hm => by
    rcases hm with rfl | hm
    · exact empty_mem_omega
    · exact mem_omega_of_mem hN hm
  have h6 : ∀ m, InDm k m → app (app Θ m) b ⊆ app (app Θ m) (mix k h σ b) := fun m hm =>
    (H.le_iff m _ _ (hω hkω hm) hbA hτA).2 (gle_mix hkω hN' hkN hh hbR hσb hm)
  have h7 : ∀ m, InDm k m → app (app Θ m) (mix k h σ b) ⊆ app (app Θ m) b := fun m hm =>
    (H.le_iff m _ _ (hω hkω hm) hτA hbA).2 (gle_of_mix hkω hN' hkN hh H.mono hσA hbA hσb
      (fun m hm => (H.le_iff m _ _ (hω hkω hm) hσA hbA).1 (h4 m (hω hkω hm) hm)) hm)
  refine ⟨fun m hm hmN => ?_, (mem_sep).2 ⟨mem_FinSeq.2 ⟨_, hN', (isFn_lam _).isFunc fun m hm => ?_⟩, ?_⟩⟩
  · by_cases h8 : InDm k m
    · exact Subset.trans (h4 m hm h8) (h6 m h8)
    · exact (H.le_iff m _ _ hm hσA hτA).2 (gle_mix_of_notInDm hkω hN' hh h8
        (hmN.resolve_left fun h9 => h8 (.inl h9)))
  · rw [app_lam hm]; exact H.mem m _ (mem_omega_of_mem hN' hm) hτA
  · have h8 : rst (thS Θ (dom ρ) (mix k h σ b)) k = thS Θ k b := by
      rw [thS, rst_lam (by prove_def) hkN, thS]
      exact (isFn_lam _).ext (isFn_lam _) fun m hm => by
        rw [app_lam hm, app_lam hm]
        exact Subset.antisymm (h7 m (.inr hm)) (h6 m (.inr hm))
    rw [h8]; exact h5

end DerivedModel
