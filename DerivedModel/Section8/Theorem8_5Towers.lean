module

public import DerivedModel.Section8.Theorem8_5Witness

/-!
# The towers of the homogeneity measures

Claim 4 in the proof of Theorem 1.1 of D. A. Martin and J. R. Steel, *The tree of a Moschovakis
scale is homogeneous*, for Theorem 8.5 of J. R. Steel, *The derived model theorem*: the tower
`⟨μ_{σ ↾ n} : n < ω⟩` is countably complete for `σ ∈ A*`.

The winning strategies `Σ_n` for the games `G_{σ ↾ n}(X_n)` are played against each other: the codes
`τ_n` extend `σ ↾ n`, and `τ_n` is the answer of `Σ_n` to `τ_{n+1}`. All `τ_n` are in `A*`, because
otherwise their leftmost witnesses converge to a witness for `σ`. So the norms of the `τ_n` do not
increase and are eventually constant, and the eventual values are the required sequence.

* `exists_answers`: the codes `τ_n` for a sequence of Lipschitz functions.
* `exists_const_of_ple`: a sequence of pairs in `ω × κ` that does not increase in the lexicographic
  order is eventually constant.
* `exists_wtn_of_lim`: witnesses for the `τ_n` that do not increase up to the exits converge to a
  witness for `σ`.
* `exists_nat_bound`: a common bound for finitely many conditions that hold from some number on.
* `GmHyp.exists_thread`: Claim 4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A φ Θ l S κ X σ F G T N k m i p q P Q : V}

/-! ### Numbers -/

theorem subset_adn_right (hN : N ∈ (omega : V)) (hk : k ∈ (omega : V)) : k ⊆ adn N k := by
  refine omega_induction (P := fun k => k ⊆ adn N k) (by prove_def)
    (fun z hz => (notMem_empty z hz).elim) (fun k hk ih z hz => ?_) hk
  rw [adn_succ _ hk]
  rcases mem_succ.1 hz with h | rfl
  · exact mem_succ.2 (.inl (ih z h))
  · exact mem_succ.2 ((nat_subset_iff hk (adn_mem hN hk)).1 ih)

theorem adn_mem_adn_iff (hN : N ∈ (omega : V)) (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    adn N i ∈ adn N k ↔ i ∈ k := by
  have h1 : ∀ i k, k ∈ (omega : V) → i ∈ k → adn N i ∈ adn N k := fun i k hk => by
    refine omega_induction (P := fun k => i ∈ k → adn N i ∈ adn N k) (by prove_def)
      (fun h => (notMem_empty _ h).elim) (fun k hk ih h => ?_) hk
    rw [adn_succ _ hk]
    exact mem_succ.2 ((mem_succ.1 h).imp ih fun h => congrArg (adn N) h)
  refine ⟨fun h => (nat_mem_or_subset hi hk).resolve_right fun h2 => ?_, h1 i k hk⟩
  rcases (nat_subset_iff hk hi).1 h2 with h2 | rfl
  · exact mem_irrefl _ ((isOrd_of_mem_omega (adn_mem hN hk)).trans (h1 k i hi h2) h)
  · exact mem_irrefl _ h

/-- Finitely many conditions that hold from some number on hold from a common number on. -/
theorem exists_nat_bound {R : V → V → Prop} (h : ∀ m, m ∈ (omega : V) → ∃ M, M ∈ (omega : V) ∧
    ∀ i, i ∈ (omega : V) → M ⊆ i → R m i) (hk : k ∈ (omega : V))
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ M, M ∈ (omega : V) ∧ ∀ m, m ∈ k → ∀ i, i ∈ (omega : V) → M ⊆ i → R m i := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  refine omega_induction (P := fun k => ∃ M, M ∈ (omega : V) ∧ ∀ m, m ∈ k → ∀ i, i ∈ (omega : V) →
    M ⊆ i → R m i) (by prove_def) ⟨∅, empty_mem_omega, fun m hm => (notMem_empty m hm).elim⟩
    (fun k hk ⟨M, hM, h1⟩ => ?_) hk
  obtain ⟨M', hM', h2⟩ := h k hk
  obtain ⟨K, hK, h3, h4⟩ := exists_omega_max hM hM'
  refine ⟨K, hK, fun m hm i hi hKi => ?_⟩
  rcases mem_succ.1 hm with hm | rfl
  · exact h1 m hm i hi (Subset.trans h3 hKi)
  · exact h2 i hi (Subset.trans (subset_of_mem_omega hK h4) hKi)

/-! ### Limits of witnesses -/

/-- The second component is monotone for pairs with the same first component. -/
theorem Ple.subset_snd (hκ : IsOrd κ) (hq : q ∈ prod (omega : V) κ) (h : Ple κ p q)
    (h1 : pfst p = pfst q) : psnd p ⊆ psnd q := by
  rcases h with rfl | h
  · exact Subset.refl _
  · have h2 := ((mem_sep).1 h).1
    obtain ⟨a, b, hp', -, h3⟩ := mem_prod.1 h2
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 hp'
    obtain ⟨j, y, hj, hy, rfl⟩ := mem_prod.1 hq
    rw [pfst_opair, pfst_opair] at h1
    rw [psnd_opair, psnd_opair]
    rcases (opair_mem_lexR.1 h).2 with h4 | ⟨-, h4⟩
    · exact (mem_irrefl j (h1 ▸ (opair_mem_memR.1 h4).2.2)).elim
    · exact (hκ.mem hy).1 x (opair_mem_memR.1 h4).2.2

theorem Lle.antisymm (hκ : IsOrd κ) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (h : Lle κ P Q) (h' : Lle κ Q P) : P = Q := by
  refine hP.eq_of_rst hQ fun k hk => ?_
  refine (exists_ne_at hP hQ hk).resolve_right fun ⟨i, hi, h1, h2⟩ => h2 ?_
  have hi' := mem_omega_of_mem hk hi
  exact (h i hi' h1).antisymm hκ (hP.app_mem hi') (hQ.app_mem hi') (h' i hi' h1.symm)

/-- A sequence of pairs that does not increase from some point on is eventually constant. -/
theorem exists_const_of_ple {F : V → V} (hκ : IsOrd κ) (hN : N ∈ (omega : V))
    (hF : ∀ i, i ∈ (omega : V) → F i ∈ prod (omega : V) κ)
    (h : ∀ i, i ∈ (omega : V) → N ⊆ i → Ple κ (F (succ i)) (F i))
    (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ M, M ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → M ⊆ i → F i = F M := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) :=
    fun hf => hd.subst (t := fun _ => _) fun _ => hf
  have h1 : ∀ i, i ∈ (omega : V) → pfst (F i) ∈ (omega : V) ∧ psnd (F i) ∈ κ ∧
      F i = opair (pfst (F i)) (psnd (F i)) := fun i hi => by
    obtain ⟨a, b, ha, hb, h1⟩ := mem_prod.1 (hF i hi)
    rw [h1, pfst_opair, psnd_opair]; exact ⟨ha, hb, rfl⟩
  obtain ⟨M, hM, h2⟩ := exists_eventually_const (F := fun i => pfst (F i)) (by prove_def) hN
    (fun i hi => isOrd_of_mem_omega (h1 i hi).1) fun i hi hNi => (h i hi hNi).subset_fst (hF i hi)
  obtain ⟨K, hK, h3, h4⟩ := exists_omega_max hN hM
  replace h4 := subset_of_mem_omega hK h4
  obtain ⟨M', hM', h5⟩ := exists_eventually_const (F := fun i => psnd (F i)) (by prove_def) hK
    (fun i hi => hκ.mem (h1 i hi).2.1) fun i hi hKi => by
      refine (h i hi (Subset.trans h3 hKi)).subset_snd hκ (hF i hi) ?_
      have h6 := Subset.trans h4 hKi
      exact (h2 _ (succ_mem_omega hi) fun z hz => mem_succ.2 (.inl (h6 z hz))).trans (h2 i hi h6).symm
  obtain ⟨L, hL, h6, h7⟩ := exists_omega_max hM hM'
  replace h7 := subset_of_mem_omega hL h7
  refine ⟨L, hL, fun i hi hLi => ?_⟩
  rw [(h1 i hi).2.2, (h1 L hL).2.2, h2 i hi (Subset.trans h6 hLi), h2 L hL h6,
    h5 i hi (Subset.trans h7 hLi), h5 L hL h7]

/-- **The limit of witnesses.** Let the codes `T_n` agree with `σ` up to `n`, and let `G_n` be a
witness for `T_n` such that `G_{n+1}` is not larger than `G_n` up to the exit from the domain of
`σ ↾ n`. Then the witnesses `G_n` converge to a witness for `σ`. -/
theorem exists_wtn_of_lim (hκ : IsOrd κ) (hσ : σ ∈ Rl V) (hT : IsFunc T omega (Rl V))
    (hTσ : ∀ n, n ∈ (omega : V) → rst (app T n) n = rst σ n)
    (hG : ∀ n, n ∈ (omega : V) → Wtn S κ (app T n) (app G n))
    (hle : ∀ n, n ∈ (omega : V) → Tle κ n (app G (succ n)) (app G n)) : ∃ P, Wtn S κ σ P := by
  have hGf : ∀ {n}, n ∈ (omega : V) → IsFunc (app G n) omega (prod omega κ) := fun hn => (hG _ hn).1
  -- the first `i` terms of the witnesses are eventually constant
  have h1 : ∀ i, i ∈ (omega : V) → ∃ M, M ∈ (omega : V) ∧ ∀ n, n ∈ (omega : V) → M ⊆ n →
      rst (app G n) i = rst (app G M) i := fun i hi => by
    refine omega_induction (P := fun i => ∃ M, M ∈ (omega : V) ∧ ∀ n, n ∈ (omega : V) → M ⊆ n →
      rst (app G n) i = rst (app G M) i) (by prove_def)
      ⟨∅, empty_mem_omega, fun n _ _ => by rw [rst_empty, rst_empty]⟩ (fun i hi ⟨M, hM, h1⟩ => ?_) hi
    obtain ⟨K, hK, h2, h3⟩ := exists_omega_max hM (encn_mem (fsq_mem (hGf hM)) hi)
    obtain ⟨M', hM', h4⟩ := exists_const_of_ple (F := fun n => app (app G n) i) hκ hK
      (fun n hn => (hGf hn).app_mem hi) fun n hn hKn => by
        have hn' := succ_mem_omega hn
        have h5 := Subset.trans h2 hKn
        have h6 := h1 _ hn' fun z hz => mem_succ.2 (.inl (h5 z hz))
        refine hle n hn i hi (.inr ?_) (h6.trans (h1 n hn h5).symm)
        rw [encn_congr' hi (fsq_congr (hGf hn') (hGf hM) hi h6)]
        exact hKn _ h3
    obtain ⟨L, hL, h5, h6⟩ := exists_omega_max hM hM'
    replace h6 := subset_of_mem_omega hL h6
    refine ⟨L, hL, fun n hn hLn => ?_⟩
    rw [← (hGf hn).snoc_rst hi, ← (hGf hL).snoc_rst hi, h1 n hn (Subset.trans h5 hLn), h1 L hL h5,
      h4 n hn (Subset.trans h6 hLn), h4 L hL h6]
  -- the limit
  obtain ⟨P, hP, h2⟩ := exists_fn_of_unique (R := fun i v => ∃ M, M ∈ (omega : V) ∧
      ∀ n, n ∈ (omega : V) → M ⊆ n → app (app G n) i = v) (omega : V) (fun i hi => by
    obtain ⟨M, hM, h2⟩ := h1 _ (succ_mem_omega hi)
    refine ⟨app (app G M) i, M, hM, fun n hn hMn => ?_⟩
    have h3 : i ∈ succ i := mem_succ.2 (.inr rfl)
    have h4 := mem_omega_subset (succ_mem_omega hi)
    rw [← (hGf hn).app_rst h4 h3, h2 n hn hMn, (hGf hM).app_rst h4 h3])
    (fun i _ v v' ⟨M, hM, h3⟩ ⟨M', hM', h4⟩ => by
      obtain ⟨L, hL, h5, h6⟩ := exists_omega_max hM hM'
      rw [← h3 L hL h5, h4 L hL (subset_of_mem_omega hL h6)])
  have hP' : IsFunc P omega (prod omega κ) := hP.isFunc fun i hi => by
    obtain ⟨M, hM, h3⟩ := h2 i hi
    rw [← h3 M hM (Subset.refl M)]; exact (hGf hM).app_mem hi
  refine ⟨P, hP', fun n hn => ?_⟩
  have hs := mem_omega_subset hn
  obtain ⟨M, hM, h3⟩ := exists_nat_bound (R := fun i m => app (app G m) i = app P i) h2 hn
  obtain ⟨K, hK, h4, h5⟩ := exists_omega_max hM (encn_mem (fsq_mem hP') hn)
  have hKG := hGf hK
  have hTK := hT.app_mem hK
  have h6 : rst (app G K) n = rst P n := (hKG.rst hs).ext (hP'.rst hs) fun i hi => by
    rw [hKG.app_rst hs hi, hP'.app_rst hs hi, h3 i hi K hK h4]
  have h7 := fsq_congr hKG hP' hn h6
  have h8 : rst (lpa (app T K) (fsq (app G K))) n = rst (lpa σ (fsq P)) n := by
    refine (rst_eq_iff (lpa_mem hTK (fsq_mem hKG)) (lpa_mem hσ (fsq_mem hP')) hn).2 fun i hi => ?_
    have hi' := hs i hi
    have hin : succ i ⊆ n := fun z hz =>
      (mem_succ.1 hz).elim (subset_of_mem_omega hn hi z) fun h => h ▸ hi
    rw [app_lpa _ _ hi', app_lpa _ _ hi', encn_congr' (succ_mem_omega hi') fun j hj => h7 j (hin j hj)]
    refine (rst_eq_iff hTK hσ hK).1 (hTσ K hK) _ ?_
    exact nat_mem_of_subset_of_mem (encn_mem (fsq_mem hP') (succ_mem_omega hi')) hK
      (encn_subset_encn (fsq_mem hP') hn (succ_mem_omega hi') hin) h5
  have h9 : rst (snq (app G K)) n = rst (snq P) n :=
    ((isFunc_snq hKG).rst hs).ext ((isFunc_snq hP').rst hs) fun i hi => by
      rw [(isFunc_snq hKG).app_rst hs hi, (isFunc_snq hP').app_rst hs hi, app_snq hKG (hs i hi),
        app_snq hP' (hs i hi), h3 i hi K hK h4]
  rw [← h8, ← h9]
  exact (hG K hK).2 n hn

/-! ### Strategies that are played against each other -/

/-- **The strategies `F_n` played against each other.** Let `F_n` be a Lipschitz function that sends
the extensions of `σ ↾ n` to extensions of `σ ↾ n`. Then there are extensions `T_n` of `σ ↾ n` such
that `T_n` is the answer of `F_n` to `T_{n+1}`. -/
theorem exists_answers (hσ : σ ∈ Rl V) (hF : ∀ n, n ∈ (omega : V) → IsLip (app F n) ∧
    ∀ τ, τ ∈ Rl V → rst τ n = rst σ n → rst (app (app F n) τ) n = rst σ n) :
    ∃ T, IsFunc T omega (Rl V) ∧ (∀ n, n ∈ (omega : V) → rst (app T n) n = rst σ n) ∧
      ∀ n, n ∈ (omega : V) → app T n = app (app F n) (app T (succ n)) := by
  -- the digits of the answers after the first `n` digits of `σ`
  let C : V := lam omega fun n => lam (Rl V) fun β => lam omega fun k =>
    app (app (app F n) (ctn (encn σ (succ n)) β)) (adn n k)
  have hC : ∀ {n β}, n ∈ (omega : V) → β ∈ Rl V → app (app C n) β = lam omega fun k =>
      app (app (app F n) (ctn (encn σ (succ n)) β)) (adn n k) := fun hn hβ => by
    rw [app_lam hn, app_lam hβ]
  have hC' : ∀ {n β k}, n ∈ (omega : V) → β ∈ Rl V → k ∈ (omega : V) → app (app (app C n) β) k =
      app (app (app F n) (ctn (encn σ (succ n)) β)) (adn n k) := fun hn hβ hk => by
    rw [hC hn hβ, app_lam hk]
  have hCR : ∀ {n β}, n ∈ (omega : V) → β ∈ Rl V → app (app C n) β ∈ Rl V := fun hn hβ => by
    rw [hC hn hβ]
    exact mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]
      exact (mem_Rl.1 ((hF _ hn).1.1.app_mem (ctn_spec hσ (succ_mem_omega hn) hβ).1)).app_mem
        (adn_mem hn hk))
  obtain ⟨X, hX, h1⟩ := exists_fixed (F := C) fun n hn => by
    have hn' := succ_mem_omega hn
    refine ⟨IsFn.isFunc (by rw [app_lam hn]; exact isFn_lam _) fun β hβ => hCR hn hβ,
      fun β β' k hβ hβ' hk h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := ctn_spec hσ hn' hβ
    obtain ⟨h1', h2', h3'⟩ := ctn_spec hσ hn' hβ'
    have hkn := adn_mem hn' hk
    have h4 : rst (ctn (encn σ (succ n)) β) (adn (succ n) k) =
        rst (ctn (encn σ (succ n)) β') (adn (succ n) k) := by
      refine (rst_eq_iff h1 h1' hkn).2 fun j hj => ?_
      rcases adn_cases hn' (mem_omega_of_mem hkn hj) with h5 | ⟨i, hi, rfl⟩
      · exact (rst_eq_iff h1 h1' hn').1 (h2.trans h2'.symm) j h5
      · rw [h3 i hi, h3' i hi]
        exact (rst_eq_iff hβ hβ' hk).1 h i ((adn_mem_adn_iff hn' hi hk).1 hj)
    refine (rst_eq_iff (hCR hn hβ) (hCR hn hβ') (succ_mem_omega hk)).2 fun i hi => ?_
    have hi' := mem_omega_of_mem (succ_mem_omega hk) hi
    rw [hC' hn hβ hi', hC' hn hβ' hi']
    refine (rst_eq_iff ((hF n hn).1.1.app_mem h1) ((hF n hn).1.1.app_mem h1') hkn).1
      ((hF n hn).1.2 _ _ _ h1 h1' hkn h4) _ ?_
    rw [succ_adn _ hk, ← adn_succ _ hk]
    exact (adn_mem_adn_iff hn hi' (succ_mem_omega hk)).2 hi
  have h2 : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => ctn (encn σ n) (app X n)) n =
      ctn (encn σ n) (app X n) := fun hn => app_lam hn
  refine ⟨lam omega fun n => ctn (encn σ n) (app X n), (isFn_lam _).isFunc fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_⟩
  · rw [app_lam hn]; exact (ctn_spec hσ hn (hX.app_mem hn)).1
  · rw [h2 hn]; exact (ctn_spec hσ hn (hX.app_mem hn)).2.1
  · have hn' := succ_mem_omega hn
    have hXn := hX.app_mem hn'
    rw [h2 hn, h2 hn']
    obtain ⟨h3, h4, -⟩ := ctn_spec hσ hn' hXn
    have h5 := (hF n hn).2 _ h3 (rst_eq_of_subset (fun z hz => mem_succ.2 (.inl hz)) h4)
    have h6 := (hF n hn).1.1.app_mem h3
    rw [← encn_congr h6 hσ hn h5]
    exact ctn_eq h6 hn fun i hi => by rw [h1 n hn, hC' hn hXn hi]

/-! ### The theorem -/

/-- **Claim 4**, for a sequence of sets each of which projects into the earlier ones. -/
theorem GmHyp.exists_thread (H : GmHyp A φ Θ l S κ) (hσ : σ ∈ stA A)
    (hX : ∀ n, n ∈ (omega : V) → app X n ∈ gmM A Θ l S κ (rst σ n))
    (hX' : ∀ n m u, n ∈ (omega : V) → m ∈ n → u ∈ app X n → rst u m ∈ app X m) :
    ∃ f, IsFunc f omega l ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app X n := by
  have hσR := (mem_stA.1 hσ).1
  -- the strategies
  obtain ⟨d, -, h1⟩ := H.ad.exists_seq
      (P := fun n d => Str A Θ S κ (rst σ n) (app X n) (lam (Rl V) (lpa d))) fun n hn => by
    obtain ⟨-, f, hf⟩ := mem_gmM.1 (hX n hn)
    obtain ⟨d, hd, h2⟩ := isSegC_sgc.exists_lip hf.1
    refine ⟨d, hd, ?_⟩
    rwa [(isFn_lam _).ext hf.1.1.isFn fun x hx => (app_lam hx).trans ((lpa_eq_lip hx).trans (h2 x hx))]
  have h2 : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => lam (Rl V) (lpa (app d n))) n =
      lam (Rl V) (lpa (app d n)) := fun hn => app_lam hn
  have hdm : ∀ {n}, n ∈ (omega : V) → dom (rst σ n) = n := fun hn =>
    ((mem_Rl.1 hσR).rst (mem_omega_subset hn)).dom_eq
  -- the codes `T_n`, and the runs of the games
  obtain ⟨T, hT, h3, h4⟩ := exists_answers (F := lam omega fun n => lam (Rl V) (lpa (app d n))) hσR
      fun n hn => by
    obtain ⟨h3, h4⟩ := h1 n hn
    rw [h2 hn]
    rw [hdm hn] at h4
    exact ⟨h3, fun τ hτ h5 => (h4 τ hτ h5).1⟩
  have hw : ∀ n, n ∈ (omega : V) → Win A Θ S κ n (app X n) (app T (succ n)) (app T n) := fun n hn => by
    have hn' := succ_mem_omega hn
    have h5 := (h1 n hn).2 _ (hT.app_mem hn') (by
      rw [hdm hn]; exact rst_eq_of_subset (fun z hz => mem_succ.2 (.inl hz)) (h3 _ hn'))
    rw [hdm hn, ← h2 hn, ← h4 n hn] at h5
    exact h5.2
  -- all `T_n` are in `A*`
  have hA : ∀ n, n ∈ (omega : V) → app T n ∈ stA A := fun N hN => by
    by_contra h5
    have hN' : ∀ {k}, k ∈ (omega : V) → adn N k ∈ (omega : V) := fun hk => adn_mem hN hk
    have h6 : ∀ k, k ∈ (omega : V) → ∃ P, Wtn S κ (app T (adn N k)) P := fun k hk => by
      refine omega_induction (P := fun k => ∃ P, Wtn S κ (app T (adn N k)) P) (by prove_def)
        ?_ (fun k hk ⟨P, hP⟩ => ?_) hk
      · rw [adn_empty]; exact not_not.1 fun h => h5 ((H.mem_stA_iff (hT.app_mem hN)).2 h)
      · obtain ⟨Q, hQ, -⟩ := (hw _ (hN' hk)).1 P hP
        rw [adn_succ _ hk]; exact ⟨Q, hQ⟩
    obtain ⟨G, -, hG⟩ := exists_fn_of_unique (R := fun k P => Wtn S κ (app T (adn N k)) P ∧
        ∀ Q, Wtn S κ (app T (adn N k)) Q → Lle κ P Q) (omega : V)
      (fun k hk => exists_leftmost_wtn H.ordS (hT.app_mem (hN' hk)) (h6 k hk))
      fun k _ P Q hP hQ => (hP.2 Q hQ.1).antisymm H.ordS hP.1.1 hQ.1.1 (hQ.2 P hP.1)
    have h7 : ∀ {k}, k ∈ (omega : V) → app (lam omega fun k => app T (adn N k)) k = app T (adn N k) :=
      fun hk => app_lam hk
    refine (H.mem_stA_iff hσR).1 hσ (exists_wtn_of_lim (T := lam omega fun k => app T (adn N k)) (G := G)
      H.ordS hσR ((isFn_lam _).isFunc fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_)
    · rw [app_lam hk]; exact hT.app_mem (hN' hk)
    · rw [h7 hk]; exact rst_eq_of_subset (subset_adn_right hN hk) (h3 _ (hN' hk))
    · rw [h7 hk]; exact (hG k hk).1
    · have hk' := succ_mem_omega hk
      obtain ⟨Q, hQ, h8⟩ := (hw _ (hN' hk)).1 _ (hG k hk).1
      rw [← adn_succ _ hk] at hQ
      have h9 := ((hG _ hk').2 Q hQ).trans_tle H.ordS (hN' hk) (hG _ hk').1.1 hQ.1 (hG k hk).1.1 h8
      exact fun i hi h10 => h9 i hi (h10.mono (subset_adn_right hN hk))
  -- the norms are eventually constant
  have h5 : ∀ m, m ∈ (omega : V) → ∃ M, M ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → M ⊆ i →
      app (app Θ m) (app T i) = app (app Θ m) (app T M) := fun m hm =>
    exists_eventually_const (F := fun i => app (app Θ m) (app T i)) (by prove_def) (succ_mem_omega hm)
      (fun i hi => H.norm.isOrd m _ hm (hA i hi)) fun i hi hmi =>
        ((hw i hi).2 (hA _ (succ_mem_omega hi))).1 m hm (.inr (hmi m (mem_succ.2 (.inr rfl))))
  obtain ⟨f, hf, h6⟩ := exists_fn_of_unique (R := fun m v => ∃ M, M ∈ (omega : V) ∧
      ∀ i, i ∈ (omega : V) → M ⊆ i → app (app Θ m) (app T i) = v) (omega : V)
    (fun m hm => let ⟨M, hM, h6⟩ := h5 m hm; ⟨_, M, hM, h6⟩) (fun m _ v v' ⟨M, hM, h6⟩ ⟨M', hM', h7⟩ => by
      obtain ⟨L, hL, h8, h9⟩ := exists_omega_max hM hM'
      rw [← h6 L hL h8, h7 L hL (subset_of_mem_omega hL h9)])
  have hfl : IsFunc f omega l := hf.isFunc fun m hm => by
    obtain ⟨M, hM, h7⟩ := h6 m hm
    rw [← h7 M hM (Subset.refl M)]; exact H.mem m _ hm (hA M hM)
  refine ⟨f, hfl, fun n hn => ?_⟩
  obtain ⟨M, hM, h7⟩ := exists_nat_bound (R := fun m i => app (app Θ m) (app T i) = app f m) h6 hn
  obtain ⟨K, hK, h8, h9⟩ := exists_omega_max hM hn
  have hs := mem_omega_subset hn
  have hnK := subset_of_mem_omega hK h9
  have h10 : rst (thS Θ K (app T K)) n = rst f n := by
    have h11 : IsFn (thS Θ K (app T K)) K := isFn_lam _
    refine (h11.rst hnK).ext (hfl.rst hs).isFn fun m hm => ?_
    rw [IsFunc.app_rst h11 hnK hm, hfl.app_rst hs hm, thS, app_lam (hnK m hm), h7 m hm K hK h8]
  rw [← h10]
  exact hX' K n _ hK h9 ((hw K hK).2 (hA _ (succ_mem_omega hK))).2

end DerivedModel
