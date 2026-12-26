module

public import DerivedModel.Section9.Theorem9_2Ultrapower

/-!
# The game for an infinitary code, with dependent choice for the reals

Let `S` be an infinitary code of a set `A` of reals. The game is a form of the one in P. Larson,
*Extensions of the axiom of determinacy*, Chapter 11, for infinitary codes in place of generic
codes: two players build a sequence of ordinals that are represented by numbers of nodes of `S` in
the ultrapower of `ω₁` by the cone measure, and the first player has to produce a list of answers
that describe only elements of `A`. The library proves that the second player does not win
(`IsCodeSys.not_wins_second`) and that every element of `A` is described in a run by a strategy of
the first player (`IsCodeSys.exists_run_of_tru`) under full dependent choice. The proofs choose
functions on the degrees one after the other. Here these functions are taken from a set `𝓕` that is
an image of the reals and that represents all moves, so dependent choice for the reals is enough.

* `not_wins_second_of_dcon`, `exists_run_of_tru_of_dcon`: the two facts for such a set `𝓕`.
* `isDet_of_leC`: the determinacy of all games on ordinals with a payoff set that is read off a real
  passes to the games on sets that inject into such an ordinal.
* `isSuslin_cdA`: under AD, uniformization, dependent choice for the reals and the determinacy of
  the games on the ordinals below `Θ`, every set with an infinitary code is Suslin.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Definition 11.3 and Theorems 11.6
  and 11.10. The docstring of `theorem9_2` lists the differences.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### The game on the ultrapower -/

section ConeGame

variable {κ c ρ U D M A σ α₀ 𝓕 : V}
variable (hS : IsConeSys κ c ρ U D M) (hα₀ : α₀ ∈ ρ)

include hS hα₀

/-- The empty position is not lost at some real at which it is allowed. The functions that represent
the moves are taken from the set `𝓕`. -/
theorem exists_not_lost_of_dcon (h : AD V) (hDC : DCon (FinSeq (prod U 𝓕))) (h𝓕 : 𝓕 ⊆ Fnd κ)
    (hcov : ∀ α f, f ∈ Fnd κ → opair α (app c f) ∈ U → ∃ f', f' ∈ 𝓕 ∧ CEq f' f) {W r : V}
    (hσ : IsFunc σ (FinSeq U) U)
    (hW : ∀ x q, x ∈ Rl V → q ∈ FinSeq (prod U κ) → opair (dgC x) q ∈ W →
    LsP κ α₀ U D M σ (opair (dgC x) q) (sep W fun z => app r z ∈ app r (opair (dgC x) q))) :
    ∃ x, x ∈ Rl V ∧ opair x ∅ ∈ M ∧ opair (dgC x) ∅ ∉ W := by
  have hdg := isDegree_Dg (V := V)
  by_contra hcon
  push Not at hcon
  have he : IsRepP c (∅ : V) := fun i hi => by rw [dom_empty] at hi; exact (notMem_empty _ hi).elim
  have hsub : prod U 𝓕 ⊆ prod U (Fnd κ) := fun z hz => by
    obtain ⟨a, f, ha, hf, rfl⟩ := mem_prod.1 hz
    exact opair_mem_prod.2 ⟨ha, h𝓕 f hf⟩
  obtain ⟨w, hw, h1⟩ :=
    hDC.exists_run (P := fun s => IsRepP c s ∧ Cn Dg fun x => opair (dgC x) (evP s x) ∈ W)
      (R := fun s z => Cn Dg fun x => app r (opair (dgC x) (evP (snoc s z) x)) ∈
        app r (opair (dgC x) (evP s x)))
        ⟨he, (hS.rep ∅ (empty_mem_FinSeq _) he).mono fun x hx h1 => by
          rw [evP_empty] at h1 ⊢; exact hcon x hx h1⟩ fun s hs ⟨h1, h2⟩ => by
      have hs := FinSeq_mono hsub s hs
      obtain ⟨z, hz, h3, h4⟩ := hS.exists_descend hα₀ h hσ hW hs h1 h2
      obtain ⟨a, f, ha, hf, rfl⟩ := mem_prod.1 hz
      -- the function is replaced by one from `𝓕`
      have h5 : app c f = psnd a := by
        have h6 := h3 (dom s) (by rw [dom_snoc hs hz]; exact mem_succ.2 (.inr rfl))
        rwa [app_snoc_last (mem_FinSeq_dom hs).2 hz, pfst_opair, psnd_opair] at h6
      obtain ⟨f', hf', h6⟩ := hcov (pfst a) f hf (by rw [h5, ← (hS.tag_mem ha).2]; exact ha)
      have h7 := h1.snoc hs ha (h𝓕 f' hf')
        (((hS.rkf.app_eq_iff h hS.ord (h𝓕 f' hf') hf).2 h6).trans h5)
      have h8 : Cn Dg fun x => evP (snoc s (opair a f')) x = evP (snoc s (opair a f)) x :=
        Cn.mono h6 fun x hx h9 => by
          have h9 : app f' x = app f x := h9
          rw [evP_snoc hs ha (h𝓕 f' hf') hx, evP_snoc hs ha hf hx, h9]
      have h9 := (h4.and hdg h8).mono (Q := fun x => opair (dgC x) (evP (snoc s (opair a f')) x) ∈ W ∧
        app r (opair (dgC x) (evP (snoc s (opair a f')) x)) ∈ app r (opair (dgC x) (evP s x)))
        fun x _ h9 => by rw [h9.2]; exact h9.1
      exact ⟨_, opair_mem_prod.2 ⟨ha, hf'⟩, ⟨h7, h9.mono fun _ _ h => h.1⟩, h9.mono fun _ _ h => h.2⟩
  have hw := hw.isFn.isFunc fun i hi => hsub _ (hw.app_mem hi)
  obtain ⟨x, hx, h2⟩ :=
      (Cn.all h hdg (P := fun k x => app r (opair (dgC x) (evP (rst w (succ k)) x)) ∈
        app r (opair (dgC x) (evP (rst w k) x))) fun k hk => by
    have h2 := (h1 k hk).2
    rwa [hw.snoc_rst hk] at h2).exists hdg
  exact not_descending_from (F := fun k => app r (opair (dgC x) (evP (rst w k) x))) (by prove_def)
    empty_mem_omega fun k hk _ => h2 k hk

/-- **A run from a position that is not lost.** -/
theorem exists_run_of_dcon
    (hDC : DCon (FinSeq (prod (prod U κ) (funcs omega κ)))) {W x : V} (hσ : IsFunc σ (FinSeq U) U)
    (hW : ∀ q, q ∈ FinSeq (prod U κ) → LsP κ α₀ U D M σ (opair (dgC x) q) W → opair (dgC x) q ∈ W)
    (hx : x ∈ Rl V) (h0 : opair x ∅ ∈ M) (h0' : opair (dgC x) ∅ ∉ W) :
    ∃ w, IsFunc w omega (prod U κ) ∧ (∀ k, k ∈ (omega : V) → opair x (rst w k) ∈ M) ∧
    Follows σ (omega \ evs) (fsq w) ∧
    ∀ i u, i ∈ (omega : V) → u ∈ app D (opair x (pfst (pfst (app w i)))) →
    ∃ j, j ∈ (omega : V) ∧ pfst (pfst (app w j)) = pfst (pfst (app w i)) ∧ psnd (app w j) = u := by
  -- a term `⟨⟨p, u⟩, E⟩` contains an enumeration `E` of the elements for the tag of `p`
  let Z : V := prod (prod U κ) (funcs omega κ)
  let G : V → V := fun z => pfst (pfst (pfst z))
  have hG : ∀ p u E : V, G (opair (opair p u) E) = pfst p := fun p u E => by
    simp only [G, pfst_opair]
  have hD0 : ∀ p u, p ∈ U → u ∈ κ →
      ∃ E, opair (opair p u) E ∈ Z ∧
        ∀ v, v ∈ app D (opair x (pfst p)) → ∃ k, k ∈ (omega : V) ∧ app E k = v :=
        fun p u hp hu => by
    have hα := (hS.tag_mem hp).1
    obtain ⟨v₀, hv₀⟩ := hS.ne x _ hx hα
    obtain ⟨E, hE, h1, h2⟩ := exists_enum_omega v₀ (hS.ctb x _ hx hα)
    refine ⟨E, opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hp, hu⟩, mem_funcs.2 (hE.isFunc fun k hk => ?_)⟩,
      h2⟩
    rcases h1 k hk with h3 | h3
    · exact hS.sub x _ hx hα _ h3
    · rw [h3]; exact hS.sub x _ hx hα _ hv₀
  let P : V → Prop := fun t => opair x (fsq t) ∈ M ∧ opair (dgC x) (fsq t) ∉ W ∧
    ∀ i, i ∈ dom t → ∀ u,
      u ∈ app D (opair x (G (app t i))) → ∃ k, k ∈ (omega : V) ∧ app (psnd (app t i)) k = u
  let R : V → V → Prop := fun t z => (dom t ∉ (evs : V) → pfst (pfst z) = app σ (fsq (fsq t))) ∧
    ∀ i k, i ∈ dom t → k ∈ (omega : V) → dom t = dbl (pr i k) →
      app (psnd (app t i)) k ∈ app D (opair x (G (app t i))) →
        G z = G (app t i) ∧ psnd (pfst z) = app (psnd (app t i)) k
  have hfe : fsq ∅ = (∅ : V) := eq_empty_iff.2 fun z hz => by
    obtain ⟨i, hi, -⟩ := (mem_lam).1 hz
    rw [dom_empty] at hi; exact notMem_empty _ hi
  obtain ⟨w, hw, h1⟩ := hDC.exists_run (P := P) (R := R)
    ⟨by rwa [hfe], by rwa [hfe], fun i hi => by
      rw [dom_empty] at hi; exact (notMem_empty _ hi).elim⟩ fun t ht ⟨h1, h2, h3⟩ => by
      obtain ⟨hdo, htf⟩ := mem_FinSeq_dom ht
      have hqf := isFunc_fsq htf
      have hq : fsq t ∈ FinSeq (prod U κ) := mem_FinSeq.2 ⟨_, hdo, hqf⟩
      have hdq : dom (fsq t) = dom t := hqf.dom_eq
      have h4 : ¬ LsP κ α₀ U D M σ (opair (dgC x) (fsq t)) W := fun h5 => h2 (hW _ hq h5)
      rw [hS.lsP_iff hα₀ hx hq, hdq] at h4
      push Not at h4
      -- the condition on the next term follows from the one on its first component
      have key : ∀ p u, p ∈ U → u ∈ κ → opair x (snoc (fsq t) (opair p u)) ∈ M →
          opair (dgC x) (snoc (fsq t) (opair p u)) ∉ W →
            (dom t ∉ (evs : V) → p = app σ (fsq (fsq t))) →
              (∀ i k, i ∈ dom t → k ∈ (omega : V) → dom t = dbl (pr i k) →
                app (psnd (app t i)) k ∈ app D (opair x (G (app t i))) →
                  pfst p = G (app t i) ∧ u = app (psnd (app t i)) k) →
                  ∃ z, z ∈ Z ∧ P (snoc t z) ∧ R t z := fun p u hp hu h5 h6 h7 h8 => by
        obtain ⟨E, hE, h9⟩ := hD0 p u hp hu
        refine ⟨_, hE, ⟨?_, ?_, fun i hi v hv => ?_⟩, ?_, ?_⟩
        · rwa [fsq_snoc ht hE, pfst_opair]
        · rwa [fsq_snoc ht hE, pfst_opair]
        · rw [dom_snoc ht hE] at hi
          rcases mem_succ.1 hi with hi | rfl
          · rw [app_snoc_of_mem htf hE hi] at hv ⊢; exact h3 i hi v hv
          · rw [app_snoc_last htf hE] at hv ⊢
            rw [hG] at hv; rw [psnd_opair]
            exact h9 v hv
        · simpa only [pfst_opair] using h7
        · simpa only [hG, pfst_opair, psnd_opair] using h8
      by_cases hd : dom t ∈ (evs : V)
      · have h5 : ∀ i u, i ∈ (omega : V) → u ∈ app D (opair x (tgP α₀ (fsq t) i)) →
            ∃ ξ, opair (tgP α₀ (fsq t) i) ξ ∈ U ∧
              opair x (snoc (fsq t) (opair (opair (tgP α₀ (fsq t) i) ξ) u)) ∈ M ∧
                opair (dgC x) (snoc (fsq t) (opair (opair (tgP α₀ (fsq t) i) ξ) u)) ∉ W :=
                fun i u hi hu => by
          have h6 := h4.1 hd i hi u hu
          unfold ChP at h6
          push Not at h6
          exact h6
        by_cases h6 : ∃ i k, i ∈ dom t ∧ k ∈ (omega : V) ∧ dom t = dbl (pr i k) ∧
          app (psnd (app t i)) k ∈ app D (opair x (G (app t i)))
        · obtain ⟨i, k, hi, hk, h7, h8⟩ := h6
          have hio := mem_omega_subset hdo i hi
          have h9 : tgP α₀ (fsq t) i = G (app t i) := by
            rw [tgP_of_mem (hdq.symm ▸ hi), app_fsq htf hi]
          rw [← h9] at h8
          obtain ⟨ξ, h10, h11, h12⟩ := h5 i _ hio h8
          refine key _ _ h10 (hS.sub x _ hx (hS.tgP_mem hα₀ hq i) _ h8) h11 h12
            (fun h => (h hd).elim) fun i' k' hi' hk' h13 _ => ?_
          obtain ⟨rfl, rfl⟩ :=
            pr_inj hio hk (mem_omega_subset hdo i' hi') hk'
              (dbl_inj (pr_mem hio hk) (pr_mem (mem_omega_subset hdo i' hi') hk')
                (h7.symm.trans h13))
          exact ⟨by rw [pfst_opair, h9], rfl⟩
        · obtain ⟨u, hu⟩ := hS.ne x _ hx (hS.tgP_mem hα₀ hq ∅)
          obtain ⟨ξ, h10, h11, h12⟩ := h5 ∅ _ empty_mem_omega hu
          exact key _ _ h10 (hS.sub x _ hx (hS.tgP_mem hα₀ hq ∅) _ hu) h11 h12
            (fun h => (h hd).elim) fun i k hi hk h13 h14 => (h6 ⟨i, k, hi, hk, h13, h14⟩).elim
      · obtain ⟨u, hu, h5, h6⟩ :
            ∃ u, u ∈ κ ∧ opair x (snoc (fsq t) (opair (app σ (fsq (fsq t))) u)) ∈ M ∧
              opair (dgC x) (snoc (fsq t) (opair (app σ (fsq (fsq t))) u)) ∉ W := by
          have h5 := h4.2 hd
          unfold RsP at h5
          push Not at h5
          exact h5
        refine key _ u (hσ.app_mem (mem_FinSeq.2 ⟨_, hdo, isFunc_fsq hqf⟩)) hu h5 h6
          (fun _ => rfl) fun i k hi hk h7 => ?_
        exact (hd (h7 ▸ dbl_mem_evs (pr_mem (mem_omega_subset hdo i hi) hk))).elim
  have hwq := isFunc_fsq hw
  have hdw : ∀ k, k ∈ (omega : V) → dom (rst w k) = k :=
    fun k hk => (hw.rst (mem_omega_subset hk)).dom_eq
  refine ⟨fsq w, hwq, fun k hk => ?_, fun k hk hkE => ?_, fun i u hi hu => ?_⟩
  · rw [rst_fsq hw (mem_omega_subset hk)]; exact (h1 k hk).1.1
  · have h2 := (h1 k hk).2.1
    rw [hdw k hk] at h2
    rw [app_fsq hwq hk, app_fsq hw hk, h2 (mem_sdiff.1 hkE).2, rst_fsq hwq (mem_omega_subset hk),
      rst_fsq hw (mem_omega_subset hk)]
  · rw [app_fsq hw hi] at hu ⊢
    have hsi := succ_mem_omega hi
    have h2 := (h1 _ hsi).1.2.2 i (by rw [hdw _ hsi]; exact mem_succ.2 (.inr rfl)) u
    rw [hw.app_rst (mem_omega_subset hsi) (mem_succ.2 (.inr rfl))] at h2
    obtain ⟨k, hk, h3⟩ := h2 hu
    have hj := dbl_mem (pr_mem hi hk)
    have hij : i ∈ dbl (pr i k) := subset_dbl (pr_mem hi hk) _ (mem_pr hi hk).1
    have h4 := (h1 _ hj).2.2 i k (by rw [hdw _ hj]; exact hij) hk (hdw _ hj)
    rw [hw.app_rst (mem_omega_subset hj) hij, h3] at h4
    obtain ⟨h5, h6⟩ := h4 hu
    exact ⟨_, hj, by rw [app_fsq hw hj]; exact h5, by rw [app_fsq hw hj]; exact h6⟩

/-- **The second player has no winning strategy.** -/
theorem cone_not_wins_second_of_dcon (h : AD V) (hDC : DCon (FinSeq (prod U 𝓕))) (h𝓕 : 𝓕 ⊆ Fnd κ)
    (hDC' : DCon (FinSeq (prod (prod U κ) (funcs omega κ))))
    (hcov : ∀ α f, f ∈ Fnd κ → opair α (app c f) ∈ U → ∃ f', f' ∈ 𝓕 ∧ CEq f' f)
    (hwin : ∀ x w, x ∈ Rl V → IsFunc w omega (prod U κ) →
    (∀ k, k ∈ (omega : V) → opair x (rst w k) ∈ M) →
    (∀ i u, i ∈ (omega : V) → u ∈ app D (opair x (pfst (pfst (app w i)))) →
    ∃ j, j ∈ (omega : V) ∧ pfst (pfst (app w j)) = pfst (pfst (app w i)) ∧ psnd (app w j) = u) →
    fsq w ∈ A) : ¬ ∃ σ, Wins U σ (omega \ evs) (funcs omega U \ A) := by
  rintro ⟨σ, hσ, h1⟩
  obtain ⟨W, r, hW⟩ := exists_lostP κ α₀ U D M σ
  obtain ⟨x, hx, h2, h3⟩ :=
    exists_not_lost_of_dcon hS hα₀ h hDC h𝓕 hcov hσ fun x q hx hq => (hW x q hx hq).1
  obtain ⟨w, hw, h4, h5, h6⟩ :=
    exists_run_of_dcon hS hα₀ hDC' hσ (fun q hq => (hW x q hx hq).2) hx h2 h3
  exact (mem_sdiff.1 (h1 _ (isFunc_fsq hw) h5)).2 (hwin x w hx hw h4 h6)

end ConeGame

/-! ### The game for a system of codes -/

section Game

variable {κ c ρ S L R g I x y z w α u j a i b t U q σ : V}

/-- **The second player has no winning strategy** in the game in which the first player has to
produce a list of answers that describe only elements of the union of the sets with the given codes.
-/
theorem not_wins_second_of_dcon (hS : IsCodeSys κ ρ S L R g I) (h : AD V) {𝓕 : V}
    (hDC : DCon (FinSeq (prod (uuC κ c ρ L I) 𝓕))) (h𝓕 : 𝓕 ⊆ Fnd κ)
    (hDC' : DCon (FinSeq (prod (prod (uuC κ c ρ L I) κ) (funcs omega κ))))
    (hcov : ∀ α f, f ∈ Fnd κ → opair α (app c f) ∈ uuC κ c ρ L I → ∃ f', f' ∈ 𝓕 ∧ CEq f' f)
    (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (h0 : ∃ α, α ∈ ρ) :
    ¬ ∃ σ, Wins (uuC κ c ρ L I) σ (omega \ evs)
    (funcs omega (uuC κ c ρ L I) \
    sep (funcs omega (uuC κ c ρ L I)) fun p =>
    app (lam (funcs omega (uuC κ c ρ L I)) (asR (bbC κ c ρ S L R I))) p ∈ wwC (ddC ρ S R)) := by
  obtain ⟨α₀, hα₀⟩ := h0
  refine cone_not_wins_second_of_dcon (hS.isConeSys h hκ hc ⟨α₀, hα₀⟩) hα₀ h hDC h𝓕 hDC' hcov
    fun x w hx hw hM hex => ?_
  have h1 : fsq w ∈ funcs omega (uuC κ c ρ L I) := mem_funcs.2 (isFunc_fsq hw)
  rw [mem_sep, app_lam h1]
  refine ⟨h1, (mem_sep).2 ⟨asR_mem _ _, fun i hi y hy h2 => ?_⟩⟩
  have hα : tgC w i ∈ ρ := by
    obtain ⟨p, u, hp, -, h3⟩ := mem_prod.1 (hw.app_mem hi)
    obtain ⟨α, f, ⟨hα, -, -⟩, rfl⟩ := (mem_mvU hc).1 hp
    rwa [tgC, h3, pfst_opair, pfst_opair]
  exact mem_ddC.2 ⟨_, hα, hy,
    hS.tru_of_rlC hx (app_asR_bbC hx hw hM) hi hα
      (fun j hj => hex i _ hi ((mem_dmC hx hα).2 ⟨j, hj, rfl⟩)) h2⟩

/-- **Every element of the union is described in a run.** For a strategy `σ` of the first player and
an element `y` of the union of the sets with the given codes there is a run in which the first
player follows `σ` and whose list of answers describes `y` at the first move of the second player.
-/
theorem exists_run_of_tru_of_dcon (hS : IsCodeSys κ ρ S L R g I) (h : AD V) {𝓕 : V}
    (hDC : DCon (FinSeq (prod (uuC κ c ρ L I) 𝓕))) (h𝓕 : 𝓕 ⊆ Fnd κ)
    (hcov : ∀ α f, f ∈ Fnd κ → opair α (app c f) ∈ uuC κ c ρ L I → ∃ f', f' ∈ 𝓕 ∧ CEq f' f)
    (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (hσ : IsFunc σ (FinSeq (uuC κ c ρ L I)) (uuC κ c ρ L I))
    (hy : y ∈ ddC ρ S R) :
    ∃ p, IsFunc p omega (uuC κ c ρ L I) ∧ Follows σ evs p ∧
    RlC (asR (bbC κ c ρ S L R I) p) (succ ∅) y := by
  obtain ⟨α, hα, hyR, hyt⟩ := mem_ddC.1 hy
  obtain ⟨hC, hR, hI⟩ := hS α hα
  have hsys := hS.isConeSys h hκ hc ⟨α, hα⟩
  have hdg := isDegree_Dg (V := V)
  have ho := empty_mem_omega (V := V)
  obtain ⟨U, hU⟩ : ∃ U, U = uuC κ c ρ L I := ⟨_, rfl⟩
  rw [← hU] at hσ ⊢
  -- the terms are pairs of a move and a function that represents it
  let F : V → V → V := fun s i => psnd (app s i)
  let N : V → V → Prop := fun f x => NrC L I x α (app f x) ∧ ¬ VlC S L I x α (app f x) y
  let M : V → V → V → Prop :=
    fun f f' x => MmC S L I x α (app f x) (app f' x) ∧ VlC S L I x α (app f' x) y
  let Rt : V → V → Prop :=
    fun s z => app c (psnd z) = psnd (pfst z) ∧ (dom s ∈ (evs : V) → pfst z = app σ (fsq s)) ∧
      (dom s = succ ∅ → pfst (pfst z) = α ∧ Cn Dg fun x => app (psnd z) x = ixC I α x (app R α)) ∧
        (∀ k, k ∈ (omega : V) → dom s = succ (dbl (pr ∅ k)) →
          pfst (pfst z) = α ∧ Cn Dg fun x => app (psnd z) x = ixC I α x k) ∧
          ∀ i, i ∈ dom s → dom s = succ (dbl (pr (succ i) ∅)) → (Cn Dg fun x => N (F s i) x) →
            pfst (pfst z) = α ∧ Cn Dg fun x => M (F s i) (psnd z) x
  have hstep : ∀ s, s ∈ FinSeq (prod U (Fnd κ)) → ∃ z, z ∈ prod U (Fnd κ) ∧ True ∧ Rt s z :=
      fun s hs => by
    obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
    have h01 : succ (∅ : V) = succ (dbl ∅) := by rw [dbl_empty]
    have hpr : ∀ m k : V, m ∈ (omega : V) → k ∈ (omega : V) → pr m k ≠ ∅ :=
      fun m k hm hk h2 => notMem_empty m (h2 ▸ (mem_pr hm hk).1)
    by_cases hE : dom s ∈ (evs : V)
    · have h2 : app σ (fsq s) ∈ U := hσ.app_mem (mem_FinSeq.2 ⟨_, hd, isFunc_fsq hsf⟩)
      obtain ⟨β, f, ⟨-, hf, -⟩, h3⟩ := (mem_mvU hc).1 (hU ▸ h2)
      refine ⟨opair (app σ (fsq s)) f, opair_mem_prod.2 ⟨h2, hf⟩,
        trivial, by rw [pfst_opair, psnd_opair, h3, psnd_opair], fun _ => pfst_opair _ _,
        fun h4 => ?_, fun k hk h4 => ?_, fun i hi h4 => ?_⟩
      · exact (succ_dbl_notMem_evs ho (h01 ▸ h4 ▸ hE)).elim
      · exact (succ_dbl_notMem_evs (pr_mem ho hk) (h4 ▸ hE)).elim
      · exact (succ_dbl_notMem_evs (pr_mem (succ_mem_omega (mem_omega_subset hd i hi)) ho)
          (h4 ▸ hE)).elim
    · obtain ⟨m, hm, h2 | h2⟩ := dbl_cases hd
      · exact (hE (h2 ▸ dbl_mem_evs hm)).elim
      have hsd : ∀ {e e' : V}, e ∈ (omega : V) → e' ∈ (omega : V) → succ (dbl e) = succ (dbl e') →
          e = e' := fun he he' h3 => dbl_inj he he' (succ_inj h3)
      have hmove : ∀ f, f ∈ Fnd κ → opair α (app c f) ∈ uuC κ c ρ L I →
          opair (opair α (app c f)) f ∈ prod U (Fnd κ) :=
          fun f hf h3 => opair_mem_prod.2 ⟨hU ▸ h3, hf⟩
      by_cases hm0 : m = ∅
      · subst hm0
        obtain ⟨f, hf, h3, h4⟩ := hS.exists_move h hκ hc hα hR
        refine ⟨_, hmove f hf h3, trivial, by rw [pfst_opair, psnd_opair, psnd_opair],
          fun h5 => (hE h5).elim, fun _ => ⟨by rw [pfst_opair, pfst_opair], by rwa [psnd_opair]⟩,
          fun k hk h5 => ?_, fun i hi h5 => ?_⟩
        · exact (hpr _ _ ho hk (hsd ho (pr_mem ho hk) (h2.symm.trans h5)).symm).elim
        · have hi' := succ_mem_omega (mem_omega_subset hd i hi)
          exact (hpr _ _ hi' ho (hsd ho (pr_mem hi' ho) (h2.symm.trans h5)).symm).elim
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_pr hm hm0
      have h1' : dom s = succ ∅ → False := fun h5 => hm0 (hsd hm ho (h2.symm.trans (h5.trans h01)))
      by_cases ha0 : a = ∅
      · subst ha0
        obtain ⟨f, hf, h3, h4⟩ := hS.exists_move h hκ hc hα (hC.omega_subset _ hb)
        refine ⟨_, hmove f hf h3, trivial, by rw [pfst_opair, psnd_opair, psnd_opair],
          fun h5 => (hE h5).elim, fun h5 => (h1' h5).elim, fun k hk h5 => ?_, fun i hi h5 => ?_⟩
        · obtain ⟨-, rfl⟩ := pr_inj ho hb ho hk (hsd hm (pr_mem ho hk) (h2.symm.trans h5))
          exact ⟨by rw [pfst_opair, pfst_opair], by rwa [psnd_opair]⟩
        · have hi' := succ_mem_omega (mem_omega_subset hd i hi)
          exact (succ_ne_empty
            _ (pr_inj ho hb hi' ho (hsd hm (pr_mem hi' ho) (h2.symm.trans h5))).1.symm).elim
      have h2' : ∀ k, k ∈ (omega : V) → dom s = succ (dbl (pr ∅ k)) → False :=
        fun k hk h5 => ha0 (pr_inj ha hb ho hk (hsd hm (pr_mem ho hk) (h2.symm.trans h5))).1
      by_cases h3 : ∃ i, i ∈ dom s ∧ a = succ i ∧ Cn Dg fun x => N (F s i) x
      · obtain ⟨i, hi, rfl, h4⟩ := h3
        obtain ⟨p₀, f₀, -, hf₀, h5⟩ := mem_prod.1 (hsf.app_mem hi)
        have h6 : F s i = f₀ := by change psnd (app s i) = f₀; rw [h5, psnd_opair]
        rw [h6] at h4
        obtain ⟨f, hf, h7, h8⟩ := hS.exists_witness h hκ hc hα hf₀ h4
        refine ⟨_, hmove f hf h7, trivial, by rw [pfst_opair, psnd_opair, psnd_opair],
          fun h5 => (hE h5).elim, fun h5 => (h1' h5).elim, fun k hk h5 => (h2' k hk h5).elim,
          fun i' hi' h5 _ => ?_⟩
        have hi1 := succ_mem_omega (mem_omega_subset hd i' hi')
        obtain rfl := succ_inj (pr_inj ha hb hi1 ho (hsd hm (pr_mem hi1 ho) (h2.symm.trans h5))).1
        exact ⟨by rw [pfst_opair, pfst_opair], by rw [psnd_opair, h6]; exact h8⟩
      · obtain ⟨f, hf, h4, -⟩ := hS.exists_move h hκ hc hα hR
        refine ⟨_, hmove f hf h4, trivial, by rw [pfst_opair, psnd_opair, psnd_opair],
          fun h5 => (hE h5).elim, fun h5 => (h1' h5).elim, fun k hk h5 => (h2' k hk h5).elim,
          fun i hi h5 h6 => ?_⟩
        have hi1 := succ_mem_omega (mem_omega_subset hd i hi)
        exact (h3 ⟨i, hi, (pr_inj ha hb hi1 ho (hsd hm (pr_mem hi1 ho) (h2.symm.trans h5))).1,
          h6⟩).elim
  -- the functions can be taken from the small set
  rw [← hU] at hDC hcov
  have hsub : prod U 𝓕 ⊆ prod U (Fnd κ) := fun z hz => by
    obtain ⟨a, f, ha, hf, rfl⟩ := mem_prod.1 hz
    exact opair_mem_prod.2 ⟨ha, h𝓕 f hf⟩
  obtain ⟨w, hw, h1⟩ := hDC.exists_run (P := fun _ => True) (R := Rt) trivial fun s hs _ => by
    obtain ⟨z, hz, -, h1, h2, h3, h4, h5⟩ := hstep s (FinSeq_mono hsub s hs)
    obtain ⟨a, f, ha, hf, rfl⟩ := mem_prod.1 hz
    rw [pfst_opair, psnd_opair] at h1
    simp only [pfst_opair, psnd_opair] at h2 h3 h4 h5
    obtain ⟨f', hf', h6⟩ := hcov (pfst a) f hf (by
      rw [h1, ← (hsys.tag_mem (show a ∈ uuC κ c ρ L I from hU ▸ ha)).2]; exact ha)
    refine ⟨opair a f', opair_mem_prod.2 ⟨ha, hf'⟩, trivial, ?_⟩
    simp only [Rt, pfst_opair, psnd_opair]
    refine ⟨((hc.app_eq_iff h hκ.1 (h𝓕 f' hf') hf).2 h6).trans h1, h2, fun e => ?_, fun k hk e => ?_,
      fun i hi e h7 => ?_⟩
    · exact ⟨(h3 e).1, ((h3 e).2.and hdg h6).mono fun x _ h8 => h8.2.trans h8.1⟩
    · exact ⟨(h4 k hk e).1, ((h4 k hk e).2.and hdg h6).mono fun x _ h8 => h8.2.trans h8.1⟩
    · refine ⟨(h5 i hi e h7).1, ((h5 i hi e h7).2.and hdg h6).mono fun x _ h8 => ?_⟩
      have h9 : app f' x = app f x := h8.2
      change MmC S L I x α (app (F s i) x) (app f' x) ∧ VlC S L I x α (app f' x) y
      rw [h9]; exact h8.1
  have hw := hw.isFn.isFunc fun i hi => hsub _ (hw.app_mem hi)
  have hdw : ∀ k, k ∈ (omega : V) → dom (rst w k) = k :=
    fun k hk => (hw.rst (mem_omega_subset hk)).dom_eq
  have hwm : ∀ i, i ∈ (omega : V) → ∃ p f, p ∈ U ∧ f ∈ Fnd κ ∧ app w i = opair p f :=
    fun i hi => mem_prod.1 (hw.app_mem hi)
  have hFw : ∀ i, i ∈ (omega : V) → F w i ∈ Fnd κ := fun i hi => by
    obtain ⟨p, f, -, hf, h2⟩ := hwm i hi
    change psnd (app w i) ∈ Fnd κ; rwa [h2, psnd_opair]
  have hone := succ_mem_omega ho
  have hpo := isFunc_fsq hw
  -- the properties of the terms of the run
  have c1 := (h1 _ hone).2.2.2.1 (hdw _ hone)
  have c2 : ∀ k, k ∈ (omega : V) → _ :=
    fun k hk => (h1 _ (succ_mem_omega (dbl_mem (pr_mem ho hk)))).2.2.2.2.1 k hk
      (hdw _ (succ_mem_omega (dbl_mem (pr_mem ho hk))))
  have hBo : ∀ i, i ∈ (omega : V) → succ (dbl (pr (succ i) ∅)) ∈ (omega : V) :=
    fun i hi => succ_mem_omega (dbl_mem (pr_mem (succ_mem_omega hi) ho))
  have c3 : ∀ i, i ∈ (omega : V) →
      Cn Dg fun x => N (F w i) x → pfst (pfst (app w (succ (dbl (pr (succ i) ∅))))) = α ∧
        M (F w i) (F w (succ (dbl (pr (succ i) ∅)))) x := fun i hi => by
    have h2 := pr_mem (succ_mem_omega hi) ho
    have hib : i ∈ succ (dbl (pr (succ i) ∅)) :=
      mem_succ.2
        (.inl (subset_dbl h2
          _ ((isOrd_of_mem_omega h2).trans (mem_succ.2 (.inr rfl))
            (mem_pr (succ_mem_omega hi) ho).1)))
    have h3 := (h1 _ (hBo i hi)).2.2.2.2.2 i (by rw [hdw _ (hBo i hi)]; exact hib)
      (hdw _ (hBo i hi))
    have h4 : F (rst w (succ (dbl (pr (succ i) ∅)))) i = F w i :=
      congrArg psnd (hw.app_rst (mem_omega_subset (hBo i hi)) hib)
    rw [h4] at h3
    rcases Cn.dich h hdg (P := fun x => N (F w i) x) (fun x z hx hz h5 h6 h7 => by
      have h8 := (mem_Fnd.1 (hFw i hi)).2 x hx z hz h5 h6
      exact ⟨by rw [← h8, ← hS.nrC_congr hx hz h5 h6 hα]; exact h7.1, by
          rw [← h8, ← hS.vlC_congr hx hz h5 h6 hα]; exact h7.2⟩) with h5 | h5
    · obtain ⟨h6, h7⟩ := h3 h5
      exact h7.mono fun x _ h8 _ => ⟨h6, h8⟩
    · exact h5.mono fun x _ h6 h7 => (h6 h7).elim
  have hrep : ∀ k, k ∈ (omega : V) → IsRepP c (rst w k) := fun k hk i hi => by
    rw [hdw k hk] at hi
    rw [hw.app_rst (mem_omega_subset hk) hi]
    exact (h1 i (mem_omega_subset hk i hi)).2.1
  refine ⟨fsq w, hpo, fun n hn hnE => ?_, ?_⟩
  · rw [app_fsq hw hn, (h1 n hn).2.2.1 (by rwa [hdw n hn]), rst_fsq hw (mem_omega_subset hn)]
  -- a real at which all terms have their properties and from which `y` is computed
  obtain ⟨x, hx, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ :=
    ((((cn_cone hyR).and hdg c1.2).and hdg (Cn.all h hdg fun k hk => (c2 k hk).2)).and hdg
      (Cn.all h hdg c3)).and hdg
        (Cn.all h hdg (P := fun k x => opair x (evP (rst w k) x) ∈ mmC κ c ρ S L R I) fun k hk =>
          hsys.rep _ (mem_FinSeq.2 ⟨k, hk, by
            have h7 := hw.rst (mem_omega_subset hk)
            rw [hU] at h7
            exact h7⟩) (hrep k hk)) |>.exists hdg
  have hev := isFunc_evP hw hx
  have hea : ∀ i, i ∈ (omega : V) → tgC (evP w x) i = pfst (pfst (app w i)) ∧
      psnd (app (evP w x) i) = app (F w i) x := fun i hi => by
    rw [tgC, app_evP (by rwa [hw.dom_eq]), pfst_opair, psnd_opair]; exact ⟨rfl, rfl⟩
  rw [← fsq_evP hw hx]
  subst hU
  have hans := app_asR_bbC hx hev fun k hk => by
    rw [rst_evP hw hx (mem_omega_subset hk)]; exact h6 k hk
  refine hS.rlC_of_tru hα hx hans hone ((hea _ hone).1.trans c1.1) ((hea _ hone).2.trans h3)
    (mem_sgR.2 ⟨hyR, h2⟩) hyt (fun k hk => ?_) fun m hm hmt h7 h8 => ?_
  · have h9 := succ_mem_omega (dbl_mem (pr_mem ho hk))
    exact ⟨_, h9, (hea _ h9).1.trans (c2 k hk).1, (hea _ h9).2.trans (h4 k hk)⟩
  · rw [(hea m hm).2] at h7 h8 ⊢
    obtain ⟨h9, h10, h11⟩ := h5 m hm ⟨h7, h8⟩
    exact ⟨_, hBo m hm, (hea _ (hBo m hm)).1.trans h9, by rw [(hea _ (hBo m hm)).2]; exact h10, by
        rw [(hea _ (hBo m hm)).2]; exact h11⟩

end Game

/-! ### Games on small sets -/

section Transfer

variable {M N E P Q J r s q σ l θ f A : V} {n : ℕ}

/-- The sequence `J ∘ s`. -/
noncomputable def mvSq (J s : V) : V := lam (dom s) fun i => app J (app s i)

@[defn] protected theorem DT.mvSq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => mvSq (f c) (g c) := by unfold DerivedModel.mvSq; prove_def

theorem isFunc_mvSq {d : V} (hJ : IsFunc J M N) (hs : IsFunc s d M) : IsFunc (mvSq J s) d N := by
  rw [mvSq, hs.dom_eq]
  exact (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hJ.app_mem (hs.app_mem hi)

theorem app_mvSq {d i : V} (hs : IsFunc s d M) (hi : i ∈ d) : app (mvSq J s) i = app J (app s i) := by
  rw [mvSq, hs.dom_eq]; exact app_lam hi

theorem rst_mvSq {k : V} (hJ : IsFunc J M N) (hq : IsFunc q omega M) (hk : k ⊆ omega) :
    rst (mvSq J q) k = mvSq J (rst q k) :=
  ((isFunc_mvSq hJ hq).rst hk).ext (isFunc_mvSq hJ (hq.rst hk)) fun i hi => by
    rw [(isFunc_mvSq hJ hq).app_rst hk hi, app_mvSq hq (hk i hi), app_mvSq (hq.rst hk) hi,
      hq.app_rst hk hi]

/-- A winning strategy is carried along a bijection. -/
theorem wins_of_bij (hJ : IsFunc J M N) (hr : IsFunc r N M) (h1 : ∀ b, b ∈ N → app J (app r b) = b)
    (hσ : Wins N σ E Q) (hP : ∀ q, IsFunc q omega M → mvSq J q ∈ Q → q ∈ P) : ∃ σ', Wins M σ' E P := by
  have hm : ∀ s, s ∈ FinSeq M → mvSq J s ∈ FinSeq N := fun s hs =>
    let ⟨n, hn, h2⟩ := mem_FinSeq.1 hs; mem_FinSeq.2 ⟨n, hn, isFunc_mvSq hJ h2⟩
  refine ⟨lam (FinSeq M) fun s => app r (app σ (mvSq J s)), (isFn_lam _).isFunc fun s hs => by
    rw [app_lam hs]; exact hr.app_mem (hσ.1.app_mem (hm s hs)), fun q hq hf => hP q hq ?_⟩
  refine hσ.2 _ (isFunc_mvSq hJ hq) fun n hn hnE => ?_
  have h2 := hq.rst_mem_FinSeq hn
  rw [app_mvSq hq hn, hf n hn hnE, app_lam h2, h1 _ (hσ.1.app_mem (hm _ h2)),
    rst_mvSq hJ hq (mem_omega_subset hn)]

theorem isImR_of_leC (hM : M ≼ᶜ l) (hl : IsImR l) (h0 : ∃ a, a ∈ M) : IsImR M := by
  obtain ⟨j, hj, hinj⟩ := hM
  refine hl.of_cover (F := fun x => sUnion (sep M fun m => app j m = x)) h0 fun m hm =>
    ⟨app j m, hj.app_mem hm, SetModel.ext fun z => ?_⟩
  rw [mem_sUnion]
  constructor
  · rintro ⟨m', hm', hz⟩
    obtain ⟨hm', h1⟩ := (mem_sep).1 hm'
    rwa [← hinj _ _ hm' hm h1]
  · exact fun hz => ⟨m, (mem_sep).2 ⟨hm, rfl⟩, hz⟩

/-- **Determinacy of games on small sets.** If the games on the nonzero ordinals below `Θ` with a
payoff set `{p : f(p) ∈ A}` are determined, for all continuous `f` and all sets `A` of reals, then
so are the games on the nonempty sets that inject into an ordinal below `Θ`. -/
theorem isDet_of_leC (hdet : ∀ l f A : V, l ∈ θ → l ≠ ∅ → IsCtsM l f → A ⊆ Rl V →
      IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)) (hθ : IsTheta θ) (hl : l ∈ θ)
    (hM : M ≼ᶜ l) (h0 : ∃ a, a ∈ M) (hf : IsCtsM M f) (hA : A ⊆ Rl V) :
    IsDet M evs (sep (funcs omega M) fun p => app f p ∈ A) := by
  have hlO := hθ.isOrd.mem hl
  obtain ⟨a₀, ha₀⟩ := h0
  have hlI : IsImR l := hθ.isImR hl fun h2 => by
    obtain ⟨j, hj, -⟩ := hM; exact notMem_empty _ (h2 ▸ hj.app_mem ha₀)
  have hMI := isImR_of_leC hM hlI ⟨a₀, ha₀⟩
  obtain ⟨j, hj, hinj⟩ := hM
  -- the order type `β` of the image of `M` in `l`
  let I : V := repl M (app j)
  have hIm : ∀ m, m ∈ M → app j m ∈ I := fun m hm => mem_repl_of_mem hm
  have hIO : ∀ a, a ∈ I → IsOrd a := fun a ha => by
    obtain ⟨m, hm, rfl⟩ := (mem_repl).1 ha; exact hlO.mem (hj.app_mem hm)
  obtain ⟨β, hβ⟩ : ∃ β, β = col I I := ⟨_, rfl⟩
  have hβO : IsOrd β := hβ ▸ isOrd_otp hIO
  have hJv : ∀ m, m ∈ M → app (lam M fun m => col I (app j m)) m = col I (app j m) :=
    fun m hm => app_lam hm
  obtain ⟨J, hJd⟩ : ∃ J, J = lam M fun m => col I (app j m) := ⟨_, rfl⟩
  rw [← hJd] at hJv
  have hJ : IsFunc J M β := hJd ▸ (isFn_lam _).isFunc fun m hm => by
    rw [app_lam hm, hβ]; exact col_mem_col (hIm m hm) (hIm m hm)
  have hJi : ∀ m m', m ∈ M → m' ∈ M → app J m = app J m' → m = m' := fun m m' hm hm' h1 => by
    rw [hJv m hm, hJv m' hm'] at h1
    exact hinj _ _ hm hm' ((isExt_of_isOrd hIO).col_inj (hIm m hm) (hIm m' hm') h1)
  have hJs : ∀ b, b ∈ β → ∃ m, m ∈ M ∧ app J m = b := fun b hb => by
    rw [hβ] at hb
    obtain ⟨a, ha, -, rfl⟩ := mem_col.1 hb
    obtain ⟨m, hm, rfl⟩ := (mem_repl).1 ha
    exact ⟨m, hm, hJv m hm⟩
  obtain ⟨r, hr, hr1⟩ := exists_fn_of_unique (R := fun b m => m ∈ M ∧ app J m = b) β hJs
    fun b hb m m' h1 h2 => hJi m m' h1.1 h2.1 (h1.2.trans h2.2.symm)
  have hr : IsFunc r β M := hr.isFunc fun b hb => (hr1 b hb).1
  have hrJ : ∀ m, m ∈ M → app r (app J m) = m := fun m hm =>
    hJi _ _ (hr1 _ (hJ.app_mem hm)).1 hm (hr1 _ (hJ.app_mem hm)).2
  have hβθ : β ∈ θ := hθ.mem_of_isImR hβO (hMI.image (F := app J) (fun m hm => hJ.app_mem hm) hJs)
  have hβ0 : β ≠ ∅ := fun h1 => notMem_empty _ (h1 ▸ hJ.app_mem ha₀)
  -- the payoff on `β`
  have hc : ∀ p, p ∈ funcs omega β → mvSq r p ∈ funcs omega M :=
    fun p hp => mem_funcs.2 (isFunc_mvSq hr (mem_funcs.1 hp))
  have hg : ∀ p, p ∈ funcs omega β → app (lam (funcs omega β) fun p => app f (mvSq r p)) p =
      app f (mvSq r p) := fun p hp => app_lam hp
  have hcts : IsCtsM β (lam (funcs omega β) fun p => app f (mvSq r p)) := by
    refine ⟨(isFn_lam _).isFunc fun p hp => by rw [app_lam hp]; exact hf.1.app_mem (hc p hp),
      fun p k hp hk => ?_⟩
    obtain ⟨m, hm, h1⟩ := hf.2 _ k (hc p hp) hk
    refine ⟨m, hm, fun q hq h2 => ?_⟩
    rw [hg p hp, hg q hq]
    refine h1 _ (hc q hq) ?_
    rw [rst_mvSq hr (mem_funcs.1 hq) (mem_omega_subset hm),
      rst_mvSq hr (mem_funcs.1 hp) (mem_omega_subset hm), h2]
  have hback : ∀ q, IsFunc q omega M → mvSq r (mvSq J q) = q := fun q hq =>
    (isFunc_mvSq hr (isFunc_mvSq hJ hq)).ext hq fun i hi => by
      rw [app_mvSq (isFunc_mvSq hJ hq) hi, app_mvSq hq hi, hrJ _ (hq.app_mem hi)]
  have hiff : ∀ q, IsFunc q omega M →
      (mvSq J q ∈ sep (funcs omega β) (fun p =>
        app (lam (funcs omega β) fun p => app f (mvSq r p)) p ∈ A) ↔ app f q ∈ A) := fun q hq => by
    have h1 := mem_funcs.2 (isFunc_mvSq hJ hq)
    rw [(mem_sep), hg _ h1, hback q hq, and_iff_right h1]
  rcases hdet β _ A hβθ hβ0 hcts hA with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · exact .inl (wins_of_bij hJ hr (fun b hb => (hr1 b hb).2) hσ fun q hq h1 =>
      (mem_sep).2 ⟨mem_funcs.2 hq, (hiff q hq).1 h1⟩)
  · exact .inr (wins_of_bij hJ hr (fun b hb => (hr1 b hb).2) hσ fun q hq h1 =>
      mem_sdiff.2 ⟨mem_funcs.2 hq, fun h2 => (mem_sdiff.1 h1).2 ((hiff q hq).2 ((mem_sep).1 h2).2)⟩)

/-- The sequences of elements of an image of the reals form an image of the reals, with countable
choice for the reals. -/
theorem isImR_funcs_omega (hc : CCRl V) (hM : IsImR M) : IsImR (funcs omega M) := by
  obtain ⟨g, hg, hg'⟩ := hM
  refine isImR_of (F := fun x => lam omega fun k => app g (row k x))
    (fun x hx => mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]; exact hg.app_mem (row_mem hx hk))) fun p hp => ?_
  have hp := mem_funcs.1 hp
  obtain ⟨F, hF, h1⟩ := hc.exists_seq (P := fun k x => app g x = app p k)
    fun k hk => hg' _ (hp.app_mem hk)
  obtain ⟨x, hx, h2⟩ := exists_row hF
  exact ⟨x, hx, (isFn_lam omega).ext hp.isFn fun k hk => by rw [app_lam hk, h2 k hk, h1 k hk]⟩

end Transfer

/-! ### Suslin representations -/

/-- **Sets with infinitary codes are Suslin** under AD, uniformization, dependent choice for the
reals and the determinacy of the games on the ordinals below `Θ`. -/
theorem isSuslin_cdA (h : AD V) (hD : DCon (Rl V)) (hU : UnifRl V) {θ S l i : V} (hθ : IsTheta θ)
    (hdet : ∀ l f A : V, l ∈ θ → l ≠ ∅ → IsCtsM l f → A ⊆ Rl V →
      IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)) (hS : IsCode S l) (hi : i ∈ l) :
    IsSuslin (cdA S i) := by
  have ho := empty_mem_omega (V := V)
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  obtain ⟨c, hc⟩ := hU.exists_isUltRk h hD hκ
  have hIx := h.isIndexing_std hκ hS
  have hγ := hIx.bd
  obtain ⟨F, -, hF⟩ := hU.exists_isOmNm hκ (mem_Fnd.1 hγ).1 fun x hx => hS.exists_mem_gmN hx
  -- one code, with the tag `∅`
  let ρ : V := succ ∅
  have h0ρ : (∅ : V) ∈ ρ := mem_succ.2 (.inr rfl)
  have hρ : ∀ α, α ∈ ρ → α = ∅ := fun α hα => (mem_succ.1 hα).resolve_left (notMem_empty _)
  let K : V → V := fun a => lam ρ fun _ => a
  have hK : ∀ a α, α ∈ ρ → app (K a) α = a := fun a α hα => app_lam hα
  have hSys : IsCodeSys κ ρ (K S) (K l) (K i) (K (gmN S l)) (K (ixN S l)) := fun α hα => by
    rw [hK _ α hα, hK _ α hα, hK _ α hα, hK _ α hα, hK _ α hα]; exact ⟨hS, hi, hIx⟩
  have hdd : ddC ρ (K S) (K i) = cdA S i := SetModel.ext fun y => by
    rw [mem_ddC, mem_cdA]
    constructor
    · rintro ⟨α, hα, h1⟩; rwa [hK _ α hα, hK _ α hα] at h1
    · intro h1; exact ⟨∅, h0ρ, by rwa [hK _ _ h0ρ, hK _ _ h0ρ]⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = uuC κ c ρ (K l) (K (ixN S l)) := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hSys.exists_mem_uuC hκ.1 hc ⟨∅, h0ρ⟩
  -- the functions that represent moves have codes
  have hcov : ∀ α f, f ∈ Fnd κ → opair α (app c f) ∈ uuC κ c ρ (K l) (K (ixN S l)) →
      ∃ f', f' ∈ ndC κ F ∧ CEq f' f := fun α f hf h1 => by
    obtain ⟨α', f₁, ⟨hα', hf₁, h2⟩, h3⟩ := (mem_mvU hc).1 h1
    obtain ⟨rfl, h4⟩ := opair_inj.1 h3
    have h5 : CLt f₁ (gmN S l) := h2.mono fun x hx h6 => by
      obtain ⟨j, hj, h7⟩ := (mem_dmC hx hα').1 h6
      rw [hK _ _ hα'] at hj
      rw [ixC, hK _ _ hα'] at h7
      rw [h7]; exact hIx.val x j hx hj
    have h6 := (hc.app_eq_iff h hκ.1 hf hf₁).1 h4
    exact exists_mem_ndC hκ.1 hγ hF h hf
      ((h5.and isDegree_Dg h6).mono fun x _ h7 => by
        have h8 : app f x = app f₁ x := h7.2
        rw [h8]; exact h7.1)
  -- the size of the set of the moves
  obtain ⟨g, hg, -, -⟩ := AD.exists_isNm_bndC hκ.1 hγ hF h hc
  have hκθ : κ ∈ θ := h.hartogs_mem_theta hθ hθ.omega_mem (Subset.refl _) hκ.1 hκ.2
  have hωκ : (omega : V) ∈ κ := (hκ.2 _).2 ⟨isOrd_omega, .refl _⟩
  have hκI : IsImR κ := hθ.isImR hκθ fun h1 => notMem_empty _ (h1 ▸ hωκ)
  let l' : V := omega ∪ app c (gmN S l)
  have hcO : IsOrd (app c (gmN S l)) := hc.isOrd_app hκ.1 hγ
  have hl'θ : l' ∈ θ := by
    refine hθ.isOrd.union_mem hθ.omega_mem ?_
    by_cases h1 : ∃ ξ, ξ ∈ app c (gmN S l)
    · exact hθ.mem_of_isImR hcO (isImR_Rl.of_cover (F := app g) h1 fun ξ hξ =>
        let ⟨w, hw, h2⟩ := hg.2.2 ξ hξ; ⟨w, bndC_subset w hw, h2⟩)
    · rw [eq_empty_iff.2 fun ξ hξ => h1 ⟨ξ, hξ⟩]
      exact hθ.isOrd.trans ho hθ.omega_mem
  have hl' : IsOrd l' := hθ.isOrd.mem hl'θ
  have hωl' : omega ⊆ l' := fun z hz => mem_union.2 (.inl hz)
  have hl'I : IsImR l' := hθ.isImR hl'θ fun h1 => notMem_empty _ (h1 ▸ hωl' _ ho)
  have hUl : uuC κ c ρ (K l) (K (ixN S l)) ≼ᶜ l' :=
    hSys.uuC_leC hc hl' hωl' (leC_of_subset fun α hα => hωl' _ (hρ α hα ▸ ho)) fun α hα => by
      rw [hK _ α hα]; exact fun z hz => mem_union.2 (.inr hz)
  have hUI := isImR_of_leC hUl hl'I ⟨p₀, hp₀⟩
  -- dependent choice for the sets that are used
  have hnI : IsImR (ndC κ F) := isImR_ndC (by
    obtain ⟨α, f, ⟨-, hf, -⟩, h1⟩ := (mem_mvU hc).1 hp₀
    obtain ⟨f', hf', -⟩ := hcov α f hf (h1 ▸ hp₀)
    exact ⟨f', hf'⟩)
  have hD1 := (hUI.prod hnI).FinSeq.dcon hD
  have hD2 := ((hUI.prod hκI).prod (isImR_funcs_omega hD.ccRl hκI)).FinSeq.dcon hD
  have hnF : ndC κ F ⊆ Fnd κ := fun f hf => (ndC_mem hκ.1 hγ hF hf).1
  -- the first player wins
  have hdet' := isDet_of_leC hdet hθ hl'θ hUl ⟨p₀, hp₀⟩
    (isCtsM_asR (uuC κ c ρ (K l) (K (ixN S l))) (bbC κ c ρ (K S) (K l) (K i) (K (ixN S l))))
    (A := wwC (ddC ρ (K S) (K i))) fun a ha => ((mem_sep).1 ha).1
  obtain ⟨σ, hσ, h1⟩ := hdet'.resolve_right
    (not_wins_second_of_dcon hSys h hD1 hnF hD2 hcov hκ hc ⟨∅, h0ρ⟩)
  have h2 : cdA S i = sep (Rl V) fun y =>
      ∃ p, IsFunc p omega (uuC κ c ρ (K l) (K (ixN S l))) ∧ Follows σ evs p ∧
        RlC (asR (bbC κ c ρ (K S) (K l) (K i) (K (ixN S l))) p) (succ ∅) y :=
      SetModel.ext fun y => by
    rw [mem_sep, ← hdd]
    constructor
    · exact fun hy => ⟨by obtain ⟨α, -, h3, -⟩ := mem_ddC.1 hy; exact h3,
        exists_run_of_tru_of_dcon hSys h hD1 hnF hcov hκ hc hσ hy⟩
    · rintro ⟨hy, p, hp, h3, h4⟩
      have h5 := h1 p hp h3
      rw [mem_sep, app_lam (mem_funcs.2 hp)] at h5
      exact ((mem_sep).1 h5.2).2 _ (succ_mem_omega ho) y hy h4
  rw [h2]
  exact (isSus_runs hl' hωl' hUl).isSuslin hl'

end DerivedModel
