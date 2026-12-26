module

public import DerivedModel.Section2.RegularityCode

/-!
# Lebesgue measurability of universally Baire sets

The poset is the set `raP V` of the closed sets of positive measure, up to the coding `bi` of the reals
by points of the Cantor space: a set `Q` of reals is a condition if its codes form a closed set that is
not null. The order is inclusion. Up to equivalence this is random forcing.

* `mem_raP_of_closed`: a closed set of codes that is not null gives a condition.
* `exists_cond_subset`: a set of reals that is not null, and is the difference of a condition, or of the
  set of all reals, and the union of countably many conditions, contains a condition.
* `isRealForcing_raF`, `isSmallIdeal_raF`: with the ideal of the null sets, the poset has the properties
  that decide membership by forcing (`IsRealForcing.exists_countable_decision`).
* `raP_leC`: there are at most `2^ω` conditions.
* `isLebMeas_of_trees`: trees with complementary projections in the extensions by posets of size at most
  `2^ω` have Lebesgue measurable projections.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set of the codes of the elements of `Q`. -/
noncomputable def bim (Q : V) : V := repl Q bi

@[defn] protected theorem _root_.SetModel.DT.bim {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => bim (f c) := by unfold DerivedModel.bim; prove_def

theorem mem_bim {Q u : V} : u ∈ bim Q ↔ ∃ x, x ∈ Q ∧ u = bi x := by rw [bim, mem_repl]

theorem bi_mem_bim {Q x : V} (h : x ∈ Q) : bi x ∈ bim Q := mem_bim.2 ⟨x, h, rfl⟩

theorem bi_mem_bim_iff {Q x : V} (hQ : Q ⊆ Rl V) (hx : x ∈ Rl V) : bi x ∈ bim Q ↔ x ∈ Q := by
  refine ⟨fun h => ?_, bi_mem_bim⟩
  obtain ⟨y, hy, h1⟩ := mem_bim.1 h
  rwa [bi_inj hx (hQ y hy) h1]

theorem bim_mono {Q Q' : V} (h : Q ⊆ Q') : bim Q ⊆ bim Q' := fun u hu => by
  obtain ⟨x, hx, rfl⟩ := mem_bim.1 hu; exact bi_mem_bim (h x hx)

theorem bim_inter {Q Q' : V} (hQ : Q ⊆ Rl V) (hQ' : Q' ⊆ Rl V) :
    bim (Q ∩ Q') = bim Q ∩ bim Q' := by
  refine SetModel.ext fun u => ⟨fun hu => mem_inter.2 ⟨bim_mono (fun z hz => (mem_inter.1 hz).1) u hu,
    bim_mono (fun z hz => (mem_inter.1 hz).2) u hu⟩, fun hu => ?_⟩
  obtain ⟨h1, h2⟩ := mem_inter.1 hu
  obtain ⟨x, hx, rfl⟩ := mem_bim.1 h1
  exact bi_mem_bim (mem_inter.2 ⟨hx, (bi_mem_bim_iff hQ' (hQ x hx)).1 h2⟩)

theorem eq_of_bim_eq {Q Q' : V} (hQ : Q ⊆ Rl V) (hQ' : Q' ⊆ Rl V) (h : bim Q = bim Q') : Q = Q' :=
  Subset.antisymm (fun x hx => (bi_mem_bim_iff hQ' (hQ x hx)).1 (h ▸ bi_mem_bim hx))
    fun x hx => (bi_mem_bim_iff hQ (hQ' x hx)).1 (h ▸ bi_mem_bim hx)

variable (V) in
/-- The sets of reals whose codes form a closed set that is not null. -/
noncomputable def raP : V := sep (power (Rl V)) fun Q => ClosedC (bim Q) ∧ ¬ NullC (bim Q)

theorem mem_raP {Q : V} : Q ∈ raP V ↔ Q ⊆ Rl V ∧ ClosedC (bim Q) ∧ ¬ NullC (bim Q) := by
  rw [raP, mem_sep, mem_power]

/-- A closed set of codes that is not null gives a condition. -/
theorem mem_raP_of_closed {Z : V} (hZ : ClosedC Z) (hZ' : ¬ NullC Z) (h : Z ⊆ bim (Rl V)) :
    ∃ Q, Q ∈ raP V ∧ bim Q = Z := by
  have hQ : ∀ x, x ∈ sep (Rl V) (fun x => bi x ∈ Z) ↔ x ∈ Rl V ∧ bi x ∈ Z := fun x => mem_sep
  have h1 : bim (sep (Rl V) fun x => bi x ∈ Z) = Z := SetModel.ext fun u => by
    rw [mem_bim]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ((hQ x).1 hx).2
    · intro hu
      obtain ⟨x, hx, rfl⟩ := mem_bim.1 (h u hu)
      exact ⟨x, (hQ x).2 ⟨hx, hu⟩, rfl⟩
  exact ⟨_, mem_raP.2 ⟨fun x hx => ((hQ x).1 hx).1, by rwa [h1], by rwa [h1]⟩, h1⟩

/-- A difference that is not null contains a condition. -/
theorem exists_cond_subset {U M : V} (hU : U ∈ raP V ∨ U = Rl V) (hM : M ⊆ raP V) (hMω : M ≼ᶜ omega)
    (h : ¬ NullC (bim (U \ sUnion M))) : ∃ Q, Q ∈ raP V ∧ Q ⊆ U \ sUnion M := by
  have hMi : ∀ K, K ∈ repl M bim ↔ ∃ Q, Q ∈ M ∧ K = bim Q := fun K => mem_repl
  have hMc : ∀ K, K ∈ repl M bim → ClosedC K := fun K hK => by
    obtain ⟨Q, hQ, rfl⟩ := (hMi K).1 hK; exact (mem_raP.1 (hM Q hQ)).2.1
  have hUR : U ⊆ Rl V := hU.elim (fun h => (mem_raP.1 h).1) fun h => h ▸ Subset.refl _
  have hUM : ∀ x, x ∈ U → x ∉ sUnion M → bi x ∉ sUnion (repl M bim) := fun x hx hx' hu => by
    obtain ⟨K, hK, h1⟩ := mem_sUnion.1 hu
    obtain ⟨Q, hQ, rfl⟩ := (hMi K).1 hK
    exact hx' (mem_sUnion.2 ⟨Q, hQ, (bi_mem_bim_iff (mem_raP.1 (hM Q hQ)).1 (hUR x hx)).1 h1⟩)
  -- it is enough to find a closed set of codes
  suffices h1 : ∃ Z, ClosedC Z ∧ ¬ NullC Z ∧ Z ⊆ bim U ∧ ∀ u, u ∈ Z → u ∉ sUnion (repl M bim) by
    obtain ⟨Z, hZ, hZn, hZU, hZM⟩ := h1
    obtain ⟨Q, hQ, rfl⟩ := mem_raP_of_closed hZ hZn fun u hu => bim_mono hUR u (hZU u hu)
    refine ⟨Q, hQ, fun x hx => mem_sdiff.2 ⟨(bi_mem_bim_iff hUR ((mem_raP.1 hQ).1 x hx)).1
      (hZU _ (bi_mem_bim hx)), fun hx' => ?_⟩⟩
    obtain ⟨W, hW, h2⟩ := mem_sUnion.1 hx'
    exact hZM _ (bi_mem_bim hx) (mem_sUnion.2 ⟨_, (hMi _).2 ⟨W, hW, rfl⟩, bi_mem_bim h2⟩)
  rcases hU with hU | rfl
  · obtain ⟨Z, hZ, hZn, hZU⟩ := exists_closed_subset (mem_raP.1 hU).2.1
      ((repl_leC M (F := bim)).trans hMω) hMc fun h1 => h (h1.mono fun u hu => by
        obtain ⟨x, hx, rfl⟩ := mem_bim.1 hu
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hx
        exact mem_sdiff.2 ⟨bi_mem_bim h2, hUM x h2 h3⟩)
    exact ⟨Z, hZ, hZn, fun u hu => (mem_sdiff.1 (hZU u hu)).1, fun u hu => (mem_sdiff.1 (hZU u hu)).2⟩
  · -- the closure of the set of all codes, without the finite sets
    let C : V := sep (power omega) fun u => ∀ m, m ∈ (omega : V) → u ∩ m ∈ trc (bim (Rl V)) m
    have hC : ∀ u, u ∈ C ↔ u ⊆ omega ∧ ∀ m, m ∈ (omega : V) → u ∩ m ∈ trc (bim (Rl V)) m :=
      fun u => by rw [show u ∈ C ↔ _ from mem_sep, mem_power]
    have hCc : ClosedC C := ⟨fun u hu => mem_power.2 ((hC u).1 hu).1, fun u hu h1 => (hC u).2
      ⟨hu, fun m hm => by
        obtain ⟨x, hx, h2⟩ := mem_trc.1 (h1 m hm)
        rw [h2]; exact ((hC x).1 hx).2 m hm⟩⟩
    let S : V := repl (fins omega) fun v => upair v v
    have hS : ∀ K, K ∈ S ↔ ∃ v, v ∈ fins (omega : V) ∧ K = upair v v := fun K => mem_repl
    obtain ⟨Z, hZ, hZn, hZU⟩ := exists_closed_subset (M := repl M bim ∪ S) hCc
      (union_leC_omega ((repl_leC M (F := bim)).trans hMω)
        ((repl_leC (fins omega) (F := fun v => upair v v)).trans fins_omega_leC)) (fun K hK => by
          rcases mem_union.1 hK with hK | hK
          · exact hMc K hK
          · obtain ⟨v, hv, rfl⟩ := (hS K).1 hK
            exact closedC_singleton (fins_subset hv)) fun h1 => h (h1.mono fun u hu => by
      obtain ⟨x, hx, rfl⟩ := mem_bim.1 hu
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hx
      refine mem_sdiff.2 ⟨(hC _).2 ⟨bi_subset x, fun m _ => inter_mem_trc m (bi_mem_bim h2)⟩,
        fun h4 => ?_⟩
      obtain ⟨K, hK, h5⟩ := mem_sUnion.1 h4
      rcases mem_union.1 hK with hK | hK
      · exact hUM x h2 h3 (mem_sUnion.2 ⟨K, hK, h5⟩)
      · obtain ⟨v, hv, rfl⟩ := (hS K).1 hK
        rw [mem_upair, or_self] at h5
        exact bi_notMem_fins h2 (h5 ▸ hv))
    refine ⟨Z, hZ, hZn, fun u hu => ?_, fun u hu h1 => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 (hZU u hu)
      obtain ⟨huω, h3⟩ := (hC u).1 h1
      obtain ⟨x, hx, h4⟩ := exists_bi_eq huω (fun m hm => by
        obtain ⟨v, hv, h5⟩ := mem_trc.1 (h3 m hm)
        obtain ⟨x, hx, rfl⟩ := mem_bim.1 hv
        exact ⟨x, hx, h5⟩) fun n hn => by
          by_contra h5
          refine h2 (mem_sUnion.2 ⟨upair u u, mem_union.2 (.inr ((hS _).2 ⟨u, ?_, rfl⟩)), by simp⟩)
          have h6 : u ⊆ n := fun p hp => ((isOrd_of_mem_omega (huω p hp)).mem_or_subset
            (isOrd_of_mem_omega hn)).resolve_right fun h7 => h5 ⟨p, hp, h7⟩
          exact mem_fins_of_subset (fins_of_subset (self_mem_fins hn) h6) huω
      exact h4 ▸ bi_mem_bim hx
    · obtain ⟨K, hK, h2⟩ := mem_sUnion.1 h1
      exact (mem_sdiff.1 (hZU u hu)).2 (mem_sUnion.2 ⟨K, mem_union.2 (.inl hK), h2⟩)

/-! ### The poset -/

/-- The poset of the closed sets of positive measure. -/
noncomputable def raF (h : ∃ Q, Q ∈ raP V) : ForcingNotion V := subF (raP V) h

theorem raP_ne {Q : V} (hQ : Q ∈ raP V) : ∃ x, x ∈ Q := by
  by_contra h
  refine (mem_raP.1 hQ).2.2 (nullC_empty.mono fun u hu => ?_)
  obtain ⟨x, hx, -⟩ := mem_bim.1 hu
  exact (h ⟨x, hx⟩).elim

theorem nullC_sUnion_bim {J : V} (hJ : J ≼ᶜ omega) (h : ∀ A, A ∈ J → NullC (bim A)) :
    NullC (bim (sUnion J)) := by
  have hJi : ∀ K, K ∈ repl J bim ↔ ∃ Q, Q ∈ J ∧ K = bim Q := fun K => mem_repl
  refine (NullC.sUnion ((repl_leC J (F := bim)).trans hJ) fun K hK => ?_).mono fun u hu => ?_
  · obtain ⟨A, hA, rfl⟩ := (hJi K).1 hK; exact h A hA
  · obtain ⟨x, hx, rfl⟩ := mem_bim.1 hu
    obtain ⟨A, hA, h1⟩ := mem_sUnion.1 hx
    exact mem_sUnion.2 ⟨_, (hJi _).2 ⟨A, hA, rfl⟩, bi_mem_bim h1⟩

theorem isRealForcing_raF (h : ∃ Q, Q ∈ raP V) : IsRealForcing (raF h) where
  sub U hU := (mem_raP.1 hU).1
  ne U hU := raP_ne hU
  le_iff := subF_le
  const U n hU hn := by
    obtain ⟨hUR, hUc, hUn⟩ := mem_raP.1 hU
    let F : V → V := fun s => sep U fun z => rst z n = s
    have hF : ∀ s z, z ∈ F s ↔ z ∈ U ∧ rst z n = s := fun s z => mem_sep
    have hFU : ∀ s, F s ⊆ U := fun s z hz => ((hF s z).1 hz).1
    have hFi : ∀ K, K ∈ repl (FinSeq omega) F ↔ ∃ s, s ∈ FinSeq (omega : V) ∧ K = F s :=
      fun K => mem_repl
    obtain ⟨s, hs⟩ : ∃ s, ¬ NullC (bim (F s)) := by
      by_contra h1
      refine hUn ((nullC_sUnion_bim ((repl_leC (FinSeq omega) (F := F)).trans FinSeq_omega_leC)
        fun K hK => ?_).mono (bim_mono fun x hx => ?_))
      · obtain ⟨s, -, rfl⟩ := (hFi K).1 hK
        by_contra h2; exact h1 ⟨s, h2⟩
      · exact mem_sUnion.2 ⟨_, (hFi _).2 ⟨_, (mem_Rl.1 (hUR x hx)).rst_mem_FinSeq hn, rfl⟩,
          (hF _ _).2 ⟨hx, rfl⟩⟩
    refine ⟨F s, mem_raP.2 ⟨fun z hz => hUR z (hFU s z hz), ⟨fun u hu => ?_, fun u hu h1 => ?_⟩, hs⟩,
      hFU s, s, fun z hz => ((hF s z).1 hz).2⟩
    · obtain ⟨x, -, rfl⟩ := mem_bim.1 hu; exact mem_power.2 (bi_subset x)
    · obtain ⟨x, hx, rfl⟩ := mem_bim.1 (hUc.2 u hu fun m hm => trc_mono (bim_mono (hFU s)) _ (h1 m hm))
      have hxR := hUR x hx
      obtain ⟨v, hv, h2⟩ := mem_trc.1 (h1 _ (wgt_mem hxR hn))
      obtain ⟨z, hz, rfl⟩ := mem_bim.1 hv
      obtain ⟨hzU, h3⟩ := (hF s z).1 hz
      exact bi_mem_bim ((hF s x).2 ⟨hx, by
        rw [← h3]; exact rst_eq_of_bi hxR (hUR z hzU) (wgt_mem hxR hn) h2 hn (Subset.refl _)⟩)

theorem isSmallIdeal_raF (h : ∃ Q, Q ∈ raP V) : IsSmallIdeal (raF h) fun N => NullC (bim N) where
  dp := by prove_def
  mono A B hAB hB := hB.mono (bim_mono hAB)
  union J hJ h1 := nullC_sUnion_bim hJ h1
  compat U W hU hW h1 := by
    obtain ⟨hUR, hUc, -⟩ := mem_raP.1 hU
    obtain ⟨hWR, hWc, -⟩ := mem_raP.1 hW
    exact ⟨U ∩ W, mem_raP.2 ⟨fun z hz => hUR z (mem_inter.1 hz).1,
      by rw [bim_inter hUR hWR]; exact hUc.inter hWc, h1⟩, Subset.refl _⟩
  exhaust D U hD hU h1 := by
    let S : V := sep D fun Z => Z ⊆ U
    have hS : ∀ Z, Z ∈ S ↔ Z ∈ D ∧ Z ⊆ U := fun Z => mem_sep
    have hSP : ∀ Z, Z ∈ S → Z ∈ raP V := fun Z hZ => hD Z ((hS Z).1 hZ).1
    obtain ⟨A, hAS, hAd, hAm⟩ := exists_max_disjoint S fun Z hZ => raP_ne (hSP Z hZ)
    have hAi : ∀ K, K ∈ repl A bim ↔ ∃ Q, Q ∈ A ∧ K = bim Q := fun K => mem_repl
    have hAP : ∀ Z, Z ∈ A → Z ∈ raP V := fun Z hZ => hSP Z (hAS Z hZ)
    have hAω : A ≼ᶜ omega := by
      refine LeC.trans (leC_of (y := repl A bim) (F := bim) (fun Z hZ => (hAi _).2 ⟨Z, hZ, rfl⟩)
        fun Z Z' hZ hZ' h2 => eq_of_bim_eq (mem_raP.1 (hAP Z hZ)).1 (mem_raP.1 (hAP Z' hZ')).1 h2)
          (leC_omega_of_disjoint (fun K hK => ?_) fun K K' hK hK' hne u hu hu' => ?_)
      · obtain ⟨Q, hQ, rfl⟩ := (hAi K).1 hK; exact (mem_raP.1 (hAP Q hQ)).2
      · obtain ⟨Q, hQ, rfl⟩ := (hAi K).1 hK
        obtain ⟨Q', hQ', rfl⟩ := (hAi K').1 hK'
        obtain ⟨x, hx, rfl⟩ := mem_bim.1 hu
        exact hne (congrArg bim (hAd Q Q' x hQ hQ' hx ((bi_mem_bim_iff (mem_raP.1 (hAP Q' hQ')).1
          ((mem_raP.1 (hAP Q hQ)).1 x hx)).1 hu')))
    refine ⟨A, fun Z hZ => ((hS Z).1 (hAS Z hZ)).1, hAω, by_contra fun h2 => ?_⟩
    obtain ⟨Q, hQ, hQU⟩ := exists_cond_subset hU hAP hAω h2
    obtain ⟨Z, hZ, hZQ⟩ := h1 Q hQ fun z hz => (mem_sdiff.1 (hQU z hz)).1
    obtain ⟨W, hW, x, hx, hxW⟩ := hAm Z ((hS Z).2 ⟨hZ, fun z hz => (mem_sdiff.1 (hQU z (hZQ z hz))).1⟩)
    exact (mem_sdiff.1 (hQU x (hZQ x hx))).2 (mem_sUnion.2 ⟨W, hW, hxW⟩)

/-- There are at most `2^ω` conditions. -/
theorem raP_leC : raP V ≼ᶜ power omega := by
  refine LeC.trans (y := power (prod omega (fins omega))) (leC_of
    (F := fun Q => sep (prod omega (fins omega)) fun p => psnd p ∈ trc (bim Q) (pfst p))
      (fun Q _ => mem_power.2 fun p hp => ((mem_sep).1 hp).1) fun Q Q' hQ hQ' h => ?_)
        (power_leC ((prod_leC (.refl _) fins_omega_leC).trans omega_prod_leC))
  have key : ∀ {Q Q' : V}, Q ∈ raP V → Q' ∈ raP V →
      (sep (prod omega (fins omega)) fun p => psnd p ∈ trc (bim Q) (pfst p)) =
        (sep (prod omega (fins omega)) fun p => psnd p ∈ trc (bim Q') (pfst p)) → Q ⊆ Q' :=
      fun {Q Q'} hQ hQ' h x hx => by
    have hxR := (mem_raP.1 hQ).1 x hx
    refine (bi_mem_bim_iff (mem_raP.1 hQ').1 hxR).1 ((mem_raP.1 hQ').2.1.2 _ (bi_subset x)
      fun m hm => ?_)
    have h1 : bi x ∩ m ∈ fins (omega : V) := mem_fins_of_subset
      (fins_of_subset (self_mem_fins hm) fun z hz => (mem_inter.1 hz).2)
        fun z hz => bi_subset x z (mem_inter.1 hz).1
    have h2 : opair m (bi x ∩ m) ∈ sep (prod omega (fins omega)) fun p =>
        psnd p ∈ trc (bim Q) (pfst p) := (mem_sep).2 ⟨opair_mem_prod.2 ⟨hm, h1⟩, by
      rw [pfst_opair, psnd_opair]; exact inter_mem_trc m (bi_mem_bim hx)⟩
    rw [h] at h2
    have h3 := ((mem_sep).1 h2).2
    rwa [pfst_opair, psnd_opair] at h3
  exact Subset.antisymm (key hQ hQ' h) (key hQ' hQ h.symm)

/-! ### Borel sets -/

theorem isBorelR_empty : IsBorelR (∅ : V) := fun _ h _ _ =>
  h ∅ ⟨fun x hx => (notMem_empty x hx).elim, fun x hx => (notMem_empty x hx).elim⟩

/-- The conditions are Borel sets, since their complements are open. -/
theorem isBorelR_of_mem_raP {Q : V} (hQ : Q ∈ raP V) : IsBorelR Q := fun C hO hc _ => by
  obtain ⟨hQR, hQc, -⟩ := mem_raP.1 hQ
  have h1 : IsOpenR (Rl V \ Q) := ⟨fun x hx => (mem_sdiff.1 hx).1, fun x hx => by
    obtain ⟨hxR, hxQ⟩ := mem_sdiff.1 hx
    obtain ⟨m, hm, h2⟩ : ∃ m, m ∈ (omega : V) ∧ bi x ∩ m ∉ trc (bim Q) m := by
      by_contra h2
      exact hxQ ((bi_mem_bim_iff hQR hxR).1 (hQc.2 _ (bi_subset x) fun m hm =>
        by_contra fun h3 => h2 ⟨m, hm, h3⟩))
    refine ⟨m, hm, fun y hy h3 => mem_sdiff.2 ⟨hy, fun hyQ => h2 ?_⟩⟩
    rw [← bi_inter_eq_of_rst hy hxR hm h3]
    exact inter_mem_trc m (bi_mem_bim hyQ)⟩
  have h2 := hc _ (hO _ h1)
  rwa [show Rl V \ (Rl V \ Q) = Q from SetModel.ext fun x => by
    rw [mem_sdiff, mem_sdiff, not_and, not_not]
    exact ⟨fun h => h.2 h.1, fun h => ⟨hQR x h, fun _ => h⟩⟩] at h2

theorem isBorelR_sUnion {M : V} (hM : M ≼ᶜ omega) (h : ∀ Q, Q ∈ M → IsBorelR Q) :
    IsBorelR (sUnion M) := fun C hO hc hu => by
  obtain ⟨f, hf, hf1, hf2⟩ := exists_enum_omega ∅ hM
  have h1 := hu f (hf.isFunc fun k hk => by
    rcases hf1 k hk with h2 | h2
    · exact h _ h2 C hO hc hu
    · rw [h2]; exact isBorelR_empty C hO hc hu)
  rwa [show bigU omega (app f) = sUnion M from SetModel.ext fun x => by
    rw [mem_bigU, mem_sUnion]
    constructor
    · rintro ⟨k, hk, hx⟩
      rcases hf1 k hk with h2 | h2
      · exact ⟨_, h2, hx⟩
      · rw [h2] at hx; exact (notMem_empty x hx).elim
    · rintro ⟨Q, hQ, hx⟩
      obtain ⟨k, hk, rfl⟩ := hf2 Q hQ
      exact ⟨k, hk, hx⟩] at h1

/-- Trees with complementary projections in the extensions by posets of size at most `2^ω` have
Lebesgue measurable projections. -/
theorem isLebMeas_of_trees [Countable V] {T₀ Y₀ T₁ Y₁ : V} (h₀ : IsTreeOn T₀ Y₀)
    (h₁ : IsTreeOn T₁ Y₁) (h : ∀ ℙ : ForcingNotion V, ℙ.P ≼ᶜ power omega → ∀ G : Generic ℙ,
      proj (G.chkEmb T₀) (G.chkEmb Y₀) = Rl G.Ext \ proj (G.chkEmb T₁) (G.chkEmb Y₁)) :
    IsLebMeas (proj T₀ Y₀) := by
  have hR : proj T₀ Y₀ ⊆ Rl V := fun x hx => mem_Rl.2 (mem_proj.1 hx).1
  by_cases hP : ∃ Q, Q ∈ raP V
  · obtain ⟨M, N, hM, hMω, hN, h1⟩ := (isRealForcing_raF hP).exists_countable_decision
      (isSmallIdeal_raF hP) h₀ h₁ (h (raF hP) raP_leC)
    have hMR : sUnion M ⊆ Rl V := fun x hx => by
      obtain ⟨Q, hQ, h2⟩ := mem_sUnion.1 hx; exact (mem_raP.1 (hM Q hQ)).1 x h2
    refine ⟨sUnion M, isBorelR_sUnion hMω fun Q hQ => isBorelR_of_mem_raP (hM Q hQ),
      isNullR_of_nullC (fun x hx => ?_) (hN.mono (bim_mono fun x hx => ?_))⟩
    · exact (mem_union.1 hx).elim (fun h => hR x (mem_sdiff.1 h).1) fun h => hMR x (mem_sdiff.1 h).1
    · by_contra hxN
      rcases mem_union.1 hx with h2 | h2 <;> obtain ⟨h3, h4⟩ := mem_sdiff.1 h2
      · exact h4 ((h1 x (hR x h3) hxN).1 h3)
      · exact h4 ((h1 x (hMR x h3) hxN).2 h3)
  · -- without conditions every set of reals is null
    have h1 : NullC (bim (Rl V)) := by
      by_contra h2
      obtain ⟨Q, hQ, -⟩ := exists_cond_subset (U := Rl V) (M := ∅) (.inr rfl)
        (fun z hz => (notMem_empty z hz).elim) (leC_of_subset fun z hz => (notMem_empty z hz).elim)
          fun h3 => h2 (h3.mono (bim_mono fun x hx => mem_sdiff.2 ⟨hx, fun h4 => by
            obtain ⟨Q, hQ, -⟩ := mem_sUnion.1 h4; exact notMem_empty Q hQ⟩))
      exact hP ⟨Q, hQ⟩
    refine ⟨∅, isBorelR_empty, ?_⟩
    have h2 : (proj T₀ Y₀ \ ∅) ∪ (∅ \ proj T₀ Y₀) ⊆ Rl V := fun x hx =>
      (mem_union.1 hx).elim (fun h => hR x (mem_sdiff.1 h).1)
        fun h => (notMem_empty x (mem_sdiff.1 h).1).elim
    exact isNullR_of_nullC h2 (h1.mono (bim_mono h2))

end DerivedModel
