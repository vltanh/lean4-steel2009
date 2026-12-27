module

public import SetModel.Forcing.Prikry
public import SetModel.HODWoodin.DegreeModels
public import SetModel.Suslin.ConeGame

/-!
# Games on the reals in which the players build a sequence of degrees

Two players choose reals `x_0, x_1, …`. The `n`-th degree of the play is the `Y`-degree of
`x_{2n} ⊕ x_{2n+1}`.

* `dsq Y w`: the sequence of the degrees of the play `w`.
* `Posn Y t`: the set of the positions whose degrees are the terms of the finite sequence `t`. Under
  AD it is countable, because the moves of these positions are computed from one real
  (`AD.countable_Posn`).
* `cn_of_cofinal`: a property of degrees holds on a cone if it holds for degrees above each real.
* `exists_degree_function`: for a strategy `σ` of one of the players there is a function `Φ`, with
  values in the cone ultrafilter, such that each sequence `x` of degrees with `x(k) ∈ Φ(x ↾ k)` for
  all `k` is the sequence of the degrees of a play that follows `σ`.

## References

The degrees are those of P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Section 6.2.
The theorem on strategies is not taken from a source. Its use is explained in `Remark8_4SDegrees`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y t p s σ E x w : V}

/-! ### Images of the reals -/

/-- Dependent choice for the finite sequences of elements of an image of the reals. -/
theorem dcon_finSeq_of_isImR (hdc : DCon (Rl V)) {S : V} (hS : IsImR S) : DCon (FinSeq S) := by
  obtain ⟨g, hg, h⟩ := hS.FinSeq
  exact hdc.image hg h

theorem isImR_𝔻 (Y : V) : IsImR (𝔻 Y) :=
  isImR_Rl.of_cover (F := dgr Y) ⟨_, dgr_mem (cstR_mem empty_mem_omega)⟩ fun _ ht =>
    let ⟨r, hr, h⟩ := mem_𝔻.1 ht; ⟨r, hr, h.symm⟩

/-! ### Positions -/

/-- The degree of the `i`-th pair of moves of `w`. -/
noncomputable def dpr (Y w i : V) : V := dgr Y (jn (app w (dbl i)) (app w (succ (dbl i))))

@[defn] protected theorem DT.dpr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => dpr (f c) (g c) (h c) := by unfold DerivedModel.dpr; prove_def

/-- The sequence of the degrees of the play `w`. -/
noncomputable def dsq (Y w : V) : V := lam omega (dpr Y w)

@[defn] protected theorem DT.dsq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => dsq (f c) (g c) := by unfold DerivedModel.dsq; prove_def

/-- The positions whose degrees are the terms of the finite sequence `t`. -/
noncomputable def Posn (Y t : V) : V := sep (FinSeq (Rl V)) fun p =>
  dom p = dbl (dom t) ∧ ∀ i, i ∈ dom t → dpr Y p i = app t i

@[defn] protected theorem DT.Posn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => Posn (f c) (g c) := by unfold DerivedModel.Posn; prove_def

theorem mem_Posn : p ∈ Posn Y t ↔ p ∈ FinSeq (Rl V) ∧ dom p = dbl (dom t) ∧ ∀ i, i ∈ dom t → dpr Y p i = app t i :=
  mem_sep

/-- One real computes all reals in the terms of a finite sequence of degrees. -/
theorem exists_real_above (ht : t ∈ FinSeq (𝔻 Y)) :
    ∃ r, r ∈ Rl V ∧ ∀ i, i ∈ dom t → ∀ z, z ∈ Rl V → dgr Y z = app t i → DY Y z r := by
  refine FinSeq_induction_above (P := fun t => ∃ r, r ∈ Rl V ∧ ∀ i, i ∈ dom t → ∀ z, z ∈ Rl V → dgr Y z = app t i →
    DY Y z r) (empty_mem_FinSeq _) ⟨cstR ∅, cstR_mem empty_mem_omega, fun i hi => ?_⟩ (fun s d hs _ hd ih => ?_) ht
    (fun z hz => (notMem_empty z hz).elim)
  · rw [dom_empty] at hi; exact (notMem_empty i hi).elim
  · obtain ⟨r, hr, h1⟩ := ih
    obtain ⟨y, hy, rfl⟩ := mem_𝔻.1 hd
    have h2 := (mem_FinSeq_dom hs).2
    have h3 : DY Y r (jn r y) := by have := (DY.refl Y (jn r y)).evn; rwa [evn_jn hr hy] at this
    have h4 : DY Y y (jn r y) := by have := (DY.refl Y (jn r y)).odd; rwa [odd_jn hr hy] at this
    refine ⟨jn r y, jn_mem hr hy, fun i hi z hz hzi => ?_⟩
    rw [dom_snoc hs hd] at hi
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc_of_mem h2 hd hi] at hzi
      exact (h1 i hi z hz hzi).trans h3
    · rw [app_snoc_last h2 hd] at hzi
      have h5 : z ∈ dgr Y y := hzi ▸ mem_dgr_self hz
      exact (mem_dgr.1 h5).2.1.trans h4

/-- **There are countably many positions with given degrees**, under AD: the moves of such a
position are computed from one real, and only countably many reals are computed from a real. -/
theorem _root_.SetModel.AD.countable_Posn (h : AD V) (ht : t ∈ FinSeq (𝔻 Y)) : Posn Y t ≼ᶜ omega := by
  obtain ⟨r, hr, h1⟩ := exists_real_above ht
  have hd := (mem_FinSeq_dom ht).1
  refine (leC_of_subset fun p hp => ?_).trans (FinSeq_leC (h.countable_Rd Y (dgr Y r)))
  obtain ⟨hp, h2, h3⟩ := mem_Posn.1 hp
  obtain ⟨h4, h5⟩ := mem_FinSeq_dom hp
  refine mem_FinSeq.2 ⟨dom p, h4, h5.isFn.isFunc fun m hm => (mem_Rd_dgr hr).2 ⟨h5.app_mem hm, ?_⟩⟩
  have h6 : ∀ i, i ∈ dom t → DY Y (app p (dbl i)) r ∧ DY Y (app p (succ (dbl i))) r := fun i hi => by
    have ha : app p (dbl i) ∈ Rl V := h5.app_mem (h2 ▸ dbl_lt' hd hi)
    have hb : app p (succ (dbl i)) ∈ Rl V := h5.app_mem (h2 ▸ dbl_lt hd i hi)
    have h7 := h1 i hi _ (jn_mem ha hb) (h3 i hi)
    have h8 := h7.evn; have h9 := h7.odd
    rw [evn_jn ha hb] at h8; rw [odd_jn ha hb] at h9
    exact ⟨h8, h9⟩
  have hmω := isOrd_omega.trans hm h4
  obtain ⟨i, hi, rfl | rfl⟩ := dbl_cases hmω
  · exact (h6 i (mem_of_dbl_mem hi hd (h2 ▸ hm))).1
  · refine (h6 i (mem_of_dbl_mem hi hd ?_)).2
    exact (isOrd_of_mem_omega (dbl_mem hd)).1 _ (h2 ▸ hm) _ (mem_succ.2 (.inr rfl))

/-! ### Cones -/

/-- A property of degrees holds on a cone if it holds for degrees above each real, under AD. -/
theorem cn_of_cofinal (h : AD V) {P : V → Prop} (hc : ∀ r, r ∈ Rl V → ∃ z, z ∈ Rl V ∧ DY Y r z ∧ P (dgr Y z))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : Cn (DY Y) fun z => P (dgr Y z) :=
  (Cn.dich_dgr h hP).resolve_right fun ⟨r, hr, h1⟩ => let ⟨z, hz, h2, h3⟩ := hc r hr; h1 z hz h2 h3

/-! ### Strategies -/

/-- The moves `a`, `b` after the position `s` of even length agree with the strategy `σ` for the
moves in `E`. -/
def Nxt (σ E s a b : V) : Prop := (dom s ∈ E → a = app σ s) ∧ (succ (dom s) ∈ E → b = app σ (snoc s a))

@[defn] protected theorem DP.nxt {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) : DP fun c => Nxt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.Nxt; prove_def

/-- The set `E` consists of the moves of one of the players. -/
def IsSide (E : V) : Prop := E = evs ∨ E = omega \ evs

/-- After each position of even length one of the two moves is free. -/
theorem IsSide.exists_nxt (hE : IsSide E) (hσ : IsFunc σ (FinSeq (Rl V)) (Rl V)) {k r : V} (hk : k ∈ (omega : V))
    (hs : s ∈ FinSeq (Rl V)) (hd : dom s = dbl k) (hr : r ∈ Rl V) :
    ∃ a, a ∈ Rl V ∧ ∃ b, b ∈ Rl V ∧ Nxt σ E s a b ∧ DY Y r (jn a b) := by
  rcases hE with rfl | rfl
  · have ha := hσ.app_mem hs
    refine ⟨app σ s, ha, r, hr, ⟨fun _ => rfl, fun h => (succ_dbl_notMem_evs hk (hd ▸ h)).elim⟩, ?_⟩
    have := (DY.refl Y (jn (app σ s) r)).odd; rwa [odd_jn ha hr] at this
  · have hb := hσ.app_mem (snoc_mem_FinSeq hs hr)
    refine ⟨r, hr, app σ (snoc s r), hb, ⟨fun h => ((mem_sdiff.1 h).2 (hd ▸ dbl_mem_evs hk)).elim, fun _ => rfl⟩, ?_⟩
    have := (DY.refl Y (jn r (app σ (snoc s r)))).evn; rwa [evn_jn hr hb] at this

/-- The degrees `d` such that each position with the degrees `t` has an extension by two moves that
agrees with `σ` and has the degree `d` as its last degree. -/
noncomputable def stF (Y σ E t : V) : V := sep (𝔻 Y) fun d => ∀ p, p ∈ Posn Y t → ∃ a, a ∈ Rl V ∧ ∃ b, b ∈ Rl V ∧
  Nxt σ E p a b ∧ dgr Y (jn a b) = d

@[defn] protected theorem DT.stF {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => stF (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.stF; prove_def

theorem mem_stF {d : V} : d ∈ stF Y σ E t ↔ d ∈ 𝔻 Y ∧ ∀ p, p ∈ Posn Y t → ∃ a, a ∈ Rl V ∧ ∃ b, b ∈ Rl V ∧
    Nxt σ E p a b ∧ dgr Y (jn a b) = d := mem_sep

theorem stF_mem_μD (h : AD V) (hE : IsSide E) (hσ : IsFunc σ (FinSeq (Rl V)) (Rl V)) (ht : t ∈ FinSeq (𝔻 Y)) :
    stF Y σ E t ∈ μD Y := by
  rw [stF, sep_mem_μD]
  refine Cn.ball h (isDegree_DY Y) (h.countable_Posn ht) (P := fun p x => ∃ a, a ∈ Rl V ∧ ∃ b, b ∈ Rl V ∧
    Nxt σ E p a b ∧ dgr Y (jn a b) = dgr Y x) fun p hp => ?_
  obtain ⟨hp, h2, -⟩ := mem_Posn.1 hp
  refine cn_of_cofinal h (P := fun d => ∃ a, a ∈ Rl V ∧ ∃ b, b ∈ Rl V ∧ Nxt σ E p a b ∧ dgr Y (jn a b) = d) fun r hr => ?_
  obtain ⟨a, ha, b, hb, h3, h4⟩ := hE.exists_nxt (Y := Y) hσ (mem_FinSeq_dom ht).1 hp h2 hr
  exact ⟨jn a b, jn_mem ha hb, h4, a, ha, b, hb, h3, rfl⟩

/-- The position `s` follows `σ`, its degrees are terms of `x`, and if its length is odd, then there
is a next move for which this remains true. -/
def GoodPos (Y σ E x s : V) : Prop :=
  (∀ m, m ∈ dom s → m ∈ E → app s m = app σ (rst s m)) ∧
    (∀ i, i ∈ (omega : V) → succ (dbl i) ∈ dom s → dpr Y s i = app x i) ∧
      ∀ i, i ∈ (omega : V) → dom s = succ (dbl i) → ∃ b, b ∈ Rl V ∧ (succ (dbl i) ∈ E → b = app σ s) ∧
        dgr Y (jn (app s (dbl i)) b) = app x i

@[defn] protected theorem DP.goodPos {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) : DP fun c => GoodPos (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.GoodPos; prove_def

theorem goodPos_empty : GoodPos Y σ E x ∅ := by
  refine ⟨fun m hm => ?_, fun i _ hi => ?_, fun i _ hi => ?_⟩
  · rw [dom_empty] at hm; exact (notMem_empty m hm).elim
  · rw [dom_empty] at hi; exact (notMem_empty _ hi).elim
  · rw [dom_empty] at hi; exact (succ_ne_empty _ hi.symm).elim

/-- A good position has a good extension by one move. -/
theorem GoodPos.exists_snoc (hx : IsFunc x omega (𝔻 Y)) (h : ∀ k, k ∈ (omega : V) → app x k ∈ stF Y σ E (rst x k))
    (hs : s ∈ FinSeq (Rl V)) (hg : GoodPos Y σ E x s) : ∃ z, z ∈ Rl V ∧ GoodPos Y σ E x (snoc s z) := by
  obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
  have hself : ∀ {m : V}, m ∈ succ m := fun {m} => mem_succ.2 (.inr rfl)
  -- the first clause for an extension
  have key : ∀ z, z ∈ Rl V → (dom s ∈ E → z = app σ s) → ∀ m, m ∈ dom (snoc s z) → m ∈ E →
      app (snoc s z) m = app σ (rst (snoc s z) m) := fun z hz h1 m hm hmE => by
    rw [dom_snoc hs hz] at hm
    rcases mem_succ.1 hm with hm | rfl
    · rw [app_snoc_of_mem hsf hz hm, rst_snoc_of_subset hs hz ((isOrd_of_mem_omega hd).1 _ hm)]
      exact hg.1 m hm hmE
    · rw [app_snoc_last hsf hz, rst_snoc_of_subset hs hz (Subset.refl _), hsf.rst_self]
      exact h1 hmE
  -- the degrees of an extension
  have hdeg : ∀ z i, z ∈ Rl V → i ∈ (omega : V) → succ (dbl i) ∈ dom s → dpr Y (snoc s z) i = dpr Y s i :=
    fun z i hz hi h1 => by
      have h2 := (isOrd_of_mem_omega hd).1 _ h1 _ hself
      rw [dpr, dpr, app_snoc_of_mem hsf hz h1, app_snoc_of_mem hsf hz h2]
  obtain ⟨k, hk, hdk | hdk⟩ := dbl_cases hd
  · -- the first of two moves
    have hxk := hx.rst (mem_omega_subset hk)
    have hpos : s ∈ Posn Y (rst x k) := mem_Posn.2 ⟨hs, by rw [hdk, hxk.dom_eq], fun i hi => by
      rw [hxk.dom_eq] at hi
      rw [hx.app_rst (mem_omega_subset hk) hi]
      exact hg.2.1 i (isOrd_omega.trans hi hk) (hdk ▸ dbl_lt hk i hi)⟩
    obtain ⟨a, ha, b, hb, ⟨h1, h2⟩, h3⟩ := (mem_stF.1 (h k hk)).2 s hpos
    refine ⟨a, ha, key a ha h1, fun i hi h4 => ?_, fun i hi h4 => ?_⟩
    · rw [dom_snoc hs ha] at h4
      rcases mem_succ.1 h4 with h4 | h4
      · rw [hdeg a i ha hi h4]; exact hg.2.1 i hi h4
      · exact (dbl_ne hk hi (hdk ▸ h4.symm)).elim
    · rw [dom_snoc hs ha, hdk] at h4
      obtain rfl := dbl_inj hk hi (succ_inj h4)
      refine ⟨b, hb, fun h5 => h2 (hdk ▸ h5), ?_⟩
      rw [← hdk, app_snoc_last hsf ha]; exact h3
  · -- the second one
    obtain ⟨b, hb, h1, h2⟩ := hg.2.2 k hk hdk
    refine ⟨b, hb, key b hb (hdk ▸ h1), fun i hi h4 => ?_, fun i hi h4 => ?_⟩
    · rw [dom_snoc hs hb] at h4
      rcases mem_succ.1 h4 with h4 | h4
      · rw [hdeg b i hb hi h4]; exact hg.2.1 i hi h4
      · rw [hdk] at h4
        obtain rfl := dbl_inj hi hk (succ_inj h4)
        rw [dpr, app_snoc_of_mem hsf hb (hdk ▸ hself), ← hdk, app_snoc_last hsf hb]
        exact h2
    · rw [dom_snoc hs hb, hdk, ← dbl_succ hk] at h4
      exact (dbl_ne (succ_mem_omega hk) hi h4).elim

/-- **The degrees of the plays that follow a strategy.** Let `σ` be a strategy of one of the players
in a game on the reals. There is a function `Φ` on the finite sequences of degrees, with values in
the cone ultrafilter, such that each sequence `x` with `x(k) ∈ Φ(x ↾ k)` for all `k` is the sequence
of the degrees of a play that follows `σ`. The value `Φ(t)` is the set of the degrees `d` such that
each position with the degrees `t` has an extension by two moves with the degree `d`. For one
position these degrees are cofinal, since one of the two moves is free, so they contain a cone.
There are only countably many positions with the degrees `t`. The play is chosen by dependent choice
for the reals. -/
theorem exists_degree_function (h : AD V) (hdc : DCon (Rl V)) (hE : IsSide E) (hσ : IsFunc σ (FinSeq (Rl V)) (Rl V)) :
    ∃ Φ, IsFunc Φ (FinSeq (𝔻 Y)) (power (𝔻 Y)) ∧ (∀ s, s ∈ FinSeq (𝔻 Y) → app Φ s ∈ μD Y) ∧
      ∀ x, IsFunc x omega (𝔻 Y) → (∀ k, k ∈ (omega : V) → app x k ∈ app Φ (rst x k)) →
        ∃ w, IsFunc w omega (Rl V) ∧ Follows σ E w ∧ dsq Y w = x := by
  have h0 : ∀ s, s ∈ FinSeq (𝔻 Y) → app (lam (FinSeq (𝔻 Y)) (stF Y σ E)) s = stF Y σ E s := fun s hs => app_lam hs
  refine ⟨lam (FinSeq (𝔻 Y)) (stF Y σ E), (isFn_lam _).isFunc fun s hs => ?_, fun s hs => ?_, fun x hx h1 => ?_⟩
  · rw [h0 s hs]; exact mem_power.2 fun d hd => (mem_stF.1 hd).1
  · rw [h0 s hs]; exact stF_mem_μD h hE hσ hs
  have h2 : ∀ k, k ∈ (omega : V) → app x k ∈ stF Y σ E (rst x k) := fun k hk => by
    rw [← h0 _ (hx.rst_mem_FinSeq hk)]; exact h1 k hk
  obtain ⟨w, hw, h3⟩ := (dcon_finSeq_of_isImR hdc isImR_Rl).exists_run (P := GoodPos Y σ E x) (R := fun _ _ => True)
    goodPos_empty (fun s hs hg => let ⟨z, hz, h4⟩ := hg.exists_snoc hx h2 hs; ⟨z, hz, h4, trivial⟩)
  have hdom : ∀ k, k ∈ (omega : V) → dom (rst w k) = k := fun k hk => (hw.rst (mem_omega_subset hk)).dom_eq
  have happ : ∀ k m, k ∈ (omega : V) → m ∈ k → app (rst w k) m = app w m := fun k m hk hm =>
    hw.app_rst (mem_omega_subset hk) hm
  have hself : ∀ {m : V}, m ∈ succ m := fun {m} => mem_succ.2 (.inr rfl)
  refine ⟨w, hw, fun m hm hmE => ?_, (isFn_lam _).ext hx.isFn fun k hk => ?_⟩
  · have h4 := (h3 _ (succ_mem_omega hm)).1.1 m (by rw [hdom _ (succ_mem_omega hm)]; exact hself) hmE
    rwa [happ _ m (succ_mem_omega hm) hself, rst_rst fun z hz => mem_succ.2 (.inl hz)] at h4
  · have h4 := succ_mem_omega (succ_mem_omega (dbl_mem hk))
    have h5 := (h3 _ h4).1.2.1 k hk (by rw [hdom _ h4]; exact hself)
    rw [dpr, happ _ _ h4 hself, happ _ _ h4 (mem_succ.2 (.inl hself))] at h5
    exact (app_lam (F := dpr Y w) hk).trans h5

end DerivedModel
