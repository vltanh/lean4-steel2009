module

public import DerivedModel.Section2.RegularityCategory
public import DerivedModel.Section3.ClosureComb
public import DerivedModel.Section4.Statements
public import DerivedModel.Section6.FlipOrder

/-!
# A wellorder of the reals is not universally Baire

Remark 6.4 of J. R. Steel, *The derived model theorem*, uses that a wellorder of the reals does not
have the property of Baire. Here `B` is a `δ`-universally Baire set, `ω < δ`.

* `IsUBk.pre_cps`: the set of the reals `z` with `(z ⊕ c) ∘ a ∈ B` is `δ`-universally Baire, for a
  real `c` and a function `a` from `ω` to `ω`.
* `hasBP_of_isUBk`: `B` has the property of Baire.
* `HasBP.false_of_flip`: a set with the property of Baire is not a flip set.
* `IsUBk.hasBP_flipO`: the set `flipO B` has the property of Baire. It is a countable union of
  countable intersections of sets of the first kind and of open sets, since a class of reals up to
  finite differences is countable.
* `not_isUBk_of_min`: `{(x, y) : jn x y ∈ B}` is not a wellorder of the reals.
* `not_mem_homLt_of_min`: so no set in `Hom_{<l}` defines a wellorder of the reals, for a limit `l`
  of Woodin cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

/-! ### Preimages of universally Baire sets -/

section Trees

/-- The tree of the finite restrictions of the real `c`. -/
noncomputable def rsts {V : Type u} [L.Structure V] [IsZF V] (c : V) : V :=
  sep (FinSeq omega) fun s => rst c (dom s) = s

/-- The function `k ↦ 2 k + 1`. -/
noncomputable def oddF (V : Type u) [L.Structure V] [IsZF V] : V := lam omega fun k => succ (dbl k)

/-- A tree that projects to the set of the reals `z` with `(z ⊕ c) ∘ a ∈ p[T]`. -/
noncomputable def pullT {V : Type u} [L.Structure V] [IsZF V] (a c Y T : V) : V :=
  exT (prod Y omega) (comb a Y T (oddF V) omega (closedTree (rsts c)))

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {a c x z Y T : V}

theorem isFunc_oddF : IsFunc (oddF V) omega omega :=
  (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact succ_mem_omega (dbl_mem hk)

theorem cps_oddF (hx : x ∈ Rl V) : cps x (oddF V) = odd x :=
  (isFunc_cps (mem_Rl.1 hx) isFunc_oddF).ext (isFunc_odd (mem_Rl.1 hx)) fun k hk => by
    rw [app_cps hk, oddF, app_lam hk, odd, app_lam hk]

theorem mem_closedRl_rsts (hc : c ∈ Rl V) : x ∈ closedRl (rsts c) ↔ x = c := by
  have h1 : ∀ s, s ∈ rsts c ↔ s ∈ FinSeq (omega : V) ∧ rst c (dom s) = s := fun s => mem_sep
  rw [mem_closedRl]
  constructor
  · rintro ⟨hx, h⟩
    have hx' := mem_Rl.1 hx
    refine hx'.ext (mem_Rl.1 hc) fun k hk => ?_
    have h2 := succ_mem_omega hk
    have h3 := ((h1 _).1 (h _ h2)).2
    have h4 : k ∈ succ k := mem_succ.2 (.inr rfl)
    rw [dom_rst_branch hx' h2] at h3
    rw [← hx'.app_rst (mem_omega_subset h2) h4, ← h3, (mem_Rl.1 hc).app_rst (mem_omega_subset h2) h4]
  · rintro rfl
    refine ⟨hc, fun n hn => (h1 _).2 ⟨(mem_Rl.1 hc).rst_mem_FinSeq hn, ?_⟩⟩
    rw [dom_rst_branch (mem_Rl.1 hc) hn]

theorem mem_projM_pullT (ha : IsFunc a omega omega) (hc : c ∈ Rl V) :
    z ∈ projM (pullT a c Y T) omega (prod omega (prod Y omega)) ↔
      z ∈ Rl V ∧ cps (jn z c) a ∈ projM T omega Y := by
  rw [pullT, mem_projM_exT]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw, h1, h2⟩ := (mem_projM_comb ha isFunc_oddF).1 hw
    have hw' := mem_Rl.2 hw
    rw [projM_closedTree, cps_oddF hw', mem_closedRl_rsts hc] at h2
    rw [← h2, jn_evn_odd hw']
    exact ⟨evn_mem hw', h1⟩
  · rintro ⟨hz, h⟩
    have hw := jn_mem hz hc
    refine ⟨jn z c, (mem_projM_comb ha isFunc_oddF).2 ⟨mem_Rl.1 hw, h, ?_⟩, evn_jn hz hc⟩
    rw [projM_closedTree, cps_oddF hw, odd_jn hz hc]
    exact (mem_closedRl_rsts hc).2 rfl

theorem isTr_pullT : IsTr omega (prod omega (prod Y omega)) (pullT a c Y T) := isTr_exT isTr_comb

end ZF

theorem map_pullT {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (a c Y T : W) : e (pullT a c Y T) = pullT (e a) (e c) (e Y) (e T) := by
  have h1 : e (rsts c) = rsts (e c) := by
    rw [rsts, rsts, e.map_sep (P' := fun s => rst (e c) (dom s) = s) fun s _ => ?_, e.map_FinSeq, e.map_omega]
    rw [← e.map_dom, ← e.map_rst, e.eq_iff]
  have h2 : e (oddF W) = oddF U := by
    rw [oddF, oddF, e.map_lam (F' := fun k => succ (dbl k)) fun k _ => by rw [← e.map_dbl, ← e.map_succ],
      e.map_omega]
  rw [pullT, pullT, map_exT, map_comb, map_closedTree, h1, h2, e.map_prod, e.map_omega]

/-- Preimages under the functions `z ↦ (z ⊕ c) ∘ a` of `δ`-universally Baire sets are
`δ`-universally Baire. -/
theorem IsUBk.pre_cps {V : Type u} [L.Structure V] [IsZFC V] {δ A a c : V} (h : IsUBk δ omega A)
    (ha : IsFunc a omega omega) (hc : c ∈ Rl V) :
    IsUBk δ omega (sep (Rl V) fun z => cps (jn z c) a ∈ A) := by
  obtain ⟨Y, T, ⟨Z, U, h1⟩, rfl⟩ := h
  refine ⟨_, pullT a c Y T, ⟨_, pullT a c Z U, isTr_pullT, isTr_pullT, fun ℙ hℙ G => ?_⟩, ?_⟩
  · have h2 := h1.generic ℙ hℙ G
    have ha' : IsFunc (G.chkEmb a) omega omega := G.chkEmb.isReal_iff.2 ha
    have hc' : G.chkEmb c ∈ Rl G.Ext := G.chkEmb.mem_Rl_iff.2 hc
    simp only [G.chkEmb.map_omega, map_pullT, G.chkEmb.map_prod] at h2 ⊢
    refine SetModel.ext fun z => ?_
    rw [mem_projM_pullT ha' hc', h2, mem_sdiff, mem_sdiff, mem_projM_pullT ha' hc', mem_funcs, mem_funcs,
      ← mem_Rl, ← mem_Rl]
    constructor
    · rintro ⟨h3, -, h4⟩
      exact ⟨h3, fun h5 => h4 h5.2⟩
    · rintro ⟨h3, h4⟩
      exact ⟨h3, mem_Rl.2 (isFunc_cps (mem_Rl.1 (jn_mem h3 hc')) ha'), fun h5 => h4 ⟨h3, h5⟩⟩
  · refine SetModel.ext fun z => ?_
    rw [mem_projM_pullT ha hc, mem_sep]

end Trees

/-! ### The property of Baire -/

section Baire

variable {V : Type u} [L.Structure V]

/-- A `δ`-universally Baire set of reals has the property of Baire, if `ω < δ`. -/
theorem hasBP_of_isUBk [IsZFC V] [Countable V] {δ A : V} (hδ : omega ∈ δ) (h : IsUBk δ omega A) :
    HasBP (Rl V) (opR V) A := by
  obtain ⟨Y, T, ⟨Z, U, hT, hU, h1⟩, rfl⟩ := h
  rw [projM_omega]
  refine hasBP_of_trees hT hU fun G => ?_
  have h2 := h1 (nbF V) ⟨omega, hδ, nbP_leC⟩ G
  rwa [G.chkEmb.map_omega, projM_omega, projM_omega, show funcs omega omega = Rl G.Ext from
    SetModel.ext fun x => by rw [mem_funcs, mem_Rl] ] at h2

variable [IsZF V]

theorem hasBP_of_open {U : V} (hU : U ∈ opR V) : HasBP (Rl V) (opR V) U :=
  HasBP.of_cover (N := fun _ => ∅) (I := omega) (by prove_def) (.refl _) hU
    (fun _ _ W hW hx => ⟨W, hW, hx, Subset.refl _, fun x _ => notMem_empty x⟩) fun _ _ _ => Iff.rfl

theorem hasBP_empty : HasBP (Rl V) (opR V) (∅ : V) :=
  hasBP_of_open (mem_opR.2 ⟨fun x hx => (notMem_empty x hx).elim, fun x hx => (notMem_empty x hx).elim⟩)

/-- A set with the property of Baire is not a flip set. -/
theorem _root_.SetModel.HasBP.false_of_flip {S : V} (hS : HasBP (Rl V) (opR V) S)
    (h : ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S)) :
    False := by
  obtain ⟨U, hU, N, -, hN, h1⟩ := hS
  -- a basic open set that is contained in `U` or disjoint from it
  obtain ⟨s, hs, b, hb⟩ :
      ∃ s, s ∈ FinSeq (omega : V) ∧ ∃ b : Prop, ∀ x, x ∈ nb s → (x ∈ U ↔ b) := by
    by_cases hU0 : ∃ x, x ∈ U
    · obtain ⟨x, hx⟩ := hU0
      obtain ⟨n, hn, h2⟩ := (mem_opR.1 hU).2 x hx
      have hxf := mem_Rl.1 ((mem_opR.1 hU).1 x hx)
      refine ⟨_, hxf.rst_mem_FinSeq hn, True, fun y hy => iff_true_intro ?_⟩
      obtain ⟨hyf, hy⟩ := mem_nb.1 hy
      rw [(hxf.rst (mem_omega_subset hn)).dom_eq] at hy
      exact h2 y (mem_Rl.2 hyf) hy
    · exact ⟨∅, empty_mem_FinSeq _, False, fun x _ => iff_false_intro fun hx => hU0 ⟨x, hx⟩⟩
  obtain ⟨hn, hsf⟩ := mem_FinSeq_dom hs
  have hs0 := snoc_mem_FinSeq hs (empty_mem_omega (V := V))
  obtain ⟨z, hz, h2⟩ := exists_avoid_flp (n := dom s) hN hs0
  obtain ⟨hzf, hz⟩ := mem_nb.1 hz
  have hd : dom (snoc s ∅) = succ (dom s) := (isFunc_snoc hsf (empty_mem_omega (V := V))).dom_eq
  rw [hd] at hz
  have hsub : dom s ⊆ succ (dom s) := fun x hx => mem_succ.2 (.inl hx)
  have hzs : rst z (dom s) = s := by rw [← rst_rst hsub, hz, hsf.rst_snoc empty_mem_omega]
  have hz0 : app z (dom s) = ∅ := by
    rw [← hzf.app_rst (mem_omega_subset (succ_mem_omega hn)) (mem_succ.2 (.inr rfl)), hz,
      app_snoc_last hsf (empty_mem_omega (V := V))]
  have hz1 : flp (dom s) z ∈ nb s := by
    refine mem_nb.2 ⟨isFunc_flp hzf, ?_⟩
    rw [rst_flp hzf (mem_omega_subset hn), hzs]
    refine (isFunc_flp hsf).ext hsf fun i hi => app_flp_ne hi ?_
    rintro rfl; exact mem_irrefl _ hi
  have h3 := h1 z (mem_Rl.2 hzf) fun k hk => (h2 k hk).1
  have h4 := h1 _ (mem_Rl.2 (isFunc_flp hzf)) fun k hk => (h2 k hk).2
  have h5 := h _ hn z hzf hz0
  rw [hb _ (mem_nb.2 ⟨hzf, hzs⟩)] at h3
  rw [hb _ hz1] at h4
  tauto

end Baire

/-! ### The flip set of a universally Baire wellorder -/

section Mod

variable {V : Type u} [L.Structure V] [IsZF V] {s t w w' z z' : V}

/-- The real `w` has the digits of the finite sequence `s`, and then the digits of `z`. -/
def IsMd (s z w : V) : Prop := w ∈ Rl V ∧ (∀ k, k ∈ dom s → app w k = app s k) ∧
  ∀ k, k ∈ (omega : V) → k ∉ dom s → app w k = app z k

@[defn] protected theorem DP.isMd {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsMd (f c) (g c) (h c) := by unfold DerivedModel.IsMd; prove_def

theorem IsMd.eq (h : IsMd s z w) (h' : IsMd s z w') : w = w' :=
  (mem_Rl.1 h.1).ext (mem_Rl.1 h'.1) fun k hk => by
    by_cases h1 : k ∈ dom s
    · rw [h.2.1 k h1, h'.2.1 k h1]
    · rw [h.2.2 k hk h1, h'.2.2 k hk h1]

theorem mem_fcl_iff_isMd : w ∈ fcl z ↔ ∃ s, s ∈ FinSeq (omega : V) ∧ IsMd s z w := by
  rw [mem_fcl_iff]
  constructor
  · rintro ⟨hw, m, hm, h⟩
    have hw' := mem_Rl.1 hw
    refine ⟨rst w m, hw'.rst_mem_FinSeq hm, hw, fun k hk => ?_, fun k hk h1 => ?_⟩
    · rw [dom_rst_branch hw' hm] at hk
      rw [hw'.app_rst (mem_omega_subset hm) hk]
    · rw [dom_rst_branch hw' hm] at h1
      exact h k hk h1
  · rintro ⟨s, hs, hw, -, h⟩
    exact ⟨hw, dom s, dom_mem_omega hs, h⟩

/-- The real `k ↦ k`. -/
noncomputable def idR (V : Type u) [L.Structure V] [IsZF V] : V := lam omega fun k => k

theorem idR_mem : idR V ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hk)

theorem app_idR {k : V} (hk : k ∈ (omega : V)) : app (idR V) k = k := app_lam (F := fun k => k) hk

/-- The change of the digits in `dom s` is a map `z ↦ (z ⊕ id) ∘ b`. -/
theorem exists_md (hs : s ∈ FinSeq (omega : V)) : ∃ b, b ∈ Rl V ∧
    ∀ z, z ∈ Rl V → IsMd s z (cps (jn z (idR V)) b) := by
  classical
  have hs' := isFunc_of_mem_FinSeq hs
  let F : V → V := fun k => if k ∈ dom s then succ (dbl (app s k)) else dbl k
  have hF : DT fun c : Fin 1 → V => F (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  obtain ⟨b, hb0, hb⟩ : ∃ b, IsFn b omega ∧ ∀ k, k ∈ (omega : V) → app b k = F k :=
    ⟨lam omega F, isFn_lam _ hF, fun k hk => app_lam (hF := hF) hk⟩
  have hb1 : ∀ k, k ∈ (omega : V) → k ∈ dom s → app b k = succ (dbl (app s k)) := fun k hk h =>
    (hb k hk).trans (ite_eq_left h)
  have hb2 : ∀ k, k ∈ (omega : V) → k ∉ dom s → app b k = dbl k := fun k hk h =>
    (hb k hk).trans (ite_eq_right h)
  have hbR : b ∈ Rl V := by
    refine mem_Rl.2 (hb0.isFunc fun k hk => ?_)
    by_cases h : k ∈ dom s
    · rw [hb1 k hk h]; exact succ_mem_omega (dbl_mem (hs'.app_mem h))
    · rw [hb2 k hk h]; exact dbl_mem hk
  refine ⟨b, hbR, fun z hz => ?_⟩
  have hw := jn_mem hz (idR_mem (V := V))
  refine ⟨mem_Rl.2 (isFunc_cps (mem_Rl.1 hw) (mem_Rl.1 hbR)), fun k hk => ?_, fun k hk h => ?_⟩
  · have hk' : k ∈ (omega : V) := mem_omega_subset (dom_mem_omega hs) _ hk
    rw [app_cps hk', hb1 k hk' hk, app_jn_succ_dbl hz idR_mem (hs'.app_mem hk), app_idR (hs'.app_mem hk)]
  · rw [app_cps hk, hb2 k hk h, app_jn_dbl hz idR_mem hk]

theorem parC_congr {k : V} (hk : k ∈ (omega : V))
    (h : ∀ i, i ∈ k → ((app z i = ∅ ↔ app w i = ∅) ↔ (app z' i = ∅ ↔ app w' i = ∅))) :
    parC w z k = parC w' z' k := by
  classical
  refine omega_induction (P := fun j => j ⊆ k → parC w z j = parC w' z' j) (by prove_def)
    (fun _ => by rw [parC_empty, parC_empty]) (fun j hj ih h1 => ?_) hk (Subset.refl _)
  rw [parC_succ hj, parC_succ hj, ih fun i hi => h1 i (mem_succ.2 (.inl hi))]
  by_cases h2 : app z j = ∅ ↔ app w j = ∅
  · rw [ite_eq_left h2, ite_eq_left ((h j (h1 j (mem_succ.2 (.inr rfl)))).1 h2)]
  · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 ((h j (h1 j (mem_succ.2 (.inr rfl)))).2 h3)]

/-- For a fixed `s` the parity of the changes is a clopen condition. -/
theorem evD_open (hs : s ∈ FinSeq (omega : V)) :
    sep (Rl V) (fun z => ∃ w, IsMd s z w ∧ EvD w z) ∈ opR V := by
  have hm : ∀ z, z ∈ sep (Rl V) (fun z => ∃ w, IsMd s z w ∧ EvD w z) ↔
      z ∈ Rl V ∧ ∃ w, IsMd s z w ∧ EvD w z := fun z => mem_sep
  have hd := dom_mem_omega hs
  have h1 : ∀ {z w}, IsMd s z w → (EvD w z ↔ parC w z (dom s) = ∅) := fun {z w} hw =>
    evD_iff_of_eq hd fun i hi h => (hw.2.2 i hi ((subset_iff_notMem hd hi).1 h)).symm
  refine mem_opR.2 ⟨fun z hz => ((hm z).1 hz).1, fun z hz => ⟨dom s, hd, fun z' hz' h => ?_⟩⟩
  obtain ⟨hz, w, hw, h2⟩ := (hm z).1 hz
  obtain ⟨b, -, hb⟩ := exists_md hs
  refine (hm z').2 ⟨hz', _, hb z' hz', (h1 (hb z' hz')).2 ?_⟩
  rw [← (h1 hw).1 h2]
  refine parC_congr hd fun i hi => ?_
  rw [(hb z' hz').2.1 i hi, hw.2.1 i hi, ← (mem_Rl.1 hz').app_rst (mem_omega_subset hd) hi, h,
    (mem_Rl.1 hz).app_rst (mem_omega_subset hd) hi]

end Mod

section Flip

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ B s t : V}

/-- The comparison of two finite changes of `z` in the order given by `B` has the property of
Baire. -/
theorem IsUBk.hasBP_md (hδ : omega ∈ δ) (h : IsUBk δ omega B) (hs : s ∈ FinSeq (omega : V))
    (ht : t ∈ FinSeq (omega : V)) :
    HasBP (Rl V) (opR V) (sep (Rl V) fun z => ∃ w, IsMd s z w ∧ ∃ w', IsMd t z w' ∧ jn w' w ∈ B) := by
  obtain ⟨b, hb, h1⟩ := exists_md hs
  obtain ⟨d, hd, h2⟩ := exists_md ht
  have h3 := hasBP_of_isUBk hδ (h.pre_cps (mem_Rl.1 (jn_mem hd hb)) (idR_mem (V := V)))
  rwa [show (sep (Rl V) fun z => cps (jn z (idR V)) (jn d b) ∈ B) =
    sep (Rl V) fun z => ∃ w, IsMd s z w ∧ ∃ w', IsMd t z w' ∧ jn w' w ∈ B from ?_] at h3
  refine SetModel.ext fun z => ?_
  rw [mem_sep, mem_sep]
  refine and_congr_right fun hz => ?_
  have hx := mem_Rl.1 (jn_mem hz (idR_mem (V := V)))
  have h4 : cps (jn z (idR V)) (jn d b) = jn (cps (jn z (idR V)) d) (cps (jn z (idR V)) b) := by
    have h5 := jn_mem hd hb
    have h6 := isFunc_cps hx (mem_Rl.1 h5)
    rw [← jn_evn_odd (mem_Rl.2 h6)]
    congr 1
    · refine (isFunc_evn h6).ext (isFunc_cps hx (mem_Rl.1 hd)) fun k hk => ?_
      rw [evn, app_lam hk, app_cps (dbl_mem hk), app_cps hk, app_jn_dbl hd hb hk]
    · refine (isFunc_odd h6).ext (isFunc_cps hx (mem_Rl.1 hb)) fun k hk => ?_
      rw [odd, app_lam hk, app_cps (succ_mem_omega (dbl_mem hk)), app_cps hk, app_jn_succ_dbl hd hb hk]
  rw [h4]
  constructor
  · exact fun h5 => ⟨_, h1 z hz, _, h2 z hz, h5⟩
  · rintro ⟨w, hw, w', hw', h5⟩
    rwa [hw.eq (h1 z hz), hw'.eq (h2 z hz)] at h5

/-- The flip set of a `δ`-universally Baire order has the property of Baire. -/
theorem IsUBk.hasBP_flipO (hδ : omega ∈ δ) (h : IsUBk δ omega B) : HasBP (Rl V) (opR V) (flipO B) := by
  obtain ⟨f, -, hf, hf'⟩ := exists_enum_omega (∅ : V) (FinSeq_omega_leC (V := V))
  have hf : ∀ n, n ∈ (omega : V) → app f n ∈ FinSeq (omega : V) := fun n hn =>
    (hf n hn).elim id fun h => h ▸ empty_mem_FinSeq _
  let D : V → V → V := fun s t => sep (Rl V) fun z => ∃ w, IsMd s z w ∧ ∃ w', IsMd t z w' ∧ jn w' w ∈ B
  have hD : ∀ s t z, z ∈ D s t ↔ z ∈ Rl V ∧ ∃ w, IsMd s z w ∧ ∃ w', IsMd t z w' ∧ jn w' w ∈ B :=
    fun s t z => mem_sep
  let E : V → V := fun s => sep (Rl V) fun z => ∃ w, IsMd s z w ∧ EvD w z
  have hE : ∀ s z, z ∈ E s ↔ z ∈ Rl V ∧ ∃ w, IsMd s z w ∧ EvD w z := fun s z => mem_sep
  have hDd : ∀ s, DT fun c : Fin 1 → V => D s (app f (c 0)) := fun s => by unfold D; prove_def
  have hDd' : DT fun c : Fin 2 → V => D (app f (c 0)) (app f (c 1)) := by unfold D; prove_def
  let F : V → V := fun n => Rl V \ ((Rl V \ E (app f n)) ∪ bigU omega fun m => D (app f n) (app f m))
  have hF : ∀ n, n ∈ (omega : V) → HasBP (Rl V) (opR V) (F n) := fun n hn => by
    refine HasBP.sdiff isTop_opR (.union isTop_opR (.sdiff isTop_opR (hasBP_of_open (evD_open (hf n hn)))) ?_)
    exact HasBP.bigU (hDd _) isTop_opR fun m hm => h.hasBP_md hδ (hf n hn) (hf m hm)
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by
    have h1 : DT fun c : Fin 1 → V => bigU omega fun m => D (app f (c 0)) (app f m) := by
      unfold D; prove_def
    unfold F E; prove_def
  have hmF : ∀ n, n ∈ (omega : V) → ∀ z, z ∈ F n ↔ z ∈ Rl V ∧ (∃ w, IsMd (app f n) z w ∧ EvD w z) ∧
      ∀ m, m ∈ (omega : V) → z ∉ D (app f n) (app f m) := fun n hn z => by
    rw [mem_sdiff, mem_union, mem_sdiff, mem_bigU (hDd _), hE]
    refine and_congr_right fun hz => ?_
    rw [and_iff_right hz, and_iff_right hz, not_or, not_not]
    exact and_congr_right fun _ => ⟨fun h m hm hz => h ⟨m, hm, hz⟩, fun h ⟨m, hm, hz⟩ => h m hm hz⟩
  have key : flipO B = bigU omega F := by
    refine SetModel.ext fun z => ?_
    rw [mem_bigU hFd, mem_flipO]
    constructor
    · rintro ⟨hz, w, hw, h1, h2⟩
      obtain ⟨s, hs, h3⟩ := mem_fcl_iff_isMd.1 hw
      obtain ⟨n, hn, rfl⟩ := hf' s hs
      refine ⟨n, hn, (hmF n hn z).2 ⟨hz, ⟨w, h3, h2⟩, fun m hm h4 => ?_⟩⟩
      obtain ⟨-, w₁, h5, w', h6, h7⟩ := (hD _ _ _).1 h4
      rw [h5.eq h3] at h7
      exact h1 w' (mem_fcl_iff_isMd.2 ⟨_, hf m hm, h6⟩) h7
    · rintro ⟨n, hn, h1⟩
      obtain ⟨hz, ⟨w, h2, h3⟩, h4⟩ := (hmF n hn z).1 h1
      refine ⟨hz, w, mem_fcl_iff_isMd.2 ⟨_, hf n hn, h2⟩, fun w' hw' h5 => ?_, h3⟩
      obtain ⟨s, hs, h6⟩ := mem_fcl_iff_isMd.1 hw'
      obtain ⟨m, hm, rfl⟩ := hf' s hs
      exact h4 m hm ((hD _ _ _).2 ⟨hz, w, h2, w', h6, h5⟩)
  rw [key]
  exact HasBP.bigU hFd isTop_opR hF

/-- A `δ`-universally Baire set, `ω < δ`, does not define a wellorder of the reals. -/
theorem not_isUBk_of_min (hδ : omega ∈ δ)
    (h1 : ∀ S : V, S ⊆ Rl V → (∃ x, x ∈ S) → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → jn y m ∉ B)
    (h2 : ∀ x y, x ∈ Rl V → y ∈ Rl V → jn x y ∈ B ∨ x = y ∨ jn y x ∈ B) : ¬ IsUBk δ omega B := fun h =>
  (h.hasBP_flipO hδ).false_of_flip fun _ hn _ hz h0 => flip_flipO h1 h2 hn hz h0

end Flip

/-- A set in `Hom_{<l}` does not define a wellorder of the reals, since it has the property of
Baire. -/
theorem not_mem_homLt_of_min {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l B : V}
    (hl : IsLimWoodin l)
    (h1 : ∀ S : V, S ⊆ Rl V → (∃ x, x ∈ S) → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → jn y m ∉ B)
    (h2 : ∀ x y, x ∈ Rl V → y ∈ Rl V → jn x y ∈ B ∨ x = y ∨ jn y x ∈ B) : B ∉ HomLt l omega := by
  rw [homLt_eq_uBk hl]
  refine fun hB => not_isUBk_of_min ?_ h1 h2 (mem_UBk.1 hB)
  obtain ⟨δ, hδl, -, hδ⟩ := hl.2 ∅ (empty_mem_lim hl.1)
  exact hl.isOrd.trans hδ.1.2.1 hδl

end DerivedModel
