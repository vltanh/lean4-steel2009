module

public import DerivedModel.Section4.StrongAt
public import DerivedModel.Section4.StrongHull
public import DerivedModel.Section4.StrongIter
public import DerivedModel.Section4.StrongMS

/-!
# The complement of the image of a tree under a strong embedding

Let `J : V → W` witness that `κ` is `l`-strong (`StrongAt`), with `l` a limit ordinal, let `T` be a tree
on `ω × Z`, and let `G` be `V`-generic for a forcing notion in `V_l` such that the set `P(P(κ))` of `V` is
countable in `V[G]`. Then `J(T)` has a complement in `V[G]` for the forcing notions of size less than `l`
(`StrongAt.exists_compl`).

The proof is the one of Theorem 4.5 of J. R. Steel, *The derived model theorem*.

* `T₀` is a tree on `ω × κ` with the projection of `T` in the extensions by the forcing notions in `V_κ`
  (`exists_hullTree`). In `W` the trees `J(T₀)` and `J(T)` have the same projection in the extensions by
  the forcing notions in `V_{J(κ)}`.
* The elements `t` of `J(κ)^{<ω}` generate `κ`-complete ultrafilters `d(t)` on `V_κ`. In `V[G]` there is an
  enumeration `m` of the pairs `(n, J(U))`, for the `κ`-complete ultrafilters `U` of `V` on `V_κ`. The
  tree is the Martin-Solovay tree `msT` of `m`, with the ultrapowers of `W`.
* A real in the projections of both trees gives a branch `y` of `J(T₀)` and a descending sequence of
  ordinals along the tower of the measures `J(d(y ↾ n))`. By absoluteness there are such sequences in
  `V`, and there the tower is countably complete, because `y` is a thread of its images
  (`StrongAt.not_desc`).
* Each real of an extension of `V[G]` by a forcing notion of size less than `l` belongs to an extension
  of `W` by a forcing notion in `V_l ⊆ W`, and there the ranks of the tree give a branch of `msT`
  (`StrongMS.exists_msFun`).

Departure from the paper: the enumeration `m` lists each pair infinitely often, so that a tower of
measures has places in it that increase, and all ordinals of the tree are bounded by one ordinal of
`W`, so that the tree is a set. The measures are ultrafilters on `V_κ`, which contains `κ^{<ω}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

open StrongMS

open Classical in
/-- A nonempty countable set has an enumeration that lists each element infinitely often. -/
theorem exists_enum_often {V : Type u} [L.Structure V] [IsZFC V] {C : V} (hC : C ≼ᶜ omega)
    (h0 : ∃ c, c ∈ C) : ∃ m, IsFunc m omega C ∧ ∀ c k, c ∈ C → k ∈ (omega : V) →
      ∃ i, i ∈ (omega : V) ∧ k ∈ i ∧ app m i = c := by
  obtain ⟨c₀, hc₀⟩ := h0
  obtain ⟨g, -, hg⟩ := exists_enum_inf hC
  let F : V → V := fun i => ite (app g i ∈ C) (app g i) c₀
  have hF : DT fun c : Fin 1 → V => F (c 0) := DT.ite (P := fun c => app g (c 0) ∈ C) (by prove_def)
    (by prove_def) (by prove_def)
  have hm : ∀ i, i ∈ (omega : V) → app (lam omega F) i = F i := fun i hi => app_lam hi hF
  refine ⟨lam omega F, (isFn_lam _ hF).isFunc fun i hi => ?_, fun c k hc hk => ?_⟩
  · rw [hm i hi]
    by_cases h : app g i ∈ C
    · rw [show F i = app g i from ite_eq_left h]; exact h
    · rw [show F i = c₀ from ite_eq_right h]; exact hc₀
  · obtain ⟨i, hi, h1, rfl⟩ := hg c hc (succ k) (succ_mem_omega hk)
    exact ⟨i, hi, h1 _ (mem_succ.2 (.inr rfl)), by rw [hm i hi]; exact ite_eq_left hc⟩

/-- The sequence `ν` of ultrafilters on `V_κ` is coherent. -/
def Coh {V : Type u} [L.Structure V] [IsZF V] (κ ν : V) : Prop := ∀ n, n ∈ (omega : V) →
  ∀ X, X ∈ app ν n → sep (Vs κ) (fun v => rst v n ∈ X) ∈ app ν (succ n)

theorem UP.coh : UP.{u} fun _ (c : Fin 2 → _) => Coh (c 0) (c 1) := by unfold Coh; prove_up

namespace StrongAt

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l : V} {W : Type u} [L.Structure W] [IsZFC W]
  {i : EndEmb W V} {J : V ↪ₑ[L] W}

/-- The function that assigns to `t ∈ J(V_κ)` the ultrafilter on `V_κ` that `t` generates. -/
def IsDer (κ : V) (i : EndEmb W V) (J : V ↪ₑ[L] W) (d : V) : Prop :=
  ∀ t, t ∈ i (J (Vs κ)) → app d t ∈ cms κ (Vs κ) ∧ ∀ X, X ∈ app d t ↔ X ⊆ Vs κ ∧ t ∈ i (J X)

theorem emb_omega (J : V ↪ₑ[L] W) : J omega = omega :=
  UT.map_eq (n := 0) (f := fun _ _ => omega) (by prove_up) J Fin.elim0

theorem emb_app (J : V ↪ₑ[L] W) (f x : V) : J (app f x) = app (J f) (J x) :=
  UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) J ![f, x]

theorem emb_opair (J : V ↪ₑ[L] W) (x y : V) : J (opair x y) = opair (J x) (J y) :=
  UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) J ![x, y]

theorem emb_succ (J : V ↪ₑ[L] W) (x : V) : J (succ x) = succ (J x) :=
  UT.map_eq (f := fun _ c => succ (c 0)) (by prove_up) J ![x]

theorem emb_rst (J : V ↪ₑ[L] W) (x y : V) : J (rst x y) = rst (J x) (J y) :=
  UT.map_eq (f := fun _ c => rst (c 0) (c 1)) (by prove_up) J ![x, y]

theorem emb_cms (J : V ↪ₑ[L] W) (κ : V) : J (cms κ (Vs κ)) = cms (J κ) (Vs (J κ)) :=
  UT.map_eq (f := fun _ c => cms (c 0) (Vs (c 0))) (by prove_up) J ![κ]

theorem finSeq_mem_Vs {n t : V} (hκ : IsInacc κ) (hn : n ∈ (omega : V)) (ht : IsFunc t n κ) :
    t ∈ Vs κ := by
  have hl := hκ.isLim
  have hnκ := hl.1.trans hn hκ.2.1
  obtain ⟨β, hβ, h⟩ := hκ.1.2 n hnκ t ht
  refine isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl (ord_mem_Vs hl hnκ) (ord_mem_Vs hl hβ))
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (ht.1 z hz)
  exact opair_mem_prod.2 ⟨ha, (ht.opair_mem_iff ha).1 hz ▸ h a ha⟩

/-- An element of `V_κ` is the image of its image under `J`. -/
theorem exists_eq (h : StrongAt κ l i J) {t : V} (ht : t ∈ Vs κ) : i (J t) = t := h.app_eq_self ht

theorem omega_mem_Vs (h : StrongAt κ l i J) {n : V} (hn : n ∈ (omega : V)) : n ∈ Vs κ :=
  ord_mem_Vs h.isInacc.isLim (h.isInacc.isLim.1.trans hn h.isInacc.2.1)

theorem fin_mem (h : StrongAt κ l i J) {n t : V} (hn : n ∈ (omega : V)) (ht : IsFunc t n (i (J κ))) :
    t ∈ i (J (Vs κ)) := by
  have h1 : FinSeq κ ⊆ Vs κ := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom ht
    exact finSeq_mem_Vs h.isInacc h1 h2
  have h2 : J (FinSeq κ) = FinSeq (J κ) :=
    UT.map_eq (f := fun _ c => FinSeq (c 0)) (by prove_up) J ![κ]
  have h3 := i.subset_iff.2 ((emb_subset_iff J).2 h1)
  refine h3 _ ?_
  rw [h2, i.map_FinSeq]
  exact mem_FinSeq.2 ⟨n, hn, ht⟩

/-- The measures that are generated by the initial segments of a branch of `J(T₀)` over `x` form a
tower that concentrates on the tree over `x`. -/
theorem mem_lkS_der (h : StrongAt κ l i J) {d T₀ s t n : V} (hd : IsDer κ i J d)
    (hn : n ∈ (omega : V)) (hs : IsFunc s (succ n) omega) (ht : IsFunc t (succ n) (i (J κ)))
    (hst : opair s t ∈ i (J T₀)) (hT₀ : IsTreeOn T₀ κ) :
    opair s (opair (app d (rst t n)) (app d t)) ∈ lkS κ T₀ := by
  have hn1 := succ_mem_omega hn
  have htn : IsFunc (rst t n) n (i (J κ)) := ht.rst (subset_succ_self n)
  have h1 := hd t (h.fin_mem hn1 ht)
  have h2 := hd (rst t n) (h.fin_mem hn htn)
  have hJT : IsTreeOn (i (J T₀)) (i (J κ)) := i.isTreeOn
    ((UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T₀, κ]).2 hT₀)
  have hsV : s ∈ Vs κ := isTrans_mem_Vs h.isInacc.isLim hs.1 (prod_mem_Vs h.isInacc.isLim
    (h.omega_mem_Vs hn1) (ord_mem_Vs h.isInacc.isLim h.isInacc.2.1))
  have hnV := h.omega_mem_Vs hn
  -- membership of a point in the image of a section
  have key : ∀ {s' t'}, s' ∈ Vs κ → t' ∈ i (J (Vs κ)) → opair s' t' ∈ i (J T₀) →
      t' ∈ i (J (sep (Vs κ) fun v => opair s' v ∈ T₀)) := fun {s' t'} hs' ht' h3 => by
    have h4 : J (sep (Vs κ) fun v => opair s' v ∈ T₀) = sep (J (Vs κ)) fun v => opair (J s') v ∈ J T₀ :=
      UT.map_eq (f := fun _ c => sep (c 0) fun v => opair (c 1) v ∈ c 2) (by prove_up) J ![Vs κ, s', T₀]
    obtain ⟨w, hw, rfl⟩ := i.mem_map.1 ht'
    rw [h4, i.mem_iff, mem_sep]
    refine ⟨hw, ?_⟩
    rwa [← i.mem_iff, i.map_opair, h.app_eq_self hs']
  refine (mem_lkS hs hn).2 ⟨⟨h2.1, h1.1⟩, (h2.2 _).2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩,
    (h1.2 _).2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩, fun X hX => (h1.2 _).2
      ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩⟩
  · exact key (isTrans_mem_Vs h.isInacc.isLim rst_subset hsV) (h.fin_mem hn htn) (hJT.2 _ _ n hst hn)
  · exact key hsV (h.fin_mem hn1 ht) hst
  · have h3 := ((h2.2 X).1 hX).2
    have h4 : J (sep (Vs κ) fun v => rst v n ∈ X) = sep (J (Vs κ)) fun v => rst v (J n) ∈ J X :=
      UT.map_eq (f := fun _ c => sep (c 0) fun v => rst v (c 1) ∈ c 2) (by prove_up) J ![Vs κ, n, X]
    obtain ⟨w, hw, h5⟩ := i.mem_map.1 (h.fin_mem hn1 ht)
    rw [h4, h5, i.mem_iff, mem_sep]
    refine ⟨hw, ?_⟩
    rw [← i.mem_iff, i.map_rst, h.app_eq_self hnV, ← h5]
    exact h3

/-- **The towers of the branches are countably complete.** Along the tower of the images of the
measures that are generated by the initial segments of a function `y : ω → J(κ)` there is no
descending sequence of ordinals. -/
theorem not_desc₀ (h : StrongAt κ l i J) {d y β : V} {χ : W} (hd : IsDer κ i J d) (hχ : IsOrd χ)
    (hy : IsFunc y omega (i (J κ))) (hβ : ∀ n, n ∈ (omega : V) →
      opair (opair n (opair (i (J (app d (rst y n)))) (i (J (app d (rst y (succ n)))))))
        (opair (app β n) (app β (succ n))) ∈ i (rjS (J κ) χ)) : False := by
  have hκ := h.isInacc
  have hκ' : IsLim (J κ) :=
    (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) J ![κ]).2 hκ.isLim
  have hω' : omega ∈ J κ := by have h1 := (emb_mem_iff J).2 hκ.2.1; rwa [emb_omega] at h1
  have hyn : ∀ n, n ∈ (omega : V) → rst y n ∈ i (J (Vs κ)) := fun n hn =>
    h.fin_mem hn (hy.rst (mem_omega_subset hn))
  let ν : V := lam omega fun n => app d (rst y n)
  have hν : ∀ n, n ∈ (omega : V) → app ν n = app d (rst y n) := fun n hn => app_lam hn
  have hν1 : ∀ n, n ∈ (omega : V) → app ν n ∈ cms κ (Vs κ) := fun n hn => by
    rw [hν n hn]; exact (hd _ (hyn n hn)).1
  have hν2 : ∀ n, n ∈ (omega : V) → ∀ X, X ∈ app ν n →
      sep (Vs κ) (fun v => rst v n ∈ X) ∈ app ν (succ n) := fun n hn X hX => by
    have hn1 := succ_mem_omega hn
    rw [hν n hn] at hX
    rw [hν _ hn1]
    refine ((hd _ (hyn _ hn1)).2 _).2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩
    have h3 := (((hd _ (hyn n hn)).2 X).1 hX).2
    have h4 : J (sep (Vs κ) fun v => rst v n ∈ X) = sep (J (Vs κ)) fun v => rst v (J n) ∈ J X :=
      UT.map_eq (f := fun _ c => sep (c 0) fun v => rst v (c 1) ∈ c 2) (by prove_up) J ![Vs κ, n, X]
    obtain ⟨w, hw, h5⟩ := i.mem_map.1 (hyn _ hn1)
    rw [h4, h5, i.mem_iff, mem_sep]
    refine ⟨hw, ?_⟩
    rw [← i.mem_iff, i.map_rst, h.app_eq_self (h.omega_mem_Vs hn), ← h5, rst_rst (subset_succ_self n)]
    exact h3
  -- the tower is countably complete
  have hcc : CC ν := fun B hB => by
    have h1 : ∀ n, n ∈ (omega : V) → rst y n ∈ i (J (app B n)) := fun n hn => by
      have h2 := hB n hn
      rw [hν n hn] at h2
      exact (((hd _ (hyn n hn)).2 _).1 h2).2
    obtain ⟨z, hz, h2⟩ := exists_thread i (c := sep (FinSeq (J κ)) fun t => t ∈ app (J B) (dom t)) hy
      fun k hk => by
        have hk1 := succ_mem_omega hk
        have hk2 := hy.rst (mem_omega_subset hk1)
        have h3 := h1 _ hk1
        obtain ⟨t, -, h4⟩ := i.mem_map.1 h3
        rw [h4, i.mem_iff]
        rw [h4] at h3 hk2
        refine (mem_sep).2 ⟨i.mem_iff.1 (by
          rw [i.map_FinSeq]; exact mem_FinSeq.2 ⟨_, hk1, hk2⟩), ?_⟩
        rw [← i.mem_iff, i.map_app, i.map_dom, hk2.dom_eq]
        rw [emb_app, i.map_app, h.app_eq_self (h.omega_mem_Vs hk1)] at h3
        exact h3
    have h3 : Thr (J B) := ⟨z, hz.isFn, succ ∅, succ_mem_omega empty_mem_omega, fun n hn hn0 => by
      rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
      · exact (notMem_empty _ (hn0 ∅ (mem_succ.2 (.inr rfl)))).elim
      · have h4 := ((mem_sep).1 (h2 k hk)).2
        rwa [(hz.rst (mem_omega_subset hn)).dom_eq] at h4⟩
    exact (UP.map_iff (P := fun _ c => Thr (c 0)) (by unfold Thr; prove_up) J ![B]).1 h3
  have hJ : ∀ n, n ∈ (omega : W) → ∃ m, m ∈ (omega : V) ∧ J m = n ∧ i n = m := fun n hn => by
    have h1 := i.mem_omega_iff.2 hn
    have h2 := h.app_eq_self (h.omega_mem_Vs h1)
    exact ⟨i n, h1, i.eq_iff.1 h2, rfl⟩
  refine not_desc_of_cc i hκ' hω' hχ (ν := J ν) (β := β) (fun n hn => ?_) (fun n hn X hX => ?_)
    ((UP.map_iff (P := fun _ c => CC (c 0)) (by unfold CC Thr; prove_up) J ![ν]).2 hcc) fun n hn => ?_
  · obtain ⟨m, hm, rfl, -⟩ := hJ n hn
    rw [← emb_app, ← emb_cms, emb_mem_iff]; exact hν1 m hm
  · obtain ⟨m, hm, rfl, -⟩ := hJ n hn
    exact (UP.coh.map_iff J ![κ, ν]).2 hν2 _ hn X hX
  · obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
    obtain ⟨m, hm, rfl, h1⟩ := hJ n hn'
    have h2 := hβ m hm
    rw [← hν m hm, ← hν _ (succ_mem_omega hm), emb_app, emb_app, i.map_app, i.map_app, emb_succ,
      i.map_succ, h1] at h2
    rw [h1]; exact h2

/-- The function that assigns to `t ∈ J(V_κ)` the image of the measure that `t` generates. -/
theorem exists_derJ (h : StrongAt κ l i J) : ∃ d D : V, IsDer κ i J d ∧
    ∀ t, t ∈ i (J (Vs κ)) → app D t = i (J (app d t)) := by
  obtain ⟨d, hd⟩ := h.exists_der
  obtain ⟨j, hj⟩ := h.amen (cms κ (Vs κ))
  refine ⟨d, lam (i (J (Vs κ))) fun t => app j (app d t), hd, fun t ht => ?_⟩
  rw [app_lam ht, hj _ (hd t ht).1]

/-- **The towers of the branches, in outer models.** -/
theorem not_desc (h : StrongAt κ l i J) {d D : V} {χ : W} (hd : IsDer κ i J d) (hχ : IsOrd χ)
    (hD : ∀ t, t ∈ i (J (Vs κ)) → app D t = i (J (app d t))) {U : Type u} [L.Structure U] [IsZF U]
    (e : EndEmb V U) {y β : U} (hy : IsFunc y omega (e (i (J κ)))) (hβ : ∀ n, n ∈ (omega : U) →
      opair (opair n (opair (app (e D) (rst y n)) (app (e D) (rst y (succ n)))))
        (opair (app β n) (app β (succ n))) ∈ e (i (rjS (J κ) χ))) : False := by
  let θ : V := i (jS (Vs (J κ)) χ (cms (J κ) (Vs (J κ))))
  let Y : V := prod (i (J κ)) θ
  have hβθ : ∀ n, n ∈ (omega : U) → app β n ∈ e θ := fun n hn =>
    (of_mem_rjS (e.comp i) (hβ n hn)).1
  let w : U := lam omega fun n => opair (app y n) (app β n)
  have hw : ∀ n, n ∈ (omega : U) → app w n = opair (app y n) (app β n) := fun n hn => app_lam hn
  have hwf : IsFunc w omega (e Y) := (isFn_lam _).isFunc fun n hn => by
    rw [hw n hn, e.map_prod]; exact opair_mem_prod.2 ⟨hy.app_mem hn, hβθ n hn⟩
  have hwf' : IsFunc w omega (prod (e (i (J κ))) (e θ)) := by rw [← e.map_prod]; exact hwf
  have hfst : fsq w = y := (isFunc_fsq hwf').ext hy fun n hn => by
    rw [app_fsq hwf' hn, hw n hn, pfst_opair]
  obtain ⟨z, hz, h1⟩ := exists_thread e (c := sep (FinSeq Y) fun t => ∀ n, succ n ∈ dom t →
    opair (opair n (opair (app D (fsq (rst t n))) (app D (fsq (rst t (succ n))))))
      (opair (psnd (app t n)) (psnd (app t (succ n)))) ∈ i (rjS (J κ) χ)) hwf fun k hk => by
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    obtain ⟨t, ht, h2⟩ := e.exists_rst hwf hk'
    have hk1 := succ_mem_omega hk'
    rw [← e.map_succ, ← h2, e.mem_iff]
    refine (mem_sep).2 ⟨mem_FinSeq.2 ⟨_, hk1, ht⟩, fun n hn => ?_⟩
    rw [ht.dom_eq] at hn
    have hkO := isOrd_of_mem_omega hk1
    have hn2 := mem_omega_subset hk1 _ hn
    have hn1 : n ∈ (omega : V) := isOrd_omega.trans (mem_succ.2 (.inr rfl)) hn2
    have hn3 : n ∈ succ k := hkO.trans (mem_succ.2 (.inr rfl)) hn
    have h3 : ∀ {j}, j ∈ succ k → e (psnd (app t j)) = app β (e j) := fun {j} hj => by
      have hj' := e.mem_omega_iff.2 (mem_omega_subset hk1 _ hj)
      obtain ⟨a, b, -, -, h4⟩ := mem_prod.1 (ht.app_mem hj)
      have h5 : e (app t j) = opair (app y (e j)) (app β (e j)) := by
        rw [e.map_app, h2, hwf.app_rst (mem_omega_subset (e.mem_omega_iff.2 hk1)) (e.mem_iff.2 hj),
          hw _ hj']
      rw [h4, e.map_opair, opair_inj] at h5
      rw [h4, psnd_opair, h5.2]
    have h4 : ∀ {j}, j ⊆ succ k → e (fsq (rst t j)) = rst y (e j) := fun {j} hj => by
      have h5 := mem_omega_subset (e.mem_omega_iff.2 hk1)
      rw [e.map_fsq (ht.rst hj), e.map_rst, h2, rst_rst (e.subset_iff.2 hj),
        ← rst_fsq hwf' (fun z hz => h5 z (e.subset_iff.2 hj z hz)), hfst]
    have h5 := hβ _ (e.mem_omega_iff.2 hn1)
    rwa [← e.map_succ, ← h3 hn, ← h3 hn3, ← h4 (hkO.1 _ hn3), ← h4 (hkO.1 _ hn), ← e.map_app,
      ← e.map_app, ← e.map_opair, ← e.map_opair, ← e.map_opair, ← e.map_opair, e.mem_iff] at h5
  have hy' := isFunc_fsq hz
  refine h.not_desc₀ hd hχ hy' (β := lam omega fun n => psnd (app z n)) fun n hn => ?_
  have hn1 := succ_mem_omega hn
  have hn2 := succ_mem_omega hn1
  have h2 := ((mem_sep).1 (h1 _ hn1)).2 n (by
    rw [(hz.rst (mem_omega_subset hn2)).dom_eq]; exact mem_succ.2 (.inr rfl))
  have h3 := subset_succ_self (succ n)
  have h4 : n ⊆ succ (succ n) := fun z hz => h3 z (subset_succ_self n z hz)
  rw [rst_rst h4, rst_rst h3, ← rst_fsq hz (mem_omega_subset hn), ← rst_fsq hz (mem_omega_subset hn1),
    hz.app_rst (mem_omega_subset hn2) (h3 n (mem_succ.2 (.inr rfl))),
    hz.app_rst (mem_omega_subset hn2) (mem_succ.2 (.inr rfl)),
    hD _ (h.fin_mem hn (hy'.rst (mem_omega_subset hn))),
    hD _ (h.fin_mem hn1 (hy'.rst (mem_omega_subset hn1)))] at h2
  rw [app_lam hn, app_lam hn1]
  exact h2

theorem isLim_J (h : StrongAt κ l i J) : IsLim (J κ) ∧ omega ∈ J κ := by
  refine ⟨(UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) J ![κ]).2 h.isInacc.isLim, ?_⟩
  have h1 := (emb_mem_iff J).2 h.isInacc.2.1
  rwa [emb_omega] at h1

theorem isTreeOn_J (_ : StrongAt κ l i J) {T Z : V} (hT : IsTreeOn T Z) :
    IsTreeOn (i (J T)) (i (J Z)) := i.isTreeOn
  ((UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T, Z]).2 hT)

/-- The set `V_l` is contained in `V_{J(κ)}` of the inner model. -/
theorem mem_VsJ (h : StrongAt κ l i J) {w : W} (hw : i w ∈ Vs l) : w ∈ Vs (J κ) := by
  rw [← i.mem_Vs_iff h.isOrd_J]
  exact Vs_mono h.isOrd_l (i.isOrd_iff.2 h.isOrd_J) ((i.isOrd_iff.2 h.isOrd_J).1 _ h.l_mem) _ hw

section Ext

variable {ℙ : ForcingNotion V} (K : Generic ℙ) (h : StrongAt κ l i J) (hl : IsLim l)
  (hω : omega ∈ l) (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l) {T₀ T Z : V} (hT₀ : IsTreeOn T₀ κ)

include h hl hω hP hR hT₀

/-- In the extensions by the forcing notions in `V_l` the trees `J(T₀)` and `J(T)` have the same
projection if the trees `T₀` and `T` have it in the extensions by the forcing notions in `V_κ`. -/
theorem mem_proj_iff_hull (hT : IsTreeOn T Z) (hE : EqBelow κ T₀ κ T Z) {x : K.Ext} :
    x ∈ proj (K.chkEmb (i (J T))) (K.chkEmb (i (J Z))) ↔
      x ∈ proj (K.chkEmb (i (J T₀))) (K.chkEmb (i (J κ))) := by
  by_cases hx : IsFunc x omega omega
  swap
  · exact iff_of_false (fun h => hx (mem_proj.1 h).1) fun h => hx (mem_proj.1 h).1
  obtain ⟨ℙ, rfl⟩ := Generic.exists_mapF i ℙ (h.sub _ hP) (h.sub _ hR)
  obtain ⟨E, -, hEc⟩ := K.exists_pullExt i
  have hω2 : prod omega omega ∈ Vs l := prod_mem_Vs hl (ord_mem_Vs hl hω) (ord_mem_Vs hl hω)
  obtain ⟨y, rfl⟩ := K.exists_eq_pullExt i hEc hl h.sub hP hω2 (x := x) (by
    rw [K.chkEmb.map_prod, K.chkEmb.map_omega]; exact hx.1)
  have hJT : IsTreeOn (J T) (J Z) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T, Z]).2 hT
  have hJT₀ : IsTreeOn (J T₀) (J κ) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T₀, κ]).2 hT₀
  have hJE : EqBelow (J κ) (J T₀) (J κ) (J T) (J Z) := (UP.eqBelow.map_iff J ![κ, T₀, κ, T, Z]).2 hE
  rw [← hEc, ← hEc, ← hEc, ← hEc, E.mem_proj_iff ((K.pull i).chkEmb.isTreeOn hJT),
    E.mem_proj_iff ((K.pull i).chkEmb.isTreeOn hJT₀)]
  rw [EqBelow.proj_eq (κ := J κ) (T := J T₀) (X := J κ) (S := J T) (Z := J Z) hJE (h.mem_VsJ hP)
    (h.mem_VsJ hR) (K.pull i)]

/-- The ordinals of the measures of `W` over a real that is not in the projection of `J(T₀)`. -/
theorem exists_msFun_ext {χ : W} (hχ : SmallCard χ) (hκχ : SizeLt (Vs (J κ)) χ) (hκχ' : J κ ∈ χ)
    {x : K.Ext} (hx : IsFunc x omega omega)
    (hxT : x ∉ proj (K.chkEmb (i (J T₀))) (K.chkEmb (i (J κ)))) : ∃ F : K.Ext,
      (∀ n u, n ∈ (omega : K.Ext) → u ∈ K.chkEmb (i (cms (J κ) (Vs (J κ)))) →
        app F (opair n u) ∈ K.chkEmb (i (jS (Vs (J κ)) χ (cms (J κ) (Vs (J κ)))))) ∧
      ∀ n u u', n ∈ (omega : K.Ext) →
        opair (rst x (succ n)) (opair u u') ∈ K.chkEmb (i (lkS (J κ) (J T₀))) →
          opair (opair n (opair u u')) (opair (app F (opair n u)) (app F (opair (succ n) u'))) ∈
            K.chkEmb (i (rjS (J κ) χ)) := by
  obtain ⟨ℙ, rfl⟩ := Generic.exists_mapF i ℙ (h.sub _ hP) (h.sub _ hR)
  obtain ⟨E, -, hEc⟩ := K.exists_pullExt i
  have hω2 : prod omega omega ∈ Vs l := prod_mem_Vs hl (ord_mem_Vs hl hω) (ord_mem_Vs hl hω)
  obtain ⟨y, rfl⟩ := K.exists_eq_pullExt i hEc hl h.sub hP hω2 (x := x) (by
    rw [K.chkEmb.map_prod, K.chkEmb.map_omega]; exact hx.1)
  have hJT₀ : IsTreeOn (J T₀) (J κ) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T₀, κ]).2 hT₀
  rw [← hEc, ← hEc, E.mem_proj_iff ((K.pull i).chkEmb.isTreeOn hJT₀)] at hxT
  obtain ⟨F, hF1, hF2⟩ := exists_msFun (K.pull i) h.isLim_J.1 h.isLim_J.2 (h.mem_VsJ hP) hχ hκχ hκχ'
    hJT₀ (E.isReal_iff.1 hx) hxT
  refine ⟨E F, fun n u hn hu => ?_, fun n u u' hn hL => ?_⟩
  · obtain ⟨n, hn', rfl⟩ := E.exists_omega hn
    rw [← hEc] at hu ⊢
    obtain ⟨u, hu', rfl⟩ := E.mem_map.1 hu
    rw [← E.map_opair, ← E.map_app, E.mem_iff]
    exact hF1 n u hn' hu'
  · obtain ⟨n, hn', rfl⟩ := E.exists_omega hn
    rw [← hEc] at hL ⊢
    obtain ⟨a, b, hab, h1, h2⟩ := E.opair_mem.1 hL
    obtain ⟨u₁, u₂, -, -, rfl⟩ : ∃ u₁ u₂, u₁ ∈ (K.pull i).chkEmb (cms (J κ) (Vs (J κ))) ∧
        u₂ ∈ (K.pull i).chkEmb (cms (J κ) (Vs (J κ))) ∧ b = opair u₁ u₂ := by
      have h3 := (K.pull i).chkEmb.subset_iff.2 (show lkS (J κ) (J T₀) ⊆ _ from
        fun z hz => ((mem_sep).1 hz).1) _ hab
      rw [EndEmb.map_prod, EndEmb.map_prod] at h3
      exact mem_prod.1 (opair_mem_prod.1 h3).2
    rw [E.map_opair, opair_inj] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [← E.map_succ, ← E.map_opair, ← E.map_opair, ← E.map_opair, ← E.map_opair, ← E.map_app,
      ← E.map_app, ← E.map_opair, ← E.map_opair, E.mem_iff]
    refine hF2 n u₁ u₂ hn' ?_
    rw [← E.map_succ, ← E.map_rst, E.eq_iff] at h1
    rw [h1]; exact hab

end Ext

/-- **The complement of the image of a tree.** -/
theorem exists_compl [Countable V] (h : StrongAt κ l i J) (hl : IsLim l) (hω : omega ∈ l)
    {ℚ : ForcingNotion V} (hQ : ℚ.P ∈ Vs l) (G : Generic ℚ)
    (hc : G.chkEmb (power (power κ)) ≼ᶜ omega) {T Z : V} (hT : IsTreeOn T Z) :
    ∃ S θ : G.Ext, IsTreeOn S θ ∧ ∀ 𝕊 : ForcingNotion G.Ext, SizeLt 𝕊.P (G.chkEmb l) →
      ∀ (H : Generic 𝕊) (x : H.Ext), IsFunc x omega omega →
        (x ∈ proj (H.chkEmb S) (H.chkEmb θ) ↔
          x ∉ proj (H.chkEmb (G.chkEmb (i (J T)))) (H.chkEmb (G.chkEmb (i (J Z))))) := by
  have hκ := h.isInacc
  obtain ⟨T₀, hT₀, hE⟩ := exists_hullTree hκ hT
  have hJT₀ : IsTreeOn (J T₀) (J κ) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T₀, κ]).2 hT₀
  have hJT : IsTreeOn (J T) (J Z) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T, Z]).2 hT
  obtain ⟨χ, hχ, hκχ, β, hβ, hκβ⟩ := exists_smallCard_above (Vs (J κ)) (power (J κ))
  have hκχ' : J κ ∈ χ := by
    refine (h.isOrd_J.mem_or_subset hχ.isOrd).resolve_right fun h1 => ?_
    exact not_power_leC (J κ) (hκβ.trans (leC_of_subset (h.isOrd_J.1 _ (h1 _ hβ))))
  obtain ⟨d, D, hd, hD⟩ := h.exists_derJ
  have hbr : IsTreeOn (G.chkEmb (i (J T₀))) (G.chkEmb (i (J κ))) :=
    G.chkEmb.isTreeOn (i.isTreeOn hJT₀)
  let θ : V := i (jS (Vs (J κ)) χ (cms (J κ) (Vs (J κ))))
  let L₀ : V := i (lkS (J κ) (J T₀))
  let R₀ : V := i (rjS (J κ) χ)
  -- the images of the measures
  obtain ⟨j, hj⟩ := h.amen (cms κ (Vs κ))
  let C : V := repl (prod omega (cms κ (Vs κ))) fun p => opair (pfst p) (app j (psnd p))
  have hC : ∀ {n U}, n ∈ (omega : V) → U ∈ cms κ (Vs κ) → opair n (i (J U)) ∈ C := fun hn hU =>
    (mem_repl).2 ⟨_, opair_mem_prod.2 ⟨hn, hU⟩, by rw [pfst_opair, psnd_opair, hj _ hU]⟩
  have hC' : ∀ {c}, c ∈ C → ∃ n U, n ∈ (omega : V) ∧ U ∈ cms κ (Vs κ) ∧ c = opair n (i (J U)) :=
    fun hc => by
      obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hc
      obtain ⟨n, U, hn, hU, rfl⟩ := mem_prod.1 hp
      exact ⟨n, U, hn, hU, by rw [pfst_opair, psnd_opair, hj _ hU]⟩
  have hcC : G.chkEmb C ≼ᶜ omega := by
    have h1 : cms κ (Vs κ) ≼ᶜ power (power κ) :=
      (leC_of_subset fun U hU => ((mem_sep).1 hU).1).trans (power_leC (power_leC hκ.Vs_leC))
    have h2 : G.chkEmb C ≼ᶜ G.chkEmb (prod omega (cms κ (Vs κ))) := G.chkEmb.leC (repl_leC _)
    rw [G.chkEmb.map_prod, G.chkEmb.map_omega] at h2
    exact h2.trans ((prod_leC (.refl _) ((G.chkEmb.leC h1).trans hc)).trans (square_leC (.refl _)))
  have h0 : ∃ c, c ∈ G.chkEmb C := ⟨_, G.chkEmb.mem_iff.2 (hC empty_mem_omega (hd (i (J ∅))
    (i.mem_iff.2 ((emb_mem_iff J).2 (h.omega_mem_Vs empty_mem_omega)))).1)⟩
  obtain ⟨m, hm, hm1⟩ := exists_enum_often hcC h0
  have hm2 : ∀ k, k ∈ (omega : G.Ext) → ∃ n U, n ∈ (omega : V) ∧ U ∈ cms κ (Vs κ) ∧
      app m k = opair (G.chkEmb n) (G.chkEmb (i (J U))) := fun k hk => by
    obtain ⟨c, hc', h1⟩ := G.chkEmb.mem_map.1 (hm.app_mem hk)
    obtain ⟨n, U, hn, hU, rfl⟩ := hC' hc'
    exact ⟨n, U, hn, hU, by rw [h1, G.chkEmb.map_opair]⟩
  refine ⟨msT m (G.chkEmb L₀) (G.chkEmb R₀) (G.chkEmb θ), G.chkEmb θ, isTreeOn_msT _ _ _ _,
    fun 𝕊 hS H x hx => ⟨fun hxS hxT => ?_, fun hxT => ?_⟩⟩
  all_goals
    obtain ⟨ℙ, hP, hR, h1⟩ := G.exists_iteration_small hl hQ hS
    obtain ⟨K, E, hE1, hE2⟩ := h1 H
    have key : x ∈ proj (H.chkEmb (G.chkEmb (i (J T)))) (H.chkEmb (G.chkEmb (i (J Z)))) ↔
        x ∈ proj (H.chkEmb (G.chkEmb (i (J T₀)))) (H.chkEmb (G.chkEmb (i (J κ)))) := by
      rw [← E.mem_proj_iff (H.chkEmb.isTreeOn (G.chkEmb.isTreeOn (i.isTreeOn hJT))),
        ← E.mem_proj_iff (H.chkEmb.isTreeOn hbr), hE1, hE1, hE1, hE1]
      exact h.mem_proj_iff_hull K hl hω hP hR hT₀ hT hE
    rw [key] at hxT
  · -- the projections are disjoint
    obtain ⟨z, hz1, hz2⟩ := (H.chkEmb.disjoint_proj (isTreeOn_msT _ _ _ _) hbr).1 ⟨x, hxS, hxT⟩
    obtain ⟨hz, y, hy, hyb⟩ := mem_proj.1 hz2
    let u : G.Ext := lam omega fun n => app (G.chkEmb D) (rst y n)
    have hu : ∀ n, n ∈ (omega : G.Ext) → app u n = app (G.chkEmb D) (rst y n) :=
      fun n hn => app_lam hn
    have hDt : ∀ {t}, t ∈ i (J (Vs κ)) → app (G.chkEmb D) (G.chkEmb t) =
        G.chkEmb (i (J (app d t))) := fun ht => by rw [← G.chkEmb.map_app, hD _ ht]
    have hu1 : ∀ n, n ∈ (omega : G.Ext) →
        opair (rst z (succ n)) (opair (app u n) (app u (succ n))) ∈ G.chkEmb L₀ := fun n hn => by
      obtain ⟨n, hn', rfl⟩ := G.chkEmb.exists_omega hn
      obtain ⟨t, ht, h2⟩ := G.chkEmb.exists_rst hy hn'
      obtain ⟨s, hs, h3⟩ := G.chkEmb.exists_rst (Y := omega)
        (by rw [G.chkEmb.map_omega]; exact hz) hn'
      rw [G.chkEmb.map_succ] at h2 h3
      have h4 : rst y (G.chkEmb n) = G.chkEmb (rst t n) := by
        rw [G.chkEmb.map_rst, h2, rst_rst (subset_succ_self _)]
      have hn1 := succ_mem_omega hn'
      have h5 : opair s t ∈ i (J T₀) := by
        rw [← G.chkEmb.mem_iff, G.chkEmb.map_opair, h2, h3]
        exact hyb _ (succ_mem_omega hn)
      have h6 := h.mem_lkS_der hd hn' hs ht h5 hT₀
      have h7 : i (J s) = s := h.app_eq_self (finSeq_mem_Vs hκ hn1
        ⟨fun z hz => by
          obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hs.1 z hz)
          exact opair_mem_prod.2 ⟨ha, hκ.isLim.1.trans hb hκ.2.1⟩, hs.2⟩)
      rw [hu _ hn, hu _ (succ_mem_omega hn), h4, ← h2, ← h3, hDt (h.fin_mem hn1 ht),
        hDt (h.fin_mem hn' (ht.rst (subset_succ_self n))), ← G.chkEmb.map_opair,
        ← G.chkEmb.map_opair, G.chkEmb.mem_iff]
      have h8 : J (lkS κ T₀) = lkS (J κ) (J T₀) :=
        UT.map_eq (f := fun _ c => lkS (c 0) (c 1)) (by unfold lkS; prove_up) J ![κ, T₀]
      have h9 := i.mem_iff.2 ((emb_mem_iff J).2 h6)
      rwa [emb_opair, emb_opair, i.map_opair, i.map_opair, h7, h8] at h9
    have hm3 : ∀ n k, n ∈ (omega : G.Ext) → k ∈ (omega : G.Ext) → ∃ i, i ∈ (omega : G.Ext) ∧
        k ∈ i ∧ app m i = opair n (app u n) := fun n k hn hk => by
      obtain ⟨n, hn', rfl⟩ := G.chkEmb.exists_omega hn
      refine hm1 _ k ?_ hk
      obtain ⟨t, ht, h2⟩ := G.chkEmb.exists_rst hy hn'
      rw [G.chkEmb.map_succ] at h2
      have h4 : rst y (G.chkEmb n) = G.chkEmb (rst t n) := by
        rw [G.chkEmb.map_rst, h2, rst_rst (subset_succ_self _)]
      have h5 := h.fin_mem hn' (ht.rst (subset_succ_self n))
      rw [hu _ hn, h4, hDt h5, ← G.chkEmb.map_opair, G.chkEmb.mem_iff]
      exact hC hn' (hd _ h5).1
    obtain ⟨β', hβ'⟩ := exists_desc_of_msT hz1 hu1 hm3
    refine h.not_desc hd hχ.isOrd hD G.chkEmb hy (β := β') fun n hn => ?_
    rw [← hu n hn, ← hu _ (succ_mem_omega hn)]
    exact hβ' n hn
  · -- the projections cover the reals
    rw [← E.mem_proj_iff (H.chkEmb.isTreeOn hbr), hE1, hE1] at hxT
    obtain ⟨F, hF1, hF2⟩ := h.exists_msFun_ext K hl hω hP hR hT₀ hχ hκχ hκχ' (E.isReal_iff.2 hx) hxT
    rw [← E.mem_proj_iff (H.chkEmb.isTreeOn (isTreeOn_msT _ _ _ _))]
    refine mem_proj_msT (E.comp H.chkEmb) (F := F) (E.isReal_iff.2 hx) (fun k hk => ?_)
      (fun k hk => ?_) fun n u u' hn hL => ?_
    · obtain ⟨n, U, -, -, h2⟩ := hm2 k hk
      exact ⟨_, _, h2⟩
    · obtain ⟨k, hk', rfl⟩ := (E.comp H.chkEmb).exists_omega hk
      obtain ⟨n, U, hn, hU, h2⟩ := hm2 k hk'
      rw [← EndEmb.map_app, h2, EndEmb.map_opair]
      simp only [EndEmb.comp_apply, hE1]
      refine hF1 _ _ (K.chkEmb.mem_omega_iff.2 hn) (K.chkEmb.mem_iff.2 (i.mem_iff.2 ?_))
      rw [← emb_cms, emb_mem_iff]; exact hU
    · simp only [EndEmb.comp_apply, hE1] at hL ⊢
      exact hF2 n u u' hn hL

end StrongAt

end DerivedModel
