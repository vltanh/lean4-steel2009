module

public import DerivedModel.Section2.MartinSolovayTrees
public import DerivedModel.Section4.StrongAt
public import DerivedModel.Section4.StrongHull
public import DerivedModel.Section4.StrongIter
public import DerivedModel.Section4.StrongMS

/-!
# The complement of the image of a tree under a strong embedding

Let `J : V → W` witness that `κ` is `l`-strong (`StrongAt`), with `l` a limit ordinal, let `T` be a
tree on `ω × Z`, and let `G` be `V`-generic for a forcing notion in `V_l` such that the set
`P(P(κ))` of `V` is countable in `V[G]`. Then `J(T)` has a complement in `V[G]` for the forcing
notions of size less than `l` (`StrongAt.exists_compl`).

The proof is the one of Theorem 4.5 of J. R. Steel, *The derived model theorem*.

* `T₀` is a tree on `ω × κ` with the projection of `T` in the extensions by the forcing notions in
  `V_κ` (`exists_hullTree`). In `W` the trees `J(T₀)` and `J(T)` have the same projection in the
  extensions by the forcing notions in `V_{J(κ)}`.
* The elements `t` of `J(κ)^{<ω}` generate `κ`-complete ultrafilters `d(t)` on `V_κ`. The measures
  on `κ^{<ω}` are the `κ`-complete ultrafilters `U` on `V_κ` that concentrate on the sequences of
  some length `n`, the dimension of `U`. In `V[G]` there is a one to one enumeration `m` of the
  pairs `(n, J(U))` such that the dimension of `m(e)` is at most `e` (`StrongMS.exists_enum_dim`).
  The tree is the Martin-Solovay tree `msT` of `m`, with the ultrapowers of `W`.
* A real in the projections of both trees gives a branch `y` of `J(T₀)`. The measures `J(d(y ↾ n))`
  have different places in the enumeration, so there is a descending sequence of ordinals along a
  subsequence of their tower. By absoluteness there are such sequences in `V`, and there the tower
  is countably complete, because `y` is a thread of its images (`StrongAt.not_desc`).
* Each real of an extension of `V[G]` by a forcing notion of size less than `l` belongs to an
  extension of `W` by a forcing notion in `V_l ⊆ W`, and there the ranks of the tree give a branch
  of `msT` (`StrongMS.exists_msFun`).

Departure from the paper: all ordinals of the tree are bounded by one ordinal of `W`. The paper
bounds only the first one, and the others are free at the places `e` where `m(e)` does not have
measure one on the tree over `x`, so the printed tree is a proper class.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

open StrongMS

/-- A chain of finite sequences of increasing length has a union. -/
theorem exists_union_chain {V : Type u} [L.Structure V] [IsZF V] {a t Y : V}
    (h : ∀ k, k ∈ (omega : V) → app a k ∈ (omega : V) ∧ app a k ∈ app a (succ k) ∧
      IsFunc (app t k) (app a k) Y ∧ rst (app t (succ k)) (app a k) = app t k) :
    ∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → rst y (app a k) = app t k := by
  obtain ⟨hmono, hge⟩ := incr_of_step fun k hk => ⟨(h k hk).1, (h k hk).2.1⟩
  have h1 : ∀ k k', k' ∈ (omega : V) → k ∈ k' → rst (app t k') (app a k) = app t k :=
    fun k k' hk' hkk' => by
      refine omega_induction (P := fun k' => k ∈ k' → rst (app t k') (app a k) = app t k) (by prove_def)
        (fun h => (notMem_empty _ h).elim) (fun j hj ih h2 => ?_) hk' hkk'
      rcases mem_succ.1 h2 with h3 | rfl
      · rw [← ih h3, ← (h j hj).2.2.2, rst_rst ((isOrd_of_mem_omega (h j hj).1).1 _ (hmono _ _ hj h3))]
      · exact (h _ hj).2.2.2
  have h2 : ∀ {k}, k ∈ (omega : V) → k ∈ app a (succ k) := fun hk =>
    hge _ (succ_mem_omega hk) _ (mem_succ.2 (.inr rfl))
  let y : V := lam omega fun n => app (app t (succ n)) n
  have hy : ∀ n, n ∈ (omega : V) → app y n = app (app t (succ n)) n := fun n hn => app_lam hn
  have hyf : IsFunc y omega Y := (isFn_lam _).isFunc fun n hn => by
    rw [show app (lam omega _) n = _ from hy n hn]
    exact (h _ (succ_mem_omega hn)).2.2.1.app_mem (h2 hn)
  refine ⟨y, hyf, fun k hk => ?_⟩
  have h3 := mem_omega_subset (h k hk).1
  refine (hyf.rst h3).ext (h k hk).2.2.1 fun n hn => ?_
  have hn' := h3 n hn
  rw [hyf.app_rst h3 hn, hy n hn']
  rcases (isOrd_of_mem_omega (succ_mem_omega hn')).trichotomy (isOrd_of_mem_omega hk) with h4 | h4 | h4
  · rw [← h1 _ _ hk h4, (h k hk).2.2.1.app_rst ((isOrd_of_mem_omega (h k hk).1).1 _ (hmono _ _ hk h4))
      (h2 hn')]
  · rw [h4]
  · have hn1 := succ_mem_omega hn'
    rw [← h1 _ _ hn1 h4, (h _ hn1).2.2.1.app_rst ((isOrd_of_mem_omega (h _ hn1).1).1 _
      (hmono _ _ hn1 h4)) hn]

/-- The sequence `ν` of ultrafilters on `V_κ` is coherent. -/
def Coh {V : Type u} [L.Structure V] [IsZF V] (κ ν : V) : Prop := ∀ n n', n' ∈ (omega : V) →
  n ∈ n' → ∀ X, X ∈ app ν n → sep (Vs κ) (fun v => rst v n ∈ X) ∈ app ν n'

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
theorem mem_lkS_der (h : StrongAt κ l i J) {d T₀ s t n n' : V} (hd : IsDer κ i J d)
    (hn1 : n' ∈ (omega : V)) (hnn : n ⊆ n') (hn : n ∈ (omega : V)) (hs : IsFunc s n' omega)
    (ht : IsFunc t n' (i (J κ))) (hst : opair s t ∈ i (J T₀)) :
    opair s (opair (opair n (app d (rst t n))) (opair n' (app d t))) ∈ lkS κ T₀ := by
  have htn : IsFunc (rst t n) n (i (J κ)) := ht.rst hnn
  have h1 := hd t (h.fin_mem hn1 ht)
  have h2 := hd (rst t n) (h.fin_mem hn htn)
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
  refine (mem_lkS hs hn1).2 ⟨⟨hn, h2.1, h1.1⟩, (h1.2 _).2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩,
    hnn, fun X hX => (h1.2 _).2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩⟩
  · exact key hsV (h.fin_mem hn1 ht) hst
  · have h3 := ((h2.2 X).1 hX).2
    have h4 : J (sep (Vs κ) fun v => rst v n ∈ X) = sep (J (Vs κ)) fun v => rst v (J n) ∈ J X :=
      UT.map_eq (f := fun _ c => sep (c 0) fun v => rst v (c 1) ∈ c 2) (by prove_up) J ![Vs κ, n, X]
    obtain ⟨w, hw, h5⟩ := i.mem_map.1 (h.fin_mem hn1 ht)
    rw [h4, h5, i.mem_iff, mem_sep]
    refine ⟨hw, ?_⟩
    rw [← i.mem_iff, i.map_rst, h.app_eq_self hnV, ← h5]
    exact h3

/-- The measure that is generated by a sequence of length `n` concentrates on the sequences of
length `n`. -/
theorem dim_mem_der (h : StrongAt κ l i J) {d t n : V} (hd : IsDer κ i J d) (hn : n ∈ (omega : V))
    (ht : IsFunc t n (i (J κ))) : sep (FinSeq κ) (fun v => dom v = n) ∈ app d t := by
  have h1 := h.fin_mem hn ht
  refine ((hd t h1).2 _).2 ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := mem_FinSeq_dom ((mem_sep).1 hv).1
    exact finSeq_mem_Vs h.isInacc h2 h3
  · have h2 : J (sep (FinSeq κ) fun v => dom v = n) = sep (FinSeq (J κ)) fun v => dom v = J n :=
      UT.map_eq (f := fun _ c => sep (FinSeq (c 0)) fun v => dom v = c 1) (by prove_up) J ![κ, n]
    obtain ⟨w, -, rfl⟩ := i.mem_map.1 h1
    rw [h2, i.mem_iff, mem_sep, ← i.mem_iff, i.map_FinSeq, ← i.eq_iff, i.map_dom,
      h.app_eq_self (h.omega_mem_Vs hn), ht.dom_eq]
    exact ⟨mem_FinSeq.2 ⟨n, hn, ht⟩, rfl⟩

/-- **The towers of the branches are countably complete.** Along a subsequence of the tower of the
images of the measures that are generated by the initial segments of a function `y : ω → J(κ)` there
is no descending sequence of ordinals. -/
theorem not_desc₀ (h : StrongAt κ l i J) {d y a β : V} {χ : W} (hd : IsDer κ i J d) (hχ : IsOrd χ)
    (hy : IsFunc y omega (i (J κ))) (hβ : ∀ k, k ∈ (omega : V) → app a k ∈ app a (succ k) ∧
      opair (opair (opair (app a k) (i (J (app d (rst y (app a k))))))
        (opair (app a (succ k)) (i (J (app d (rst y (app a (succ k))))))))
          (opair (app β k) (app β (succ k))) ∈ i (rjS (J κ) χ)) : False := by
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
  have hν2 : Coh κ ν := fun n n' hn1 hnn X hX => by
    have hn := mem_omega_subset hn1 _ hnn
    rw [hν n hn] at hX
    rw [hν _ hn1]
    refine ((hd _ (hyn _ hn1)).2 _).2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩
    have h3 := (((hd _ (hyn n hn)).2 X).1 hX).2
    have h4 : J (sep (Vs κ) fun v => rst v n ∈ X) = sep (J (Vs κ)) fun v => rst v (J n) ∈ J X :=
      UT.map_eq (f := fun _ c => sep (c 0) fun v => rst v (c 1) ∈ c 2) (by prove_up) J ![Vs κ, n, X]
    obtain ⟨w, hw, h5⟩ := i.mem_map.1 (hyn _ hn1)
    rw [h4, h5, i.mem_iff, mem_sep]
    refine ⟨hw, ?_⟩
    rw [← i.mem_iff, i.map_rst, h.app_eq_self (h.omega_mem_Vs hn), ← h5,
      rst_rst ((isOrd_of_mem_omega hn1).1 _ hnn)]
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
  refine not_desc_of_cc hκ' hω' hχ (ν := J ν) (fun n hn => ?_) ((UP.coh.map_iff J ![κ, ν]).2 hν2)
    ((UP.map_iff (P := fun _ c => CC (c 0)) (by unfold CC Thr; prove_up) J ![ν]).2 hcc)
      (i.desc_iff.1 ⟨lam omega fun k => opair (app a k) (app β k), isFn_lam _, fun k hk => ?_⟩)
  · obtain ⟨m, hm, rfl, -⟩ := hJ n hn
    rw [← emb_app, ← emb_cms, emb_mem_iff]; exact hν1 m hm
  · have hk1 := succ_mem_omega hk
    obtain ⟨h1, h2⟩ := hβ k hk
    obtain ⟨c, p, hcp, h3, h4⟩ := i.opair_mem.1 h2
    obtain ⟨h5, h6⟩ := opair_mem_prod.1 ((mem_sep).1 hcp).1
    obtain ⟨c₁, c₂, h7, h8, rfl⟩ := mem_prod.1 h5
    obtain ⟨n₁, u₁, hn₁, -, rfl⟩ := mem_prod.1 h7
    obtain ⟨n₂, u₂, hn₂, -, rfl⟩ := mem_prod.1 h8
    obtain ⟨p₁, p₂, -, -, rfl⟩ := mem_prod.1 h6
    simp only [i.map_opair, opair_inj] at h3 h4
    obtain ⟨⟨h9, h10⟩, h11, h12⟩ := h3
    obtain ⟨m₁, hm₁, rfl, e₁⟩ := hJ n₁ hn₁
    obtain ⟨m₂, hm₂, rfl, e₂⟩ := hJ n₂ hn₂
    rw [e₁] at h9; rw [e₂] at h11
    rw [app_lam hk, app_lam hk1, h4.1, h4.2, h9, h11, ← e₁, ← e₂, ← i.map_opair, ← i.map_opair,
      ← i.map_opair, i.mem_iff]
    refine mem_twR.2 ⟨by rw [← i.mem_iff, e₁, e₂, ← h9, ← h11]; exact h1, ?_⟩
    rw [h9, ← hν m₁ hm₁, i.eq_iff] at h10
    rw [h11, ← hν m₂ hm₂, i.eq_iff] at h12
    rwa [← emb_app, ← emb_app, h10, h12]

/-- The function that assigns to `t ∈ J(V_κ)` the image of the measure that `t` generates. -/
theorem exists_derJ (h : StrongAt κ l i J) : ∃ d D : V, IsDer κ i J d ∧
    ∀ t, t ∈ i (J (Vs κ)) → app D t = i (J (app d t)) := by
  obtain ⟨d, hd⟩ := h.exists_der
  obtain ⟨j, hj⟩ := h.amen (cms κ (Vs κ))
  refine ⟨d, lam (i (J (Vs κ))) fun t => app j (app d t), hd, fun t ht => ?_⟩
  rw [app_lam ht, hj _ (hd t ht).1]

/-- **The towers of the branches, in outer models.** The initial segments of the branch and the
ordinals form a descending sequence of a relation of `V`, so there is such a sequence in `V`. -/
theorem not_desc (h : StrongAt κ l i J) {d D : V} {χ : W} (hd : IsDer κ i J d) (hχ : IsOrd χ)
    (hD : ∀ t, t ∈ i (J (Vs κ)) → app D t = i (J (app d t))) {U : Type u} [L.Structure U] [IsZF U]
    (e : EndEmb V U) {y a β : U} (hy : IsFunc y omega (e (i (J κ)))) (hβ : ∀ k, k ∈ (omega : U) →
      app a k ∈ (omega : U) ∧ app a k ∈ app a (succ k) ∧
        opair (opair (opair (app a k) (app (e D) (rst y (app a k))))
          (opair (app a (succ k)) (app (e D) (rst y (app a (succ k))))))
            (opair (app β k) (app β (succ k))) ∈ e (i (rjS (J κ) χ))) : False := by
  let θ : V := i (jS (Vs (J κ)) χ (cms (J κ) (Vs (J κ))))
  let P : V := prod (FinSeq (i (J κ))) θ
  -- the relation
  let r : V := sep (prod P P) fun q => dom (pfst (psnd q)) ∈ dom (pfst (pfst q)) ∧
    rst (pfst (pfst q)) (dom (pfst (psnd q))) = pfst (psnd q) ∧
      opair (opair (opair (dom (pfst (psnd q))) (app D (pfst (psnd q))))
        (opair (dom (pfst (pfst q))) (app D (pfst (pfst q)))))
          (opair (psnd (psnd q)) (psnd (pfst q))) ∈ i (rjS (J κ) χ)
  have hr : ∀ {t b t' b'}, opair (opair t' b') (opair t b) ∈ r ↔
      ((t' ∈ FinSeq (i (J κ)) ∧ b' ∈ θ) ∧ t ∈ FinSeq (i (J κ)) ∧ b ∈ θ) ∧ dom t ∈ dom t' ∧
        rst t' (dom t) = t ∧ opair (opair (opair (dom t) (app D t)) (opair (dom t') (app D t')))
          (opair b b') ∈ i (rjS (J κ) χ) := fun {t b t' b'} => by
    rw [mem_sep]; simp only [P, opair_mem_prod, pfst_opair, psnd_opair]
  have h1 : Desc (e r) := by
    refine ⟨lam omega fun k => opair (rst y (app a k)) (app β k), isFn_lam _, fun k hk => ?_⟩
    have hk1 := succ_mem_omega hk
    rw [app_lam hk, app_lam hk1]
    -- the elements of the sequence belong to `V`
    have h2 : ∀ k, k ∈ (omega : U) → ∃ n t, n ∈ (omega : V) ∧ IsFunc t n (i (J κ)) ∧ app a k = e n ∧
        rst y (app a k) = e t := fun k hk => by
      obtain ⟨n, hn, h3⟩ := e.exists_omega (hβ k hk).1
      obtain ⟨t, ht, h4⟩ := e.exists_fin_func hn (hy.rst (mem_omega_subset (e.mem_omega_iff.2 hn)))
      exact ⟨n, t, hn, ht, h3, by rw [h3, h4]⟩
    obtain ⟨n, t, hn, ht, h3, h4⟩ := h2 k hk
    obtain ⟨n', t', hn', ht', h3', h4'⟩ := h2 _ hk1
    obtain ⟨-, h5, h6⟩ := hβ k hk
    obtain ⟨c, p, hcp, h7, h8⟩ := (e.comp i).opair_mem.1 h6
    obtain ⟨p₁, p₂, hp₁, hp₂, rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 hcp).1).2
    rw [EndEmb.map_opair, opair_inj] at h8
    have h9 : rst t' n = t := by
      rw [← e.eq_iff, e.map_rst, ← h4', ← h3, ← h4,
        rst_rst ((isOrd_of_mem_omega (hβ _ hk1).1).1 _ h5)]
    rw [h4, h4', h3, h3', h8.1, h8.2] at h6
    rw [h3, h3', e.mem_iff] at h5
    rw [h4, h4', h8.1, h8.2]
    simp only [EndEmb.comp_apply, ← e.map_opair, ← e.map_app, e.mem_iff] at h6 ⊢
    refine hr.2 ⟨⟨⟨mem_FinSeq.2 ⟨_, hn', ht'⟩, i.mem_iff.2 hp₂⟩, mem_FinSeq.2 ⟨_, hn, ht⟩,
      i.mem_iff.2 hp₁⟩, ?_⟩
    rw [ht.dom_eq, ht'.dom_eq]
    exact ⟨h5, h9, h6⟩
  -- the sequence in `V`
  obtain ⟨f, -, hf⟩ := e.desc_iff.1 h1
  have hf1 : ∀ k, k ∈ (omega : V) → ∃ t b, app f k = opair t b := fun k hk => by
    obtain ⟨t, b, -, -, h2⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 (hf k hk)).1).2
    exact ⟨t, b, h2⟩
  let t : V := lam omega fun k => pfst (app f k)
  let a' : V := lam omega fun k => dom (pfst (app f k))
  let b : V := lam omega fun k => psnd (app f k)
  have hf2 : ∀ k, k ∈ (omega : V) → app f k = opair (app t k) (app b k) ∧ app a' k = dom (app t k) :=
    fun k hk => by
      obtain ⟨t₁, b₁, h2⟩ := hf1 k hk
      rw [show app t k = _ from app_lam hk, show app b k = _ from app_lam hk,
        show app a' k = _ from app_lam hk, h2, pfst_opair, psnd_opair]
      exact ⟨rfl, rfl⟩
  have hf3 := fun k (hk : k ∈ (omega : V)) => by
    have h2 := hf k hk
    rw [(hf2 k hk).1, (hf2 _ (succ_mem_omega hk)).1] at h2
    exact hr.1 h2
  obtain ⟨z, hz, hz1⟩ := exists_union_chain (a := a') (t := t) (Y := i (J κ)) fun k hk => by
    obtain ⟨⟨-, h2, -⟩, h3, h4, -⟩ := hf3 k hk
    rw [(hf2 k hk).2, (hf2 _ (succ_mem_omega hk)).2]
    exact ⟨(mem_FinSeq_dom h2).1, h3, (mem_FinSeq_dom h2).2, h4⟩
  refine h.not_desc₀ hd hχ hz (a := a') (β := b) fun k hk => ?_
  have hk1 := succ_mem_omega hk
  obtain ⟨⟨⟨h2, -⟩, h2', -⟩, h3, h4, h5⟩ := hf3 k hk
  rw [hz1 k hk, hz1 _ hk1, (hf2 k hk).2, (hf2 _ hk1).2,
    ← hD _ (h.fin_mem (mem_FinSeq_dom h2').1 (mem_FinSeq_dom h2').2),
    ← hD _ (h.fin_mem (mem_FinSeq_dom h2).1 (mem_FinSeq_dom h2).2)]
  exact ⟨h3, h5⟩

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
      ∀ n u n' u', n' ∈ (omega : K.Ext) → opair n u ≠ opair n' u' →
        opair (rst x n') (opair (opair n u) (opair n' u')) ∈ K.chkEmb (i (lkS (J κ) (J T₀))) →
          opair (opair (opair n u) (opair n' u')) (opair (app F (opair n u)) (app F (opair n' u'))) ∈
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
  refine ⟨E F, fun n u hn hu => ?_, fun n u n' u' hn' hne hL => ?_⟩
  · obtain ⟨n, hn', rfl⟩ := E.exists_omega hn
    rw [← hEc] at hu ⊢
    obtain ⟨u, hu', rfl⟩ := E.mem_map.1 hu
    rw [← E.map_opair, ← E.map_app, E.mem_iff]
    exact hF1 n u hn' hu'
  · obtain ⟨n', hn1, rfl⟩ := E.exists_omega hn'
    rw [← hEc] at hL ⊢
    obtain ⟨a, b, hab, h1, h2⟩ := E.opair_mem.1 hL
    have h3 := (K.pull i).chkEmb.subset_iff.2 (show lkS (J κ) (J T₀) ⊆ _ from
      fun z hz => ((mem_sep).1 hz).1) _ hab
    rw [EndEmb.map_prod, EndEmb.map_prod] at h3
    obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := mem_prod.1 (opair_mem_prod.1 h3).2
    rw [EndEmb.map_prod] at hc₁ hc₂
    obtain ⟨n₁, u₁, -, -, rfl⟩ := mem_prod.1 hc₁
    obtain ⟨n₂, u₂, -, -, rfl⟩ := mem_prod.1 hc₂
    simp only [E.map_opair, opair_inj, E.eq_iff] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h2
    rw [← E.map_rst, E.eq_iff] at h1
    have h4 := hF2 n₁ u₁ n' u₂ hn1 (fun h5 => hne (by rw [← E.map_opair, ← E.map_opair, h5]))
      (by rw [h1]; exact hab)
    simp only [← E.map_opair, ← E.map_app, E.mem_iff]
    exact h4

end Ext

/-- **The complement of the image of a tree** (`thm:4.5`). The proof is described at the start of
the file, with the departure from the paper. -/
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
  -- the images of the measures, with their dimensions
  obtain ⟨j, hj⟩ := h.amen (cms κ (Vs κ))
  let C : V := repl (sep (prod omega (cms κ (Vs κ))) fun p =>
    sep (FinSeq κ) (fun v => dom v = pfst p) ∈ psnd p) fun p => opair (pfst p) (app j (psnd p))
  have hC : ∀ {n t}, n ∈ (omega : V) → IsFunc t n (i (J κ)) → opair n (i (J (app d t))) ∈ C :=
    fun hn ht => by
      have hU := (hd _ (h.fin_mem hn ht)).1
      refine (mem_repl).2 ⟨_, (mem_sep).2 ⟨opair_mem_prod.2 ⟨hn, hU⟩, ?_⟩,
        by rw [pfst_opair, psnd_opair, hj _ hU]⟩
      rw [pfst_opair, psnd_opair]
      exact h.dim_mem_der hd hn ht
  have hC' : ∀ {c}, c ∈ C → ∃ n U, n ∈ (omega : V) ∧ U ∈ cms κ (Vs κ) ∧ c = opair n (i (J U)) :=
    fun hc => by
      obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hc
      obtain ⟨n, U, hn, hU, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
      exact ⟨n, U, hn, hU, by rw [pfst_opair, psnd_opair, hj _ hU]⟩
  have hcC : G.chkEmb C ≼ᶜ omega := by
    have h1 : cms κ (Vs κ) ≼ᶜ power (power κ) :=
      (leC_of_subset fun U hU => ((mem_sep).1 hU).1).trans (power_leC (power_leC hκ.Vs_leC))
    have h2 : G.chkEmb C ≼ᶜ G.chkEmb (prod omega (cms κ (Vs κ))) :=
      G.chkEmb.leC ((repl_leC _).trans (leC_of_subset fun p hp => ((mem_sep).1 hp).1))
    rw [G.chkEmb.map_prod, G.chkEmb.map_omega] at h2
    exact h2.trans ((prod_leC (.refl _) ((G.chkEmb.leC h1).trans hc)).trans (square_leC (.refl _)))
  -- the enumeration
  obtain ⟨m, hm, hm1, hm2, hm3⟩ := exists_enum_dim hcC (fun c hc => by
      obtain ⟨c, hcC, rfl⟩ := G.chkEmb.mem_map.1 hc
      obtain ⟨n, U, hn, -, rfl⟩ := hC' hcC
      rw [G.chkEmb.map_opair, pfst_opair]
      exact G.chkEmb.mem_omega_iff.2 hn) fun n hn => by
        obtain ⟨n, hnω, rfl⟩ := G.chkEmb.exists_omega hn
        refine ⟨_, G.chkEmb.mem_iff.2 (hC hnω (t := lam n fun _ => i ∅)
          ((isFn_lam _).isFunc fun k hk => ?_)), by rw [G.chkEmb.map_opair, pfst_opair]⟩
        rw [app_lam hk]; exact i.mem_iff.2 (empty_mem_lim h.isLim_J.1)
  have hm4 : ∀ k, k ∈ (omega : G.Ext) → ∃ n U, n ∈ (omega : V) ∧ U ∈ cms κ (Vs κ) ∧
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
    obtain ⟨z, hz1, hz2⟩ := (MS.exists_mem_proj_iff H.chkEmb (isTreeOn_msT _ _ _ _) hbr).1
      ⟨x, hxS, hxT⟩
    obtain ⟨hz, y, hy, hyb⟩ := mem_proj.1 hz2
    let u : G.Ext := lam omega fun n => app (G.chkEmb D) (rst y n)
    have hu : ∀ n, n ∈ (omega : G.Ext) → app u n = app (G.chkEmb D) (rst y n) :=
      fun n hn => app_lam hn
    have hDt : ∀ {t}, t ∈ i (J (Vs κ)) → app (G.chkEmb D) (G.chkEmb t) =
        G.chkEmb (i (J (app d t))) := fun ht => by rw [← G.chkEmb.map_app, hD _ ht]
    -- the initial segments of the branch belong to `V`
    have hyt : ∀ n, n ∈ (omega : V) → ∃ t, IsFunc t n (i (J κ)) ∧ G.chkEmb t = rst y (G.chkEmb n) ∧
        app u (G.chkEmb n) = G.chkEmb (i (J (app d t))) := fun n hn => by
      have hn' := G.chkEmb.mem_omega_iff.2 hn
      obtain ⟨t, ht, h2⟩ := G.chkEmb.exists_fin_func hn (hy.rst (mem_omega_subset hn'))
      exact ⟨t, ht, h2.symm, by rw [hu _ hn', h2, hDt (h.fin_mem hn ht)]⟩
    have hu1 : ∀ n n', n' ∈ (omega : G.Ext) → n ∈ n' →
        opair (rst z n') (opair (opair n (app u n)) (opair n' (app u n'))) ∈ G.chkEmb L₀ :=
      fun n n' hn' hnn => by
        obtain ⟨n', hn1, rfl⟩ := G.chkEmb.exists_omega hn'
        obtain ⟨n, hnn', rfl⟩ := G.chkEmb.mem_map.1 hnn
        have hn := mem_omega_subset hn1 _ hnn'
        have hns := (isOrd_of_mem_omega hn1).1 _ hnn'
        obtain ⟨t', ht', h2', h3'⟩ := hyt n' hn1
        obtain ⟨t, ht, h2, h3⟩ := hyt n hn
        have h4 : rst t' n = t := by
          rw [← G.chkEmb.eq_iff, G.chkEmb.map_rst, h2, h2', rst_rst (G.chkEmb.subset_iff.2 hns)]
        obtain ⟨s, hs, hs'⟩ := G.chkEmb.exists_fin_func (Y := omega) hn1
          (by rw [G.chkEmb.map_omega]; exact hz.rst (mem_omega_subset hn'))
        have h5 : opair s t' ∈ i (J T₀) := by
          rw [← G.chkEmb.mem_iff, G.chkEmb.map_opair, h2', ← hs']
          exact hyb _ hn'
        have h6 := h.mem_lkS_der hd hn1 hns hn hs ht' h5
        have h7 : i (J s) = s := h.app_eq_self (finSeq_mem_Vs hκ hn1
          ⟨fun z hz => by
            obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hs.1 z hz)
            exact opair_mem_prod.2 ⟨ha, hκ.isLim.1.trans hb hκ.2.1⟩, hs.2⟩)
        have h8 : J (lkS κ T₀) = lkS (J κ) (J T₀) :=
          UT.map_eq (f := fun _ c => lkS (c 0) (c 1)) (by unfold lkS; prove_up) J ![κ, T₀]
        have h9 := i.mem_iff.2 ((emb_mem_iff J).2 h6)
        rw [h4] at h9
        simp only [emb_opair, i.map_opair, h7, h8, h.app_eq_self (h.omega_mem_Vs hn),
          h.app_eq_self (h.omega_mem_Vs hn1)] at h9
        rw [h3, h3', hs']
        simp only [← G.chkEmb.map_opair, G.chkEmb.mem_iff]
        exact h9
    obtain ⟨a, β', hβ'⟩ := exists_desc_of_msT hz1 hu1 hm3 fun n hn => by
      obtain ⟨n, hn', rfl⟩ := G.chkEmb.exists_omega hn
      obtain ⟨t, ht, -, h3⟩ := hyt n hn'
      refine hm1 _ ?_
      rw [h3, ← G.chkEmb.map_opair, G.chkEmb.mem_iff]
      exact hC hn' ht
    refine h.not_desc hd hχ.isOrd hD G.chkEmb hy (a := a) (β := β') fun k hk => ?_
    rw [← hu _ (hβ' k hk).1, ← hu _ (hβ' _ (succ_mem_omega hk)).1]
    exact hβ' k hk
  · -- the projections cover the reals
    rw [← E.mem_proj_iff (H.chkEmb.isTreeOn hbr), hE1, hE1] at hxT
    obtain ⟨F, hF1, hF2⟩ := h.exists_msFun_ext K hl hω hP hR hT₀ hχ hκχ hκχ' (E.isReal_iff.2 hx) hxT
    rw [← E.mem_proj_iff (H.chkEmb.isTreeOn (isTreeOn_msT _ _ _ _))]
    refine mem_proj_msT (E.comp H.chkEmb) (F := F) (E.isReal_iff.2 hx) (fun k hk => ?_) hm2
      (fun k hk => ?_) fun n u n' u' hn' hne hL => ?_
    · obtain ⟨n, U, hn, -, h2⟩ := hm4 k hk
      have h3 := hm3 k hk
      rw [h2, pfst_opair] at h3
      exact ⟨_, _, h2, G.chkEmb.mem_omega_iff.2 hn, h3⟩
    · obtain ⟨k, hk', rfl⟩ := (E.comp H.chkEmb).exists_omega hk
      obtain ⟨n, U, hn, hU, h2⟩ := hm4 k hk'
      rw [← EndEmb.map_app, h2, EndEmb.map_opair]
      simp only [EndEmb.comp_apply, hE1]
      refine hF1 _ _ (K.chkEmb.mem_omega_iff.2 hn) (K.chkEmb.mem_iff.2 (i.mem_iff.2 ?_))
      rw [← emb_cms, emb_mem_iff]; exact hU
    · simp only [EndEmb.comp_apply, hE1] at hL ⊢
      exact hF2 n u n' u' hn' hne hL

end StrongAt

end DerivedModel
