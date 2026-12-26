module

public import DerivedModel.Section2.MartinSolovaySmall

/-!
# Shoenfield trees

A `Σ¹₂` set of reals is given by a set `R` of triples `(s, (t, u))` of finite sequences of the same
length, `s` and `t` of natural numbers and `u` of elements of a countable set `Z`:

  `sig12 Z R = {x ∈ ω^ω : ∃ y ∈ ω^ω, ∀ z ∈ Z^ω, ∃ n, (x ↾ n, (y ↾ n, z ↾ n)) ∉ R}`.

So `x` is in the set if for some `y` the tree `R_{x,y}` of the finite sequences `v` with
`(x ↾ i, (y ↾ i, v ↾ i)) ∈ R` for all `i ≤ dom v` has no infinite branch. The set `R` can be a set of
the ground model `V`; the `Σ¹₂` set that it defines in an extension `V[G]` is
`sig12 (G.chkEmb Z) (G.chkEmb R)`.

* `shT c Z R κ`: the Shoenfield tree on `ω × (ω × κ)`, for an injection `c` of `Z^{<ω}` in `ω`. It
  searches for `x`, for `y` and for a function `ρ : ω → κ` such that `v ↦ ρ(c(v))` is strictly
  decreasing on `R_{x,y}`.
* `mem_shT_proj`: the projection of `shT c Z R κ` is `sig12 Z R`, if the ordinal `κ` is uncountable.
* `EndEmb.map_shT`: the tree is the same in all outer models.
* `exists_shoenfieldTree`: for an uncountable cardinal `κ` there is a tree in `V` on `ω × (ω × κ)`
  whose projection is the `Σ¹₂` set of `R`, in `V` and in every extension by a poset of size less than
  `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The `Σ¹₂` set of reals that is given by the set `R` of triples of finite sequences. -/
noncomputable def sig12 (Z R : V) : V := sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧
  ∀ z, IsFunc z omega Z → ∃ n, n ∈ (omega : V) ∧ opair (rst x n) (opair (rst y n) (rst z n)) ∉ R

/-- The sequence of the first components of the values of `t`. -/
noncomputable def shF (t : V) : V := lam (dom t) fun j => pfst (app t j)

@[defn] protected theorem _root_.SetModel.DT.shF {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => shF (f c) := by
  unfold DerivedModel.shF; prove_def

/-- The condition of the Shoenfield tree at the pair `(s, t)` of sequences of length `k`: the second
components of `t` are ordinals that decrease along the part of the tree `R_{s, shF t}` with codes
below `k`. -/
def shC (c Z R k s t : V) : Prop := ∀ v, v ∈ FinSeq Z → ∀ m, m ∈ (omega : V) → dom v = succ m →
  succ m ⊆ k → app c v ∈ k → app c (rst v m) ∈ k →
    (∀ i, i ∈ succ (succ m) → opair (rst s i) (opair (rst (shF t) i) (rst v i)) ∈ R) →
      psnd (app t (app c v)) ∈ psnd (app t (app c (rst v m)))

@[defn] protected theorem _root_.SetModel.DP.shC {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => shC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold DerivedModel.shC; prove_def

/-- The Shoenfield tree on `ω × (ω × κ)`. -/
noncomputable def shT (c Z R κ : V) : V := iniTree (prod omega κ) fun k => shC c Z R (succ k)

theorem mem_sig12 {Z R x : V} : x ∈ sig12 Z R ↔ x ∈ Rl V ∧ ∃ y, y ∈ Rl V ∧
    ∀ z, IsFunc z omega Z → ∃ n, n ∈ (omega : V) ∧
      opair (rst x n) (opair (rst y n) (rst z n)) ∉ R := mem_sep

theorem isTreeOn_shT (c Z R κ : V) : IsTreeOn (shT c Z R κ) (prod omega κ) :=
  isTreeOn_iniTree (by prove_def)

theorem isTr_shT (c Z R κ : V) : IsTr omega (prod omega κ) (shT c Z R κ) := by
  obtain ⟨h1, h2⟩ := isTreeOn_shT c Z R κ
  exact ⟨h1, h2⟩

variable {κ t y k i : V}

theorem isFunc_shF (ht : IsFunc t k (prod omega κ)) : IsFunc (shF t) k omega := by
  rw [shF, ht.dom_eq]
  refine (isFn_lam _).isFunc fun j hj => ?_
  rw [app_lam hj]
  obtain ⟨a, b, ha, -, e⟩ := mem_prod.1 (ht.app_mem hj)
  rw [e, pfst_opair]; exact ha

theorem app_shF (ht : IsFunc t k (prod omega κ)) (hi : i ∈ k) :
    app (shF t) i = pfst (app t i) := by
  rw [shF, app_lam (by rwa [ht.dom_eq])]

theorem rst_shF_rst (hy : IsFunc y omega (prod omega κ)) (hk : k ∈ (omega : V)) (hi : i ⊆ k) :
    rst (shF (rst y k)) i = rst (shF y) i := by
  have hk' := mem_omega_subset hk
  have h1 := hy.rst hk'
  refine ((isFunc_shF h1).rst hi).ext ((isFunc_shF hy).rst fun j hj => hk' _ (hi j hj)) fun j hj => ?_
  rw [(isFunc_shF h1).app_rst hi hj, (isFunc_shF hy).app_rst (fun j hj => hk' _ (hi j hj)) hj,
    app_shF h1 (hi j hj), app_shF hy (hk' _ (hi j hj)), hy.app_rst hk' (hi j hj)]

end Defs

/-! ### The projection -/

section Projection

variable {V : Type u} [L.Structure V] [IsZFC V] {c Z R κ x : V}

/-- A real in the projection of the Shoenfield tree belongs to the `Σ¹₂` set. -/
theorem mem_sig12_of_shT (hc : IsInj c (FinSeq Z) omega)
    (hx : x ∈ projM (shT c Z R κ) omega (prod omega κ)) : x ∈ sig12 Z R := by
  rw [projM_omega] at hx
  have hxf := (mem_proj.1 hx).1
  obtain ⟨y, hy, h⟩ := exists_of_mem_proj_iniTree (by prove_def) hx
  refine mem_sig12.2 ⟨mem_Rl.2 hxf, shF y, mem_Rl.2 (isFunc_shF hy), fun z hz => ?_⟩
  by_contra hcon
  push Not at hcon
  have hzr : ∀ n, n ∈ (omega : V) → rst z n ∈ FinSeq Z := fun n hn =>
    mem_FinSeq.2 ⟨n, hn, hz.rst (mem_omega_subset hn)⟩
  have hcz : ∀ n, n ∈ (omega : V) → app c (rst z n) ∈ (omega : V) := fun n hn => hc.1.app_mem (hzr n hn)
  refine not_descending (c := lam omega fun j => psnd (app y j))
    (f := lam omega fun n => app c (rst z n)) fun n hn => ?_
  have hn' := succ_mem_omega hn
  rw [app_lam hn', app_lam hn, app_lam (hcz _ hn'), app_lam (hcz _ hn)]
  obtain ⟨M, hM, hM1, hM2⟩ := exists_omega_max (hn') (hcz _ hn')
  obtain ⟨N, hN, hN1, hN2⟩ := exists_omega_max hM (hcz _ hn)
  have hNs := mem_omega_subset (succ_mem_omega hN)
  have hNt : N ⊆ succ N := fun _ hj => mem_succ.2 (.inl hj)
  have hr : rst (rst z (succ n)) n = rst z n := rst_rst fun _ hj => mem_succ.2 (.inl hj)
  have h1 := h N hN (rst z (succ n)) (hzr _ hn') n hn (hz.rst (mem_omega_subset hn')).dom_eq
    (fun j hj => hNt _ (hN1 _ (hM1 _ hj))) (hNt _ (hN1 _ hM2)) (by rw [hr]; exact hNt _ hN2)
    fun i hi => by
      have hi' : i ⊆ succ n := by
        rcases mem_succ.1 hi with hi | rfl
        · exact (isOrd_of_mem_omega hn').1 _ hi
        · exact fun _ h => h
      have hiN : i ⊆ succ N := fun j hj => hNt _ (hN1 _ (hM1 _ (hi' _ hj)))
      rw [rst_shF_rst hy (succ_mem_omega hN) hiN, rst_rst hiN, rst_rst hi']
      exact hcon i (mem_omega_subset (succ_mem_omega hn') i hi)
  rwa [hr, hy.app_rst hNs (hNt _ (hN1 _ hM2)), hy.app_rst hNs (hNt _ hN2)] at h1

/-- A real of the `Σ¹₂` set is in the projection of the Shoenfield tree, if `κ` is an uncountable
ordinal: the ranks in a well-founded tree on a countable set are countable ordinals. -/
theorem mem_shT_of_sig12 (hc : IsInj c (FinSeq Z) omega) (hκ : IsOrd κ)
    (hκω : ¬ κ ≼ᶜ omega) (hx : x ∈ sig12 Z R) :
    x ∈ projM (shT c Z R κ) omega (prod omega κ) := by
  obtain ⟨hxR, y, hy, h⟩ := mem_sig12.1 hx
  have hxf := mem_Rl.1 hxR
  have hyf := mem_Rl.1 hy
  -- the rank function
  obtain ⟨r, hr, hr1⟩ := exists_rank_lt (S := FinSeq Z) (θ := κ)
    (R := fun v u => dom v = succ (dom u) ∧ rst v (dom u) = u ∧
      ∀ i, i ∈ succ (dom v) → opair (rst x i) (opair (rst y i) (rst v i)) ∈ R)
    (fun B hB hne => exists_min_of_no_desc (S := FinSeq Z)
      (R := fun v u => dom v = succ (dom u) ∧ rst v (dom u) = u ∧
        ∀ i, i ∈ succ (dom v) → opair (rst x i) (opair (rst y i) (rst v i)) ∈ R) (by
        rintro ⟨F, hF, hF1⟩
        obtain ⟨z, hz, h1, h2⟩ := exists_glue (c := F) (Y := Z) fun i hi =>
          ⟨(mem_FinSeq_dom (hF.app_mem hi)).1, (mem_FinSeq_dom (hF.app_mem hi)).2,
            (hF1 i hi).1, (hF1 i hi).2.1.symm⟩
        obtain ⟨n, hn, h3⟩ := h z hz
        have hn' := succ_mem_omega hn
        have h4 : n ∈ succ (dom (app F (succ n))) := by
          have h5 := h2 _ hn' n (mem_succ.2 (.inr rfl))
          exact mem_succ.2 (.inl h5)
        have h5 := (hF1 n hn).2.2 n h4
        have h6 : n ⊆ dom (app F (succ n)) := fun j hj => h2 _ hn' j (mem_succ.2 (.inl hj))
        rw [h1 _ hn', rst_rst h6] at h5
        exact h3 h5) (by prove_def) hB hne) hκ (fun h => hκω (h.trans ⟨c, hc⟩))
  have h1 : ∀ v, v ∈ FinSeq Z → sUnion (sep (FinSeq Z) fun v' => app c v' = app c v) = v :=
    fun v hv => SetModel.ext fun p => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨v', hv', hp⟩
        obtain ⟨h1, h2⟩ := (mem_sep).1 hv'
        rwa [← hc.2 _ _ h1 hv h2]
      · exact fun hp => ⟨v, (mem_sep).2 ⟨hv, rfl⟩, hp⟩
  have h0 : ∀ j, app r (sUnion (sep (FinSeq Z) fun v => app c v = j)) ∈ κ := fun j => by
    refine hr.app_mem ?_
    by_cases hj : ∃ v, v ∈ FinSeq Z ∧ app c v = j
    · obtain ⟨v, hv, rfl⟩ := hj
      rwa [h1 v hv]
    · rw [show sUnion (sep (FinSeq Z) fun v => app c v = j) = ∅ from eq_empty_iff.2 fun p hp => by
        obtain ⟨v, hv, -⟩ := mem_sUnion.1 hp
        exact hj ⟨v, (mem_sep).1 hv⟩]
      exact empty_mem_FinSeq Z
  -- the branch
  let b : V := lam omega fun j =>
    opair (app y j) (app r (sUnion (sep (FinSeq Z) fun v => app c v = j)))
  have hb1 : ∀ j, j ∈ (omega : V) →
      app b j = opair (app y j) (app r (sUnion (sep (FinSeq Z) fun v => app c v = j))) :=
    fun j hj => app_lam hj
  have hb : IsFunc b omega (prod omega κ) := (isFn_lam _).isFunc fun j hj => by
    rw [hb1 j hj]; exact opair_mem_prod.2 ⟨hyf.app_mem hj, h0 j⟩
  have hby : shF b = y := (isFunc_shF hb).ext hyf fun j hj => by
    rw [app_shF hb hj, hb1 j hj, pfst_opair]
  rw [projM_omega]
  refine EndEmb.mem_proj_iniTree (EndEmb.id V) (by prove_def) hxf hb fun k s t hk _ _ hs ht => ?_
  simp only [EndEmb.id_apply] at hs ht
  subst hs ht
  intro v hv m hm hdv hmk hcv hcm hR
  have hk' := succ_mem_omega hk
  have hks := mem_omega_subset hk'
  have hvm : rst v m ∈ FinSeq Z ∧ dom (rst v m) = m :=
    rst_mem_FinSeq_of_subset hv hm (by rw [hdv]; exact fun _ hj => mem_succ.2 (.inl hj))
  rw [hb.app_rst hks hcv, hb.app_rst hks hcm, hb1 _ (hks _ hcv), hb1 _ (hks _ hcm), psnd_opair,
    psnd_opair, h1 v hv, h1 _ hvm.1]
  refine hr1 (rst v m) v hvm.1 hv ⟨by rw [hvm.2, hdv], by rw [hvm.2], fun i hi => ?_⟩
  rw [hdv] at hi
  have him : i ⊆ succ m := by
    rcases mem_succ.1 hi with hi | rfl
    · exact (isOrd_of_mem_omega (succ_mem_omega hm)).1 _ hi
    · exact fun _ h => h
  have hik : i ⊆ succ k := fun j hj => hmk _ (him _ hj)
  have h2 := hR i hi
  rwa [rst_rst hik, rst_shF_rst hb hk' hik, hby] at h2

/-- **The projection of the Shoenfield tree** is the `Σ¹₂` set, for an uncountable ordinal `κ`. -/
theorem projM_shT (hc : IsInj c (FinSeq Z) omega) (hκ : IsOrd κ) (hκω : ¬ κ ≼ᶜ omega) :
    projM (shT c Z R κ) omega (prod omega κ) = sig12 Z R :=
  SetModel.ext fun _ => ⟨mem_sig12_of_shT hc, mem_shT_of_sig12 hc hκ hκω⟩

end Projection

/-! ### Outer models -/

section Outer

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U) {c Z R κ k s t : W}

theorem _root_.SetModel.EndEmb.map_shF (t : W) : e (shF t) = shF (e t) := by
  rw [shF, shF, ← e.map_dom]
  exact e.map_lam fun w _ => by simp

theorem _root_.SetModel.EndEmb.shC_iff :
    shC (e c) (e Z) (e R) (e k) (e s) (e t) ↔ shC c Z R k s t := by
  have h1 : ∀ v m : W, (∀ i, i ∈ succ (succ (e m)) →
      opair (rst (e s) i) (opair (rst (shF (e t)) i) (rst (e v) i)) ∈ e R) ↔
      ∀ i, i ∈ succ (succ m) → opair (rst s i) (opair (rst (shF t) i) (rst v i)) ∈ R := fun v m => by
    rw [← e.map_succ, ← e.map_succ, e.forall_mem]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rw [← e.map_shF, ← e.map_rst, ← e.map_rst, ← e.map_rst, ← e.map_opair, ← e.map_opair, e.mem_iff]
  unfold shC
  rw [← e.map_FinSeq, e.forall_mem]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [← e.map_omega, e.forall_mem]
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  rw [h1, ← e.map_dom, ← e.map_succ, e.eq_iff, e.subset_iff, ← e.map_rst, ← e.map_app, ← e.map_app,
    e.mem_iff, e.mem_iff, ← e.map_app, ← e.map_app, ← e.map_psnd, ← e.map_psnd, e.mem_iff]

/-- The Shoenfield tree is the same in all outer models. -/
theorem _root_.SetModel.EndEmb.map_shT (c Z R κ : W) :
    e (shT c Z R κ) = shT (e c) (e Z) (e R) (e κ) := by
  refine e.eq_of fun u => ?_
  unfold shT
  rw [mem_iniTree (by prove_def)]
  constructor
  · rintro ⟨n, hn, s, t, hs, ht, rfl, h⟩
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    rw [← e.map_omega] at hs
    obtain ⟨s, hs', rfl⟩ := e.exists_fin_func hn' hs
    rw [← e.map_omega, ← e.map_prod] at ht
    obtain ⟨t, ht', rfl⟩ := e.exists_fin_func hn' ht
    refine ⟨opair s t, (mem_iniTree (by prove_def)).2 ⟨n, hn', s, t, hs', ht', rfl, fun k hk => ?_⟩,
      (e.map_opair s t).symm⟩
    have h1 := h (e k) (e.mem_iff.2 hk)
    rwa [← e.map_succ, ← e.map_rst, ← e.map_rst, e.shC_iff] at h1
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨n, hn, s, t, hs, ht, rfl, h⟩ := (mem_iniTree (by prove_def)).1 hw
    refine ⟨e n, e.mem_omega_iff.2 hn, e s, e t, by rw [← e.map_omega, e.isFunc_iff]; exact hs,
      by rw [← e.map_omega, ← e.map_prod, e.isFunc_iff]; exact ht, e.map_opair s t, ?_⟩
    rw [e.forall_mem]
    intro k hk
    rw [← e.map_succ, ← e.map_rst, ← e.map_rst, e.shC_iff]
    exact h k hk

end Outer

/-! ### Extensions by small posets -/

section Generic

variable {V : Type u} [L.Structure V] [IsZFC V] {Z κ : V}

/-- **Shoenfield trees.** Let `κ` be an uncountable cardinal and `Z` a countable set. For every set `R`
of triples of finite sequences there is a tree `T` on `ω × (ω × κ)` whose projection is the `Σ¹₂` set
of `R`, in `V` and in every generic extension of `V` by a poset of size less than `κ`. -/
theorem exists_shoenfieldTree (hκ : IsCard κ) (hω : omega ∈ κ) (hZ : Z ≼ᶜ omega) (R : V) :
    ∃ T, IsTr omega (prod omega κ) T ∧ projM T omega (prod omega κ) = sig12 Z R ∧
      ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ → ∀ G : Generic ℙ,
        projM (G.chkEmb T) omega (G.chkEmb (prod omega κ)) = sig12 (G.chkEmb Z) (G.chkEmb R) := by
  obtain ⟨c, hc⟩ := FinSeq_countable hZ
  have hκω : ¬ κ ≼ᶜ omega := hκ.2 _ hω
  refine ⟨shT c Z R κ, isTr_shT c Z R κ, projM_shT hc hκ.1 hκω, fun ℙ hP G => ?_⟩
  rw [G.chkEmb.map_shT, G.chkEmb.map_prod, G.chkEmb.map_omega]
  refine projM_shT ?_ (G.chkEmb.isOrd_iff.2 hκ.1) ?_
  · rw [← G.chkEmb.map_FinSeq, ← G.chkEmb.map_omega, G.chkEmb.isInj_iff]; exact hc
  · have h := MS.not_leC_chk G hκ hP hκ.1 (Subset.refl κ) hκω
    rwa [G.chkEmb.map_omega] at h

end Generic

end DerivedModel
