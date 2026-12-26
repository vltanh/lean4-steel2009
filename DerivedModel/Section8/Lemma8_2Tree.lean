module

public import DerivedModel.Section8.Lemma8_8

/-!
# The tree of systems for Lemma 8.2

This file supports Lemma 8.2 of J. R. Steel, *The derived model theorem*. Let `Y` be a set of
measures on `κ^{<ω}` of size less than `Θ`, and suppose that a local function `E` gives, for each
system `μ ∈ H^1_Y`, a system for the complement of a set `P_μ` of reals (`StgF`). The paper searches
for a real `x`, a system `μ` and a sequence of ordinals that descends in the ultrapowers by the
measures `E(μ)_{x ↾ m}`. Such a sequence exists if and only if `x ∈ P_μ`.

* `exists_tree_of_closed`: a closed relation between the reals and the sequences of elements of a
  set `Z`, with an injection of `Z` into the ordinals, is the set of the branches of a tree on the
  ordinals.
* `witM κ Y β E l x`: the sequences that code a system `μ` and a descending sequence along `x`.
  `closed_witM`: they form a closed set, jointly with `x`.
* `StgF.exists_tree`: the tree `T`. It is ordinal definable if `Y` is, and
  `p[T] = {x : ∃ μ ∈ H^1_Y, x ∈ P_μ}`. If `x` is ordinal definable and `x ∈ p[T]`, then the leftmost
  branch over `x` gives an ordinal definable system `μ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Trees from closed relations -/

section Closed

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Z δ r G p : V}

/-- The tree of the initial segments of the pairs in `G`, with the values of `r` in the second
coordinate. -/
noncomputable def segTr (r G : V) : V := repl (prod G omega) fun q =>
  opair (rst (pfst (pfst q)) (psnd q)) (lam (psnd q) fun i => app r (app (psnd (pfst q)) i))

@[defn] protected theorem DT.segTr {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => segTr (f c) (g c) := by unfold DerivedModel.segTr; prove_def

@[defnu] protected theorem UT.segTr {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) :
    UT fun A c => segTr (f A c) (g A c) := by unfold DerivedModel.segTr; prove_up

theorem opair_mem_segTr {s t : V} (hG : ∀ w, w ∈ G → ∃ x c, x ∈ Rl V ∧ IsFunc c omega Z ∧
    w = opair x c) :
    opair s t ∈ segTr r G ↔ ∃ x c m, opair x c ∈ G ∧ m ∈ (omega : V) ∧ s = rst x m ∧
      t = lam m fun i => app r (app c i) := by
  rw [segTr, mem_repl]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨w, m, hw, hm, rfl⟩ := mem_prod.1 hq
    obtain ⟨x, c, -, -, rfl⟩ := hG w hw
    simp only [pfst_opair, psnd_opair] at h
    exact ⟨x, c, m, hw, hm, opair_inj.1 h⟩
  · rintro ⟨x, c, m, hw, hm, rfl, rfl⟩
    exact ⟨opair (opair x c) m, opair_mem_prod.2 ⟨hw, hm⟩, by simp only [pfst_opair, psnd_opair]⟩

/-- **A closed relation is the set of the branches of a tree.** Let `G` be a closed set of pairs of
a real and a sequence of elements of `Z`, and let `r` be an injection of `Z` into the ordinal
`δ`. -/
theorem exists_tree_of_closed (hr : IsInj r Z δ)
    (hG : ∀ w, w ∈ G → ∃ x c, x ∈ Rl V ∧ IsFunc c omega Z ∧ w = opair x c)
    (hcl : ∀ x c, x ∈ Rl V → IsFunc c omega Z → (∀ m, m ∈ (omega : V) → ∃ x' c', opair x' c' ∈ G ∧
      rst x' m = rst x m ∧ ∀ i, i ∈ m → app c' i = app c i) → opair x c ∈ G) (hro : IsOD p r)
        (hGo : IsOD p G) :
    ∃ T, IsTreeOn T δ ∧ IsOD p T ∧ ∀ x, x ∈ Rl V → (x ∈ proj T δ ↔ ∃ c, opair x c ∈ G) := by
  have hG' : ∀ {x c}, opair x c ∈ G → x ∈ Rl V ∧ IsFunc c omega Z := fun {x c} h => by
    obtain ⟨x', c', h1, h2, h3⟩ := hG _ h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    exact ⟨h1, h2⟩
  have hl : ∀ {c m : V}, IsFunc c omega Z → m ∈ (omega : V) →
    IsFunc (lam m fun i => app r (app c i)) m δ :=
    fun hc hm => isFunc_lam fun i hi => hr.1.app_mem (hc.app_mem (mem_omega_subset hm i hi))
  refine ⟨segTr r G, ⟨fun z hz => ?_, fun s t m hst hm => ?_⟩,
    .op₂ (F := fun _ r G => segTr r G) (by prove_up) hro hGo, fun x hx => ?_⟩
  · rw [segTr, mem_repl] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨w, m, hw, hm, rfl⟩ := mem_prod.1 hq
    obtain ⟨x, c, hx, hc, rfl⟩ := hG w hw
    simp only [pfst_opair, psnd_opair]
    exact ⟨m, hm, _, _, (mem_Rl.1 hx).rst (mem_omega_subset hm), hl hc hm, rfl⟩
  · obtain ⟨x, c, k, hw, hk, rfl, rfl⟩ := (opair_mem_segTr hG).1 hst
    obtain ⟨hx, hc⟩ := hG' hw
    have hx' := mem_Rl.1 hx
    refine (opair_mem_segTr hG).2 ?_
    rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hk) with h | h
    · have h1 : m ⊆ k := (isOrd_of_mem_omega hk).1 m h
      refine ⟨x, c, m, hw, hm, rst_rst h1, ((hl hc hk).rst h1).ext (hl hc hm) fun i hi => ?_⟩
      rw [(hl hc hk).app_rst h1 hi, app_lam (h1 i hi), app_lam hi]
    · refine ⟨x, c, k, hw, hk, ?_, ?_⟩
      · exact rst_eq_self_of_subset (hx'.rst_mem_FinSeq hk) (by
          rwa [(hx'.rst (mem_omega_subset hk)).dom_eq])
      · refine rst_eq_self_of_subset (D := δ) (mem_FinSeq.2 ⟨k, hk, hl hc hk⟩) ?_
        rwa [(hl hc hk).dom_eq]
  · have hx' := mem_Rl.1 hx
    have hd : ∀ {x m : V}, x ∈ Rl V → m ∈ (omega : V) → dom (rst x m) = m := fun hx hm =>
      ((mem_Rl.1 hx).rst (mem_omega_subset hm)).dom_eq
    rw [mem_proj, and_iff_right hx']
    constructor
    · rintro ⟨y, hy, h1⟩
      -- the initial segments of the branch come from pairs in `G`
      have h2 : ∀ m, m ∈ (omega : V) → ∃ x' c', opair x' c' ∈ G ∧ rst x' m = rst x m ∧
          ∀ i, i ∈ m → app y i = app r (app c' i) := fun m hm => by
        obtain ⟨x', c', k, hw, hk, h3, h4⟩ := (opair_mem_segTr hG).1 (h1 m hm)
        obtain rfl : m = k := by rw [← hd hx hm, h3, hd (hG' hw).1 hk]
        refine ⟨x', c', hw, h3.symm, fun i hi => ?_⟩
        rw [← hy.app_rst (mem_omega_subset hm) hi, h4, app_lam hi]
      have h3 : ∀ i, i ∈ (omega : V) → ∃ z, z ∈ Z ∧ app r z = app y i ∧
          SetModel.sUnion (sep Z fun z => app r z = app y i) = z := fun i hi => by
        obtain ⟨x', c', hw, -, h4⟩ := h2 _ (succ_mem_omega hi)
        have hz := (hG' hw).2.app_mem hi
        have h5 := h4 i (mem_succ.2 (.inr rfl))
        refine ⟨app c' i, hz, h5.symm, SetModel.ext fun w => ?_⟩
        rw [mem_sUnion]
        constructor
        · rintro ⟨z, hz', hw'⟩
          obtain ⟨hz', h6⟩ := (mem_sep).1 hz'
          rwa [← hr.2 _ _ hz' hz (h6.trans h5)]
        · exact fun hw' => ⟨_, (mem_sep).2 ⟨hz, h5.symm⟩, hw'⟩
      have hc : IsFunc (lam omega fun i => SetModel.sUnion (sep Z fun z =>
        app r z = app y i)) omega Z :=
        isFunc_lam fun i hi => by obtain ⟨z, hz, -, h4⟩ := h3 i hi; rwa [h4]
      refine ⟨_, hcl x _ hx hc fun m hm => ?_⟩
      obtain ⟨x', c', hw, h4, h5⟩ := h2 m hm
      refine ⟨x', c', hw, h4, fun i hi => ?_⟩
      have hi' := mem_omega_subset hm i hi
      obtain ⟨z, hz, h6, h7⟩ := h3 i hi'
      rw [app_lam hi', h7]
      exact hr.2 _ _ ((hG' hw).2.app_mem hi') hz ((h5 i hi).symm.trans h6.symm)
    · rintro ⟨c, hw⟩
      have hc := (hG' hw).2
      have h1 : IsFunc (lam omega fun i => app r (app c i)) omega δ :=
        isFunc_lam fun i hi => hr.1.app_mem (hc.app_mem hi)
      refine ⟨_, h1, fun m hm => (opair_mem_segTr hG).2 ⟨x, c, m, hw, hm, rfl, ?_⟩⟩
      refine (h1.rst (mem_omega_subset hm)).ext (hl hc hm) fun i hi => ?_
      rw [h1.app_rst (mem_omega_subset hm) hi, app_lam (mem_omega_subset hm i hi), app_lam hi]

end Closed

/-! ### Codes of systems and descending sequences -/

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {κ Y β E l x c μ a t i : V}

/-- The finite sequence of numbers with the code `i`, and `∅` if there is none. -/
noncomputable def nodeC (i : V) : V := SetModel.sUnion (sep (FinSeq omega) fun u => cod u = i)

/-- The sequence of numbers that a sequence of `1`-tuples of numbers gives. -/
noncomputable def unTup (t : V) : V := lam (dom t) fun i => app (app t i) ∅

/-- The function on the nodes that the first components of the values of `c` give. -/
noncomputable def sysC (c : V) : V :=
  lam (FinSeq (funcs (num 1) omega)) fun t => pfst (app c (cod (unTup t)))

/-- The sequence of the pairs of the value of `μ` at the node with the code `i` and the value of `a`
at `i`. -/
noncomputable def codC (μ a : V) : V := lam omega fun i => opair (app μ (dcS (nodeC i))) (app a i)

/-- The sequences `c` that code a system `μ` in `H^1_Y` and a sequence of ordinals that descends
along `x` in the ultrapowers by the measures of `E(μ)`. -/
noncomputable def witM (κ Y β E l x : V) : V :=
  sep (funcs omega (prod (meas₁ κ) (jS (FinSeq β) l (Ults (FinSeq β))))) fun c =>
    sysC c ∈ HSys (num 1) κ Y ∧ ∀ m, m ∈ (omega : V) → psnd (app c (succ m)) ∈
      jj (FinSeq β) l (app (app E (sysC c)) (rst x m)) (app (app E (sysC c)) (rst x (succ m))) m
        (psnd (app c m))

@[defn] protected theorem DT.nodeC {f : (Fin n → V) → V} (hf : DT f) : DT fun c => nodeC (f c) := by
  unfold DerivedModel.nodeC; prove_def

@[defn] protected theorem DT.unTup {f : (Fin n → V) → V} (hf : DT f) : DT fun c => unTup (f c) := by
  unfold DerivedModel.unTup; prove_def

@[defn] protected theorem DT.sysC {f : (Fin n → V) → V} (hf : DT f) : DT fun c => sysC (f c) := by
  unfold DerivedModel.sysC; prove_def

@[defn] protected theorem DT.codC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => codC (f c) (g c) := by unfold DerivedModel.codC; prove_def

@[defn] protected theorem DT.witM {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => witM (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
      unfold DerivedModel.witM; prove_def

@[defnu] protected theorem UT.unTup {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => unTup (f A c) := by unfold DerivedModel.unTup; prove_up

@[defnu] protected theorem UT.sysC {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => sysC (f A c) := by unfold DerivedModel.sysC; prove_up

@[defnu] protected theorem UT.witM {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => witM (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.witM; prove_up

theorem nodeC_cod {s : V} (hs : s ∈ FinSeq (omega : V)) : nodeC (cod s) = s :=
    SetModel.ext fun z => by
  rw [nodeC, mem_sUnion]
  constructor
  · rintro ⟨v, hv, hz⟩
    obtain ⟨hv, h1⟩ := (mem_sep).1 hv
    exact cod_inj hv hs h1 ▸ hz
  · exact fun hz => ⟨s, (mem_sep).2 ⟨hs, rfl⟩, hz⟩

theorem nodeC_mem (i : V) : nodeC i ∈ FinSeq (omega : V) := by
  by_cases h : ∃ s, s ∈ FinSeq (omega : V) ∧ cod s = i
  · obtain ⟨s, hs, rfl⟩ := h
    rwa [nodeC_cod hs]
  · rw [show nodeC i = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨v, hv, -⟩ := mem_sUnion.1 hz
      exact h ⟨v, (mem_sep).1 hv⟩]
    exact empty_mem_FinSeq _

theorem unTup_mem (ht : t ∈ FinSeq (funcs (num 1) (omega : V))) : unTup t ∈ FinSeq (omega : V) := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom ht
  refine mem_FinSeq.2 ⟨dom t, hd, isFunc_lam fun i hi => ?_⟩
  exact (mem_funcs.1 (hf.app_mem hi)).app_mem (mem_succ.2 (.inr rfl))

theorem dcS_unTup (ht : t ∈ FinSeq (funcs (num 1) (omega : V))) : dcS (unTup t) = t := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom ht
  have h1 : dom (unTup t) = dom t := (isFn_lam _).dom_eq
  refine IsFn.ext (h1 ▸ isFn_dcS (unTup t)) hf.isFn fun i hi => ?_
  have h2 := mem_funcs.1 (hf.app_mem hi)
  rw [app_dcS (h1.symm ▸ hi)]
  refine IsFn.ext (isFn_lam _) h2.isFn fun j hj => ?_
  obtain rfl : j = ∅ := (mem_succ.1 hj).resolve_left (notMem_empty j)
  rw [app_lam hj, unTup, app_lam hi]

theorem app_sysC (ht : t ∈ FinSeq (funcs (num 1) (omega : V))) :
    app (sysC c) t = pfst (app c (cod (unTup t))) := app_lam ht

theorem sysC_codC (hμ : IsFunc μ (FinSeq (funcs (num 1) omega)) Y) : sysC (codC μ a) = μ :=
  IsFn.ext (isFn_lam _) hμ.isFn fun t ht => by
    have h1 := unTup_mem ht
    rw [app_sysC ht, codC, app_lam (cod_mem h1), pfst_opair, nodeC_cod h1, dcS_unTup ht]

theorem mem_witM : c ∈ witM κ Y β E l x ↔
    IsFunc c omega (prod (meas₁ κ) (jS (FinSeq β) l (Ults (FinSeq β)))) ∧
      sysC c ∈ HSys (num 1) κ Y ∧
    ∀ m, m ∈ (omega : V) → psnd (app c (succ m)) ∈
      jj (FinSeq β) l (app (app E (sysC c)) (rst x m)) (app (app E (sysC c)) (rst x (succ m))) m
        (psnd (app c m)) := by rw [witM, mem_sep, mem_funcs]

/-- Finitely many numbers have a bound. -/
theorem exists_bound_fins {d : V} (hd : d ∈ fins (omega : V)) : ∃ N, N ∈ (omega : V) ∧ d ⊆ N := by
  refine fins_induction (P := fun d => ∃ N, N ∈ (omega : V) ∧ d ⊆ N)
    ⟨∅, empty_mem_omega, fun z hz => hz⟩ (fun d i _ hi ⟨N, hN, h⟩ => ?_) hd
  refine ⟨N ∪ succ i, isOrd_omega.union_mem hN (succ_mem_omega hi), fun z hz => ?_⟩
  rcases mem_union.1 hz with hz | hz
  · exact mem_union.2 (.inl (h z hz))
  · rw [mem_upair, or_self] at hz
    exact mem_union.2 (.inr (hz ▸ mem_succ.2 (.inr rfl)))

/-- **The pairs of a real and an element of `witM` form a closed set.** The set `H^1_Y` is closed,
and each value of `E(μ)` depends on finitely many values of `μ`. -/
theorem closed_witM (hl : IsLocal (HSys (num 1) κ Y) (FinSeq (funcs (num 1) omega))
    (FinSeq omega) E)
    (hx : x ∈ Rl V) (hc : IsFunc c omega (prod (meas₁ κ) (jS (FinSeq β) l (Ults (FinSeq β)))))
    (h : ∀ m, m ∈ (omega : V) → ∃ x' c', c' ∈ witM κ Y β E l x' ∧ rst x' m = rst x m ∧
      ∀ i, i ∈ m → app c' i = app c i) : c ∈ witM κ Y β E l x := by
  have hcm : ∀ {t}, t ∈ FinSeq (funcs (num 1) (omega : V)) →
    cod (unTup t) ∈ (omega : V) := fun ht =>
    cod_mem (unTup_mem ht)
  -- for finitely many nodes some system has the values of `sysC c`, with other data as above
  have key : ∀ d m, d ∈ fins (FinSeq (funcs (num 1) (omega : V))) → m ∈ (omega : V) → ∃ x' c' k,
      c' ∈ witM κ Y β E l x' ∧ k ∈ (omega : V) ∧ m ∈ k ∧ rst x' k = rst x k ∧
        (∀ i, i ∈ k → app c' i = app c i) ∧
        ∀ t, t ∈ d → app (sysC c') t = app (sysC c) t := fun d m hd hm => by
    obtain ⟨N, hN, h1⟩ := exists_bound_fins (repl_mem_fins (F := fun t => cod (unTup t))
      hd fun t ht =>
      hcm (fins_subset hd t ht))
    have hk := isOrd_omega.union_mem hN (succ_mem_omega hm)
    obtain ⟨x', c', h2, h3, h4⟩ := h _ hk
    refine ⟨x', c', _, h2, hk, mem_union.2 (.inr (mem_succ.2 (.inr rfl))), h3, h4, fun t ht => ?_⟩
    have ht' := fins_subset hd t ht
    rw [app_sysC ht', app_sysC ht', h4 _ (mem_union.2 (.inl (h1 _ (mem_repl_of_mem ht))))]
  have hf : IsFunc (sysC c) (FinSeq (funcs (num 1) omega)) (meas₁ κ) := isFunc_lam fun t ht => by
    obtain ⟨U, α, hU, -, h1⟩ := mem_prod.1 (hc.app_mem (hcm ht))
    rwa [h1, pfst_opair]
  have hs : sysC c ∈ HSys (num 1) κ Y := by
    by_contra h2
    obtain ⟨d, hd, h3⟩ := (isClosed_HSys (num 1) κ Y).2.2 _ (mem_sdiff.2 ⟨mem_funcs.2 hf, h2⟩)
    obtain ⟨x', c', k, h4, -, -, -, -, h5⟩ := key d ∅ hd empty_mem_omega
    have h6 := (mem_witM.1 h4).2.1
    have h7 := mem_funcs.1 (HSys_subset _ h6)
    have hd' := fins_subset hd
    refine (mem_sdiff.1 (h3 _ (HSys_subset _ h6) ((h7.rst hd').ext (hf.rst hd') fun t ht => ?_))).2
      h6
    rw [h7.app_rst hd' ht, hf.app_rst hd' ht, h5 t ht]
  refine mem_witM.2 ⟨hc, hs, fun m hm => ?_⟩
  have hsm := succ_mem_omega hm
  obtain ⟨d, hd, h1⟩ := hl _ ((mem_Rl.1 hx).rst_mem_FinSeq hm)
  obtain ⟨d', hd', h2⟩ := hl _ ((mem_Rl.1 hx).rst_mem_FinSeq hsm)
  obtain ⟨x', c', k, h4, hk, hmk, h5, h6, h7⟩ := key _ _ (union_mem_fins hd hd') hsm
  obtain ⟨-, h8, h9⟩ := mem_witM.1 h4
  have h10 := h9 m hm
  have hr : ∀ {j}, j ∈ k → rst x' j = rst x j := fun {j} hj => by
    have h11 := (isOrd_of_mem_omega hk).1 j hj
    rw [← rst_rst h11, h5, rst_rst h11]
  have hmk' : m ∈ k := (isOrd_of_mem_omega hk).trans (mem_succ.2 (.inr rfl)) hmk
  rwa [hr hmk', hr hmk, h1 _ _ h8 hs fun u hu => h7 u (mem_union.2 (.inl hu)),
    h2 _ _ h8 hs fun u hu => h7 u (mem_union.2 (.inr hu)), h6 m hmk', h6 _ hmk] at h10

end Codes

/-! ### The tree of a stage -/

section Tree

variable {V : Type u} [L.Structure V] [IsZF V] {p κ θ Y : V} {P : V → V → Prop}

/-- **The tree of the paper.** Let `Y` be a set of measures on `κ^{<ω}` of size less than `Θ` that
is ordinal definable from `p`, and let a stage give systems for the complements of the sets
`{x : P μ x}`, `μ ∈ H^1_Y`. There is a tree `T` on the ordinals that is ordinal definable from `p`
and projects to `{x : ∃ μ ∈ H^1_Y, P μ x}`. If this set contains a real `x` that is ordinal
definable from `p`, then `P μ x` holds for a system `μ ∈ H^1_Y` that is ordinal definable from
`p`. -/
theorem StgF.exists_tree (hAD : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hY : IsOD p Y)
    (hP : StgF p κ Y θ fun μ x => ¬ P μ x) :
    ∃ δ T, IsOrd δ ∧ IsTreeOn T δ ∧ IsOD p T ∧
      (∀ x, x ∈ Rl V → (x ∈ proj T δ ↔ ∃ μ, μ ∈ HSys (num 1) κ Y ∧ P μ x)) ∧
      ∀ x, x ∈ Rl V → IsOD p x → (∃ μ, μ ∈ HSys (num 1) κ Y ∧ P μ x) →
        ∃ μ, μ ∈ HSys (num 1) κ Y ∧ P μ x ∧ IsOD p μ := by
  obtain ⟨β, E, ⟨hβ, hω⟩, hE, h1, hl, hOD⟩ := hP
  obtain ⟨hlθ, hβl, hpc⟩ := hAD.lPC_spec hθ hβ
  have hκO := hθ.isOrd.mem hκ
  have hβO := hθ.isOrd.mem hβ
  have hlO := hθ.isOrd.mem hlθ
  have hF := hAD.isImR_funcs_FinSeq hθ hβ hlθ ⟨β, hβl⟩
  have hul : ∀ {U}, U ∈ Ults (FinSeq β) → IsUlp (FinSeq β) (lPC β) U := fun hU =>
    hAD.isUlp (mem_Ults.1 hU) hlO (hF.dcon hdc)
  have hU : ∀ {μ x m}, μ ∈ HSys (num 1) κ Y → x ∈ Rl V → m ∈ (omega : V) →
      app (app E μ) (rst x m) ∈ Ults (FinSeq β) := fun hμ hx hm =>
    mem_Ults.2 ((h1 _ hμ).1.ult _ ((h1 _ hμ).2.1 ▸ (mem_Rl.1 hx).rst_mem_FinSeq hm)).1
  have hco : ∀ {μ x}, μ ∈ HSys (num 1) κ Y → x ∈ Rl V →
      IsCohSeq β (lam omega fun m => app (app E μ) (rst x m)) := fun hμ hx =>
    (h1 _ hμ).1.isCohSeq (mem_Rl.1 hx) fun m hm => (h1 _ hμ).2.1 ▸ (mem_Rl.1 hx).rst_mem_FinSeq hm
  have hcc : ∀ {μ x}, μ ∈ HSys (num 1) κ Y → x ∈ Rl V →
      (P μ x ↔ ¬ CC (lam omega fun m => app (app E μ) (rst x m))) := fun hμ hx => by
    have h2 := (h1 _ hμ).2.2 _ hx
    rw [mem_SS, and_iff_right hx, (h1 _ hμ).2.1,
      and_iff_right fun m hm => (mem_Rl.1 hx).rst_mem_FinSeq hm] at h2
    rw [h2, not_not]
  -- the codes
  have hJ : IsOrd (jS (FinSeq β) (lPC β) (Ults (FinSeq β))) := isOrd_jS fun U hU => hul hU
  have hw1 : ∀ {x c}, x ∈ Rl V → c ∈ witM κ Y β E (lPC β) x → P (sysC c) x := fun {x c} hx hc => by
    obtain ⟨-, h2, h3⟩ := mem_witM.1 hc
    refine (hcc h2 hx).2 fun h4 => ?_
    refine (hco h2 hx).not_descending (l := lPC β) (a := lam omega fun m => psnd (app c m))
      (fun m hm => ?_)
      ((isImR_omega.prod hF).dcon hdc) h4 fun m hm => ?_
    · rw [app_lam hm]; exact hul (hU h2 hx hm)
    · rw [app_lam hm, app_lam hm, app_lam (succ_mem_omega hm), app_lam (succ_mem_omega hm)]
      exact h3 m hm
  have hw2 : ∀ {x μ}, x ∈ Rl V → μ ∈ HSys (num 1) κ Y → P μ x → ∃ c, c ∈ witM κ Y β E (lPC β) x :=
      fun {x μ} hx hμ h2 => by
    obtain ⟨a, ha, h3⟩ := (hco hμ hx).exists_descending (l := lPC β)
      (fun m hm => by rw [app_lam hm]; exact hul (hU hμ hx hm)) hβO hω hpc.2.2.1 hβl
        ((hcc hμ hx).1 h2)
    have hμ' := mem_HSys.1 hμ
    have h4 : sysC (codC μ a) = μ := sysC_codC hμ'.1
    refine ⟨codC μ a, mem_witM.2 ⟨isFunc_lam fun i hi => opair_mem_prod.2 ⟨?_, ?_⟩, by
      rwa [h4], fun m hm => ?_⟩⟩
    · exact hμ'.2.func.app_mem (dcS_spec _ (nodeC_mem i)).1
    · refine mem_jS.2 ⟨_, hU hμ hx hi, ?_⟩
      have := (h3 i hi).1
      rwa [app_lam hi] at this
    · obtain ⟨-, h5⟩ := h3 m hm
      rw [app_lam hm, app_lam (succ_mem_omega hm)] at h5
      rwa [h4, codC, app_lam hm, app_lam (succ_mem_omega hm), psnd_opair, psnd_opair]
  -- the injection into the ordinals
  let J := jS (FinSeq β) (lPC β) (Ults (FinSeq β))
  have hΛ : IsOrd (θ ∪ J) := hθ.isOrd.union hJ
  have hr : IsInj (lam (prod (meas₁ κ) J) fun q => app (seqIso (θ ∪ J))
      (snoc (snoc ∅ (measIx κ (pfst q))) (psnd q))) (prod (meas₁ κ) J) (seqOrd (θ ∪ J)) := by
    have h2 : ∀ {μ α}, μ ∈ meas₁ κ → α ∈ J → measIx κ μ ∈ θ ∪ J ∧ α ∈ θ ∪ J := fun hμ hα =>
      ⟨mem_union.2 (.inl (AD.measIx_mem_theta hAD hdc hθ hκ hμ)), mem_union.2 (.inr hα)⟩
    have h3 : ∀ {μ α}, μ ∈ meas₁ κ → α ∈ J →
        snoc (snoc ∅ (measIx κ μ)) α ∈ FinSeq (θ ∪ J) := fun hμ hα =>
      snoc_mem_FinSeq (snoc_mem_FinSeq (empty_mem_FinSeq _) (h2 hμ hα).1) (h2 hμ hα).2
    refine ⟨isFunc_lam fun q hq => ?_, fun q q' hq hq' h4 => ?_⟩
    · obtain ⟨μ, α, hμ, hα, rfl⟩ := mem_prod.1 hq
      rw [pfst_opair, psnd_opair]
      exact (isFunc_seqIso hΛ).app_mem (h3 hμ hα)
    · rw [app_lam hq, app_lam hq'] at h4
      obtain ⟨μ, α, hμ, hα, rfl⟩ := mem_prod.1 hq
      obtain ⟨ν, γ, hν, hγ, rfl⟩ := mem_prod.1 hq'
      rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair] at h4
      obtain ⟨h5, h6⟩ := snoc_inj (snoc_mem_FinSeq (empty_mem_FinSeq _) (h2 hμ hα).1)
        (snoc_mem_FinSeq (empty_mem_FinSeq _) (h2 hν hγ).1) (h2 hμ hα).2 (h2 hν hγ).2
        (seqIso_inj hΛ (h3 hμ hα) (h3 hν hγ) h4)
      obtain ⟨-, h7⟩ := snoc_inj (empty_mem_FinSeq _) (empty_mem_FinSeq _) (h2 hμ hα).1
        (h2 hν hγ).1 h5
      rw [h6, AD.measIx_inj hAD hdc hθ hκ hμ hν h7]
  -- definability
  have hoβ : IsOD p β := .ord hβO
  have hoκ : IsOD p κ := .ord hκO
  have hoE : IsOD p E := hOD hY
  let G := sep (prod (Rl V) (funcs omega (prod (meas₁ κ) J))) fun w =>
    psnd w ∈ witM κ Y β E (lPC β) (pfst w)
  have hG : ∀ x c, opair x c ∈ G ↔ x ∈ Rl V ∧ c ∈ witM κ Y β E (lPC β) x := fun x c => by
    rw [show G = sep _ _ from rfl, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_assoc]
    exact and_congr_right fun _ => and_iff_right_of_imp fun h => mem_funcs.2 (mem_witM.1 h).1
  have hGo : IsOD p G := IsOD.of_UT (f := fun A c =>
    sep (prod (Rl A) (funcs omega (prod (meas₁ (c 0))
      (jS (FinSeq (c 2)) (lPC (c 2)) (Ults (FinSeq (c 2))))))) fun w =>
        psnd w ∈ witM (c 0) (c 1) (c 2) (c 3) (lPC (c 2)) (pfst w)) (by prove_up) (c :=
          ![κ, Y, β, E]) fun i => by
    fin_cases i <;> [exact hoκ; exact hY; exact hoβ; exact hoE]
  have hGc : ∀ x c, x ∈ Rl V → IsFunc c omega (prod (meas₁ κ) J) → (∀ m, m ∈ (omega : V) →
      ∃ x' c', opair x' c' ∈ G ∧ rst x' m = rst x m ∧ ∀ i, i ∈ m → app c' i = app c i) →
        opair x c ∈ G :=
      fun x c hx hc h => (hG x c).2 ⟨hx, closed_witM hl hx hc fun m hm => by
    obtain ⟨x', c', h2, h3⟩ := h m hm
    exact ⟨x', c', ((hG x' c').1 h2).2, h3⟩⟩
  obtain ⟨T, hT, hTo, hT1⟩ := exists_tree_of_closed (p := p) hr (G := G) (fun w hw => by
    obtain ⟨hw, -⟩ := (mem_sep).1 hw
    obtain ⟨x, c, hx, hc, rfl⟩ := mem_prod.1 hw
    exact ⟨x, c, hx, mem_funcs.1 hc, rfl⟩) hGc (IsOD.of_UT (f := fun A c =>
      lam (prod (meas₁ (c 0)) (jS (FinSeq (c 1)) (lPC (c 1)) (Ults (FinSeq (c 1))))) fun q =>
        app (seqIso (c 2 ∪ jS (FinSeq (c 1)) (lPC (c 1)) (Ults (FinSeq (c 1)))))
          (snoc (snoc ∅ (measIx (c 0) (pfst q))) (psnd q))) (by prove_up) (c :=
            ![κ, β, θ]) fun i => by
    fin_cases i <;> [exact hoκ; exact hoβ; exact .ord hθ.isOrd]) hGo
  refine ⟨_, T, isOrd_seqOrd hΛ, hT, hTo, fun x hx => (hT1 x hx).trans ⟨fun ⟨c, hc⟩ => ?_,
    fun ⟨μ, hμ, h2⟩ => ?_⟩,
    fun x hx hxo ⟨μ, hμ, h2⟩ => ?_⟩
  · have hc := ((hG x c).1 hc).2
    exact ⟨_, (mem_witM.1 hc).2.1, hw1 hx hc⟩
  · obtain ⟨c, hc⟩ := hw2 hx hμ h2
    exact ⟨c, (hG x c).2 ⟨hx, hc⟩⟩
  · -- the leftmost branch over `x`
    have h3 : ∀ c, IsFunc c omega (prod (meas₁ κ) J) → (∀ m, m ∈ (omega : V) →
        ∃ c', c' ∈ witM κ Y β E (lPC β) x ∧ rst c' m = rst c m) → c ∈ witM κ Y β E (lPC β) x :=
          fun c hc h =>
      closed_witM hl hx hc fun m hm => by
        obtain ⟨c', h3, h4⟩ := h m hm
        refine ⟨x, c', h3, rfl, fun i hi => ?_⟩
        have hm' := mem_omega_subset hm
        rw [← (mem_witM.1 h3).1.app_rst hm' hi, h4, hc.app_rst hm' hi]
    obtain ⟨c, hc, hco'⟩ := exists_isOD_of_closed (P := p) (C := witM κ Y β E (lPC β) x)
      (A := prod (meas₁ κ) J) (fun q hq => by
        obtain ⟨μ, α, hμ, hα, rfl⟩ := mem_prod.1 hq
        exact .opair (AD.isOD_meas₁ hAD hdc hθ hκ hμ p) (.ord (hJ.mem hα)))
          (IsOD.of_UT (f := fun _ c =>
        witM (c 0) (c 1) (c 2) (c 3) (lPC (c 2)) (c 4)) (by prove_up) (c :=
          ![κ, Y, β, E, x]) fun i => by
          fin_cases i <;> [exact hoκ; exact hY; exact hoβ; exact hoE; exact hxo])
      (fun c hc => (mem_witM.1 hc).1) h3 (hw2 hx hμ h2)
    exact ⟨sysC c, (mem_witM.1 hc).2.1, hw1 hx hc, .op₁ (F := fun _ c => sysC c) (by prove_up) hco'⟩

end Tree

end DerivedModel
