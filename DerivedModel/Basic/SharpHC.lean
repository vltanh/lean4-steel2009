module

public import DerivedModel.Section5.TreeProductionReflect
public import DerivedModel.Basic.SharpTypes

/-!
# `Δ₁` relations over the hereditarily countable sets

A `Δ₁` relation between hereditarily countable sets is given by one first-order formula over the
hereditarily countable sets, in all models of ZF.

* `exists_countable_elemSub`: in a model of ZFC, a countable subset of a transitive set is contained in a
  countable elementary subset.
* `exists_isHC_witness_zfc`: in a model of ZFC, a `Σ₁` relation between hereditarily countable sets has a
  hereditarily countable witness.
* `exists_isHC_witness`: this holds for `Δ₁` relations in all models of ZF. The proof goes to a model `L[z]`,
  for a real `z` that codes the hereditarily countable sets.
* `HP.of_d1`: the formula over the hereditarily countable sets.

The argument is the one for the absoluteness theorem of A. Lévy: a countable elementary submodel, by the theorem
of Löwenheim and Skolem, and its Mostowski collapse.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {M S x t : V} {n : ℕ}

/-- A countable subset of a transitive set `M` is contained in a countable elementary subset of `M`. -/
theorem exists_countable_elemSub (hS : S ⊆ M) (h0 : ∃ x, x ∈ S) (hSω : S ≼ᶜ omega) :
    ∃ X, ElemSub X M ∧ S ⊆ X ∧ X ≼ᶜ omega := by
  obtain ⟨l, g, hl, hMl, hB⟩ := exists_isAlg_mem M
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have hMB : M ⊆ Vs l := hB.trans _ hMl
  have hX : SkClosed (Vs l) g M fun x => x ∈ Hull (Vs l) g M S :=
    isElem_iff.1 (isElem_Hull hB (fun z hz => hMB z (hS z hz)) h0)
  refine ⟨Hull (Vs l) g M S ∩ M, ⟨fun z hz => (mem_inter.1 hz).2, fun {k} φ => ?_⟩,
    fun z hz => mem_inter.2 ⟨subset_Hull z hz, hS z hz⟩, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans
      (hω₁.sizeLt_iff.1 (sizeLt_Hull hω₁.smallCard (hω₁.sizeLt_iff.2 hSω)))⟩
  induction φ with
  | falsum => exact fun _ _ => Iff.rfl
  | equal s t => exact fun _ _ => Iff.rfl
  | rel r ts => exact fun _ _ => Iff.rfl
  | imp φ ψ ih₁ ih₂ => exact fun c hc => imp_congr (ih₁ c hc) (ih₂ c hc)
  | @all n φ ih =>
    intro c hc
    have hsn : ∀ {u}, u ∈ Hull (Vs l) g M S ∩ M → ∀ i, (Fin.snoc (α := fun _ => V) c u) i ∈
        Hull (Vs l) g M S ∩ M := fun hu => Fin.lastCases (by simpa using hu) fun i => by simpa using hc i
    refine ⟨fun h u hu => ?_, fun h u hu => (ih _ (hsn hu)).2 (h u (mem_inter.1 hu).2)⟩
    by_contra hcon
    obtain ⟨e, he⟩ := hX.nonempty
    obtain ⟨v, hv, hv'⟩ := exists_tup_proj hB e n
    have hM' : SkF (Vs l) g M fun _ => M := SkF.const
    obtain ⟨u', hu', hu'M, h3⟩ :=
      hX.exists_mem hB (P := fun x u => u ∈ M ∧ ¬ RIn M φ (Fin.snoc (fun i => v i x) u))
        (SkP.and hB (SkP.mem hB (SkF.snd hB .id) hM')
          ((SkP.not hB (SkP.rIn hB φ (A := fun _ => M) (v := Fin.snoc (fun i z => v i (pfst z)) psnd)
            hM' fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using SkF.snd hB .id
          · simpa using SkF.comp hB (hv i) (SkF.fst hB .id))).congr fun z _ => not_congr
            (iff_of_eq (congrArg _ (funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)))))
              (hX.tup he c fun i => (mem_inter.1 (hc i)).1) ⟨u, hMB u hu, hu, by simpa only [hv'] using hcon⟩
    simp only [hv'] at h3
    have h4 := mem_inter.2 ⟨hu', hu'M⟩
    exact h3 ((ih _ (hsn h4)).1 (h u' h4))

/-- **Hereditarily countable witnesses.** Let `Q` be a `Δ₀` relation. If there is a set `t` such that
`Q(c, t)` holds for the sets `c_i`, which are elements of a hereditarily countable set, then there is a
hereditarily countable set `t` with this property. -/
theorem exists_isHC_witness_zfc {Q : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hQ : D0 fun A (c : Fin (n + 1) → A) => Q A (Fin.init c) (c (Fin.last n))) {c : Fin n → V} (hx : IsHC x)
    (hc : ∀ i, c i ∈ x) (h : ∃ t, Q ⟨V⟩ c t) : ∃ t, IsHC t ∧ Q ⟨V⟩ c t := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨φ, hφ, hQφ⟩ := hQ
  have hQ' : ∀ (c : Fin n → V) (t : V), Q ⟨V⟩ c t ↔ φ.Realize Empty.elim (Fin.snoc (α := fun _ => V) c t) :=
    fun c t => by simpa using hQφ ⟨V⟩ (Fin.snoc (α := fun _ => V) c t)
  obtain ⟨M, hM, hMt⟩ := exists_trans (opair x t)
  obtain ⟨hxM, htM⟩ := hMt.of_opair_mem hM
  have hxM' : tc x ⊆ M := tc_subset hMt (hMt x hxM)
  obtain ⟨X, hX, hSX, hXω⟩ := exists_countable_elemSub (M := M) (S := tc x ∪ upair t t) (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · exact hxM' z hz
      · rw [mem_upair, or_self] at hz; exact hz ▸ htM) ⟨t, mem_union.2 (.inr (by simp))⟩
    (union_leC_omega hx (singleton_leC_omega t))
  have hext := hX.isExt hMt
  have hxX : tc x ⊆ X := fun z hz => hSX z (mem_union.2 (.inl hz))
  have htX : t ∈ X := hSX t (mem_union.2 (.inr (by simp)))
  have hcX : ∀ i, c i ∈ X := fun i => hxX _ (subset_tc x _ (hc i))
  have hcc : ∀ i, col X (c i) = c i := fun i => col_eq_self (isTrans_tc x) hxX
    (isTrans_tc x _ (subset_tc x _ (hc i)))
  -- the collapse
  have hN : IsTrans (repl X (col X)) := fun y hy z hz => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hy
    obtain ⟨w', -, hw', rfl⟩ := mem_col.1 hz
    exact (mem_repl).2 ⟨w', hw', rfl⟩
  have hNω : repl X (col X) ≼ᶜ omega := (repl_leC_of_leC_ord isOrd_omega hXω (by prove_def)).trans hXω
  have htN : col X t ∈ repl X (col X) := (mem_repl).2 ⟨t, htX, rfl⟩
  have hsn : ∀ i, (Fin.snoc (α := fun _ => V) c t) i ∈ X :=
    Fin.lastCases (by simpa using htX) fun i => by simpa using hcX i
  have h1 : RIn X φ (Fin.snoc c t) := (hX.2 φ _ hsn).2 ((rIn_iff_of_delta0 hMt hφ fun i => hX.1 _ (hsn i)).2
    ((hQ' c t).1 ht))
  have h2 := (rIn_col_iff hext φ hsn).2 h1
  have h3 : (fun i => col X ((Fin.snoc (α := fun _ => V) c t) i)) = Fin.snoc (α := fun _ => V) c (col X t) :=
    funext (Fin.lastCases (by simp) fun i => by simpa using hcc i)
  rw [h3] at h2
  refine ⟨col X t, isHC_of_subset hN (hN _ htN) hNω, (hQ' c _).2 ((rIn_iff_of_delta0 hN hφ
    (Fin.lastCases (by simpa using htN) fun i => ?_)).1 h2)⟩
  simpa using ((mem_repl).2 ⟨c i, hcX i, (hcc i).symm⟩ : c i ∈ repl X (col X))

end ZFC

section ZF

variable {V W : Type u} [L.Structure V] [IsZF V] [L.Structure W] [IsZF W] {x z c c' i j : V} {n : ℕ}

/-! ### Hereditarily countable sets in `L[z]` -/

theorem nodeRel_iff_map (e : EndEmb W V) {z i j : W} : NodeRel (e z) (e i) (e j) ↔ NodeRel z i j := by
  have h1 : app (e z) (pr (e i) (e j)) = e (app z (pr i j)) := by
    rw [e.map_app, show e (pr i j) = pr (e i) (e j) from
      Sharp.s1t_map (f := fun _ c => pr (c 0) (c 1)) (Sharp.S1T.pr (.var 0) (.var 1)) e ![i, j] ]
  rw [NodeRel, h1, ← e.map_empty, e.eq_iff, NodeRel]

theorem IsCo.map (e : EndEmb W V) {z c : W} (h : IsCo z c) : IsCo (e z) (e c) := fun i hi w => by
  obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
  rw [← e.map_app, e.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hj, h1, rfl⟩ := (h i hi' w).1 hw
    exact ⟨e j, e.mem_omega_iff.2 hj, (nodeRel_iff_map e).2 h1, e.map_app _ _⟩
  · rintro ⟨j, hj, h1, rfl⟩
    obtain ⟨j, hj', rfl⟩ := e.exists_omega hj
    exact ⟨app c j, (h i hi' _).2 ⟨j, hj', (nodeRel_iff_map e).1 h1, rfl⟩, (e.map_app _ _).symm⟩

/-- The collapse of a well-founded relation is unique. -/
theorem WFR.co_unique (h : WFR z) (hc : IsCo z c) (hc' : IsCo z c') (hi : i ∈ (omega : V)) :
    app c i = app c' i := by
  by_contra hne
  obtain ⟨i, hi, hmin⟩ := h.exists_min (B := sep omega fun i => app c i ≠ app c' i)
    (fun i hi => ((mem_sep).1 hi).1) ⟨i, (mem_sep).2 ⟨hi, hne⟩⟩
  obtain ⟨hi, hne⟩ := (mem_sep).1 hi
  refine hne (SetModel.ext fun w => ?_)
  rw [hc i hi, hc' i hi]
  refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun hji => ?_
  rw [show app c j = app c' j from by_contra fun h3 => hmin j ((mem_sep).2 ⟨hj, h3⟩) hji]

/-- If a real `z` that codes a set `x` belongs to a transitive submodel, then `x` belongs to the submodel and is
hereditarily countable there. -/
theorem _root_.SetModel.EndEmb.exists_of_nodeCode (e : EndEmb W V) {z : W} (h : NodeCode (e z) x) :
    ∃ x', IsHC x' ∧ e x' = x := by
  obtain ⟨hz, hwf, c, hc, hcx⟩ := h
  have hwf' : WFR z := fun ⟨d, hd, h⟩ => hwf ⟨e d, e.mem_Rl_iff.2 hd, fun m hm => by
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    rw [← e.map_succ, ← e.map_app, ← e.map_app]
    exact (nodeRel_iff_map e).2 (h m hm')⟩
  obtain ⟨c', hc'⟩ := hwf'.exists_co
  refine ⟨app c' ∅, NodeCode.isHC ⟨e.mem_Rl_iff.1 hz, hwf', c', hc', rfl⟩, ?_⟩
  rw [e.map_app, e.map_empty, ← hcx]
  exact hwf.co_unique (hc'.map e) hc empty_mem_omega

/-- Every hereditarily countable set belongs to a model `L[z]` of ZFC, for a real `z`, and is hereditarily
countable there. -/
theorem IsHC.exists_inL (hx : IsHC x) : ∃ z : V, IsZFC (classSub (InL z)) ∧
    ∃ x' : classSub (InL z), IsHC x' ∧ InL.emb z x' = x := by
  obtain ⟨z, hz⟩ := hx.exists_nodeCode
  exact ⟨z, isZFC_inL_of_subset_prod isOrd_omega (mem_Rl.1 hz.1).1,
    (InL.emb z).exists_of_nodeCode (z := InL.base z) hz⟩

/-- **Hereditarily countable witnesses for `Δ₁` relations.** Let `P` be a `Δ₁` relation, and let `Q` be a `Δ₀`
relation such that `P(c)` says that there is a set `t` with `Q(c, t)`. If the sets `c_i` are elements of a
hereditarily countable set and `P(c)` holds, then there is a hereditarily countable `t` with `Q(c, t)`. -/
theorem exists_isHC_witness {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D1 P)
    {Q : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hQ : D0 fun A (c : Fin (n + 1) → A) => Q A (Fin.init c) (c (Fin.last n)))
    (hPQ : ∀ A c, P A c ↔ ∃ t, Q A c t) {c : Fin n → V} (hx : IsHC x) (hc : ∀ i, c i ∈ x) (h : P ⟨V⟩ c) :
    ∃ t, IsHC t ∧ Q ⟨V⟩ c t := by
  obtain ⟨z, hZ, x', hx', rfl⟩ := hx.exists_inL
  let e := InL.emb z
  let c' : Fin n → classSub (InL z) := fun i => ⟨c i, x'.property.mem (hc i)⟩
  have h1 : P ⟨classSub (InL z)⟩ c' := (hP.endEmb_iff e c').1 h
  obtain ⟨t, ht, h2⟩ := exists_isHC_witness_zfc hQ hx' (c := c') (fun i => SetModel.coe_mem_coe.1 (hc i))
    ((hPQ _ _).1 h1)
  refine ⟨e t, e.isHC ht, ?_⟩
  have h3 := ((D1.of_d0 hQ).endEmb_iff e (Fin.snoc (α := fun _ => classSub (InL z)) c' t)).2 (by simpa using h2)
  have h4 : (Fin.init fun i => e ((Fin.snoc (α := fun _ => classSub (InL z)) c' t) i)) = c :=
    funext fun i => by simp [Fin.init, c', e]
  simpa [h4] using h3

/-- Finitely many hereditarily countable sets are elements of one hereditarily countable set. -/
theorem exists_isHC_mem : ∀ {n : ℕ} (c : Fin n → HC V), ∃ x : V, IsHC x ∧ ∀ i, (c i).1 ∈ x
  | 0, _ => ⟨∅, isHC_empty, fun i => i.elim0⟩
  | n + 1, c => by
    obtain ⟨x, hx, h⟩ := exists_isHC_mem (Fin.init c)
    exact ⟨x ∪ upair (c (Fin.last n)).1 (c (Fin.last n)).1, hx.union ((c _).2.upair (c _).2),
      Fin.lastCases (mem_union.2 (.inr (by simp))) fun i => mem_union.2 (.inl (h i))⟩

end ZF

/-- **`Δ₁` relations over the hereditarily countable sets.** One formula over the hereditarily countable sets
defines a `Δ₁` relation between hereditarily countable sets, in all models of ZF. -/
theorem HP.of_d1 {k n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D1 P) :
    HP fun A (_ : Fin k → A) (c : Fin n → HC A) => P A fun i => (c i).1 := by
  obtain ⟨Q, hQ, h⟩ := hP.pos.exists_d0
  refine (HP.ex (P := fun A _ c t => Q A (fun i => (c i).1) t.1) (HP.of_d0 (k := k) hQ)).congr
    fun A E c => ⟨fun h1 => ?_, fun ⟨t, ht⟩ => (h A _).2 ⟨t.1, ht⟩⟩
  obtain ⟨x, hx, hc⟩ := exists_isHC_mem c
  obtain ⟨t, ht, h2⟩ := exists_isHC_witness hP hQ h hx hc h1
  exact ⟨⟨t, ht⟩, h2⟩

end DerivedModel
