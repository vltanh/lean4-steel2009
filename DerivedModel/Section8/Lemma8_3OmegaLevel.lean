module

public import DerivedModel.Section8.Lemma8_3Wadge

/-!
# The level `L_ω(X)`, and the levels over a set of reals

This file supports Lemmas 8.2 and 8.3 of J. R. Steel, *The derived model theorem*, which use that
the level `L_β(A, ℝ)` depends only on the Wadge rank of the set `A` of reals.

* `Lv_eq_of_wLe`: if `A` and `B` are Wadge equivalent sets of reals and `β ≥ ω`, then
  `L_β(A, ℝ) = L_β(B, ℝ)`.
* `PDef_mem_Lv_omega`: if `ω ∈ L_ω(X)`, then `L_ω(X)` is closed under the operation that sends `M`
  to the set of the definable subsets of `(M, ∈)`. The codes of the formulas are not elements of one
  level `L_n(X)`, so the definable subsets are described by finite constructions of definable
  relations (`CstW`).
* `Sat_mem_PDef`: the set of the finite sequences that satisfy a coded formula in `M` is definable
  in every transitive set that contains `M`, `ω` and the set of the finite sequences.
* `mem_Lv_omega_of_d0`: separation in `L_ω(X)` for bounded formulas.
* `exists_code_cmpF`, `Cx`: substitution of variables in coded formulas, and relations given by
  coded formulas.

For `β < ω` the level can depend on `A` itself.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Substitution in coded formulas -/

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {M N c f i m n s t x y : V}

/-- The sequence of length `n` with the terms `t (f i)`. -/
noncomputable def cmpF (n t f : V) : V := lam n fun i => app t (app f i)

@[defn] protected theorem _root_.SetModel.DT.cmpF {k : ℕ} {f g h : (Fin k → V) → V}
    (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => cmpF (f c) (g c) (h c) := by unfold cmpF; prove_def

theorem isFunc_cmpF (hf : IsFunc f n m) (ht : IsFunc t m N) : IsFunc (cmpF n t f) n N :=
  isFunc_lam fun _ hi => ht.app_mem (hf.app_mem hi)

theorem app_cmpF (hi : i ∈ n) : app (cmpF n t f) i = app t (app f i) := app_lam hi

theorem app_eq_empty_of_not_mem_dom (ht : IsFn t m) (hi : i ∉ m) : app t i = ∅ :=
  app_eq_empty_of_notMem (by rwa [ht.dom_eq])

/-- Appending a term to `t` and to `f`. -/
theorem cmpF_snoc (hf : IsFunc f n m) (ht : IsFunc t m N) (hx : x ∈ N) :
    cmpF (succ n) (snoc t x) (snoc f m) = snoc (cmpF n t f) x := by
  have hf' : IsFunc f n (succ m) := hf.isFn.isFunc fun i hi => mem_succ.2 (.inl (hf.app_mem hi))
  have hm : m ∈ succ m := mem_succ.2 (.inr rfl)
  have h1 := isFunc_cmpF hf ht
  refine (isFn_lam _).ext (isFunc_snoc h1 hx).isFn fun i hi => ?_
  rw [app_lam hi]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem hf' hm hi, app_snoc_of_mem ht hx (hf.app_mem hi), app_snoc_of_mem h1 hx hi,
      app_cmpF hi]
  · rw [app_snoc_last hf' hm, app_snoc_last ht hx, app_snoc_last h1 hx]

/-- **Substitution of variables in a coded formula.** The variable `i` is replaced by the variable
`f i`. -/
theorem exists_code_cmpF (N : V) (c : V) : c ∈ Vs (omega : V) → ∀ n, n ∈ (omega : V) →
    ∀ m, m ∈ (omega : V) →
    ∀ f, IsFunc f n m → ∃ c', c' ∈ Vs (omega : V) ∧
      ∀ t, IsFunc t m N → (t ∈ Sat N c' ↔ cmpF n t f ∈ Sat N c) := by
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∀ n, n ∈ (omega : V) →
    ∀ m, m ∈ (omega : V) →
    ∀ f, IsFunc f n m → ∃ c', c' ∈ Vs (omega : V) ∧
      ∀ t, IsFunc t m N → (t ∈ Sat N c' ↔ cmpF n t f ∈ Sat N c)) (fun c ih hc n hn m hm f hf => ?_)
        c (by prove_def)
  have hV := isTrans_Vs (V := V) isOrd_omega
  have ih' := fun a ha => ih a ha (tc_subset hV (hV _ hc) a ha)
  have hS : ∀ {t}, IsFunc t m N → t ∈ FinSeq N ∧ cmpF n t f ∈ FinSeq N := fun ht =>
    ⟨mem_FinSeq.2 ⟨m, hm, ht⟩, mem_FinSeq.2 ⟨n, hn, isFunc_cmpF hf ht⟩⟩
  have hp := fun {a b : V} => opair_mem_Vs (V := V) isLim_omega (x := a) (y := b)
  have hnum : ∀ k : ℕ, (num k : V) ∈ Vs omega := fun k => ord_mem_Vs isLim_omega (num_mem_omega k)
  -- the new index of a variable
  have hidx : ∀ i, ∃ i', i' ∈ Vs (omega : V) ∧ ∀ t, IsFunc t m N →
    app (cmpF n t f) i = app t i' := fun i => by
    by_cases hi : i ∈ n
    · exact ⟨app f i, ord_mem_Vs isLim_omega (mem_omega_subset hm _ (hf.app_mem hi)), fun t _ =>
        app_cmpF hi⟩
    · refine ⟨m, ord_mem_Vs isLim_omega hm, fun t ht => ?_⟩
      rw [app_eq_empty_of_not_mem_dom (isFunc_cmpF hf ht).isFn hi,
        app_eq_empty_of_not_mem_dom ht.isFn (mem_irrefl m)]
  by_cases hsh : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i j, c = opair (succ ∅) (opair i j)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a
  · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨i', hi, h1⟩ := hidx i
      obtain ⟨j', hj, h2⟩ := hidx j
      refine ⟨_, hp (hnum 0) (hp hi hj), fun t ht => ?_⟩
      rw [mem_Sat_eq (hS ht).2, h1 t ht, h2 t ht]
      exact mem_Sat_eq (hS ht).1
    · obtain ⟨i', hi, h1⟩ := hidx i
      obtain ⟨j', hj, h2⟩ := hidx j
      refine ⟨_, hp (hnum 1) (hp hi hj), fun t ht => ?_⟩
      rw [mem_Sat_mem (hS ht).2, h1 t ht, h2 t ht]
      exact mem_Sat_mem (hS ht).1
    · obtain ⟨a', ha, h1⟩ := ih' a mem_tc_opair_left n hn m hm f hf
      obtain ⟨b', hb, h2⟩ := ih' b mem_tc_opair_right n hn m hm f hf
      refine ⟨_, hp (hnum 2) (hp ha hb), fun t ht => ?_⟩
      rw [mem_Sat_imp (hS ht).2, ← h1 t ht, ← h2 t ht]
      exact mem_Sat_imp (hS ht).1
    · have hf' : IsFunc f n (succ m) := hf.isFn.isFunc fun i hi => mem_succ.2 (.inl (hf.app_mem hi))
      obtain ⟨a', ha, h1⟩ := ih' a mem_tc_opair _ (succ_mem_omega hn) _
        (succ_mem_omega hm) (snoc f m)
        (isFunc_snoc hf' (mem_succ.2 (.inr rfl)))
      refine ⟨_, hp (hnum 3) ha, fun t ht => ?_⟩
      rw [mem_Sat_all (hS ht).2]
      refine (mem_Sat_all (hS ht).1).trans (forall₂_congr fun x hx => ?_)
      rw [h1 _ (isFunc_snoc ht hx), cmpF_snoc hf ht hx]
  · refine ⟨∅, hnum 0, fun t ht => iff_of_false (not_mem_Sat_empty (hS ht).1) fun h =>
      hsh (shape_of_mem_Sat h)⟩

/-- Adding an element to a definable subset. -/
theorem insert_mem_PDef {y z : V} (hy : y ∈ PDef N) (hz : z ∈ N) : y ∪ upair z z ∈ PDef N := by
  obtain ⟨hyN, c, hc, p, hp, h⟩ := mem_PDef.1 hy
  obtain ⟨k, hk, hp⟩ := mem_FinSeq.1 hp
  have hk1 := succ_mem_omega hk
  have hk2 := succ_mem_omega hk1
  have h1 : IsFunc (lam k fun i => i) k (succ (succ k)) :=
    isFunc_lam fun i hi => mem_succ.2 (.inl (mem_succ.2 (.inl hi)))
  have h2 : succ k ∈ succ (succ k) := mem_succ.2 (.inr rfl)
  obtain ⟨c', hc', h3⟩ := exists_code_cmpF N c hc _ hk1 _ hk2 _ (isFunc_snoc h1 h2)
  have hpz := isFunc_snoc hp hz
  have h4 : ∀ {x}, x ∈ N → cmpF (succ k) (snoc (snoc p z) x) (snoc (lam k fun i => i) (succ k)) =
    snoc p x := by
    intro x hx
    refine (isFn_lam _).ext (isFunc_snoc hp hx).isFn fun i hi => ?_
    rw [app_lam hi]
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc_of_mem h1 h2 hi, app_lam hi, app_snoc_of_mem hpz hx (mem_succ.2 (.inl hi)),
        app_snoc_of_mem hp hz hi, app_snoc_of_mem hp hx hi]
    · rw [app_snoc_last h1 h2, app_snoc_last hpz hx, app_snoc_last hp hx]
  have hV := fun {a b : V} => opair_mem_Vs (V := V) isLim_omega (x := a) (y := b)
  have hnum : ∀ k : ℕ, (num k : V) ∈ Vs omega := fun k => ord_mem_Vs isLim_omega (num_mem_omega k)
  have ho : ∀ {k}, k ∈ (omega : V) → k ∈ Vs (omega : V) := fun h => ord_mem_Vs isLim_omega h
  refine mem_PDef.2 ⟨fun x hx => ?_, opair (succ (succ ∅))
    (opair (opair (succ (succ ∅)) (opair c' ∅))
    (opair ∅ (opair (succ k) k))), hV (hnum 2) (hV (hV (hnum 2) (hV hc' (hnum 0)))
      (hV (hnum 0) (hV (ho hk1) (ho hk)))),
    snoc p z, mem_FinSeq.2 ⟨_, hk1, hpz⟩, fun x hx => ?_⟩
  · rcases mem_union.1 hx with hx | hx
    · exact hyN x hx
    · rcases mem_upair.1 hx with rfl | rfl <;> exact hz
  · have hs := isFunc_snoc hpz hx
    have hs' := mem_FinSeq.2 ⟨_, hk2, hs⟩
    rw [mem_Sat_imp hs', mem_Sat_imp hs', mem_Sat_eq hs', h3 _ hs, h4 hx, ← h x hx,
      app_snoc_last hpz hx,
      app_snoc_of_mem hpz hx (mem_succ.2 (.inr rfl)), app_snoc_last hp hz, mem_union,
        mem_upair, or_self]
    have h5 := not_mem_Sat_empty hs'
    tauto

end Codes

/-! ### Relations given by coded formulas -/

theorem append_snoc_right {α : Type u} {k j : ℕ} (c : Fin k → α) (w : Fin j → α) (y : α) :
    Fin.append c (Fin.snoc w y : Fin (j + 1) → α) = (Fin.snoc (Fin.append c w) y : Fin
      (k + j + 1) → α) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change Fin.append c (Fin.snoc w y : Fin (j + 1) → α) (Fin.natAdd k (Fin.last j)) =
      (Fin.snoc (Fin.append c w) y : Fin (k + j + 1) → α) (Fin.last (k + j))
    rw [Fin.append_right, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc (n := k + j)]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact Fin.append_left c (Fin.snoc w y : Fin (j + 1) → α) i
    · rw [Fin.append_right, show (Fin.natAdd k i).castSucc = Fin.natAdd k i.castSucc from rfl,
        Fin.append_right,
        Fin.snoc_castSucc]

section Rel

variable {V : Type u} [L.Structure V] [IsZF V] {k n m : ℕ} {M N : V} {a : Fin k → V}

/-- The relation `P` on `N` is defined in `(N, ∈)` by a coded formula with the parameters `a`. -/
def Cx (N : V) (a : Fin k → V) (P : (Fin n → V) → Prop) : Prop :=
  ∃ c, c ∈ Vs (omega : V) ∧ ∀ u : Fin n → V, (∀ i, u i ∈ N) → (P u ↔ sq (Fin.append a u) ∈ Sat N c)

namespace Cx

variable {P Q : (Fin n → V) → Prop}

theorem congr (h : Cx N a P) (h' : ∀ u, (∀ i, u i ∈ N) → (Q u ↔ P u)) : Cx N a Q :=
  let ⟨c, hc, h⟩ := h; ⟨c, hc, fun u hu => (h' u hu).trans (h u hu)⟩

omit [IsZF V] in
theorem append_mem (ha : ∀ i, a i ∈ N) {u : Fin n → V} (hu : ∀ i, u i ∈ N) :
    ∀ i, Fin.append a u i ∈ N :=
  Fin.addCases (fun i => by rw [Fin.append_left]; exact ha i) fun i => by
    rw [Fin.append_right]; exact hu i

theorem hp {x y : V} (hx : x ∈ Vs (omega : V)) (hy : y ∈ Vs (omega : V)) :
    opair x y ∈ Vs (omega : V) :=
  opair_mem_Vs isLim_omega hx hy

theorem hnum (k : ℕ) : (num k : V) ∈ Vs (omega : V) := ord_mem_Vs isLim_omega (num_mem_omega k)

theorem imp (ha : ∀ i, a i ∈ N) (h : Cx N a P) (h' : Cx N a Q) : Cx N a fun u => P u → Q u := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  exact ⟨_, hp (hnum 2) (hp hc hc'), fun u hu => (imp_congr (h u hu) (h' u hu)).trans
    (mem_Sat_imp (sq_mem_FinSeq (append_mem ha hu))).symm⟩

theorem not (ha : ∀ i, a i ∈ N) (h : Cx N a P) : Cx N a fun u => ¬ P u :=
  h.imp ha ⟨∅, hnum 0, fun _ hu => iff_of_false id (not_mem_Sat_empty
    (sq_mem_FinSeq (append_mem ha hu)))⟩

theorem and (ha : ∀ i, a i ∈ N) (h : Cx N a P) (h' : Cx N a Q) : Cx N a fun u => P u ∧ Q u :=
  ((h.imp ha (h'.not ha)).not ha).congr fun _ _ => by tauto

theorem all {P : (Fin n → V) → V → Prop} (ha : ∀ i, a i ∈ N)
    (h : Cx N a fun u : Fin (n + 1) → V => P (Fin.init u) (u (Fin.last n))) :
    Cx N a fun u => ∀ x, x ∈ N → P u x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨_, hp (hnum 3) hc, fun u hu => Iff.trans ?_
    (mem_Sat_all (sq_mem_FinSeq (append_mem ha hu))).symm⟩
  refine forall₂_congr fun x hx => ?_
  have := h (Fin.snoc u x) (Fin.lastCases (by simpa using hx) fun i => by simpa using hu i)
  beta_reduce at this
  rw [Fin.init_snoc, Fin.snoc_last, append_snoc_right] at this
  rw [this]
  simp [SetModel.sq]

theorem ex {P : (Fin n → V) → V → Prop} (ha : ∀ i, a i ∈ N)
    (h : Cx N a fun u : Fin (n + 1) → V => P (Fin.init u) (u (Fin.last n))) :
    Cx N a fun u => ∃ x, x ∈ N ∧ P u x :=
  ((Cx.all (P := fun u x => ¬ P u x) ha (h.not ha)).not ha).congr fun _ _ => by simp

theorem d0 {R : ∀ A : ZModel.{u}, (Fin (k + n) → A) → Prop} (hR : D0 R) (hN : IsTrans N)
    (ha : ∀ i, a i ∈ N)
    (h : ∀ u, (∀ i, u i ∈ N) → (P u ↔ R ⟨V⟩ (Fin.append a u))) : Cx N a P := by
  obtain ⟨φ, hφ, hR⟩ := hR
  refine ⟨code φ, code_mem_Vs φ, fun u hu => ?_⟩
  rw [h u hu, sq_mem_Sat φ (append_mem ha hu), rIn_iff_of_delta0 hN hφ (append_mem ha hu)]
  exact hR ⟨V⟩ _

theorem comp (ha : ∀ i, a i ∈ N) (h : Cx N a P) (θ : Fin n → Fin m) : Cx N a fun u : Fin m → V =>
    P fun i => u (θ i) := by
  obtain ⟨c, hc, h⟩ := h
  let g : Fin (k + n) → Fin (k + m) := Fin.addCases (Fin.castAdd m) fun i => Fin.natAdd k (θ i)
  have hg : ∀ i, (num (g i) : V) ∈ (num (k + m) : V) := fun i => num_mem_num (g i).isLt
  obtain ⟨c', hc', h1⟩ := exists_code_cmpF N c hc _ (num_mem_omega (k + n)) _
    (num_mem_omega (k + m))
    (sq fun i => num (g i)) (isFunc_sq hg)
  refine ⟨c', hc', fun u hu => ?_⟩
  have h2 := append_mem ha hu
  have hu' : ∀ i, u (θ i) ∈ N := fun i => hu _
  refine (h _ hu').trans (Iff.trans ?_ (h1 _ (isFunc_sq h2)).symm)
  refine iff_of_eq (congrArg (· ∈ Sat N c) ((isFunc_sq (append_mem ha hu')).isFn.ext (isFn_lam _)
    fun i hi => ?_))
  obtain ⟨i, rfl⟩ := mem_num_iff.1 hi
  rw [app_cmpF hi, app_sq hg, app_sq h2, app_sq (append_mem ha hu')]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [g]
  · simp [g]

/-- The form for one variable, as a statement of set theory. -/
theorem iff_one {P : V → Prop} : Cx N a (fun u : Fin 1 → V => P (u 0)) ↔
    ∃ c, c ∈ Vs (omega : V) ∧ ∀ v, v ∈ N → (P v ↔ snoc (sq a) v ∈ Sat N c) := by
  have h : ∀ u : Fin 1 → V, sq (Fin.append a u) = snoc (sq a) (u 0) := fun u => by
    rw [show Fin.append a u = Fin.snoc a (u 0) from funext fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (Fin.append_right a u 0).trans (by simp)
      · exact (Fin.append_left a u i).trans (by simp)]
    simp [SetModel.sq]
  refine exists_congr fun c => and_congr_right fun _ => ⟨fun h1 v hv => ?_, fun h1 u hu => ?_⟩
  · exact h (fun _ => v) ▸ h1 (fun _ => v) fun _ => hv
  · exact h u ▸ h1 (u 0) (hu 0)

theorem mem_PDef {P : V → Prop} {y : V} (ha : ∀ i, a i ∈ N) (h : Cx N a fun u : Fin 1 → V =>
    P (u 0)) (hy : y ⊆ N)
    (h' : ∀ v, v ∈ N → (v ∈ y ↔ P v)) : y ∈ PDef N :=
  let ⟨c, hc, h⟩ := iff_one.1 h
  SetModel.mem_PDef.2 ⟨hy, c, hc, _, sq_mem_FinSeq ha, fun x hx => (h' x hx).trans (h x hx)⟩

end Cx

/-- The natural numbers are definable without parameters in a transitive set that contains `ω`. -/
theorem Cx.eq_num (hN : IsTrans N) (ha : ∀ i, a i ∈ N) (hω : omega ∈ N) {i : V}
    (hi : i ∈ (omega : V)) :
    Cx N a fun u : Fin 1 → V => u 0 = i := by
  rw [Cx.iff_one (P := fun v => v = i)]
  refine omega_induction (P := fun i => ∃ c, c ∈ Vs (omega : V) ∧ ∀ v, v ∈ N →
    (v = i ↔ snoc (SetModel.sq a) v ∈ Sat N c))
    (by prove_def) ?_ (fun i hi ih => ?_) hi
  · rw [← Cx.iff_one (P := fun v => v = ∅)]
    refine Cx.d0 (R := fun A c => ∀ x, x ∉ c (Fin.natAdd k 0)) (.isEmpty ⟨_, fun _ _ => rfl⟩) hN ha
      fun u _ => ?_
    rw [Fin.append_right]; exact eq_empty_iff
  · rw [← Cx.iff_one (P := fun v => v = i)] at ih
    rw [← Cx.iff_one (P := fun v => v = succ i)]
    refine (Cx.ex (P := fun u x => x = i ∧ u 0 = succ x) ha (.and ha (ih.comp ha fun _ => 1)
      (.d0 (R := fun A c => c (Fin.natAdd k 0) = succ (c (Fin.natAdd k 1)))
        (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hN ha fun u _ => ?_))).congr fun u _ => ?_
    · rw [Fin.append_right, Fin.append_right]; rfl
    · exact ⟨fun h => ⟨i, hN _ hω _ hi, rfl, h⟩, fun ⟨x, _, h1, h2⟩ => h1 ▸ h2⟩

/-- **Definable sets of finite sequences are definable subsets of a larger set.** -/
theorem Sat_mem_PDef (hN : IsTrans N) (hM : M ∈ N) (hω : omega ∈ N) (hF : FinSeq M ∈ N) {c : V}
    (hc : c ∈ Vs (omega : V)) : Sat M c ∈ PDef N := by
  have hFN := hN _ hF
  obtain ⟨a, ha', haM, haF, hao⟩ : ∃ a : Fin 3 → V, (∀ i, a i ∈ N) ∧ a 0 = M ∧ a 1 = FinSeq M ∧
    a 2 = omega :=
    ⟨![M, FinSeq M, omega], fun i => by fin_cases i <;> assumption, rfl, rfl, rfl⟩
  have hv : ∀ {n : ℕ} (i : Fin n), Vr fun (A : ZModel.{u}) (c : Fin n → A) => c i :=
    fun i => ⟨i, fun _ _ => rfl⟩
  -- the terms of a sequence
  have hidx : ∀ i, ∃ i', i' ∈ N ∧ Cx N a (fun u : Fin 1 → V => u 0 = i') ∧ ∀ v, v ∈ FinSeq M →
    app v i = app v i' :=
    fun i => by
      by_cases hi : i ∈ (omega : V)
      · exact ⟨i, hN _ hω _ hi, .eq_num hN ha' hω hi, fun _ _ => rfl⟩
      · refine ⟨omega, hω, .d0 (R := fun A c => c (Fin.natAdd 3 0) = c (Fin.castAdd 1 2))
          (.eq (hv _) (hv _)) hN ha'
          fun u _ => ?_, fun v hv => ?_⟩
        · rw [Fin.append_right, Fin.append_left, hao]
        · obtain ⟨k, hk, hv⟩ := mem_FinSeq.1 hv
          rw [app_eq_empty_of_not_mem_dom hv.isFn fun h => hi (mem_omega_subset hk _ h),
            app_eq_empty_of_not_mem_dom hv.isFn fun h => mem_irrefl _ (mem_omega_subset hk _ h)]
  have hsF : Cx N a fun u : Fin 1 → V => u 0 ∈ FinSeq M :=
    .d0 (R := fun A c => c (Fin.natAdd 3 0) ∈ c (Fin.castAdd 1 1))
    (.mem (hv _) (hv _)) hN ha' fun u _ => by rw [Fin.append_right, Fin.append_left, haF]
  have happ : ∀ {v i z}, v ∈ FinSeq M → z ∈ app v i → z ∈ N := fun {v i z} hv hz => by
    obtain ⟨k, -, hv⟩ := mem_FinSeq.1 hv
    by_cases hi : i ∈ k
    · exact hN _ (hN _ hM _ (hv.app_mem hi)) _ hz
    · exact (notMem_empty _ (app_eq_empty_of_not_mem_dom hv.isFn hi ▸ hz)).elim
  have key : ∀ c, c ∈ Vs (omega : V) → ∃ c', c' ∈ Vs (omega : V) ∧ ∀ v, v ∈ N →
      (v ∈ Sat M c ↔ snoc (SetModel.sq a) v ∈ Sat N c') := by
    intro c
    refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∃ c', c' ∈ Vs (omega : V) ∧ ∀ v, v ∈ N →
      (v ∈ Sat M c ↔ snoc (SetModel.sq a) v ∈ Sat N c')) (fun c ih hc => ?_) c (by prove_def)
    have hV := isTrans_Vs (V := V) isOrd_omega
    have ih' : ∀ b, b ∈ tc c → Cx N a fun u : Fin 1 → V => u 0 ∈ Sat M b := fun b hb =>
      Cx.iff_one.2 (ih b hb (tc_subset hV (hV _ hc) b hb))
    rw [← Cx.iff_one (P := fun v => v ∈ Sat M c)]
    by_cases hsh : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i j, c = opair (succ ∅) (opair i j)) ∨
      (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a
    · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨b, d, rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨i', hi, h1, h2⟩ := hidx i
        obtain ⟨j', hj, h3, h4⟩ := hidx j
        refine (hsF.and ha' (Cx.ex (P := fun u x => ∃ y, y ∈ N ∧ x = i' ∧ y = j' ∧
          ∀ z, z ∈ N → (z ∈ app (u 0) x ↔ z ∈ app (u 0) y))
          ha' (.ex (P := fun u y => u 1 = i' ∧ y = j' ∧ ∀ z, z ∈ N →
            (z ∈ app (u 0) (u 1) ↔ z ∈ app (u 0) y)) ha'
            (.and ha' (h1.comp ha' fun _ => 1) (.and ha' (h3.comp ha' fun _ => 2)
              (.all (P := fun u z => z ∈ app (u 0) (u 1) ↔ z ∈ app (u 0) (u 2)) ha'
                (.d0 (R := fun A c => c (Fin.natAdd 3 3) ∈ app (c (Fin.natAdd 3 0))
                  (c (Fin.natAdd 3 1)) ↔
                  c (Fin.natAdd 3 3) ∈ app (c (Fin.natAdd 3 0)) (c (Fin.natAdd 3 2)))
                  (.iff (.memApp (hv _) (hv _) (hv _)) (.memApp (hv _) (hv _) (hv _))) hN ha'
                    fun u _ => ?_))))))).congr fun u hu => ?_
        · simp only [Fin.append_right]; rfl
        · by_cases h5 : u 0 ∈ FinSeq M
          · rw [mem_Sat_eq h5, h2 _ h5, h4 _ h5, and_iff_right h5]
            constructor
            · exact fun h => ⟨i', hi, j', hj, rfl, rfl, fun z _ => by rw [h]⟩
            · rintro ⟨_, -, _, -, rfl, rfl, h6⟩
              exact SetModel.ext fun z => ⟨fun hz => (h6 z (happ h5 hz)).1 hz, fun hz =>
                (h6 z (happ h5 hz)).2 hz⟩
          · exact iff_of_false (fun h => h5 (Sat_subset _ _ _ h)) fun h => h5 h.1
      · obtain ⟨i', hi, h1, h2⟩ := hidx i
        obtain ⟨j', hj, h3, h4⟩ := hidx j
        refine (hsF.and ha' (Cx.ex (P := fun u x => ∃ y, y ∈ N ∧ x = i' ∧ y = j' ∧
          app (u 0) x ∈ app (u 0) y)
          ha' (.ex (P := fun u y => u 1 = i' ∧ y = j' ∧ app (u 0) (u 1) ∈ app (u 0) y) ha'
            (.and ha' (h1.comp ha' fun _ => 1) (.and ha' (h3.comp ha' fun _ => 2)
              (.d0 (R := fun A c => app (c (Fin.natAdd 3 0)) (c (Fin.natAdd 3 1)) ∈
                app (c (Fin.natAdd 3 0)) (c (Fin.natAdd 3 2)))
                (.appMemApp (hv _) (hv _) (hv _) (hv _)) hN ha' fun u _ => ?_)))))).congr
                  fun u hu => ?_
        · simp only [Fin.append_right]; rfl
        · by_cases h5 : u 0 ∈ FinSeq M
          · rw [mem_Sat_mem h5, h2 _ h5, h4 _ h5, and_iff_right h5]
            exact ⟨fun h => ⟨i', hi, j', hj, rfl, rfl, h⟩, fun ⟨_, _, _, _, h6, h7, h⟩ =>
              h6 ▸ h7 ▸ h⟩
          · exact iff_of_false (fun h => h5 (Sat_subset _ _ _ h)) fun h => h5 h.1
      · refine (hsF.and ha' ((ih' b mem_tc_opair_left).imp ha' (ih' d mem_tc_opair_right))).congr
          fun u _ => ?_
        by_cases h5 : u 0 ∈ FinSeq M
        · rw [mem_Sat_imp h5, and_iff_right h5]
        · exact iff_of_false (fun h => h5 (Sat_subset _ _ _ h)) fun h => h5 h.1
      · refine (hsF.and ha' (Cx.all (P := fun u x => x ∈ M → ∀ t, t ∈ N → SnocW omega t (u 0) x →
          t ∈ Sat M b) ha'
          (.imp ha' (.d0 (R := fun A c => c (Fin.natAdd 3 1) ∈ c (Fin.castAdd 2 0))
            (.mem (hv _) (hv _)) hN ha'
            fun u _ => ?_) (.all (P := fun u t => SnocW omega t (u 0) (u 1) → t ∈ Sat M b)
              ha' (.imp ha'
              (.d0 (R := fun A c => SnocW (c (Fin.castAdd 3 2)) (c (Fin.natAdd 3 2))
                (c (Fin.natAdd 3 0))
                (c (Fin.natAdd 3 1))) (.snocW (hv _) (hv _) (hv _) (hv _)) hN ha' fun u _ => ?_)
                  ((ih' b mem_tc_opair).comp ha' fun _ => 2)))))).congr fun u hu => ?_
        · simp only [Fin.append_right, Fin.append_left, haM]; rfl
        · simp only [Fin.append_right, Fin.append_left, hao]; rfl
        · by_cases h5 : u 0 ∈ FinSeq M
          · rw [mem_Sat_all h5, and_iff_right h5]
            refine ⟨fun h x _ hx t _ ht => (snocW_iff h5).1 ht ▸ h x hx, fun h x hx => ?_⟩
            exact h x (hN _ hM _ hx) hx _ (hFN _ (snoc_mem_FinSeq h5 hx)) ((snocW_iff h5).2 rfl)
          · exact iff_of_false (fun h => h5 (Sat_subset _ _ _ h)) fun h => h5 h.1
    · exact ⟨∅, Cx.hnum 0, fun u hu => iff_of_false (fun h => hsh (shape_of_mem_Sat h))
        (not_mem_Sat_empty (sq_mem_FinSeq (Cx.append_mem ha' hu)))⟩
  exact Cx.mem_PDef (P := fun v => v ∈ Sat M c) ha' (Cx.iff_one.2 (key c hc))
    (fun x hx => hFN x (Sat_subset _ _ x hx))
    fun _ _ => Iff.rfl

end Rel

/-! ### Closure properties of `L_ω(X)` -/

/-- Proves goals `D0 P` for the relations of this file. -/
local macro "d0_bounded" : tactic => `(tactic| repeat' with_reducible first
  | refine D0.isEmpty ?_
  | refine D0.snocW ?_ ?_ ?_ ?_
  | refine D0.isFunc ?_ ?_ ?_
  | refine D0.appMemApp ?_ ?_ ?_ ?_
  | refine D0.memApp ?_ ?_ ?_
  | refine D0.opairMem ?_ ?_ ?_
  | refine D0.ball ?_ ?_
  | refine D0.bex ?_ ?_
  | refine D0.mem ?_ ?_
  | refine D0.and ?_ ?_
  | refine D0.or ?_ ?_
  | refine D0.iff ?_ ?_
  | refine D0.imp ?_ ?_
  | refine D0.eq ?_ ?_
  | (show Vr _; with_unfolding_all exact ⟨_, fun _ _ => rfl⟩))

section Omega

variable {V : Type u} [L.Structure V] [IsZF V] {k : ℕ} {X M n x y : V}

theorem mem_Lv_omega : x ∈ Lv X omega ↔ ∃ n, n ∈ (omega : V) ∧ x ∈ Lv X n := by
  rw [Lv_lim isLim_omega, mem_bigU]

theorem Lv_subset_omega (hn : n ∈ (omega : V)) : Lv X n ⊆ Lv X omega :=
    fun _ hx => mem_Lv_omega.2 ⟨n, hn, hx⟩

theorem PDef_Lv_subset_omega (hn : n ∈ (omega : V)) : PDef (Lv X n) ⊆ Lv X omega := fun x hx =>
  mem_Lv_omega.2 ⟨succ n, succ_mem_omega hn, PDef_subset_Lv (isOrd_of_mem_omega hn) x hx⟩

/-- Finitely many elements of `L_ω(X)` belong to one level `L_n(X)`. -/
theorem exists_common_Lv : ∀ {k : ℕ} (c : Fin k → V), (∀ i, c i ∈ Lv X omega) →
    ∃ n, n ∈ (omega : V) ∧ ∀ i, c i ∈ Lv X n
  | 0, _, _ => ⟨∅, empty_mem_omega, fun i => i.elim0⟩
  | k + 1, c, hc => by
    obtain ⟨n, hn, h1⟩ := exists_common_Lv (Fin.init c) fun i => hc _
    obtain ⟨m, hm, h2⟩ := mem_Lv_omega.1 (hc (Fin.last k))
    have hno := isOrd_of_mem_omega hn
    have hmo := isOrd_of_mem_omega hm
    rcases hno.mem_or_subset hmo with h | h
    · exact ⟨m, hm, Fin.lastCases h2 fun i => Lv_mono (hmo.1 n h) _ (h1 i)⟩
    · exact ⟨n, hn, Fin.lastCases (Lv_mono h _ h2) h1⟩

/-- **Separation in `L_ω(X)`** for bounded formulas. A set that is contained in a level `L_n(X)` and
defined by a bounded formula with parameters in `L_ω(X)` belongs to `L_ω(X)`. -/
theorem mem_Lv_omega_of_d0 {R : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop}
    (hR : D0 R) {c : Fin k → V}
    (hc : ∀ i, c i ∈ Lv X omega) (hn : n ∈ (omega : V)) (hy : y ⊆ Lv X n)
    (h : ∀ x, x ∈ Lv X omega → (x ∈ y ↔ R ⟨V⟩ (Fin.append c fun _ => x))) : y ∈ Lv X omega := by
  obtain ⟨m, hm, h1⟩ := exists_common_Lv (Fin.snoc c (Lv X n) : Fin (k + 1) → V)
    (Fin.lastCases (by simpa using PDef_Lv_subset_omega hn _ (mem_PDef_of_DP (P := fun _ => True)
      (Subset.refl _)
      (DP.const True) fun x => iff_true_intro x.property)) fun i => by simpa using hc i)
  have h2 : Lv X n ⊆ Lv X m := isTrans_Lv X m _ (by simpa using h1 (Fin.last k))
  have h3 : ∀ i, c i ∈ Lv X m := fun i => by simpa using h1 i.castSucc
  refine PDef_Lv_subset_omega hm _ (Cx.mem_PDef (P := fun x => R ⟨V⟩ (Fin.append c fun _ => x))
    h3 (Cx.d0 hR
    (isTrans_Lv X m) h3 fun u _ => ?_) (fun x hx => h2 x (hy x hx)) fun x hx =>
      h x (Lv_subset_omega hm x hx))
  exact iff_of_eq (congrArg (fun w => R ⟨V⟩ (Fin.append c w)) (funext fun i => by
    rw [Subsingleton.elim i 0]))

/-- A subset of a transitive set that is defined by a bounded formula is definable. -/
theorem mem_PDef_of_d0 {R : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hR : D0 R) {N : V}
    (hN : IsTrans N)
    {c : Fin k → V} (hc : ∀ i, c i ∈ N) (hy : y ⊆ N) (h : ∀ x, x ∈ N →
      (x ∈ y ↔ R ⟨V⟩ (Fin.append c fun _ => x))) :
    y ∈ PDef N :=
  Cx.mem_PDef (P := fun x => R ⟨V⟩ (Fin.append c fun _ => x)) hc (Cx.d0 hR hN hc fun u _ =>
    iff_of_eq (congrArg (fun w => R ⟨V⟩ (Fin.append c w)) (funext fun i => by
      rw [Subsingleton.elim i 0]))) hy h

theorem Lv_mem_omega (hn : n ∈ (omega : V)) : Lv X n ∈ Lv X omega :=
  PDef_Lv_subset_omega hn _ (mem_PDef_of_DP (P := fun _ => True) (Subset.refl _)
    (DP.const True) fun x =>
    iff_true_intro x.property)

theorem empty_mem_PDef (N : V) : ∅ ∈ PDef N :=
  mem_PDef_of_DP (P := fun _ => False) (fun _ h => (notMem_empty _ h).elim)
    (DP.const False) fun _ =>
    iff_of_false (notMem_empty _) id

theorem upair_mem_PDef {N : V} (hx : x ∈ N) (hy : y ∈ N) : upair x y ∈ PDef N := by
  have := insert_mem_PDef (insert_mem_PDef (empty_mem_PDef N) hx) hy
  rwa [show ∅ ∪ upair x x ∪ upair y y = upair x y from SetModel.ext fun z => by simp] at this

theorem upair_mem_Lv_omega (hx : x ∈ Lv X omega) (hy : y ∈ Lv X omega) :
    upair x y ∈ Lv X omega := by
  obtain ⟨n, hn, h⟩ := exists_common_Lv ![x, y] fun i => by fin_cases i <;> assumption
  exact PDef_Lv_subset_omega hn _ (upair_mem_PDef (h 0) (h 1))

theorem opair_mem_Lv_omega (hx : x ∈ Lv X omega) (hy : y ∈ Lv X omega) : opair x y ∈ Lv X omega :=
  upair_mem_Lv_omega (upair_mem_Lv_omega hx hx) (upair_mem_Lv_omega hx hy)

theorem union_mem_Lv_omega (hx : x ∈ Lv X omega) (hy : y ∈ Lv X omega) : x ∪ y ∈ Lv X omega := by
  obtain ⟨n, hn, h⟩ := exists_common_Lv ![x, y] fun i => by fin_cases i <;> assumption
  have h0 := isTrans_Lv X n
  refine mem_Lv_omega_of_d0 (R := fun A c => c 2 ∈ c 0 ∨ c 2 ∈ c 1) (c := ![x, y]) (by d0_bounded)
    (fun i => by fin_cases i <;> assumption) hn (fun z hz => (mem_union.1 hz).elim (h0 _ (h 0) z)
      (h0 _ (h 1) z))
    fun z _ => mem_union

theorem sUnion_mem_Lv_omega (hx : x ∈ Lv X omega) : SetModel.sUnion x ∈ Lv X omega := by
  obtain ⟨n, hn, h⟩ := mem_Lv_omega.1 hx
  have h0 := isTrans_Lv X n
  refine mem_Lv_omega_of_d0 (R := fun A c => ∃ y, y ∈ c 0 ∧ c 1 ∈ y) (c := ![x]) (by d0_bounded)
    (fun i => by fin_cases i; exact hx) hn (fun z hz => ?_) fun z _ => mem_sUnion
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact h0 _ (h0 _ h y hy) z hz

/-- The finite sequences of elements of a level `L_n(X)` belong to one level `L_m(X)`. -/
theorem exists_FinSeq_subset (hω : omega ∈ Lv X omega) (hn : n ∈ (omega : V)) :
    ∃ m, m ∈ (omega : V) ∧ FinSeq (Lv X n) ⊆ Lv X m := by
  obtain ⟨m, hm, h⟩ := exists_common_Lv ![omega, Lv X n] fun i => by
    fin_cases i; exacts [hω, Lv_mem_omega hn]
  have hω : omega ∈ Lv X m := h 0
  have h1 : Lv X n ⊆ Lv X m := isTrans_Lv X m _ (h 1)
  have hm1 := succ_mem_omega hm
  have hm2 := succ_mem_omega hm1
  have hp : ∀ {i x}, i ∈ (omega : V) → x ∈ Lv X n → opair i x ∈ Lv X (succ (succ m)) :=
    fun {i x} hi hx => by
    have hi := isTrans_Lv X m _ hω _ hi
    have hs := fun {x y} (hx : x ∈ Lv X m) (hy : y ∈ Lv X m) =>
      PDef_subset_Lv (isOrd_of_mem_omega hm) _ (upair_mem_PDef hx hy)
    exact PDef_subset_Lv (isOrd_of_mem_omega hm1) _ (upair_mem_PDef (hs hi hi) (hs hi (h1 _ hx)))
  refine ⟨_, succ_mem_omega hm2, fun s hs => PDef_subset_Lv (isOrd_of_mem_omega hm2) _ ?_⟩
  obtain ⟨k, hk, hs'⟩ := mem_FinSeq.1 hs
  clear hs
  revert s
  refine omega_induction (P := fun k => ∀ s, IsFunc s k (Lv X n) → s ∈ PDef (Lv X (succ (succ m))))
    (by prove_def)
    (fun s hs => ?_) (fun k hk ih s hs => ?_) hk
  · rw [show s = ∅ from eq_empty_iff.2 fun p hp => ?_]
    · exact empty_mem_PDef _
    · obtain ⟨a, _, ha, -, -⟩ := mem_prod.1 (hs.1 p hp)
      exact notMem_empty _ ha
  · have hks : k ∈ succ k := mem_succ.2 (.inr rfl)
    have h2 := hs.rst (a := k) fun z hz => mem_succ.2 (.inl hz)
    have h3 := insert_mem_PDef (ih _ h2) (hp hk (hs.app_mem hks))
    rwa [show rst s k ∪ upair (opair k (app s k)) (opair k (app s k)) = s from ?_] at h3
    have h4 : snoc (rst s k) (app s k) = s := by
      refine (isFunc_snoc h2 (hs.app_mem hks)).isFn.ext hs.isFn fun i hi => ?_
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem h2 (hs.app_mem hks) hi, hs.app_rst (fun z hz =>
          mem_succ.2 (.inl hz)) hi]
      · rw [app_snoc_last h2 (hs.app_mem hks)]
    rwa [snoc, h2.dom_eq] at h4

theorem FinSeq_mem_Lv_omega (hω : omega ∈ Lv X omega) (hM : M ∈ Lv X omega) :
    FinSeq M ∈ Lv X omega := by
  obtain ⟨n, hn, h⟩ := mem_Lv_omega.1 hM
  obtain ⟨m, hm, h1⟩ := exists_FinSeq_subset hω hn
  exact mem_Lv_omega_of_d0 (R := fun A c => ∃ k, k ∈ c 0 ∧ IsFunc (c 2) k (c 1)) (c := ![omega, M])
    (by d0_bounded)
    (fun i => by fin_cases i <;> assumption) hm (fun s hs =>
      h1 s (FinSeq_mono (isTrans_Lv X n _ h) s hs))
    fun s _ => by
      change _ ↔ ∃ k, k ∈ omega ∧ IsFunc s k M
      exact mem_FinSeq

end Omega

/-! ### Constructions of the definable relations -/

section Constructions

variable {V : Type u} [L.Structure V] [IsZF V]

/-- One step of the construction of the definable sets of finite sequences of elements of `M`. The
set `S` is empty, or it is given by an atomic formula, or by an implication or a universal
quantifier from earlier terms of the sequence `W`. Here `F` is the set of the finite sequences, `U`
is the union of `M`, `o` is `ω` and `o'` is its successor. -/
def StpW (o o' M U F N W i S : V) : Prop := (∀ x, x ∈ S → x ∈ F) ∧
  ((∀ x, x ∉ S) ∨
  (∃ p, p ∈ o' ∧ ∃ q, q ∈ o' ∧ ∀ t, t ∈ F → (t ∈ S ↔ ∀ z, z ∈ U → (z ∈ app t p ↔ z ∈ app t q))) ∨
  (∃ p, p ∈ o' ∧ ∃ q, q ∈ o' ∧ ∀ t, t ∈ F → (t ∈ S ↔ app t p ∈ app t q)) ∨
  (∃ S₁, S₁ ∈ N ∧ ∃ S₂, S₂ ∈ N ∧ (∃ j, j ∈ i ∧ opair j S₁ ∈ W) ∧ (∃ j, j ∈ i ∧ opair j S₂ ∈ W) ∧
    ∀ t, t ∈ F → (t ∈ S ↔ (t ∈ S₁ → t ∈ S₂))) ∨
  ∃ S₁, S₁ ∈ N ∧ (∃ j, j ∈ i ∧ opair j S₁ ∈ W) ∧
    ∀ t, t ∈ F → (t ∈ S ↔ ∀ x, x ∈ M → ∃ t', t' ∈ F ∧ SnocW o t' t x ∧ t' ∈ S₁))

/-- The finite sequence `W` of elements of `N` is a construction of definable sets of finite
sequences of elements of `M`. -/
def CstW (o o' M U F N W : V) : Prop := (∃ k, k ∈ o ∧ IsFunc W k N) ∧
  ∀ i, i ∈ o → ∀ S, S ∈ N → opair i S ∈ W → StpW o o' M U F N W i S

variable {k M N W i S c : V}

local notation "Cst" => CstW omega (succ omega)

/-- The value of an index. -/
theorem exists_index_mem_succ_omega (M : V) (i : V) : ∃ i', i' ∈ succ (omega : V) ∧
    ∀ t, t ∈ FinSeq M → app t i = app t i' := by
  by_cases hi : i ∈ (omega : V)
  · exact ⟨i, mem_succ.2 (.inl hi), fun _ _ => rfl⟩
  · refine ⟨omega, mem_succ.2 (.inr rfl), fun t ht => ?_⟩
    obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
    rw [app_eq_empty_of_not_mem_dom ht.isFn fun h => hi (mem_omega_subset hk _ h),
      app_eq_empty_of_not_mem_dom ht.isFn fun h => mem_irrefl _ (mem_omega_subset hk _ h)]

theorem exists_index_mem_Vs (M : V) {i : V} (hi : i ∈ succ (omega : V)) :
    ∃ i', i' ∈ Vs (omega : V) ∧ ∀ t, t ∈ FinSeq M → app t i = app t i' := by
  rcases mem_succ.1 hi with hi | rfl
  · exact ⟨i, ord_mem_Vs isLim_omega hi, fun _ _ => rfl⟩
  · have h0 : opair ∅ ∅ ∉ (omega : V) := fun h => by
      have h1 := isOrd_of_mem_omega h
      have h2 : upair ∅ ∅ ∈ opair ∅ (∅ : V) := mem_upair.2 (.inl rfl)
      have h3 := h1.1 _ h2 ∅ (mem_upair.2 (.inl rfl))
      have h4 : (∅ : V) = upair ∅ ∅ := (mem_upair.1 h3).elim id id
      have h5 : (∅ : V) ∈ upair (∅ : V) ∅ := mem_upair.2 (.inl rfl)
      rw [← h4] at h5
      exact notMem_empty _ h5
    refine ⟨opair ∅ ∅, Cx.hp (Cx.hnum 0) (Cx.hnum 0), fun t ht => ?_⟩
    obtain ⟨k, hk, ht⟩ := mem_FinSeq.1 ht
    rw [app_eq_empty_of_not_mem_dom ht.isFn fun h => h0 (mem_omega_subset hk _ h),
      app_eq_empty_of_not_mem_dom ht.isFn fun h => mem_irrefl _ (mem_omega_subset hk _ h)]

theorem forall_sUnion_iff {t p q : V} (ht : t ∈ FinSeq M) :
    (∀ z, z ∈ SetModel.sUnion M → (z ∈ app t p ↔ z ∈ app t q)) ↔ app t p = app t q := by
  have h : ∀ {i z}, z ∈ app t i → z ∈ SetModel.sUnion M := fun {i z} hz => by
    obtain ⟨k, -, ht⟩ := mem_FinSeq.1 ht
    by_cases hi : i ∈ k
    · exact mem_sUnion.2 ⟨_, ht.app_mem hi, hz⟩
    · exact (notMem_empty _ (app_eq_empty_of_not_mem_dom ht.isFn hi ▸ hz)).elim
  exact ⟨fun h1 => SetModel.ext fun z => ⟨fun hz => (h1 z (h hz)).1 hz, fun hz =>
    (h1 z (h hz)).2 hz⟩,
    fun h1 z _ => by rw [h1]⟩

theorem forall_snocW_iff {t : V} (ht : t ∈ FinSeq M) :
    (∀ x, x ∈ M → ∃ t', t' ∈ FinSeq M ∧ SnocW omega t' t x ∧ t' ∈ S) ↔ ∀ x, x ∈ M → snoc t x ∈ S :=
  forall₂_congr fun _ hx => ⟨fun ⟨_, _, h, h'⟩ => (snocW_iff ht).1 h ▸ h',
    fun h => ⟨_, snoc_mem_FinSeq ht hx, (snocW_iff ht).2 rfl, h⟩⟩

/-- The terms of a construction are definable. -/
theorem CstW.exists_code (h : Cst M (SetModel.sUnion M) (FinSeq M) N W) (i : V) : i ∈ (omega : V) →
    ∀ S, S ∈ N → opair i S ∈ W → ∃ c, c ∈ Vs (omega : V) ∧ S = Sat M c := by
  refine mem_induction (P := fun i => i ∈ (omega : V) → ∀ S, S ∈ N → opair i S ∈ W →
    ∃ c, c ∈ Vs (omega : V) ∧ S = Sat M c) (by prove_def) (fun i ih hi S hS hSW => ?_) i
  obtain ⟨hSF, h1⟩ := h.2 i hi S hS hSW
  have hc : ∀ {c}, (∀ t, t ∈ FinSeq M → (t ∈ S ↔ t ∈ Sat M c)) → S = Sat M c :=
    fun h2 => SetModel.ext fun t =>
    ⟨fun ht => (h2 t (hSF t ht)).1 ht, fun ht => (h2 t (Sat_subset _ _ t ht)).2 ht⟩
  have hiω := mem_omega_subset hi
  rcases h1 with h1 | ⟨p, hp, q, hq, h1⟩ | ⟨p, hp, q, hq, h1⟩ | ⟨S₁, hS₁, S₂, hS₂, ⟨j, hj, h2⟩,
    ⟨j', hj', h3⟩, h1⟩ |
    ⟨S₁, hS₁, ⟨j, hj, h2⟩, h1⟩
  · exact ⟨∅, Cx.hnum 0, hc fun t ht => iff_of_false (h1 t) (not_mem_Sat_empty ht)⟩
  · obtain ⟨p', hp', h2⟩ := exists_index_mem_Vs M hp
    obtain ⟨q', hq', h3⟩ := exists_index_mem_Vs M hq
    refine ⟨_, Cx.hp (Cx.hnum 0) (Cx.hp hp' hq'), hc fun t ht => ?_⟩
    rw [h1 t ht, forall_sUnion_iff ht, h2 t ht, h3 t ht]
    exact (mem_Sat_eq ht).symm
  · obtain ⟨p', hp', h2⟩ := exists_index_mem_Vs M hp
    obtain ⟨q', hq', h3⟩ := exists_index_mem_Vs M hq
    refine ⟨_, Cx.hp (Cx.hnum 1) (Cx.hp hp' hq'), hc fun t ht => ?_⟩
    rw [h1 t ht, h2 t ht, h3 t ht]
    exact (mem_Sat_mem ht).symm
  · obtain ⟨c, hc', rfl⟩ := ih j hj (hiω _ hj) S₁ hS₁ h2
    obtain ⟨d, hd', rfl⟩ := ih j' hj' (hiω _ hj') S₂ hS₂ h3
    exact ⟨_, Cx.hp (Cx.hnum 2) (Cx.hp hc' hd'), hc fun t ht =>
      (h1 t ht).trans (mem_Sat_imp ht).symm⟩
  · obtain ⟨c, hc', rfl⟩ := ih j hj (hiω _ hj) S₁ hS₁ h2
    exact ⟨_, Cx.hp (Cx.hnum 3) hc', hc fun t ht =>
      (h1 t ht).trans ((forall_snocW_iff ht).trans (mem_Sat_all ht).symm)⟩

/-- A construction can be continued by one step. -/
theorem CstW.step (h : Cst M (SetModel.sUnion M) (FinSeq M) N W) (hS : S ∈ N)
    (h1 : ∀ i, i ∈ (omega : V) → IsFunc W i N → StpW omega (succ omega) M (SetModel.sUnion M)
      (FinSeq M) N W i S) :
    ∃ W', Cst M (SetModel.sUnion M) (FinSeq M) N W' ∧ (∀ S', S' ∈ ran W → S' ∈ ran W') ∧
      S ∈ ran W' := by
  obtain ⟨⟨k, hk, hW⟩, h2⟩ := h
  have hm : ∀ {i S'}, opair i S' ∈ snoc W S ↔ opair i S' ∈ W ∨ i = k ∧ S' = S := opair_mem_snoc hW
  have hmono : ∀ {i S'}, StpW omega (succ omega) M (SetModel.sUnion M) (FinSeq M) N W i S' →
      StpW omega (succ omega) M (SetModel.sUnion M) (FinSeq M) N (snoc W S) i S' := by
    have h3 : ∀ {i S' : V}, (∃ j, j ∈ i ∧ opair j S' ∈ W) → ∃ j, j ∈ i ∧ opair j S' ∈ snoc W S :=
      fun ⟨j, hj, h⟩ => ⟨j, hj, hm.2 (.inl h)⟩
    rintro i S' ⟨h4, h5 | h5 | h5 | ⟨S₁, hS₁, S₂, hS₂, h5, h6, h7⟩ | ⟨S₁, hS₁, h5, h6⟩⟩
    · exact ⟨h4, .inl h5⟩
    · exact ⟨h4, .inr (.inl h5)⟩
    · exact ⟨h4, .inr (.inr (.inl h5))⟩
    · exact ⟨h4, .inr (.inr (.inr (.inl ⟨S₁, hS₁, S₂, hS₂, h3 h5, h3 h6, h7⟩)))⟩
    · exact ⟨h4, .inr (.inr (.inr (.inr ⟨S₁, hS₁, h3 h5, h6⟩)))⟩
  refine ⟨snoc W S, ⟨⟨_, succ_mem_omega hk, isFunc_snoc hW hS⟩, fun i hi S' hS' h3 => ?_⟩,
    fun S' hS' => ?_, ?_⟩
  · rcases hm.1 h3 with h3 | ⟨rfl, rfl⟩
    · exact hmono (h2 i hi S' hS' h3)
    · exact hmono (h1 _ hk hW)
  · obtain ⟨i, hi⟩ := mem_ran.1 hS'
    exact mem_ran.2 ⟨i, hm.2 (.inl hi)⟩
  · exact mem_ran.2 ⟨k, hm.2 (.inr ⟨rfl, rfl⟩)⟩

/-- Every definable set of finite sequences has a construction. -/
theorem exists_cstW (hN : ∀ c, c ∈ Vs (omega : V) → Sat M c ∈ N) (c : V) : c ∈ Vs (omega : V) →
    ∀ W, Cst M (SetModel.sUnion M) (FinSeq M) N W →
      ∃ W', Cst M (SetModel.sUnion M) (FinSeq M) N W' ∧ (∀ S', S' ∈ ran W → S' ∈ ran W') ∧
        Sat M c ∈ ran W' := by
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∀ W, Cst M (SetModel.sUnion M)
    (FinSeq M) N W →
    ∃ W', Cst M (SetModel.sUnion M) (FinSeq M) N W' ∧ (∀ S', S' ∈ ran W → S' ∈ ran W') ∧
      Sat M c ∈ ran W')
      (fun c ih hc W hW => ?_) c (by unfold CstW StpW SnocW; prove_def)
  have hV := isTrans_Vs (V := V) isOrd_omega
  have ih' := fun b hb => ih b hb (tc_subset hV (hV _ hc) b hb)
  have hr : ∀ {W S i}, IsFunc W i N → S ∈ ran W → ∃ j, j ∈ i ∧ opair j S ∈ W := fun hW hS => by
    obtain ⟨j, hj⟩ := mem_ran.1 hS
    exact ⟨j, (opair_mem_prod.1 (hW.1 _ hj)).1, hj⟩
  by_cases hsh : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i j, c = opair (succ ∅) (opair i j)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a
  · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨p, hp, h1⟩ := exists_index_mem_succ_omega M i
      obtain ⟨q, hq, h2⟩ := exists_index_mem_succ_omega M j
      refine hW.step (hN _ hc) fun _ _ _ => ⟨Sat_subset _ _,
        .inr (.inl ⟨p, hp, q, hq, fun t ht => ?_⟩)⟩
      rw [forall_sUnion_iff ht, mem_Sat_eq ht, h1 t ht, h2 t ht]
    · obtain ⟨p, hp, h1⟩ := exists_index_mem_succ_omega M i
      obtain ⟨q, hq, h2⟩ := exists_index_mem_succ_omega M j
      refine hW.step (hN _ hc) fun _ _ _ => ⟨Sat_subset _ _,
        .inr (.inr (.inl ⟨p, hp, q, hq, fun t ht => ?_⟩))⟩
      rw [mem_Sat_mem ht, h1 t ht, h2 t ht]
    · obtain ⟨W₁, h1, h2, h3⟩ := ih' a mem_tc_opair_left W hW
      obtain ⟨W₂, h4, h5, h6⟩ := ih' b mem_tc_opair_right W₁ h1
      obtain ⟨W₃, h7, h8, h9⟩ := h4.step (hN _ hc) fun i _ hi =>
        ⟨Sat_subset _ _, .inr (.inr (.inr (.inl
        ⟨_, hN a (hV _ hc |> fun h => tc_subset hV h a mem_tc_opair_left), _,
          hN b (hV _ hc |> fun h => tc_subset hV h b mem_tc_opair_right), hr hi (h5 _ h3), hr hi h6,
            fun t ht => mem_Sat_imp ht⟩)))⟩
      exact ⟨W₃, h7, fun S hS => h8 S (h5 S (h2 S hS)), h9⟩
    · obtain ⟨W₁, h1, h2, h3⟩ := ih' a mem_tc_opair W hW
      obtain ⟨W₃, h7, h8, h9⟩ := h1.step (hN _ hc) fun i _ hi =>
        ⟨Sat_subset _ _, .inr (.inr (.inr (.inr
        ⟨_, hN a (hV _ hc |> fun h => tc_subset hV h a mem_tc_opair), hr hi h3,
            fun t ht => (mem_Sat_all ht).trans (forall_snocW_iff ht).symm⟩)))⟩
      exact ⟨W₃, h7, fun S hS => h8 S (h2 S hS), h9⟩
  · have h0 : ∀ x, x ∉ Sat M c := fun x hx => hsh (shape_of_mem_Sat hx)
    exact hW.step (hN _ hc) fun _ _ _ => ⟨Sat_subset _ _, .inl h0⟩

theorem cstW_empty {o' U F : V} : CstW omega o' M U F N ∅ :=
  ⟨⟨∅, empty_mem_omega, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩,
    fun _ _ _ _ h => (notMem_empty _ h).elim⟩

/-- **`L_ω(X)` is closed under the set of the definable subsets**, if it contains `ω`. -/
theorem PDef_mem_Lv_omega {X : V} (hω : omega ∈ Lv X omega) (hM : M ∈ Lv X omega) :
    PDef M ∈ Lv X omega := by
  have hF := FinSeq_mem_Lv_omega hω hM
  have hU := sUnion_mem_Lv_omega hM
  have hω' : succ omega ∈ Lv X omega := by
    rw [succ]; exact union_mem_Lv_omega hω (upair_mem_Lv_omega hω hω)
  obtain ⟨n, hn, h1⟩ := exists_common_Lv ![M, omega, FinSeq M] fun i => by
    fin_cases i <;> assumption
  have hn1 := succ_mem_omega hn
  have hT := isTrans_Lv X n
  have hSat : ∀ c, c ∈ Vs (omega : V) → Sat M c ∈ Lv X (succ n) := fun c hc =>
    PDef_subset_Lv (isOrd_of_mem_omega hn) _ (Sat_mem_PDef hT (h1 0) (h1 1) (h1 2) hc)
  have hN := Lv_mem_omega (X := X) hn1
  obtain ⟨m, hm, h2⟩ := exists_FinSeq_subset hω hn1
  have hN' := Lv_mem_omega (X := X) hm
  have hsub : Lv X n ⊆ Lv X (succ n) := Lv_mono fun z hz => mem_succ.2 (.inl hz)
  have h1' : M ∈ Lv X n ∧ omega ∈ Lv X n ∧ FinSeq M ∈ Lv X n := ⟨h1 0, h1 1, h1 2⟩
  -- the definition of the set of the definable subsets
  have key : ∀ y : V, y ∈ PDef M ↔ (∀ x, x ∈ y → x ∈ M) ∧ ∃ W, W ∈ Lv X m ∧
      Cst M (SetModel.sUnion M) (FinSeq M) (Lv X (succ n)) W ∧ ∃ S, S ∈ Lv X (succ n) ∧
        (∃ i, i ∈ omega ∧ opair i S ∈ W) ∧
        ∃ s, s ∈ FinSeq M ∧ ∀ x, x ∈ M → (x ∈ y ↔ ∃ t, t ∈ FinSeq M ∧ SnocW omega t s x ∧
          t ∈ S) := fun y => by
    have h3 : ∀ {s S x : V}, s ∈ FinSeq M → x ∈ M →
      ((∃ t, t ∈ FinSeq M ∧ SnocW omega t s x ∧ t ∈ S) ↔ snoc s x ∈ S) :=
      fun hs hx => ⟨fun ⟨t, _, h, h'⟩ => (snocW_iff hs).1 h ▸ h',
        fun h => ⟨_, snoc_mem_FinSeq hs hx, (snocW_iff hs).2 rfl, h⟩⟩
    rw [mem_PDef]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨c, hc, s, hs, h⟩
      obtain ⟨W, hW, -, h4⟩ := exists_cstW hSat c hc ∅ cstW_empty
      obtain ⟨i, hi⟩ := mem_ran.1 h4
      obtain ⟨k, hk, hW'⟩ := hW.1
      refine ⟨W, h2 W (mem_FinSeq.2 ⟨k, hk, hW'⟩), hW, _, hSat c hc,
        ⟨i, mem_omega_subset hk _ (opair_mem_prod.1 (hW'.1 _ hi)).1, hi⟩, s, hs, fun x hx => ?_⟩
      rw [h x hx, h3 hs hx]
    · rintro ⟨W, -, hW, S, hS, ⟨i, hi, h4⟩, s, hs, h⟩
      obtain ⟨c, hc, rfl⟩ := hW.exists_code i hi S hS h4
      exact ⟨c, hc, s, hs, fun x hx => by rw [h x hx, h3 hs hx]⟩
  have hbd : PDef M ⊆ Lv X (succ (succ n)) := fun y hy => by
    obtain ⟨hyM, c, hc, s, hs, h⟩ := mem_PDef.1 hy
    refine PDef_subset_Lv (isOrd_of_mem_omega hn1) _ (mem_PDef_of_d0 (k := 5)
      (R := fun A c => c 5 ∈ c 0 ∧ ∃ t, t ∈ c 1 ∧ SnocW (c 2) t (c 3) (c 5) ∧ t ∈ c 4)
        (by d0_bounded)
      (isTrans_Lv X _) (c := ![M, FinSeq M, omega, s, Sat M c]) (fun i => ?_)
        (fun x hx => hsub x (hT _ h1'.1 x (hyM x hx))) fun x hx => ?_)
    · fin_cases i
      exacts [hsub _ h1'.1, hsub _ h1'.2.2, hsub _ h1'.2.1, hsub _ (hT _ h1'.2.2 _ hs), hSat c hc]
    · change _ ↔ x ∈ M ∧ ∃ t, t ∈ FinSeq M ∧ SnocW omega t s x ∧ t ∈ Sat M c
      constructor
      · intro hx
        exact ⟨hyM x hx, _, snoc_mem_FinSeq hs (hyM x hx), (snocW_iff hs).2 rfl,
          (h x (hyM x hx)).1 hx⟩
      · rintro ⟨hx, t, -, h3, h4⟩
        exact (h x hx).2 ((snocW_iff hs).1 h3 ▸ h4)
  refine mem_Lv_omega_of_d0 (k := 7) (R := fun A c => (∀ x, x ∈ c 7 → x ∈ c 2) ∧ ∃ W, W ∈ c 6 ∧
    CstW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) W ∧ ∃ S, S ∈ c 5 ∧ (∃ i, i ∈ c 0 ∧ opair i S ∈ W) ∧
      ∃ s, s ∈ c 4 ∧ ∀ x, x ∈ c 2 → (x ∈ c 7 ↔ ∃ t, t ∈ c 4 ∧ SnocW (c 0) t s x ∧ t ∈ S))
    (by unfold CstW StpW; d0_bounded)
    (c := ![omega, succ omega, M, SetModel.sUnion M, FinSeq M, Lv X (succ n), Lv X m]) (fun i => ?_)
      (succ_mem_omega hn1) hbd fun y _ => key y
  fin_cases i <;> assumption

end Constructions

/-! ### The levels over a set of reals depend only on its Wadge rank -/

section Reals

variable {V : Type u} [L.Structure V] [IsZF V] {A B β : V}

theorem sUnion_sUnion_sUnion_Rl : SetModel.sUnion (SetModel.sUnion
    (SetModel.sUnion (Rl V))) = omega := by
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨u, hu, hz⟩ := mem_sUnion.1 hz
    obtain ⟨p, hp, hu⟩ := mem_sUnion.1 hu
    obtain ⟨r, hr, hp⟩ := mem_sUnion.1 hp
    obtain ⟨m, n, hm, hn, rfl⟩ := mem_prod.1 ((mem_Rl.1 hr).1 p hp)
    rcases mem_upair.1 hu with rfl | rfl <;> rcases mem_upair.1 hz with rfl | rfl <;> assumption
  · have h1 := (mem_Rl.1 (cstR_mem (V := V) empty_mem_omega)).opair_app_mem hz
    exact mem_sUnion.2 ⟨_, mem_sUnion.2 ⟨_, mem_sUnion.2 ⟨_, cstR_mem empty_mem_omega, h1⟩,
      mem_upair.2 (.inl rfl)⟩,
      mem_upair.2 (.inl rfl)⟩

theorem left_mem_Lv_omega (A : V) : A ∈ Lv (opair A (Rl V)) omega ∧
    Rl V ∈ Lv (opair A (Rl V)) omega := by
  have h0 : tc (upair (opair A (Rl V)) (opair A (Rl V))) ⊆ Lv (opair A (Rl V)) omega :=
    fun x hx => mem_Lv.2 (.inl hx)
  have h1 := isTrans_Lv (opair A (Rl V)) omega
  have h2 : opair A (Rl V) ∈ Lv (opair A (Rl V)) omega :=
    h0 _ (subset_tc _ _ (mem_upair.2 (.inl rfl)))
  have h3 := h1 _ h2 (upair A (Rl V)) (mem_upair.2 (.inr rfl))
  exact ⟨h1 _ h3 _ (mem_upair.2 (.inl rfl)), h1 _ h3 _ (mem_upair.2 (.inr rfl))⟩

theorem omega_mem_Lv_omega (A : V) : omega ∈ Lv (opair A (Rl V)) omega := by
  have h := sUnion_mem_Lv_omega (sUnion_mem_Lv_omega (sUnion_mem_Lv_omega (left_mem_Lv_omega A).2))
  rwa [sUnion_sUnion_sUnion_Rl] at h

theorem exists_rdF₂ : ∃ φ : RF 2, ∀ (A : ZModel.{u}) (E : A) (c : Fin 2 → A), (∀ i, c i ∈ Rl A) →
    ((app (c 0) ∅ = ∅ ↔ cf (odd (c 0)) (c 1) ∈ E) ↔ φ.Real E c) :=
  (by prove_ur : UR fun (A : ZModel.{u}) E (c : Fin 2 → A) => app (c 0) ∅ = ∅ ↔
    cf (odd (c 0)) (c 1) ∈ E)

/-- The sets of reals that are Wadge reducible to `A` belong to `L_ω(A, ℝ)`. -/
theorem mem_Lv_omega_of_wLe (h : WLe B A) : B ∈ Lv (opair A (Rl V)) omega := by
  obtain ⟨a, ha, -, rfl⟩ := h.exists_rd
  obtain ⟨h1, h2⟩ := left_mem_Lv_omega A
  have h3 := omega_mem_Lv_omega A
  obtain ⟨n, hn, h4⟩ := mem_Lv_omega.1 h2
  have h5 := isTrans_Lv (opair A (Rl V)) n
  obtain ⟨φ, hφ⟩ := exists_rdF₂.{u}
  refine mem_Lv_omega_of_d0 (k := 4) (R := fun M c => c 4 ∈ c 0 ∧ φ.realV (c 0) (c 1) (c 2) fun i =>
    c (![3, 4] i))
    (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.realV φ ⟨_, fun _ _ => rfl⟩
      ⟨_, fun _ _ => rfl⟩
      ⟨_, fun _ _ => rfl⟩ fun i => ⟨_, fun _ _ => rfl⟩)) (c := ![Rl V, omega, A, a])
        (fun i => ?_) hn
        (fun x hx => h5 _ h4 x (rd_subset A a x hx)) fun x _ => ?_
  · fin_cases i
    exacts [h2, h3, h1, isTrans_Lv _ _ _ h2 _ ha]
  · change x ∈ rd A a ↔ x ∈ Rl V ∧ φ.realV (Rl V) omega A _
    rw [mem_rd]
    refine and_congr_right fun hx => ?_
    have h6 : ∀ i, (![a, x] : Fin 2 → V) i ∈ Rl V := fun i => by fin_cases i <;> assumption
    refine (hφ ⟨V⟩ A ![a, x] h6).trans ((RF.realV_iff (fun _ h => h) φ h6).symm.trans
      (iff_of_eq (congrArg _ ?_)))
    funext i; fin_cases i <;> rfl

theorem tc_mem_Lv_omega (hB : B ⊆ Rl V) (h : B ∈ Lv (opair A (Rl V)) omega) :
    tc (upair (opair B (Rl V)) (opair B (Rl V))) ∈ Lv (opair A (Rl V)) omega := by
  obtain ⟨-, h2⟩ := left_mem_Lv_omega A
  have h3 := omega_mem_Lv_omega A
  obtain ⟨T, hT⟩ : ∃ T, T = (Rl V ∪ (SetModel.sUnion (Rl V) ∪ (SetModel.sUnion
    (SetModel.sUnion (Rl V)) ∪ omega))) ∪
    (upair B (Rl V) ∪ (upair (upair B B) (upair B (Rl V)) ∪ upair (opair B (Rl V))
      (opair B (Rl V)))) := ⟨_, rfl⟩
  have hm : ∀ z : V, z ∈ T ↔ (z ∈ Rl V ∨ z ∈ SetModel.sUnion (Rl V) ∨
    z ∈ SetModel.sUnion (SetModel.sUnion (Rl V)) ∨
      z ∈ (omega : V)) ∨ (z = B ∨ z = Rl V) ∨ (z = upair B B ∨ z = upair B (Rl V)) ∨
        z = opair B (Rl V) := fun z => by
    rw [hT]; simp only [mem_union, mem_upair, or_self]
  have hTm : T ∈ Lv (opair A (Rl V)) omega := by
    have h4 := sUnion_mem_Lv_omega h2
    have h5 := upair_mem_Lv_omega h h2
    have h6 := opair_mem_Lv_omega h h2
    rw [hT]
    exact union_mem_Lv_omega (union_mem_Lv_omega h2 (union_mem_Lv_omega h4 (union_mem_Lv_omega
      (sUnion_mem_Lv_omega h4) h3))) (union_mem_Lv_omega h5 (union_mem_Lv_omega (upair_mem_Lv_omega
        (upair_mem_Lv_omega h h) h5) (upair_mem_Lv_omega h6 h6)))
  have htr : IsTrans T := fun y hy z hz => by
    rw [hm] at hy ⊢
    rcases hy with (hy | hy | hy | hy) | (rfl | rfl) | (rfl | rfl) | rfl
    · exact .inl (.inr (.inl (mem_sUnion.2 ⟨y, hy, hz⟩)))
    · exact .inl (.inr (.inr (.inl (mem_sUnion.2 ⟨y, hy, hz⟩))))
    · refine .inl (.inr (.inr (.inr ?_)))
      rw [← sUnion_sUnion_sUnion_Rl]; exact mem_sUnion.2 ⟨y, hy, hz⟩
    · exact .inl (.inr (.inr (.inr (mem_omega_subset hy z hz))))
    · exact .inl (.inl (hB z hz))
    · exact .inl (.inl hz)
    · exact .inr (.inl (.inl ((mem_upair.1 hz).elim id id)))
    · exact .inr (.inl (mem_upair.1 hz))
    · exact .inr (.inr (.inl (mem_upair.1 hz)))
  have h4 := isTrans_tc (upair (opair B (Rl V)) (opair B (Rl V)))
  have h5 : opair B (Rl V) ∈ tc (upair (opair B (Rl V)) (opair B (Rl V))) :=
    subset_tc _ _ (mem_upair.2 (.inl rfl))
  have h6 := h4 _ h5 (upair B (Rl V)) (mem_upair.2 (.inr rfl))
  have h7 := h4 _ h5 (upair B B) (mem_upair.2 (.inl rfl))
  have h8 := h4 _ h6 B (mem_upair.2 (.inl rfl))
  have h9 := h4 _ h6 (Rl V) (mem_upair.2 (.inr rfl))
  have h10 : ∀ {x z}, (∀ y, y ∈ x → y ∈ tc (upair (opair B (Rl V)) (opair B (Rl V)))) →
    z ∈ SetModel.sUnion x →
      z ∈ tc (upair (opair B (Rl V)) (opair B (Rl V))) := fun h hz =>
    let ⟨y, hy, hz⟩ := mem_sUnion.1 hz; h4 y (h y hy) _ hz
  rwa [show tc (upair (opair B (Rl V)) (opair B (Rl V))) = T from SetModel.ext fun z =>
    ⟨fun hz => ?_, fun hz => ?_⟩]
  · refine tc_subset htr (fun y hy => ?_) z hz
    rw [hm]; exact .inr (.inr (.inr ((mem_upair.1 hy).elim id id)))
  · rcases (hm z).1 hz with (hz | hz | hz | hz) | (rfl | rfl) | (rfl | rfl) | rfl
    · exact h4 _ h9 z hz
    · exact h10 (h4 _ h9) hz
    · exact h10 (fun y hy => h10 (h4 _ h9) hy) hz
    · rw [← sUnion_sUnion_sUnion_Rl] at hz
      exact h10 (fun y hy => h10 (fun y hy => h10 (h4 _ h9) hy) hy) hz
    all_goals assumption

/-- If `B` is Wadge reducible to `A`, then `L_ω(B, ℝ)` is contained in `L_ω(A, ℝ)`. -/
theorem Lv_omega_subset_of_wLe (hB : B ⊆ Rl V) (h : WLe B A) :
    Lv (opair B (Rl V)) omega ⊆ Lv (opair A (Rl V)) omega := by
  have h1 : ∀ n, n ∈ (omega : V) → Lv (opair B (Rl V)) n ∈ Lv (opair A (Rl V)) omega :=
    fun n hn => by
    refine omega_induction (P := fun n => Lv (opair B (Rl V)) n ∈ Lv (opair A (Rl V)) omega)
      (by prove_def) ?_
      (fun n hn ih => ?_) hn
    · rw [Lv_empty]; exact tc_mem_Lv_omega hB (mem_Lv_omega_of_wLe h)
    · rw [Lv_succ (isOrd_of_mem_omega hn)]; exact PDef_mem_Lv_omega (omega_mem_Lv_omega A) ih
  intro x hx
  obtain ⟨n, hn, hx⟩ := mem_Lv_omega.1 hx
  exact isTrans_Lv _ _ _ (h1 n hn) x hx

/-- **For `β ≥ ω` the level `L_β(A, ℝ)` depends only on the Wadge rank of `A`.** -/
theorem Lv_eq_of_wLe (hA : A ⊆ Rl V) (hB : B ⊆ Rl V) (h : WLe A B) (h' : WLe B A) (hβ : IsOrd β)
    (hω : omega ⊆ β) :
    Lv (opair A (Rl V)) β = Lv (opair B (Rl V)) β := by
  have h0 : Lv (opair A (Rl V)) omega = Lv (opair B (Rl V)) omega := SetModel.ext fun x =>
    ⟨Lv_omega_subset_of_wLe hA h x, Lv_omega_subset_of_wLe hB h' x⟩
  revert hω
  refine IsOrd.induction (P := fun β => omega ⊆ β → Lv (opair A (Rl V)) β = Lv (opair B (Rl V)) β)
    (fun β hβ ih hω => ?_) hβ
  have h1 : ∀ {X : V} x, x ∈ Lv X β ↔ x ∈ Lv X omega ∨ ∃ γ, γ ∈ β ∧ omega ⊆ γ ∧ x ∈ PDef (Lv X γ) :=
    fun {X} x => by
    constructor
    · intro hx
      rcases mem_Lv.1 hx with hx | ⟨γ, hγ, hx⟩
      · exact .inl (mem_Lv.2 (.inl hx))
      · rcases (hβ.mem hγ).mem_or_subset isOrd_omega with h2 | h2
        · exact .inl (mem_Lv.2 (.inr ⟨γ, h2, hx⟩))
        · exact .inr ⟨γ, hγ, h2, hx⟩
    · rintro (hx | ⟨γ, hγ, -, hx⟩)
      · exact Lv_mono hω x hx
      · exact mem_Lv.2 (.inr ⟨γ, hγ, hx⟩)
  refine SetModel.ext fun x => ?_
  rw [h1, h1, h0]
  exact or_congr_right (exists_congr fun γ => and_congr_right fun hγ => and_congr_right fun h2 => by
    rw [ih γ hγ h2])

end Reals

end DerivedModel
