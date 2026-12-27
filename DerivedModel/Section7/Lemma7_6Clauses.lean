module

public import SetModel

/-!
# `Σ¹₁` absoluteness for solutions of systems of clauses

The proof of Lemma 7.6 of J. R. Steel, *The derived model theorem*, uses that the existence of a
pair of filters with certain properties is a `Σ¹₁` statement about countable structures, and hence
absolute. The statement has the form "there is a set `R` that satisfies a countable set of clauses".

* A clause is a pair `(u, v)` of a finite set `u` and a set `v` of finite sets. The set `R`
  satisfies it if `u ⊆ R` implies `s ⊆ R` for some `s ∈ v`. `SatCl C R` says that `R` satisfies all
  the clauses in `C`.
* `SatX C 𝓡` is the same notion for a property `𝓡` of the elements of a model that need not be
  definable there. It describes the set `R` of an outer model (`satCl_iff_satX`).
* `EndEmb.exists_satCl`: if a countable set of clauses of a model `W` of ZFC has a solution in an
  outer model, then it has one in `W`. The solution is found from a branch of the tree of finite
  approximations.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V]

/-- The set `R` satisfies the clauses in `C`: for `(u, v) ∈ C` with `u ⊆ R` there is an `s ∈ v` with
`s ⊆ R`. -/
def SatCl [IsZF V] (C R : V) : Prop := ∀ u v, opair u v ∈ C → u ⊆ R → ∃ s, s ∈ v ∧ s ⊆ R

/-- The property `𝓡` satisfies the clauses in `C`. -/
def SatX [IsZF V] (C : V) (𝓡 : V → Prop) : Prop :=
  ∀ u v, opair u v ∈ C → (∀ x, x ∈ u → 𝓡 x) → ∃ s, s ∈ v ∧ ∀ x, x ∈ s → 𝓡 x

theorem UP.satCl : UP.{u} fun _ (c : Fin 2 → _) => SatCl (c 0) (c 1) := by
  unfold SatCl; prove_up

end Defs

section Outer

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

/-- A set `R` of an outer model satisfies the clauses in `C ∈ W` if and only if the property
`e x ∈ R` satisfies them. -/
theorem satCl_iff_satX {C : W} {R : U} : SatCl (e C) R ↔ SatX C fun x => e x ∈ R := by
  constructor
  · intro h u v huv hu
    obtain ⟨s, hs, h1⟩ := h (e u) (e v) (by rw [← e.map_opair]; exact e.mem_iff.2 huv)
      (e.forall_mem.2 hu)
    obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
    exact ⟨s, hs', fun x hx => h1 _ (e.mem_iff.2 hx)⟩
  · intro h u v huv hu
    obtain ⟨u, v, huv', rfl, rfl⟩ := e.opair_mem.1 huv
    obtain ⟨s, hs, h1⟩ := h u v huv' fun x hx => hu _ (e.mem_iff.2 hx)
    exact ⟨e s, e.mem_iff.2 hs, e.forall_mem.2 h1⟩

end Outer

section Absolute

/-- A finite subset of the union of an increasing sequence of sets is a subset of a member. -/
theorem exists_subset_of_fins {V : Type u} [L.Structure V] [IsZF V] {X f s : V}
    (hf : ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → n ⊆ m → app f n ⊆ app f m) (hs : s ∈ fins X)
    (h : ∀ x, x ∈ s → ∃ n, n ∈ (omega : V) ∧ x ∈ app f n) :
    ∃ n, n ∈ (omega : V) ∧ s ⊆ app f n := by
  refine fins_induction (P := fun s => (∀ x, x ∈ s → ∃ n, n ∈ (omega : V) ∧ x ∈ app f n) →
    ∃ n, n ∈ (omega : V) ∧ s ⊆ app f n) (fun _ => ⟨∅, empty_mem_omega, fun x hx =>
      (notMem_empty x hx).elim⟩) (fun s x _ _ ih h => ?_) hs (by prove_def) h
  obtain ⟨n, hn, h1⟩ := ih fun y hy => h y (mem_union.2 (.inl hy))
  obtain ⟨m, hm, h2⟩ := h x (mem_union.2 (.inr (by simp)))
  rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h3 | h3
  · refine ⟨m, hm, fun z hz => (mem_union.1 hz).elim
      (fun h4 => hf n m hn hm ((isOrd_of_mem_omega hm).1 _ h3) _ (h1 z h4))
      fun h4 => ?_⟩
    rw [mem_upair, or_self] at h4; exact h4 ▸ h2
  · refine ⟨n, hn, fun z hz => (mem_union.1 hz).elim (h1 z) fun h4 => ?_⟩
    rw [mem_upair, or_self] at h4; exact h4 ▸ hf m n hm hn h3 _ h2

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U]

/-- **`Σ¹₁` absoluteness for systems of clauses.** A countable set of clauses of `W` that has a
solution in an outer model `U` has a solution in `W`. The nodes of the tree of attempts are the
pairs `(k, s)` of a number `k` and a finite set `s`, and a successor `(k + 1, s')` of `(k, s)`
satisfies `s ⊆ s'` and treats the first `k` clauses for `s`. -/
theorem _root_.SetModel.EndEmb.exists_satCl (e : EndEmb W U) {C A : W} (hC : C ≼ᶜ omega)
    (hA : ∀ u v, opair u v ∈ C → u ∈ fins A ∧ v ⊆ fins A) {R : U} (hR : SatCl (e C) R) :
    ∃ R' : W, R' ⊆ A ∧ SatCl C R' := by
  by_cases hC0 : ∃ z, z ∈ C
  swap
  · exact ⟨∅, fun x hx => (notMem_empty x hx).elim, fun u v huv => (hC0 ⟨_, huv⟩).elim⟩
  obtain ⟨f, hf, hf'⟩ := exists_isEnumOf hC hC0
  -- the tree of attempts
  let St : W → W → W → Prop := fun c s s' => ∀ u v, c = opair u v → u ⊆ s → ∃ t, t ∈ v ∧ t ⊆ s'
  let D : W := prod omega (fins A)
  let r : W := sep (prod D D) fun z => pfst (pfst z) = succ (pfst (psnd z)) ∧
    psnd (psnd z) ⊆ psnd (pfst z) ∧
      ∀ j, j ∈ pfst (psnd z) → St (app f j) (psnd (psnd z)) (psnd (pfst z))
  have hr : ∀ k s k' s', opair (opair k' s') (opair k s) ∈ r ↔ (k ∈ (omega : W) ∧ s ∈ fins A) ∧
      s' ∈ fins A ∧ k' = succ k ∧ s ⊆ s' ∧ ∀ j, j ∈ k → St (app f j) s s' := fun k s k' s' => by
    rw [mem_sep]
    simp only [pfst_opair, psnd_opair, opair_mem_prod, D]
    exact ⟨fun ⟨⟨⟨_, h1⟩, h2⟩, h3, h4⟩ => ⟨h2, h1, h3, h4⟩, fun ⟨h2, h1, h3, h4⟩ =>
      ⟨⟨⟨h3 ▸ succ_mem_omega h2.1, h1⟩, h2⟩, h3, h4⟩⟩
  -- a finite part of a solution can be extended
  have hstep : ∀ k s, k ∈ (omega : W) → s ∈ fins A → e s ⊆ R → ∃ s', s' ∈ fins A ∧ e s' ⊆ R ∧ s ⊆ s' ∧
      ∀ j, j ∈ k → St (app f j) s s' := fun k s hk hs hsR => by
    have h1 : ∀ k', k' ∈ (omega : U) → k' ⊆ e omega → ∃ s', s' ∈ e (fins A) ∧ s' ⊆ R ∧ e s ⊆ s' ∧
        ∀ j, j ∈ k' → ∀ u v, app (e f) j = opair u v → u ⊆ e s → ∃ t, t ∈ v ∧ t ⊆ s' := by
      refine fun k' hk' => omega_induction (P := fun k' => k' ⊆ e omega → ∃ s', s' ∈ e (fins A) ∧
        s' ⊆ R ∧ e s ⊆ s' ∧ ∀ j, j ∈ k' → ∀ u v, app (e f) j = opair u v → u ⊆ e s →
          ∃ t, t ∈ v ∧ t ⊆ s') (by prove_def) ?_ (fun k' _ ih h2 => ?_) hk'
      · exact fun _ => ⟨e s, e.mem_iff.2 hs, hsR, Subset.refl _, fun j hj => (notMem_empty j hj).elim⟩
      obtain ⟨s', hs', h3, h4, h5⟩ := ih fun x hx => h2 x (mem_succ.2 (.inl hx))
      obtain ⟨j₀, hj₀, rfl⟩ := e.mem_map.1 (h2 k' (mem_succ.2 (.inr rfl)))
      by_cases h6 : ∃ u v, app (e f) (e j₀) = opair u v ∧ u ⊆ e s
      · obtain ⟨u, v, h6, h7⟩ := h6
        have h8 : opair u v ∈ e C := by
          rw [← h6, ← e.map_app, e.mem_iff]; exact hf.app_mem hj₀
        obtain ⟨t, ht, htR⟩ := hR u v h8 (Subset.trans h7 hsR)
        obtain ⟨u', v', huv, rfl, rfl⟩ := e.opair_mem.1 h8
        have h9 : t ∈ fins (e A) := by
          rw [← e.map_fins]; exact e.subset_iff.2 (hA u' v' huv).2 _ ht
        rw [e.map_fins] at hs' ⊢
        refine ⟨s' ∪ t, union_mem_fins hs' h9, fun x hx => (mem_union.1 hx).elim (h3 x) (htR x),
          fun x hx => mem_union.2 (.inl (h4 x hx)), fun j hj u v h10 h11 => ?_⟩
        rcases mem_succ.1 hj with hj | rfl
        · obtain ⟨t', h12, h13⟩ := h5 j hj u v h10 h11
          exact ⟨t', h12, fun x hx => mem_union.2 (.inl (h13 x hx))⟩
        · obtain ⟨-, rfl⟩ := opair_inj.1 (h6.symm.trans h10)
          exact ⟨t, ht, fun x hx => mem_union.2 (.inr hx)⟩
      · refine ⟨s', hs', h3, h4, fun j hj u v h10 h11 => ?_⟩
        rcases mem_succ.1 hj with hj | rfl
        · exact h5 j hj u v h10 h11
        · exact (h6 ⟨u, v, h10, h11⟩).elim
    obtain ⟨s', hs', h2, h3, h4⟩ := h1 (e k) (e.mem_omega_iff.2 hk)
      (e.subset_iff.2 (isOrd_omega.1 _ hk))
    obtain ⟨s', hs'', rfl⟩ := e.mem_map.1 hs'
    refine ⟨s', hs'', h2, e.subset_iff.1 h3, fun j hj u v h5 h6 => ?_⟩
    obtain ⟨t, ht, h7⟩ := h4 (e j) (e.mem_iff.2 hj) (e u) (e v)
      (by rw [← e.map_app, h5, e.map_opair]) (e.subset_iff.2 h6)
    obtain ⟨t, ht', rfl⟩ := e.mem_map.1 ht
    exact ⟨t, ht', e.subset_iff.1 h7⟩
  -- the tree has a branch in the outer model
  have hd : Desc (e r) := by
    by_contra hcon
    obtain ⟨c, hc⟩ := exists_collapse_of_not_desc hcon
    have key : ∀ ξ : U, ¬ ∃ y, y ∈ e D ∧ psnd y ⊆ R ∧ app c y = ξ := by
      refine mem_induction (by prove_def) fun ξ ih => ?_
      rintro ⟨y, hy, hyR, rfl⟩
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      obtain ⟨k, s, hk, hs, rfl⟩ := mem_prod.1 hy'
      rw [e.map_opair, psnd_opair] at hyR
      obtain ⟨s', hs', h1, h2⟩ := hstep k s hk hs hyR
      have h3 : opair (opair (succ k) s') (opair k s) ∈ r := (hr _ _ _ _).2 ⟨⟨hk, hs⟩, hs', rfl, h2⟩
      refine ih _ (hc _ (e (opair (succ k) s')) ?_) ⟨e (opair (succ k) s'), e.mem_iff.2
        (opair_mem_prod.2 ⟨succ_mem_omega hk, hs'⟩), ?_, rfl⟩
      · rw [← e.map_opair]; exact e.mem_iff.2 h3
      · rw [e.map_opair, psnd_opair]; exact h1
    exact key _ ⟨e (opair ∅ ∅), e.mem_iff.2 (opair_mem_prod.2 ⟨empty_mem_omega, empty_mem_fins A⟩), by
      rw [e.map_opair, psnd_opair, e.map_empty]; exact fun x hx => (notMem_empty x hx).elim, rfl⟩
  -- hence in `W`
  obtain ⟨g, hg, hg'⟩ := e.desc_iff.1 hd
  have h1 : ∀ n, n ∈ (omega : W) → ∃ k s, app g n = opair k s ∧ (k ∈ (omega : W) ∧ s ∈ fins A) ∧
      ∃ s', app g (succ n) = opair (succ k) s' ∧ s ⊆ s' ∧ ∀ j, j ∈ k → St (app f j) s s' :=
    fun n hn => by
      have h2 := hg' n hn
      obtain ⟨h3, h4⟩ := opair_mem_prod.1 ((mem_sep).1 h2).1
      obtain ⟨k', s', -, -, h5⟩ := mem_prod.1 h3
      obtain ⟨k, s, -, -, h6⟩ := mem_prod.1 h4
      rw [h5, h6] at h2
      obtain ⟨h7, -, rfl, h8, h9⟩ := (hr _ _ _ _).1 h2
      exact ⟨k, s, h6, h7, s', h5, h8, h9⟩
  let S : W := lam omega fun n => psnd (app g n)
  have hS : ∀ {n}, n ∈ (omega : W) → app S n = psnd (app g n) := fun hn => app_lam hn
  have hSs : ∀ n, n ∈ (omega : W) → app S n ⊆ app S (succ n) := fun n hn => by
    obtain ⟨k, s, h2, -, s', h3, h4, -⟩ := h1 n hn
    rw [hS hn, hS (succ_mem_omega hn), h2, h3, psnd_opair, psnd_opair]; exact h4
  have hSm : ∀ n m, n ∈ (omega : W) → m ∈ (omega : W) → n ⊆ m → app S n ⊆ app S m :=
    fun n m hn hm h => subset_of_omega (F := app S) (by prove_def) hSs hn hm h
  have hk : ∀ n, n ∈ (omega : W) → n ⊆ pfst (app g n) := by
    refine fun n hn => omega_induction (P := fun n => n ⊆ pfst (app g n)) (by prove_def)
      (fun x hx => (notMem_empty x hx).elim) (fun n hn ih => ?_) hn
    obtain ⟨k, s, h2, h3, s', h4, -⟩ := h1 n hn
    rw [h2, pfst_opair] at ih
    rw [h4, pfst_opair]
    have hkO := isOrd_of_mem_omega h3.1
    refine fun x hx => mem_succ.2 ?_
    rcases mem_succ.1 hx with hx | rfl
    · exact .inl (ih x hx)
    · exact ((isOrd_of_mem_omega hn).subset_iff hkO).1 ih
  have hSA : ∀ n, n ∈ (omega : W) → app S n ∈ fins A := fun n hn => by
    obtain ⟨k, s, h2, h3, -⟩ := h1 n hn
    rw [hS hn, h2, psnd_opair]; exact h3.2
  refine ⟨bigU omega (app S), fun x hx => ?_, fun u v huv hu => ?_⟩
  · obtain ⟨n, hn, h2⟩ := (mem_bigU (by prove_def)).1 hx
    exact fins_subset (hSA n hn) x h2
  obtain ⟨n, hn, h2⟩ := exists_subset_of_fins hSm (hA u v huv).1 fun x hx =>
    (mem_bigU (by prove_def)).1 (hu x hx)
  obtain ⟨j, hj, h3⟩ := hf' _ huv
  -- a stage at which the clause is treated
  obtain ⟨m, hm, hnm, hjm⟩ : ∃ m, m ∈ (omega : W) ∧ n ⊆ m ∧ j ∈ m := by
    have hjO := isOrd_of_mem_omega (succ_mem_omega hj)
    rcases (isOrd_of_mem_omega hn).mem_or_subset hjO with h | h
    · exact ⟨succ j, succ_mem_omega hj, hjO.1 _ h, mem_succ.2 (.inr rfl)⟩
    · exact ⟨n, hn, Subset.refl _, h _ (mem_succ.2 (.inr rfl))⟩
  obtain ⟨k, s, h4, -, s', h5, -, h6⟩ := h1 m hm
  have h7 := hk m hm
  rw [h4, pfst_opair] at h7
  have h8 := Subset.trans h2 (hSm n m hn hm hnm)
  rw [hS hm, h4, psnd_opair] at h8
  obtain ⟨t, ht, h9⟩ := h6 j (h7 j hjm) u v h3 h8
  refine ⟨t, ht, fun x hx => (mem_bigU (by prove_def)).2 ⟨succ m, succ_mem_omega hm, ?_⟩⟩
  rw [hS (succ_mem_omega hm), h5, psnd_opair]; exact h9 x hx

end Absolute

end DerivedModel
