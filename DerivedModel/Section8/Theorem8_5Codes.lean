module

public import DerivedModel.Section2.MeasureLemmas
public import SetModel.Suslin.SecondPeriodicity
public import SetModel.SetTheory.BrouwerKleene

/-!
# Codes of Lipschitz functions and safe amalgamations

This file supports the direction from right to left of Theorem 8.5 of J. R. Steel, *The derived model
theorem*, by the argument of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is homogeneous*,
Theorem 1.1. The number `encn x k` codes the finite sequence `x ↾ k`, and every number is such a code. A
real `σ` codes a Lipschitz function `σ*`.

* `lpa σ x`: the value `σ*(x)`. Its digit `k` is `σ(encn x (k + 1))`.
* `InDm N m`: the number `m` codes an element of the domain of `ρ*`, for a finite sequence `ρ` of length `N`.
  The empty sequence, with the code `∅`, always belongs to it. `IsEx N x e`: the real `x` leaves this domain
  at the digit `e`. `exists_isEx`, `IsEx.unique`.
* `embR N h y`: the value at `y` of the embedding that is given by the function `h` on the numbers. It changes
  only the digit at which `y` leaves the domain. `IsSh N h`: the function `h` is injective, with
  `i < h(i)` and `N ≤ h(i)`, so the embedding is safe for both players. `exists_isSh_pair`: there are two
  such functions with disjoint ranges.
* `mix N h d b`: the amalgamation. The code `b` is embedded by `embR N h`, and outside the range of the
  embedding the values are those of `d`. `lpa_mix_embR`, `lpa_mix_of_notMem`, `app_mix_low`,
  `app_mix_congr`. `mixF N H d B`: the same for a sequence of codes `B_i`, which are embedded by the functions
  `H_i` with pairwise disjoint ranges (`IsFam`, `exists_isFam`).
* `exists_isLip_fix`: a strategy of the second player from an equation for the answer.

Departure from the source: on p. 5 of the preprint the ranges of the embeddings form a partition of the values
at the digit at which a real leaves the domain of `ρ*`. Here the ranges are disjoint, and the values outside the
ranges are those of a default code, as in Claim 3 of the source.

## Reference

* D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is homogeneous*, in *Games, scales and
  Suslin cardinals: The Cabal Seminar, Volume I*. The page numbers in the files on Theorem 8.5 are those of the
  authors' preprint of December 2, 2002.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {N N' B B' H b b' d d' e e' h i j k m v v' x y σ σ' τ τ' : V}

/-! ### Numbers and codes -/

theorem subset_of_mem_nat (hk : k ∈ (omega : V)) (h : i ∈ k) : i ⊆ k := (isOrd_of_mem_omega hk).1 i h

theorem nat_subset_iff (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) : i ⊆ k ↔ i ∈ k ∨ i = k :=
  (isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hk)

theorem nat_mem_of_subset_of_mem (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) (h : i ⊆ j) (h' : j ∈ k) :
    i ∈ k := (isOrd_of_mem_omega hi).mem_of_subset_of_mem (isOrd_of_mem_omega hk) h h'

theorem nat_mem_or_subset (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) : i ∈ k ∨ k ⊆ i :=
  (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hk)

theorem succ_mem_succ_nat (hk : k ∈ (omega : V)) (h : i ∈ k) : succ i ∈ succ k :=
  ((isOrd_of_mem_omega (succ_mem_omega (mem_omega_of_mem hk h))).mem_succ_iff
    (isOrd_of_mem_omega hk)).2 fun _ hz => (mem_succ.1 hz).elim (subset_of_mem_nat hk h _) fun h1 => h1 ▸ h

theorem pr_mem_pr_right (hm : m ∈ (omega : V)) (hj : j ∈ (omega : V)) (h : i ∈ j) : pr m i ∈ pr m j := by
  have hi := mem_omega_of_mem hj h
  refine omega_induction (P := fun m => pr m i ∈ pr m j) (by prove_def) ?_ (fun m hm ih => ?_) hm
  · rw [pr_empty, pr_empty]; exact succ_mem_succ_nat (dbl_mem hj) (dbl_lt' hj h)
  · rw [pr_succ _ hm, pr_succ _ hm]; exact dbl_lt' (pr_mem hm hj) ih

theorem pr_mem_pr_left (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) (h : k ∈ m) : pr k i ∈ pr m i := by
  have key : ∀ m, m ∈ (omega : V) → pr m i ∈ pr (succ m) i := fun m hm => by
    rw [pr_succ _ hm]
    have h1 := pr_mem hm hi
    refine ((nat_subset_iff h1 (dbl_mem h1)).1 (subset_dbl h1)).resolve_right fun h2 => ?_
    obtain ⟨p, hp, h3⟩ := (omega_cases h1).resolve_left (pr_ne hm hi)
    rw [h3, dbl_succ hp] at h2
    have h4 : p = succ (dbl p) := succ_inj h2
    have h5 : p ∈ succ (dbl p) := mem_succ.2 ((nat_subset_iff hp (dbl_mem hp)).1 (subset_dbl hp))
    rw [← h4] at h5
    exact mem_irrefl p h5
  refine omega_induction (P := fun m => k ∈ m → pr k i ∈ pr m i) (by prove_def)
    (fun h => (notMem_empty _ h).elim) (fun m hm ih h => ?_) hm h
  rcases mem_succ.1 h with h | rfl
  · exact (isOrd_of_mem_omega (pr_mem (succ_mem_omega hm) hi)).trans (ih h) (key m hm)
  · exact key k hm

theorem pr_subset_pr (hm : m ∈ (omega : V)) (hj : j ∈ (omega : V)) (hk : k ⊆ m) (hi : i ⊆ j)
    (hk' : k ∈ (omega : V)) (hi' : i ∈ (omega : V)) : pr k i ⊆ pr m j := by
  refine Subset.trans (y := pr m i) ?_ ?_
  · rcases (nat_subset_iff hk' hm).1 hk with h | rfl
    · exact subset_of_mem_nat (pr_mem hm hi') (pr_mem_pr_left hm hi' h)
    · exact Subset.refl _
  · rcases (nat_subset_iff hi' hj).1 hi with h | rfl
    · exact subset_of_mem_nat (pr_mem hm hj) (pr_mem_pr_right hm hj h)
    · exact Subset.refl _

/-- Codes of finite sequences are monotone, and strictly monotone if one term increases. -/
theorem encn_mono (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hk : k ∈ (omega : V)) :
    (∀ i, i ∈ k → app x i ⊆ app y i) → encn x k ⊆ encn y k ∧
      ((∃ i, i ∈ k ∧ app x i ∈ app y i) → encn x k ∈ encn y k) := by
  refine omega_induction (P := fun k => (∀ i, i ∈ k → app x i ⊆ app y i) → encn x k ⊆ encn y k ∧
      ((∃ i, i ∈ k ∧ app x i ∈ app y i) → encn x k ∈ encn y k)) (by prove_def)
    (fun _ => ⟨by rw [encn_empty, encn_empty]; exact Subset.refl _,
      fun ⟨i, hi, _⟩ => (notMem_empty i hi).elim⟩) (fun k hk ih h => ?_) hk
  obtain ⟨h1, h2⟩ := ih fun i hi => h i (mem_succ.2 (.inl hi))
  have hxk := (mem_Rl.1 hx).app_mem hk
  have hyk := (mem_Rl.1 hy).app_mem hk
  have hex := encn_mem hx hk
  have hey := encn_mem hy hk
  rw [encn_succ _ hk, encn_succ _ hk]
  have h3 := h k (mem_succ.2 (.inr rfl))
  refine ⟨pr_subset_pr hey hyk h1 h3 hex hxk, fun ⟨i, hi, h4⟩ => ?_⟩
  rcases mem_succ.1 hi with hi | rfl
  · exact nat_mem_of_subset_of_mem (pr_mem hex hxk) (pr_mem hey hyk)
      (pr_subset_pr hex hyk (Subset.refl _) h3 hex hxk) (pr_mem_pr_left hey hyk (h2 ⟨i, hi, h4⟩))
  · exact nat_mem_of_subset_of_mem (pr_mem hex hxk) (pr_mem hey hyk)
      (pr_subset_pr hey hxk h1 (Subset.refl _) hex hxk) (pr_mem_pr_right hey hyk h4)

theorem encn_mem_encn_succ (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : encn x k ∈ encn x (succ k) := by
  rw [encn_succ _ hk]; exact (mem_pr (encn_mem hx hk) ((mem_Rl.1 hx).app_mem hk)).1

theorem encn_mem_encn (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : j ∈ k → encn x j ∈ encn x k := by
  refine omega_induction (P := fun k => j ∈ k → encn x j ∈ encn x k) (by prove_def)
    (fun h => (notMem_empty _ h).elim) (fun k hk ih h => ?_) hk
  have h1 := encn_mem_encn_succ hx hk
  rcases mem_succ.1 h with h | rfl
  · exact (isOrd_of_mem_omega (encn_mem hx (succ_mem_omega hk))).trans (ih h) h1
  · exact h1

theorem encn_subset_encn (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) (hj : j ∈ (omega : V)) (h : j ⊆ k) :
    encn x j ⊆ encn x k := by
  rcases (nat_subset_iff hj hk).1 h with h | rfl
  · exact subset_of_mem_nat (encn_mem hx hk) (encn_mem_encn hx hk h)
  · exact Subset.refl _

theorem digit_mem_encn (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) (hj : j ∈ k) : app x j ∈ encn x k := by
  have hjω := mem_omega_of_mem hk hj
  refine nat_mem_of_subset_of_mem ((mem_Rl.1 hx).app_mem hjω) (encn_mem hx hk)
    (Subset.refl _) ?_
  have h1 : app x j ∈ encn x (succ j) := by
    rw [encn_succ _ hjω]; exact (mem_pr (encn_mem hx hjω) ((mem_Rl.1 hx).app_mem hjω)).2
  exact encn_subset_encn hx hk (succ_mem_omega hjω)
    (fun z hz => (mem_succ.1 hz).elim (subset_of_mem_nat hk hj z) fun h => h ▸ hj) _ h1

theorem rst_real_iff (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hk : k ∈ (omega : V)) :
    rst x k = rst y k ↔ ∀ i, i ∈ k → app x i = app y i := by
  have h1 := mem_omega_subset hk
  refine ⟨fun h i hi => ?_, fun h => ((mem_Rl.1 hx).rst h1).ext ((mem_Rl.1 hy).rst h1) fun i hi => ?_⟩
  · rw [← (mem_Rl.1 hx).app_rst h1 hi, h, (mem_Rl.1 hy).app_rst h1 hi]
  · rw [(mem_Rl.1 hx).app_rst h1 hi, (mem_Rl.1 hy).app_rst h1 hi, h i hi]

/-! ### The Lipschitz function of a code -/

/-- The value `σ*(x)` of the Lipschitz function with the code `σ`. -/
noncomputable def lpa (σ x : V) : V := lam omega fun k => app σ (encn x (succ k))

@[defn] protected theorem DT.lpa {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => lpa (f c) (g c) := by unfold DerivedModel.lpa; prove_def

theorem app_lpa (σ x : V) (hk : k ∈ (omega : V)) : app (lpa σ x) k = app σ (encn x (succ k)) := app_lam hk

theorem lpa_mem (hσ : σ ∈ Rl V) (hx : x ∈ Rl V) : lpa σ x ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]; exact (mem_Rl.1 hσ).app_mem (encn_mem hx (succ_mem_omega hk)))

/-- The digit `k` of `σ*(x)` depends on the digits of `x` up to `k`. -/
theorem app_lpa_congr (hk : k ∈ (omega : V)) (h : ∀ i, i ∈ succ k → app x i = app y i) :
    app (lpa σ x) k = app (lpa σ y) k := by
  rw [app_lpa _ _ hk, app_lpa _ _ hk, encn_congr' (succ_mem_omega hk) h]

theorem lpa_eq_lip (hx : x ∈ Rl V) : lpa σ x = lip (sgc V) σ x :=
  (isFn_lam _).ext (isFn_lam _) fun k hk => by
    change app (lpa σ x) k = _
    rw [app_lpa _ _ hk, app_lip hk, app_sgc hx hk]

/-! ### The domain of a finite code -/

/-- The number `m` codes an element of the domain of `ρ*`, if the finite sequence `ρ` has length `N`. -/
def InDm (N m : V) : Prop := m = ∅ ∨ m ∈ N

@[defn] protected theorem DP.inDm {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => InDm (f c) (g c) := by unfold DerivedModel.InDm; prove_def

theorem InDm.of_subset (h : InDm N m) (hN : N ∈ (omega : V)) (hm : m ∈ (omega : V)) (hj : j ∈ (omega : V))
    (hjm : j ⊆ m) : InDm N j := by
  rcases h with rfl | h
  · exact .inl (SetModel.ext fun z => ⟨hjm z, fun hz => (notMem_empty z hz).elim⟩)
  · exact .inr (nat_mem_of_subset_of_mem hj hN hjm h)

theorem InDm.mono (h : InDm N m) (hN : N ⊆ N') : InDm N' m := h.imp_right (hN m)

theorem inDm_encn_succ (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) :
    InDm N (encn x (succ k)) ↔ encn x (succ k) ∈ N :=
  or_iff_right (by rw [encn_succ _ hk]; exact pr_ne (encn_mem hx hk) ((mem_Rl.1 hx).app_mem hk))

/-- The real `x` leaves the domain at the digit `e`. -/
def IsEx (N x e : V) : Prop := e ∈ (omega : V) ∧ InDm N (encn x e) ∧ ¬ InDm N (encn x (succ e))

@[defn] protected theorem DP.isEx {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsEx (f c) (g c) (h c) := by unfold DerivedModel.IsEx; prove_def

theorem exists_isEx (hN : N ∈ (omega : V)) (hx : x ∈ Rl V) : ∃ e, IsEx N x e := by
  have h0 : succ N ∈ (omega : V) ∧ ¬ InDm N (encn x (succ N)) := by
    refine ⟨succ_mem_omega hN, fun h => ?_⟩
    have h1 := (inDm_encn_succ hx hN).1 h
    exact mem_irrefl N ((isOrd_of_mem_omega hN).trans
      (subset_encn hx (succ_mem_omega hN) N (mem_succ.2 (.inr rfl))) h1)
  obtain ⟨k, hk, ⟨hkω, h1⟩, h2⟩ := (isOrd_of_mem_omega h0.1).exists_least
    (P := fun k => k ∈ (omega : V) ∧ ¬ InDm N (encn x k)) h0
  rcases omega_cases hkω with rfl | ⟨e, he, rfl⟩
  · exact (h1 (.inl (encn_empty x))).elim
  · exact ⟨e, he, not_not.1 fun h3 => h2 e (mem_succ.2 (.inr rfl)) ⟨he, h3⟩, h1⟩

theorem IsEx.dm (h : IsEx N x e) (hN : N ∈ (omega : V)) (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) :
    InDm N (encn x k) ↔ k ⊆ e := by
  refine ⟨fun h1 => (nat_mem_or_subset h.1 hk).resolve_left fun h2 => h.2.2 ?_, fun h1 => ?_⟩
  · refine h1.of_subset hN (encn_mem hx hk) (encn_mem hx (succ_mem_omega h.1))
      (encn_subset_encn hx hk (succ_mem_omega h.1) fun z hz => ?_)
    exact (mem_succ.1 hz).elim (subset_of_mem_nat hk h2 z) fun h => h ▸ h2
  · exact h.2.1.of_subset hN (encn_mem hx h.1) (encn_mem hx hk) (encn_subset_encn hx h.1 hk h1)

theorem IsEx.unique (h : IsEx N x e) (h' : IsEx N x e') (hN : N ∈ (omega : V)) (hx : x ∈ Rl V) :
    e = e' :=
  Subset.antisymm ((h'.dm hN hx h.1).1 h.2.1) ((h.dm hN hx h'.1).1 h'.2.1)

theorem IsEx.congr (h : IsEx N x e) (h1 : ∀ i, i ∈ succ e → app x i = app y i) : IsEx N y e := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [← encn_congr' h.1 fun i hi => h1 i (mem_succ.2 (.inl hi))]; exact h.2.1
  · rw [← encn_congr' (succ_mem_omega h.1) h1]; exact h.2.2

/-! ### Safe embeddings -/

/-- The function `h` on the numbers is injective, with `i < h(i)` and `N ≤ h(i)` for all `i`. -/
structure IsSh (N h : V) : Prop where
  func : IsFunc h omega omega
  inj : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → app h i = app h j → i = j
  lt : ∀ i, i ∈ (omega : V) → i ∈ app h i
  le : ∀ i, i ∈ (omega : V) → N ⊆ app h i

open Classical in
/-- The digit `k` of the value at `y` of the embedding that is given by `h`. -/
noncomputable def embD (N h y k : V) : V := if IsEx N y k then app h (app y k) else app y k

open Classical in
@[defn] protected theorem DT.embD {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => embD (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.embD; exact .ite (by prove_def) (by prove_def) (by prove_def)

/-- The value at `y` of the embedding over a finite code of length `N` that is given by `h`: the digit at
which `y` leaves the domain is changed by `h`. -/
noncomputable def embR (N h y : V) : V := lam omega (embD N h y)

@[defn] protected theorem DT.embR {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => embR (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.embR; prove_def

theorem app_emb_of_isEx (h : V) (he : IsEx N y e) : app (embR N h y) e = app h (app y e) := by
  rw [embR, app_lam he.1, embD, ite_eq_left he]

theorem app_emb_of_ne (h : V) (hN : N ∈ (omega : V)) (hy : y ∈ Rl V) (he : IsEx N y e)
    (hk : k ∈ (omega : V)) (hke : k ≠ e) : app (embR N h y) k = app y k := by
  rw [embR, app_lam hk, embD, ite_eq_right fun h1 => hke (h1.unique he hN hy)]

theorem embR_mem (hh : IsFunc h omega omega) (hy : y ∈ Rl V) : embR N h y ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
    have h1 := (mem_Rl.1 hy).app_mem hk
    rw [app_lam hk, embD]
    split_ifs
    · exact hh.app_mem h1
    · exact h1)

section Shift

variable (hN : N ∈ (omega : V)) (hh : IsSh N' h)
include hN hh

theorem IsEx.embR (he : IsEx N y e) (hy : y ∈ Rl V) : IsEx N (embR N h y) e := by
  have h1 := embR_mem (N := N) hh.func hy
  refine ⟨he.1, ?_, fun h2 => he.2.2 ?_⟩
  · rw [encn_congr' (y := y) he.1 fun i hi => app_emb_of_ne h hN hy he (mem_omega_of_mem he.1 hi)
      fun h => mem_irrefl e (h ▸ hi)]
    exact he.2.1
  · have hs := succ_mem_omega he.1
    refine h2.of_subset hN (encn_mem h1 hs) (encn_mem hy hs) ((encn_mono hy h1 hs) fun i hi => ?_).1
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_emb_of_ne h hN hy he (mem_omega_of_mem he.1 hi) fun h => mem_irrefl e (h ▸ hi)]
      exact Subset.refl _
    · rw [app_emb_of_isEx h he]
      have h3 := (mem_Rl.1 hy).app_mem he.1
      exact subset_of_mem_nat (hh.func.app_mem h3) (hh.lt _ h3)

/-- After the exit the code of the image is larger. -/
theorem encn_mem_encn_embR (he : IsEx N y e) (hy : y ∈ Rl V) (hk : k ∈ (omega : V)) (hek : e ∈ k) :
    encn y k ∈ encn (DerivedModel.embR N h y) k := by
  have h1 : ∀ i, i ∈ (omega : V) → app y i ⊆ app (DerivedModel.embR N h y) i := fun i hi => by
    by_cases h2 : i = e
    · subst h2
      rw [app_emb_of_isEx h he]
      have h3 := (mem_Rl.1 hy).app_mem hi
      exact subset_of_mem_nat (hh.func.app_mem h3) (hh.lt _ h3)
    · rw [app_emb_of_ne h hN hy he hi h2]; exact Subset.refl _
  refine ((encn_mono hy (embR_mem hh.func hy) hk) fun i hi => h1 i (mem_omega_of_mem hk hi)).2 ⟨e, hek, ?_⟩
  rw [app_emb_of_isEx h he]; exact hh.lt _ ((mem_Rl.1 hy).app_mem he.1)

/-- The digits of the image after the exit determine the digits of the argument. -/
theorem embR_inj_on {y' : V} (hy : y ∈ Rl V) (hy' : y' ∈ Rl V) (he : IsEx N y e) (hk : k ∈ (omega : V))
    (hek : e ∈ k) (h1 : ∀ i, i ∈ k → app (DerivedModel.embR N h y) i = app (DerivedModel.embR N h y') i) :
    IsEx N y' e ∧ ∀ i, i ∈ k → app y i = app y' i := by
  obtain ⟨e', he'⟩ := exists_isEx hN hy'
  have h2 := (he.embR hN hh hy).congr (y := DerivedModel.embR N h y') fun i hi =>
    h1 i ((mem_succ.1 hi).elim (fun h => subset_of_mem_nat hk hek i h) fun h => h ▸ hek)
  obtain rfl := h2.unique (he'.embR hN hh hy') hN (embR_mem hh.func hy')
  refine ⟨he', fun i hi => ?_⟩
  have hi' := mem_omega_of_mem hk hi
  have h3 := h1 i hi
  by_cases h4 : i = e
  · subst h4
    rw [app_emb_of_isEx h he, app_emb_of_isEx h he'] at h3
    exact hh.inj _ _ ((mem_Rl.1 hy).app_mem hi') ((mem_Rl.1 hy').app_mem hi') h3
  · rwa [app_emb_of_ne h hN hy he hi' h4, app_emb_of_ne h hN hy' he' hi' h4] at h3

omit hN in
/-- The embedding is a Lipschitz function. -/
theorem isLip_embR : IsLip (lam (Rl V) (DerivedModel.embR N h)) := by
  refine isLip_of_digits ((isFn_lam _).isFunc fun y hy => by rw [app_lam hy]; exact embR_mem hh.func hy)
    fun y y' k hy hy' hk h1 => ?_
  have h2 := (rst_real_iff hy hy' (succ_mem_omega hk)).1 h1
  rw [app_lam hy, app_lam hy', DerivedModel.embR, DerivedModel.embR, app_lam hk, app_lam hk, embD, embD,
    h2 k (mem_succ.2 (.inr rfl))]
  have h3 : IsEx N y k ↔ IsEx N y' k := ⟨fun h => h.congr h2, fun h => h.congr fun i hi => (h2 i hi).symm⟩
  by_cases h4 : IsEx N y k
  · rw [ite_eq_left h4, ite_eq_left (h3.1 h4)]
  · rw [ite_eq_right h4, ite_eq_right fun h => h4 (h3.2 h)]

end Shift

/-- There are two functions of this kind with disjoint ranges. -/
theorem exists_isSh_pair (hN : N ∈ (omega : V)) : ∃ h h' : V, IsSh N h ∧ IsSh N h' ∧
    ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → app h i ≠ app h' j := by
  have hm : ∀ {m}, m ∈ (omega : V) → adn N m ∈ (omega : V) := fun hm => adn_mem hN hm
  have h1 : ∀ {m}, m ∈ (omega : V) → m ⊆ adn N m := fun {m} hm' => by
    refine omega_induction (P := fun m => m ⊆ adn N m) (by prove_def)
      (fun z hz => (notMem_empty z hz).elim) (fun m hm' ih z hz => ?_) hm'
    rw [adn_succ _ hm']
    rcases mem_succ.1 hz with h | rfl
    · exact mem_succ.2 (.inl (ih z h))
    · exact mem_succ.2 ((nat_subset_iff hm' (hm hm')).1 ih)
  have h2 : ∀ {i j}, j ∈ (omega : V) → i ∈ j → adn N i ∈ adn N j := fun {i j} hj hi => by
    refine omega_induction (P := fun j => i ∈ j → adn N i ∈ adn N j) (by prove_def)
      (fun h => (notMem_empty _ h).elim) (fun j hj ih h => ?_) hj hi
    rw [adn_succ _ hj]
    exact mem_succ.2 ((mem_succ.1 h).imp ih fun h => congrArg (adn N) h)
  have h3 : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) → succ (adn N i) = succ (adn N j) → i = j :=
    fun {i j} hi hj h => by
      have h4 := succ_inj h
      rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega hj) with h5 | h5 | h5
      · exact (mem_irrefl _ (h4 ▸ h2 hj h5)).elim
      · exact h5
      · exact (mem_irrefl _ (h4 ▸ h2 hi h5)).elim
  have h4 : ∀ a : V → V, (DT fun c : Fin 1 → V => a (c 0)) → (∀ i, i ∈ (omega : V) → a i ∈ (omega : V)) →
      (∀ i, i ∈ (omega : V) → i ⊆ a i) → (∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → a i = a j → i = j) →
      IsSh N (lam omega fun i => succ (adn N (a i))) ∧
        ∀ i, i ∈ (omega : V) → app (lam omega fun i => succ (adn N (a i))) i = succ (adn N (a i)) := by
    intro a ha ha1 ha2 ha3
    have ha' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a (f c) :=
      fun hf => ha.subst (t := fun _ => _) fun _ => hf
    have h5 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => succ (adn N (a i))) i = succ (adn N (a i)) :=
      fun i hi => app_lam hi
    refine ⟨⟨(isFn_lam _).isFunc fun i hi => ?_, fun i j hi hj h => ?_, fun i hi => ?_, fun i hi => ?_⟩, h5⟩
    · rw [h5 i hi]; exact succ_mem_omega (hm (ha1 i hi))
    · rw [h5 i hi, h5 j hj] at h; exact ha3 i j hi hj (h3 (ha1 i hi) (ha1 j hj) h)
    · rw [h5 i hi]
      exact mem_succ.2 ((nat_subset_iff hi (hm (ha1 i hi))).1 (Subset.trans (ha2 i hi) (h1 (ha1 i hi))))
    · rw [h5 i hi]; exact fun z hz => mem_succ.2 (.inl (subset_adn N (ha1 i hi) z hz))
  obtain ⟨h5, h6⟩ := h4 dbl (by prove_def) (fun i => dbl_mem) (fun i => subset_dbl) fun i j => dbl_inj
  obtain ⟨h7, h8⟩ := h4 (fun i => succ (dbl i)) (by prove_def) (fun i hi => succ_mem_omega (dbl_mem hi))
    (fun i hi z hz => mem_succ.2 (.inl (subset_dbl hi z hz))) fun i j hi hj h => dbl_inj hi hj (succ_inj h)
  refine ⟨_, _, h5, h7, fun i j hi hj h => ?_⟩
  rw [h6 i hi, h8 j hj] at h
  exact dbl_ne hi hj (h3 (dbl_mem hi) (succ_mem_omega (dbl_mem hj)) h)

/-! ### Amalgamations -/

/-- The digit `j` of the amalgamation is the digit `v` of the embedded code `b`. -/
def MixP (N h b j v : V) : Prop := ∃ y k, y ∈ Rl V ∧ k ∈ (omega : V) ∧ ¬ InDm N (encn y (succ k)) ∧
  j = encn (embR N h y) (succ k) ∧ v = app b (encn y (succ k))

@[defn] protected theorem DP.mixP {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => MixP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.MixP; prove_def

open Classical in
/-- The digit `j` of the amalgamation. -/
noncomputable def mxd (N h d b j : V) : V :=
  if ∃ v, MixP N h b j v then sUnion (sep omega (MixP N h b j)) else app d j

open Classical in
@[defn] protected theorem DT.mxd {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => mxd (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.mxd; exact .ite (by prove_def) (by prove_def) (by prove_def)

/-- **The amalgamation** over a finite code of length `N`. The code `b` is embedded by `embR N h`, and the
values outside the range of the embedding are those of `d`. -/
noncomputable def mix (N h d b : V) : V := lam omega (mxd N h d b)

@[defn] protected theorem DT.mix {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => mix (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.mix; prove_def

section Mix

variable (hN : N ∈ (omega : V)) (hh : IsSh N' h)
include hN hh

theorem app_mix_of_mixP {v : V} (hb : b ∈ Rl V) (h1 : MixP N h b j v) : app (mix N h d b) j = v := by
  obtain ⟨y, k, hy, hk, h2, rfl, rfl⟩ := id h1
  have hk' := succ_mem_omega hk
  have hy' := embR_mem (N := N) hh.func hy
  rw [mix, app_lam (encn_mem hy' hk'), mxd, ite_eq_left ⟨_, h1⟩]
  refine SetModel.ext fun z => mem_sUnion.trans ⟨fun ⟨w, hw, hz⟩ => ?_, fun hz =>
    ⟨_, (mem_sep).2 ⟨(mem_Rl.1 hb).app_mem (encn_mem hy hk'), h1⟩, hz⟩⟩
  obtain ⟨-, x, m, hx, hm, h3, h4, rfl⟩ := (mem_sep).1 hw
  obtain ⟨h5, h6⟩ := encn_inj hy' (embR_mem hh.func hx) hk' (succ_mem_omega hm) h4
  obtain rfl := succ_inj h5
  obtain ⟨e, he⟩ := exists_isEx hN hy
  have hek : e ∈ succ k := (nat_mem_or_subset he.1 hk').resolve_right fun h7 => h2 ((he.dm hN hy hk').2 h7)
  have h7 := (embR_inj_on hN hh hy hx he hk' hek
    ((rst_real_iff hy' (embR_mem hh.func hx) hk').1 h6)).2
  rwa [encn_congr' hk' h7]

omit hN hh in
theorem app_mix_of_not (hj : j ∈ (omega : V)) (h1 : ¬ ∃ v, MixP N h b j v) :
    app (mix N h d b) j = app d j := by
  rw [mix, app_lam hj, mxd, ite_eq_right h1]

theorem mix_mem (hd : d ∈ Rl V) (hb : b ∈ Rl V) : mix N h d b ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun j hj => by
    change app (mix N h d b) j ∈ _
    by_cases h1 : ∃ v, MixP N h b j v
    · obtain ⟨v, h1⟩ := h1
      rw [app_mix_of_mixP hN hh hb h1]
      obtain ⟨y, k, hy, hk, -, -, rfl⟩ := h1
      exact (mem_Rl.1 hb).app_mem (encn_mem hy (succ_mem_omega hk))
    · rw [app_mix_of_not hj h1]; exact (mem_Rl.1 hd).app_mem hj)

/-- The first `N'` digits of the amalgamation are those of `d`. -/
theorem app_mix_low (hN' : N' ∈ (omega : V)) (hj : j ∈ N') : app (mix N h d b) j = app d j := by
  refine app_mix_of_not (mem_omega_of_mem hN' hj) ?_
  rintro ⟨-, y, k, hy, hk, h2, rfl, -⟩
  obtain ⟨e, he⟩ := exists_isEx hN hy
  have hk' := succ_mem_omega hk
  have hek : e ∈ succ k := (nat_mem_or_subset he.1 hk').resolve_right fun h7 => h2 ((he.dm hN hy hk').2 h7)
  have h3 := digit_mem_encn (embR_mem (N := N) hh.func hy) hk' hek
  rw [app_emb_of_isEx h he] at h3
  have h4 := hh.le _ ((mem_Rl.1 hy).app_mem he.1) _ ((isOrd_of_mem_omega hN').trans h3 hj)
  exact mem_irrefl _ h4

/-- The amalgamation along the embedding is the embedded code. -/
theorem lpa_mix_embR (hN' : N' ∈ (omega : V)) (hNN : N ⊆ N') (hb : b ∈ Rl V)
    (hdb : ∀ i, i ∈ N → app d i = app b i) (hy : y ∈ Rl V) :
    lpa (mix N h d b) (embR N h y) = lpa b y :=
  (isFn_lam _).ext (isFn_lam _) fun k hk => by
    change app (lpa (mix N h d b) (embR N h y)) k = app (lpa b y) k
    have hk' := succ_mem_omega hk
    rw [app_lpa _ _ hk, app_lpa _ _ hk]
    by_cases h1 : InDm N (encn y (succ k))
    · obtain ⟨e, he⟩ := exists_isEx hN hy
      have h2 := (he.dm hN hy hk').1 h1
      have h3 : encn (embR N h y) (succ k) = encn y (succ k) := encn_congr' hk' fun i hi =>
        app_emb_of_ne h hN hy he (mem_omega_of_mem hk' hi) fun h4 => mem_irrefl e (h2 e (h4 ▸ hi))
      have h4 := (inDm_encn_succ hy hk).1 h1
      rw [h3, app_mix_low hN hh hN' (hNN _ h4), hdb _ h4]
    · exact app_mix_of_mixP hN hh hb ⟨y, k, hy, hk, h1, rfl, rfl⟩

/-- The amalgamation outside the range of the embedding. -/
theorem lpa_mix_of_notMem (hx : x ∈ Rl V) (h1 : ∀ y, y ∈ Rl V → embR N h y ≠ x) :
    lpa (mix N h d b) x = lpa d x :=
  (isFn_lam _).ext (isFn_lam _) fun k hk => by
    change app (lpa (mix N h d b) x) k = app (lpa d x) k
    have hk' := succ_mem_omega hk
    rw [app_lpa _ _ hk, app_lpa _ _ hk]
    refine app_mix_of_not (encn_mem hx hk') ?_
    rintro ⟨-, y, m, hy, hm, h2, h3, -⟩
    have hy' := embR_mem (N := N) hh.func hy
    obtain ⟨h4, h5⟩ := encn_inj hx hy' hk' (succ_mem_omega hm) h3
    obtain rfl := succ_inj h4
    replace h5 := (rst_real_iff hx hy' hk').1 h5
    obtain ⟨e, he⟩ := exists_isEx hN hy
    have hek : e ∈ succ k := (nat_mem_or_subset he.1 hk').resolve_right fun h7 => h2 ((he.dm hN hy hk').2 h7)
    -- the real `x` with the digit `e` of `y`
    obtain ⟨z, hz, h6⟩ := exists_fn_of_unique (R := fun i v => (i = e ∧ v = app y e) ∨ (i ≠ e ∧ v = app x i))
      (omega : V) (fun i _ => (em (i = e)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩)
      (fun i _ v v' h7 h8 => by
        rcases h7 with ⟨h7, rfl⟩ | ⟨h7, rfl⟩ <;> rcases h8 with ⟨h8, rfl⟩ | ⟨h8, rfl⟩
        exacts [rfl, (h8 h7).elim, (h7 h8).elim, rfl]) (by prove_def)
    have h7 : app z e = app y e := ((h6 e he.1).resolve_right fun h => h.1 rfl).2
    have h8 : ∀ i, i ∈ (omega : V) → i ≠ e → app z i = app x i := fun i hi hie =>
      ((h6 i hi).resolve_left fun h => hie h.1).2
    have hzR : z ∈ Rl V := mem_Rl.2 (hz.isFunc fun i hi => by
      by_cases h9 : i = e
      · rw [h9, h7]; exact (mem_Rl.1 hy).app_mem he.1
      · rw [h8 i hi h9]; exact (mem_Rl.1 hx).app_mem hi)
    have h9 : IsEx N z e := he.congr fun i hi => by
      have hi' := mem_omega_of_mem (succ_mem_omega he.1) hi
      by_cases h10 : i = e
      · rw [h10, h7]
      · rw [h8 i hi' h10, h5 i ((mem_succ.1 hi).elim (fun h => subset_of_mem_nat hk' hek i h)
          fun h => (h10 h).elim), app_emb_of_ne h hN hy he hi' h10]
    refine h1 z hzR (Rl_ext (embR_mem hh.func hzR) hx fun i hi => ?_)
    by_cases h10 : i = e
    · subst h10
      rw [app_emb_of_isEx h h9, h7, h5 i hek, app_emb_of_isEx h he]
    · rw [app_emb_of_ne h hN hzR h9 hi h10, h8 i hi h10]

/-- **The digits of the amalgamation.** The digit `j` depends on the digit `j` of `d` and on the digits of
the embedded code `b` before `j`. -/
theorem app_mix_congr (hb : b ∈ Rl V) (hb' : b' ∈ Rl V) (hj : j ∈ (omega : V))
    (h1 : app d j = app d' j) (h2 : ∀ i, i ∈ j → app b i = app b' i) :
    app (mix N h d b) j = app (mix N h d' b') j := by
  by_cases h3 : ∃ v, MixP N h b j v
  · obtain ⟨v, h3⟩ := h3
    rw [app_mix_of_mixP hN hh hb h3]
    obtain ⟨y, k, hy, hk, h4, h5, rfl⟩ := h3
    rw [app_mix_of_mixP hN hh hb' ⟨y, k, hy, hk, h4, h5, rfl⟩]
    have hk' := succ_mem_omega hk
    obtain ⟨e, he⟩ := exists_isEx hN hy
    have hek : e ∈ succ k := (nat_mem_or_subset he.1 hk').resolve_right fun h7 => h4 ((he.dm hN hy hk').2 h7)
    exact h2 _ (h5 ▸ encn_mem_encn_embR hN hh he hy hk' hek)
  · rw [app_mix_of_not hj h3, app_mix_of_not hj fun ⟨_, y, k, hy, hk, h4, h5, _⟩ =>
      h3 ⟨_, y, k, hy, hk, h4, h5, rfl⟩, h1]

end Mix

/-! ### Amalgamations of sequences of codes -/

/-- The functions `H_i` give embeddings as in `IsSh`, and their ranges are pairwise disjoint. -/
structure IsFam (N H : V) : Prop where
  sh : ∀ i, i ∈ (omega : V) → IsSh N (app H i)
  dj : ∀ i i' a a', i ∈ (omega : V) → i' ∈ (omega : V) → a ∈ (omega : V) → a' ∈ (omega : V) →
    app (app H i) a = app (app H i') a' → i = i'

/-- There is such a sequence: split the range of one function by the pairing of numbers. -/
theorem exists_isFam (hN : N ∈ (omega : V)) : ∃ H, IsFam N H := by
  obtain ⟨h, -, hh, -, -⟩ := exists_isSh_pair hN
  have h1 : ∀ {i a}, i ∈ (omega : V) → a ∈ (omega : V) →
      app (app (lam omega fun i => lam omega fun a => app h (pr i a)) i) a = app h (pr i a) :=
    fun hi ha => by rw [app_lam hi, app_lam ha]
  refine ⟨lam omega fun i => lam omega fun a => app h (pr i a), fun i hi => ⟨?_, fun a a' ha ha' h2 => ?_,
    fun a ha => ?_, fun a ha => ?_⟩, fun i i' a a' hi hi' ha ha' h2 => ?_⟩
  · rw [app_lam hi]
    exact (isFn_lam _).isFunc fun a ha => by rw [app_lam ha]; exact hh.func.app_mem (pr_mem hi ha)
  · rw [h1 hi ha, h1 hi ha'] at h2
    exact (pr_inj hi ha hi ha' (hh.inj _ _ (pr_mem hi ha) (pr_mem hi ha') h2)).2
  · rw [h1 hi ha]
    exact (isOrd_of_mem_omega (hh.func.app_mem (pr_mem hi ha))).trans (mem_pr hi ha).2 (hh.lt _ (pr_mem hi ha))
  · rw [h1 hi ha]; exact hh.le _ (pr_mem hi ha)
  · rw [h1 hi ha, h1 hi' ha'] at h2
    exact (pr_inj hi ha hi' ha' (hh.inj _ _ (pr_mem hi ha) (pr_mem hi' ha') h2)).1

/-- The digit `j` of the amalgamation is the digit `v` of one of the embedded codes `B_i`. -/
def MixF (N H B j v : V) : Prop := ∃ i, i ∈ (omega : V) ∧ MixP N (app H i) (app B i) j v

@[defn] protected theorem DP.mixF {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => MixF (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.MixF; prove_def

open Classical in
/-- The digit `j` of the amalgamation of the codes `B_i`. -/
noncomputable def mxF (N H d B j : V) : V :=
  if ∃ v, MixF N H B j v then sUnion (sep omega (MixF N H B j)) else app d j

open Classical in
@[defn] protected theorem DT.mxF {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => mxF (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.mxF; exact .ite (by prove_def) (by prove_def) (by prove_def)

/-- **The amalgamation of a sequence of codes.** The code `B_i` is embedded by `embR N H_i`, and the values
outside the ranges of the embeddings are those of `d`. -/
noncomputable def mixF (N H d B : V) : V := lam omega (mxF N H d B)

@[defn] protected theorem DT.mixF {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => mixF (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.mixF; prove_def

section MixF

variable (hN : N ∈ (omega : V)) (hH : IsFam N H)
include hN hH

/-- Each digit comes from one of the embedded codes only. -/
theorem MixP.idx {i' b' : V} (hi : i ∈ (omega : V)) (hi' : i' ∈ (omega : V)) (h1 : MixP N (app H i) b j v)
    (h2 : MixP N (app H i') b' j v') : i = i' := by
  obtain ⟨y, k, hy, hk, h3, rfl, -⟩ := h1
  obtain ⟨y', k', hy', hk', h3', h4, -⟩ := h2
  have hs := hH.sh i hi
  have hs' := hH.sh i' hi'
  have hR := embR_mem (N := N) hs.func hy
  have hR' := embR_mem (N := N) hs'.func hy'
  obtain ⟨h5, h6⟩ := encn_inj hR hR' (succ_mem_omega hk) (succ_mem_omega hk') h4
  obtain rfl := succ_inj h5
  have hks := succ_mem_omega hk
  replace h6 := (rst_real_iff hR hR' hks).1 h6
  obtain ⟨e, he⟩ := exists_isEx hN hy
  obtain ⟨e', he'⟩ := exists_isEx hN hy'
  have hek : e ∈ succ k := (nat_mem_or_subset he.1 hks).resolve_right fun h7 => h3 ((he.dm hN hy hks).2 h7)
  have h7 := (he.embR hN hs hy).congr fun i hi => h6 i ((mem_succ.1 hi).elim
    (subset_of_mem_nat hks hek i) fun h => h ▸ hek)
  obtain rfl := h7.unique (he'.embR hN hs' hy') hN hR'
  have h8 := h6 e hek
  rw [app_emb_of_isEx _ he, app_emb_of_isEx _ he'] at h8
  exact hH.dj i i' _ _ hi hi' ((mem_Rl.1 hy).app_mem he.1) ((mem_Rl.1 hy').app_mem he.1) h8

variable (hB : ∀ i, i ∈ (omega : V) → app B i ∈ Rl V)
include hB

theorem app_mixF_of (h1 : MixF N H B j v) : app (mixF N H d B) j = v := by
  obtain ⟨i, hi, h2⟩ := id h1
  have key : ∀ w, MixF N H B j w → w = v := fun w ⟨i', hi', h3⟩ => by
    obtain rfl := MixP.idx hN hH hi hi' h2 h3
    rw [← app_mix_of_mixP (d := ∅) hN (hH.sh i hi) (hB i hi) h3,
      ← app_mix_of_mixP (d := ∅) hN (hH.sh i hi) (hB i hi) h2]
  have hj : j ∈ (omega : V) ∧ v ∈ (omega : V) := by
    obtain ⟨y, k, hy, hk, -, rfl, rfl⟩ := h2
    exact ⟨encn_mem (embR_mem (hH.sh i hi).func hy) (succ_mem_omega hk),
      (mem_Rl.1 (hB i hi)).app_mem (encn_mem hy (succ_mem_omega hk))⟩
  rw [mixF, app_lam hj.1, mxF, ite_eq_left ⟨v, h1⟩]
  refine SetModel.ext fun z => mem_sUnion.trans ⟨fun ⟨w, hw, hz⟩ => ?_, fun hz =>
    ⟨v, (mem_sep).2 ⟨hj.2, h1⟩, hz⟩⟩
  exact key w ((mem_sep).1 hw).2 ▸ hz

omit hN hH hB in
theorem app_mixF_of_not (hj : j ∈ (omega : V)) (h1 : ¬ ∃ v, MixF N H B j v) :
    app (mixF N H d B) j = app d j := by rw [mixF, app_lam hj, mxF, ite_eq_right h1]

theorem mixF_mem (hd : d ∈ Rl V) : mixF N H d B ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun j hj => by
    change app (mixF N H d B) j ∈ _
    by_cases h1 : ∃ v, MixF N H B j v
    · obtain ⟨v, h1⟩ := h1
      rw [app_mixF_of hN hH hB h1]
      obtain ⟨i, hi, y, k, hy, hk, -, -, rfl⟩ := h1
      exact (mem_Rl.1 (hB i hi)).app_mem (encn_mem hy (succ_mem_omega hk))
    · rw [app_mixF_of_not hj h1]; exact (mem_Rl.1 hd).app_mem hj)

omit hB in
theorem app_mixF_low (hj : j ∈ N) : app (mixF N H d B) j = app d j := by
  refine app_mixF_of_not (mem_omega_of_mem hN hj) ?_
  rintro ⟨-, i, hi, y, k, hy, hk, h2, rfl, -⟩
  have hh := hH.sh i hi
  obtain ⟨e, he⟩ := exists_isEx hN hy
  have hk' := succ_mem_omega hk
  have hek : e ∈ succ k := (nat_mem_or_subset he.1 hk').resolve_right fun h7 => h2 ((he.dm hN hy hk').2 h7)
  have h3 := digit_mem_encn (embR_mem (N := N) hh.func hy) hk' hek
  rw [app_emb_of_isEx _ he] at h3
  exact mem_irrefl _ (hh.le _ ((mem_Rl.1 hy).app_mem he.1) _ ((isOrd_of_mem_omega hN).trans h3 hj))

/-- Along the embedding `i` the amalgamation is `B_i`. -/
theorem lpa_mixF_embR (hdB : ∀ i, i ∈ (omega : V) → ∀ j, j ∈ N → app d j = app (app B i) j)
    (hi : i ∈ (omega : V)) (hy : y ∈ Rl V) :
    lpa (mixF N H d B) (embR N (app H i) y) = lpa (app B i) y := by
  have hh := hH.sh i hi
  rw [← lpa_mix_embR (d := d) hN hh hN (Subset.refl _) (hB i hi) (hdB i hi) hy]
  refine (isFn_lam _).ext (isFn_lam _) fun k hk => ?_
  change app (lpa _ _) k = app (lpa _ _) k
  have hk' := succ_mem_omega hk
  rw [app_lpa _ _ hk, app_lpa _ _ hk]
  by_cases h1 : InDm N (encn y (succ k))
  · obtain ⟨e, he⟩ := exists_isEx hN hy
    have h2 := (he.dm hN hy hk').1 h1
    have h3 : encn (embR N (app H i) y) (succ k) = encn y (succ k) := encn_congr' hk' fun i hi =>
      app_emb_of_ne _ hN hy he (mem_omega_of_mem hk' hi) fun h4 => mem_irrefl e (h2 e (h4 ▸ hi))
    have h4 := (inDm_encn_succ hy hk).1 h1
    rw [h3, app_mixF_low hN hH h4, app_mix_low hN hh hN h4]
  · have h5 : MixP N (app H i) (app B i) (encn (embR N (app H i) y) (succ k)) (app (app B i) (encn y (succ k))) :=
      ⟨y, k, hy, hk, h1, rfl, rfl⟩
    rw [app_mixF_of hN hH hB ⟨i, hi, h5⟩, app_mix_of_mixP hN hh (hB i hi) h5]

omit hB in
/-- Outside the ranges the amalgamation is `d`. -/
theorem lpa_mixF_of_not (hx : x ∈ Rl V)
    (h1 : ∀ i y, i ∈ (omega : V) → y ∈ Rl V → embR N (app H i) y ≠ x) : lpa (mixF N H d B) x = lpa d x := by
  refine (isFn_lam _).ext (isFn_lam _) fun k hk => ?_
  change app (lpa _ _) k = app (lpa _ _) k
  have hk' := succ_mem_omega hk
  rw [app_lpa _ _ hk, app_lpa _ _ hk]
  refine app_mixF_of_not (encn_mem hx hk') ?_
  rintro ⟨-, i, hi, y, m, hy, hm, h2, h3, -⟩
  -- two constant codes with different values
  have h0 := cstR_mem (empty_mem_omega (V := V))
  have h01 := cstR_mem (succ_mem_omega (empty_mem_omega (V := V)))
  have h4 := lpa_mix_of_notMem (d := cstR ∅) (b := cstR (succ ∅)) hN (hH.sh i hi) hx fun y hy => h1 i y hi hy
  have h5 : app (lpa (mix N (app H i) (cstR ∅) (cstR (succ ∅))) x) k = app (lpa (cstR ∅) x) k := by rw [h4]
  rw [app_lpa _ _ hk, app_lpa _ _ hk, app_cstR (encn_mem hx hk'),
    app_mix_of_mixP hN (hH.sh i hi) h01 ⟨y, m, hy, hm, h2, h3, rfl⟩,
    app_cstR (encn_mem hy (succ_mem_omega hm))] at h5
  exact succ_ne_empty _ h5

/-- The digit `j` depends on the digit `j` of `d` and on the digits of the embedded codes before `j`. -/
theorem app_mixF_congr (hB' : ∀ i, i ∈ (omega : V) → app B' i ∈ Rl V) (hj : j ∈ (omega : V))
    (h1 : app d j = app d' j)
    (h2 : ∀ i, i ∈ (omega : V) → ∀ m, m ∈ j → app (app B i) m = app (app B' i) m) :
    app (mixF N H d B) j = app (mixF N H d' B') j := by
  have key : ∀ i y k, i ∈ (omega : V) → y ∈ Rl V → k ∈ (omega : V) → ¬ InDm N (encn y (succ k)) →
      j = encn (embR N (app H i) y) (succ k) →
      app (app B i) (encn y (succ k)) = app (app B' i) (encn y (succ k)) := fun i y k hi hy hk h4 h5 => by
    have hk' := succ_mem_omega hk
    obtain ⟨e, he⟩ := exists_isEx hN hy
    have hek : e ∈ succ k := (nat_mem_or_subset he.1 hk').resolve_right fun h7 => h4 ((he.dm hN hy hk').2 h7)
    exact h2 i hi _ (h5 ▸ encn_mem_encn_embR hN (hH.sh i hi) he hy hk' hek)
  by_cases h3 : ∃ v, MixF N H B j v
  · obtain ⟨v, h3⟩ := h3
    rw [app_mixF_of hN hH hB h3]
    obtain ⟨i, hi, y, k, hy, hk, h4, h5, rfl⟩ := h3
    rw [app_mixF_of hN hH hB' ⟨i, hi, y, k, hy, hk, h4, h5, rfl⟩]
    exact key i y k hi hy hk h4 h5
  · rw [app_mixF_of_not hj h3, app_mixF_of_not hj fun ⟨_, i, hi, y, k, hy, hk, h4, h5, _⟩ =>
      h3 ⟨_, i, hi, y, k, hy, hk, h4, h5, rfl⟩, h1]

end MixF

/-! ### Strategies from equations -/

/-- **A strategy of the second player from an equation.** Suppose that the digit `k` of `G(σ, τ)` depends on
the digits of `σ` up to `k` and on the digits of `τ` before `k`. Then there is a Lipschitz function `f` with
`f(σ) = G(σ, f(σ))`. -/
theorem exists_isLip_fix {G : V → V → V} (h1 : ∀ σ τ, σ ∈ Rl V → τ ∈ Rl V → G σ τ ∈ Rl V)
    (h2 : ∀ σ σ' τ τ' k, σ ∈ Rl V → σ' ∈ Rl V → τ ∈ Rl V → τ' ∈ Rl V → k ∈ (omega : V) →
      (∀ i, i ∈ succ k → app σ i = app σ' i) → (∀ i, i ∈ k → app τ i = app τ' i) →
      app (G σ τ) k = app (G σ' τ') k)
    (hG : DT fun c : Fin 2 → V => G (c 0) (c 1) := by prove_def) :
    ∃ f, IsLip f ∧ ∀ σ, σ ∈ Rl V → app f σ = G σ (app f σ) := by
  have hG' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => G (f c) (g c) :=
    fun hf hg => hG.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  -- the digits of solutions
  have key : ∀ σ σ' τ τ', σ ∈ Rl V → σ' ∈ Rl V → τ ∈ Rl V → τ' ∈ Rl V → τ = G σ τ → τ' = G σ' τ' →
      ∀ k, k ∈ (omega : V) → (∀ i, i ∈ k → app σ i = app σ' i) → ∀ i, i ∈ k → app τ i = app τ' i := by
    intro σ σ' τ τ' hσ hσ' hτ hτ' h3 h4 k hk
    refine omega_induction (P := fun k => (∀ i, i ∈ k → app σ i = app σ' i) → ∀ i, i ∈ k →
      app τ i = app τ' i) (by prove_def) (fun _ i hi => (notMem_empty i hi).elim) (fun k hk ih h i hi => ?_) hk
    have h5 := ih fun i hi => h i (mem_succ.2 (.inl hi))
    rcases mem_succ.1 hi with hi | rfl
    · exact h5 i hi
    · rw [h3, h4]; exact h2 _ _ _ _ _ hσ hσ' hτ hτ' hk h h5
  have hex : ∀ σ, σ ∈ Rl V → ∃ τ, τ ∈ Rl V ∧ τ = G σ τ := fun σ hσ => by
    have h3 : ∀ {n : V}, n ∈ (omega : V) →
        app (lam omega fun _ => lam (Rl V) (G σ)) n = lam (Rl V) (G σ) := fun hn => app_lam hn
    have h4 : IsContr (lam (Rl V) (G σ)) := by
      refine ⟨(isFn_lam _).isFunc fun τ hτ => by rw [app_lam hτ]; exact h1 _ _ hσ hτ,
        fun τ τ' k hτ hτ' hk h => ?_⟩
      rw [app_lam hτ, app_lam hτ', rst_real_iff (h1 _ _ hσ hτ) (h1 _ _ hσ hτ') (succ_mem_omega hk)]
      rw [rst_real_iff hτ hτ' hk] at h
      intro i hi
      have hi' := mem_omega_of_mem (succ_mem_omega hk) hi
      exact h2 _ _ _ _ _ hσ hσ hτ hτ' hi' (fun _ _ => rfl) fun j hj => h j
        ((mem_succ.1 hi).elim (fun h6 => (isOrd_of_mem_omega hk).trans hj h6) fun h6 => h6 ▸ hj)
    obtain ⟨X, hX⟩ := exists_fixed (F := lam omega fun _ => lam (Rl V) (G σ)) fun n hn => by
      rw [h3 hn]; exact h4
    have h5 : ∀ {n : V}, n ∈ (omega : V) → app (lam omega fun n => app X (succ n)) n = app X (succ n) :=
      fun hn => app_lam hn
    have hX' : IsFix (lam omega fun _ => lam (Rl V) (G σ)) (lam omega fun n => app X (succ n)) :=
      ⟨(isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hX.1.app_mem (succ_mem_omega hn),
        fun n hn => by
          rw [h5 hn, h5 (succ_mem_omega hn), h3 hn, hX.2 _ (succ_mem_omega hn), h3 (succ_mem_omega hn)]⟩
    have h0 := empty_mem_omega (V := V)
    have hs := succ_mem_omega h0
    have h6 : app X ∅ = app X (succ ∅) := by
      rw [← h5 h0]
      exact (mem_Rl.1 (hX.1.app_mem h0)).eq_of_rst (mem_Rl.1 (hX'.1.app_mem h0)) fun k hk =>
        hX.rst_eq hX' (fun n hn => by rw [h3 hn]; exact h4) hk _ h0 fun _ _ _ _ => rfl
    refine ⟨app X ∅, hX.1.app_mem h0, ?_⟩
    have h7 := hX.2 _ h0
    rwa [h3 h0, ← h6, app_lam (hX.1.app_mem h0)] at h7
  obtain ⟨f, hf, h3⟩ := exists_fn_of_unique (R := fun σ τ => τ ∈ Rl V ∧ τ = G σ τ) (Rl V) hex
    (fun σ hσ τ τ' h h' => Rl_ext h.1 h'.1 fun k hk =>
      key σ σ τ τ' hσ hσ h.1 h'.1 h.2 h'.2 (succ k) (succ_mem_omega hk) (fun _ _ => rfl) k
        (mem_succ.2 (.inr rfl))) (by prove_def)
  refine ⟨f, ⟨hf.isFunc fun σ hσ => (h3 σ hσ).1, fun σ σ' k hσ hσ' hk h => ?_⟩, fun σ hσ => (h3 σ hσ).2⟩
  rw [rst_real_iff (h3 σ hσ).1 (h3 σ' hσ').1 hk]
  exact key σ σ' _ _ hσ hσ' (h3 σ hσ).1 (h3 σ' hσ').1 (h3 σ hσ).2 (h3 σ' hσ').2 k hk
    ((rst_real_iff hσ hσ' hk).1 h)

end DerivedModel
