module

public import SetModel.OrdinalDefinability.Hulls
public import SetModel.Determinacy.Theta

/-!
# Hulls whose sets of reals are an initial segment of the Wadge order

Assume that every function from the reals to `Θ` is bounded below `Θ`. Let `N` be a set that
contains the sets of reals, such that every element of `N` is definable from a set of reals and
ordinals. Then there is a set `H ⊆ N` that satisfies the same formulas as `N` with parameters in
`H`, is an image of the reals, and contains exactly the sets of reals of Wadge rank less than `β`,
for some `β < Θ` (`exists_hull_of_bounded`).

The axiom of choice is not used. For a set `C` of reals, a code `c` of a formula and a finite
sequence `s`, `rkWit N C c s` is the first `y` in the order of the sets that are definable from `C`
and ordinals such that the formula fails in `N` at `s ⌢ y`. `rkHull N P α` is the closure of `P` and
the sets of reals of rank less than `α` under these functions for the sets `C` of rank less than
`α`. It is an image of the reals, so by the hypothesis the ranks that are needed for the formulas
with parameters in `rkHull N P α` are bounded by some `α' < Θ`. The limit of an iteration of
`α ↦ α'` of length `ω` is the rank `β`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 12.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The closure of a set under witness functions -/

/-- For a set `P ⊆ N` that is an image of the reals and a function `Wit` with values in `N`, there
is an image `M ⊆ N` of the reals that contains `P` and is closed under the functions
`s ↦ Wit c s r`, for `c ∈ V_ω` and reals `r`. -/
theorem exists_closed_isImR {N P : V} {Wit : V → V → V → V} (hWN : ∀ c s r, Wit c s r ∈ N)
    (hP : IsImR P) (hPN : P ⊆ N)
    (hWd₀ : DT fun c : Fin 3 → V => Wit (c 0) (c 1) (c 2) := by prove_def) :
    ∃ M, P ⊆ M ∧ M ⊆ N ∧ IsImR M ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M →
      ∀ r, r ∈ Rl V → Wit c s r ∈ M := by
  classical
  have hWd : ∀ {m : ℕ} {f g h : (Fin m → V) → V},
      DT f → DT g → DT h → DT fun c => Wit (f c) (g c) (h c) := fun hf hg hh =>
    hWd₀.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨u, hu, hu'⟩ := hP
  obtain ⟨v, hv, hv'⟩ := isImR_Vs_omega (V := V)
  let sq' : V → V → V := fun g x => lam (tg (evn x)) fun i => app g (row i (odd x))
  let St : V → V → V := fun g x => if tg x = ∅ then app g (odd x) else
    Wit (app v (evn (odd x))) (sq' g (evn (odd (odd x)))) (odd (odd (odd x)))
  have hSt : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DT fun c => St (f c) (g c) :=
      fun hf hg =>
    .ite (by prove_def) (by prove_def) (hWd (by prove_def) (by prove_def) (by prove_def))
  let H : V → V := fun k => natRec u (fun _ g => lam (Rl V) (St g)) k
  have hHd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => H (f c) := fun hf => by prove_def
  have hH0 : H ∅ = u := natRec_empty (by prove_def)
  have hHs : ∀ {k}, k ∈ (omega : V) → H (succ k) = lam (Rl V) (St (H k)) :=
    fun hk => natRec_succ (H := fun _ g => lam (Rl V) (St g)) (by prove_def) hk
  have hHf : ∀ k, k ∈ (omega : V) → IsFunc (H k) (Rl V) N := fun k hk => by
    refine omega_induction (P := fun k => IsFunc (H k) (Rl V) N) (by prove_def)
      ?_ (fun k hk ih => ?_) hk
    · rw [hH0]; exact hu.isFn.isFunc fun x hx => hPN _ (hu.app_mem hx)
    · rw [hHs hk]
      refine (isFn_lam _).isFunc fun x hx => ?_
      rw [app_lam hx]
      by_cases h : tg x = ∅
      · simpa only [St, ite_eq_left h] using ih.app_mem (odd_mem hx)
      · simpa only [St, ite_eq_right h] using hWN _ _ _
  let Mk : V → V := fun k => repl (Rl V) (app (H k))
  have hMk : ∀ k z, z ∈ Mk k ↔ ∃ y, y ∈ Rl V ∧ z = app (H k) y := fun k z => mem_repl
  have hMkd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => Mk (f c) := fun hf => by prove_def
  have hsucc : ∀ {k}, k ∈ (omega : V) → Mk k ⊆ Mk (succ k) := fun {k} hk z hz => by
    obtain ⟨y, hy, rfl⟩ := (hMk k z).1 hz
    have h1 := mk_mem empty_mem_omega hy
    refine (hMk _ _).2 ⟨mk ∅ y, h1, ?_⟩
    rw [hHs hk, app_lam h1]
    simp only [St, ite_eq_left (tg_mk empty_mem_omega hy), odd_mk empty_mem_omega hy]
  have hmono : ∀ {k k'}, k ∈ (omega : V) → k' ∈ (omega : V) → k ⊆ k' → Mk k ⊆ Mk k' :=
      fun {k k'} hk hk' => by
    refine omega_induction (P := fun k' => k ⊆ k' → Mk k ⊆ Mk k') (by prove_def) (fun h => ?_)
      (fun k' hk' ih h => ?_) hk'
    · rw [show k = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]; exact Subset.refl _
    · rcases (isOrd_of_mem_omega hk').mem_or_subset (isOrd_of_mem_omega hk) with h1 | h1
      · rw [show k = succ k' from Subset.antisymm h fun z hz => by
          rcases mem_succ.1 hz with hz | rfl
          · exact (isOrd_of_mem_omega hk).1 _ h1 _ hz
          · exact h1]
        exact Subset.refl _
      · exact fun z hz => hsucc hk' _ (ih h1 z hz)
  let M : V := sep N fun z => ∃ k, k ∈ (omega : V) ∧ z ∈ Mk k
  have hM : ∀ z, z ∈ M ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ Mk k := fun z => by
    refine (mem_sep).trans (and_iff_right_of_imp ?_)
    rintro ⟨k, hk, h⟩
    obtain ⟨y, hy, rfl⟩ := (hMk k z).1 h
    exact (hHf k hk).app_mem hy
  have hMN : M ⊆ N := fun z hz => ((mem_sep).1 hz).1
  have hfin : ∀ s, s ∈ FinSeq M → ∃ k, k ∈ (omega : V) ∧ s ∈ FinSeq (Mk k) := fun s hs => by
    refine FinSeq_induction (Q := fun s => ∃ k, k ∈ (omega : V) ∧ s ∈ FinSeq (Mk k))
      ⟨∅, empty_mem_omega, empty_mem_FinSeq _⟩ (fun s x hx ⟨k, hk, hs⟩ => ?_) hs
    obtain ⟨k', hk', hx⟩ := (hM x).1 hx
    obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hk hk'
    exact ⟨K, hK, snoc_mem_FinSeq (FinSeq_mono (hmono hk hK h1) _ hs)
      (hmono hk' hK ((isOrd_of_mem_omega hK).1 _ h2) _ hx)⟩
  refine ⟨M, fun z hz => ?_, hMN, ?_, fun c hc s hs r hr => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hu' z hz
    exact (hM _).2 ⟨∅, empty_mem_omega, (hMk _ _).2 ⟨y, hy, by rw [hH0]⟩⟩
  · refine isImR_of (F := fun y => app (H (tg y)) (odd y)) (fun y hy => ?_) (fun z hz => ?_)
      (by prove_def)
    · exact (hM _).2 ⟨tg y, tg_mem hy, (hMk _ _).2 ⟨odd y, odd_mem hy, rfl⟩⟩
    · obtain ⟨k, hk, hz⟩ := (hM z).1 hz
      obtain ⟨y, hy, rfl⟩ := (hMk _ _).1 hz
      exact ⟨mk k y, mk_mem hk hy, by rw [tg_mk hk hy, odd_mk hk hy]⟩
  · obtain ⟨k, hk, hs⟩ := hfin s hs
    obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
    obtain ⟨t, ht, h2⟩ := exists_row_fin (R := fun i x => app (H k) x = app s i) hn (fun i hi => by
      obtain ⟨y, hy, h3⟩ := (hMk _ _).1 (hs.app_mem hi)
      exact ⟨y, hy, h3.symm⟩) (by prove_def)
    obtain ⟨b, hb, rfl⟩ := hv' c hc
    have hq := jn_mem (cstR_mem hn) ht
    have h3 : sq' (H k) (jn (cstR n) t) = s := by
      simp only [sq']
      rw [evn_jn (cstR_mem hn) ht, odd_jn (cstR_mem hn) ht, tg, app_cstR empty_mem_omega]
      exact (isFn_lam n).ext hs.isFn fun i hi => by rw [app_lam hi, h2 i hi]
    have h1ω : succ ∅ ∈ (omega : V) := succ_mem_omega empty_mem_omega
    have hx1 := jn_mem hq hr
    have hx2 := jn_mem hb hx1
    have hx := mk_mem h1ω hx2
    refine (hM _).2 ⟨succ k, succ_mem_omega hk,
      (hMk _ _).2 ⟨mk (succ ∅) (jn b (jn (jn (cstR n) t) r)), hx, ?_⟩⟩
    rw [hHs hk, app_lam hx]
    have h4 : tg (mk (succ ∅) (jn b (jn (jn (cstR n) t) r))) ≠ ∅ := by
      rw [tg_mk h1ω hx2]; exact succ_ne_empty ∅
    simp only [St, ite_eq_right h4, odd_mk h1ω hx2, evn_jn hb hx1, odd_jn hb hx1, evn_jn hq hr,
      odd_jn hq hr, h3]

/-! ### Witnesses that are definable from a set of reals -/

open Classical in
/-- The first `y ∈ N` in the order of the sets that are definable from `C` and ordinals such that
`s ⌢ y` does not satisfy the formula with the code `c` in `N`. The value is `∅` if there is none. -/
noncomputable def rkWit (N C c s : V) : V :=
  if pick C (fun y => y ∈ N ∧ snoc s y ∉ Sat N c) ∈ N then
    pick C (fun y => y ∈ N ∧ snoc s y ∉ Sat N c) else ∅

@[defn] protected theorem _root_.SetModel.DT.rkWit {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => rkWit (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  classical
  have h := DT.ite (P := fun c => pick (f₂ c) (fun y => y ∈ f₁ c ∧ snoc (f₄ c) y ∉ Sat (f₁ c) (f₃ c)) ∈ f₁ c)
    (f := fun c => pick (f₂ c) fun y => y ∈ f₁ c ∧ snoc (f₄ c) y ∉ Sat (f₁ c) (f₃ c))
    (g := fun _ => ∅) (by prove_def) (by prove_def) (by prove_def)
  convert h using 2
  unfold rkWit; congr

theorem rkWit_mem {N : V} (h0 : ∅ ∈ N) (C c s : V) : rkWit N C c s ∈ N := by
  unfold rkWit; split
  · assumption
  · exact h0

theorem rkWit_spec {N C c s y : V} (hy : y ∈ N) (hC : IsOD C y) (h : snoc s y ∉ Sat N c) :
    snoc s (rkWit N C c s) ∉ Sat N c := by
  have h1 := (pick_spec (P := C) (𝒜 := fun y => y ∈ N ∧ snoc s y ∉ Sat N c) ⟨y, hC, hy, h⟩).1
  rw [rkWit, ite_eq_left h1.1]; exact h1.2

/-! ### The closure for the sets of rank less than `α` -/

/-- `X ⊆ N` contains `P` and the sets of reals of Wadge rank less than `α`, and is closed under the
witness functions that are defined from these sets. -/
def RkClosed (N P α X : V) : Prop := X ⊆ N ∧ P ⊆ X ∧ ∀ C, C ⊆ Rl V → wr C ∈ α →
  C ∈ X ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → rkWit N C c s ∈ X

@[defn] protected theorem _root_.SetModel.DP.rkClosed {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => RkClosed (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.RkClosed; prove_def

/-- The least set that is closed in the sense of `RkClosed`. -/
noncomputable def rkHull (N P α : V) : V := sep N fun z => ∀ X, RkClosed N P α X → z ∈ X

@[defn] protected theorem _root_.SetModel.DT.rkHull {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => rkHull (f₁ c) (f₂ c) (f₃ c) := by
  unfold DerivedModel.rkHull; prove_def

section Hull

variable {N P α α' θ : V}

theorem rkHull_subset_of {X : V} (h : RkClosed N P α X) : rkHull N P α ⊆ X :=
  fun _ hz => ((mem_sep).1 hz).2 X h

theorem rkClosed_rkHull (hP : P ⊆ N) (hR : power (Rl V) ⊆ N) (h0 : ∅ ∈ N) :
    RkClosed N P α (rkHull N P α) := by
  refine ⟨fun z hz => ((mem_sep).1 hz).1, fun z hz => (mem_sep).2 ⟨hP z hz, fun X hX => hX.2.1 z hz⟩,
    fun C hC hα => ⟨(mem_sep).2 ⟨hR C (mem_power.2 hC), fun X hX => (hX.2.2 C hC hα).1⟩,
      fun c hc s hs => (mem_sep).2 ⟨rkWit_mem h0 _ _ _, fun X hX => ?_⟩⟩⟩
  exact (hX.2.2 C hC hα).2 c hc s (FinSeq_mono (rkHull_subset_of hX) s hs)

theorem RkClosed.mono {X : V} (h : RkClosed N P α' X) (hα : α ⊆ α') : RkClosed N P α X :=
  ⟨h.1, h.2.1, fun C hC h1 => h.2.2 C hC (hα _ h1)⟩

theorem rkHull_mono (hP : P ⊆ N) (hR : power (Rl V) ⊆ N) (h0 : ∅ ∈ N) (h : α ⊆ α') :
    rkHull N P α ⊆ rkHull N P α' :=
  rkHull_subset_of ((rkClosed_rkHull hP hR h0).mono h)

variable (hW : IsWadgeWo V) (hθ : IsTheta θ)

include hW hθ

/-- The closure is an image of the reals. -/
theorem isImR_rkHull (hI : IsImR P) (hP : P ⊆ N) (hR : power (Rl V) ⊆ N) (h0 : ∅ ∈ N) (hα : α ∈ θ) :
    IsImR (rkHull N P α) := by
  obtain ⟨B, hB, rfl⟩ := (hW.range_wr hθ).1 hα
  have hm : ∀ C, C ∈ P ∪ sep (power (Rl V)) (fun C => WLe C B) ↔
      C ∈ P ∨ (C ⊆ Rl V ∧ WLe C B) := fun C => by rw [mem_union, mem_sep, mem_power]
  obtain ⟨M, h1, h2, h3, h4⟩ := exists_closed_isImR (N := N)
    (Wit := fun c s r => rkWit N (rd B r) c s) (fun c s r => rkWit_mem h0 _ _ _)
    (hI.union (isImR_wLe hB)) fun C hC => ((hm C).1 hC).elim (hP C) fun h => hR C (mem_power.2 h.1)
  refine h3.of_subset (rkHull_subset_of (X := M) ⟨h2, fun z hz => h1 z ((hm z).2 (.inl hz)),
    fun C hC hr => ?_⟩) ?_
  · have h5 : WLe C B := (hW.wr_subset_iff hC hB).1 ((isOrd_wr B).1 _ hr)
    refine ⟨h1 C ((hm C).2 (.inr ⟨hC, h5⟩)), fun c hc s hs => ?_⟩
    obtain ⟨r, hr, -, h6⟩ := h5.exists_rd
    have h7 := h4 c hc s hs r hr
    rwa [← h6] at h7
  · obtain ⟨z, hz⟩ := hI.nonempty
    exact ⟨z, (rkClosed_rkHull hP hR h0).2.1 z hz⟩

omit hW hθ in
/-- If every function from the reals to `Θ` is bounded, then a definable function from an image of
the reals to `Θ` is bounded. -/
theorem _root_.SetModel.IsImR.bounded_theta
    (hb : ∀ h, IsFunc h (Rl V) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl V → app h x ∈ β) {S : V} (hS : IsImR S)
    {F : V → V} (hF : ∀ s, s ∈ S → F s ∈ θ) (hFd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ β, β ∈ θ ∧ ∀ s, s ∈ S → F s ∈ β := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) :=
    fun hf => hFd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨g, hg, hg'⟩ := hS
  obtain ⟨β, hβ, h⟩ := hb (lam (Rl V) fun x => F (app g x)) ((isFn_lam _).isFunc fun x hx => by
    rw [app_lam hx]; exact hF _ (hg.app_mem hx))
  refine ⟨β, hβ, fun s hs => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hg' s hs
  have h1 := h x hx
  rwa [app_lam hx] at h1

/-- The ranks of the sets of reals in the closure, and of the sets from which witnesses for the
formulas with parameters in the closure are definable, are bounded. -/
theorem exists_rank_bound
    (hb : ∀ h, IsFunc h (Rl V) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl V → app h x ∈ β)
    (hN : ∀ x, x ∈ N → ∃ C, C ⊆ Rl V ∧ IsOD C x) {S : V} (hS : IsImR S) :
    ∃ β, β ∈ θ ∧ (∀ B, B ⊆ Rl V → B ∈ S → wr B ∈ β) ∧
      ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq S → (∃ y, y ∈ N ∧ snoc s y ∉ Sat N c) →
        ∃ C, C ⊆ Rl V ∧ wr C ∈ β ∧ snoc s (rkWit N C c s) ∉ Sat N c := by
  let F₁ : V → V := fun B => lst fun ξ => B ⊆ Rl V ∧ ξ = wr B
  let F₂ : V → V := fun q => lst fun ξ => ∃ C, C ⊆ Rl V ∧ wr C = ξ ∧
    snoc (psnd q) (rkWit N C (pfst q) (psnd q)) ∉ Sat N (pfst q)
  have h0 : (∅ : V) ∈ θ := (hθ.2 ∅).2 ⟨isOrd_empty, .inl rfl⟩
  have h1 : ∀ B, B ⊆ Rl V → F₁ B = wr B := fun B hB =>
    (lst_spec (P := fun ξ => B ⊆ Rl V ∧ ξ = wr B) (isOrd_wr B) ⟨hB, rfl⟩).2.1.2
  have h2 : ∀ c s, (∃ y, y ∈ N ∧ snoc s y ∉ Sat N c) →
      ∃ C, C ⊆ Rl V ∧ wr C = F₂ (opair c s) ∧ snoc s (rkWit N C c s) ∉ Sat N c := by
    rintro c s ⟨y, hy, h⟩
    obtain ⟨C, hC, h3⟩ := hN y hy
    have h4 := (lst_spec (P := fun ξ => ∃ C, C ⊆ Rl V ∧ wr C = ξ ∧
      snoc (psnd (opair c s)) (rkWit N C (pfst (opair c s)) (psnd (opair c s))) ∉
        Sat N (pfst (opair c s))) (isOrd_wr C)
      ⟨C, hC, rfl, by rw [pfst_opair, psnd_opair]; exact rkWit_spec hy h3 h⟩).2.1
    obtain ⟨C, hC, h5, h6⟩ := h4
    exact ⟨C, hC, h5, by rwa [pfst_opair, psnd_opair] at h6⟩
  have h3 : ∀ B, F₁ B ∈ θ := fun B => by
    by_cases hB : B ⊆ Rl V
    · rw [h1 B hB]; exact hW.wr_mem_theta hθ hB
    · rcases lst_eq_iff.1 (rfl : lst (fun ξ => B ⊆ Rl V ∧ ξ = wr B) = _) with h | ⟨-, h⟩
      · exact (hB h.2.1.1).elim
      · change lst _ ∈ θ; rw [h]; exact h0
  have h4 : ∀ q, F₂ q ∈ θ := fun q => by
    rcases lst_eq_iff.1 (rfl : lst (fun ξ => ∃ C, C ⊆ Rl V ∧ wr C = ξ ∧
      snoc (psnd q) (rkWit N C (pfst q) (psnd q)) ∉ Sat N (pfst q)) = _) with h | ⟨-, h⟩
    · obtain ⟨C, hC, h, -⟩ := h.2.1
      change lst _ ∈ θ; rw [← h]; exact hW.wr_mem_theta hθ hC
    · change lst _ ∈ θ; rw [h]; exact h0
  obtain ⟨β₁, hβ₁, h5⟩ := hS.bounded_theta hb (F := F₁) fun B _ => h3 B
  obtain ⟨β₂, hβ₂, h6⟩ := (isImR_Vs_omega.prod hS.FinSeq).bounded_theta hb (F := F₂)
    fun q _ => h4 q
  have hO₁ := hθ.1.mem hβ₁
  have hO₂ := hθ.1.mem hβ₂
  have h7 : β₁ ∪ β₂ ∈ θ := by
    rcases (hO₂.mem_or_subset hO₁).imp_left (hO₁.1 _) with h | h
    · rwa [show β₁ ∪ β₂ = β₁ from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h' => h'.elim id (h z), .inl⟩]
    · rwa [show β₁ ∪ β₂ = β₂ from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h' => h'.elim (h z) id, .inr⟩]
  refine ⟨β₁ ∪ β₂, h7, fun B hB hBS => mem_union.2 (.inl (h1 B hB ▸ h5 B hBS)),
    fun c hc s hs hy => ?_⟩
  obtain ⟨C, hC, h8, h9⟩ := h2 c s hy
  exact ⟨C, hC, mem_union.2 (.inr (h8 ▸ h6 _ (opair_mem_prod.2 ⟨hc, hs⟩))), h9⟩

/-- **Hulls at an initial segment of the Wadge order.** Assume that every function from the reals to
`Θ` is bounded, and that every element of `N` is definable from a set of reals and ordinals. Then
each image `P ⊆ N` of the reals is contained in a set `H ⊆ N` that satisfies the same formulas as
`N` with parameters in `H`, is an image of the reals, and contains exactly the sets of reals of rank
less than `β`, for some `β < Θ`. -/
theorem exists_hull_of_bounded
    (hb : ∀ h, IsFunc h (Rl V) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl V → app h x ∈ β)
    (hN : ∀ x, x ∈ N → ∃ C, C ⊆ Rl V ∧ IsOD C x) (hI : IsImR P) (hP : P ⊆ N)
    (hR : power (Rl V) ⊆ N) (h0 : ∅ ∈ N) :
    ∃ β H, β ∈ θ ∧ P ⊆ H ∧ H ⊆ N ∧ IsImR H ∧ (∀ B, B ⊆ Rl V → (B ∈ H ↔ wr B ∈ β)) ∧
      ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq H → (s ∈ Sat H c ↔ s ∈ Sat N c) := by
  have h0θ : (∅ : V) ∈ θ := (hθ.2 ∅).2 ⟨isOrd_empty, .inl rfl⟩
  -- the bound for the closure at `α`
  let Q : V → V → Prop := fun α β => IsOrd β ∧ β ∈ θ ∧ α ⊆ β ∧
    (∀ B, B ⊆ Rl V → B ∈ rkHull N P α → wr B ∈ β) ∧
      ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (rkHull N P α) → (∃ y, y ∈ N ∧ snoc s y ∉ Sat N c) →
        ∃ C, C ⊆ Rl V ∧ wr C ∈ β ∧ snoc s (rkWit N C c s) ∉ Sat N c
  let ρ : V → V := fun α => lst (Q α)
  have hρd : DT fun c : Fin 1 → V => ρ (c 0) := by prove_def
  have hρ : ∀ α, α ∈ θ → Q α (ρ α) := fun α hα => by
    obtain ⟨β, hβ, h1, h2⟩ := exists_rank_bound hW hθ hb hN (isImR_rkHull hW hθ hI hP hR h0 hα)
    have hαo := hθ.1.mem hα
    have hβo := hθ.1.mem hβ
    have h3 : ∃ γ, γ ∈ θ ∧ α ⊆ γ ∧ β ⊆ γ := by
      rcases hαo.mem_or_subset hβo with h | h
      · exact ⟨β, hβ, hβo.1 _ h, Subset.refl _⟩
      · exact ⟨α, hα, Subset.refl _, h⟩
    obtain ⟨γ, hγ, h4, h5⟩ := h3
    have hγo := hθ.1.mem hγ
    refine (lst_spec (P := Q α) hγo ⟨hγo, hγ, h4, fun B hB hBH => h5 _ (h1 B hB hBH),
      fun c hc s hs hy => ?_⟩).2.1
    obtain ⟨C, hC, h6, h7⟩ := h2 c hc s hs hy
    exact ⟨C, hC, h5 _ h6, h7⟩
  -- the iteration
  let a : V → V := fun k => natRec ∅ (fun _ α => ρ α) k
  have had : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => a (f c) := fun hf => by prove_def
  have ha0 : a ∅ = ∅ := natRec_empty (by prove_def)
  have has : ∀ {k}, k ∈ (omega : V) → a (succ k) = ρ (a k) :=
    fun hk => natRec_succ (H := fun _ α => ρ α) (by prove_def) hk
  have haθ : ∀ k, k ∈ (omega : V) → a k ∈ θ := fun k hk =>
    omega_induction (P := fun k => a k ∈ θ) (by prove_def) (by rw [ha0]; exact h0θ)
      (fun k hk ih => by rw [has hk]; exact (hρ _ ih).2.1) hk
  have hamono : ∀ {k k'}, k' ∈ (omega : V) → k ⊆ k' → k ∈ (omega : V) → a k ⊆ a k' :=
      fun {k k'} hk' h hk => by
    refine omega_induction (P := fun k' => k ⊆ k' → a k ⊆ a k') (by prove_def) (fun h => ?_)
      (fun k' hk' ih h => ?_) hk' h
    · rw [show k = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]; exact Subset.refl _
    · rcases (isOrd_of_mem_omega hk').mem_or_subset (isOrd_of_mem_omega hk) with h1 | h1
      · rw [show k = succ k' from Subset.antisymm h fun z hz => by
          rcases mem_succ.1 hz with hz | rfl
          · exact (isOrd_of_mem_omega hk).1 _ h1 _ hz
          · exact h1]
        exact Subset.refl _
      · rw [has hk']
        exact fun z hz => (hρ _ (haθ k' hk')).2.2.1 z (ih h1 z hz)
  obtain ⟨δ, hδ, h1⟩ := isImR_omega.bounded_theta hb (F := a) haθ
  have hδo := hθ.1.mem hδ
  let β : V := bigU omega a
  have hβ : ∀ z, z ∈ β ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ a k := fun z => mem_bigU
  have hβo : IsOrd β := isOrd_sUnion fun α hα => by
    obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hα
    exact hθ.1.mem (haθ k hk)
  have hβθ : β ∈ θ := by
    have h2 : β ⊆ δ := fun z hz => by
      obtain ⟨k, hk, hz⟩ := (hβ z).1 hz
      exact hδo.trans hz (h1 k hk)
    rcases (hβo.subset_iff hδo).1 h2 with h3 | h3
    · exact hθ.1.trans h3 hδ
    · rwa [h3]
  have haβ : ∀ {k}, k ∈ (omega : V) → a k ⊆ β := fun {k} hk z hz => (hβ z).2 ⟨k, hk, hz⟩
  -- the closure at `β` is the union of the closures at the ordinals of the iteration
  have hm : ∀ {k k'}, k ∈ (omega : V) → k' ∈ (omega : V) → k ⊆ k' →
      rkHull N P (a k) ⊆ rkHull N P (a k') := fun hk hk' h =>
    rkHull_mono hP hR h0 (hamono hk' h hk)
  let U : V := sep N fun z => ∃ k, k ∈ (omega : V) ∧ z ∈ rkHull N P (a k)
  have hU : ∀ z, z ∈ U ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ rkHull N P (a k) := fun z => by
    refine (mem_sep).trans (and_iff_right_of_imp ?_)
    rintro ⟨k, hk, h⟩
    exact (rkClosed_rkHull hP hR h0).1 _ h
  have hfin : ∀ s, s ∈ FinSeq U → ∃ k, k ∈ (omega : V) ∧ s ∈ FinSeq (rkHull N P (a k)) :=
      fun s hs => by
    refine FinSeq_induction (Q := fun s => ∃ k, k ∈ (omega : V) ∧ s ∈ FinSeq (rkHull N P (a k)))
      ⟨∅, empty_mem_omega, empty_mem_FinSeq _⟩ (fun s x hx ⟨k, hk, hs⟩ => ?_) hs
    obtain ⟨k', hk', hx⟩ := (hU x).1 hx
    obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hk hk'
    exact ⟨K, hK, snoc_mem_FinSeq (FinSeq_mono (hm hk hK h1) _ hs)
      (hm hk' hK ((isOrd_of_mem_omega hK).1 _ h2) _ hx)⟩
  have hUc : RkClosed N P β U := by
    refine ⟨fun z hz => ((mem_sep).1 hz).1, fun z hz => (hU z).2 ⟨∅, empty_mem_omega,
      (rkClosed_rkHull hP hR h0).2.1 z hz⟩, fun C hC hCβ => ?_⟩
    obtain ⟨k, hk, hCk⟩ := (hβ _).1 hCβ
    refine ⟨(hU C).2 ⟨k, hk, ((rkClosed_rkHull hP hR h0).2.2 C hC hCk).1⟩, fun c hc s hs => ?_⟩
    obtain ⟨k', hk', hs⟩ := hfin s hs
    obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hk hk'
    refine (hU _).2 ⟨K, hK, ((rkClosed_rkHull hP hR h0).2.2 C hC (hamono hK h1 hk _ hCk)).2 c hc s
      (FinSeq_mono (hm hk' hK ((isOrd_of_mem_omega hK).1 _ h2)) _ hs)⟩
  have hHU : rkHull N P β ⊆ U := rkHull_subset_of hUc
  have hc := rkClosed_rkHull (α := β) hP hR h0
  refine ⟨β, rkHull N P β, hβθ, hc.2.1, hc.1, isImR_rkHull hW hθ hI hP hR h0 hβθ,
    fun B hB => ⟨fun h => ?_, fun h => (hc.2.2 B hB h).1⟩,
    mem_Sat_iff_of_witness hc.1 fun c hc' s hs hy => ?_⟩
  · obtain ⟨k, hk, h⟩ := (hU B).1 (hHU B h)
    refine (hβ _).2 ⟨succ k, succ_mem_omega hk, ?_⟩
    rw [has hk]; exact (hρ _ (haθ k hk)).2.2.2.1 B hB h
  · obtain ⟨k, hk, hs'⟩ := hfin s (FinSeq_mono hHU s hs)
    obtain ⟨C, hC, h2, h3⟩ := (hρ _ (haθ k hk)).2.2.2.2 c hc' s hs' hy
    rw [← has hk] at h2
    exact ⟨_, (hc.2.2 C hC (haβ (succ_mem_omega hk) _ h2)).2 c hc' s hs, h3⟩

end Hull

end DerivedModel
