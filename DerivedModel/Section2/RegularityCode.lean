module

public import DerivedModel.Section2.RegularityDefs
public import DerivedModel.Section2.RegularityForcing
public import DerivedModel.Section2.RegularityMeasure

/-!
# The Lebesgue measure on the reals and the measure on the Cantor space

The real `x ∈ ω^ω` has the code `bi x = {w(x ↾ (i + 1)) - 1 : i ∈ ω}`, where
`w(s) = ∑_{i < dom s} (s(i) + 1)`. As a binary sequence the code is `0^{x(0)} 1 0^{x(1)} 1 …`. The map
`bi` is a homeomorphism of `ω^ω` with the space of the infinite subsets of `ω`, and it sends the basic
open set of `s` to that of a node of length `w(s)`. So it carries the product measure on `ω^ω` to the
measure on the Cantor space.

* `rst_eq_of_bi`, `bi_eq_of_rst`: the first digits of `x` and the restrictions of `bi x` determine each
  other.
* `exists_bi_eq`: each infinite set that is in the closure of the codes is a code.
* `isNullR_of_nullC`: a set of reals whose codes form a null set is null.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-! ### Weights and codes -/

section Codes

variable [IsZF V]

theorem wgt_zero (x : V) : wgt x ∅ = ∅ := natRec_empty (by prove_def)

theorem wgt_succ (x : V) {i : V} (hi : i ∈ (omega : V)) :
    wgt x (succ i) = succ (addN (wgt x i) (app x i)) := natRec_succ (by prove_def) hi

/-- The set of the numbers `w(x ↾ (i + 1)) - 1`. -/
noncomputable def bi (x : V) : V :=
  sep omega fun m => ∃ i, i ∈ (omega : V) ∧ m = addN (wgt x i) (app x i)

@[defn] protected theorem _root_.SetModel.DT.bi {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => bi (f c) := by unfold DerivedModel.bi; prove_def

theorem bi_subset (x : V) : bi x ⊆ omega := fun _ hz => ((mem_sep).1 hz).1

theorem wgt_congr {x y n : V} (hn : n ∈ (omega : V)) (h : ∀ i, i ∈ n → app x i = app y i) :
    wgt x n = wgt y n := by
  refine omega_induction (P := fun n => (∀ i, i ∈ n → app x i = app y i) → wgt x n = wgt y n)
    (by prove_def) (fun _ => by rw [wgt_zero, wgt_zero]) (fun n hn ih h => ?_) hn h
  rw [wgt_succ x hn, wgt_succ y hn, ih fun i hi => h i (mem_succ.2 (.inl hi)),
    h n (mem_succ.2 (.inr rfl))]

theorem subset_of_succ_subset {a b : V} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (h : succ a ⊆ succ b) : a ⊆ b := by
  refine ((isOrd_of_mem_omega hb).mem_or_subset (isOrd_of_mem_omega ha)).resolve_left fun h1 => ?_
  rcases mem_succ.1 (h a (mem_succ.2 (.inr rfl))) with h2 | rfl
  · exact mem_irrefl a ((isOrd_of_mem_omega ha).1 b h1 a h2)
  · exact mem_irrefl _ h1

variable {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V)

include hx in
theorem wgt_mem {n : V} (hn : n ∈ (omega : V)) : wgt x n ∈ (omega : V) :=
  omega_induction (P := fun n => wgt x n ∈ (omega : V)) (by prove_def)
    (by rw [wgt_zero]; exact empty_mem_omega) (fun n hn ih => by
      rw [wgt_succ x hn]
      exact succ_mem_omega (addN_mem ih ((mem_Rl.1 hx).app_mem hn))) hn

include hx in
theorem ewt_mem {i : V} (hi : i ∈ (omega : V)) : addN (wgt x i) (app x i) ∈ (omega : V) :=
  addN_mem (wgt_mem hx hi) ((mem_Rl.1 hx).app_mem hi)

include hx in
theorem mem_bi {m : V} : m ∈ bi x ↔ ∃ i, i ∈ (omega : V) ∧ m = addN (wgt x i) (app x i) := by
  rw [bi, mem_sep]
  exact ⟨fun h => h.2, fun ⟨i, hi, h⟩ => ⟨h ▸ ewt_mem hx hi, i, hi, h⟩⟩

include hx in
theorem wgt_strict {i j : V} (hj : j ∈ (omega : V)) (h : i ∈ j) : wgt x i ∈ wgt x j := by
  refine omega_induction (P := fun j => i ∈ j → wgt x i ∈ wgt x j) (by prove_def)
    (fun h => (notMem_empty i h).elim) (fun j hj ih h => ?_) hj h
  have h1 : wgt x j ∈ wgt x (succ j) := by
    rw [wgt_succ x hj]
    rcases (isOrd_of_mem_omega (wgt_mem hx hj)).mem_or_subset
      (isOrd_of_mem_omega (ewt_mem hx hj)) with h2 | h2
    · exact mem_succ.2 (.inl h2)
    · exact mem_succ.2 (.inr (Subset.antisymm (subset_addN _ _) h2))
  rcases mem_succ.1 h with h | rfl
  · exact (isOrd_of_mem_omega (wgt_mem hx (succ_mem_omega hj))).trans (ih h) h1
  · exact h1

include hx in
theorem wgt_mono {i j : V} (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (h : i ⊆ j) :
    wgt x i ⊆ wgt x j := by
  rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hj) with h1 | h1
  · exact (isOrd_of_mem_omega (wgt_mem hx hj)).1 _ (wgt_strict hx hj h1)
  · rw [Subset.antisymm h h1]; exact Subset.refl _

include hx in
theorem subset_wgt {n : V} (hn : n ∈ (omega : V)) : n ⊆ wgt x n := by
  refine omega_induction (P := fun n => n ⊆ wgt x n) (by prove_def)
    (fun z hz => (notMem_empty z hz).elim) (fun n hn ih z hz => ?_) hn
  have h1 := wgt_strict hx (succ_mem_omega hn) (mem_succ.2 (.inr rfl) : n ∈ succ n)
  have h2 := isOrd_of_mem_omega (wgt_mem hx (succ_mem_omega hn))
  rcases mem_succ.1 hz with hz | rfl
  · exact h2.1 _ h1 z (ih z hz)
  · rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega (wgt_mem hx hn)) with h3 | h3
    · exact h2.trans h3 h1
    · rwa [← Subset.antisymm ih h3] at h1

include hx in
/-- If the index `i` has its code element at least at the end of the block of `n`, then `n ≤ i`. -/
theorem subset_of_wgt {n i : V} (hn : n ∈ (omega : V)) (hi : i ∈ (omega : V))
    (h : wgt x n ⊆ addN (wgt x i) (app x i)) : n ⊆ i := by
  refine ((isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hn)).resolve_left fun h1 => ?_
  have h2 : succ i ⊆ n := fun z hz => by
    rcases mem_succ.1 hz with h3 | rfl
    · exact (isOrd_of_mem_omega hn).1 i h1 z h3
    · exact h1
  have h3 := wgt_mono hx (succ_mem_omega hi) hn h2
  rw [wgt_succ x hi] at h3
  exact mem_irrefl _ (h _ (h3 _ (mem_succ.2 (.inr rfl))))

include hx in
theorem ewt_mono {i j : V} (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (h : i ⊆ j) :
    addN (wgt x i) (app x i) ⊆ addN (wgt x j) (app x j) := by
  refine subset_of_succ_subset (ewt_mem hx hi) (ewt_mem hx hj) ?_
  rw [← wgt_succ x hi, ← wgt_succ x hj]
  refine wgt_mono hx (succ_mem_omega hi) (succ_mem_omega hj) fun z hz => ?_
  rcases mem_succ.1 hz with h1 | rfl
  · exact mem_succ.2 (.inl (h z h1))
  · rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hj) with h2 | h2
    · exact mem_succ.2 (.inl h2)
    · exact mem_succ.2 (.inr (Subset.antisymm h h2))

include hx hy in
/-- The restriction of the code to `m ≥ w(x ↾ n)` determines the first `n` digits. -/
theorem app_eq_of_bi {m : V} (hm : m ∈ (omega : V)) (h : bi x ∩ m = bi y ∩ m) {n : V}
    (hn : n ∈ (omega : V)) (hnm : wgt x n ⊆ m) : ∀ i, i ∈ n → app x i = app y i := by
  refine omega_induction (P := fun n => wgt x n ⊆ m → ∀ i, i ∈ n → app x i = app y i)
    (by prove_def) (fun _ i hi => (notMem_empty i hi).elim) (fun n hn ih hnm => ?_) hn hnm
  have hle : wgt x n ⊆ wgt x (succ n) := wgt_mono hx hn (succ_mem_omega hn)
    fun z hz => mem_succ.2 (.inl hz)
  have ih' := ih fun z hz => hnm z (hle z hz)
  have hw : wgt x n = wgt y n := wgt_congr hn ih'
  -- a code element of one real in the block of `n` bounds that of the other
  have key : ∀ {x y : V}, x ∈ Rl V → y ∈ Rl V → bi x ∩ m = bi y ∩ m → wgt x n = wgt y n →
      addN (wgt x n) (app x n) ∈ m → addN (wgt y n) (app y n) ⊆ addN (wgt x n) (app x n) :=
      fun {x y} hx hy h hw h1 => by
    have h2 : addN (wgt x n) (app x n) ∈ bi y ∩ m :=
      h ▸ mem_inter.2 ⟨(mem_bi hx).2 ⟨n, hn, rfl⟩, h1⟩
    obtain ⟨j, hj, h3⟩ := (mem_bi hy).1 (mem_inter.1 h2).1
    have h4 : n ⊆ j := subset_of_wgt hy hn hj (by rw [← h3, ← hw]; exact subset_addN _ _)
    rw [h3]; exact ewt_mono hy hn hj h4
  have h1 : addN (wgt x n) (app x n) ∈ m := hnm _ (by
    rw [wgt_succ x hn]; exact mem_succ.2 (.inr rfl))
  have h2 := key hx hy h hw h1
  have h3 : addN (wgt y n) (app y n) ∈ m := by
    rcases (isOrd_of_mem_omega (ewt_mem hy hn)).mem_or_subset
      (isOrd_of_mem_omega (ewt_mem hx hn)) with h4 | h4
    · exact (isOrd_of_mem_omega hm).trans h4 h1
    · rwa [Subset.antisymm h2 h4]
  have h4 := Subset.antisymm (key hy hx h.symm hw.symm h3) h2
  rw [← hw] at h4
  intro i hi
  rcases mem_succ.1 hi with hi | rfl
  · exact ih' i hi
  · exact addN_inj (isOrd_of_mem_omega ((mem_Rl.1 hx).app_mem hn))
      (isOrd_of_mem_omega ((mem_Rl.1 hy).app_mem hn)) h4

include hx hy in
theorem rst_eq_iff_app {n : V} (hn : n ∈ (omega : V)) :
    rst x n = rst y n ↔ ∀ i, i ∈ n → app x i = app y i := by
  have h1 := mem_omega_subset hn
  constructor
  · intro h i hi
    rw [← (mem_Rl.1 hx).app_rst h1 hi, h, (mem_Rl.1 hy).app_rst h1 hi]
  · intro h
    refine ((mem_Rl.1 hx).rst h1).ext ((mem_Rl.1 hy).rst h1) fun i hi => ?_
    rw [(mem_Rl.1 hx).app_rst h1 hi, (mem_Rl.1 hy).app_rst h1 hi, h i hi]

include hx hy in
theorem rst_eq_of_bi {m n : V} (hm : m ∈ (omega : V)) (h : bi x ∩ m = bi y ∩ m)
    (hn : n ∈ (omega : V)) (hnm : wgt x n ⊆ m) : rst x n = rst y n :=
  (rst_eq_iff_app hx hy hn).2 (app_eq_of_bi hx hy hm h hn hnm)

include hx hy in
/-- The first `n` digits determine the restriction of the code to `w(x ↾ n)`. -/
theorem bi_eq_of_rst {n : V} (hn : n ∈ (omega : V)) (h : rst x n = rst y n) :
    bi x ∩ wgt x n = bi y ∩ wgt x n := by
  have h' := (rst_eq_iff_app hx hy hn).1 h
  have key : ∀ {x y : V}, x ∈ Rl V → y ∈ Rl V → (∀ i, i ∈ n → app x i = app y i) →
      bi x ∩ wgt x n ⊆ bi y := fun {x y} hx hy h z hz => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    obtain ⟨i, hi, rfl⟩ := (mem_bi hx).1 h1
    have h3 : i ∈ n := by
      refine ((isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hn)).resolve_right
        fun h3 => ?_
      have h4 := subset_addN _ (app x i) _ (wgt_mono hx hn hi h3 _ h2)
      exact mem_irrefl _ h4
    refine (mem_bi hy).2 ⟨i, hi, ?_⟩
    rw [h i h3, wgt_congr hi fun j hj => h j ((isOrd_of_mem_omega hn).1 i h3 j hj)]
  have hw : wgt x n = wgt y n := wgt_congr hn h'
  refine Subset.antisymm (fun z hz => mem_inter.2 ⟨key hx hy h' z hz, (mem_inter.1 hz).2⟩)
    fun z hz => mem_inter.2 ⟨key hy hx (fun i hi => (h' i hi).symm) z (hw ▸ hz), (mem_inter.1 hz).2⟩

include hx hy in
theorem bi_inter_eq_of_rst {n : V} (hn : n ∈ (omega : V)) (h : rst x n = rst y n) :
    bi x ∩ n = bi y ∩ n := by
  rw [← inter_inter_of_subset (subset_wgt hx hn), bi_eq_of_rst hx hy hn h,
    inter_inter_of_subset (subset_wgt hx hn)]

include hx hy in
theorem bi_inj (h : bi x = bi y) : x = y :=
  (mem_Rl.1 hx).eq_of_rst (mem_Rl.1 hy) fun _ hn =>
    rst_eq_of_bi hx hy (wgt_mem hx hn) (by rw [h]) hn (Subset.refl _)

end Codes

section Closure

variable [IsZFC V]

/-- Each element of the closure of the set of codes that is unbounded in `ω` is a code. -/
theorem exists_bi_eq {u : V} (hu : u ⊆ omega)
    (h : ∀ m, m ∈ (omega : V) → ∃ x, x ∈ Rl V ∧ u ∩ m = bi x ∩ m)
    (hinf : ∀ n, n ∈ (omega : V) → ∃ p, p ∈ u ∧ n ⊆ p) : ∃ x, x ∈ Rl V ∧ bi x = u := by
  have h1 : ∀ n, n ∈ (omega : V) → ∃ q, pfst q ∈ (omega : V) ∧ ∀ x, x ∈ Rl V →
      bi x ∩ pfst q = u ∩ pfst q → rst x n = psnd q ∧ wgt x n ⊆ pfst q := fun n hn => by
    refine omega_induction (P := fun n => ∃ q, pfst q ∈ (omega : V) ∧ ∀ x, x ∈ Rl V →
      bi x ∩ pfst q = u ∩ pfst q → rst x n = psnd q ∧ wgt x n ⊆ pfst q) (by prove_def) ?_
        (fun n hn ⟨q, hq, ih⟩ => ?_) hn
    · obtain ⟨x₀, hx₀, -⟩ := h ∅ empty_mem_omega
      refine ⟨opair ∅ (rst x₀ ∅), by rw [pfst_opair]; exact empty_mem_omega, fun x hx _ => ?_⟩
      rw [pfst_opair, psnd_opair, wgt_zero]
      exact ⟨(rst_eq_iff_app hx hx₀ empty_mem_omega).2 fun i hi => (notMem_empty i hi).elim,
        Subset.refl _⟩
    · obtain ⟨p, hp, hqp⟩ := hinf _ hq
      have hpω := hu p hp
      have hsp := succ_mem_omega hpω
      obtain ⟨x₀, hx₀, h2⟩ := h _ hsp
      have key : ∀ x, x ∈ Rl V → bi x ∩ succ p = u ∩ succ p → wgt x (succ n) ⊆ succ p :=
          fun x hx h3 => by
        have h4 : p ∈ bi x := (mem_inter.1 (h3 ▸ mem_inter.2 ⟨hp, mem_succ.2 (.inr rfl)⟩ :
          p ∈ bi x ∩ succ p)).1
        obtain ⟨i, hi, h5⟩ := (mem_bi hx).1 h4
        have h6 : pfst q ⊆ succ p := fun z hz => mem_succ.2 (.inl (hqp z hz))
        have h7 := (ih x hx (by
          rw [← inter_inter_of_subset h6, h3, inter_inter_of_subset h6])).2
        have h8 : n ⊆ i := subset_of_wgt hx hn hi (h5 ▸ fun z hz => hqp z (h7 z hz))
        have h9 : succ n ⊆ succ i := fun z hz => by
          rcases mem_succ.1 hz with h | rfl
          · exact mem_succ.2 (.inl (h8 z h))
          · rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hi) with h | h
            · exact mem_succ.2 (.inl h)
            · exact mem_succ.2 (.inr (Subset.antisymm h8 h))
        have h10 := wgt_mono hx (succ_mem_omega hn) (succ_mem_omega hi) h9
        rwa [wgt_succ x hi, ← h5] at h10
      refine ⟨opair (succ p) (rst x₀ (succ n)), by rwa [pfst_opair], fun x hx h3 => ?_⟩
      rw [pfst_opair] at h3 ⊢
      rw [psnd_opair]
      exact ⟨rst_eq_of_bi hx hx₀ hsp (h3.trans h2) (succ_mem_omega hn) (key x hx h3), key x hx h3⟩
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun n q => pfst q ∈ (omega : V) ∧ ∀ x, x ∈ Rl V →
      bi x ∩ pfst q = u ∩ pfst q → rst x n = psnd q ∧ wgt x n ⊆ pfst q) omega h1
  -- two stages have a common real
  have h2 : ∀ n k, n ∈ (omega : V) → k ∈ (omega : V) → ∃ x, x ∈ Rl V ∧
      rst x n = psnd (app g n) ∧ rst x k = psnd (app g k) ∧ u ∩ n = bi x ∩ n := fun n k hn hk => by
    have hle : ∀ a b, a ∈ (omega : V) → b ∈ (omega : V) → ∃ N : V, N ∈ (omega : V) ∧ a ⊆ N ∧ b ⊆ N :=
      fun a b ha hb => (omega_total ha hb).elim (fun h => ⟨b, hb, h, Subset.refl _⟩)
        fun h => ⟨a, ha, Subset.refl _, h⟩
    obtain ⟨M, hM, h3, h4⟩ := hle _ _ (hg n hn).1 (hg k hk).1
    obtain ⟨N, hN, h5, h6⟩ := hle _ _ hM hn
    obtain ⟨x, hx, h7⟩ := h N hN
    have h8 : ∀ a, a ⊆ N → bi x ∩ a = u ∩ a := fun a ha => by
      rw [← inter_inter_of_subset ha, ← h7, inter_inter_of_subset ha]
    exact ⟨x, hx, ((hg n hn).2 x hx (h8 _ fun z hz => h5 z (h3 z hz))).1,
      ((hg k hk).2 x hx (h8 _ fun z hz => h5 z (h4 z hz))).1, (h8 n h6).symm⟩
  let X : V := lam omega fun n => app (psnd (app g (succ n))) n
  have hXa : ∀ n, n ∈ (omega : V) → app X n = app (psnd (app g (succ n))) n := fun n hn => app_lam hn
  have hX : X ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by
    rw [show app (lam omega fun n => app (psnd (app g (succ n))) n) n = _ from hXa n hn]
    obtain ⟨x, hx, h3, -⟩ := h2 (succ n) (succ n) (succ_mem_omega hn) (succ_mem_omega hn)
    rw [← h3, (mem_Rl.1 hx).app_rst (mem_omega_subset (succ_mem_omega hn)) (mem_succ.2 (.inr rfl))]
    exact (mem_Rl.1 hx).app_mem hn)
  refine ⟨X, hX, eq_of_inter_eq (bi_subset X) hu fun n hn => ?_⟩
  obtain ⟨x, hx, h3, -, h4⟩ := h2 n n hn hn
  rw [h4]
  refine (bi_inter_eq_of_rst hx hX hn ((rst_eq_iff_app hx hX hn).2 fun k hk => ?_)).symm
  have hkω := mem_omega_subset hn k hk
  obtain ⟨y, hy, h5, h6, -⟩ := h2 n (succ k) hn (succ_mem_omega hkω)
  rw [hXa k hkω, ← h6, (mem_Rl.1 hy).app_rst (mem_omega_subset (succ_mem_omega hkω))
    (mem_succ.2 (.inr rfl))]
  exact (rst_eq_iff_app hx hy hn).1 (h3.trans h5.symm) k hk

/-- The code of a real is an infinite set. -/
theorem bi_notMem_fins {x : V} (hx : x ∈ Rl V) : bi x ∉ fins (omega : V) := fun h => by
  obtain ⟨n, hn, h1⟩ := fi_bound (mem_fins_of_subset h (Subset.refl (bi x)) : Fi (bi x))
    (R := fun p n => p ∈ n) (by prove_def) (fun _ _ _ _ _ h h1 => h _ h1)
      fun p hp => ⟨succ p, succ_mem_omega (bi_subset x p hp), mem_succ.2 (.inr rfl)⟩
  have h2 := h1 _ ((mem_bi hx).2 ⟨n, hn, rfl⟩)
  exact mem_irrefl _ (subset_addN _ (app x n) _ (subset_wgt hx hn _ h2))

/-! ### Null sets -/

theorem pad_mem_Rl {s : V} (hs : s ∈ FinSeq (omega : V)) :
    pad s ∈ Rl V ∧ rst (pad s) (dom s) = s :=
  ⟨mem_Rl.2 (mem_nb.1 (pad_mem_nb hs)).1, (mem_nb.1 (pad_mem_nb hs)).2⟩

theorem wgt_pad {s : V} (hs : s ∈ FinSeq (omega : V)) : wgt s (dom s) = wgt (pad s) (dom s) := by
  obtain ⟨h1, h2⟩ := pad_mem_Rl hs
  have h3 := (mem_FinSeq_dom hs).1
  refine wgt_congr h3 fun i hi => ?_
  conv_lhs => rw [← h2]
  exact (mem_Rl.1 h1).app_rst (mem_omega_subset h3) hi

/-- A set of reals whose codes form a null set in the Cantor space is null. -/
theorem isNullR_of_nullC {N : V} (hN : N ⊆ Rl V) (h : NullC (repl N bi)) : IsNullR N := fun k hk => by
  obtain ⟨W, hW, hWN⟩ := h k hk
  let B : V → Prop := fun s => ∃ n, n ∈ (omega : V) ∧ n ⊆ wgt s (dom s) ∧
    opair n (bi (pad s) ∩ n) ∈ W
  let S : V := sep (FinSeq omega) fun s => B s ∧ ∀ l, l ∈ dom s → ¬ B (rst s l)
  have hS : ∀ s, s ∈ S ↔ s ∈ FinSeq (omega : V) ∧ B s ∧ ∀ l, l ∈ dom s → ¬ B (rst s l) :=
    fun s => mem_sep
  refine ⟨S, fun s hs => ((hS s).1 hs).1, fun m hm => ?_, fun x hx => ?_⟩
  · -- the finite sequences of small weight give distinct extensions of the nodes of `W`
    refine (prod_leC ?_ (.refl _)).trans (hW m hm)
    refine leC_of (F := fun p => (bi (pad (pfst p)) ∩ wgt (pfst p) (dom (pfst p))) ∪ psnd p)
      (fun p hp => ?_) fun p q hp hq hpq => ?_
    · obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
      obtain ⟨hs, hsm, ht⟩ := opair_mem_massP.1 hp
      obtain ⟨-, ⟨n, hn, hns, h1⟩, -⟩ := (hS s).1 hs
      rw [pfst_opair, psnd_opair]
      refine mem_hit.2 ⟨fun z hz => ?_, n, hn, fun z hz => hsm z (hns z hz), ?_⟩
      · exact (mem_union.1 hz).elim (fun h => hsm z (mem_inter.1 h).2)
          fun h => (mem_sdiff.1 (ht z h)).1
      · convert h1 using 2
        refine SetModel.ext fun z => ?_
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h2, h3⟩ => ⟨h2.elim And.left fun h2 =>
          ((mem_sdiff.1 (ht z h2)).2 (hns z h3)).elim, h3⟩, fun ⟨h2, h3⟩ => ⟨.inl ⟨h2, hns z h3⟩, h3⟩⟩
    · obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
      obtain ⟨s', t', -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hq).1
      obtain ⟨hs, hsm, ht⟩ := opair_mem_massP.1 hp
      obtain ⟨hs', hsm', ht'⟩ := opair_mem_massP.1 hq
      simp only [pfst_opair, psnd_opair] at hpq
      obtain ⟨hsF, hsB, hsM⟩ := (hS s).1 hs
      obtain ⟨hsF', hsB', hsM'⟩ := (hS s').1 hs'
      -- the parts of the union below and above the weight
      have hlow : ∀ {s t : V}, t ⊆ m \ wgt s (dom s) → ∀ a : V, a ⊆ wgt s (dom s) →
          ((bi (pad s) ∩ wgt s (dom s)) ∪ t) ∩ a = bi (pad s) ∩ a := fun {s t} ht a ha => by
        refine SetModel.ext fun z => ?_
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h2, h3⟩ => ⟨h2.elim And.left fun h2 =>
          ((mem_sdiff.1 (ht z h2)).2 (ha z h3)).elim, h3⟩, fun ⟨h2, h3⟩ => ⟨.inl ⟨h2, ha z h3⟩, h3⟩⟩
      have hhigh : ∀ {s t : V}, t ⊆ m \ wgt s (dom s) →
          ((bi (pad s) ∩ wgt s (dom s)) ∪ t) \ wgt s (dom s) = t := fun {s t} ht => by
        refine SetModel.ext fun z => ?_
        simp only [mem_sdiff, mem_union, mem_inter]
        exact ⟨fun ⟨h2, h3⟩ => h2.elim (fun h2 => (h3 h2.2).elim) id,
          fun h2 => ⟨.inr h2, (mem_sdiff.1 (ht z h2)).2⟩⟩
      -- the shorter weight belongs to the shorter sequence
      have key : ∀ {s s' t t' : V}, s ∈ FinSeq (omega : V) → s' ∈ FinSeq (omega : V) → B s →
          (∀ l, l ∈ dom s' → ¬ B (rst s' l)) → t ⊆ m \ wgt s (dom s) → t' ⊆ m \ wgt s' (dom s') →
          wgt s (dom s) ∈ (omega : V) → wgt s (dom s) ⊆ wgt s' (dom s') →
          (bi (pad s) ∩ wgt s (dom s)) ∪ t = (bi (pad s') ∩ wgt s' (dom s')) ∪ t' → s = s' :=
          fun {s s' t t'} hs hs' hB hM' ht ht' hw hww h => by
        obtain ⟨h1, h2⟩ := pad_mem_Rl hs
        obtain ⟨h1', h2'⟩ := pad_mem_Rl hs'
        have hd := (mem_FinSeq_dom hs).1
        have hd' := (mem_FinSeq_dom hs').1
        have h3 : bi (pad s) ∩ wgt s (dom s) = bi (pad s') ∩ wgt s (dom s) := by
          rw [← hlow ht _ (Subset.refl _), h, hlow ht' _ hww]
        have h4 : rst (pad s') (dom s) = s := by
          rw [← rst_eq_of_bi h1 h1' hw h3 hd (by rw [← wgt_pad hs]; exact Subset.refl _), h2]
        rcases (isOrd_of_mem_omega hd).mem_or_subset (isOrd_of_mem_omega hd') with h5 | h5
        · refine (hM' (dom s) h5 ?_).elim
          have h6 : rst s' (dom s) = s := by
            conv_lhs => rw [← h2']
            rw [rst_rst ((isOrd_of_mem_omega hd').1 _ h5), h4]
          rwa [h6]
        · rcases (isOrd_of_mem_omega hd').mem_or_subset (isOrd_of_mem_omega hd) with h6 | h6
          · exfalso
            have h7 := wgt_strict h1' hd h6
            rw [← wgt_pad hs', show wgt (pad s') (dom s) = wgt s (dom s) by
              rw [wgt_pad hs]
              exact wgt_congr hd fun i hi => (rst_eq_iff_app h1' h1 hd).1 (h4.trans h2.symm) i hi] at h7
            exact mem_irrefl _ (hww _ h7)
          · have h7 := Subset.antisymm h6 h5
            rw [h7, h2'] at h4; exact h4.symm
      have hwm : ∀ {s : V}, s ∈ FinSeq (omega : V) → wgt s (dom s) ∈ (omega : V) := fun {s} hs => by
        rw [wgt_pad hs]; exact wgt_mem (pad_mem_Rl hs).1 (mem_FinSeq_dom hs).1
      have hss : s = s' := (omega_total (hwm hsF) (hwm hsF')).elim
        (fun h => key hsF hsF' hsB hsM' ht ht' (hwm hsF) h hpq)
        fun h => (key hsF' hsF hsB' hsM ht' ht (hwm hsF') h hpq.symm).symm
      subst hss
      rw [← hhigh ht, hpq, hhigh ht']
  · have hxR := hN x hx
    obtain ⟨n, hn, h1⟩ := hWN (bi x) (mem_repl_of_mem hx (by prove_def))
    have hrF : ∀ l, l ∈ (omega : V) → rst x l ∈ FinSeq (omega : V) ∧ dom (rst x l) = l := fun l hl =>
      have h := (mem_Rl.1 hxR).rst (mem_omega_subset hl)
      ⟨mem_FinSeq.2 ⟨l, hl, h⟩, h.dom_eq⟩
    have hBn : B (rst x n) := by
      obtain ⟨h2, h3⟩ := hrF n hn
      obtain ⟨h4, h5⟩ := pad_mem_Rl h2
      rw [h3] at h5
      refine ⟨n, hn, ?_, ?_⟩
      · rw [wgt_pad h2, h3]; exact subset_wgt h4 hn
      · rwa [bi_inter_eq_of_rst h4 hxR hn h5]
    obtain ⟨l, -, ⟨hl, h2⟩, h3⟩ := (isOrd_of_mem_omega hn).exists_least
      (P := fun l => l ∈ (omega : V) ∧ B (rst x l)) ⟨hn, hBn⟩
    refine ⟨l, hl, (hS _).2 ⟨(hrF l hl).1, h2, fun j hj hjB => ?_⟩⟩
    rw [(hrF l hl).2] at hj
    rw [rst_rst ((isOrd_of_mem_omega hl).1 j hj)] at hjB
    exact h3 j hj ⟨mem_omega_subset hl j hj, hjB⟩

end Closure

end DerivedModel
