module

public import DerivedModel.Section6.HomWadge
public import SetModel.UniversallyBaire.FlipOfChoice

/-!
# The flip set of a wellorder of the reals

Two reals are equivalent if they differ at finitely many digits. For a set `B` of reals such that
`{(x, y) : jn x y ∈ B}` is a wellorder of the reals, `flipO B` is the set of the reals `z` that differ from
the least element of their class at an even number of places. The change of a digit of `z` from `0` to `1`
changes the membership in `flipO B` (`flip_flipO`).

* `EvD w z`: from some place on, the parity of the number of the differences of `w` and `z` is even.
* `evD_iff`: this is a condition with quantifiers over the reals and the natural numbers.
* `not_mem_homLt_of_min`: `B` is not in `Hom_{<l}`, for a limit `l` of Woodin cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Parity

variable {V : Type u} [L.Structure V] [IsZF V] {n w z B : V}

/-- The number of the differences of `w` and `z` below `k` is even for all large `k`. -/
def EvD (w z : V) : Prop :=
  ∃ N, N ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → N ⊆ k → parC w z k = ∅

@[defn] protected theorem DP.evD {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => EvD (f c) (g c) := by unfold DerivedModel.EvD; prove_def

theorem evD_iff_of_eq {N : V} (hN : N ∈ (omega : V))
    (h : ∀ i, i ∈ (omega : V) → N ⊆ i → app z i = app w i) : EvD w z ↔ parC w z N = ∅ := by
  constructor
  · rintro ⟨N', hN', h4⟩
    obtain ⟨k, hk, h5, h6⟩ := exists_omega_max hN' hN
    rw [← parC_eq hN hk h ((isOrd_of_mem_omega hk).1 N h6)]
    exact h4 k hk h5
  · exact fun h4 => ⟨N, hN, fun k hk hNk => by rw [parC_eq hN hk h hNk, h4]⟩

/-- The change of a digit from `0` to `1` changes the parity. -/
theorem evD_flp (hn : n ∈ (omega : V)) (hz : IsFunc z omega omega) (h0 : app z n = ∅) (hw : w ∈ fcl z) :
    EvD w z ↔ ¬ EvD w (flp n z) := by
  obtain ⟨-, M, hM, h1⟩ := mem_fcl.1 hw
  obtain ⟨N, hN, hMN, hnN⟩ := exists_omega_max hM hn
  have h2 : ∀ i, i ∈ (omega : V) → N ⊆ i → app z i = app w i :=
    fun i hi hNi => (h1 i hi fun x hx => hNi x (hMN x hx)).symm
  have h3 : ∀ i, i ∈ (omega : V) → N ⊆ i → app (flp n z) i = app w i := fun i hi hNi => by
    rw [app_flp_ne (i := i) (n := n) (by rwa [hz.dom_eq]) fun h4 =>
      mem_irrefl i (by have h5 := hNi n hnN; rwa [← h4] at h5), h2 i hi hNi]
  rw [evD_iff_of_eq hN h2, evD_iff_of_eq hN h3, (parC_flp hz h0 hN).2 hnN]
  rcases parC_cases (m := w) (z := z) hN with h4 | h4
  · rw [h4, swp_empty]; exact iff_of_true rfl succ_empty_ne
  · rw [h4, swp_one]; exact iff_of_false succ_empty_ne (not_not.2 rfl)

/-- The real `p` counts the parities of the differences of `w` and `z`. -/
def IsDiffPar (w z p : V) : Prop :=
  app p ∅ = ∅ ∧ ∀ k, k ∈ (omega : V) →
    ((app z k = ∅ ↔ app w k = ∅) → (app p (succ k) = ∅ ↔ app p k = ∅)) ∧
      (¬ (app z k = ∅ ↔ app w k = ∅) → (app p (succ k) = ∅ ↔ ¬ app p k = ∅))

theorem IsDiffPar.app_eq {p k : V} (h : IsDiffPar w z p) (hk : k ∈ (omega : V)) :
    app p k = ∅ ↔ parC w z k = ∅ := by
  classical
  refine omega_induction (P := fun k => app p k = ∅ ↔ parC w z k = ∅) (by prove_def)
    (iff_of_true h.1 parC_empty) (fun k hk ih => ?_) hk
  rw [parC_succ hk]
  by_cases h1 : app z k = ∅ ↔ app w k = ∅
  · rw [ite_eq_left h1, (h.2 k hk).1 h1, ih]
  · rw [ite_eq_right h1, (h.2 k hk).2 h1, ih]
    rcases parC_cases (m := w) (z := z) hk with h2 | h2
    · rw [h2, swp_empty]; exact iff_of_false (not_not.2 rfl) succ_empty_ne
    · rw [h2, swp_one]; exact iff_of_true succ_empty_ne rfl

theorem exists_isDiffPar (w z : V) : ∃ p, p ∈ Rl V ∧ IsDiffPar w z p := by
  classical
  have h1 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => parC w z k) k = parC w z k :=
    fun k hk => app_lam hk
  refine ⟨lam omega fun k => parC w z k, mem_Rl.2 ((isFn_lam _).isFunc fun k hk => ?_), ?_,
    fun k hk => ?_⟩
  · rw [h1 k hk]
    rcases parC_cases (m := w) (z := z) hk with h2 | h2 <;> rw [h2]
    exacts [empty_mem_omega, succ_mem_omega empty_mem_omega]
  · rw [h1 _ empty_mem_omega, parC_empty]
  · rw [h1 k hk, h1 _ (succ_mem_omega hk), parC_succ hk]
    refine ⟨fun h => by rw [ite_eq_left h], fun h => ?_⟩
    rw [ite_eq_right h]
    rcases parC_cases (m := w) (z := z) hk with h2 | h2
    · rw [h2, swp_empty]; exact iff_of_false succ_empty_ne (not_not.2 rfl)
    · rw [h2, swp_one]; exact iff_of_true rfl succ_empty_ne

theorem subset_iff_notMem {N k : V} (hN : N ∈ (omega : V)) (hk : k ∈ (omega : V)) : N ⊆ k ↔ k ∉ N := by
  refine ⟨fun h h1 => mem_irrefl k (h k h1), fun h => ?_⟩
  rcases (isOrd_of_mem_omega hN).trichotomy (isOrd_of_mem_omega hk) with h1 | h1 | h1
  · exact (isOrd_of_mem_omega hk).1 N h1
  · rw [h1]; exact Subset.refl _
  · exact (h h1).elim

theorem evD_iff : EvD w z ↔ ∃ p, p ∈ Rl V ∧ IsDiffPar w z p ∧
    ∃ N, N ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → ¬ k ∈ N → app p k = ∅ := by
  constructor
  · rintro ⟨N, hN, h⟩
    obtain ⟨p, hp, h1⟩ := exists_isDiffPar w z
    exact ⟨p, hp, h1, N, hN, fun k hk h2 => (h1.app_eq hk).2 (h k hk ((subset_iff_notMem hN hk).2 h2))⟩
  · rintro ⟨p, -, h1, N, hN, h⟩
    exact ⟨N, hN, fun k hk h2 => (h1.app_eq hk).1 (h k hk ((subset_iff_notMem hN hk).1 h2))⟩

theorem mem_fcl_iff : w ∈ fcl z ↔ w ∈ Rl V ∧
    ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → ¬ k ∈ m → app w k = app z k := by
  rw [mem_fcl]
  exact and_congr_right fun _ => exists_congr fun m => and_congr_right fun hm => forall_congr' fun k =>
    imp_congr_right fun hk => imp_congr_left (subset_iff_notMem hm hk)

theorem self_mem_fcl (hz : z ∈ Rl V) : z ∈ fcl z :=
  mem_fcl.2 ⟨hz, ∅, empty_mem_omega, fun _ _ _ => rfl⟩

/-! ### The flip set -/

/-- The set of the reals `z` that differ at an even number of places from a real `w` that is minimal in the
class of `z` in the order `{(x, y) : jn x y ∈ B}`. -/
noncomputable def flipO (B : V) : V := sep (Rl V) fun z =>
  ∃ w, w ∈ fcl z ∧ (∀ w', w' ∈ fcl z → jn w' w ∉ B) ∧ EvD w z

theorem mem_flipO : z ∈ flipO B ↔ z ∈ Rl V ∧
    ∃ w, w ∈ fcl z ∧ (∀ w', w' ∈ fcl z → jn w' w ∉ B) ∧ EvD w z := mem_sep

/-- **A wellorder of the reals gives a flip set.** -/
theorem flip_flipO (h1 : ∀ S : V, S ⊆ Rl V → (∃ x, x ∈ S) → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → jn y m ∉ B)
    (h2 : ∀ x y, x ∈ Rl V → y ∈ Rl V → jn x y ∈ B ∨ x = y ∨ jn y x ∈ B) (hn : n ∈ (omega : V))
    (hz : IsFunc z omega omega) (h0 : app z n = ∅) : z ∈ flipO B ↔ flp n z ∉ flipO B := by
  obtain ⟨m, hm, h3⟩ := h1 (fcl z) (fun x hx => (mem_fcl.1 hx).1) ⟨z, self_mem_fcl (mem_Rl.2 hz)⟩
  have key : ∀ y : V, (∃ w, w ∈ fcl z ∧ (∀ w', w' ∈ fcl z → jn w' w ∉ B) ∧ EvD w y) ↔ EvD m y := fun y => by
    refine ⟨fun ⟨w, hw, h4, h5⟩ => ?_, fun h => ⟨m, hm, h3, h⟩⟩
    rcases h2 w m (mem_fcl.1 hw).1 (mem_fcl.1 hm).1 with h6 | rfl | h6
    · exact (h3 w hw h6).elim
    · exact h5
    · exact (h4 m hm h6).elim
  rw [mem_flipO, mem_flipO, and_iff_right (mem_Rl.2 hz), and_iff_right (mem_Rl.2 (isFunc_flp hz)),
    fcl_flp hn hz, key, key]
  exact evD_flp hn hz h0 hm

end Parity

/-- The flip set is given by a real formula with the predicate `B`. -/
theorem UR.flipO : UR.{u} fun A B (c : Fin 1 → A) => ∃ w, w ∈ fcl (c 0) ∧
    (∀ w', w' ∈ fcl (c 0) → jn w' w ∉ B) ∧ EvD w (c 0) := by
  simp only [mem_fcl_iff, evD_iff, IsDiffPar, and_assoc, and_imp]
  prove_ur

/-- A set `B` in `Hom_{<l}` does not define a wellorder of the reals. -/
theorem not_mem_homLt_of_min {V : Type u} [L.Structure V] [IsZFC V] {l B : V} (hl : IsLimWoodin l)
    (h1 : ∀ S : V, S ⊆ Rl V → (∃ x, x ∈ S) → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → jn y m ∉ B)
    (h2 : ∀ x y, x ∈ Rl V → y ∈ Rl V → jn x y ∈ B ∨ x = y ∨ jn y x ∈ B) : B ∉ HomLt l omega := fun hB =>
  HomLt.false_of_flip hl (HomLt.sep_UR hl hB (P := fun _ B z => ∃ w, w ∈ fcl z ∧
    (∀ w', w' ∈ fcl z → jn w' w ∉ B) ∧ EvD w z) UR.flipO fun _ => mem_flipO) fun _ hn _ hz h0 =>
      flip_flipO h1 h2 hn hz h0

end DerivedModel
