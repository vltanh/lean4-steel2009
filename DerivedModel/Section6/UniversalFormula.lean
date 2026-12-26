module

public import DerivedModel.Section3.Closure
public import DerivedModel.Section6.Defs
public import DerivedModel.Section7.Theorem7_1Codes

/-!
# One formula for all `(Σ²₁)^{Hom_{<l}}` definitions of reals

In a model as in Remark 6.2 of J. R. Steel, *The derived model theorem*, every real is
`(Σ²₁)^{Hom_{<l}}` in a countable ordinal, by a formula that depends on the real. Remarks 6.3 and
6.4 quantify over these definitions, so they need one formula.

* `rfCode ψ`: the number of the real formula `ψ`.
* `TrStep E k n x`, `IsTrSeq E K`: the set `E` of reals codes the truth values of the formulas in
  stages `k ≤ K`, `mk (pr k n) x ∈ E` for the truth of the formula with the number `n` at the
  sections of `x`. Stage `k` is right for the formulas of depth at most `k` (`exists_depth`).
* `exists_isTrSeq`: for a set in `Hom_{<l}` and a standard `K` there is such a set `E` in
  `Hom_{<l}`.
* `UnRel E a y`: the universal relation. The index `a` is a real that consists of the number of a
  formula and a code of an ordinal. `UR.unRel`: one real formula defines it in all models.
* `RealsSigHom.exists_index`: if every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal, then every
  real is the unique `y` with `∃ E ∈ Hom_{<l}, UnRel E a y` for some index `a`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The truth of real formulas in stages -/

section Step

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The truth value at `x` of the formula with the number `n` in the stage `k`, in terms of the
stage before `k`. The first part of `E`, with the tag `0`, is the set of reals that the formulas are
about. -/
def TrStep (E k n x : V) : Prop :=
  (∃ i, i ∈ (omega : V) ∧ n = pr (num 0) i ∧ mk (num 0) (sc x i) ∈ E) ∨
  (∃ i, i ∈ (omega : V) ∧ ∃ j, j ∈ (omega : V) ∧ ∃ m, m ∈ (omega : V) ∧ n = pr (num 1) (pr i (pr j m)) ∧
    evn (sc x i) = sc x j ∧ odd (sc x i) = sc x m) ∨
  (∃ i, i ∈ (omega : V) ∧ ∃ j, j ∈ (omega : V) ∧ ∃ m, m ∈ (omega : V) ∧ n = pr (num 2) (pr i (pr j m)) ∧
    sc x i = sc (sc x j) (app (sc x m) ∅)) ∨
  (∃ i, i ∈ (omega : V) ∧ ∃ j, j ∈ (omega : V) ∧ ∃ m, m ∈ (omega : V) ∧ n = pr (num 3) (pr i (pr j m)) ∧
    app (sc x i) (app (sc x j) ∅) = app (sc x m) ∅) ∨
  (∃ i, i ∈ (omega : V) ∧ ∃ j, j ∈ (omega : V) ∧ n = pr (num 4) (pr i j) ∧
    app (sc x j) ∅ = succ (app (sc x i) ∅)) ∨
  ∃ h, h ∈ (omega : V) ∧ k = succ h ∧
    ((∃ a, a ∈ (omega : V) ∧ ∃ b, b ∈ (omega : V) ∧ n = pr (num 5) (pr a b) ∧
      (mk (pr h a) x ∈ E → mk (pr h b) x ∈ E)) ∨
    ∃ j, j ∈ (omega : V) ∧ ∃ a, a ∈ (omega : V) ∧ n = pr (num 6) (pr j a) ∧
      ∀ y, y ∈ Rl V → (∀ i, i ∈ (omega : V) → i ∈ j → sc y i = sc x i) → mk (pr h a) y ∈ E)

/-- The stages up to `K` of the set `E` are truth values. -/
def IsTrSeq (E K : V) : Prop := ∀ k, k ∈ (omega : V) → k ∈ succ K → ∀ n, n ∈ (omega : V) →
  ∀ x, x ∈ Rl V → (mk (pr k n) x ∈ E ↔ TrStep E k n x)

/-- The set of reals that the formulas are about. -/
noncomputable def trBase (E : V) : V := sep (Rl V) fun y => mk (num 0) y ∈ E

theorem mem_trBase {E y : V} : y ∈ trBase E ↔ y ∈ Rl V ∧ mk (num 0) y ∈ E := by
  unfold trBase; exact mem_sep

variable (V) in
/-- The number of a real formula. -/
noncomputable def rfCode : ∀ {n : ℕ}, RF n → V
  | _, .falsum => pr (num 7) ∅
  | _, .mem i => pr (num 0) (num i)
  | _, .jn i j m => pr (num 1) (pr (num i) (pr (num j) (num m)))
  | _, .sec i j m => pr (num 2) (pr (num i) (pr (num j) (num m)))
  | _, .val i j m => pr (num 3) (pr (num i) (pr (num j) (num m)))
  | _, .suc i j => pr (num 4) (pr (num i) (num j))
  | _, .imp φ ψ => pr (num 5) (pr (rfCode φ) (rfCode ψ))
  | n, .all φ => pr (num 6) (pr (num n) (rfCode φ))

theorem rfCode_mem : ∀ {n : ℕ} (φ : RF n), rfCode V φ ∈ (omega : V)
  | _, .falsum => pr_mem (num_mem_omega _) empty_mem_omega
  | _, .mem _ => pr_mem (num_mem_omega _) (num_mem_omega _)
  | _, .jn _ _ _ => pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (num_mem_omega _)))
  | _, .sec _ _ _ => pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (num_mem_omega _)))
  | _, .val _ _ _ => pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (num_mem_omega _)))
  | _, .suc _ _ => pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (num_mem_omega _))
  | _, .imp φ ψ => pr_mem (num_mem_omega _) (pr_mem (rfCode_mem φ) (rfCode_mem ψ))
  | _, .all φ => pr_mem (num_mem_omega _) (pr_mem (num_mem_omega _) (rfCode_mem φ))

section Clauses

variable {E k x a b i j m : V}

private theorem pr_num_iff {s t : ℕ} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    pr (num s) a = pr (num t) b ↔ s = t ∧ a = b :=
  ⟨fun h => let ⟨h1, h2⟩ := pr_inj (num_mem_omega s) ha (num_mem_omega t) hb h; ⟨num_inj h1, h2⟩,
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private theorem no2 {s t : ℕ} (hst : s ≠ t) (ha : a ∈ (omega : V)) {P : V → V → Prop} :
    ¬ ∃ i, i ∈ (omega : V) ∧ ∃ j, j ∈ (omega : V) ∧ pr (num s) a = pr (num t) (pr i j) ∧ P i j :=
  fun ⟨_, hi, _, hj, h, _⟩ => hst ((pr_num_iff ha (pr_mem hi hj)).1 h).1

private theorem no3 {s t : ℕ} (hst : s ≠ t) (ha : a ∈ (omega : V)) {P : V → V → V → Prop} :
    ¬ ∃ i, i ∈ (omega : V) ∧ ∃ j, j ∈ (omega : V) ∧ ∃ m, m ∈ (omega : V) ∧
      pr (num s) a = pr (num t) (pr i (pr j m)) ∧ P i j m :=
  fun ⟨_, hi, _, hj, _, hm, h, _⟩ => hst ((pr_num_iff ha (pr_mem hi (pr_mem hj hm))).1 h).1

private theorem no1 {s t : ℕ} (hst : s ≠ t) (ha : a ∈ (omega : V)) {P : V → Prop} :
    ¬ ∃ i, i ∈ (omega : V) ∧ pr (num s) a = pr (num t) i ∧ P i :=
  fun ⟨_, hi, h, _⟩ => hst ((pr_num_iff ha hi).1 h).1

private theorem yes3 {s : ℕ} (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (hm : m ∈ (omega : V))
    {P : V → V → V → Prop} : (∃ i', i' ∈ (omega : V) ∧ ∃ j', j' ∈ (omega : V) ∧ ∃ m', m' ∈ (omega : V) ∧
      pr (num s) (pr i (pr j m)) = pr (num s) (pr i' (pr j' m')) ∧ P i' j' m') ↔ P i j m := by
  constructor
  · rintro ⟨i', hi', j', hj', m', hm', h, h1⟩
    obtain ⟨-, h2⟩ := (pr_num_iff (pr_mem hi (pr_mem hj hm)) (pr_mem hi' (pr_mem hj' hm'))).1 h
    obtain ⟨rfl, h3⟩ := pr_inj hi (pr_mem hj hm) hi' (pr_mem hj' hm') h2
    obtain ⟨rfl, rfl⟩ := pr_inj hj hm hj' hm' h3
    exact h1
  · exact fun h => ⟨i, hi, j, hj, m, hm, rfl, h⟩

private theorem yes2 {s : ℕ} (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) {P : V → V → Prop} :
    (∃ i', i' ∈ (omega : V) ∧ ∃ j', j' ∈ (omega : V) ∧ pr (num s) (pr i j) = pr (num s) (pr i' j') ∧
      P i' j') ↔ P i j := by
  constructor
  · rintro ⟨i', hi', j', hj', h, h1⟩
    obtain ⟨-, h2⟩ := (pr_num_iff (pr_mem hi hj) (pr_mem hi' hj')).1 h
    obtain ⟨rfl, rfl⟩ := pr_inj hi hj hi' hj' h2
    exact h1
  · exact fun h => ⟨i, hi, j, hj, rfl, h⟩

private theorem noS {s : ℕ} (h5 : s ≠ 5) (h6 : s ≠ 6) (ha : a ∈ (omega : V)) {P : V → V → V → Prop}
    {Q : V → V → V → Prop} : ¬ ∃ h, h ∈ (omega : V) ∧ k = succ h ∧
      ((∃ a', a' ∈ (omega : V) ∧ ∃ b, b ∈ (omega : V) ∧ pr (num s) a = pr (num 5) (pr a' b) ∧ P h a' b) ∨
        ∃ j, j ∈ (omega : V) ∧ ∃ a', a' ∈ (omega : V) ∧ pr (num s) a = pr (num 6) (pr j a') ∧ Q h j a') :=
  fun ⟨_, _, _, h⟩ => h.elim (no2 h5 ha) (no2 h6 ha)

theorem trStep_falsum : ¬ TrStep E k (pr (num 7) ∅) x := by
  have h0 := empty_mem_omega (V := V)
  rintro (h | h | h | h | h | h)
  exacts [no1 (by decide) h0 h, no3 (by decide) h0 h, no3 (by decide) h0 h, no3 (by decide) h0 h,
    no2 (by decide) h0 h, noS (by decide) (by decide) h0 h]

theorem trStep_mem (hi : i ∈ (omega : V)) :
    TrStep E k (pr (num 0) i) x ↔ mk (num 0) (sc x i) ∈ E := by
  constructor
  · rintro (⟨i', hi', h, h1⟩ | h | h | h | h | h)
    · rwa [((pr_num_iff hi hi').1 h).2]
    exacts [(no3 (by decide) hi h).elim, (no3 (by decide) hi h).elim, (no3 (by decide) hi h).elim,
      (no2 (by decide) hi h).elim, (noS (by decide) (by decide) hi h).elim]
  · exact fun h => .inl ⟨i, hi, rfl, h⟩

theorem trStep_jn (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (hm : m ∈ (omega : V)) :
    TrStep E k (pr (num 1) (pr i (pr j m))) x ↔ evn (sc x i) = sc x j ∧ odd (sc x i) = sc x m := by
  have h0 := pr_mem hi (pr_mem hj hm)
  constructor
  · rintro (h | h | h | h | h | h)
    exacts [(no1 (by decide) h0 h).elim, (yes3 hi hj hm).1 h, (no3 (by decide) h0 h).elim,
      (no3 (by decide) h0 h).elim, (no2 (by decide) h0 h).elim, (noS (by decide) (by decide) h0 h).elim]
  · exact fun h => .inr (.inl ((yes3 hi hj hm (P := fun i j m => evn (sc x i) = sc x j ∧
      odd (sc x i) = sc x m)).2 h))

theorem trStep_sec (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (hm : m ∈ (omega : V)) :
    TrStep E k (pr (num 2) (pr i (pr j m))) x ↔ sc x i = sc (sc x j) (app (sc x m) ∅) := by
  have h0 := pr_mem hi (pr_mem hj hm)
  constructor
  · rintro (h | h | h | h | h | h)
    exacts [(no1 (by decide) h0 h).elim, (no3 (by decide) h0 h).elim, (yes3 hi hj hm).1 h,
      (no3 (by decide) h0 h).elim, (no2 (by decide) h0 h).elim, (noS (by decide) (by decide) h0 h).elim]
  · exact fun h => .inr (.inr (.inl ((yes3 hi hj hm (P := fun i j m =>
      sc x i = sc (sc x j) (app (sc x m) ∅))).2 h)))

theorem trStep_val (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (hm : m ∈ (omega : V)) :
    TrStep E k (pr (num 3) (pr i (pr j m))) x ↔ app (sc x i) (app (sc x j) ∅) = app (sc x m) ∅ := by
  have h0 := pr_mem hi (pr_mem hj hm)
  constructor
  · rintro (h | h | h | h | h | h)
    exacts [(no1 (by decide) h0 h).elim, (no3 (by decide) h0 h).elim, (no3 (by decide) h0 h).elim,
      (yes3 hi hj hm).1 h, (no2 (by decide) h0 h).elim, (noS (by decide) (by decide) h0 h).elim]
  · exact fun h => .inr (.inr (.inr (.inl ((yes3 hi hj hm (P := fun i j m =>
      app (sc x i) (app (sc x j) ∅) = app (sc x m) ∅)).2 h))))

theorem trStep_suc (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) :
    TrStep E k (pr (num 4) (pr i j)) x ↔ app (sc x j) ∅ = succ (app (sc x i) ∅) := by
  have h0 := pr_mem hi hj
  constructor
  · rintro (h | h | h | h | h | h)
    exacts [(no1 (by decide) h0 h).elim, (no3 (by decide) h0 h).elim, (no3 (by decide) h0 h).elim,
      (no3 (by decide) h0 h).elim, (yes2 hi hj).1 h, (noS (by decide) (by decide) h0 h).elim]
  · exact fun h => .inr (.inr (.inr (.inr (.inl ((yes2 hi hj (P := fun i j =>
      app (sc x j) ∅ = succ (app (sc x i) ∅))).2 h)))))

theorem trStep_imp {h : V} (hh : h ∈ (omega : V)) (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    TrStep E (succ h) (pr (num 5) (pr a b)) x ↔ (mk (pr h a) x ∈ E → mk (pr h b) x ∈ E) := by
  have h0 := pr_mem ha hb
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1 | ⟨h', hh', h2, h1 | h1⟩)
    · exact (no1 (by decide) h0 h1).elim
    · exact (no3 (by decide) h0 h1).elim
    · exact (no3 (by decide) h0 h1).elim
    · exact (no3 (by decide) h0 h1).elim
    · exact (no2 (by decide) h0 h1).elim
    · obtain rfl := succ_inj h2
      exact (yes2 ha hb (P := fun a b => mk (pr h a) x ∈ E → mk (pr h b) x ∈ E)).1 h1
    · exact (no2 (by decide) h0 h1).elim
  · exact fun h1 => .inr (.inr (.inr (.inr (.inr ⟨h, hh, rfl, .inl ((yes2 ha hb (P := fun a b =>
      mk (pr h a) x ∈ E → mk (pr h b) x ∈ E)).2 h1)⟩))))

theorem trStep_all {h : V} (hh : h ∈ (omega : V)) (hj : j ∈ (omega : V)) (ha : a ∈ (omega : V)) :
    TrStep E (succ h) (pr (num 6) (pr j a)) x ↔ ∀ y, y ∈ Rl V →
      (∀ i, i ∈ (omega : V) → i ∈ j → sc y i = sc x i) → mk (pr h a) y ∈ E := by
  have h0 := pr_mem hj ha
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1 | ⟨h', hh', h2, h1 | h1⟩)
    · exact (no1 (by decide) h0 h1).elim
    · exact (no3 (by decide) h0 h1).elim
    · exact (no3 (by decide) h0 h1).elim
    · exact (no3 (by decide) h0 h1).elim
    · exact (no2 (by decide) h0 h1).elim
    · exact (no2 (by decide) h0 h1).elim
    · obtain rfl := succ_inj h2
      exact (yes2 hj ha (P := fun j a => ∀ y, y ∈ Rl V →
        (∀ i, i ∈ (omega : V) → i ∈ j → sc y i = sc x i) → mk (pr h a) y ∈ E)).1 h1
  · exact fun h1 => .inr (.inr (.inr (.inr (.inr ⟨h, hh, rfl, .inr ((yes2 hj ha (P := fun j a =>
      ∀ y, y ∈ Rl V → (∀ i, i ∈ (omega : V) → i ∈ j → sc y i = sc x i) → mk (pr h a) y ∈ E)).2 h1)⟩))))

end Clauses

theorem num_subset_num {i j : ℕ} (h : i ≤ j) : (num i : V) ⊆ num j := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact (isOrd_of_mem_omega (num_mem_omega j)).1 _ (num_mem_num h)
  · exact Subset.refl _

/-- In the stages from the depth of the formula `ψ` on, the truth values for `ψ` are right. -/
theorem exists_depth : ∀ {n : ℕ} (ψ : RF n), ∃ d : ℕ, ∀ {E K k x : V} {c : Fin n → V},
    K ∈ (omega : V) → IsTrSeq E K → k ∈ (omega : V) → k ∈ succ K → num d ⊆ k → x ∈ Rl V →
      (∀ i : Fin n, sc x (num i) = c i) → (mk (pr k (rfCode V ψ)) x ∈ E ↔ ψ.Real (trBase E) c)
  | _, .falsum => ⟨0, fun _ hE hk hkK _ hx _ =>
      (hE _ hk hkK _ (rfCode_mem _) _ hx).trans (iff_of_false trStep_falsum id)⟩
  | _, .mem i => ⟨0, fun _ hE hk hkK _ hx hc => by
      refine (hE _ hk hkK _ (rfCode_mem _) _ hx).trans ((trStep_mem (num_mem_omega _)).trans ?_)
      rw [RF.Real, mem_trBase, ← hc, and_iff_right (sc_mem hx (num_mem_omega _))]⟩
  | _, .jn i j m => ⟨0, fun _ hE hk hkK _ hx hc => by
      refine (hE _ hk hkK _ (rfCode_mem _) _ hx).trans
        ((trStep_jn (num_mem_omega _) (num_mem_omega _) (num_mem_omega _)).trans ?_)
      rw [RF.Real, ← hc, ← hc, ← hc]⟩
  | _, .sec i j m => ⟨0, fun _ hE hk hkK _ hx hc => by
      refine (hE _ hk hkK _ (rfCode_mem _) _ hx).trans
        ((trStep_sec (num_mem_omega _) (num_mem_omega _) (num_mem_omega _)).trans ?_)
      rw [RF.Real, ← hc, ← hc, ← hc]⟩
  | _, .val i j m => ⟨0, fun _ hE hk hkK _ hx hc => by
      refine (hE _ hk hkK _ (rfCode_mem _) _ hx).trans
        ((trStep_val (num_mem_omega _) (num_mem_omega _) (num_mem_omega _)).trans ?_)
      rw [RF.Real, ← hc, ← hc, ← hc]⟩
  | _, .suc i j => ⟨0, fun _ hE hk hkK _ hx hc => by
      refine (hE _ hk hkK _ (rfCode_mem _) _ hx).trans
        ((trStep_suc (num_mem_omega _) (num_mem_omega _)).trans ?_)
      rw [RF.Real, ← hc, ← hc]⟩
  | _, .imp φ ψ => by
    obtain ⟨d₁, h₁⟩ := exists_depth φ
    obtain ⟨d₂, h₂⟩ := exists_depth ψ
    refine ⟨max d₁ d₂ + 1, fun {E K k x c} hK hE hk hkK hd hx hc => ?_⟩
    obtain ⟨h, hh, rfl, hhK, hdh⟩ := exists_pred hK hk hkK hd
    refine (hE _ hk hkK _ (rfCode_mem _) _ hx).trans
      ((trStep_imp hh (rfCode_mem φ) (rfCode_mem ψ)).trans (imp_congr ?_ ?_))
    · exact h₁ hK hE hh hhK (Subset.trans (num_subset_num (le_max_left _ _)) hdh) hx hc
    · exact h₂ hK hE hh hhK (Subset.trans (num_subset_num (le_max_right _ _)) hdh) hx hc
  | n, .all φ => by
    obtain ⟨d, h₁⟩ := exists_depth φ
    refine ⟨d + 1, fun {E K k x c} hK hE hk hkK hd hx hc => ?_⟩
    obtain ⟨h, hh, rfl, hhK, hdh⟩ := exists_pred hK hk hkK hd
    refine (hE _ hk hkK _ (rfCode_mem _) _ hx).trans
      ((trStep_all hh (num_mem_omega n) (rfCode_mem φ)).trans ?_)
    constructor
    · intro h2 y hy
      obtain ⟨w, hw, h3⟩ := exists_update hx hy n
      refine (h₁ hK hE hh hhK hdh hw fun i => ?_).1 (h2 w hw fun i hi hin => ?_)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact h3.2
        · rw [Fin.snoc_castSucc, ← hc]; exact h3.1 _ (num_mem_omega _) (num_mem_num i.2)
      · exact h3.1 i hi hin
    · intro h2 y hy h3
      refine (h₁ hK hE hh hhK hdh hy (c := Fin.snoc c (sc y (num n))) fun i => ?_).2
        (h2 _ (sc_mem hy (num_mem_omega _)))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc, ← hc]; exact h3 _ (num_mem_omega _) (num_mem_num i.2)
where
  exists_pred {K k : V} {d : ℕ} (hK : K ∈ (omega : V)) (hk : k ∈ (omega : V)) (hkK : k ∈ succ K)
      (hd : num (d + 1) ⊆ k) : ∃ h, h ∈ (omega : V) ∧ k = succ h ∧ h ∈ succ K ∧ num d ⊆ h := by
    have h0 : (num d : V) ∈ k := hd _ (mem_succ.2 (.inr rfl))
    rcases omega_cases hk with rfl | ⟨h, hh, rfl⟩
    · exact (notMem_empty _ h0).elim
    · refine ⟨h, hh, rfl, (isOrd_of_mem_omega (succ_mem_omega hK)).1 _ hkK _ (mem_succ.2 (.inr rfl)), ?_⟩
      rcases mem_succ.1 h0 with h1 | h1
      · exact (isOrd_of_mem_omega hh).1 _ h1
      · rw [h1]; exact Subset.refl _
  exists_update {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (n : ℕ) : ∃ w, w ∈ Rl V ∧
      (∀ i, i ∈ (omega : V) → i ∈ (num n : V) → sc w i = sc x i) ∧ sc w (num n) = y := by
    classical
    have hd : DT fun c : Fin 1 → V => if c 0 ∈ (num n : V) then sc x (c 0) else y :=
      .ite (by prove_def) (by prove_def) (by prove_def)
    obtain ⟨w, hw, h⟩ := exists_sc_of (F := fun i => if i ∈ (num n : V) then sc x i else y)
      (fun i hi => by
        by_cases h : i ∈ (num n : V)
        · rw [ite_eq_left h]; exact sc_mem hx hi
        · rw [ite_eq_right h]; exact hy) hd
    refine ⟨w, hw, fun i hi hin => ?_, ?_⟩
    · rw [h i hi, ite_eq_left hin]
    · rw [h _ (num_mem_omega n), ite_eq_right (mem_irrefl _)]

/-- The next approximation to the truth values: one step is applied in all stages. -/
noncomputable def trNext (E : V) : V := sep (Rl V) fun w => (tg w = ∅ ∧ w ∈ E) ∨
  ∃ k, k ∈ (omega : V) ∧ ∃ n, n ∈ (omega : V) ∧ tg w = pr k n ∧ TrStep E k n (odd w)

@[defn] protected theorem DP.trStep {m : ℕ} {f g h i : (Fin m → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hi : DT i) : DP fun c => TrStep (f c) (g c) (h c) (i c) := by
  unfold DerivedModel.TrStep; prove_def

theorem mem_trNext {E w : V} : w ∈ trNext E ↔ w ∈ Rl V ∧ ((tg w = ∅ ∧ w ∈ E) ∨
    ∃ k, k ∈ (omega : V) ∧ ∃ n, n ∈ (omega : V) ∧ tg w = pr k n ∧ TrStep E k n (odd w)) := by
  unfold trNext; exact mem_sep

theorem mk_zero_mem_trNext {E y : V} (hy : y ∈ Rl V) : mk (num 0) y ∈ trNext E ↔ mk (num 0) y ∈ E := by
  have h0 := num_mem_omega (V := V) 0
  rw [mem_trNext, tg_mk h0 hy, and_iff_right (mk_mem h0 hy)]
  refine ⟨fun h => h.elim And.right ?_, fun h => .inl ⟨rfl, h⟩⟩
  rintro ⟨k, hk, n, hn, h, -⟩
  exact (pr_ne hk hn h.symm).elim

theorem mk_pr_mem_trNext {E k n x : V} (hk : k ∈ (omega : V)) (hn : n ∈ (omega : V)) (hx : x ∈ Rl V) :
    mk (pr k n) x ∈ trNext E ↔ TrStep E k n x := by
  have h0 := pr_mem hk hn
  rw [mem_trNext, tg_mk h0 hx, odd_mk h0 hx, and_iff_right (mk_mem h0 hx)]
  constructor
  · rintro (⟨h, -⟩ | ⟨k', hk', n', hn', h, h1⟩)
    · exact (pr_ne hk hn h).elim
    · obtain ⟨rfl, rfl⟩ := pr_inj hk hn hk' hn' h
      exact h1
  · exact fun h => .inr ⟨k, hk, n, hn, rfl, h⟩

/-- A step in stage `k` depends only on the base and on the stage before `k`. -/
theorem trStep_congr {E E' k n x : V} (hx : x ∈ Rl V)
    (h0 : ∀ y, y ∈ Rl V → (mk (num 0) y ∈ E ↔ mk (num 0) y ∈ E'))
    (h1 : ∀ h, h ∈ (omega : V) → k = succ h → ∀ a, a ∈ (omega : V) → ∀ y, y ∈ Rl V →
      (mk (pr h a) y ∈ E ↔ mk (pr h a) y ∈ E')) : TrStep E k n x ↔ TrStep E' k n x := by
  refine or_congr ?_ (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))))
  · exact exists_congr fun i => and_congr_right fun hi => and_congr_right fun _ => h0 _ (sc_mem hx hi)
  · refine exists_congr fun h => and_congr_right fun hh => and_congr_right fun hk => or_congr ?_ ?_
    · exact exists_congr fun a => and_congr_right fun ha => exists_congr fun b => and_congr_right fun hb =>
        and_congr_right fun _ => imp_congr (h1 h hh hk a ha x hx) (h1 h hh hk b hb x hx)
    · exact exists_congr fun j => and_congr_right fun _ => exists_congr fun a => and_congr_right fun ha =>
        and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun _ =>
          h1 h hh hk a ha y hy

end Step

section Uniform

variable {n : ℕ} {f g h i : ∀ A : ZModel.{u}, A → (Fin n → A) → A}

theorem UR.trStep : UR.{u} fun A E (c : Fin 3 → A) => TrStep E (app (c 0) ∅) (app (c 1) ∅) (c 2) := by
  unfold TrStep; prove_ur

theorem UR.isTrSeq : UR.{u} fun A E (c : Fin 1 → A) => IsTrSeq E (app (c 0) ∅) := by
  unfold IsTrSeq TrStep; prove_ur

theorem UR.mem_trNext : UR.{u} fun A E (c : Fin 1 → A) => c 0 ∈ trNext E := by
  refine UR.congr (P := fun A E c => (tg (c 0) = ∅ ∧ c 0 ∈ E) ∨ ∃ k, k ∈ (omega : A) ∧
    ∃ n, n ∈ (omega : A) ∧ tg (c 0) = pr k n ∧ TrStep E k n (odd (c 0))) (by unfold TrStep; prove_ur)
      fun A E c hc => DerivedModel.mem_trNext.trans (and_iff_right (hc 0))

end Uniform

section Hom

variable {V : Type u} [L.Structure V] [IsZFC V] {l B : V}

/-- `Hom_{<l}` is closed under real formulas. -/
theorem HomLt.sep_real (hl : IsLimWoodin l) (hB : B ∈ HomLt l omega) (φ : RF 1) :
    (sep (Rl V) fun y => φ.Real B ![y]) ∈ HomLt l omega := by
  obtain ⟨ℙ, G, -, h, -⟩ := exists_trivial_generic (V := V)
  have h2 : SizeLt ℙ.P l := ⟨omega, hl.omega_mem, by
    rw [h]
    exact leC_of_subset fun z hz => by
      obtain rfl : z = ∅ := by simpa using hz
      exact empty_mem_omega⟩
  obtain ⟨B', hB'⟩ := exists_isExtn hl h2 G hB
  exact (isExtn_real₁ hl h2 hB' φ).1

/-- `Hom_{<l}` is closed under relations that are given by real formulas. -/
theorem HomLt.sep_UR (hl : IsLimWoodin l) (hB : B ∈ HomLt l omega)
    {P : ∀ A : ZModel.{u}, A → A → Prop} (h : UR fun A E (c : Fin 1 → A) => P A E (c 0)) {S : V}
    (hS : ∀ y, y ∈ S ↔ y ∈ Rl V ∧ P ⟨V⟩ B y) : S ∈ HomLt l omega := by
  obtain ⟨φ, hφ⟩ := h
  rw [show S = sep (Rl V) fun y => φ.Real B ![y] from SetModel.ext fun y => by
    rw [hS, mem_real₁]
    exact and_congr_right fun hy => hφ ⟨V⟩ B ![y] fun i => by
      have h : i = 0 := Subsingleton.elim _ _
      subst h; exact hy]
  exact HomLt.sep_real hl hB φ

/-- Every set in `Hom_{<l}` is the base of a set in `Hom_{<l}`. -/
theorem exists_trBase (hl : IsLimWoodin l) (hB : B ∈ HomLt l omega) :
    ∃ E, E ∈ HomLt l omega ∧ trBase E = B := by
  have h0 := num_mem_omega (V := V) 0
  let E : V := sep (Rl V) fun w => tg w = ∅ ∧ odd w ∈ B
  have hE : ∀ y, y ∈ E ↔ y ∈ Rl V ∧ tg y = ∅ ∧ odd y ∈ B := fun y => mem_sep
  refine ⟨E, HomLt.sep_UR hl hB (P := fun _ B y => tg y = ∅ ∧ odd y ∈ B) (by prove_ur) hE,
    SetModel.ext fun y => ?_⟩
  rw [mem_trBase, hE]
  constructor
  · rintro ⟨hy, -, -, h⟩
    rwa [odd_mk h0 hy] at h
  · intro h
    have hy := HomLt.subset hB y h
    exact ⟨hy, mk_mem h0 hy, tg_mk h0 hy, by rwa [odd_mk h0 hy]⟩

/-- For a set in `Hom_{<l}` and a standard number `K` some set in `Hom_{<l}` codes the truth values
in the stages up to `K`. -/
theorem exists_isTrSeq (hl : IsLimWoodin l) (hB : B ∈ HomLt l omega) (K : ℕ) :
    ∃ E, E ∈ HomLt l omega ∧ trBase E = B ∧ IsTrSeq E (num K) := by
  have h0 := num_mem_omega (V := V) 0
  -- the first approximation, with false truth values
  obtain ⟨E₀, hE₀, hB₀⟩ := exists_trBase hl hB
  let F : ℕ → V := Nat.rec E₀ fun _ E => trNext E
  have hF : ∀ j, F j ∈ HomLt l omega ∧ trBase (F j) = B := fun j => by
    induction j with
    | zero => exact ⟨hE₀, hB₀⟩
    | succ j ih =>
      refine ⟨HomLt.sep_UR hl ih.1 UR.mem_trNext fun y =>
        ⟨fun h => ⟨(mem_trNext.1 h).1, h⟩, And.right⟩, ?_⟩
      rw [← ih.2]
      exact SetModel.ext fun y => by
        rw [mem_trBase, mem_trBase]
        exact and_congr_right fun hy => mk_zero_mem_trNext hy
  -- the stages below `j` do not change after the step `j`
  have key : ∀ j : ℕ, ∀ k, k ∈ (num j : V) → ∀ n, n ∈ (omega : V) → ∀ x, x ∈ Rl V →
      (mk (pr k n) x ∈ F j ↔ mk (pr k n) x ∈ F (j + 1)) := fun j => by
    induction j with
    | zero => exact fun k hk => (notMem_empty k hk).elim
    | succ j ih =>
      intro k hk n hn x hx
      have hk' : k ∈ (omega : V) := isOrd_omega.1 _ (num_mem_omega (j + 1)) _ hk
      refine (mk_pr_mem_trNext hk' hn hx).trans (Iff.trans ?_ (mk_pr_mem_trNext hk' hn hx).symm)
      refine trStep_congr hx (fun y hy => (mk_zero_mem_trNext hy).symm) fun h hh hkh a ha y hy =>
        ih h ?_ a ha y hy
      subst hkh
      rcases mem_succ.1 hk with h1 | h1
      · exact (isOrd_of_mem_omega (num_mem_omega j)).1 _ h1 _ (mem_succ.2 (.inr rfl))
      · rw [← h1]; exact mem_succ.2 (.inr rfl)
  refine ⟨F (K + 1), (hF (K + 1)).1, (hF (K + 1)).2, fun k hk hkK n hn x hx => ?_⟩
  exact (key (K + 1) k hkK n hn x hx).trans (mk_pr_mem_trNext hk hn hx)

end Hom

/-! ### The universal relation -/

section Index

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The real `a` is an index: its odd part codes an ordinal. The first digit of `a` is the number of
a formula together with a stage. -/
def IsIdx (a : V) : Prop := ∃ α, NodeCode (odd a) α ∧ IsOrd α

/-- The universal relation: the set `E` codes truth values, and the formula of the index `a` is true
at the ordinal of `a` and at `y`. -/
def UnRel (E a y : V) : Prop := ∃ K, K ∈ (omega : V) ∧ ∃ n, n ∈ (omega : V) ∧ tg a = pr K n ∧ IsTrSeq E K ∧
  ∃ x, x ∈ Rl V ∧ WFR (sc x ∅) ∧ Bis (sc x ∅) ∅ (odd a) ∅ ∧ sc x (num 1) = y ∧ mk (pr K n) x ∈ E

/-- The order of the indices: first by the ordinal, then by the number of the formula. -/
def IdxLt (a b : V) : Prop :=
  (∃ j, j ∈ (omega : V) ∧ NodeRel (odd b) j ∅ ∧ Bis (odd a) ∅ (odd b) j) ∨
    (Bis (odd a) ∅ (odd b) ∅ ∧ tg a ∈ tg b)

theorem NodeCode.idxLt_iff {a b α β : V} (ha : NodeCode (odd a) α) (hb : NodeCode (odd b) β) :
    IdxLt a b ↔ α ∈ β ∨ α = β ∧ tg a ∈ tg b := or_congr (ha.mem_iff hb) (and_congr_left' (ha.bis_iff hb))

/-- The relation depends only on the ordinal of the index and on its number. -/
theorem NodeCode.unRel_congr {a b α E y : V} (ha : NodeCode (odd a) α) (hb : NodeCode (odd b) α)
    (h : tg a = tg b) : UnRel E a y ↔ UnRel E b y := by
  unfold UnRel
  rw [h]
  refine exists_congr fun K => and_congr_right fun _ => exists_congr fun n => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun x => and_congr_right fun hx =>
      and_congr_right fun h1 => and_congr_left' ?_
  obtain ⟨c, hc⟩ := h1.exists_co
  have h2 : NodeCode (sc x ∅) (app c ∅) := ⟨sc_mem hx empty_mem_omega, h1, c, hc, rfl⟩
  exact (h2.bis_iff ha).trans (h2.bis_iff hb).symm

end Index

section Uniform

theorem UR.unRel : UR.{u} fun A E (c : Fin 2 → A) => UnRel E (c 0) (c 1) := by
  unfold UnRel IsTrSeq TrStep WFR Bis NodeRel; prove_ur

theorem UR.idxLt : UR.{u} fun A _ (c : Fin 2 → A) => IdxLt (c 0) (c 1) := by
  unfold IdxLt Bis NodeRel; prove_ur

theorem UR.isIdx : UR.{u} fun A _ (c : Fin 1 → A) => IsIdx (c 0) := by
  obtain ⟨φ, hφ⟩ : HP.{u} fun A (_ : Fin 1 → A) (c : Fin 1 → HC A) => IsOrd (c 0).1 :=
    .of_d0 (.isOrd ⟨0, fun _ _ => rfl⟩)
  obtain ⟨ψ, hψ⟩ := exists_real_on_codes.{u} φ
  have h1 : UR.{u} fun A E (c : Fin 1 → A) => WFR (odd (c 0)) ∧ ψ.Real E ![odd (c 0)] := by
    refine .and (by unfold WFR NodeRel; prove_ur) ?_
    have h : UR.{u} fun A E (c : Fin 1 → A) => ψ.Real E c := ⟨ψ, fun _ _ _ _ => Iff.rfl⟩
    refine (h.comp (θ := ![fun A E c => odd (c 0)]) fun i => ?_).congr fun A E c _ => ?_
    · fin_cases i; exact .odd (.var 0)
    · exact iff_of_eq (congrArg (ψ.Real E) (funext fun i => by fin_cases i; rfl))
  refine h1.congr fun A E c hc => ?_
  have h2 : ∀ {α}, NodeCode (odd (c 0)) α → (IsOrd α ↔ ψ.Real E ![odd (c 0)]) := fun {α} h =>
    (hφ A (fun i : Fin 1 => secR E (num i)) ![⟨α, h.isHC⟩]).trans
      (hψ A E ![odd (c 0)] ![⟨α, h.isHC⟩] fun i => by fin_cases i; exact h)
  constructor
  · rintro ⟨α, h, hα⟩
    exact ⟨h.2.1, (h2 h).1 hα⟩
  · rintro ⟨h, h3⟩
    obtain ⟨d, hd⟩ := h.exists_co
    have h4 : NodeCode (odd (c 0)) (app d ∅) := ⟨odd_mem (hc 0), h, d, hd, rfl⟩
    exact ⟨_, h4, (h2 h4).2 h3⟩

end Uniform

section Exists

variable {V : Type u} [L.Structure V] [IsZFC V] {l : V}

/-- For every formula over `HC` with one predicate there is an index for each code `z` of a set: for
the sets in `Hom_{<l}` the universal relation at this index is the relation that the formula
defines. -/
theorem exists_index_of_formula (hl : IsLimWoodin l) (φ : (LP 1).BoundedFormula Empty 2) (α : HC V) :
    ∃ a, a ∈ Rl V ∧ NodeCode (odd a) α.1 ∧ ∀ y : HC V, y.1 ∈ Rl V →
      ((∃ E, E ∈ HomLt l omega ∧ UnRel E a y.1) ↔ SigHom l φ ![α, y]) := by
  obtain ⟨ψ, hψ⟩ := exists_real_on_codes.{u} φ
  obtain ⟨χ, hχ⟩ : UR.{u} fun A E (c : Fin 2 → A) => ∃ w, w ∈ Rl A ∧
      WFR w ∧ (WFR w → NodeCode w (c 1)) ∧ ψ.Real E ![c 0, w] := by
    have h : UR.{u} fun A E (c : Fin 2 → A) => ψ.Real E c := ⟨ψ, fun _ _ _ _ => Iff.rfl⟩
    refine .ex (.and (.wfr (.var _)) (.and (.nodeCode (Fin.last _) (Fin.castSucc 1)) ?_))
    exact (h.rename ![Fin.castSucc 0, Fin.last 2]).congr fun A E c _ => iff_of_eq
      (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  obtain ⟨d, hd⟩ := exists_depth (V := V) χ
  obtain ⟨z, hz⟩ := α.2.exists_nodeCode
  have hd0 := num_mem_omega (V := V) d
  have hc0 := rfCode_mem (V := V) χ
  have hp := pr_mem hd0 hc0
  have h1ω := num_mem_omega (V := V) 1
  refine ⟨mk (pr (num d) (rfCode V χ)) z, mk_mem hp hz.1, by rwa [odd_mk hp hz.1], ?_⟩
  -- the universal relation at the index
  have key : ∀ (y : HC V), y.1 ∈ Rl V → ∀ E, (UnRel E (mk (pr (num d) (rfCode V χ)) z) y.1 ↔
      IsTrSeq E (num d) ∧ HCSat ![secR (trBase E) (num 0)] φ ![α, y]) := by
    intro y hy E
    have h1 : ∀ z', NodeCode z' α.1 → (χ.Real (trBase E) ![z', y.1] ↔
        HCSat ![secR (trBase E) (num 0)] φ ![α, y]) := fun z' hz' => by
      refine (hχ ⟨V⟩ (trBase E) ![z', y.1] fun i => ?_).symm.trans ?_
      · fin_cases i
        exacts [hz'.1, hy]
      have h2 : ∀ w, NodeCode w y.1 → (HCSat ![secR (trBase E) (num 0)] φ ![α, y] ↔
          ψ.Real (trBase E) ![z', w]) := fun w hw => by
        rw [show (![secR (trBase E) (num 0)] : Fin 1 → V) = fun i : Fin 1 => secR (trBase E) (num i) from
          funext fun i => by fin_cases i; rfl]
        exact hψ ⟨V⟩ (trBase E) ![z', w] ![α, y] fun i => by
          fin_cases i
          exacts [hz', hw]
      constructor
      · rintro ⟨w, -, hw, hw', h3⟩
        exact (h2 w (hw' hw)).2 h3
      · intro h3
        obtain ⟨w, hw⟩ := y.2.exists_nodeCode
        exact ⟨w, hw.1, hw.2.1, fun _ => hw, (h2 w hw).1 h3⟩
    unfold UnRel
    rw [tg_mk hp hz.1, odd_mk hp hz.1]
    constructor
    · rintro ⟨K, hK, n, hn, h3, h4, x, hx, h5, h6, h7, h8⟩
      obtain ⟨rfl, rfl⟩ := pr_inj hd0 hc0 hK hn h3
      refine ⟨h4, ?_⟩
      obtain ⟨c, hc⟩ := h5.exists_co
      have h9 : NodeCode (sc x ∅) (app c ∅) := ⟨sc_mem hx empty_mem_omega, h5, c, hc, rfl⟩
      have h10 : app c ∅ = α.1 := (h9.bis_iff hz).1 h6
      rw [h10] at h9
      refine (h1 _ h9).1 ((hd hd0 h4 hd0 (mem_succ.2 (.inr rfl)) (Subset.refl _) hx fun i => ?_).1 h8)
      fin_cases i
      exacts [rfl, h7]
    · rintro ⟨h4, h3⟩
      obtain ⟨x, hx, h5, h6⟩ : ∃ x, x ∈ Rl V ∧ sc x ∅ = z ∧ sc x (num 1) = y.1 := by
        obtain ⟨x, hx, h⟩ := exists_vals_sc hz.1 hy
        exact ⟨x, hx, h⟩
      refine ⟨_, hd0, _, hc0, rfl, h4, x, hx, by rw [h5]; exact hz.2.1,
        by rw [h5]; exact (hz.bis_iff hz).2 rfl, h6, ?_⟩
      refine (hd hd0 h4 hd0 (mem_succ.2 (.inr rfl)) (Subset.refl _) hx fun i => ?_).2 ((h1 z hz).2 h3)
      fin_cases i
      exacts [h5, h6]
  intro y hy
  constructor
  · rintro ⟨E, hE, h⟩
    refine ⟨_, ?_, ((key y hy E).1 h).2⟩
    refine HomLt.sep_UR hl hE (P := fun _ E y => mk (num 0) (mk (num 0) y) ∈ E) (by prove_ur) fun w => ?_
    unfold secR
    rw [mem_sep]
    refine and_congr_right fun hw => ?_
    change mk (num 0) w ∈ _ ↔ _
    rw [mem_trBase, and_iff_right (mk_mem (num_mem_omega 0) hw)]
  · rintro ⟨B, hB, h⟩
    obtain ⟨B₁, hB₁, h1⟩ := exists_trBase hl hB
    obtain ⟨E, hE, h2, h3⟩ := exists_isTrSeq hl hB₁ d
    refine ⟨E, hE, (key y hy E).2 ⟨h3, ?_⟩⟩
    rw [h2]
    have h4 : secR B₁ (num 0) = B := h1
    rwa [h4]
where
  exists_vals_sc {z y : V} (hz : z ∈ Rl V) (hy : y ∈ Rl V) :
      ∃ x, x ∈ Rl V ∧ sc x ∅ = z ∧ sc x (num 1) = y := by
    refine ⟨jn z (jn y y), jn_mem hz (jn_mem hy hy), ?_, ?_⟩
    · rw [sc_empty, evn_jn hz (jn_mem hy hy)]
    · rw [show (num 1 : V) = succ ∅ from rfl, sc_succ empty_mem_omega, sc_empty,
        odd_jn hz (jn_mem hy hy), evn_jn hy hy]

/-- If every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal, then the universal relation defines
every real from an index. -/
theorem RealsSigHom.exists_index (hl : IsLimWoodin l) (h : RealsSigHom l) {x : V} (hx : x ∈ Rl V) :
    ∃ a, a ∈ Rl V ∧ IsIdx a ∧ ∀ y, y ∈ Rl V → ((∃ E, E ∈ HomLt l omega ∧ UnRel E a y) ↔ y = x) := by
  obtain ⟨φ, α, hα, h1⟩ := h ⟨x, isHC_of_mem_Rl hx⟩ hx
  obtain ⟨a, ha, ha', h2⟩ := exists_index_of_formula hl φ α
  refine ⟨a, ha, ⟨_, ha', hα⟩, fun y hy => ?_⟩
  exact (h2 ⟨y, isHC_of_mem_Rl hy⟩ hy).trans ((h1 ⟨y, isHC_of_mem_Rl hy⟩ hy).trans Subtype.ext_iff)

end Exists

end DerivedModel
