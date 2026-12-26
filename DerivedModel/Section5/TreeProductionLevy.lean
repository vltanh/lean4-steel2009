module

public import DerivedModel.Section5.Defs

/-!
# The classes `Σ_n`, and embeddings that preserve them

* `IsSigmaF.lift`: a `Σ_k` formula is equivalent in all structures to a `Σ_m` formula, for `k ≤ m`.
  `exists_isSigmaF`: every formula is equivalent to a `Σ_k` formula for some `k`.
* `SF k P`: one `Σ_k` formula defines the predicate `P` in all models of ZF. The class is closed
  under conjunctions, disjunctions, renaming and, for `k ≥ 1`, existential quantifiers.
* `SigmaElem.realize`: a `Σ_n`-elementary embedding preserves `Σ_k` formulas, `k ≤ n`.
  `SigmaElem.d1`: it preserves relations with a `Σ₁` definition whose negation has a `Σ₁`
  definition. `SigmaElem.s1t`: its domain is closed under functions with a `Σ₁` graph, and it
  commutes with them.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Formulas -/

/-- The formulas `φ` and `ψ` are equivalent in all structures for the language of set theory. -/
def FEquiv {k : ℕ} (φ ψ : L.BoundedFormula Empty k) : Prop :=
  ∀ (A : Type u) [L.Structure A] (c : Fin k → A),
    φ.Realize Empty.elim c ↔ ψ.Realize Empty.elim c

theorem IsSigmaF.succ {n k : ℕ} {φ : L.BoundedFormula Empty k} (h : IsSigmaF n φ) :
    ∃ ψ, IsSigmaF (n + 1) ψ ∧ FEquiv.{u} φ ψ := by
  induction h with
  | @zero k φ h =>
    exact ⟨φ.not.not, .neg (.zero (h.imp .falsum)), fun A _ c => by simp⟩
  | neg h ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    exact ⟨_, .neg h1, fun A _ c => by simp [h2 A c]⟩
  | ex h ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    exact ⟨_, .ex h1, fun A _ c => by simp [h2 A]⟩

/-- A `Σ_k` formula is equivalent to a `Σ_m` formula for `k ≤ m`. -/
theorem IsSigmaF.lift {n m k : ℕ} {φ : L.BoundedFormula Empty k} (h : IsSigmaF n φ) (hm : n ≤ m) :
    ∃ ψ, IsSigmaF m ψ ∧ FEquiv.{u} φ ψ := by
  induction hm with
  | refl => exact ⟨φ, h, fun _ _ _ => Iff.rfl⟩
  | step _ ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    obtain ⟨χ, h3, h4⟩ := h1.succ
    exact ⟨χ, h3, fun A _ c => (h2 A c).trans (h4 A c)⟩

theorem IsSigma1.exists_isSigmaF {k : ℕ} {φ : L.BoundedFormula Empty k} (h : IsSigma1 φ) :
    ∃ ψ, IsSigmaF 1 ψ ∧ FEquiv.{u} φ ψ := by
  induction h with
  | delta0 h => exact IsSigmaF.succ (.zero h)
  | ex h ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    exact ⟨_, .ex h1, fun A _ c => by simp [h2 A]⟩

/-! ### Predicates -/

section Predicates

variable {n k : ℕ}

/-- One `Σ_k` formula defines the predicate `P` in all models of ZF. -/
def SF (k : ℕ) (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n,
    IsSigmaF k φ ∧ ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

namespace SF

variable {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop}

theorem congr (h : SF k P) (h1 : ∀ A c, Q A c ↔ P A c) : SF k Q :=
  let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ, fun A c => (h1 A c).trans (h A c)⟩

theorem of_d0 (h : D0 P) : SF 0 P := let ⟨φ, hφ, h⟩ := h; ⟨φ, .zero hφ, h⟩

theorem mono {m : ℕ} (h : SF k P) (hm : k ≤ m) : SF m P :=
  let ⟨_, hφ, h⟩ := h
  let ⟨ψ, hψ, h1⟩ := hφ.lift hm
  ⟨ψ, hψ, fun A c => (h A c).trans (h1 A c)⟩

theorem of_s1 (h : S1 P) : SF 1 P :=
  let ⟨_, hφ, h⟩ := h
  let ⟨ψ, hψ, h1⟩ := IsSigma1.exists_isSigmaF hφ
  ⟨ψ, hψ, fun A c => (h A c).trans (h1 A c)⟩

theorem not (h : SF k P) : SF (k + 1) fun A c => ¬ P A c :=
  let ⟨φ, hφ, h⟩ := h
  ⟨φ.not, .neg hφ, fun A c => by rw [BoundedFormula.realize_not]; exact not_congr (h A c)⟩

theorem ex {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : SF (k + 1) fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    SF (k + 1) fun A c => ∃ x, P A c x := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨φ.ex, .ex hφ, fun A c => ?_⟩
  rw [BoundedFormula.realize_ex]
  exact exists_congr fun x => by rw [← h]; simp

/-- Renaming of the variables of a `Σ_k` formula. -/
theorem _root_.DerivedModel.IsSigmaF.rename {φ : L.BoundedFormula Empty n} (h : IsSigmaF k φ) :
    ∀ {m : ℕ} (g : Fin n → Fin m), SF.{u} k fun A (c : Fin m → A) =>
      φ.Realize Empty.elim (c ∘ g) := by
  induction h with
  | zero h => exact fun g => .of_d0 (D0.rename ⟨_, h, fun _ _ => Iff.rfl⟩ g)
  | neg h ih => exact fun g => (ih g).not.congr fun _ _ => by simp
  | @ex n k φ h ih =>
    intro m g
    refine (SF.ex (P := fun A c x => φ.Realize Empty.elim (Fin.snoc (c ∘ g) x))
      ((ih (Fin.snoc (fun i => (g i).castSucc) (Fin.last m) : Fin (k + 1) → Fin (m + 1))).congr
        fun A c => iff_of_eq (congrArg _ (funext fun i => ?_)))).congr fun A c => by simp
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]

theorem rename (h : SF k P) {m : ℕ} (g : Fin n → Fin m) :
    SF k fun A (c : Fin m → A) => P A (c ∘ g) :=
  let ⟨_, hφ, h⟩ := h; (hφ.rename g).congr fun A _ => h A _

theorem init (h : SF k P) : SF k fun A (c : Fin (n + 1) → A) => P A (Fin.init c) :=
  h.rename Fin.castSucc

/-- The classes are closed under conjunctions and disjunctions. -/
theorem and_or : ∀ k : ℕ, ∀ {n : ℕ} {φ ψ : L.BoundedFormula Empty n}, IsSigmaF k φ → IsSigmaF k ψ →
    (SF.{u} k fun _ c => φ.Realize Empty.elim c ∧ ψ.Realize Empty.elim c) ∧
      SF.{u} k fun _ c => φ.Realize Empty.elim c ∨ ψ.Realize Empty.elim c
  | 0, n, φ, ψ, hφ, hψ => by
    cases hφ with
    | zero hφ =>
      cases hψ with
      | zero hψ =>
        exact ⟨.of_d0 (.and ⟨φ, hφ, fun _ _ => Iff.rfl⟩ ⟨ψ, hψ, fun _ _ => Iff.rfl⟩),
          .of_d0 (.or ⟨φ, hφ, fun _ _ => Iff.rfl⟩ ⟨ψ, hψ, fun _ _ => Iff.rfl⟩)⟩
  | k + 1, n, φ, ψ, hφ, hψ => by
    -- one of the formulas is the negation of a `Σ_k` formula
    have key : ∀ {n : ℕ} {ψ : L.BoundedFormula Empty n}, IsSigmaF (k + 1) ψ →
        ∀ {φ : L.BoundedFormula Empty n}, IsSigmaF k φ →
        (SF.{u} (k + 1) fun _ c => ¬ φ.Realize Empty.elim c ∧ ψ.Realize Empty.elim c) ∧
          SF.{u} (k + 1) fun _ c => ¬ φ.Realize Empty.elim c ∨ ψ.Realize Empty.elim c := by
      intro n ψ hψ
      generalize hj : k + 1 = j at hψ
      induction hψ with
      | zero _ => exact absurd hj (by omega)
      | @neg j n ψ hψ _ =>
        obtain rfl : k = j := by omega
        intro φ hφ
        obtain ⟨h1, h2⟩ := and_or k hφ hψ
        exact ⟨h2.not.congr fun A c => by simp [not_or], h1.not.congr fun A c => by
          simp only [BoundedFormula.realize_not]; tauto⟩
      | @ex j n ψ hψ ih =>
        obtain rfl : k = j := by omega
        intro φ hφ
        obtain ⟨φ', hφ', h1⟩ := hφ.rename.{u} (Fin.castSucc : Fin n → Fin (n + 1))
        obtain ⟨h2, h3⟩ := ih rfl hφ'
        have h4 : ∀ (A : ZModel.{u}) (c : Fin (n + 1) → A),
            φ'.Realize Empty.elim c ↔ φ.Realize Empty.elim (Fin.init c) := fun A c => (h1 A c).symm
        refine ⟨(SF.ex (P := fun A c x => ¬ φ.Realize Empty.elim c ∧
          ψ.Realize Empty.elim (Fin.snoc c x)) (h2.congr fun A c => by simp [h4])).congr
            fun A c => by simp, (SF.ex (P := fun A c x => ¬ φ.Realize Empty.elim c ∨
          ψ.Realize Empty.elim (Fin.snoc c x)) (h3.congr fun A c => by simp [h4])).congr
            fun A c => ?_⟩
        rw [BoundedFormula.realize_ex]
        exact ⟨fun h => h.elim (fun h => ⟨∅, .inl h⟩) fun ⟨x, h⟩ => ⟨x, .inr h⟩,
          fun ⟨x, h⟩ => h.imp_right fun h => ⟨x, h⟩⟩
    generalize hj : k + 1 = j at hφ
    induction hφ with
    | zero _ => exact absurd hj (by omega)
    | @neg j n φ hφ _ =>
      obtain rfl : k = j := by omega
      obtain ⟨h1, h2⟩ := key hψ hφ
      exact ⟨h1.congr fun A c => by simp, h2.congr fun A c => by simp⟩
    | @ex j n φ hφ ih =>
      obtain rfl : k = j := by omega
      obtain ⟨ψ', hψ', h1⟩ := hψ.rename.{u} (Fin.castSucc : Fin n → Fin (n + 1))
      obtain ⟨h2, h3⟩ := ih ψ' hψ' rfl
      have h4 : ∀ (A : ZModel.{u}) (c : Fin (n + 1) → A),
          ψ'.Realize Empty.elim c ↔ ψ.Realize Empty.elim (Fin.init c) := fun A c => (h1 A c).symm
      refine ⟨(SF.ex (P := fun A c x => φ.Realize Empty.elim (Fin.snoc c x) ∧
        ψ.Realize Empty.elim c) (h2.congr fun A c => by simp [h4])).congr
          fun A c => by simp, (SF.ex (P := fun A c x => φ.Realize Empty.elim (Fin.snoc c x) ∨
        ψ.Realize Empty.elim c) (h3.congr fun A c => by simp [h4])).congr
          fun A c => ?_⟩
      rw [BoundedFormula.realize_ex]
      exact ⟨fun h => h.elim (fun ⟨x, h⟩ => ⟨x, .inl h⟩) fun h => ⟨∅, .inr h⟩,
        fun ⟨x, h⟩ => h.imp_left fun h => ⟨x, h⟩⟩

theorem and (h : SF k P) (h' : SF k Q) : SF k fun A c => P A c ∧ Q A c :=
  let ⟨_, hφ, h⟩ := h
  let ⟨_, hψ, h'⟩ := h'
  (and_or k hφ hψ).1.congr fun A c => and_congr (h A c) (h' A c)

theorem or (h : SF k P) (h' : SF k Q) : SF k fun A c => P A c ∨ Q A c :=
  let ⟨_, hφ, h⟩ := h
  let ⟨_, hψ, h'⟩ := h'
  (and_or k hφ hψ).2.congr fun A c => or_congr (h A c) (h' A c)

end SF

/-- Every formula is equivalent, in all models of ZF, to a `Σ_k` formula for some `k`. -/
theorem exists_isSigmaF {n : ℕ} (φ : L.BoundedFormula Empty n) : ∃ k,
    SF.{u} k fun _ c => φ.Realize Empty.elim c := by
  induction φ with
  | falsum => exact ⟨0, .of_d0 ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩⟩
  | equal s t => exact ⟨0, .of_d0 ⟨_, .equal s t, fun _ _ => Iff.rfl⟩⟩
  | rel r ts =>
    cases r
    refine ⟨0, .of_d0 ⟨_, .mem (ts 0) (ts 1), fun _ c => ?_⟩⟩
    rw [realize_memF]; exact realize_rel' _ _ _
  | imp φ ψ ih ih' =>
    obtain ⟨k, h⟩ := ih
    obtain ⟨m, h'⟩ := ih'
    refine ⟨max k m + 1, ((h.mono (le_max_left k m)).not.or
      (h'.mono (le_trans (le_max_right k m) (Nat.le_succ _)))).congr fun A c => ?_⟩
    rw [BoundedFormula.realize_imp]; exact imp_iff_not_or
  | all φ ih =>
    obtain ⟨k, h⟩ := ih
    refine ⟨k + 2, (SF.ex (P := fun A c x => ¬ φ.Realize Empty.elim (Fin.snoc c x))
      (h.not.congr fun A c => by simp)).not.congr fun A c => ?_⟩
    rw [BoundedFormula.realize_all]; simp

end Predicates

/-! ### Embeddings -/

section Embeddings

variable {V : Type u} [L.Structure V] [IsZF V] {n k m : ℕ} {M σ : V}

omit [IsZF V] in
theorem FEquiv.rIn {φ ψ : L.BoundedFormula Empty k} (h : FEquiv.{u} φ ψ) {c : Fin k → V}
    (hc : ∀ i, c i ∈ M) : RIn M φ c ↔ RIn M ψ c :=
  (rIn_iff φ fun i => ⟨c i, hc i⟩).trans ((h _ _).trans (rIn_iff ψ fun i => ⟨c i, hc i⟩).symm)

namespace SigmaElem

variable (h : SigmaElem n M σ)

include h

/-- A `Σ_n`-elementary embedding preserves `Σ_k` formulas for `k ≤ n`. -/
theorem realize (hk : k ≤ n) {φ : L.BoundedFormula Empty m} (hφ : IsSigmaF k φ) {c : Fin m → V}
    (hc : ∀ i, c i ∈ M) : RIn M φ c ↔ φ.Realize Empty.elim fun i => app σ (c i) := by
  obtain ⟨ψ, hψ, h1⟩ := hφ.lift hk
  exact (h1.rIn hc).trans ((h.2 ψ hψ c hc).trans (h1 V _).symm)

theorem of_le (hk : k ≤ n) : SigmaElem k M σ :=
  ⟨h.1, fun _ hφ _ hc => h.realize hk hφ hc⟩

theorem sigma1 (hn : 1 ≤ n) {φ : L.BoundedFormula Empty m} (hφ : IsSigma1 φ) {c : Fin m → V}
    (hc : ∀ i, c i ∈ M) : RIn M φ c ↔ φ.Realize Empty.elim fun i => app σ (c i) := by
  obtain ⟨ψ, hψ, h1⟩ := IsSigma1.exists_isSigmaF.{u} hφ
  exact (h1.rIn hc).trans ((h.realize hn hψ hc).trans (h1 V _).symm)

theorem s1 (hn : 1 ≤ n) (hM : IsTrans M) {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (hP : S1 P)
    {c : Fin m → V} (hc : ∀ i, c i ∈ M) (h1 : P ⟨V⟩ fun i => app σ (c i)) : P ⟨V⟩ c := by
  obtain ⟨φ, hφ, h2, h3, -⟩ := hP.exists_rIn
  exact h3 ⟨V⟩ M c hM hc ((h.sigma1 hn hφ hc).2 ((h2 ⟨V⟩ _).1 h1))

/-- Relations that are `Σ₁` together with their negations are preserved. -/
theorem d1 (hn : 1 ≤ n) (hM : IsTrans M) {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (hP : D1 P)
    {c : Fin m → V} (hc : ∀ i, c i ∈ M) : (P ⟨V⟩ fun i => app σ (c i)) ↔ P ⟨V⟩ c :=
  ⟨h.s1 hn hM hP.pos hc, fun h1 => by_contra fun h2 => h.s1 hn hM hP.neg hc h2 h1⟩

/-- The domain is closed under functions with a `Σ₁` graph, and the embedding commutes with them. -/
theorem s1t (hn : 1 ≤ n) (hM : IsTrans M) {f : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : S1T f)
    {c : Fin m → V} (hc : ∀ i, c i ∈ M) :
    f ⟨V⟩ c ∈ M ∧ app σ (f ⟨V⟩ c) = f ⟨V⟩ fun i => app σ (c i) := by
  obtain ⟨φ, hφ, h2, h3, -⟩ := S1.exists_rIn hf
  have h4 : (∃' φ).Realize Empty.elim fun i => app σ (c i) := by
    rw [BoundedFormula.realize_ex]
    exact ⟨f ⟨V⟩ fun i => app σ (c i), (h2 ⟨V⟩ _).1 (by simp)⟩
  obtain ⟨y, hy, h5⟩ := rIn_ex.1 ((h.sigma1 hn hφ.ex hc).2 h4)
  have hc' : ∀ i, (Fin.snoc c y : Fin (m + 1) → V) i ∈ M :=
    Fin.lastCases (by simpa using hy) fun i => by simpa using hc i
  have h6 := h3 ⟨V⟩ M _ hM hc' h5
  have h7 := (h2 ⟨V⟩ _).2 ((h.sigma1 hn hφ hc').1 h5)
  simp only [Fin.snoc_last, Fin.init_snoc] at h6
  subst h6
  refine ⟨hy, ?_⟩
  simpa [Fin.init_def] using h7

end SigmaElem

end Embeddings

end DerivedModel
