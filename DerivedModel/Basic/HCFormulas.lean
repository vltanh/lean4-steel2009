module

public import DerivedModel.Basic.HCTransfer

/-!
# Formulas over the hereditarily countable sets and real formulas

A property of reals that a formula defines over `(HC, ∈, A_0, …, A_{k-1})`, for sets `A_i` of reals,
is given by a real formula (`RF`), whose quantifiers range over the reals, and conversely. In both
directions one formula serves for all models of ZF.

* `HP P`: one formula of `LP k` over the hereditarily countable sets defines `P` in all models. The
  quantifiers over the reals become quantifiers over the hereditarily countable functions from `ω`
  to `ω` (`realH`).
* `NodeCode z x`: the real `z` codes the hereditarily countable set `x`. The relation `NodeRel z` on
  `ω` is well-founded, and `x` is the value of the node `0` in its collapse. Equality of the coded
  sets is bisimilarity (`Bis`), and "`z` codes the real `y`" is a relation between reals
  (`nodeCode_real_iff`). `nodeCode_of_enum`: codes from enumerations of transitive sets.
* `secR E i` is the set of the reals `y` with `jn (cstR i) y ∈ E`. The `k` predicates are given as
  the sections of one set `E` of reals.
* `exists_real_of_HCSatR`: from formulas over `HC` to real formulas.
* `exists_HCSatR_of_real`: from real formulas to formulas over `HC`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {k n : ℕ}

/-! ### Properties given by one formula over `HC` -/

/-- One formula over the hereditarily countable sets with `k` predicates defines `P` in all models.
-/
def HP (P : ∀ A : ZModel.{u}, (Fin k → A) → (Fin n → HC A) → Prop) : Prop :=
  ∃ φ : (LP k).BoundedFormula Empty n, ∀ (A : ZModel.{u}) (E : Fin k → A) (c : Fin n → HC A),
    P A E c ↔ HCSat E φ c

namespace HP

variable {P Q : ∀ A : ZModel.{u}, (Fin k → A) → (Fin n → HC A) → Prop}

theorem congr (h : HP P) (h1 : ∀ A E c, Q A E c ↔ P A E c) : HP Q :=
  let ⟨φ, h⟩ := h; ⟨φ, fun A E c => (h1 A E c).trans (h A E c)⟩

theorem false : HP fun A (_ : Fin k → A) (_ : Fin n → HC A) => False :=
    ⟨.falsum, fun _ _ _ => Iff.rfl⟩

theorem imp (h : HP P) (h' : HP Q) : HP fun A E c => P A E c → Q A E c :=
  let ⟨φ, h⟩ := h; let ⟨ψ, h'⟩ := h'
  ⟨.imp φ ψ, fun A E c => imp_congr (h A E c) (h' A E c)⟩

theorem not (h : HP P) : HP fun A E c => ¬ P A E c := h.imp .false

theorem and (h : HP P) (h' : HP Q) : HP fun A E c => P A E c ∧ Q A E c :=
  (h.imp h'.not).not.congr fun _ _ _ => by tauto

theorem iff (h : HP P) (h' : HP Q) : HP fun A E c => P A E c ↔ Q A E c :=
  ((h.imp h').and (h'.imp h)).congr fun _ _ _ => by tauto

theorem all {P : ∀ A : ZModel.{u}, (Fin k → A) → (Fin n → HC A) → HC A → Prop}
    (h : HP fun A E (c : Fin (n + 1) → HC A) => P A E (Fin.init c) (c (Fin.last n))) :
    HP fun A E c => ∀ x, P A E c x :=
  let ⟨φ, h⟩ := h
  ⟨.all φ, fun A E c => forall_congr' fun x => by
    have h1 := h A E (Fin.snoc c x)
    beta_reduce at h1
    rw [Fin.init_snoc, Fin.snoc_last] at h1; exact h1⟩

theorem ex {P : ∀ A : ZModel.{u}, (Fin k → A) → (Fin n → HC A) → HC A → Prop}
    (h : HP fun A E (c : Fin (n + 1) → HC A) => P A E (Fin.init c) (c (Fin.last n))) :
    HP fun A E c => ∃ x, P A E c x :=
  (HP.all (P := fun A E c x => ¬ P A E c x) h.not).not.congr fun _ _ _ => by simp

theorem pred (i : Fin k) (j : Fin n) : HP fun A (E : Fin k → A) (c : Fin n → HC A) =>
    (c j).1 ∈ E i :=
  ⟨.rel (RelP.pred i) ![.var (.inr j)], fun _ _ _ => Iff.rfl⟩

theorem mem (i j : Fin n) : HP fun A (_ : Fin k → A) (c : Fin n → HC A) => (c i).1 ∈ (c j).1 :=
  ⟨.rel RelP.mem ![.var (.inr i), .var (.inr j)], fun _ _ _ => Iff.rfl⟩

theorem eq (i j : Fin n) : HP fun A (_ : Fin k → A) (c : Fin n → HC A) => (c i).1 = (c j).1 :=
  ⟨.equal (.var (.inr i)) (.var (.inr j)), fun _ _ _ => Subtype.ext_iff.symm⟩

private theorem of_delta0 {n : ℕ} {φ : L.BoundedFormula Empty n} (h : IsDelta0 φ) :
    HP fun A (_ : Fin k → A) (c : Fin n → HC A) => φ.Realize Empty.elim fun i => (c i).1 := by
  induction h with
  | falsum => exact .false
  | equal s t =>
    match s, t with
    | .var (.inr i), .var (.inr j) => exact eq i j
  | mem s t =>
    match s, t with
    | .var (.inr i), .var (.inr j) => exact (mem i j).congr fun A E c => by simp
  | imp _ _ ih ih' => exact ih.imp ih'
  | @ball n i φ _ ih =>
    refine (HP.all (P := fun A _ c x => x.1 ∈ (c i).1 →
      φ.Realize Empty.elim (Fin.snoc (fun i => (c i).1) x.1)) (.imp (mem (Fin.last n) i.castSucc)
        (ih.congr fun A E c => iff_of_eq (congrArg _ (funext fun j =>
          Fin.lastCases (by simp) (fun j => by simp [Fin.init]) j))))).congr fun A E c => ?_
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp]
    constructor
    · intro h x hx; exact h x.1 (by simpa using hx)
    · intro h x hx
      have hx' : x ∈ (c i).1 := by simpa using hx
      exact h ⟨x, (c i).2.mem hx'⟩ hx'

/-- `Δ₀` properties are given by formulas over `HC`. -/
theorem of_d0 {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D0 P) :
    HP fun A (_ : Fin k → A) (c : Fin n → HC A) => P A fun i => (c i).1 :=
  let ⟨_, hφ, h⟩ := h; (of_delta0 hφ).congr fun A _ _ => h A _

end HP

/-! ### Real formulas over `HC` -/

section RealH

variable {V : Type u} [L.Structure V] [IsZF V]

theorem leC_Vs_omega : Vs (omega : V) ≼ᶜ omega :=
  leC_of_surj_ord isOrd_omega (F := hfe) fun _ h => exists_hfe h

theorem isHC_of_subset_Vs {x : V} (h : x ⊆ Vs omega) : IsHC x :=
  isHC_of_subset (isTrans_Vs isOrd_omega) h leC_Vs_omega

theorem isHC_real {x : V} (h : x ∈ Rl V) : IsHC x := isHC_of_subset_Vs (Rl_subset_Vs_omega h)

/-- The bounded part of `SecH`: `h` is the sequence of the places in `y` that lead to the digit `m`
of the section with the number `n`. -/
def SecB (w x y D o n m h : V) : Prop :=
  IsFunc h w w ∧ (∀ a, a ∈ w → a = app D m → a = app h o) ∧
    (∀ r, r ∈ w → ∀ r', r' ∈ w → r' = succ r → ∀ a, a ∈ w → a = app h r →
      ∀ b, b ∈ w → b = app D a → ∀ b', b' ∈ w → b' = succ b → b' = app h r') ∧
      ∀ a, a ∈ w → a = app h n → ∀ b, b ∈ w → b = app y a → b = app x m

/-- The relation that `x` is the section of `y` whose number is the first digit of `z`, with
quantifiers over hereditarily countable sets. -/
def SecH (w x y z : V) : Prop :=
  ∃ D : HC V, RF.DblV w D.1 ∧ ∀ o : HC V, o.1 ∈ w → (∀ t, t ∉ o.1) → ∀ n : HC V, n.1 ∈ w →
    n.1 = app z o.1 → ∀ m : HC V, m.1 ∈ w → ∃ h : HC V, SecB w x y D.1 o.1 n.1 m.1 h.1

/-- Truth of a real formula, with the quantifiers over the hereditarily countable sets that are
functions from `w` to `w`. -/
def realH (w E : V) : ∀ {n : ℕ}, RF n → (Fin n → HC V) → Prop
  | _, .falsum, _ => False
  | _, .mem i, c => (c i).1 ∈ E
  | _, .jn i j k, c => ∃ v : HC V, (∀ D, D ∈ v.1 → IsFunc D w w) ∧
      RF.JnV v.1 w (c i).1 (c j).1 (c k).1
  | _, .sec i j k, c => SecH w (c i).1 (c j).1 (c k).1
  | _, .val i j k, c => (RF.val i j k).realV w w w fun i => (c i).1
  | _, .suc i j, c => (RF.suc i j).realV w w w fun i => (c i).1
  | _, .imp φ ψ, c => realH w E φ c → realH w E ψ c
  | _, .all φ, c => ∀ y : HC V, IsFunc y.1 w w → realH w E φ (Fin.snoc c y)

theorem secH_iff {x y z : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hz : z ∈ Rl V) :
    SecH omega x y z ↔ x = sc y (app z ∅) := by
  rw [← RF.secV_iff (v := Rl V) (fun _ h => h) hx hy hz]
  have hω : ∀ {a : V}, a ∈ (omega : V) → IsHC a := fun h => isHC_omega.mem h
  constructor
  · rintro ⟨D, hD, h⟩
    refine ⟨D.1, mem_Rl.2 hD.1, hD, fun o ho ho' n hn hn' m hm => ?_⟩
    obtain ⟨g, hg, h1⟩ := h ⟨o, hω ho⟩ ho ho' ⟨n, hω hn⟩ hn hn' ⟨m, hω hm⟩ hm
    exact ⟨g.1, mem_Rl.2 hg, hg, h1⟩
  · rintro ⟨D, hD', hD, h⟩
    refine ⟨⟨D, isHC_real hD'⟩, hD, fun o ho ho' n hn hn' m hm => ?_⟩
    obtain ⟨g, hg, h1⟩ := h o.1 ho ho' n.1 hn hn' m.1 hm
    exact ⟨⟨g, isHC_real hg⟩, h1⟩

theorem realH_iff {E : V} : ∀ {n : ℕ} (φ : RF n) {c : Fin n → HC V}, (∀ i, (c i).1 ∈ Rl V) →
    (realH omega E φ c ↔ φ.Real E fun i => (c i).1)
  | _, .falsum, _, _ => Iff.rfl
  | _, .mem _, _, _ => Iff.rfl
  | _, .jn i j k, c, hc => by
    refine Iff.trans ⟨?_, ?_⟩ (RF.jnV_iff (v := Rl V) (fun _ h => h) (hc i) (hc j) (hc k))
    · rintro ⟨v, hv, D, hD, h⟩; exact ⟨D, mem_Rl.2 (hv D hD), h⟩
    · rintro ⟨D, hD, h⟩
      refine ⟨⟨upair D D, ?_⟩, fun D' hD' => ?_, D, by simp, h⟩
      · have hD' := Rl_subset_Vs_omega hD
        refine isHC_of_subset (t := upair D D ∪ Vs omega) (fun a ha b hb => mem_union.2 (.inr ?_))
          (fun a ha => mem_union.2 (.inl ha)) (union_leC_omega (leC_of_surj_ord isOrd_omega
            (F := fun _ => D) fun a ha => ⟨∅, empty_mem_omega, ?_⟩) leC_Vs_omega)
        · rcases mem_union.1 ha with ha | ha
          · obtain rfl : a = D := by simpa using ha
            exact hD' b hb
          · exact isTrans_Vs isOrd_omega a ha b hb
        · exact (by simpa using ha : a = D).symm
      · obtain rfl : D' = D := by simpa using hD'
        exact mem_Rl.1 hD
  | _, .sec i j k, c, hc => secH_iff (hc i) (hc j) (hc k)
  | _, .val i j k, c, hc =>
    ((RF.val i j k).realV_iff (v := Rl V) (E := omega) (fun _ h => h) hc).trans Iff.rfl
  | _, .suc i j, c, hc =>
    ((RF.suc i j).realV_iff (v := Rl V) (E := omega) (fun _ h => h) hc).trans Iff.rfl
  | _, .imp φ ψ, _, hc => imp_congr (realH_iff φ hc) (realH_iff ψ hc)
  | _, .all φ, c, hc => by
    have h : ∀ y : HC V, y.1 ∈ Rl V → (realH omega E φ (Fin.snoc c y) ↔
        φ.Real E (Fin.snoc (fun i => (c i).1) y.1)) := fun y hy =>
      (realH_iff φ (Fin.lastCases (by simpa using hy) fun i => by simpa using hc i)).trans
        (iff_of_eq (congrArg _ (funext fun i => Fin.lastCases (by simp) (fun i => by simp) i)))
    exact ⟨fun h1 y hy => (h ⟨y, isHC_real hy⟩ hy).1 (h1 ⟨y, isHC_real hy⟩ (mem_Rl.1 hy)),
      fun h1 y hy => (h y (mem_Rl.2 hy)).2 (h1 y.1 (mem_Rl.2 hy))⟩

end RealH

namespace HP

theorem _root_.SetModel.D0.secB (w x y D o r m h : Fin n) : D0 fun A (c : Fin n → A) =>
    SecB (c w) (c x) (c y) (c D) (c o) (c r) (c m) (c h) := by
  unfold SecB
  prove_d0r

theorem secH (w i j l : Fin n) : HP fun A (_ : Fin k → A) (c : Fin n → HC A) =>
    SecH (c w).1 (c i).1 (c j).1 (c l).1 := by
  unfold SecH
  refine .ex (.and (.of_d0 (.dblV ⟨w.castSucc, fun _ _ => rfl⟩ ⟨Fin.last _, fun _ _ => rfl⟩)) ?_)
  refine .all (.imp (.mem (Fin.last _) w.castSucc.castSucc) (.imp (.of_d0
    (.isEmpty ⟨Fin.last _, fun _ _ => rfl⟩)) ?_))
  refine .all (.imp (.mem (Fin.last _) w.castSucc.castSucc.castSucc) (.imp (.of_d0
    (.eqApp ⟨l.castSucc.castSucc.castSucc, fun _ _ => rfl⟩ ⟨(Fin.last _).castSucc, fun _ _ => rfl⟩
      ⟨Fin.last _, fun _ _ => rfl⟩)) ?_))
  refine .all (.imp (.mem (Fin.last _) w.castSucc.castSucc.castSucc.castSucc) ?_)
  exact .ex (.of_d0 (.secB w.castSucc.castSucc.castSucc.castSucc.castSucc
    i.castSucc.castSucc.castSucc.castSucc.castSucc j.castSucc.castSucc.castSucc.castSucc.castSucc
    (Fin.last _).castSucc.castSucc.castSucc.castSucc (Fin.last _).castSucc.castSucc.castSucc
    (Fin.last _).castSucc.castSucc (Fin.last _).castSucc (Fin.last _)))

theorem isFunc (i j : Fin n) : HP fun A (_ : Fin k → A) (c : Fin n → HC A) =>
    IsFunc (c i).1 (c j).1 (c j).1 :=
  .of_d0 (.isFunc ⟨i, fun _ _ => rfl⟩ ⟨j, fun _ _ => rfl⟩ ⟨j, fun _ _ => rfl⟩)

theorem realH (p : Fin k) : ∀ {n : ℕ} (ψ : RF n) {m : ℕ} (w : Fin m) (t : Fin n → Fin m),
    HP fun A (E : Fin k → A) (c : Fin m → HC A) =>
      DerivedModel.realH (c w).1 (E p) ψ fun i => c (t i)
  | _, .falsum, _, _, _ => .false
  | _, .mem i, _, _, t => .pred p (t i)
  | _, .jn i j l, m, w, t => by
    refine (HP.ex (P := fun A _ c v => (∀ D : HC A, D.1 ∈ v.1 → IsFunc D.1 (c w).1 (c w).1) ∧
      RF.JnV v.1 (c w).1 (c (t i)).1 (c (t j)).1 (c (t l)).1)
        (.and (.all (.imp (.mem (Fin.last _) (Fin.last _).castSucc)
      (.isFunc (Fin.last _) w.castSucc.castSucc))) (.of_d0 (.jnV ⟨Fin.last _, fun _ _ => rfl⟩
        ⟨w.castSucc, fun _ _ => rfl⟩ ⟨(t i).castSucc, fun _ _ => rfl⟩ ⟨(t j).castSucc,
          fun _ _ => rfl⟩
          ⟨(t l).castSucc, fun _ _ => rfl⟩)))).congr fun A E c => ?_
    refine exists_congr fun v => and_congr_left fun _ => ?_
    exact ⟨fun h D hD => h D.1 hD, fun h D hD => h ⟨D, v.2.mem hD⟩ hD⟩
  | _, .sec i j l, _, w, t => .secH w (t i) (t j) (t l)
  | _, .val i j l, _, w, t => .of_d0 (.realV (.val i j l) ⟨w, fun _ _ => rfl⟩ ⟨w, fun _ _ => rfl⟩
      ⟨w, fun _ _ => rfl⟩ fun r => ⟨t r, fun _ _ => rfl⟩)
  | _, .suc i j, _, w, t => .of_d0 (.realV (.suc i j) ⟨w, fun _ _ => rfl⟩ ⟨w, fun _ _ => rfl⟩
      ⟨w, fun _ _ => rfl⟩ fun r => ⟨t r, fun _ _ => rfl⟩)
  | _, .imp φ ψ, _, w, t => (realH p φ w t).imp (realH p ψ w t)
  | _, .all φ, m, w, t => by
    refine .all (.imp (.isFunc (Fin.last _) w.castSucc) ((realH p φ w.castSucc
      (Fin.snoc (fun i => (t i).castSucc) (Fin.last m))).congr fun A E c => iff_of_eq
        (congrArg _ (funext fun i => Fin.lastCases (by simp) (fun i => by simp [Fin.init]) i))))

/-- The truth of a real formula for one of the predicates is given by a formula over `HC`. -/
theorem exists_real (p : Fin k) (ψ : RF n) : ∃ φ : (LP k).BoundedFormula Empty n,
    ∀ (A : ZModel.{u}) (E : Fin k → A) (x : Fin n → A), (∀ i, x i ∈ Rl A) →
      (HCSatR E φ x ↔ ψ.Real (E p) x) := by
  obtain ⟨φ, hφ⟩ : HP fun A (E : Fin k → A) (c : Fin n → HC A) =>
      ∃ w : HC A, w.1 = omega ∧ DerivedModel.realH w.1 (E p) ψ c :=
    .ex (.and (.of_d0 (.isOmega ⟨Fin.last n, fun _ _ => rfl⟩))
      (.realH p ψ (Fin.last n) fun i => i.castSucc))
  refine ⟨φ, fun A E x hx => ?_⟩
  have h1 : ∀ c : Fin n → HC A, (∀ i, (c i).1 = x i) → (HCSat E φ c ↔ ψ.Real (E p) x) := by
    intro c hc
    rw [← hφ]
    have h2 := realH_iff (E := E p) ψ (c := c) fun i => hc i ▸ hx i
    rw [show (fun i => (c i).1) = x from funext hc] at h2
    rw [← h2]
    exact ⟨fun ⟨w, hw, h⟩ => hw ▸ h, fun h => ⟨⟨omega, isHC_omega⟩, rfl, h⟩⟩
  exact ⟨fun ⟨c, hc, h⟩ => (h1 c hc).1 h, fun h => ⟨fun i => ⟨x i, isHC_real (hx i)⟩, fun _ => rfl,
    (h1 _ fun _ => rfl).2 h⟩⟩

end HP

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes of hereditarily countable sets -/

/-- The real `z` as a relation on `ω`: the pair of `i` and `j`. -/
def NodeRel (z i j : V) : Prop := app z (pr i j) = ∅

@[defn] protected theorem DP.nodeRel {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => NodeRel (f c) (g c) (h c) := by unfold DerivedModel.NodeRel; prove_def

/-- The relation of `z` has no descending sequence. -/
def WFR (z : V) : Prop :=
  ¬ ∃ d, d ∈ Rl V ∧ ∀ m, m ∈ (omega : V) → NodeRel z (app d (succ m)) (app d m)

/-- The function `c` is the collapse of the relation of `z`. -/
def IsCo (z c : V) : Prop :=
  ∀ i, i ∈ (omega : V) → ∀ w, w ∈ app c i ↔ ∃ j, j ∈ (omega : V) ∧ NodeRel z j i ∧ w = app c j

/-- The nodes `i` of `a` and `j` of `b` are related by a bisimulation. -/
def Bis (a i b j : V) : Prop := ∃ s, s ∈ Rl V ∧ NodeRel s i j ∧
  ∀ i', i' ∈ (omega : V) → ∀ j', j' ∈ (omega : V) → NodeRel s i' j' →
    (∀ p, p ∈ (omega : V) → NodeRel a p i' → ∃ q, q ∈ (omega : V) ∧ NodeRel b q j' ∧
      NodeRel s p q) ∧
      ∀ q, q ∈ (omega : V) → NodeRel b q j' → ∃ p, p ∈ (omega : V) ∧ NodeRel a p i' ∧ NodeRel s p q

/-- A definable function from numbers to numbers is a real. -/
theorem lam_mem_Rl {F : V → V} (h : ∀ m, m ∈ (omega : V) → F m ∈ (omega : V))
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : lam omega F ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _ hF).isFunc fun m hm => by rw [app_lam hm hF]; exact h m hm)

/-- A nonempty set of numbers has a minimal element for a relation without descending sequences. -/
theorem WFR.exists_min {z B : V} (h : WFR z) (hB : B ⊆ omega) (h0 : ∃ i, i ∈ B) :
    ∃ i, i ∈ B ∧ ∀ j, j ∈ B → ¬ NodeRel z j i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := h0
  have hS : ∀ i, i ∈ B → lst (fun j => j ∈ B ∧ NodeRel z j i) ∈ B ∧
      NodeRel z (lst fun j => j ∈ B ∧ NodeRel z j i) i := fun i hi => by
    obtain ⟨j, hj, hji⟩ := hcon i hi
    exact lst_spec (P := fun j => j ∈ B ∧ NodeRel z j i) (isOrd_omega.mem (hB _ hj)) ⟨hj, hji⟩
      (by prove_def) |>.2.1
  let d : V → V := natRec i₀ fun _ a => lst fun j => j ∈ B ∧ NodeRel z j a
  have hd0 : d ∅ = i₀ := natRec_empty (by prove_def)
  have hds : ∀ m, m ∈ (omega : V) → d (succ m) = lst fun j => j ∈ B ∧ NodeRel z j (d m) :=
    fun m hm => natRec_succ (by prove_def) hm
  have hdB : ∀ m, m ∈ (omega : V) → d m ∈ B := fun m hm =>
    omega_induction (P := fun m => d m ∈ B) (by prove_def) (hd0 ▸ hi₀)
      (fun m hm ih => by rw [hds m hm]; exact (hS _ ih).1) hm
  refine h ⟨lam omega d, lam_mem_Rl fun m hm => hB _ (hdB m hm), fun m hm => ?_⟩
  rw [app_lam (succ_mem_omega hm), app_lam hm, hds m hm]
  exact (hS _ (hdB m hm)).2

/-- A relation without descending sequences has a collapse. -/
theorem WFR.exists_co {z : V} (h : WFR z) : ∃ c, IsCo z c :=
  exists_collapse (S := omega) (R := fun j i => NodeRel z j i) (by prove_def) fun _ => h.exists_min

/-- Every definable relation on the numbers is the relation of a real. -/
theorem exists_nodeRel (P : V → V → Prop) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by
    prove_def) :
    ∃ z, z ∈ Rl V ∧ ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → (NodeRel z i j ↔ P i j) := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  let Q : V → Prop := fun k => ∃ i j, i ∈ (omega : V) ∧ j ∈ (omega : V) ∧ k = pr i j ∧ P i j
  let F : V → V := fun k => sep (succ ∅) fun _ => ¬ Q k
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hF1 : ∀ k, F k = ∅ ↔ Q k := fun k => by
    have h1 : ∀ y, y ∈ F k ↔ y ∈ succ (∅ : V) ∧ ¬ Q k := fun y => mem_sep
    constructor
    · intro h; by_contra h2
      exact notMem_empty _ (h ▸ (h1 ∅).2 ⟨by simp, h2⟩)
    · exact fun h => eq_empty_iff.2 fun y hy => ((h1 y).1 hy).2 h
  have hF2 : ∀ k, F k ∈ (omega : V) := fun k => by
    by_cases h : Q k
    · rw [(hF1 k).2 h]; exact empty_mem_omega
    · have h1 : F k = succ ∅ := SetModel.ext fun y => (mem_sep).trans (and_iff_left h)
      rw [h1]; exact succ_mem_omega empty_mem_omega
  refine ⟨lam omega F, lam_mem_Rl (fun k _ => hF2 k) hF, fun i j hi hj => ?_⟩
  rw [NodeRel, app_lam (pr_mem hi hj) hF, hF1]
  constructor
  · rintro ⟨i', j', hi', hj', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := pr_inj hi hj hi' hj' h1
    exact h2
  · exact fun h => ⟨i, j, hi, hj, rfl, h⟩

/-- **Bisimilar nodes have the same value.** -/
theorem WFR.bis_iff {a b ca cb i j : V} (h : WFR a) (ha : IsCo a ca) (hb : IsCo b cb)
    (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) : Bis a i b j ↔ app ca i = app cb j := by
  constructor
  · rintro ⟨s, -, hij, hs⟩
    by_contra hne
    have hB : ∀ i, i ∈ sep omega (fun i => ∃ j, j ∈ (omega : V) ∧ NodeRel s i j ∧
      app ca i ≠ app cb j) ↔
        i ∈ (omega : V) ∧ ∃ j, j ∈ (omega : V) ∧ NodeRel s i j ∧ app ca i ≠ app cb j :=
      fun i => mem_sep
    obtain ⟨i', hi', hmin⟩ := h.exists_min (fun i hi => ((hB i).1 hi).1)
      ⟨i, (hB i).2 ⟨hi, j, hj, hij, hne⟩⟩
    obtain ⟨hi', j', hj', hij', hne'⟩ := (hB i').1 hi'
    have key : ∀ p q, p ∈ (omega : V) → q ∈ (omega : V) → NodeRel a p i' → NodeRel s p q →
      app ca p = app cb q :=
      fun p q hp hq h1 h2 => by_contra fun h3 => hmin p ((hB p).2 ⟨hp, q, hq, h2, h3⟩) h1
    obtain ⟨h1, h2⟩ := hs i' hi' j' hj' hij'
    refine hne' (SetModel.ext fun w => ?_)
    rw [ha i' hi', hb j' hj']
    constructor
    · rintro ⟨p, hp, hpi, rfl⟩
      obtain ⟨q, hq, hqj, hpq⟩ := h1 p hp hpi
      exact ⟨q, hq, hqj, key p q hp hq hpi hpq⟩
    · rintro ⟨q, hq, hqj, rfl⟩
      obtain ⟨p, hp, hpi, hpq⟩ := h2 q hq hqj
      exact ⟨p, hp, hpi, (key p q hp hq hpi hpq).symm⟩
  · intro hij
    obtain ⟨s, hs, hs'⟩ : ∃ s, s ∈ Rl V ∧ ∀ i' j', i' ∈ (omega : V) → j' ∈ (omega : V) →
        (NodeRel s i' j' ↔ app ca i' = app cb j') :=
          exists_nodeRel (fun i' j' => app ca i' = app cb j')
    refine ⟨s, hs, (hs' i j hi hj).2 hij, fun i' hi' j' hj' h1 => ?_⟩
    replace h1 := (hs' i' j' hi' hj').1 h1
    constructor
    · intro p hp hpi
      obtain ⟨q, hq, hqj, h2⟩ := (hb j' hj' _).1 (h1 ▸ (ha i' hi' _).2 ⟨p, hp, hpi, rfl⟩)
      exact ⟨q, hq, hqj, (hs' p q hp hq).2 h2⟩
    · intro q hq hqj
      obtain ⟨p, hp, hpi, h2⟩ := (ha i' hi' _).1 (h1 ▸ (hb j' hj' _).2 ⟨q, hq, hqj, rfl⟩)
      exact ⟨p, hp, hpi, (hs' p q hp hq).2 h2.symm⟩

/-- The real `z` codes the set `x`: the relation of `z` is well-founded, and `x` is the value of the
node `0`. -/
def NodeCode (z x : V) : Prop := z ∈ Rl V ∧ WFR z ∧ ∃ c, IsCo z c ∧ app c ∅ = x

/-- A real codes a hereditarily countable set. -/
theorem NodeCode.isHC {z x : V} (h : NodeCode z x) : IsHC x := by
  obtain ⟨-, -, c, hc, rfl⟩ := h
  refine isHC_of_subset (t := repl omega (app c)) (fun a ha b hb => ?_) (fun a ha => ?_)
    (leC_of_surj_ord isOrd_omega (F := app c) fun b hb => (mem_repl).1 hb |>.imp fun _ h =>
      ⟨h.1, h.2.symm⟩)
  · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 ha
    obtain ⟨j, hj, -, rfl⟩ := (hc i hi b).1 hb
    exact (mem_repl).2 ⟨j, hj, rfl⟩
  · obtain ⟨j, hj, -, rfl⟩ := (hc ∅ empty_mem_omega a).1 ha
    exact (mem_repl).2 ⟨j, hj, rfl⟩

/-- Let `e` be an enumeration, in the order type `ω`, of a transitive set. A real `z` that gives the
relation `e(i) ∈ e(j)` codes the set `e(0)`. -/
theorem nodeCode_of_enum {e z : V} (hz : z ∈ Rl V)
    (h : ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (NodeRel z i j ↔ app e i ∈ app e j))
    (he : ∀ i, i ∈ (omega : V) → ∀ w, w ∈ app e i → ∃ j, j ∈ (omega : V) ∧ w = app e j) :
    NodeCode z (app e ∅) := by
  refine ⟨hz, ?_, e, fun i hi w => ⟨fun hw => ?_, ?_⟩, rfl⟩
  · rintro ⟨d, hd, h1⟩
    have hdm : ∀ {m}, m ∈ (omega : V) → app d m ∈ (omega : V) := fun hm => (mem_Rl.1 hd).app_mem hm
    obtain ⟨w, hw, -, hmin⟩ := exists_minimal (x := repl omega fun m => app e (app d m))
      (P := fun _ => True) ⟨_, (mem_repl).2 ⟨∅, empty_mem_omega, rfl⟩, trivial⟩
    obtain ⟨m, hm, rfl⟩ := (mem_repl).1 hw
    exact hmin _ ((h _ (hdm (succ_mem_omega hm)) _ (hdm hm)).1 (h1 m hm))
      ((mem_repl).2 ⟨_, succ_mem_omega hm, rfl⟩) trivial
  · obtain ⟨j, hj, rfl⟩ := he i hi w hw
    exact ⟨j, hj, (h j hj i hi).2 hw, rfl⟩
  · rintro ⟨j, hj, h1, rfl⟩
    exact (h j hj i hi).1 h1

/-- Every hereditarily countable set has a code. -/
theorem IsHC.exists_nodeCode {x : V} (h : IsHC x) : ∃ z, NodeCode z x := by
  obtain ⟨g, hg⟩ := h
  -- an enumeration `e` of the transitive closure of `{x}` with the value `x` at `0`
  obtain ⟨e, he0, he, het⟩ : ∃ e : V, app e ∅ = x ∧
      (∀ i, i ∈ (omega : V) → ∀ w, w ∈ app e i → ∃ j, j ∈ (omega : V) ∧ w = app e j) ∧
        IsFn e omega := by
    obtain ⟨hgf, hgi⟩ := hg
    have hgt : ∀ a, a ∈ tc x → app g a ∈ (omega : V) := fun a ha => hgf.app_mem ha
    let F : V → V := fun i => sep (tc x) fun u => (i = ∅ ∧ u ∈ x) ∨
      ∃ w, w ∈ tc x ∧ succ (app g w) = i ∧ u ∈ w
    have hF : ∀ i u, u ∈ F i ↔ u ∈ tc x ∧ ((i = ∅ ∧ u ∈ x) ∨
      ∃ w, w ∈ tc x ∧ succ (app g w) = i ∧ u ∈ w) := fun i u => mem_sep
    have hF0 : F ∅ = x := SetModel.ext fun u => (hF _ _).trans
      ⟨fun h => h.2.elim (·.2) fun ⟨w, _, h1, _⟩ => absurd h1 (succ_ne_empty _),
        fun h => ⟨subset_tc x u h, .inl ⟨rfl, h⟩⟩⟩
    have hFw : ∀ w, w ∈ tc x → F (succ (app g w)) = w := fun w hw => SetModel.ext fun u =>
      (hF _ _).trans ⟨fun h => h.2.elim (fun h => absurd h.1 (succ_ne_empty _))
        fun ⟨w', hw', h1, h2⟩ =>
        hgi _ _ hw' hw (succ_inj h1) ▸ h2,
        fun h => ⟨isTrans_tc x w hw u h, .inr ⟨w, hw, rfl, h⟩⟩⟩
    refine ⟨lam omega F, (app_lam empty_mem_omega).trans hF0, fun i hi u hu => ?_, isFn_lam _⟩
    rw [app_lam hi] at hu
    have hu' := ((hF _ _).1 hu).1
    exact ⟨_, succ_mem_omega (hgt u hu'), by rw [app_lam (succ_mem_omega (hgt u hu')), hFw u hu']⟩
  obtain ⟨z, hz, hz'⟩ := exists_nodeRel fun i j => app e i ∈ app e j
  exact ⟨z, he0 ▸ nodeCode_of_enum hz (fun i hi j hj => hz' i j hi hj) he⟩
/-- The set of the node `j` of `z` is an element of the set of the node `i`. -/
def MemN (z j i : V) : Prop := ∃ j', j' ∈ (omega : V) ∧ NodeRel z j' i ∧ Bis z j z j'

/-- The sequence `d` lists nodes of `z` whose sets are the numbers. -/
def NumN (z d : V) : Prop := ∀ m, m ∈ (omega : V) →
  (∀ j, j ∈ (omega : V) → NodeRel z j (app d m) → ∃ k, k ∈ (omega : V) ∧ k ∈ m ∧
    Bis z j z (app d k)) ∧
    ∀ k, k ∈ (omega : V) → k ∈ m → MemN z (app d k) (app d m)

/-- The set of the node `q` of `z` is the pair of the sets of the nodes `a` and `b`. -/
def PairN (z q a b : V) : Prop :=
  (∀ j, j ∈ (omega : V) → NodeRel z j q → Bis z j z a ∨ Bis z j z b) ∧ MemN z a q ∧ MemN z b q

/-- The set of the node `p` of `z` is the ordered pair of the sets of the nodes `a` and `b`. -/
def OpN (z p a b : V) : Prop := ∃ q, q ∈ (omega : V) ∧ ∃ r, r ∈ (omega : V) ∧
  PairN z q a a ∧ PairN z r a b ∧ PairN z p q r

/-- The set of the node `0` of `z` is the real `y`. -/
def RealN (z d y : V) : Prop :=
  (∀ j, j ∈ (omega : V) → NodeRel z j ∅ → ∃ m, m ∈ (omega : V) ∧
    OpN z j (app d m) (app d (app y m))) ∧
    ∀ m, m ∈ (omega : V) → ∃ j, j ∈ (omega : V) ∧ NodeRel z j ∅ ∧
      OpN z j (app d m) (app d (app y m))

section Nodes

variable {z c d y : V}

theorem memN_iff (h : WFR z) (hc : IsCo z c) {i j : V} (hi : i ∈ (omega : V))
    (hj : j ∈ (omega : V)) :
    MemN z j i ↔ app c j ∈ app c i := by
  rw [hc i hi]
  exact exists_congr fun j' => and_congr_right fun hj' => and_congr_right fun _ =>
    h.bis_iff hc hc hj hj'

theorem pairN_iff (h : WFR z) (hc : IsCo z c) {q a b : V} (hq : q ∈ (omega : V))
    (ha : a ∈ (omega : V))
    (hb : b ∈ (omega : V)) : PairN z q a b ↔ app c q = upair (app c a) (app c b) := by
  rw [PairN, memN_iff h hc hq ha, memN_iff h hc hq hb]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine SetModel.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨j, hj, hjq, rfl⟩ := (hc q hq w).1 hw
      exact mem_upair.2 ((h1 j hj hjq).imp (h.bis_iff hc hc hj ha).1 (h.bis_iff hc hc hj hb).1)
    · rcases mem_upair.1 hw with rfl | rfl
      · exact h2
      · exact h3
  · intro h1
    refine ⟨fun j hj hjq => ?_, by simp [h1], by simp [h1]⟩
    have h2 : app c j ∈ app c q := (hc q hq _).2 ⟨j, hj, hjq, rfl⟩
    exact (mem_upair.1 (h1 ▸ h2)).imp (h.bis_iff hc hc hj ha).2 (h.bis_iff hc hc hj hb).2

/-- An element of the set of a node is the set of a node. -/
theorem IsCo.exists_node (hc : IsCo z c) {i w : V} (hi : i ∈ (omega : V)) (hw : w ∈ app c i) :
    ∃ j, j ∈ (omega : V) ∧ app c j = w :=
  let ⟨j, hj, _, h⟩ := (hc i hi w).1 hw; ⟨j, hj, h.symm⟩

theorem opN_iff (h : WFR z) (hc : IsCo z c) {p a b : V} (hp : p ∈ (omega : V))
    (ha : a ∈ (omega : V))
    (hb : b ∈ (omega : V)) : OpN z p a b ↔ app c p = opair (app c a) (app c b) := by
  constructor
  · rintro ⟨q, hq, r, hr, h1, h2, h3⟩
    rw [(pairN_iff h hc hp hq hr).1 h3, (pairN_iff h hc hq ha ha).1 h1,
      (pairN_iff h hc hr ha hb).1 h2,
      opair]
  · intro h1
    obtain ⟨q, hq, hq'⟩ := hc.exists_node hp (w := upair (app c a) (app c a)) (by simp [h1, opair])
    obtain ⟨r, hr, hr'⟩ := hc.exists_node hp (w := upair (app c a) (app c b)) (by simp [h1, opair])
    exact ⟨q, hq, r, hr, (pairN_iff h hc hq ha ha).2 hq', (pairN_iff h hc hr ha hb).2 hr',
      (pairN_iff h hc hp hq hr).2 (by rw [h1, hq', hr', opair])⟩

/-- The node `d(m)` has the value `m`. -/
theorem NumN.app_eq (hd : NumN z d) (h : WFR z) (hc : IsCo z c) (hdR : d ∈ Rl V) :
    ∀ m, m ∈ (omega : V) → app c (app d m) = m := by
  have hdm : ∀ {m}, m ∈ (omega : V) → app d m ∈ (omega : V) := fun hm => (mem_Rl.1 hdR).app_mem hm
  intro m hm
  have key : ∀ m, m ∈ (omega : V) → ∀ k, k ∈ (omega : V) → (k ∈ m ∨ k = m) →
    app c (app d k) = k := by
    intro m hm
    refine omega_induction (P := fun m => ∀ k, k ∈ (omega : V) → (k ∈ m ∨ k = m) →
      app c (app d k) = k)
      (by prove_def) ?_ ?_ hm
    · rintro k hk (h1 | rfl)
      · exact absurd h1 (notMem_empty _)
      · refine eq_empty_iff.2 fun w hw => ?_
        obtain ⟨j, hj, hjq, rfl⟩ := (hc _ (hdm hk) w).1 hw
        obtain ⟨k, -, h2, -⟩ := (hd _ hk).1 j hj hjq
        exact notMem_empty _ h2
    · intro m hm ih k hk hk'
      rcases hk' with h1 | rfl
      · exact ih k hk (mem_succ.1 h1 |>.symm.elim (fun h => .inr h) .inl)
      · refine SetModel.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
        · obtain ⟨j, hj, hjq, rfl⟩ := (hc _ (hdm hk) w).1 hw
          obtain ⟨k', hk', h2, h3⟩ := (hd _ hk).1 j hj hjq
          rw [(h.bis_iff hc hc hj (hdm hk')).1 h3,
            ih k' hk' (mem_succ.1 h2 |>.symm.elim (fun h => .inr h) .inl)]
          exact h2
        · have hw' := isOrd_omega.1 _ hk _ hw
          have h2 := (memN_iff h hc (hdm hk) (hdm hw')).1 ((hd _ hk).2 w hw' hw)
          rwa [ih w hw' (mem_succ.1 hw |>.symm.elim (fun h => .inr h) .inl)] at h2
  exact key m hm m hm (.inr rfl)

/-- The real `z` codes the real `y` if and only if `RealN` holds for a sequence of nodes for the
numbers. -/
theorem nodeCode_real_iff (hz : z ∈ Rl V) (h : WFR z) (hy : y ∈ Rl V) :
    NodeCode z y ↔ ∃ d, d ∈ Rl V ∧ NumN z d ∧ RealN z d y := by
  have hyf := mem_Rl.1 hy
  have hmem : ∀ w, w ∈ y ↔ ∃ m, m ∈ (omega : V) ∧ w = opair m (app y m) := fun w => by
    rw [hyf.mem_iff]
  constructor
  · rintro ⟨-, -, c, hc, h0⟩
    have hnode : ∀ m, m ∈ (omega : V) → ∃ j, j ∈ (omega : V) ∧ app c j = m := by
      intro m hm
      obtain ⟨p, hp, hp'⟩ := hc.exists_node empty_mem_omega (h0 ▸ (hmem _).2 ⟨m, hm, rfl⟩)
      obtain ⟨q, hq, hq'⟩ := hc.exists_node hp (w := upair m m) (by simp [hp', opair])
      exact hc.exists_node hq (w := m) (by simp [hq'])
    let D : V → V := fun m => lst fun j => j ∈ (omega : V) ∧ app c j = m
    have hD : ∀ m, m ∈ (omega : V) → D m ∈ (omega : V) ∧ app c (D m) = m := fun m hm => by
      obtain ⟨j, hj, hj'⟩ := hnode m hm
      exact (lst_spec (P := fun j => j ∈ (omega : V) ∧ app c j = m) (isOrd_omega.mem hj) ⟨hj, hj'⟩
        (by prove_def)).2.1
    have hDd : DT fun c : Fin 1 → V => D (c 0) := by prove_def
    have hdR : lam omega D ∈ Rl V := lam_mem_Rl (fun m hm => (hD m hm).1) hDd
    have hd : ∀ m, m ∈ (omega : V) → app (lam omega D) m ∈ (omega : V) ∧
      app c (app (lam omega D) m) = m :=
      fun m hm => by rw [app_lam hm hDd]; exact hD m hm
    refine ⟨lam omega D, hdR, fun m hm => ⟨fun j hj hjm => ?_, fun k hk hkm => ?_⟩,
      fun j hj hj0 => ?_,
      fun m hm => ?_⟩
    · have h1 : app c j ∈ m := (hd m hm).2 ▸ (hc _ (hd m hm).1 _).2 ⟨j, hj, hjm, rfl⟩
      have h2 := isOrd_omega.1 _ hm _ h1
      exact ⟨_, h2, h1, (h.bis_iff hc hc hj (hd _ h2).1).2 (hd _ h2).2.symm⟩
    · rw [memN_iff h hc (hd m hm).1 (hd k hk).1, (hd m hm).2, (hd k hk).2]; exact hkm
    · have h1 : app c j ∈ y := h0 ▸ (hc _ empty_mem_omega _).2 ⟨j, hj, hj0, rfl⟩
      obtain ⟨m, hm, hm'⟩ := (hmem _).1 h1
      have h2 := hyf.app_mem hm
      exact ⟨m, hm, (opN_iff h hc hj (hd m hm).1 (hd _ h2).1).2
        (by rw [(hd m hm).2, (hd _ h2).2]; exact hm')⟩
    · have h2 := hyf.app_mem hm
      obtain ⟨j, hj, hj0, hj'⟩ := (hc _ empty_mem_omega _).1 (h0 ▸ (hmem _).2 ⟨m, hm, rfl⟩)
      exact ⟨j, hj, hj0, (opN_iff h hc hj (hd m hm).1 (hd _ h2).1).2
        (by rw [(hd m hm).2, (hd _ h2).2, ← hj', h0])⟩
  · rintro ⟨d, hdR, hd, h1, h2⟩
    obtain ⟨c, hc⟩ := h.exists_co
    have hdm : ∀ {m}, m ∈ (omega : V) → app d m ∈ (omega : V) := fun hm => (mem_Rl.1 hdR).app_mem hm
    have hv := hd.app_eq h hc hdR
    refine ⟨hz, h, c, hc, SetModel.ext fun w => ?_⟩
    rw [hc _ empty_mem_omega, hmem]
    constructor
    · rintro ⟨j, hj, hj0, rfl⟩
      obtain ⟨m, hm, h3⟩ := h1 j hj hj0
      refine ⟨m, hm, ?_⟩
      rw [(opN_iff h hc hj (hdm hm) (hdm (hyf.app_mem hm))).1 h3, hv m hm, hv _ (hyf.app_mem hm)]
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨j, hj, hj0, h3⟩ := h2 m hm
      refine ⟨j, hj, hj0, ?_⟩
      rw [(opN_iff h hc hj (hdm hm) (hdm (hyf.app_mem hm))).1 h3, hv m hm, hv _ (hyf.app_mem hm)]

end Nodes

/-- The section of the set `E` of reals at the number `i`: the reals `y` with `jn (cstR i) y ∈ E`.
-/
noncomputable def secR {V : Type u} [L.Structure V] [IsZF V] (E i : V) : V :=
  sep (Rl V) fun y => jn (cstR i) y ∈ E

/-- Two codes code the same set if and only if their nodes `0` are bisimilar. -/
theorem NodeCode.bis_iff {V : Type u} [L.Structure V] [IsZF V] {a b x y : V} (ha : NodeCode a x)
    (hb : NodeCode b y) :
    Bis a ∅ b ∅ ↔ x = y := by
  obtain ⟨-, h, c, hc, rfl⟩ := ha
  obtain ⟨-, -, d, hd, rfl⟩ := hb
  exact h.bis_iff hc hd empty_mem_omega empty_mem_omega

/-- The set coded by `a` is an element of the set coded by `b`, in terms of the nodes. -/
theorem NodeCode.mem_iff {V : Type u} [L.Structure V] [IsZF V] {a b x y : V} (ha : NodeCode a x)
    (hb : NodeCode b y) :
    (∃ j, j ∈ (omega : V) ∧ NodeRel b j ∅ ∧ Bis a ∅ b j) ↔ x ∈ y := by
  obtain ⟨-, h, c, hc, rfl⟩ := ha
  obtain ⟨-, -, d, hd, rfl⟩ := hb
  rw [hd _ empty_mem_omega]
  exact exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ =>
    h.bis_iff hc hd empty_mem_omega hj

section Real

variable {f g h l : ∀ A : ZModel.{u}, A → (Fin n → A) → A}

theorem _root_.SetModel.UR.nodeRel (hf : URT f) (hg : URN g) (hh : URN h) :
    UR fun A E c => NodeRel (f A E c) (g A E c) (h A E c) := .eqN (.app hf (.pr hg hh)) .empty

local macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.nodeRel ?_ ?_ ?_)

theorem _root_.SetModel.UR.wfr (hf : URT f) : UR fun A E c => WFR (f A E c) := by
  have h : UR fun A _ (c : Fin 1 → A) => WFR (c 0) := by unfold WFR; prove_ur
  exact h.comp (θ := ![f]) fun i => by fin_cases i; exact hf

theorem _root_.SetModel.UR.bis (hf : URT f) (hg : URN g) (hh : URT h) (hl : URN l) :
    UR fun A E c => Bis (f A E c) (g A E c) (h A E c) (l A E c) := by
  have h1 : UR fun A _ (c : Fin 4 → A) => Bis (c 0) (app (c 1) ∅) (c 2) (app (c 3) ∅) := by
    unfold Bis; prove_ur
  refine (h1.comp (θ := ![f, fun A E c => cstR (g A E c), h, fun A E c => cstR (l A E c)])
    fun i => ?_).congr fun A E c hc => ?_
  · fin_cases i
    exacts [hf, .cstR hg, hh, .cstR hl]
  · simp [app_cstR empty_mem_omega]

local macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.bis ?_ ?_ ?_ ?_)

theorem _root_.SetModel.UR.memNode (hf : URT f) (hg : URN g) (hh : URN h) :
    UR fun A E c => MemN (f A E c) (g A E c) (h A E c) := by
  have h1 : UR fun A _ (c : Fin 3 → A) => MemN (c 0) (app (c 1) ∅) (app (c 2) ∅) := by
    unfold MemN; prove_ur
  refine (h1.comp (θ := ![f, fun A E c => cstR (g A E c), fun A E c => cstR (h A E c)])
    fun i => ?_).congr fun A E c hc => ?_
  · fin_cases i
    exacts [hf, .cstR hg, .cstR hh]
  · simp [app_cstR empty_mem_omega]

local macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.memNode ?_ ?_ ?_)

theorem _root_.SetModel.UR.opN (hf : URT f) (hg : URN g) (hh : URN h) (hl : URN l) :
    UR fun A E c => OpN (f A E c) (g A E c) (h A E c) (l A E c) := by
  have h1 : UR fun A _ (c : Fin 4 → A) => OpN (c 0) (app (c 1) ∅) (app (c 2) ∅) (app (c 3) ∅) := by
    unfold OpN PairN; prove_ur
  refine (h1.comp (θ := ![f, fun A E c => cstR (g A E c), fun A E c => cstR (h A E c),
    fun A E c => cstR (l A E c)]) fun i => ?_).congr fun A E c hc => ?_
  · fin_cases i
    exacts [hf, .cstR hg, .cstR hh, .cstR hl]
  · simp [app_cstR empty_mem_omega]

local macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.opN ?_ ?_ ?_ ?_)

theorem _root_.SetModel.UR.numN (i j : Fin n) : UR fun A _ (c : Fin n → A) => NumN (c i) (c j) := by
  unfold NumN; prove_ur

theorem _root_.SetModel.UR.realN (i j l : Fin n) :
    UR fun A _ (c : Fin n → A) => RealN (c i) (c j) (c l) := by
  unfold RealN; prove_ur

theorem _root_.SetModel.UR.nodeCode (i j : Fin n) :
    UR fun A _ (c : Fin n → A) => WFR (c i) → NodeCode (c i) (c j) := by
  have h : UR fun A _ (c : Fin 2 → A) => ∃ d, d ∈ Rl A ∧ NumN (c 0) d ∧ RealN (c 0) d (c 1) :=
    .ex (.and (.numN 0 (Fin.last _)) (.realN 0 (Fin.last _) 1))
  refine ((UR.wfr (.var i)).imp (h.rename ![i, j])).congr fun A E c hc =>
    imp_congr_right fun h1 => ?_
  exact nodeCode_real_iff (hc i) h1 (hc j)

theorem _root_.SetModel.UR.memCode (i j : Fin n) : UR fun A _ (c : Fin n → A) =>
    ∃ l, l ∈ (omega : A) ∧ NodeRel (c j) l ∅ ∧ Bis (c i) ∅ (c j) l := by
  prove_ur

end Real

/-- A formula over the hereditarily countable sets is given by a real formula on the codes. -/
theorem exists_real_on_codes {n : ℕ} (φ : (LP k).BoundedFormula Empty n) : ∃ ψ : RF n,
    ∀ (A : ZModel.{u}) (E : A) (z : Fin n → A) (c : Fin n → HC A), (∀ i, NodeCode (z i) (c i).1) →
      (HCSat (fun i : Fin k => secR E (num i)) φ c ↔ ψ.Real E z) := by
  -- it suffices to find a real relation
  suffices h : ∃ P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop, UR P ∧
      ∀ (A : ZModel.{u}) (E : A) (z : Fin n → A) (c : Fin n → HC A), (∀ i, NodeCode (z i) (c i).1) →
        (HCSat (fun i : Fin k => secR E (num i)) φ c ↔ P A E z) by
    obtain ⟨P, ⟨ψ, hψ⟩, h⟩ := h
    exact ⟨ψ, fun A E z c hz => (h A E z c hz).trans (hψ A E z fun i => (hz i).1)⟩
  induction φ with
  | falsum => exact ⟨_, .false, fun _ _ _ _ _ => Iff.rfl⟩
  | equal s t =>
    match s, t with
    | .var (.inr i), .var (.inr j) =>
      refine ⟨_, .bis (.var i) .empty (.var j) .empty, fun A E z c hz => ?_⟩
      exact Subtype.ext_iff.trans ((hz i).bis_iff (hz j)).symm
  | rel R ts =>
    cases R with
    | mem =>
      match h0 : ts 0, h1 : ts 1 with
      | .var (.inr i), .var (.inr j) =>
        refine ⟨_, .memCode i j, fun A E z c hz => ?_⟩
        exact (hcSat_mem h0 h1).trans ((hz i).mem_iff (hz j)).symm
    | pred p =>
      match h0 : ts 0 with
      | .var (.inr i) =>
        refine ⟨fun A E z => ∃ y, y ∈ Rl A ∧ jn (cstR (num p)) y ∈ E ∧
          (WFR (z i) → NodeCode (z i) y), ?_,
          fun A E z c hz => ?_⟩
        · refine .ex (.and (by prove_ur) (.nodeCode i.castSucc (Fin.last _)))
        · have h2 : HCSat (fun i : Fin k => secR E (num i)) (.rel (RelP.pred p) ts) c ↔
              (c i).1 ∈ secR E (num p) := hcSat_pred h0
          rw [h2, secR, mem_sep]
          constructor
          · exact fun h => ⟨_, h.1, h.2, fun _ => hz i⟩
          · rintro ⟨y, hy, hyE, h3⟩
            have h4 := h3 (hz i).2.1
            obtain ⟨-, h, c', hc', h5⟩ := hz i
            obtain ⟨-, -, d, hd, h6⟩ := h4
            have h7 : (c i).1 = y := by
              rw [← h5, ← h6]
              exact (h.bis_iff hc' hd empty_mem_omega empty_mem_omega).1
                ((h.bis_iff hc' hc' empty_mem_omega empty_mem_omega).2 rfl)
            exact h7 ▸ ⟨hy, hyE⟩
  | imp φ ψ ih ih' =>
    obtain ⟨P, hP, h⟩ := ih
    obtain ⟨Q, hQ, h'⟩ := ih'
    exact ⟨_, hP.imp hQ, fun A E z c hz => imp_congr (h A E z c hz) (h' A E z c hz)⟩
  | @all n φ ih =>
    obtain ⟨P, hP, h⟩ := ih
    refine ⟨fun A E z => ∀ y, y ∈ Rl A → WFR y → P A E (Fin.snoc z y),
      .all (.imp (.wfr (.var (Fin.last _)))
      (hP.congr fun A E c _ => by simp)), fun A E z c hz => ?_⟩
    have h1 : ∀ (y : A) (x : HC A), NodeCode y x.1 →
      (HCSat (fun i : Fin k => secR E (num i)) φ (Fin.snoc c x) ↔
        P A E (Fin.snoc z y)) := fun y x hx =>
      h A E _ _ (Fin.lastCases (by simpa using hx) fun i => by simpa using hz i)
    constructor
    · intro h2 y hy hw
      obtain ⟨d, hd⟩ := hw.exists_co
      have h3 : NodeCode y (app d ∅) := ⟨hy, hw, d, hd, rfl⟩
      exact (h1 y ⟨_, h3.isHC⟩ h3).1 (h2 ⟨_, h3.isHC⟩)
    · intro h2 x
      obtain ⟨y, hy⟩ := x.2.exists_nodeCode
      exact (h1 y x hy).2 (h2 y hy.1 hy.2.1)

/-- Finitely many real quantifiers. -/
theorem ur_exFin {n : ℕ} : ∀ {m : ℕ}
    {P : ∀ A : ZModel.{u}, A → (Fin n → A) → (Fin m → A) → Prop},
    (UR fun A E (c : Fin (n + m) → A) => P A E (fun i => c (i.castAdd m)) fun i => c (i.natAdd n)) →
      UR fun A E c => ∃ z : Fin m → A, (∀ i, z i ∈ Rl A) ∧ P A E c z
  | 0, _, h => h.congr fun A E c _ => ⟨fun ⟨z, _, h⟩ => by
      have h1 : z = fun i => c (i.natAdd n) := funext fun i => i.elim0
      exact h1 ▸ h, fun h => ⟨_, fun i => i.elim0, h⟩⟩
  | m + 1, P, h => by
    refine (ur_exFin (m := m) (P := fun A E c z => ∃ y, y ∈ Rl A ∧ P A E c (Fin.snoc z y))
      (.ex (h.congr fun A E c _ => iff_of_eq (congrArg _ (funext fun i =>
        Fin.lastCases (by simp) (fun i => by simp [Fin.init]) i))))).congr fun A E c _ => ?_
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨Fin.init z, fun i => hz _, z (Fin.last m), hz _, by simpa using h⟩
    · rintro ⟨z, hz, y, hy, h⟩
      exact ⟨_, forall_snoc_mem hz hy, h⟩

/-- A finite conjunction of real relations. -/
theorem ur_allFin {n : ℕ} : ∀ {m : ℕ} {P : Fin m → ∀ A : ZModel.{u}, A → (Fin n → A) → Prop},
    (∀ i, UR (P i)) → UR fun A E c => ∀ i, P i A E c
  | 0, _, _ => UR.true.congr fun _ _ _ _ => by simp
  | _ + 1, _, h =>
      ((h 0).and (ur_allFin fun i => h i.succ)).congr fun _ _ _ _ => Fin.forall_fin_succ

/-- **From formulas over `HC` to real formulas.** For every formula `φ` over the hereditarily
countable sets with `k` predicates there is a real formula that is true for a set `E` of reals at
the reals `x` if and only if `φ` holds at `x`, where the predicates are the sections of `E`. -/
theorem exists_real_of_HCSatR (φ : (LP k).BoundedFormula Empty n) : ∃ ψ : RF n,
    ∀ (A : ZModel.{u}) (E : A) (x : Fin n → A), E ⊆ Rl A → (∀ i, x i ∈ Rl A) →
      (HCSatR (fun i : Fin k => secR E (num i)) φ x ↔ ψ.Real E x) := by
  obtain ⟨ψ, hψ⟩ := exists_real_on_codes.{u} φ
  obtain ⟨χ, hχ⟩ : UR fun A E (x : Fin n → A) => ∃ z : Fin n → A, (∀ i, z i ∈ Rl A) ∧
      (∀ i, WFR (z i) ∧ (WFR (z i) → NodeCode (z i) (x i))) ∧ ψ.Real E z :=
    ur_exFin (.and (ur_allFin fun i => .and (.wfr (.var _)) (.nodeCode _ _))
      (UR.rename (P := fun A E z => ψ.Real E z) ⟨ψ, fun _ _ _ _ => Iff.rfl⟩ _))
  refine ⟨χ, fun A E x _ hx => Iff.trans ?_ (hχ A E x hx)⟩
  constructor
  · rintro ⟨c, hc, h⟩
    choose z hz using fun i => (c i).2.exists_nodeCode
    exact ⟨z, fun i => (hz i).1, fun i => ⟨(hz i).2.1, fun _ => hc i ▸ hz i⟩, (hψ A E z c hz).1 h⟩
  · rintro ⟨z, -, hz, h⟩
    have h1 := fun i => (hz i).2 (hz i).1
    exact ⟨fun i => ⟨x i, (h1 i).isHC⟩, fun _ => rfl, (hψ A E z _ h1).2 h⟩

/-- **From real formulas to formulas over `HC`.** For every real formula `ψ` there is a formula over
the hereditarily countable sets with one predicate that holds at reals `x`, for a set `E` of reals
as the predicate, if and only if `ψ` is true for `E` at `x`. -/
theorem exists_HCSatR_of_real (ψ : RF n) : ∃ φ : (LP 1).BoundedFormula Empty n,
    ∀ (A : ZModel.{u}) (E : A) (x : Fin n → A), E ⊆ Rl A → (∀ i, x i ∈ Rl A) →
      (HCSatR ![E] φ x ↔ ψ.Real E x) :=
  let ⟨φ, h⟩ := HP.exists_real.{u} (0 : Fin 1) ψ
  ⟨φ, fun A E x _ hx => h A ![E] x hx⟩

end DerivedModel
