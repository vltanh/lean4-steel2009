module

public import DerivedModel.Section5.Shoenfield
public import DerivedModel.Section5.TreeProductionHulls

/-!
# `Σ₁` relations of reals are `Σ¹₂`

A relation `P(x)` of a real `x` that is `Σ₁` in the language of set theory is a `Σ¹₂` relation:
`P(x)` holds if and only if there is a real that codes a well-founded model, with the transitive
collapse `H`, such that `x ∈ H` and `H ⊨ P(x)`. This file gives the relation in the normal form
`∃ y ∀ z ∃ n (x ↾ n, y ↾ n, z ↾ n) ∉ R` of `sig12`, with one definition of the set `R` of triples of
finite sequences in all models of set theory.

* `S1.map`, `D1.map_iff`, `S1T.map`: end embeddings preserve `Σ₁` relations, are absolute for `Δ₁`
  relations, and commute with `Σ₁` functions.
* `DgCl F c₀ X P N`: the clauses of a diagram. The names of the elements of a set `H` are the
  elements of `F = V_ω`, and the atoms of the diagram say which names stand for elements of others,
  which names are equal, and which assignments satisfy which formulas. The clauses are Tarski's
  clauses, extensionality, and the names of the elements of `V_ω` and of the real `x`.
* `exists_of_diagram`: a diagram without descending sequences describes a transitive set, by
  Mostowski's collapse. `exists_diagram`: each countable transitive set has a diagram.
* `dgR F i c₀`: the set `R`. A sequence `z` lists an instance of the clauses and a candidate for a
  descending sequence. Each clause is a statement `∃ b` about finitely many digits of `x` and `y`,
  so a finite part of `(x, y, z)` contains the evidence (`Ctn`).
* `S1.exists_sig12`: `P` is the `Σ¹₂` relation of the set `dgR V_ω i c₀`, for the code `c₀` of a
  formula.
* `S1.exists_shoenfieldTree`: for an uncountable cardinal `κ` there is a tree on `ω × (ω × κ)` that
  projects to `{x : P(x)}` in `V` and in all generic extensions by posets of size less than `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

section Maps

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {n : ℕ}

/-- `Σ₁` relations are preserved by end embeddings. -/
theorem _root_.SetModel.S1.map {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P) (e : EndEmb W U)
    (c : Fin n → W) (h1 : P ⟨W⟩ c) : P ⟨U⟩ fun i => e (c i) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact (h ⟨U⟩ _).2 (e.realize_sigma1 hφ c ((h ⟨W⟩ c).1 h1))

/-- `Δ₁` relations are absolute for end embeddings. -/
theorem _root_.SetModel.D1.map_iff {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D1 P)
    (e : EndEmb W U) (c : Fin n → W) : (P ⟨U⟩ fun i => e (c i)) ↔ P ⟨W⟩ c :=
  ⟨fun h1 => by_contra fun h2 => h.neg.map e c h2 h1, h.pos.map e c⟩

/-- `Σ₁` functions commute with end embeddings. -/
theorem _root_.SetModel.S1T.map {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (h : S1T f) (e : EndEmb W U)
    (c : Fin n → W) : e (f ⟨W⟩ c) = f ⟨U⟩ fun i => e (c i) := by
  have h1 := S1.map h e (Fin.snoc (α := fun _ => W) c (f ⟨W⟩ c)) (by simp [Fin.init_def])
  simpa [Fin.init_def] using h1

end Maps

/-! ### Diagrams -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The atom "`d` is an element of `d'`" of a diagram. -/
noncomputable def atE (d d' : V) : V := opair ∅ (opair d d')

/-- The atom "`d` is equal to `d'`" of a diagram. -/
noncomputable def atQ (d d' : V) : V := opair (succ ∅) (opair d d')

/-- The atom "the assignment `v` satisfies the formula `c`" of a diagram. -/
noncomputable def atT (c v : V) : V := opair (succ (succ ∅)) (opair c v)

/-- The name of the hereditarily finite set `a`. -/
noncomputable def nmF (a : V) : V := opair ∅ a

/-- The name of the real. -/
noncomputable def nmX : V := opair (succ ∅) ∅

/-- The clauses of a diagram of a transitive set, with the set `𝔽` of names, that contains a real
`x` and satisfies the formula `c₀` at `x`. The predicate `X` stands for the elements of `x`, and `P`
and `N` stand for the atoms of the diagram and for the other atoms. -/
def DgCl (F c₀ : V) (X P N : V → Prop) (a b d : V) : Prop :=
  (d ∈ FinSeq F → N (atT ∅ d)) ∧
  (d ∈ FinSeq F → a ∈ dom d → b ∈ dom d →
    (P (atT (opair ∅ (opair a b)) d) ∧ P (atQ (app d a) (app d b))) ∨
      (N (atT (opair ∅ (opair a b)) d) ∧ N (atQ (app d a) (app d b)))) ∧
  (d ∈ FinSeq F → a ∈ dom d → b ∈ dom d →
    (P (atT (opair (succ ∅) (opair a b)) d) ∧ P (atE (app d a) (app d b))) ∨
      (N (atT (opair (succ ∅) (opair a b)) d) ∧ N (atE (app d a) (app d b)))) ∧
  (d ∈ FinSeq F → (P (atT (opair (succ (succ ∅)) (opair a b)) d) ∧ (N (atT a d) ∨ P (atT b d))) ∨
    (N (atT (opair (succ (succ ∅)) (opair a b)) d) ∧ P (atT a d) ∧ N (atT b d))) ∧
  (d ∈ FinSeq F → N (atT (opair (succ (succ (succ ∅))) a) d) ∨ P (atT a (snoc d b))) ∧
  (d ∈ FinSeq F → P (atT (opair (succ (succ (succ ∅))) a) d) ∨ ∃ e, e ∈ F ∧ N (atT a (snoc d e))) ∧
  (N (atQ a b) ∨ (P (atE d a) ∧ P (atE d b)) ∨ (N (atE d a) ∧ N (atE d b))) ∧
  (P (atQ a b) ∨ ∃ e, e ∈ F ∧ ((P (atE e a) ∧ N (atE e b)) ∨ (N (atE e a) ∧ P (atE e b)))) ∧
  (N (atQ a b) ∨ N (atE a d) ∨ P (atE b d)) ∧
  (b ∈ a → P (atE (nmF b) (nmF a))) ∧
  (N (atE d (nmF a)) ∨ ∃ e, e ∈ F ∧ e ∈ a ∧ P (atQ d (nmF e))) ∧
  (a ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ X (opair a m) ∧ P (atE (nmF (opair a m)) nmX)) ∧
  (N (atE a nmX) ∨ ∃ e, e ∈ F ∧ X e ∧ P (atQ a (nmF e))) ∧
  P (atT c₀ (snoc ∅ nmX))

/-- The finite sequence `t` of numbers says that `a` is an atom of the diagram. -/
def LitP (F i t a : V) : Prop := a ∈ F ∧ opair (app i a) ∅ ∈ t

/-- The finite sequence `t` of numbers says that `a` is not an atom of the diagram. -/
def LitN (F i t a : V) : Prop :=
  a ∈ F → ∃ m, m ∈ (omega : V) ∧ m ≠ ∅ ∧ opair (app i a) m ∈ t

/-- The matrix of the `Σ¹₂` definition: `s` and `t` are initial segments of the real `x` and of the
code of the diagram, and `u` is an initial segment of a sequence of quadruples. They contain the
evidence for the clause of the first quadruple, and that the last components do not descend. -/
def DgM (F i c₀ s t u : V) : Prop := ∃ z, z ∈ F ∧ opair ∅ z ∈ u ∧
  DgCl F c₀ (· ∈ s) (LitP F i t) (LitN F i t) (pfst (pfst z)) (pfst (psnd z)) (psnd (psnd z)) ∧
  ∃ n, n ∈ (omega : V) ∧ ∃ w, w ∈ F ∧ ∃ w', w' ∈ F ∧ opair n w ∈ u ∧ opair (succ n) w' ∈ u ∧
    LitN F i t (atE (psnd (pfst w')) (psnd (pfst w)))

/-- The set of the triples of finite sequences without such evidence. -/
noncomputable def dgR (F i c₀ : V) : V :=
  sep (prod (FinSeq omega) (prod (FinSeq omega) (FinSeq F))) fun p =>
    ¬ DgM F i c₀ (pfst p) (pfst (psnd p)) (psnd (psnd p))

@[defn] protected theorem _root_.SetModel.DT.atE {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => atE (f c) (g c) := by unfold DerivedModel.atE; prove_def

@[defn] protected theorem _root_.SetModel.DT.atQ {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => atQ (f c) (g c) := by unfold DerivedModel.atQ; prove_def

@[defn] protected theorem _root_.SetModel.DT.atT {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => atT (f c) (g c) := by unfold DerivedModel.atT; prove_def

@[defn] protected theorem _root_.SetModel.DT.nmF {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => nmF (f c) := by unfold DerivedModel.nmF; prove_def

end Defs

section Calculus

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem D1.litP (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) :
    D1 fun A c => LitP (f A c) (g A c) (h A c) (k A c) := by
  unfold LitP; prove_s1

theorem D1.litN (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) :
    D1 fun A c => LitN (f A c) (g A c) (h A c) (k A c) := by
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init
  have hk1 := hk.comp_init
  unfold LitN; prove_s1

theorem S1T.atE (hf : S1T f) (hg : S1T g) : S1T fun A c => atE (f A c) (g A c) := by
  unfold DerivedModel.atE; prove_s1

theorem S1T.atQ (hf : S1T f) (hg : S1T g) : S1T fun A c => atQ (f A c) (g A c) := by
  unfold DerivedModel.atQ; prove_s1

theorem S1T.atT (hf : S1T f) (hg : S1T g) : S1T fun A c => atT (f A c) (g A c) := by
  unfold DerivedModel.atT; prove_s1

theorem S1T.nmF (hf : S1T f) : S1T fun A c => nmF (f A c) := by
  unfold DerivedModel.nmF; prove_s1

theorem S1T.nmX : S1T fun A (_ : Fin n → A) => (nmX : A) := by
  unfold DerivedModel.nmX; prove_s1

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.litP ?_ ?_ ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.litN ?_ ?_ ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.atE ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.atQ ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.atT ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.nmF ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible exact S1T.nmX)

theorem D1.dgM : D1 fun (A : ZModel.{u}) (c : Fin 6 → A) =>
    DgM (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  unfold DgM DgCl; prove_s1

theorem S1T.dgR : S1T fun (A : ZModel.{u}) (c : Fin 3 → A) => dgR (c 0) (c 1) (c 2) := by
  unfold DerivedModel.dgR
  refine .sep (by prove_s1) (.not ?_)
  exact D1.comp (P := fun A (c : Fin 6 → A) => DgM (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)) D1.dgM
    (θ := ![fun _ c => c 0, fun _ c => c 1, fun _ c => c 2, fun _ c => SetModel.pfst (c 3),
      fun _ c => SetModel.pfst (SetModel.psnd (c 3)), fun _ c => SetModel.psnd (SetModel.psnd (c 3))])
      fun i => by
        fin_cases i
        exacts [.var 0, .var 1, .var 2, S1T.pfst (.var 3), S1T.pfst (S1T.psnd (.var 3)),
          S1T.psnd (S1T.psnd (.var 3))]

end Calculus

/-! ### The set that a diagram describes -/

section Sound

variable {V : Type u} [L.Structure V] [IsZF V]

theorem codeT_mem_num {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : (codeT t : V) ∈ (num n : V) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact num_mem_num i.isLt
  | func f _ => exact f.elim

theorem num_mem_HF (k : ℕ) : (num k : V) ∈ Vs (omega : V) := ord_mem_Vs isLim_omega (num_mem_omega k)

theorem opair_mem_HF {a b : V} (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) :
    opair a b ∈ Vs (omega : V) := opair_mem_Vs isLim_omega ha hb

theorem codeT_mem_HF {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : (codeT t : V) ∈ Vs (omega : V) :=
  isTrans_Vs isOrd_omega _ (num_mem_HF n) _ (codeT_mem_num t)

theorem atE_mem {a b : V} (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) :
    atE a b ∈ Vs (omega : V) := opair_mem_HF (num_mem_HF 0) (opair_mem_HF ha hb)

theorem atQ_mem {a b : V} (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) :
    atQ a b ∈ Vs (omega : V) := opair_mem_HF (num_mem_HF 1) (opair_mem_HF ha hb)

theorem atT_mem {a b : V} (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V)) :
    atT a b ∈ Vs (omega : V) := opair_mem_HF (num_mem_HF 2) (opair_mem_HF ha hb)

theorem nmF_mem {a : V} (ha : a ∈ Vs (omega : V)) : nmF a ∈ Vs (omega : V) :=
  opair_mem_HF (num_mem_HF 0) ha

theorem nmX_mem : (nmX : V) ∈ Vs (omega : V) := opair_mem_HF (num_mem_HF 1) (num_mem_HF 0)

/-- A real is a set of hereditarily finite sets. -/
theorem mem_HF_of_mem_real {x e : V} (hx : IsFunc x omega omega) (he : e ∈ x) : e ∈ Vs (omega : V) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hx.1 e he)
  exact opair_mem_HF (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)

/-- **A well-founded diagram describes a transitive set.** -/
theorem exists_of_diagram {A x : V} {φ : L.BoundedFormula Empty 1} (hx : IsFunc x omega omega)
    (h : ∀ a b d, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → d ∈ Vs (omega : V) →
      DgCl (Vs omega) (code φ) (· ∈ x) (· ∈ A) (· ∉ A) a b d)
    (hwf : ∀ B, B ⊆ Vs (omega : V) → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → atE y x ∉ A) :
    ∃ H, IsTrans H ∧ x ∈ H ∧ RIn H φ ![x] := by
  have h0 : (∅ : V) ∈ Vs (omega : V) := num_mem_HF 0
  have hFS : ∀ {s : V}, s ∈ FinSeq (Vs (omega : V)) → s ∈ Vs (omega : V) := FinSeq_subset_Vs_omega
  -- the equality of the diagram
  have q1 : ∀ {a b d}, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → d ∈ Vs (omega : V) → atQ a b ∈ A →
      (atE d a ∈ A ↔ atE d b ∈ A) := fun {a b d} ha hb hd h1 => by
    have h2 := (h a b d ha hb hd).2.2.2.2.2.2.1
    tauto
  have q2 : ∀ {a b}, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) →
      (∀ d, d ∈ Vs (omega : V) → (atE d a ∈ A ↔ atE d b ∈ A)) → atQ a b ∈ A := fun {a b} ha hb h1 => by
    rcases (h a b ∅ ha hb h0).2.2.2.2.2.2.2.1 with h2 | ⟨e, he, h2⟩
    · exact h2
    · have := h1 e he; tauto
  have q3 : ∀ {a b d}, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → d ∈ Vs (omega : V) → atQ a b ∈ A →
      atE a d ∈ A → atE b d ∈ A := fun {a b d} ha hb hd h1 h2 => by
    have h3 := (h a b d ha hb hd).2.2.2.2.2.2.2.2.1
    tauto
  -- the collapse
  obtain ⟨c, hc⟩ := exists_collapse (S := Vs (omega : V)) (R := fun y x => atE y x ∈ A)
    (by prove_def) hwf
  have b1 : ∀ {a b}, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → (atQ a b ∈ A ↔ app c a = app c b) := by
    intro a b ha hb
    constructor
    · intro h1
      refine SetModel.ext fun z => ?_
      rw [hc a ha, hc b hb]
      exact exists_congr fun y => and_congr_right fun hy => and_congr_left fun _ => q1 ha hb hy h1
    · intro h1
      by_contra h2
      let B := sep (Vs (omega : V)) fun a => ∃ b, b ∈ Vs (omega : V) ∧ app c a = app c b ∧ atQ a b ∉ A
      have hB : ∀ z, z ∈ B ↔ z ∈ Vs (omega : V) ∧ ∃ b, b ∈ Vs (omega : V) ∧ app c z = app c b ∧
        atQ z b ∉ A := fun z => mem_sep
      obtain ⟨m, hm, hmin⟩ := hwf B (fun z hz => ((hB z).1 hz).1) ⟨a, (hB a).2 ⟨ha, b, hb, h1, h2⟩⟩
      obtain ⟨hmF, m', hm', h3, h4⟩ := (hB m).1 hm
      have h5 : ∀ {d e}, d ∈ Vs (omega : V) → e ∈ Vs (omega : V) → atE d m ∈ A → app c d = app c e →
          atQ d e ∈ A := fun {d e} hd he h6 h7 => by_contra fun h8 =>
        hmin d ((hB d).2 ⟨hd, e, he, h7, h8⟩) h6
      refine h4 (q2 hmF hm' fun d hd => ⟨fun h6 => ?_, fun h6 => ?_⟩)
      · have h7 : app c d ∈ app c m' := h3 ▸ (hc m hmF _).2 ⟨d, hd, h6, rfl⟩
        obtain ⟨e, he, h8, h9⟩ := (hc m' hm' _).1 h7
        have h10 := h5 hd he h6 h9
        exact q3 he hd hm' (q2 he hd fun z hz => (q1 hd he hz h10).symm) h8
      · have h7 : app c d ∈ app c m := h3 ▸ (hc m' hm' _).2 ⟨d, hd, h6, rfl⟩
        obtain ⟨e, he, h8, h9⟩ := (hc m hmF _).1 h7
        exact q3 he hd hmF (h5 he hd h8 h9.symm) h8
  have b2 : ∀ {a b}, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → (atE a b ∈ A ↔ app c a ∈ app c b) := by
    intro a b ha hb
    rw [hc b hb]
    constructor
    · exact fun h1 => ⟨a, ha, h1, rfl⟩
    · rintro ⟨e, he, h1, h2⟩
      exact q3 he ha hb ((b1 he ha).2 h2.symm) h1
  -- the names
  have b3 : ∀ a, a ∈ Vs (omega : V) → app c (nmF a) = a := by
    intro a
    refine mem_induction (P := fun a => a ∈ Vs (omega : V) → app c (nmF a) = a) (by prove_def)
      (fun a ih ha => ?_) a
    have hat := isTrans_Vs isOrd_omega _ ha
    refine SetModel.ext fun z => ?_
    rw [hc _ (nmF_mem ha)]
    constructor
    · rintro ⟨d, hd, h1, rfl⟩
      rcases (h a ∅ d ha h0 hd).2.2.2.2.2.2.2.2.2.2.1 with h2 | ⟨e, he, hea, h2⟩
      · exact (h2 h1).elim
      · rw [(b1 hd (nmF_mem he)).1 h2, ih e hea he]; exact hea
    · intro hz
      have hzF := hat z hz
      exact ⟨nmF z, nmF_mem hzF, (h a z ∅ ha hzF h0).2.2.2.2.2.2.2.2.2.1 hz, (ih z hz hzF).symm⟩
  have b4 : app c nmX = x := by
    refine SetModel.ext fun z => ?_
    rw [hc _ nmX_mem]
    constructor
    · rintro ⟨d, hd, h1, rfl⟩
      rcases (h d ∅ ∅ hd h0 h0).2.2.2.2.2.2.2.2.2.2.2.2.1 with h2 | ⟨e, he, hea, h2⟩
      · exact (h2 h1).elim
      · rw [(b1 hd (nmF_mem he)).1 h2, b3 e he]; exact hea
    · intro hz
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hx.1 z hz)
      have haF := ord_mem_Vs isLim_omega ha
      obtain ⟨m, hm, h1, h2⟩ := (h a ∅ ∅ haF h0 h0).2.2.2.2.2.2.2.2.2.2.2.1 ha
      obtain rfl : b = m := ((hx.opair_mem_iff ha).1 hz).trans ((hx.opair_mem_iff ha).1 h1).symm
      have h3 := mem_HF_of_mem_real hx h1
      exact ⟨_, nmF_mem h3, h2, (b3 _ h3).symm⟩
  let H := repl (Vs (omega : V)) (app c)
  have hH : ∀ z, z ∈ H ↔ ∃ a, a ∈ Vs (omega : V) ∧ z = app c a := fun z => mem_repl
  -- the truth
  have key : ∀ {n : ℕ} (ψ : L.BoundedFormula Empty n) (v : Fin n → V), (∀ i, v i ∈ Vs (omega : V)) →
      (atT (code ψ) (sq v) ∈ A ↔ RIn H ψ fun i => app c (v i)) := by
    intro n ψ
    have hdom : ∀ {n : ℕ} {v : Fin n → V}, (∀ i, v i ∈ Vs (omega : V)) → dom (sq v) = num n :=
      fun hv => (isFunc_sq hv).dom_eq
    have htv : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (v : Fin n → V),
        app c (tv t v) = tv t fun i => app c (v i) := fun t v => by
      cases t with
      | var x =>
        cases x with
        | inl e => exact e.elim
        | inr i => rfl
      | func f _ => exact f.elim
    have htm : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) {v : Fin n → V}, (∀ i, v i ∈ Vs (omega : V)) →
        tv t v ∈ Vs (omega : V) := fun t v hv => by
      cases t with
      | var x =>
        cases x with
        | inl e => exact e.elim
        | inr i => exact hv i
      | func f _ => exact f.elim
    induction ψ with
    | falsum =>
      intro v hv
      exact iff_of_false ((h ∅ ∅ _ h0 h0 (hFS (sq_mem_FinSeq hv))).1 (sq_mem_FinSeq hv)) id
    | equal s t =>
      intro v hv
      have h1 := (h (codeT s) (codeT t) _ (codeT_mem_HF s) (codeT_mem_HF t)
        (hFS (sq_mem_FinSeq hv))).2.1 (sq_mem_FinSeq hv) (by rw [hdom hv]; exact codeT_mem_num s)
          (by rw [hdom hv]; exact codeT_mem_num t)
      rw [app_sq_codeT hv, app_sq_codeT hv] at h1
      have h2 := b1 (htm s hv) (htm t hv)
      rw [htv, htv] at h2
      change _ ↔ tv s _ = tv t _
      rw [← h2]
      change atT (opair ∅ (opair (codeT s) (codeT t))) _ ∈ A ↔ _
      tauto
    | rel r ts =>
      intro v hv
      cases r
      have h1 := (h (codeT (ts 0)) (codeT (ts 1)) _ (codeT_mem_HF _) (codeT_mem_HF _)
        (hFS (sq_mem_FinSeq hv))).2.2.1 (sq_mem_FinSeq hv) (by rw [hdom hv]; exact codeT_mem_num _)
          (by rw [hdom hv]; exact codeT_mem_num _)
      rw [app_sq_codeT hv, app_sq_codeT hv] at h1
      have h2 := b2 (htm (ts 0) hv) (htm (ts 1) hv)
      rw [htv, htv] at h2
      change _ ↔ tv (ts 0) _ ∈ tv (ts 1) _
      rw [← h2]
      change atT (opair (succ ∅) (opair (codeT (ts 0)) (codeT (ts 1)))) _ ∈ A ↔ _
      tauto
    | imp ψ χ ih₁ ih₂ =>
      intro v hv
      have h1 := (h (code ψ) (code χ) _ (code_mem_Vs ψ) (code_mem_Vs χ)
        (hFS (sq_mem_FinSeq hv))).2.2.2.1 (sq_mem_FinSeq hv)
      have h2 := ih₁ v hv
      have h3 := ih₂ v hv
      change _ ↔ (RIn H ψ _ → RIn H χ _)
      rw [← h2, ← h3]
      change atT (opair (succ (succ ∅)) (opair (code ψ) (code χ))) _ ∈ A ↔ _
      tauto
    | all ψ ih =>
      intro v hv
      have hs := sq_mem_FinSeq hv
      have h1 := fun b hb => (h (code ψ) b _ (code_mem_Vs ψ) hb (hFS hs)).2.2.2.2.1 hs
      have h2 := (h (code ψ) ∅ _ (code_mem_Vs ψ) h0 (hFS hs)).2.2.2.2.2.1 hs
      have h3 : ∀ e, e ∈ Vs (omega : V) → (atT (code ψ) (snoc (sq v) e) ∈ A ↔
          RIn H ψ (Fin.snoc (fun i => app c (v i)) (app c e))) := fun e he => by
        have h4 := ih (Fin.snoc v e) fun i => by
          refine Fin.lastCases (by simpa using he) (fun i => by simpa using hv i) i
        have h5 : sq (Fin.snoc v e : Fin _ → V) = snoc (sq v) e := by simp [SetModel.sq]
        rw [h5] at h4
        rw [h4]
        refine iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases (by simp) (fun i => by simp) i
      change _ ↔ ∀ x, x ∈ H → RIn H ψ _
      change atT (opair (succ (succ (succ ∅))) (code ψ)) _ ∈ A ↔ _
      constructor
      · intro h4 x hx
        obtain ⟨e, he, rfl⟩ := (hH x).1 hx
        exact (h3 e he).1 ((h1 e he).resolve_left fun h5 => h5 h4)
      · intro h4
        rcases h2 with h5 | ⟨e, he, h5⟩
        · exact h5
        · exact (h5 ((h3 e he).2 (h4 _ ((hH _).2 ⟨e, he, rfl⟩)))).elim
  refine ⟨H, fun z hz w hw => ?_, (hH x).2 ⟨_, nmX_mem, b4.symm⟩, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (hH z).1 hz
    obtain ⟨e, he, -, rfl⟩ := (hc a ha w).1 hw
    exact (hH _).2 ⟨e, he, rfl⟩
  · have h1 := (h ∅ ∅ ∅ h0 h0 h0).2.2.2.2.2.2.2.2.2.2.2.2.2
    have h2 := (key φ ![nmX] fun i => by fin_cases i; exact nmX_mem).1
      (by simpa [SetModel.sq] using h1)
    refine cast (congrArg _ (funext fun i => ?_)) h2
    fin_cases i; exact b4

end Sound

section Complete

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **A countable transitive set has a diagram.** -/
theorem exists_diagram {H x : V} {φ : L.BoundedFormula Empty 1} (hx : IsFunc x omega omega)
    (hHω : H ≼ᶜ omega) (hF : Vs omega ⊆ H) (hxH : x ∈ H) (hH : IsTrans H) (h : RIn H φ ![x]) :
    ∃ A b : V, A ⊆ Vs omega ∧ (∀ a b d, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → d ∈ Vs (omega : V) →
      DgCl (Vs omega) (code φ) (· ∈ x) (· ∈ A) (· ∉ A) a b d) ∧
        ∀ d e, d ∈ Vs (omega : V) → e ∈ Vs (omega : V) → atE d e ∈ A → app b d ∈ app b e := by
  have h0 : (∅ : V) ∈ Vs (omega : V) := num_mem_HF 0
  have hFS : ∀ {s : V}, s ∈ FinSeq (Vs (omega : V)) → s ∈ Vs (omega : V) := FinSeq_subset_Vs_omega
  have hop : ∀ {a b : V}, opair a b ∈ Vs (omega : V) → a ∈ Vs (omega : V) ∧ b ∈ Vs (omega : V) :=
    fun h => (isTrans_Vs isOrd_omega).of_opair_mem h
  have s1 : ∀ z : V, succ z ≠ ∅ := succ_ne_empty
  -- the map from the names to the set
  obtain ⟨f, -, hf, hf'⟩ := exists_enum_omega (∅ : V) hHω
  have hf : ∀ m, m ∈ (omega : V) → app f m ∈ H := fun m hm =>
    (hf m hm).elim id fun h => h ▸ hF _ h0
  let r : V := nmX
  obtain ⟨b, -, hb⟩ := exists_fn (R := fun p q => q ∈ H ∧ (∀ a, p = nmF a → q = a) ∧
      (p = r → q = x) ∧ ∀ m, m ∈ (omega : V) → p = opair (succ (succ ∅)) m → q = app f m)
      (Vs (omega : V)) fun p hp => by
    by_cases h1 : ∃ a, p = nmF a
    · obtain ⟨a, rfl⟩ := h1
      refine ⟨a, hF _ (hop hp).2, fun a' h => (opair_inj.1 h).2, fun h => ?_, fun m _ h => ?_⟩
      · exact (s1 _ (opair_inj.1 h).1.symm).elim
      · exact (s1 _ (opair_inj.1 h).1.symm).elim
    by_cases h2 : p = r
    · refine ⟨x, hxH, fun a h => (h1 ⟨a, h⟩).elim, fun _ => rfl, fun m _ h => ?_⟩
      exact (s1 _ (succ_inj (opair_inj.1 (h2.symm.trans h)).1).symm).elim
    by_cases h3 : ∃ m, m ∈ (omega : V) ∧ p = opair (succ (succ ∅)) m
    · obtain ⟨m, hm, rfl⟩ := h3
      exact ⟨app f m, hf m hm, fun a h => (h1 ⟨a, h⟩).elim, fun h => (h2 h).elim,
        fun m' _ h => by rw [(opair_inj.1 h).2]⟩
    · exact ⟨∅, hF _ h0, fun a h => (h1 ⟨a, h⟩).elim, fun h => (h2 h).elim,
        fun m hm h => (h3 ⟨m, hm, h⟩).elim⟩
  have bH : ∀ {p}, p ∈ Vs (omega : V) → app b p ∈ H := fun hp => (hb _ hp).1
  have bF : ∀ {a}, a ∈ Vs (omega : V) → app b (nmF a) = a := fun ha => (hb _ (nmF_mem ha)).2.1 _ rfl
  have bR : app b nmX = x := (hb _ nmX_mem).2.2.1 rfl
  have bS : ∀ {z}, z ∈ H → ∃ p, p ∈ Vs (omega : V) ∧ app b p = z := fun {z} hz => by
    obtain ⟨m, hm, rfl⟩ := hf' z hz
    have h1 := opair_mem_HF (num_mem_HF (V := V) 2) (ord_mem_Vs isLim_omega hm)
    exact ⟨_, h1, (hb _ h1).2.2.2 m hm rfl⟩
  -- the assignments
  let bs : V → V := fun v => lam (dom v) fun k => app b (app v k)
  have bs1 : ∀ {v n}, IsFunc v n (Vs (omega : V)) → IsFunc (bs v) n H := fun {v n} hv => by
    have h1 : IsFunc (lam (dom v) fun k => app b (app v k)) (dom v) H :=
      (isFn_lam _).isFunc fun k hk => by
        rw [app_lam hk]; exact bH (hv.app_mem (hv.dom_eq ▸ hk))
    rw [hv.dom_eq] at h1
    exact show IsFunc (lam (dom v) _) n H by rw [hv.dom_eq]; exact h1
  have bs2 : ∀ {v}, v ∈ FinSeq (Vs (omega : V)) → bs v ∈ FinSeq H := fun hv => by
    obtain ⟨n, hn, hv⟩ := mem_FinSeq.1 hv
    exact mem_FinSeq.2 ⟨n, hn, bs1 hv⟩
  have bs3 : ∀ {v k}, k ∈ dom v → app (bs v) k = app b (app v k) := fun hk => app_lam hk
  have bs4 : ∀ {v e}, v ∈ FinSeq (Vs (omega : V)) → e ∈ Vs (omega : V) →
      bs (snoc v e) = snoc (bs v) (app b e) := fun {v e} hv he => by
    obtain ⟨n, hn, hv⟩ := mem_FinSeq.1 hv
    have h1 := bs1 (isFunc_snoc hv he)
    have h2 := isFunc_snoc (bs1 hv) (bH he)
    refine h1.ext h2 fun k hk => ?_
    have h3 : k ∈ dom (snoc v e) := (isFunc_snoc hv he).dom_eq.symm ▸ hk
    rw [bs3 h3]
    rcases mem_succ.1 hk with hk | rfl
    · rw [app_snoc_of_mem hv he hk, app_snoc_of_mem (bs1 hv) (bH he) hk, bs3 (hv.dom_eq.symm ▸ hk)]
    · rw [app_snoc_last hv he, app_snoc_last (bs1 hv) (bH he)]
  let A := sep (Vs (omega : V)) fun p => (∃ d e, p = atE d e ∧ app b d ∈ app b e) ∨
    (∃ d e, p = atQ d e ∧ app b d = app b e) ∨
      ∃ c v, p = atT c v ∧ v ∈ FinSeq (Vs (omega : V)) ∧ bs v ∈ Sat H c
  have hA : ∀ p, p ∈ A ↔ p ∈ Vs (omega : V) ∧ ((∃ d e, p = atE d e ∧ app b d ∈ app b e) ∨
    (∃ d e, p = atQ d e ∧ app b d = app b e) ∨
      ∃ c v, p = atT c v ∧ v ∈ FinSeq (Vs (omega : V)) ∧ bs v ∈ Sat H c) := fun p => mem_sep
  have hE : ∀ {d e}, d ∈ Vs (omega : V) → e ∈ Vs (omega : V) → (atE d e ∈ A ↔ app b d ∈ app b e) := by
    intro d e hd he
    rw [hA, and_iff_right (atE_mem hd he)]
    constructor
    · rintro (⟨d', e', h1, h2⟩ | ⟨d', e', h1, h2⟩ | ⟨c, v, h1, h2⟩)
      · obtain ⟨rfl, rfl⟩ := opair_inj.1 (opair_inj.1 h1).2; exact h2
      · exact (s1 _ (opair_inj.1 h1).1.symm).elim
      · exact (s1 _ (opair_inj.1 h1).1.symm).elim
    · exact fun h1 => .inl ⟨d, e, rfl, h1⟩
  have hQ : ∀ {d e}, d ∈ Vs (omega : V) → e ∈ Vs (omega : V) → (atQ d e ∈ A ↔ app b d = app b e) := by
    intro d e hd he
    rw [hA, and_iff_right (atQ_mem hd he)]
    constructor
    · rintro (⟨d', e', h1, h2⟩ | ⟨d', e', h1, h2⟩ | ⟨c, v, h1, h2⟩)
      · exact (s1 _ (opair_inj.1 h1).1).elim
      · obtain ⟨rfl, rfl⟩ := opair_inj.1 (opair_inj.1 h1).2; exact h2
      · exact (s1 _ (succ_inj (opair_inj.1 h1).1).symm).elim
    · exact fun h1 => .inr (.inl ⟨d, e, rfl, h1⟩)
  have hT : ∀ {c v}, c ∈ Vs (omega : V) → v ∈ FinSeq (Vs (omega : V)) →
      (atT c v ∈ A ↔ bs v ∈ Sat H c) := by
    intro c v hc hv
    rw [hA, and_iff_right (atT_mem hc (hFS hv))]
    constructor
    · rintro (⟨d', e', h1, h2⟩ | ⟨d', e', h1, h2⟩ | ⟨c, v, h1, -, h2⟩)
      · exact (s1 _ (opair_inj.1 h1).1).elim
      · exact (s1 _ (succ_inj (opair_inj.1 h1).1)).elim
      · obtain ⟨rfl, rfl⟩ := opair_inj.1 (opair_inj.1 h1).2; exact h2
    · exact fun h1 => .inr (.inr ⟨c, v, rfl, hv, h1⟩)
  have hap : ∀ {v k}, v ∈ FinSeq (Vs (omega : V)) → k ∈ dom v → app v k ∈ Vs (omega : V) :=
      fun {v k} hv hk => by
    obtain ⟨n, hn, hv⟩ := mem_FinSeq.1 hv
    exact hv.app_mem (hv.dom_eq ▸ hk)
  have hc0 : ∀ {c : V}, c ∈ Vs (omega : V) → opair ∅ c ∈ Vs (omega : V) := fun h => opair_mem_HF h0 h
  have hc1 : ∀ {c : V}, c ∈ Vs (omega : V) → opair (succ ∅) c ∈ Vs (omega : V) := fun h =>
    opair_mem_HF (num_mem_HF 1) h
  have hc2 : ∀ {c : V}, c ∈ Vs (omega : V) → opair (succ (succ ∅)) c ∈ Vs (omega : V) := fun h =>
    opair_mem_HF (num_mem_HF 2) h
  have hc3 : ∀ {c : V}, c ∈ Vs (omega : V) → opair (succ (succ (succ ∅))) c ∈ Vs (omega : V) := fun h =>
    opair_mem_HF (num_mem_HF 3) h
  refine ⟨A, b, fun p hp => ((hA p).1 hp).1, fun a b' d ha hb' hd => ?_, fun d e hd he => (hE hd he).1⟩
  unfold DgCl
  beta_reduce
  refine ⟨fun hs => ?_, fun hs h1 h2 => ?_, fun hs h1 h2 => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_,
    ?_, ?_, ?_, fun h1 => ?_, ?_, fun h1 => ?_, ?_, ?_⟩
  · rw [hT h0 hs]; exact not_mem_Sat_empty (bs2 hs)
  · rw [hT (hc0 (opair_mem_HF ha hb')) hs, hQ (hap hs h1) (hap hs h2)]
    have h3 := mem_Sat_eq (bs2 hs) (i := a) (j := b')
    rw [bs3 h1, bs3 h2] at h3
    change (_ ∈ Sat H (opair ∅ _) ∧ _) ∨ (_ ∉ Sat H (opair ∅ _) ∧ _)
    rw [h3]; tauto
  · rw [hT (hc1 (opair_mem_HF ha hb')) hs, hE (hap hs h1) (hap hs h2)]
    have h3 := mem_Sat_mem (bs2 hs) (i := a) (j := b')
    rw [bs3 h1, bs3 h2] at h3
    change (_ ∈ Sat H (opair (succ ∅) _) ∧ _) ∨ (_ ∉ Sat H (opair (succ ∅) _) ∧ _)
    rw [h3]; tauto
  · rw [hT (hc2 (opair_mem_HF ha hb')) hs, hT ha hs, hT hb' hs]
    have h3 := mem_Sat_imp (bs2 hs) (a := a) (b := b')
    change (_ ∈ Sat H (opair (succ (succ ∅)) _) ∧ _) ∨ (_ ∉ Sat H (opair (succ (succ ∅)) _) ∧ _)
    rw [h3]; tauto
  · rw [hT (hc3 ha) hs, hT ha (snoc_mem_FinSeq hs hb'), bs4 hs hb']
    by_cases h4 : bs d ∈ Sat H (opair (succ (succ (succ ∅))) a)
    · exact .inr ((mem_Sat_all (bs2 hs)).1 h4 _ (bH hb'))
    · exact .inl h4
  · rw [hT (hc3 ha) hs]
    by_cases h4 : bs d ∈ Sat H (opair (succ (succ (succ ∅))) a)
    · exact .inl h4
    · right
      have h5 : ¬ ∀ z, z ∈ H → snoc (bs d) z ∈ Sat H a := fun h5 => h4 ((mem_Sat_all (bs2 hs)).2 h5)
      push Not at h5
      obtain ⟨z, hz, h5⟩ := h5
      obtain ⟨e, he, rfl⟩ := bS hz
      exact ⟨e, he, by rw [hT ha (snoc_mem_FinSeq hs he), bs4 hs he]; exact h5⟩
  · rw [hQ ha hb', hE hd ha, hE hd hb']
    by_cases h4 : app b a = app b b'
    · rw [h4]; tauto
    · exact .inl h4
  · rw [hQ ha hb']
    by_cases h4 : app b a = app b b'
    · exact .inl h4
    · right
      by_contra h5
      refine h4 (SetModel.ext fun z => ?_)
      have h6 : ∀ z, z ∈ H → (z ∈ app b a ↔ z ∈ app b b') := fun z hz => by
        obtain ⟨e, he, rfl⟩ := bS hz
        by_contra h7
        refine h5 ⟨e, he, ?_⟩
        rw [hE he ha, hE he hb']; tauto
      exact ⟨fun h => (h6 z (hH _ (bH ha) z h)).1 h, fun h => (h6 z (hH _ (bH hb') z h)).2 h⟩
  · rw [hQ ha hb', hE ha hd, hE hb' hd]
    by_cases h4 : app b a = app b b'
    · rw [h4]; tauto
    · exact .inl h4
  · rw [hE (nmF_mem hb') (nmF_mem ha), bF hb', bF ha]; exact h1
  · rw [hE hd (nmF_mem ha), bF ha]
    by_cases h4 : app b d ∈ a
    · have h5 := isTrans_Vs isOrd_omega _ ha _ h4
      exact .inr ⟨_, h5, h4, by rw [hQ hd (nmF_mem h5), bF h5]⟩
    · exact .inl h4
  · have h2 := hx.opair_app_mem h1
    have h3 := mem_HF_of_mem_real hx h2
    exact ⟨_, hx.app_mem h1, h2, by rw [hE (nmF_mem h3) nmX_mem, bF h3, bR]; exact h2⟩
  · rw [hE ha nmX_mem, bR]
    by_cases h4 : app b a ∈ x
    · have h5 := mem_HF_of_mem_real hx h4
      exact .inr ⟨_, h5, h4, by rw [hQ ha (nmF_mem h5), bF h5]⟩
    · exact .inl h4
  · have h2 : snoc ∅ nmX ∈ FinSeq (Vs (omega : V)) :=
      snoc_mem_FinSeq (empty_mem_FinSeq _) nmX_mem
    rw [hT (code_mem_Vs φ) h2, bs4 (empty_mem_FinSeq _) nmX_mem, bR]
    have h3 := (sq_mem_Sat φ (M := H) (c := ![x]) fun i => by fin_cases i; exact hxH).2 h
    have h4 : bs ∅ = ∅ := SetModel.ext fun z => by
      have h5 : dom (∅ : V) = ∅ := SetModel.ext fun z => by rw [mem_dom]; simp
      change z ∈ lam (dom ∅) _ ↔ _
      rw [mem_lam, h5]; simp
    rw [h4]
    simpa [SetModel.sq] using h3

end Complete

/-! ### Evidence in initial segments -/

section Cont

variable {V : Type u} [L.Structure V] [IsZF V] {x y z Y Z : V}

/-- The relation `Q` holds for the sequences `x`, `y`, `z` if and only if it holds for some initial
segments, and then it holds for the longer ones. -/
structure Ctn (x y z : V) (Q : V → V → V → Prop) : Prop where
  mono : ∀ m n, m ⊆ n → Q (rst x m) (rst y m) (rst z m) → Q (rst x n) (rst y n) (rst z n)
  full : Q x y z ↔ ∃ n, n ∈ (omega : V) ∧ Q (rst x n) (rst y n) (rst z n)

theorem rst_sub_rst {f m n : V} (h : m ⊆ n) : rst f m ⊆ rst f n := fun p hp => by
  obtain ⟨h1, a, ha, b, rfl⟩ := mem_rst_iff.1 hp
  exact mem_rst_iff.2 ⟨h1, a, h a ha, b, rfl⟩

theorem mem_iff_mem_rst {f Y p : V} (hf : IsFunc f omega Y) :
    p ∈ f ↔ ∃ n, n ∈ (omega : V) ∧ p ∈ rst f n := by
  refine ⟨fun h => ?_, fun ⟨n, _, h⟩ => (mem_rst_iff.1 h).1⟩
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hf.1 p h)
  exact ⟨succ a, succ_mem_omega ha, mem_rst_iff.2 ⟨h, a, mem_succ.2 (.inr rfl), b, rfl⟩⟩

namespace Ctn

variable {Q Q' : V → V → V → Prop}

theorem const (p : Prop) : Ctn x y z fun _ _ _ => p :=
  ⟨fun _ _ _ h => h, ⟨fun h => ⟨∅, empty_mem_omega, h⟩, fun ⟨_, _, h⟩ => h⟩⟩

theorem mem₁ (hx : IsFunc x omega Y) (p : V) : Ctn x y z fun s _ _ => p ∈ s :=
  ⟨fun _ _ h => rst_sub_rst h p, mem_iff_mem_rst hx⟩

theorem mem₂ (hy : IsFunc y omega Y) (p : V) : Ctn x y z fun _ t _ => p ∈ t :=
  ⟨fun _ _ h => rst_sub_rst h p, mem_iff_mem_rst hy⟩

theorem mem₃ (hz : IsFunc z omega Y) (p : V) : Ctn x y z fun _ _ u => p ∈ u :=
  ⟨fun _ _ h => rst_sub_rst h p, mem_iff_mem_rst hz⟩

theorem and (h : Ctn x y z Q) (h' : Ctn x y z Q') : Ctn x y z fun s t u => Q s t u ∧ Q' s t u := by
  refine ⟨fun m n hmn h1 => ⟨h.mono m n hmn h1.1, h'.mono m n hmn h1.2⟩, fun ⟨h1, h2⟩ => ?_,
    fun ⟨n, hn, h1, h2⟩ => ⟨h.full.2 ⟨n, hn, h1⟩, h'.full.2 ⟨n, hn, h2⟩⟩⟩
  obtain ⟨m, hm, h1⟩ := h.full.1 h1
  obtain ⟨n, hn, h2⟩ := h'.full.1 h2
  exact ⟨m ∪ n, isOrd_omega.union_mem hm hn, h.mono _ _ (fun a ha => mem_union.2 (.inl ha)) h1,
    h'.mono _ _ (fun a ha => mem_union.2 (.inr ha)) h2⟩

theorem ex {ι : Type*} {Q : ι → V → V → V → Prop} (h : ∀ i, Ctn x y z (Q i)) :
    Ctn x y z fun s t u => ∃ i, Q i s t u :=
  ⟨fun m n hmn ⟨i, h1⟩ => ⟨i, (h i).mono m n hmn h1⟩,
    ⟨fun ⟨i, h1⟩ => let ⟨n, hn, h2⟩ := (h i).full.1 h1; ⟨n, hn, i, h2⟩,
      fun ⟨n, hn, i, h1⟩ => ⟨i, (h i).full.2 ⟨n, hn, h1⟩⟩⟩⟩

theorem or (h : Ctn x y z Q) (h' : Ctn x y z Q') : Ctn x y z fun s t u => Q s t u ∨ Q' s t u := by
  refine ⟨fun m n hmn h1 => h1.imp (h.mono m n hmn) (h'.mono m n hmn), fun h1 => ?_,
    fun ⟨n, hn, h1⟩ => h1.imp (fun h1 => h.full.2 ⟨n, hn, h1⟩) fun h1 => h'.full.2 ⟨n, hn, h1⟩⟩
  rcases h1 with h1 | h1
  · obtain ⟨n, hn, h1⟩ := h.full.1 h1; exact ⟨n, hn, .inl h1⟩
  · obtain ⟨n, hn, h1⟩ := h'.full.1 h1; exact ⟨n, hn, .inr h1⟩

theorem imp {p : Prop} (h : Ctn x y z Q) : Ctn x y z fun s t u => p → Q s t u := by
  refine ⟨fun m n hmn h1 hp => h.mono m n hmn (h1 hp), fun h1 => ?_,
    fun ⟨n, hn, h1⟩ hp => h.full.2 ⟨n, hn, h1 hp⟩⟩
  by_cases hp : p
  · obtain ⟨n, hn, h2⟩ := h.full.1 (h1 hp); exact ⟨n, hn, fun _ => h2⟩
  · exact ⟨∅, empty_mem_omega, fun h => (hp h).elim⟩

end Ctn

theorem ctn_dgM {F i c₀ : V} (hx : IsFunc x omega omega) (hy : IsFunc y omega omega)
    (hz : IsFunc z omega F) : Ctn x y z fun s t u => DgM F i c₀ s t u := by
  unfold DgM DgCl LitP LitN
  repeat' first
    | exact .const _
    | exact .mem₁ hx _
    | exact .mem₂ hy _
    | exact .mem₃ hz _
    | refine .and ?_ ?_
    | refine .or ?_ ?_
    | refine .ex fun _ => ?_
    | refine .imp ?_

/-- The `Σ¹₂` set of the set `dgR F i c₀` of triples. -/
theorem mem_sig12_dgR {F i c₀ : V} : x ∈ sig12 F (dgR F i c₀) ↔ x ∈ Rl V ∧ ∃ y, y ∈ Rl V ∧
    ∀ z, IsFunc z omega F → DgM F i c₀ x y z := by
  rw [mem_sig12]
  refine and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy =>
    forall_congr' fun z => imp_congr_right fun hz => ?_
  have hd : DP fun c : Fin 1 → V => ¬ DgM F i c₀ (pfst (c 0)) (pfst (psnd (c 0))) (psnd (psnd (c 0))) :=
    (D1.dgM.pos.up.dp ⟨V⟩).not.subst (t := ![fun _ => F, fun _ => i, fun _ => c₀, fun c => pfst (c 0),
      fun c => pfst (psnd (c 0)), fun c => psnd (psnd (c 0))]) fun j => by
        fin_cases j
        exacts [.const _, .const _, .const _, by change DT fun c : Fin 1 → V => pfst (c 0); prove_def,
          by change DT fun c : Fin 1 → V => pfst (psnd (c 0)); prove_def,
          by change DT fun c : Fin 1 → V => psnd (psnd (c 0)); prove_def]
  rw [(ctn_dgM (mem_Rl.1 hx) (mem_Rl.1 hy) hz).full]
  refine exists_congr fun n => and_congr_right fun hn => ?_
  have hnω := mem_omega_subset hn
  have h1 : opair (rst x n) (opair (rst y n) (rst z n)) ∈
      prod (FinSeq omega) (prod (FinSeq omega) (FinSeq F)) :=
    opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, (mem_Rl.1 hx).rst hnω⟩, opair_mem_prod.2
      ⟨mem_FinSeq.2 ⟨n, hn, (mem_Rl.1 hy).rst hnω⟩, mem_FinSeq.2 ⟨n, hn, hz.rst hnω⟩⟩⟩
  rw [dgR, mem_sep hd, and_iff_right h1]
  simp

end Cont

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] {i x y A : V}

/-- The set `A ⊆ V_ω` that is coded by the real `y`. -/
theorem dgLit_eq (hi : IsInj i (Vs omega) omega) (hy : IsFunc y omega omega) (hA : A ⊆ Vs (omega : V))
    (h : ∀ p, p ∈ Vs (omega : V) → (p ∈ A ↔ app y (app i p) = ∅)) :
    LitP (Vs omega) i y = (· ∈ A) ∧ LitN (Vs omega) i y = (· ∉ A) := by
  have h1 : ∀ p, p ∈ Vs (omega : V) → app i p ∈ (omega : V) := fun p hp => hi.1.app_mem hp
  constructor
  · funext p
    refine propext ⟨fun ⟨hp, h2⟩ => (h p hp).2 ((hy.opair_mem_iff (h1 p hp)).1 h2).symm, fun hp => ?_⟩
    exact ⟨hA p hp, (hy.opair_mem_iff (h1 p (hA p hp))).2 ((h p (hA p hp)).1 hp).symm⟩
  · funext p
    refine propext ⟨fun h2 hp => ?_, fun h2 hp => ?_⟩
    · obtain ⟨m, -, hm, h3⟩ := h2 (hA p hp)
      exact hm (((hy.opair_mem_iff (h1 p (hA p hp))).1 h3).trans ((h p (hA p hp)).1 hp))
    · exact ⟨_, hy.app_mem (h1 p hp), fun h3 => h2 ((h p hp).2 h3), hy.opair_app_mem (h1 p hp)⟩

theorem lam_quad {a b d g : V} (ha : a ∈ Vs (omega : V)) (hb : b ∈ Vs (omega : V))
    (hd : d ∈ Vs (omega : V)) (hg : ∀ n, n ∈ (omega : V) → app g n ∈ Vs (omega : V)) :
    IsFunc (lam omega fun n => opair (opair a (app g n)) (opair b d)) omega (Vs (omega : V)) :=
  (isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]; exact opair_mem_HF (opair_mem_HF ha (hg n hn)) (opair_mem_HF hb hd)

/-- An element of the `Σ¹₂` set belongs to a transitive set in which the formula is true. -/
theorem exists_of_mem_sig12 {φ : L.BoundedFormula Empty 1} (hi : IsInj i (Vs omega) omega)
    (h : x ∈ sig12 (Vs omega) (dgR (Vs omega) i (code φ))) : ∃ H, IsTrans H ∧ x ∈ H ∧ RIn H φ ![x] := by
  obtain ⟨hx, y, hy, h⟩ := mem_sig12_dgR.1 h
  have hyf := mem_Rl.1 hy
  have h0 : (∅ : V) ∈ Vs (omega : V) := num_mem_HF 0
  let A := sep (Vs (omega : V)) fun p => app y (app i p) = ∅
  have hA : ∀ p, p ∈ A ↔ p ∈ Vs (omega : V) ∧ app y (app i p) = ∅ := fun p => mem_sep
  obtain ⟨e1, e2⟩ := dgLit_eq hi hyf (A := A) (fun p hp => ((hA p).1 hp).1) fun p hp =>
    (hA p).trans (and_iff_right hp)
  unfold DgM at h
  rw [e1, e2] at h
  -- the values of a sequence of quadruples
  have hz : ∀ {a b d g n w}, n ∈ (omega : V) → a ∈ Vs (omega : V) → b ∈ Vs (omega : V) →
      d ∈ Vs (omega : V) → (∀ n, n ∈ (omega : V) → app g n ∈ Vs (omega : V)) →
      opair n w ∈ lam omega (fun n => opair (opair a (app g n)) (opair b d)) →
        w = opair (opair a (app g n)) (opair b d) := fun hn ha hb hd hg h1 => by
    rw [((lam_quad ha hb hd hg).opair_mem_iff hn).1 h1, app_lam hn]
  refine exists_of_diagram (A := A) (mem_Rl.1 hx) (fun a b d ha hb hd => ?_) fun B hB hne => ?_
  · have hg : ∀ n, n ∈ (omega : V) → app (lam omega fun _ => (∅ : V)) n ∈ Vs (omega : V) :=
      fun n hn => by rw [app_lam hn]; exact h0
    obtain ⟨z, -, h1, h2, -⟩ := h _ (lam_quad ha hb hd hg)
    obtain rfl := hz empty_mem_omega ha hb hd hg h1
    simpa using h2
  · obtain ⟨b₀, hb₀⟩ := hne
    by_contra hcon
    push Not at hcon
    obtain ⟨g, hg, -, h1⟩ := exists_dc (S := B) (R := fun _ x y => atE y x ∈ A) (by prove_def) hb₀
      fun _ _ x hx => hcon x hx
    have hg' : ∀ n, n ∈ (omega : V) → app g n ∈ Vs (omega : V) := fun n hn => hB _ (hg.app_mem hn)
    obtain ⟨-, -, -, -, n, hn, w, -, w', -, h2, h3, h4⟩ := h _ (lam_quad h0 h0 h0 hg')
    obtain rfl := hz hn h0 h0 h0 hg' h2
    obtain rfl := hz (succ_mem_omega hn) h0 h0 h0 hg' h3
    refine h4 ?_
    simpa using h1 n hn

/-- A real that belongs to a countable transitive set in which the formula is true is in the `Σ¹₂`
set. -/
theorem mem_sig12_of_exists {H : V} {φ : L.BoundedFormula Empty 1} (hi : IsInj i (Vs omega) omega)
    (hx : IsFunc x omega omega) (hHω : H ≼ᶜ omega) (hH : IsTrans H) (hF : Vs omega ⊆ H) (hxH : x ∈ H)
    (h : RIn H φ ![x]) : x ∈ sig12 (Vs omega) (dgR (Vs omega) i (code φ)) := by
  obtain ⟨A, b, hAF, hA, hAb⟩ := exists_diagram hx hHω hF hxH hH h
  have hF' : ∀ {z : V}, z ∈ Vs (omega : V) → pfst z ∈ Vs (omega : V) ∧ psnd z ∈ Vs (omega : V) := by
    obtain ⟨g, hg⟩ := exists_isAlg isLim_omega (V := V)
    intro z hz
    have h1 := hg ∅ (num_mem_HF 0)
    exact ⟨h1.pfst_mem hz, h1.psnd_mem hz⟩
  let y : V := lam omega fun n => sep (succ ∅) fun _ => ¬ ∃ p, p ∈ A ∧ app i p = n
  have hy : ∀ {n}, n ∈ (omega : V) → app y n = sep (succ ∅) fun _ => ¬ ∃ p, p ∈ A ∧ app i p = n :=
    fun hn => app_lam hn
  have hs : ∀ (q : Prop) (z : V), z ∈ sep (succ ∅) (fun _ => q) ↔ z = ∅ ∧ q := fun q z => by
    rw [mem_sep (.const q), mem_succ]; simp
  have hyf : IsFunc y omega omega := (isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]
    by_cases h1 : ∃ p, p ∈ A ∧ app i p = n
    · rw [show sep (succ ∅) (fun _ => ¬ ∃ p, p ∈ A ∧ app i p = n) = ∅ from SetModel.ext fun z => by
        rw [hs]; simp [h1] ]
      exact empty_mem_omega
    · rw [show sep (succ ∅) (fun _ => ¬ ∃ p, p ∈ A ∧ app i p = n) = succ ∅ from SetModel.ext fun z => by
        rw [hs, mem_succ]; simp [h1] ]
      exact succ_mem_omega empty_mem_omega
  obtain ⟨e1, e2⟩ := dgLit_eq hi hyf hAF fun p hp => by
    rw [hy (hi.1.app_mem hp)]
    constructor
    · intro h1
      refine SetModel.ext fun z => ?_
      rw [hs]
      exact iff_of_false (fun h2 => h2.2 ⟨p, h1, rfl⟩) (notMem_empty z)
    · intro h1
      by_contra h2
      have h3 : ¬ ∃ q, q ∈ A ∧ app i q = app i p := fun ⟨q, hq, h3⟩ =>
        h2 (hi.2 _ _ (hAF q hq) hp h3 ▸ hq)
      have h4 := (hs _ ∅).2 ⟨rfl, h3⟩
      rw [h1] at h4
      exact notMem_empty _ h4
  refine mem_sig12_dgR.2 ⟨mem_Rl.2 hx, y, mem_Rl.2 hyf, fun z hz => ?_⟩
  unfold DgM
  rw [e1, e2]
  have hzF : ∀ {n}, n ∈ (omega : V) → app z n ∈ Vs (omega : V) := fun hn => hz.app_mem hn
  refine ⟨_, hzF empty_mem_omega, hz.opair_app_mem empty_mem_omega, ?_, ?_⟩
  · have h1 := hF' (hzF empty_mem_omega)
    exact hA _ _ _ (hF' h1.1).1 (hF' h1.2).1 (hF' h1.2).2
  · by_contra hcon
    have h1 : ∀ n, n ∈ (omega : V) →
        atE (psnd (pfst (app z (succ n)))) (psnd (pfst (app z n))) ∈ A := fun n hn => by
      by_contra h2
      have hn' := succ_mem_omega hn
      exact hcon ⟨n, hn, _, hzF hn, _, hzF hn', hz.opair_app_mem hn, hz.opair_app_mem hn', h2⟩
    obtain ⟨w, hw, h2⟩ := IsZ.foundation (repl omega fun n => app b (psnd (pfst (app z n))))
      ⟨_, (mem_repl).2 ⟨∅, empty_mem_omega, rfl⟩⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hw
    exact h2 _ (hAb _ _ (hF' (hF' (hzF (succ_mem_omega hn))).1).2 (hF' (hF' (hzF hn)).1).2 (h1 n hn))
      ((mem_repl).2 ⟨_, succ_mem_omega hn, rfl⟩)

end Main

section Shoenfield

/-- One formula defines the truth of `φ` in a transitive set, at one point. -/
@[defnu] theorem UP.rIn_one (φ : L.BoundedFormula Empty 1) {m : ℕ}
    {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => RIn (f A c) φ ![g A c] :=
  (UP.rIn φ (v := ![g]) hf fun i => by fin_cases i; assumption).congr fun A c =>
    iff_of_eq (congrArg _ (by funext i; fin_cases i; rfl))

variable {P : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop}

theorem _root_.SetModel.EndEmb.map_num_eq {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) : ∀ k : ℕ, e (num k) = num k
  | 0 => e.map_empty
  | k + 1 => by rw [num, num, e.map_succ, e.map_num_eq k]

/-- The codes of formulas are absolute. -/
theorem _root_.SetModel.EndEmb.map_code_eq {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) {n : ℕ} (φ : L.BoundedFormula Empty n) : e (code φ) = code φ := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), e (codeT t) = codeT t := fun t => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact e.map_num_eq i
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact e.map_empty
  | equal s t => simp only [SetModel.code, e.map_opair, ht, e.map_empty]
  | rel r ts =>
    cases r
    change e (opair _ (opair _ _)) = opair _ (opair _ _)
    simp only [e.map_opair, ht, e.map_succ, e.map_empty]
  | imp φ ψ ih₁ ih₂ => simp only [SetModel.code, e.map_opair, e.map_succ, e.map_empty, ih₁, ih₂]
  | all φ ih => simp only [SetModel.code, e.map_opair, e.map_succ, e.map_empty, ih]

/-- **`Σ₁` relations of reals are `Σ¹₂`.** -/
theorem _root_.SetModel.S1.exists_sig12 (h : S1 P) : ∃ φ : L.BoundedFormula Empty 1,
    ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (i : V), IsInj i (Vs omega) omega →
      ∀ x, x ∈ sig12 (Vs omega) (dgR (Vs omega) i (code φ)) ↔ x ∈ Rl V ∧ P ⟨V⟩ ![x] := by
  obtain ⟨φ, -, -, h1, h2⟩ := h.exists_rIn
  refine ⟨φ, fun V _ _ _ i hi x => ⟨fun hx => ⟨(mem_sig12.1 hx).1, ?_⟩, fun ⟨hx, hP⟩ => ?_⟩⟩
  · obtain ⟨H, hH, hxH, h3⟩ := exists_of_mem_sig12 hi hx
    exact h1 ⟨V⟩ H ![x] hH (fun i => by fin_cases i; exact hxH) h3
  -- a countable transitive set
  suffices hs : ∃ H, H ≼ᶜ omega ∧ IsTrans H ∧ Vs omega ⊆ H ∧ x ∈ H ∧ RIn H φ ![x] by
    obtain ⟨H, h3, h4, h5, h6, h7⟩ := hs
    exact mem_sig12_of_exists hi (mem_Rl.1 hx) h3 h4 h5 h6 h7
  have hup : UP fun (A : ZModel.{u}) (c : Fin 1 → A) => ∃ H, H ≼ᶜ omega ∧ IsTrans H ∧ Vs omega ⊆ H ∧
      c 0 ∈ H ∧ RIn H φ ![c 0] := by prove_up
  obtain ⟨W, _, _, _, e, Y, y, hy, hyω, hxY⟩ := exists_countable_elementary x
  refine (hup.map_iff e ![x]).1 ?_
  obtain ⟨x', hx'⟩ : ∃ x' : Y, e x = x' := ⟨⟨_, hxY⟩, rfl⟩
  have h3 : P ⟨Y⟩ ![x'] := by
    refine (h.up.map_iff (Sub.inc Y) ![x']).1 ?_
    have h4 := (h.up.map_iff e ![x]).2 hP
    refine cast (congrArg _ (funext fun i => ?_)) h4
    fin_cases i; exact hx'
  obtain ⟨t, ht⟩ := h2 ⟨Y⟩ _ h3
  obtain ⟨T, hT, hTt⟩ := exists_trans (opair (Vs (omega : Y)) (opair x' t))
  obtain ⟨hT1, hT2⟩ := hTt.of_opair_mem hT
  obtain ⟨hT3, hT4⟩ := hTt.of_opair_mem hT2
  have h4 := ht T hTt (fun i => by fin_cases i; exact hT3) hT4
  have hxe : IsFunc (e x) omega omega := (UP.map_iff (P := fun _ c => IsFunc (c 0) omega omega)
    (by prove_up) e ![x]).2 (mem_Rl.1 hx)
  rw [hx'] at hxe
  have hxr : IsFunc x' omega omega := (UP.map_iff (P := fun _ c => IsFunc (c 0) omega omega)
    (by prove_up) (Sub.inc Y) ![x']).1 hxe
  set j := Sub.colEmb y hy
  have h5 : j x' = e x := (Sub.colEmb_real hy hxr).trans hx'.symm
  change ∃ H, H ≼ᶜ omega ∧ IsTrans H ∧ Vs omega ⊆ H ∧ e x ∈ H ∧ RIn H φ ![e x]
  refine ⟨j T, ?_, j.isTrans_iff.2 hTt, ?_, h5 ▸ j.mem_iff.2 hT3, ?_⟩
  · have h6 : j T ⊆ repl y (col y) := fun z hz => by
      obtain ⟨w, -, rfl⟩ := j.mem_map.1 hz
      exact (mem_repl).2 ⟨w, (hy _).2 w.property, rfl⟩
    exact (leC_of_subset h6).trans ((repl_leC_of_leC_ord isOrd_omega hyω (by prove_def)).trans hyω)
  · rw [← j.map_Vs_omega]; exact j.subset_iff.2 (hTt _ hT1)
  · have h6 := (j.rIn_iff φ ![x'] (A := T)).2 h4
    refine cast (congrArg _ (funext fun i => ?_)) h6
    fin_cases i; exact h5

/-- **Shoenfield trees for `Σ₁` relations.** Let `κ` be an uncountable cardinal. For a `Σ₁` relation
`P` of a real there is a tree on `ω × (ω × κ)` that projects to the set of the reals with the
property `P`, in `V` and in every generic extension of `V` by a poset of size less than `κ`. -/
theorem _root_.SetModel.S1.exists_shoenfieldTree (h : S1 P) {V : Type u} [L.Structure V] [Countable V]
    [IsZFC V] {κ : V} (hκ : IsCard κ) (hω : omega ∈ κ) :
    ∃ T, IsTreeOn T (prod omega κ) ∧
      (∀ x, x ∈ proj T (prod omega κ) ↔ x ∈ Rl V ∧ P ⟨V⟩ ![x]) ∧
      ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ → ∀ (G : Generic ℙ) (x : G.Ext),
        x ∈ proj (G.chkEmb T) (G.chkEmb (prod omega κ)) ↔ x ∈ Rl G.Ext ∧ P ⟨G.Ext⟩ ![x] := by
  obtain ⟨φ, hφ⟩ := h.exists_sig12
  obtain ⟨i, hi⟩ := Vs_omega_leC (V := V)
  obtain ⟨T, hT, h1, h2⟩ := DerivedModel.exists_shoenfieldTree hκ hω Vs_omega_leC
    (dgR (Vs omega) i (code φ))
  refine ⟨T, ⟨hT.1, hT.2⟩, fun x => ?_, fun ℙ hP G x => ?_⟩
  · rw [← projM_omega, h1]; exact hφ V i hi x
  · have h3 : G.chkEmb (dgR (Vs omega) i (code φ)) = dgR (Vs omega) (G.chkEmb i) (code φ) := by
      have h4 := S1T.map S1T.dgR G.chkEmb ![Vs omega, i, code φ]
      change G.chkEmb (dgR _ _ _) = dgR (G.chkEmb (Vs omega)) (G.chkEmb i) (G.chkEmb (code φ)) at h4
      rwa [G.chkEmb.map_Vs_omega, G.chkEmb.map_code_eq] at h4
    have h5 : IsInj (G.chkEmb i) (Vs omega) omega := by
      have h6 := G.chkEmb.isInj_iff.2 hi
      rwa [G.chkEmb.map_Vs_omega, G.chkEmb.map_omega] at h6
    rw [← projM_omega, h2 ℙ hP G, h3, G.chkEmb.map_Vs_omega]
    exact hφ G.Ext _ h5 x

end Shoenfield

end DerivedModel
