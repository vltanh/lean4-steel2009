module

public import SetModel

/-!
# `Σ₁` relations and functions

`S1 P` says that one `Σ₁` formula defines the relation `P` in all models of ZF, `D1 P` that `P` is
`Δ₁` in this sense, and `S1T f` that the graph of the function `f` is `Σ₁`.

* `S1.endEmb`, `D1.endEmb_iff`, `S1T.map`: end embeddings preserve `Σ₁` relations, are absolute for
  `Δ₁` relations, and commute with `Σ₁` functions.
* `S1T.comp`: substitution of `Σ₁` functions for all variables of a `Σ₁` function.
* `S1T.ite`, `S1T.dbl`, `S1T.evn`, `S1T.odd`, `S1T.pr`, `S1T.cmp`, `S1T.prod`:
  definitions by cases, the operations on numbers and reals of the library, the composition with a
  finite sequence, and the product of two sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### End embeddings -/

section Maps

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {n : ℕ}

/-- **`Σ₁` relations are upward absolute**: end embeddings preserve them. -/
theorem _root_.SetModel.S1.endEmb {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P)
    (e : EndEmb W U) {c : Fin n → W} (hc : P ⟨W⟩ c) : P ⟨U⟩ fun i => e (c i) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact (h ⟨U⟩ _).2 (e.realize_sigma1 hφ c ((h ⟨W⟩ c).1 hc))

/-- `Δ₁` relations are absolute for end embeddings. -/
theorem _root_.SetModel.D1.endEmb_iff {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D1 P)
    (e : EndEmb W U) (c : Fin n → W) : P ⟨U⟩ (fun i => e (c i)) ↔ P ⟨W⟩ c :=
  ⟨fun h1 => by_contra fun h2 => h.neg.endEmb e h2 h1, h.pos.endEmb e⟩

/-- `Σ₁` functions commute with end embeddings. -/
theorem _root_.SetModel.S1T.map {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (h : S1T f) (e : EndEmb W U)
    (c : Fin n → W) : e (f ⟨W⟩ c) = f ⟨U⟩ fun i => e (c i) := by
  have h1 := S1.endEmb h e (c := Fin.snoc (α := fun _ => W) c (f ⟨W⟩ c)) (by simp [Fin.init_def])
  simpa [Fin.init_def] using h1

end Maps

/-! ### Closure of the `Σ₁` functions -/

section Calculus

variable {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

/-- Substitution of `Σ₁` functions for all variables of a `Σ₁` function. -/
theorem _root_.SetModel.S1T.comp {m : ℕ} {F : ∀ A : ZModel.{u}, (Fin m → A) → A} (hF : S1T F)
    {θ : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A} (hθ : ∀ i, S1T (θ i)) :
    S1T fun A c => F A fun i => θ i A c :=
  (S1.comp hF (θ := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A)
    (fun i A c => θ i A (Fin.init c)) fun _ c => c (Fin.last n))
      (Fin.lastCases (by simpa using S1T.var _)
      fun i => by simpa using (hθ i).comp_init)).congr fun A c => by simp [Fin.init_def]

open Classical in
/-- A definition by cases from a `Δ₁` relation and two `Σ₁` functions. -/
theorem _root_.SetModel.S1T.ite {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D1 P) (hf : S1T f)
    (hg : S1T g) : S1T fun A c => if P A c then f A c else g A c := by
  have h1 : S1T fun A c => sep (f A c ∪ g A c) fun x => (P A c ∧ x ∈ f A c) ∨
    (¬ P A c ∧ x ∈ g A c) := by
    have h2 : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) :=
      hP.comp (θ := fun i _ c => c i.castSucc) fun i => .var _
    have h3 := hf.comp_init
    have h4 := hg.comp_init
    prove_s1
  refine h1.congr fun A c => SetModel.ext fun x => ?_
  rw [mem_sep, mem_union]
  by_cases h : P A c
  · rw [ite_eq_left h]; tauto
  · rw [ite_eq_right h]; tauto

theorem _root_.SetModel.S1T.dbl (hf : S1T f) : S1T fun A c => dbl (f A c) := by
  unfold SetModel.dbl SetModel.natRec
  refine .recV (.ite ?_ ?_ ?_) hf <;> prove_s1

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.dbl ?_)

theorem _root_.SetModel.S1T.evn (hf : S1T f) : S1T fun A c => evn (f A c) := by
  have := hf.comp_init
  unfold SetModel.evn; prove_s1

theorem _root_.SetModel.S1T.odd (hf : S1T f) : S1T fun A c => odd (f A c) := by
  have := hf.comp_init
  unfold SetModel.odd; prove_s1

theorem _root_.SetModel.S1T.pr (hf : S1T f) (hg : S1T g) : S1T fun A c => pr (f A c) (g A c) := by
  have h1 := hg
  unfold SetModel.pr SetModel.natRec
  have h2 := hg.comp_init.comp_init
  refine .recV (.ite ?_ ?_ ?_) hf <;> prove_s1

theorem _root_.SetModel.S1T.cmp (hf : S1T f) (hg : S1T g) :
    S1T fun A c => cmp (f A c) (g A c) := by
  have hf' := hf.comp_init
  have hg' := hg.comp_init
  unfold SetModel.cmp; prove_s1

theorem _root_.SetModel.S1T.prod (hf : S1T f) (hg : S1T g) :
    S1T fun A c => prod (f A c) (g A c) := by
  have hg1 := hg.comp_init
  refine (show S1T fun A c => sUnion (repl (f A c) fun a => repl (g A c) fun b => opair a b) by
    prove_s1).congr fun A c => SetModel.ext fun z => ?_
  rw [mem_sUnion, mem_prod]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨_, (mem_repl).2 ⟨a, ha, rfl⟩, (mem_repl).2 ⟨b, hb, rfl⟩⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
    obtain ⟨b, hb, rfl⟩ := (mem_repl).1 hz
    exact ⟨a, b, ha, hb, rfl⟩

end Calculus

end DerivedModel
