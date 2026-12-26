module

public import DerivedModel.Section5.TreeProductionLevy

/-!
# The forcing relation of atomic formulas is `Δ₁`

* `el a`: a set that contains the possible elements of the name `a`.
* `Exact P R S T`: on the set `T` of names, the set `S` is the forcing relation for equality. The
  sets of this kind define the forcing relation of an equation by a `Σ₁` formula, and its negation
  by another.
* `D1.fEq`, `D1.fMem`: one `Σ₁` formula defines the forcing relation of an atomic formula in all
  models of ZF, and one defines its negation.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {n : ℕ} {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A}

/-! ### Names -/

theorem S1T.pfst (hf : S1T f) : S1T fun A c => pfst (f A c) := by
  have h : S1T fun A (c : Fin 1 → A) =>
      sUnion (sep (sUnion (c 0)) fun a => ∃ b, b ∈ sUnion (c 0) ∧ c 0 = opair a b) := by prove_s1
  refine (S1T.closed₁ (F := fun A (_ : Fin 0 → A) x => sUnion (sep (sUnion x) fun a =>
    ∃ b, b ∈ sUnion x ∧ x = opair a b)) h Fin.elim0 hf).congr fun A c => ?_
  refine congrArg sUnion (SetModel.ext fun a => ?_)
  rw [mem_sep, mem_sep]
  refine and_congr_right fun _ => exists_congr fun b => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rw [h]; exact mem_sUnion.2 ⟨upair a b, by simp [opair], by simp⟩

theorem S1T.psnd (hf : S1T f) : S1T fun A c => psnd (f A c) := by
  have h : S1T fun A (c : Fin 1 → A) =>
      sUnion (sep (sUnion (c 0)) fun b => ∃ a, a ∈ sUnion (c 0) ∧ c 0 = opair a b) := by prove_s1
  refine (S1T.closed₁ (F := fun A (_ : Fin 0 → A) x => sUnion (sep (sUnion x) fun b =>
    ∃ a, a ∈ sUnion x ∧ x = opair a b)) h Fin.elim0 hf).congr fun A c => ?_
  refine congrArg sUnion (SetModel.ext fun a => ?_)
  rw [mem_sep, mem_sep]
  refine and_congr_right fun _ => exists_congr fun b => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rw [h]; exact mem_sUnion.2 ⟨upair b a, by simp [opair], by simp⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.pfst ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.psnd ?_)

theorem S1T.chk (hf : S1T f) : S1T fun A c => chk (f A c) := by unfold SetModel.chk; prove_s1

theorem S1T.nm (hf : S1T f) : S1T fun A c => nm (f A c) := by unfold SetModel.nm; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.chk ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.nm ?_)

/-- A set that contains the possible elements of the name `a`. -/
noncomputable def el {V : Type u} [L.Structure V] [IsZF V] (a : V) : V :=
  dom (psnd a) ∪ repl (psnd a) chk

theorem S1T.el (hf : S1T f) : S1T fun A c => el (f A c) := by
  have hf' := hf.comp_init
  unfold DerivedModel.el; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.el ?_)

section Names

variable {V : Type u} [L.Structure V] [IsZF V] {P R p a b c s : V}

theorem ne_iff : NE P a c s ↔ s ∈ P ∧ ((a = nm (psnd a) ∧ opair c s ∈ psnd a) ∨
    a = chk (psnd a) ∧ ∃ y, y ∈ psnd a ∧ c = chk y) := by
  refine and_congr_right fun _ => or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨τ, rfl, h⟩; simpa [nm] using h
  · rintro ⟨h, h'⟩; exact ⟨_, h, h'⟩
  · rintro ⟨x, y, rfl, rfl, h⟩; simpa [chk] using h
  · rintro ⟨h, y, h', h''⟩; exact ⟨_, y, h, h'', h'⟩

theorem mem_el (h : NE P a c s) : c ∈ el a := by
  obtain ⟨-, ⟨-, h⟩ | ⟨-, y, hy, rfl⟩⟩ := ne_iff.1 h
  · exact mem_union.2 (.inl (mem_dom.2 ⟨s, h⟩))
  · exact mem_union.2 (.inr ((mem_repl).2 ⟨y, hy, rfl⟩))

end Names

theorem D1.ne (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) :
    D1 fun A c => NE (f A c) (g A c) (h A c) (k A c) :=
  (D1.comp (P := fun A (c : Fin 4 → A) => NE (c 0) (c 1) (c 2) (c 3))
    (D1.congr (P := fun A (c : Fin 4 → A) => c 3 ∈ c 0 ∧ ((c 1 = nm (psnd (c 1)) ∧
      opair (c 2) (c 3) ∈ psnd (c 1)) ∨ c 1 = chk (psnd (c 1)) ∧
        ∃ y, y ∈ psnd (c 1) ∧ c 2 = chk y)) (by prove_s1) fun _ _ => ne_iff)
    (θ := ![f, g, h, k]) fun i => by fin_cases i <;> assumption)

theorem D1.le (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) :
    D1 fun A c => Le (f A c) (g A c) (h A c) (k A c) := by
  unfold SetModel.Le; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.ne ?_ ?_ ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.le ?_ ?_ ?_ ?_)

theorem D1.isPoset (hf : S1T f) (hg : S1T g) : D1 fun A c => IsPoset (f A c) (g A c) :=
  D1.comp (P := fun A (c : Fin 2 → A) => IsPoset (c 0) (c 1))
    (D1.congr (P := fun A (c : Fin 2 → A) => (∃ p, p ∈ c 0 ∧ p ∈ c 0) ∧
      (∀ p, p ∈ c 0 → Le (c 0) (c 1) p p) ∧ ∀ p, p ∈ c 0 → ∀ q, q ∈ c 0 → ∀ r, r ∈ c 0 →
        Le (c 0) (c 1) p q → Le (c 0) (c 1) q r → Le (c 0) (c 1) p r) (by prove_s1) fun _ _ =>
        and_congr (exists_congr fun _ => (and_self_iff).symm) (and_congr_right fun _ =>
          ⟨fun h p _ q _ r _ => h p q r, fun h p q r h1 h2 => h p h1.1 q h1.2.1 r h2.2.1 h1 h2⟩))
    (θ := ![f, g]) fun i => by fin_cases i <;> assumption

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.isPoset ?_ ?_)

/-! ### Atomic formulas -/

section Exact

variable {V : Type u} [L.Structure V] [IsZF V] {P R S T p a b : V}

/-- On the set `T` of names, the set `S` is the forcing relation for equality: it satisfies the
recursion for this relation. -/
def Exact (P R S T : V) : Prop := ∀ p, p ∈ P → ∀ a, a ∈ T → ∀ b, b ∈ T →
  (opair p (opair a b) ∈ S ↔
    (∀ c, c ∈ el a → ∀ s, s ∈ P → ∀ q, q ∈ P → NE P a c s → Le P R q p → Le P R q s →
      ∃ r, r ∈ P ∧ ∃ d, d ∈ el b ∧ ∃ t, t ∈ P ∧ Le P R r q ∧ NE P b d t ∧ Le P R r t ∧
        opair r (opair c d) ∈ S) ∧
    ∀ c, c ∈ el b → ∀ s, s ∈ P → ∀ q, q ∈ P → NE P b c s → Le P R q p → Le P R q s →
      ∃ r, r ∈ P ∧ ∃ d, d ∈ el a ∧ ∃ t, t ∈ P ∧ Le P R r q ∧ NE P a d t ∧ Le P R r t ∧
        opair r (opair d c) ∈ S)

/-- The possible elements of the names in `T` belong to `T`. -/
def NCl (P T : V) : Prop := ∀ b, b ∈ T → ∀ c, c ∈ el b → ∀ s, s ∈ P → NE P b c s → c ∈ T

theorem Exact.fEq_iff (h : Exact P R S T) (hT : NCl P T) (hp : p ∈ P) (ha : a ∈ T) (hb : b ∈ T) :
    opair p (opair a b) ∈ S ↔ FEq P R p a b := by
  constructor
  · intro h1
    refine Bisim.fEq (E := fun p a b => p ∈ P ∧ (a ∈ T ∧ b ∈ T) ∧ opair p (opair a b) ∈ S)
      (by prove_def) (fun p a b ⟨hp, ⟨ha, hb⟩, h1⟩ => ?_) ⟨hp, ⟨ha, hb⟩, h1⟩
    obtain ⟨h2, h3⟩ := (h p hp a ha b hb).1 h1
    refine ⟨hp, fun c s q hc hqp hqs => ?_, fun c s q hc hqp hqs => ?_⟩
    · obtain ⟨r, hr, d, hd, t, ht, h4, h5, h6, h7⟩ := h2 c (mem_el hc) s hc.1 q hqp.1 hc hqp hqs
      exact ⟨r, d, t, h4, h5, h6, hr, ⟨hT a ha c (mem_el hc) s hc.1 hc, hT b hb d hd t ht h5⟩, h7⟩
    · obtain ⟨r, hr, d, hd, t, ht, h4, h5, h6, h7⟩ := h3 c (mem_el hc) s hc.1 q hqp.1 hc hqp hqs
      exact ⟨r, d, t, h4, h5, h6, hr, ⟨hT a ha d hd t ht h5, hT b hb c (mem_el hc) s hc.1 hc⟩, h7⟩
  · refine name_induction (P := P) (Q := fun a => ∀ p b, p ∈ P → a ∈ T → b ∈ T → FEq P R p a b →
      opair p (opair a b) ∈ S) (by prove_def) (fun a ih p b hp ha hb h1 => ?_) a p b hp ha hb
    obtain ⟨-, h2, h3⟩ := fEq_bisim P R p a b h1
    refine (h p hp a ha b hb).2 ⟨fun c hc s hs q _ h4 hqp hqs => ?_,
      fun c hc s hs q _ h4 hqp hqs => ?_⟩
    · obtain ⟨r, d, t, h5, h6, h7, h8⟩ := h2 c s q h4 hqp hqs
      exact ⟨r, h5.1, d, (mem_el h6), t, h6.1, h5, h6, h7, ih c s h4 r d h5.1 (hT a ha c hc s hs h4)
        (hT b hb d (mem_el h6) t h6.1 h6) h8⟩
    · obtain ⟨r, d, t, h5, h6, h7, h8⟩ := h3 c s q h4 hqp hqs
      exact ⟨r, h5.1, d, (mem_el h6), t, h6.1, h5, h6, h7, ih d t h6 r c h5.1
        (hT a ha d (mem_el h6) t h6.1 h6) (hT b hb c hc s hs h4) h8⟩

theorem exists_exact (P R a b : V) : ∃ T S, NCl P T ∧ Exact P R S T ∧ a ∈ T ∧ b ∈ T := by
  obtain ⟨T, h1, h2⟩ := exists_nclosed P a
  obtain ⟨T', h1', h2'⟩ := exists_nclosed P b
  have h3 : NCl P (T ∪ T') := fun x hx c _ s _ h => (mem_union.1 hx).elim
    (fun hx => mem_union.2 (.inl (h2 x hx c s h))) fun hx => mem_union.2 (.inr (h2' x hx c s h))
  refine ⟨T ∪ T', sep (prod P (prod (T ∪ T') (T ∪ T'))) fun z =>
    FEq P R (pfst z) (pfst (psnd z)) (psnd (psnd z)), h3, fun p hp a ha b hb => ?_,
    mem_union.2 (.inl h1), mem_union.2 (.inr h1')⟩
  have hS : ∀ r c d, r ∈ P → c ∈ T ∪ T' → d ∈ T ∪ T' →
      (opair r (opair c d) ∈ sep (prod P (prod (T ∪ T') (T ∪ T'))) (fun z =>
        FEq P R (pfst z) (pfst (psnd z)) (psnd (psnd z))) ↔ FEq P R r c d) := fun r c d hr hc hd => by
    rw [mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
    exact and_iff_right ⟨hr, hc, hd⟩
  rw [hS p a b hp ha hb]
  constructor
  · intro h
    obtain ⟨-, h4, h5⟩ := fEq_bisim P R p a b h
    refine ⟨fun c hc s hs q _ h6 hqp hqs => ?_, fun c hc s hs q _ h6 hqp hqs => ?_⟩
    · obtain ⟨r, d, t, h7, h8, h9, h10⟩ := h4 c s q h6 hqp hqs
      exact ⟨r, h7.1, d, (mem_el h8), t, h8.1, h7, h8, h9, (hS r c d h7.1 (h3 a ha c hc s hs h6)
        (h3 b hb d (mem_el h8) t h8.1 h8)).2 h10⟩
    · obtain ⟨r, d, t, h7, h8, h9, h10⟩ := h5 c s q h6 hqp hqs
      exact ⟨r, h7.1, d, (mem_el h8), t, h8.1, h7, h8, h9, (hS r d c h7.1
        (h3 a ha d (mem_el h8) t h8.1 h8) (h3 b hb c hc s hs h6)).2 h10⟩
  · rintro ⟨h4, h5⟩
    refine Bisim.fEq (E := fun r c d => FEq P R r c d ∨ r = p ∧ c = a ∧ d = b) (by prove_def)
      ?_ (.inr ⟨rfl, rfl, rfl⟩)
    rintro r c d (h | ⟨rfl, rfl, rfl⟩)
    · obtain ⟨h6, h7, h8⟩ := fEq_bisim P R r c d h
      exact ⟨h6, h7.mono fun _ _ _ => .inl, h8.mono fun _ _ _ => .inl⟩
    · refine ⟨hp, fun x s q hx hqp hqs => ?_, fun x s q hx hqp hqs => ?_⟩
      · obtain ⟨r', hr, d', hd, t, ht, h7, h8, h9, h10⟩ :=
          h4 x (mem_el hx) s hx.1 q hqp.1 hx hqp hqs
        exact ⟨r', d', t, h7, h8, h9, .inl ((hS _ _ _ hr (h3 c ha x (mem_el hx) s hx.1 hx)
          (h3 d hb d' hd t ht h8)).1 h10)⟩
      · obtain ⟨r', hr, d', hd, t, ht, h7, h8, h9, h10⟩ :=
          h5 x (mem_el hx) s hx.1 q hqp.1 hx hqp hqs
        exact ⟨r', d', t, h7, h8, h9, .inl ((hS _ _ _ hr (h3 c ha d' hd t ht h8)
          (h3 d hb x (mem_el hx) s hx.1 hx)).1 h10)⟩

end Exact

theorem D1.exact : D1 fun (A : ZModel.{u}) (c : Fin 4 → A) => Exact (c 0) (c 1) (c 2) (c 3) := by
  unfold Exact; prove_s1

theorem D1.nCl : D1 fun (A : ZModel.{u}) (c : Fin 2 → A) => NCl (c 0) (c 1) := by
  unfold NCl; prove_s1

theorem D1.fEq (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) (hl : S1T l) :
    D1 fun A c => FEq (f A c) (g A c) (h A c) (k A c) (l A c) := by
  have h1 : D1 fun A (c : Fin 7 → A) => NCl (c 0) (c 5) :=
    D1.comp (θ := ![_, _]) D1.nCl fun i => by
      fin_cases i <;> [exact S1T.var 0; exact S1T.var 5]
  have h2 : D1 fun A (c : Fin 7 → A) => Exact (c 0) (c 1) (c 6) (c 5) :=
    D1.comp (θ := ![_, _, _, _]) D1.exact fun i => by
      fin_cases i <;> [exact S1T.var 0; exact S1T.var 1; exact S1T.var 6; exact S1T.var 5]
  have h3 : D1 fun A (c : Fin 7 → A) => (c 2 ∈ c 0 ∧ c 3 ∈ c 5 ∧ c 4 ∈ c 5) ∧
      NCl (c 0) (c 5) ∧ Exact (c 0) (c 1) (c 6) (c 5) ∧ opair (c 2) (opair (c 3) (c 4)) ∈ c 6 := by
    prove_s1
  have h4 : D1 fun A (c : Fin 7 → A) => (c 3 ∈ c 5 ∧ c 4 ∈ c 5) ∧
      NCl (c 0) (c 5) ∧ Exact (c 0) (c 1) (c 6) (c 5) ∧
        ¬ (c 2 ∈ c 0 ∧ opair (c 2) (opair (c 3) (c 4)) ∈ c 6) := by
    prove_s1
  refine D1.comp (P := fun A (c : Fin 5 → A) => FEq (c 0) (c 1) (c 2) (c 3) (c 4))
    ⟨(S1.ex (P := fun A c T => ∃ S, (c 2 ∈ c 0 ∧ c 3 ∈ T ∧ c 4 ∈ T) ∧ NCl (c 0) T ∧
      Exact (c 0) (c 1) S T ∧ opair (c 2) (opair (c 3) (c 4)) ∈ S) (.ex h3.pos)).congr ?_,
      (S1.ex (P := fun A c T => ∃ S, (c 3 ∈ T ∧ c 4 ∈ T) ∧ NCl (c 0) T ∧ Exact (c 0) (c 1) S T ∧
        ¬ (c 2 ∈ c 0 ∧ opair (c 2) (opair (c 3) (c 4)) ∈ S)) (.ex h4.pos)).congr ?_⟩
      (θ := ![f, g, h, k, l]) fun i => by fin_cases i <;> assumption
  · intro A c
    constructor
    · intro h
      obtain ⟨T, S, h1, h2, h3, h4⟩ := exists_exact (c 0) (c 1) (c 3) (c 4)
      exact ⟨T, S, ⟨h.mem, h3, h4⟩, h1, h2, (h2.fEq_iff h1 h.mem h3 h4).2 h⟩
    · rintro ⟨T, S, ⟨hp, h3, h4⟩, h1, h2, h⟩
      exact (h2.fEq_iff h1 hp h3 h4).1 h
  · intro A c
    constructor
    · intro h
      obtain ⟨T, S, h1, h2, h3, h4⟩ := exists_exact (c 0) (c 1) (c 3) (c 4)
      exact ⟨T, S, ⟨h3, h4⟩, h1, h2, fun ⟨hp, h5⟩ => h ((h2.fEq_iff h1 hp h3 h4).1 h5)⟩
    · rintro ⟨T, S, ⟨h3, h4⟩, h1, h2, h⟩ h5
      exact h ⟨h5.mem, (h2.fEq_iff h1 h5.mem h3 h4).2 h5⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.fEq ?_ ?_ ?_ ?_ ?_)

theorem fMem_iff {V : Type u} [L.Structure V] [IsZF V] {P R p a b : V} :
    FMem P R p a b ↔ p ∈ P ∧ ∀ q, q ∈ P → Le P R q p → ∃ r, r ∈ P ∧ ∃ d, d ∈ el b ∧ ∃ t, t ∈ P ∧
      Le P R r q ∧ NE P b d t ∧ Le P R r t ∧ FEq P R r a d :=
  and_congr_right fun _ => ⟨fun h q _ hq => let ⟨r, d, t, h1, h2, h3, h4⟩ := h q hq
    ⟨r, h1.1, d, (mem_el h2), t, h2.1, h1, h2, h3, h4⟩, fun h q hq =>
      let ⟨r, _, d, _, t, _, h1, h2, h3, h4⟩ := h q hq.1 hq
      ⟨r, d, t, h1, h2, h3, h4⟩⟩

theorem D1.fMem (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) (hl : S1T l) :
    D1 fun A c => FMem (f A c) (g A c) (h A c) (k A c) (l A c) :=
  D1.comp (P := fun A (c : Fin 5 → A) => FMem (c 0) (c 1) (c 2) (c 3) (c 4))
    (D1.congr (P := fun A (c : Fin 5 → A) => c 2 ∈ c 0 ∧ ∀ q, q ∈ c 0 → Le (c 0) (c 1) q (c 2) →
      ∃ r, r ∈ c 0 ∧ ∃ d, d ∈ el (c 4) ∧ ∃ t, t ∈ c 0 ∧ Le (c 0) (c 1) r q ∧
        NE (c 0) (c 4) d t ∧ Le (c 0) (c 1) r t ∧ FEq (c 0) (c 1) r (c 3) d) (by prove_s1)
          fun _ _ => fMem_iff) (θ := ![f, g, h, k, l]) fun i => by fin_cases i <;> assumption

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.fMem ?_ ?_ ?_ ?_ ?_)

end DerivedModel
