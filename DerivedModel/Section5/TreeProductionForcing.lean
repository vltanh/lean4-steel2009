module

public import DerivedModel.Section5.TreeProductionLevy

/-!
# The complexity of the forcing relation, and the lift of an embedding to a generic extension

* `D1.fEq`, `D1.fMem`: one `Σ₁` formula defines the forcing relation of an atomic formula in all
  models of ZF, and one defines its negation.
* `StrF φ Q`: the relation `Q` between conditions and names is a strong forcing relation for `φ`: it is
  preserved by stronger conditions, and `φ` is true in `V[G]` if and only if `Q` holds for a
  condition in `G`. `exists_strF_delta0`, `exists_strF`: a bounded formula has such a relation that is
  `Σ₁` together with its negation, and a `Σ_k` formula has one that is `Σ_{k+1}`.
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

/-! ### Strong forcing relations -/

/-- `Q` is a strong forcing relation for the formula `φ`. The arguments of `Q` are the poset, a
condition and names for the variables of `φ`. -/
structure StrF {m : ℕ} (φ : L.BoundedFormula Empty m)
    (Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop) : Prop where
  mem : ∀ {A : ZModel.{u}} {P R p : A} {v : Fin m → A}, Q A P R p v → p ∈ P
  mono : ∀ {A : ZModel.{u}} {P R p q : A} {v : Fin m → A}, IsPoset P R → Q A P R p v → Le P R q p →
    Q A P R q v
  congr : ∀ {A : ZModel.{u}} {P R R' p : A} {v : Fin m → A}, Le P R = Le P R' →
    (Q A P R p v ↔ Q A P R' p v)
  truth : ∀ {A : ZModel.{u}} {ℙ : ForcingNotion A} (G : Generic ℙ) (v : Fin m → A),
    φ.Realize Empty.elim (fun i => G.val (v i)) ↔ ∃ p, p ∈ G ∧ Q A ℙ.P ℙ.R p v

theorem snoc_val {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V} (G : Generic ℙ) {m : ℕ}
    (v : Fin m → V) (a : V) : (Fin.snoc (fun i => G.val (v i)) (G.val a) : Fin (m + 1) → G.Ext) =
      fun i => G.val ((Fin.snoc v a : Fin (m + 1) → V) i) :=
  funext fun i => Fin.lastCases (by simp) (fun i => by simp) i

/-- A relation given by one formula at definable functions. -/
theorem UP.dp_app {m : ℕ} {Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop}
    (hQ : UP fun A (c : Fin (3 + m) → A) => Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1))
      (c (Fin.castAdd m 2)) fun i => c (Fin.natAdd 3 i)) {V : Type u} [L.Structure V] [IsZF V]
    {f₁ f₂ f₃ : (Fin n → V) → V} {v : Fin m → (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (hv : ∀ i, DT (v i)) : DP fun c => Q ⟨V⟩ (f₁ c) (f₂ c) (f₃ c) fun i => v i c := by
  refine ((hQ.dp ⟨V⟩).subst (t := Fin.append ![f₁, f₂, f₃] v) fun i => ?_).congr fun c => ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; fin_cases i <;> assumption
    · rw [Fin.append_right]; exact hv i
  · simp only [Fin.append_left, Fin.append_right]; rfl

/-- **Forcing for bounded formulas is `Δ₁`.** -/
theorem exists_strF_delta0 {m : ℕ} {φ : L.BoundedFormula Empty m} (hφ : IsDelta0 φ) :
    ∃ Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop, StrF φ Q ∧
      ∀ {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
        {v : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A}, S1T f → S1T g → S1T h →
          (∀ i, S1T (v i)) → D1 fun A c => Q A (f A c) (g A c) (h A c) fun i => v i A c := by
  have htv : ∀ {n m : ℕ} (s : L.Term (Empty ⊕ Fin m)) {v : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A},
      (∀ i, S1T (v i)) → S1T fun A c => tv s fun i => v i A c := fun s v hv => by
    cases s with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact hv i
    | func f _ => exact f.elim
  -- the relations are definable
  have hd : ∀ {m : ℕ} {Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop},
      (∀ {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
        {v : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A}, S1T f → S1T g → S1T h →
          (∀ i, S1T (v i)) → D1 fun A c => Q A (f A c) (g A c) (h A c) fun i => v i A c) →
      UP fun A (c : Fin (3 + m) → A) => Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1))
        (c (Fin.castAdd m 2)) fun i => c (Fin.natAdd 3 i) := fun h =>
    (h (.var _) (.var _) (.var _) fun i => .var _).pos.up
  induction hφ with
  | falsum =>
    exact ⟨fun _ _ _ _ _ => False, ⟨fun h => h.elim, fun _ h => h.elim, fun _ => Iff.rfl,
      fun G v => ⟨fun h => h.elim, fun ⟨_, _, h⟩ => h.elim⟩⟩, fun _ _ _ _ =>
        .of_d0 ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩⟩
  | equal s t =>
    refine ⟨fun A P R p v => FEq P R p (tv s v) (tv t v), ⟨fun h => h.mem, fun hP h => h.mono hP,
      fun h => ?_, fun G v => ?_⟩, fun hf hg hh hv => D1.fEq hf hg hh (htv s hv) (htv t hv)⟩
    · simp only [FEq, Bisim, Match, h]
    · change _ = _ ↔ _
      rw [G.tv_val, G.tv_val, G.val_eq]
  | mem s t =>
    refine ⟨fun A P R p v => FMem P R p (tv s v) (tv t v), ⟨fun h => h.1, fun hP h => h.mono hP,
      fun h => ?_, fun G v => ?_⟩, fun hf hg hh hv => D1.fMem hf hg hh (htv s hv) (htv t hv)⟩
    · simp only [FMem, FEq, Bisim, Match, h]
    · rw [realize_memF, G.tv_val, G.tv_val, G.val_mem_val]
  | @imp m φ ψ _ _ ih ih' =>
    obtain ⟨Q, hQ, h1⟩ := ih
    obtain ⟨Q', hQ', h1'⟩ := ih'
    refine ⟨fun A P R p v => p ∈ P ∧ ∀ q, q ∈ P → Le P R q p → Q A P R q v →
      ∃ r, r ∈ P ∧ Le P R r q ∧ Q' A P R r v, ⟨fun h => h.1, fun hP h hq => ⟨hq.1, fun r hr hrq =>
        h.2 r hr (hP.trans hrq hq)⟩, fun h => ?_, fun {A ℙ} G v => ?_⟩, fun hf hg hh hv => ?_⟩
    · simp only [hQ.congr h, hQ'.congr h, h]
    · have hQd := fun {n} {f : (Fin n → A) → A} (hf : DT f) =>
        UP.dp_app (hd h1) (.const ℙ.P) (.const ℙ.R) hf fun i => .const (v i)
      have hQd' := fun {n} {f : (Fin n → A) → A} (hf : DT f) =>
        UP.dp_app (hd h1') (.const ℙ.P) (.const ℙ.R) hf fun i => .const (v i)
      rw [BoundedFormula.realize_imp, hQ.truth, hQ'.truth]
      have hP := ℙ.isPoset
      constructor
      · intro h
        obtain ⟨p, hp, h2 | ⟨h2, h3⟩⟩ := G.meets' (D := fun p => (p ∈ ℙ.P ∧ ∀ q, q ∈ ℙ.P →
          Le ℙ.P ℙ.R q p → Q A ℙ.P ℙ.R q v → ∃ r, r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r q ∧ Q' A ℙ.P ℙ.R r v) ∨
            (Q A ℙ.P ℙ.R p v ∧ ∀ r, Le ℙ.P ℙ.R r p → ¬ Q' A ℙ.P ℙ.R r v))
              (by prove_def) fun p hp => by
          by_cases h' : ∀ q, q ∈ ℙ.P → Le ℙ.P ℙ.R q p → Q A ℙ.P ℙ.R q v →
            ∃ r, r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r q ∧ Q' A ℙ.P ℙ.R r v
          · exact ⟨p, hP.refl hp, .inl ⟨hp, h'⟩⟩
          · push Not at h'
            obtain ⟨q, _, h3, h4, h5⟩ := h'
            exact ⟨q, h3, .inr ⟨h4, fun r hr => h5 r hr.1 hr⟩⟩
        · exact ⟨p, hp, h2⟩
        · obtain ⟨q, hq, h4⟩ := h ⟨p, hp, h2⟩
          obtain ⟨r, -, h5, h6⟩ := G.dir hp hq
          exact (h3 r h5 (hQ'.mono hP h4 h6)).elim
      · rintro ⟨p, hp, -, h⟩ ⟨q, hq, h2⟩
        obtain ⟨r, hr, h3, h4⟩ := G.dir hp hq
        obtain ⟨t, ht, -, h5⟩ := G.meets_below (D := fun t => Q' A ℙ.P ℙ.R t v) (hQd' (.var 0)) hr
          fun t ht => by
          obtain ⟨w, -, h6, h7⟩ := h t ht.1 (hP.trans ht h3) (hQ.mono hP h2 (hP.trans ht h4))
          exact ⟨w, h6, h7⟩
        exact ⟨t, ht, h5⟩
    · have hf1 := hf.comp_init
      have hg1 := hg.comp_init
      have hh1 := hh.comp_init
      have hf2 := hf1.comp_init
      have hg2 := hg1.comp_init
      have hv1 := fun i => (hv i).comp_init
      have hv2 := fun i => (hv1 i).comp_init
      have h2 := h1 hf1 hg1 (.var (Fin.last _)) hv1
      have h3 := h1' hf2 hg2 (.var (Fin.last _)) hv2
      prove_s1
  | @ball m i φ _ ih =>
    obtain ⟨Q, hQ, h1⟩ := ih
    refine ⟨fun A P R p v => p ∈ P ∧ ∀ c, c ∈ el (v i) → ∀ s, s ∈ P → NE P (v i) c s →
      ∀ q, q ∈ P → Le P R q p → Le P R q s → ∃ r, r ∈ P ∧ Le P R r q ∧ Q A P R r (Fin.snoc v c),
        ⟨fun h => h.1, fun hP h hq => ⟨hq.1, fun c hc s hs h2 r hr h3 =>
          h.2 c hc s hs h2 r hr (hP.trans h3 hq)⟩, fun h => ?_, fun {A ℙ} G v => ?_⟩,
          fun hf hg hh hv => ?_⟩
    · simp only [hQ.congr h, h]
    · have hQd := fun {n} {f g : (Fin n → A) → A} (hf : DT f) (hg : DT g) =>
        (UP.dp_app (v := Fin.snoc (α := fun _ => (Fin n → A) → A) (fun i _ => v i) g) (hd h1)
          (.const ℙ.P) (.const ℙ.R) hf (Fin.lastCases (by simpa using hg)
            fun i => by simpa using DT.const (v i))).congr
          (Q := fun c => Q A ℙ.P ℙ.R (f c) (Fin.snoc v (g c))) fun c => iff_of_eq (congrArg _
            (funext fun i => Fin.lastCases (by simp) (fun i => by simp) i))
      have hP := ℙ.isPoset
      have h2 : ((∀' ((Term.var (Sum.inr (Fin.last m)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ φ)) :
          L.BoundedFormula Empty m).Realize Empty.elim (fun i => G.val (v i)) ↔
            ∀ x, x ∈ G.val (v i) → φ.Realize Empty.elim (Fin.snoc (fun i => G.val (v i)) x) := by
        rw [BoundedFormula.realize_all]
        refine forall_congr' fun x => ?_
        rw [BoundedFormula.realize_imp, realize_memF]
        simp
      rw [h2]
      constructor
      · intro h
        obtain ⟨p, hp, h3 | ⟨c, s, h3, h4, h5⟩⟩ := G.meets' (D := fun p => (p ∈ ℙ.P ∧
          ∀ c, c ∈ el (v i) → ∀ s, s ∈ ℙ.P → NE ℙ.P (v i) c s → ∀ q, q ∈ ℙ.P → Le ℙ.P ℙ.R q p →
            Le ℙ.P ℙ.R q s → ∃ r, r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r q ∧ Q A ℙ.P ℙ.R r (Fin.snoc v c)) ∨
          ∃ c s, NE ℙ.P (v i) c s ∧ Le ℙ.P ℙ.R p s ∧
            ∀ r, Le ℙ.P ℙ.R r p → ¬ Q A ℙ.P ℙ.R r (Fin.snoc v c)) (by prove_def) fun p hp => by
          by_cases h' : ∀ c, c ∈ el (v i) → ∀ s, s ∈ ℙ.P → NE ℙ.P (v i) c s → ∀ q, q ∈ ℙ.P →
            Le ℙ.P ℙ.R q p → Le ℙ.P ℙ.R q s →
              ∃ r, r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r q ∧ Q A ℙ.P ℙ.R r (Fin.snoc v c)
          · exact ⟨p, hP.refl hp, .inl ⟨hp, h'⟩⟩
          · push Not at h'
            obtain ⟨c, _, s, _, h3, q, _, h4, h5, h6⟩ := h'
            exact ⟨q, h4, .inr ⟨c, s, h3, h5, fun r hr => h6 r hr.1 hr⟩⟩
        · exact ⟨p, hp, h3⟩
        · have h6 := h (G.val c) (G.mem_val.2 ⟨c, s, h3, G.up hp h4, rfl⟩)
          rw [snoc_val, hQ.truth] at h6
          obtain ⟨q, hq, h6⟩ := h6
          obtain ⟨r, -, h7, h8⟩ := G.dir hp hq
          exact (h5 r h7 (hQ.mono hP h6 h8)).elim
      · rintro ⟨p, hp, -, h⟩ x hx
        obtain ⟨c, s, h3, hs, rfl⟩ := G.mem_val.1 hx
        rw [snoc_val, hQ.truth]
        obtain ⟨q, hq, h4, h5⟩ := G.dir hp hs
        obtain ⟨t, ht, -, h6⟩ := G.meets_below (D := fun t => Q A ℙ.P ℙ.R t (Fin.snoc v c))
          (hQd (.var 0) (.const c)) hq fun t ht => by
          obtain ⟨w, -, h6, h7⟩ := h c (mem_el h3) s h3.1 h3 t ht.1 (hP.trans ht h4) (hP.trans ht h5)
          exact ⟨w, h6, h7⟩
        exact ⟨t, ht, h6⟩
    · rename_i n f g h v
      have hf1 := hf.comp_init
      have hf2 := hf1.comp_init
      have hf3 := hf2.comp_init
      have hf4 := hf3.comp_init
      have hg1 := hg.comp_init
      have hg3 := hg1.comp_init.comp_init
      have hg4 := hg3.comp_init
      have hh3 := hh.comp_init.comp_init.comp_init
      have hvi := hv i
      have hvi2 := hvi.comp_init.comp_init
      have hv4 := fun i => (hv i).comp_init.comp_init.comp_init.comp_init
      have h2 := (h1 (v := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 4) → A) → A)
        (fun i A c => v i A (Fin.init (Fin.init (Fin.init (Fin.init c)))))
          fun A c => c (Fin.last n).castSucc.castSucc.castSucc) hf4 hg4 (.var (Fin.last _))
            (Fin.lastCases (by simpa using S1T.var _) fun i => by simpa using hv4 i)).congr
          (Q := fun A c => Q A (f A (Fin.init (Fin.init (Fin.init (Fin.init c)))))
            (g A (Fin.init (Fin.init (Fin.init (Fin.init c))))) (c (Fin.last _))
              (Fin.snoc (fun i => v i A (Fin.init (Fin.init (Fin.init (Fin.init c)))))
                (c (Fin.last n).castSucc.castSucc.castSucc))) fun A c =>
          iff_of_eq (congrArg _ (funext fun i => Fin.lastCases (by simp) (fun i => by simp) i))
      prove_s1

theorem UP.of_sf {k n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : SF k P) : UP P :=
  let ⟨φ, _, h⟩ := h; ⟨φ, h⟩

/-- A strong forcing relation of a `Σ_k` formula that is `Σ_{k+1}`. -/
theorem exists_strF {k m : ℕ} {φ : L.BoundedFormula Empty m} (hφ : IsSigmaF k φ) :
    ∃ Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop, StrF φ Q ∧
      SF (k + 1) fun A (c : Fin (3 + m) → A) => Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1))
        (c (Fin.castAdd m 2)) fun i => c (Fin.natAdd 3 i) := by
  induction hφ with
  | @zero m φ h =>
    obtain ⟨Q, hQ, h1⟩ := exists_strF_delta0 h
    exact ⟨Q, hQ, .of_s1 (h1 (.var _) (.var _) (.var _) fun i => .var _).pos⟩
  | @neg k m φ _ ih =>
    obtain ⟨Q, hQ, h1⟩ := ih
    refine ⟨fun A P R p v => p ∈ P ∧ ∀ q, Le P R q p → ¬ Q A P R q v, ⟨fun h => h.1,
      fun hP h hq => ⟨hq.1, fun r hr => h.2 r (hP.trans hr hq)⟩, fun h => ?_, fun {A ℙ} G v => ?_⟩, ?_⟩
    · simp only [hQ.congr h, h]
    · have hQd := fun {n} {f : (Fin n → A) → A} (hf : DT f) =>
        UP.dp_app (UP.of_sf h1) (.const ℙ.P) (.const ℙ.R) hf fun i => .const (v i)
      have hP := ℙ.isPoset
      rw [BoundedFormula.realize_not, hQ.truth]
      constructor
      · intro h
        obtain ⟨p, hp, h2 | h2⟩ := G.meets' (D := fun p => Q A ℙ.P ℙ.R p v ∨
          (p ∈ ℙ.P ∧ ∀ q, Le ℙ.P ℙ.R q p → ¬ Q A ℙ.P ℙ.R q v)) (by prove_def) fun p hp => by
          by_cases h' : ∀ q, Le ℙ.P ℙ.R q p → ¬ Q A ℙ.P ℙ.R q v
          · exact ⟨p, hP.refl hp, .inr ⟨hp, h'⟩⟩
          · push Not at h'
            obtain ⟨q, h3, h4⟩ := h'
            exact ⟨q, h3, .inl h4⟩
        · exact (h ⟨p, hp, h2⟩).elim
        · exact ⟨p, hp, h2⟩
      · rintro ⟨p, hp, -, h⟩ ⟨q, hq, h2⟩
        obtain ⟨r, -, h3, h4⟩ := G.dir hp hq
        exact h r h3 (hQ.mono hP h2 h4)
    · have h2 : SF (k + 1) fun A (c : Fin (3 + m) → A) => ∃ q, Le (c (Fin.castAdd m 0))
          (c (Fin.castAdd m 1)) q (c (Fin.castAdd m 2)) ∧ Q A (c (Fin.castAdd m 0))
            (c (Fin.castAdd m 1)) q fun i => c (Fin.natAdd 3 i) := by
        refine SF.ex (P := fun A c q => Le (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q
          (c (Fin.castAdd m 2)) ∧ Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q fun i =>
            c (Fin.natAdd 3 i)) (.and ?_ ?_)
        · exact (SF.of_s1 (D1.le (f := fun A c => c (Fin.castAdd m 0).castSucc)
            (g := fun A c => c (Fin.castAdd m 1).castSucc) (h := fun A c => c (Fin.last _))
            (k := fun A c => c (Fin.castAdd m 2).castSucc) (.var _) (.var _) (.var _)
              (.var _)).pos).mono (by omega)
        · refine (h1.rename (Fin.addCases ![(Fin.castAdd m 0).castSucc, (Fin.castAdd m 1).castSucc,
            Fin.last _] fun i => (Fin.natAdd 3 i).castSucc)).congr fun A c => iff_of_eq ?_
          simp [Fin.init]
      refine ((SF.of_s1 (D1.mem (.var _) (.var _)).pos |>.mono (by omega)).and h2.not).congr
        fun A c => and_congr_right fun _ => ?_
      simp only [not_exists, not_and]
  | @ex k m φ _ ih =>
    obtain ⟨Q, hQ, h1⟩ := ih
    refine ⟨fun A P R p v => ∃ a, Q A P R p (Fin.snoc v a), ⟨fun ⟨a, h⟩ => hQ.mem h,
      fun hP ⟨a, h⟩ hq => ⟨a, hQ.mono hP h hq⟩, fun h => exists_congr fun a => hQ.congr h,
        fun {A ℙ} G v => ?_⟩, SF.ex (P := fun A c a => Q A (c (Fin.castAdd m 0))
          (c (Fin.castAdd m 1)) (c (Fin.castAdd m 2)) (Fin.snoc (fun i => c (Fin.natAdd 3 i)) a))
            (h1.congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_)))⟩
    · rw [BoundedFormula.realize_ex]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨a, rfl⟩ := G.val_surjective x
        rw [snoc_val, hQ.truth] at hx
        obtain ⟨p, hp, h⟩ := hx
        exact ⟨p, hp, a, h⟩
      · rintro ⟨p, hp, a, h⟩
        exact ⟨G.val a, by rw [snoc_val, hQ.truth]; exact ⟨p, hp, h⟩⟩
    · exact Fin.lastCases (by simp) (fun i => by simp; rfl) i

/-! ### The lift of an embedding to a generic extension -/

section Lift

variable {V : Type u} [L.Structure V] [IsZF V] {n k m : ℕ} {M σ : V}

namespace SigmaElem

/-- The set of the values of the names in `M` is transitive. -/
theorem isTrans_sExt (h : SigmaElem n M σ) (hn : 1 ≤ n) (hM : IsTrans M) {ℙ : ForcingNotion V}
    (G : Generic ℙ) : IsTrans (G.sExt M) := fun x hx y hy => by
  obtain ⟨a, ha, rfl⟩ := G.mem_sExt.1 hx
  obtain ⟨c, s, h1, -, rfl⟩ := G.mem_val.1 hy
  have h2 : el a ∈ M := (h.s1t hn hM (f := fun _ c => el (c 0)) (S1T.el (.var 0)) (c := ![a])
    fun i => by fin_cases i; exact ha).1
  exact G.mem_sExt.2 ⟨c, hM _ h2 _ (mem_el h1), rfl⟩

/-- **The lift.** Let `σ : M → V` be `Σ_n`-elementary, `ℙ ∈ M` a poset whose set of conditions and
whose conditions are fixed by `σ`, such that `σ` preserves its order, and `G` a `V`-generic filter on
`ℙ`. The map `a_G ↦ σ(a)_G` from `M[G]` to `V[G]`
preserves `Σ_k` formulas for `k < n`. -/
theorem lift (h : SigmaElem n M σ) (hM : IsTrans M) {ℙ : ForcingNotion V} (G : Generic ℙ)
    (hP : ℙ.P ∈ M) (hR : ℙ.R ∈ M) (hσP : app σ ℙ.P = ℙ.P) (hσR : Le ℙ.P (app σ ℙ.R) = Le ℙ.P ℙ.R)
    (hσp : ∀ p, p ∈ ℙ.P → app σ p = p) {φ : L.BoundedFormula Empty m} (hφ : IsSigmaF k φ)
    (hk : k + 1 ≤ n) {v : Fin m → V} (hv : ∀ i, v i ∈ M) :
    RIn (G.sExt M) φ (fun i => G.val (v i)) ↔
      φ.Realize Empty.elim fun i => G.val (app σ (v i)) := by
  have hT : IsTrans (G.sExt M) := h.isTrans_sExt (by omega) hM G
  -- the arguments of a strong forcing relation
  have hc : ∀ {m : ℕ} {v : Fin m → V} {p : V}, (∀ i, v i ∈ M) → p ∈ ℙ.P →
      ∀ i, (Fin.append ![ℙ.P, ℙ.R, p] v : Fin (3 + m) → V) i ∈ M := fun hv hp => by
    refine Fin.addCases (fun i => ?_) fun i => by rw [Fin.append_right]; exact hv i
    rw [Fin.append_left]; fin_cases i
    · exact hP
    · exact hR
    · exact hM _ hP _ hp
  have hσc : ∀ {m : ℕ} {v : Fin m → V} {p : V}, p ∈ ℙ.P →
      (fun i => app σ ((Fin.append ![ℙ.P, ℙ.R, p] v : Fin (3 + m) → V) i)) =
        Fin.append ![ℙ.P, app σ ℙ.R, p] fun i => app σ (v i) := fun hp => by
    refine funext (Fin.addCases (fun i => ?_) fun i => by simp only [Fin.append_right])
    simp only [Fin.append_left]; fin_cases i
    · exact hσP
    · rfl
    · exact hσp _ hp
  induction hφ with
  | @zero m φ hφ =>
    obtain ⟨Q, hQ, h1⟩ := exists_strF_delta0 hφ
    rw [rIn_iff_of_delta0 hT hφ fun i => G.mem_sExt.2 ⟨_, hv i, rfl⟩]
    refine (hQ.truth (A := ⟨V⟩) G v).trans (Iff.trans ?_ (hQ.truth (A := ⟨V⟩) G _).symm)
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have h2 := h.d1 (by omega) hM (h1 (f := fun _ c => c (Fin.castAdd m 0))
      (g := fun _ c => c (Fin.castAdd m 1)) (h := fun _ c => c (Fin.castAdd m 2))
        (v := fun i _ c => c (Fin.natAdd 3 i)) (.var _) (.var _) (.var _) fun i => .var _)
          (hc hv (G.mem_P hp))
    rw [hσc (G.mem_P hp)] at h2
    simp only [Fin.append_left, Fin.append_right] at h2
    exact h2.symm.trans (hQ.congr (A := ⟨V⟩) hσR)
  | @neg k m φ _ ih =>
    exact not_congr (ih (by omega) hv)
  | @ex k m φ hφ ih =>
    rw [rIn_ex, BoundedFormula.realize_ex]
    have hs : ∀ a, a ∈ M → ∀ i, (Fin.snoc v a : Fin (m + 1) → V) i ∈ M := fun a ha =>
      Fin.lastCases (by simpa using ha) fun i => by simpa using hv i
    have hσs : ∀ a, (fun i => app σ ((Fin.snoc v a : Fin (m + 1) → V) i)) =
        Fin.snoc (fun i => app σ (v i)) (app σ a) := fun a =>
      funext (Fin.lastCases (by simp) fun i => by simp)
    constructor
    · rintro ⟨x, hx, h1⟩
      obtain ⟨a, ha, rfl⟩ := G.mem_sExt.1 hx
      rw [snoc_val] at h1
      have h2 := (ih hk (hs a ha)).1 h1
      refine ⟨G.val (app σ a), ?_⟩
      rw [snoc_val, ← hσs]; exact h2
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := G.val_surjective x
      obtain ⟨Q, hQ, ψ, hψ, h1⟩ := exists_strF.{u} hφ
      rw [snoc_val] at hx
      obtain ⟨(p : V), hp, h2⟩ := (hQ.truth (A := ⟨V⟩) G _).1 hx
      have hp' := G.mem_P hp
      have hψQ : ∀ (R : V) (w : Fin m → V) (b : V), Q ⟨V⟩ ℙ.P R p (Fin.snoc w b) ↔
          ψ.Realize Empty.elim (Fin.snoc (Fin.append ![ℙ.P, R, p] w) b : Fin (3 + m + 1) → V) :=
            fun R w b => by
        refine Iff.trans (iff_of_eq ?_)
          (h1 ⟨V⟩ (Fin.snoc (Fin.append ![ℙ.P, R, p] w) b : Fin (3 + m + 1) → V))
        have h3 : ∀ j : Fin 3, (Fin.snoc (Fin.append ![ℙ.P, R, p] w) b : Fin (3 + m + 1) → V)
            (Fin.castAdd (m + 1) j) = ![ℙ.P, R, p] j := fun j =>
          (Fin.snoc_castSucc (α := fun _ => V) _ _ (Fin.castAdd m j)).trans (Fin.append_left _ _ j)
        have h4 : (fun i : Fin (m + 1) => (Fin.snoc (Fin.append ![ℙ.P, R, p] w) b :
            Fin (3 + m + 1) → V) (Fin.natAdd 3 i)) = Fin.snoc w b := funext (Fin.lastCases
          ((Fin.snoc_last (α := fun _ => V) _ _).trans (Fin.snoc_last (α := fun _ => V) _ _).symm)
            fun i => ((Fin.snoc_castSucc (α := fun _ => V) _ _ (Fin.natAdd 3 i)).trans
              (Fin.append_right _ _ i)).trans (Fin.snoc_castSucc (α := fun _ => V) _ _ i).symm)
        change _ = Q ⟨V⟩ ((Fin.snoc (Fin.append ![ℙ.P, R, p] w) b : Fin (3 + m + 1) → V)
          (Fin.castAdd (m + 1) 0)) _ _ _
        rw [h3 0, h3 1, h3 2, h4]; rfl
      -- a name for a witness in `M`
      have h3 : (∃' ψ).Realize Empty.elim fun i =>
          app σ ((Fin.append ![ℙ.P, ℙ.R, p] v : Fin (3 + m) → V) i) := by
        rw [BoundedFormula.realize_ex]
        refine ⟨a, ?_⟩
        refine (iff_of_eq (congrArg (fun w => ψ.Realize Empty.elim (Fin.snoc w a : Fin (3 + m + 1) → V))
          (hσc (v := v) hp'))).2 ((hψQ _ _ _).1 ((hQ.congr (A := ⟨V⟩) hσR).2 h2))
      obtain ⟨b, hb, h4⟩ := rIn_ex.1 ((h.realize hk (.ex hψ) (hc hv hp')).2 h3)
      have h5 := ((h.realize hk hψ (Fin.lastCases (by simpa using hb) fun i => by
        simpa using hc hv hp' i)).1 h4)
      refine ⟨G.val b, G.mem_sExt.2 ⟨b, hb, rfl⟩, ?_⟩
      rw [snoc_val]
      refine (ih hk (hs b hb)).2 ?_
      refine (iff_of_eq (congrArg (fun w : Fin (m + 1) → V => φ.Realize Empty.elim fun i => G.val (w i))
        (hσs b))).2 ((hQ.truth (A := ⟨V⟩) G _).2 ⟨p, hp, ?_⟩)
      have h6 : (fun i => app σ ((Fin.snoc (Fin.append ![ℙ.P, ℙ.R, p] v) b :
          Fin (3 + m + 1) → V) i)) = Fin.snoc (Fin.append ![ℙ.P, app σ ℙ.R, p] fun i => app σ (v i))
            (app σ b) := by
        rw [← hσc (v := v) hp']
        exact funext (Fin.lastCases (by simp) fun i => by simp)
      exact (hQ.congr (A := ⟨V⟩) hσR).1 ((hψQ _ _ _).2 (h6 ▸ h5))

end SigmaElem

end Lift

end DerivedModel
