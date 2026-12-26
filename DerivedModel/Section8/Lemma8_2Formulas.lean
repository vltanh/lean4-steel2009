module

public import DerivedModel.Section8.Defs
public import DerivedModel.Section8.Lemma8_2Counterexample
public import DerivedModel.Section8.Lemma8_3Formulas

/-!
# Formulas over the hereditarily countable sets with coded predicates

This file supports Lemma 8.2 of J. R. Steel, *The derived model theorem*.

* `glB A C`: the set of reals with the sections `A` and `C` (`secR_glB_zero`, `secR_glB_one`), and
  `scs_glB`: it is Suslin and co-Suslin if `A` and `C` are.
* `HP.subst`: in a formula over the hereditarily countable sets the predicates can be replaced by
  definable ones. `HP.mem_secR`: the sections of a predicate are definable, so that they can be
  substituted. `exists_pair_formula`: two predicates can be replaced by the sections of one.
* `SCSReflection`: the hypothesis of Lemma 8.2. `SCSReflection.at_real`: the reflection for a
  formula with a free variable for a real `x`, from the reflection for the parameter `glB A {x}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Two sets of reals coded by one -/

section Glue

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A C w x : V}

/-- The set of the reals `w` with `odd w ∈ A` if `w` begins with `0`, and `odd w ∈ C` otherwise. -/
noncomputable def glB (A C : V) : V := sep (Rl V) fun w =>
  (app w ∅ = ∅ ∧ SetModel.odd w ∈ A) ∨ (app w ∅ ≠ ∅ ∧ SetModel.odd w ∈ C)

@[defn] protected theorem DT.glB {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => glB (f c) (g c) := by unfold DerivedModel.glB; prove_def

@[defnu] protected theorem UT.glB {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) :
    UT fun A c => glB (f A c) (g A c) := by unfold DerivedModel.glB; prove_up

theorem mem_glB : w ∈ glB A C ↔ w ∈ Rl V ∧
    ((app w ∅ = ∅ ∧ SetModel.odd w ∈ A) ∨ (app w ∅ ≠ ∅ ∧ SetModel.odd w ∈ C)) := mem_sep

theorem glB_subset : glB A C ⊆ Rl V := fun _ h => (mem_glB.1 h).1

theorem app_jn_empty {a y : V} (ha : a ∈ Rl V) (hy : y ∈ Rl V) : app (jn a y) ∅ = app a ∅ := by
  have h := app_jn_dbl ha hy (empty_mem_omega (V := V))
  rwa [dbl_empty] at h

theorem jn_mem_glB {i y : V} (hi : i ∈ (omega : V)) (hy : y ∈ Rl V) :
    jn (cstR i) y ∈ glB A C ↔ (i = ∅ ∧ y ∈ A) ∨ (i ≠ ∅ ∧ y ∈ C) := by
  rw [mem_glB, and_iff_right (jn_mem (cstR_mem hi) hy), app_jn_empty (cstR_mem hi) hy,
    app_cstR empty_mem_omega,
    odd_jn (cstR_mem hi) hy]

theorem secR_glB_zero (hA : A ⊆ Rl V) : DerivedModel.secR (glB A C) (num 0) = A :=
    SetModel.ext fun y => by
  rw [DerivedModel.secR, mem_sep]
  constructor
  · rintro ⟨hy, h⟩
    exact ((jn_mem_glB (num_mem_omega 0) hy).1 h).elim (fun h => h.2) fun h => absurd rfl h.1
  · exact fun hy => ⟨hA y hy, (jn_mem_glB (num_mem_omega 0) (hA y hy)).2 (.inl ⟨rfl, hy⟩)⟩

theorem secR_glB_one (hC : C ⊆ Rl V) : DerivedModel.secR (glB A C) (num 1) = C :=
    SetModel.ext fun y => by
  have h1 : (num 1 : V) ≠ ∅ := succ_ne_empty _
  rw [DerivedModel.secR, mem_sep]
  constructor
  · rintro ⟨hy, h⟩
    exact ((jn_mem_glB (num_mem_omega 1) hy).1 h).elim (fun h => absurd h.1 h1) fun h => h.2
  · exact fun hy => ⟨hC y hy, (jn_mem_glB (num_mem_omega 1) (hC y hy)).2 (.inr ⟨h1, hy⟩)⟩

theorem secR_glB (hA : A ⊆ Rl V) (hC : C ⊆ Rl V) :
    (fun i : Fin 2 => DerivedModel.secR (glB A C) (num i)) = ![A, C] := funext fun i => by
  fin_cases i
  · exact secR_glB_zero hA
  · exact secR_glB_one hC

/-- The set `glB A C` is Suslin and co-Suslin if `A` and `C` are. -/
theorem scs_glB (hA : SCS A) (hC : SCS C) : SCS (glB A C) := by
  have hO : IsOpenR (sep (Rl V) fun w => app w ∅ = ∅) := isOpenR_sep fun v hv h =>
    ⟨succ ∅, succ_mem_omega empty_mem_omega, fun w hw h1 => by
      have h2 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
      have h3 := mem_omega_subset (succ_mem_omega (empty_mem_omega (V := V)))
      change app w ∅ = ∅
      rw [← (mem_Rl.1 hw).app_rst h3 h2, h1, (mem_Rl.1 hv).app_rst h3 h2, h]⟩
  rw [show glB A C = (sep (Rl V) (fun w => app w ∅ = ∅) ∩ SetModel.pre (Rl V) (lam (Rl V) fun x =>
    SetModel.odd x) A) ∪
    ((Rl V \ sep (Rl V) (fun w => app w ∅ = ∅)) ∩ SetModel.pre (Rl V) (lam (Rl V) fun x =>
      SetModel.odd x) C) from
      SetModel.ext fun w => ?_]
  · exact (hO.scs.inter (hA.pre isCts_odd)).union (hO.scs.compl.inter (hC.pre isCts_odd))
  · rw [mem_glB, mem_union, mem_inter, mem_inter, mem_sdiff, mem_sep, mem_pre, mem_pre]
    by_cases hw : w ∈ Rl V
    · rw [app_lam hw]; tauto
    · tauto

end Glue

/-! ### Substitution for the predicates -/

section Subst

variable {k k' n : ℕ}

/-- **Substitution**, with a renaming of the free variables. If the predicates of a formula are
replaced by definable ones, the result is definable. -/
theorem HP.subst_var (φ : (LP k).BoundedFormula Empty n) (S : ∀ A : ZModel.{u}, (Fin k' →
    A) → Fin k → A)
    (hS : ∀ (i : Fin k) {m : ℕ} (j : Fin m), HP fun A (E : Fin k' → A) (c : Fin m → HC A) =>
      (c j).1 ∈ S A E i) :
    ∀ {m : ℕ} (r : Fin n → Fin m), HP fun A (E : Fin k' → A) (c : Fin m → HC A) =>
      HCSat (S A E) φ fun i => c (r i) := by
  induction φ with
  | falsum => exact fun _ => .false
  | equal s t =>
    match s, t with
    | .var (.inr i), .var (.inr j) =>
        exact fun {_} r => (HP.eq (r i) (r j)).congr fun A E c => Subtype.ext_iff
  | rel R ts =>
    cases R with
    | mem =>
      match h0 : ts 0, h1 : ts 1 with
      | .var (.inr i), .var (.inr j) =>
          exact fun {_} r => (HP.mem (r i) (r j)).congr fun A E c => hcSat_mem h0 h1
    | pred p =>
      match h0 : ts 0 with
      | .var (.inr i) => exact fun {_} r => (hS p (r i)).congr fun A E c => hcSat_pred h0
  | imp φ ψ ih ih' => exact fun r => (ih r).imp (ih' r)
  | @all n φ ih =>
    intro m r
    refine (HP.all (P := fun A E c x => HCSat (S A E) φ (Fin.snoc (fun i => c (r i)) x))
      ((ih (Fin.snoc (fun i => (r i).castSucc) (Fin.last m) : Fin (n + 1) → Fin (m + 1))).congr
        fun A E c => ?_)).congr
      fun A E c => Iff.rfl
    exact iff_of_eq (congrArg _ (funext (Fin.lastCases (by simp) fun i => by simp [Fin.init])))

/-- **Substitution.** If the predicates of a formula are replaced by definable ones, the result is
definable. -/
theorem HP.subst (φ : (LP k).BoundedFormula Empty n) (S : ∀ A : ZModel.{u}, (Fin k' →
    A) → Fin k → A)
    (hS : ∀ (i : Fin k) {m : ℕ} (j : Fin m), HP fun A (E : Fin k' → A) (c : Fin m → HC A) =>
      (c j).1 ∈ S A E i) :
    HP fun A (E : Fin k' → A) (c : Fin n → HC A) => HCSat (S A E) φ c := HP.subst_var φ S hS id

/-- Membership in a section of a predicate. -/
theorem HP.mem_secR (p : Fin k) (i : ℕ) (j : Fin n) : HP fun A (E : Fin k → A) (c : Fin n → HC A) =>
    (c j).1 ∈ DerivedModel.secR (E p) (num i) := by
  obtain ⟨ψ, hψ⟩ : UR fun A E (c : Fin 1 → A) => jn (cstR (num i)) (c 0) ∈ E := by prove_ur
  refine HP.congr (P := fun A (E : Fin k → A) (c : Fin n → HC A) => ∃ w : HC A, w.1 = omega ∧
    IsFunc (c j).1 w.1 w.1 ∧ DerivedModel.realH w.1 (E p) ψ fun _ => c j)
    (.ex (.and (.of_d0 (.isOmega ⟨Fin.last n, fun _ _ => rfl⟩))
      (.and (.isFunc j.castSucc (Fin.last n))
      (.realH p ψ (Fin.last n) fun _ => j.castSucc)))) fun A E c => ?_
  have h1 : (c j).1 ∈ Rl A → (DerivedModel.realH omega (E p) ψ (fun _ => c j) ↔
      jn (cstR (num i)) (c j).1 ∈ E p) := fun h =>
    (realH_iff ψ fun _ => h).trans (hψ A (E p) (fun _ => (c j).1) fun _ => h).symm
  rw [DerivedModel.secR, mem_sep]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨⟨omega, isHC_omega⟩, rfl, mem_Rl.1 h2, (h1 h2).2 h3⟩
  · rintro ⟨w, hw, h2, h3⟩
    rw [hw] at h2 h3
    exact ⟨mem_Rl.2 h2, (h1 (mem_Rl.2 h2)).1 h3⟩

/-- **A pair of predicates as one.** For a sentence with the predicates `P`, `B` and `C` there is a
formula with the predicates `P` and `D` that says, at any real, that the sentence is true for the
two sections of `D`. -/
theorem exists_pair_formula (φ : (LP 3).BoundedFormula Empty 0) : ∃ χ :
    (LP 2).BoundedFormula Empty 1,
    ∀ (A : ZModel.{u}) (P D x : A), x ∈ Rl A → (HCSatR ![P, D] χ ![x] ↔
      HCSat ![P, DerivedModel.secR D (num 0), DerivedModel.secR D (num 1)] φ ![]) := by
  obtain ⟨χ, hχ⟩ := HP.subst_var.{u} φ
    (fun A (E : Fin 2 → A) => ![E 0, DerivedModel.secR (E 1) (num 0),
      DerivedModel.secR (E 1) (num 1)])
    (fun i {m} j => by
      fin_cases i
      exacts [.pred 0 j, .mem_secR 1 0 j, .mem_secR 1 1 j]) (Fin.elim0 : Fin 0 → Fin 1)
  refine ⟨χ, fun A P D x hx => ?_⟩
  have h1 : ∀ c : Fin 1 → HC A, HCSat ![P, D] χ c ↔
      HCSat ![P, DerivedModel.secR D (num 0), DerivedModel.secR D (num 1)] φ ![] := fun c =>
    (hχ A ![P, D] c).symm.trans (iff_of_eq (congrArg _ (funext fun i => i.elim0)))
  exact ⟨fun ⟨c, _, h⟩ => (h1 c).1 h, fun h =>
    ⟨fun _ => ⟨x, isHC_of_real hx⟩, fun i => by fin_cases i; rfl, (h1 _).2 h⟩⟩

end Subst

/-! ### The reflection hypothesis -/

section Reflection

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The hypothesis of Lemma 8.2: if `A` is Suslin and co-Suslin and there is a set `B` of reals with
`(HC, ∈, A, B) ⊨ φ`, then there is a Suslin and co-Suslin one. -/
def SCSReflection (W : Type u) [L.Structure W] [IsZF W] : Prop :=
  ∀ (φ : (LP 2).BoundedFormula Empty 0) (A : W), A ⊆ Rl W → SCS A →
    (∃ B, B ⊆ Rl W ∧ HCSat ![A, B] φ ![]) → ∃ B, B ⊆ Rl W ∧ SCS B ∧ HCSat ![A, B] φ ![]

theorem scs_singleton {x : W} (hx : x ∈ Rl W) : SCS (upair x x) := by
  have h := scs_of_enum (f := lam omega fun _ => x) (isFunc_lam fun _ _ => hx)
  rwa [show repl omega (app (lam omega fun _ => x)) = upair x x from SetModel.ext fun y => by
    rw [mem_repl, mem_upair, or_self]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact app_lam (F := fun _ => x) hk
    · exact fun h1 => ⟨∅, empty_mem_omega, h1.trans (app_lam (F := fun _ => x)
        empty_mem_omega).symm⟩] at h

/-- **Reflection at a real.** The real is coded into the parameter. -/
theorem SCSReflection.at_real (hr : SCSReflection W) (φ : (LP 2).BoundedFormula Empty 1) {A C x : W}
    (hA : SCS A) (hC : C ⊆ Rl W) (hx : x ∈ Rl W) (h : HCSatR ![A, C] φ ![x]) :
    ∃ D, SCS D ∧ HCSatR ![A, D] φ ![x] := by
  obtain ⟨χ, hχ⟩ : HP fun A (E : Fin 2 → A) (_ : Fin 0 → HC A) => ∃ y : HC A,
      y.1 ∈ DerivedModel.secR (E 0) (num 1) ∧ HCSat ![DerivedModel.secR (E 0) (num 0), E 1]
        φ ![y] := by
    refine .ex (.and (.mem_secR 0 1 (Fin.last 0)) ?_)
    refine (HP.subst φ (fun A E => ![DerivedModel.secR (E 0) (num 0), E 1]) fun i {m} j => ?_).congr
      fun A E c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))
    fin_cases i
    · exact .mem_secR 0 0 j
    · exact .pred 1 j
  have hxs : upair x x ⊆ Rl W := fun y hy => by rw [mem_upair, or_self] at hy; exact hy ▸ hx
  have key : ∀ D : W, HCSat ![glB A (upair x x), D] χ ![] ↔ HCSatR ![A, D] φ ![x] := fun D => by
    rw [← hχ ⟨W⟩ ![glB A (upair x x), D] ![] ]
    change (∃ y : HC W, y.1 ∈ DerivedModel.secR (glB A (upair x x)) (num 1) ∧
      HCSat ![DerivedModel.secR (glB A (upair x x)) (num 0), D] φ ![y]) ↔ _
    rw [secR_glB_zero hA.subset, secR_glB_one hxs]
    constructor
    · rintro ⟨y, hy, h1⟩
      rw [mem_upair, or_self] at hy
      exact ⟨![y], fun i => by fin_cases i; exact hy, h1⟩
    · rintro ⟨c, hc, h1⟩
      refine ⟨c 0, by rw [mem_upair, or_self]; exact hc 0, ?_⟩
      rwa [show ![c 0] = c from funext fun i => by fin_cases i; rfl]
  obtain ⟨D, -, hD, h1⟩ := hr χ _ glB_subset (scs_glB hA (scs_singleton hx)) ⟨C, hC, (key C).2 h⟩
  exact ⟨D, hD, (key D).1 h1⟩

end Reflection

end DerivedModel
