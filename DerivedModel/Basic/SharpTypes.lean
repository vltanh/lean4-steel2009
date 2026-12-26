module

public import DerivedModel.Basic.SharpDefs

/-!
# Sharps: definability of the notions, and codes of formulas

* `Sharp.S1T.hfe`, `Sharp.S1T.fv`, `Sharp.D1.tr`, `Sharp.D1.incS`, `Sharp.S1T.jn`, …: the operations of the
  definition of the sharp have uniform `Σ₁` graphs, and its relations are uniformly `Δ₁`.
* `Sharp.Nb x`: one natural number `K` gives the hereditarily finite set `x`, in the sense `hfe K = x`, in
  all models of ZF. `Sharp.Nb.code`: this holds for the code of a formula.
* `Sharp.rIn_iff_of_d1`: a transitive set that is a model of ZF evaluates `Δ₁` relations correctly.
* `Sharp.mem_of_s1t`: such a set is closed under operations with a uniform `Σ₁` graph.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

/-! ### Uniform definitions -/

section Calculus

variable {n : ℕ} {f g h f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem S1T.ran (hf : S1T f) : S1T fun A c => ran (f A c) := by
  have hf' := hf.comp_init
  have h : S1T fun A c =>
      SetModel.sep (SetModel.sUnion (SetModel.sUnion (f A c))) fun b =>
        ∃ a, a ∈ SetModel.sUnion (SetModel.sUnion (f A c)) ∧ SetModel.opair a b ∈ f A c := by
    have hf'' := hf'.comp_init
    prove_s1
  refine h.congr fun A c => SetModel.ext fun a => ?_
  rw [mem_ran, mem_sep]
  exact ⟨fun ⟨b, hb⟩ => ⟨mem_sUnion_sUnion_right hb, b, mem_sUnion_sUnion_left hb, hb⟩,
    fun ⟨_, b, _, hb⟩ => ⟨b, hb⟩⟩

theorem S1T.pr (hf : S1T f) (hg : S1T g) : S1T fun A c => pr (f A c) (g A c) := by
  have h : S1T fun (A : ZModel.{u}) (c : Fin 2 → A) => SetModel.pr (c 0) (c 1) := by
    unfold SetModel.pr SetModel.natRec
    refine .recV (.ite ?_ ?_ ?_) (.var _)
    · prove_s1
    · exact .succ (.dbl (.var _))
    · exact .dbl (by prove_s1)
  exact h.comp (θ := ![f, g]) fun i => by fin_cases i <;> assumption

theorem S1T.tg (hf : S1T f) : S1T fun A c => tg (f A c) := by unfold SetModel.tg; prove_s1

theorem S1T.jn (hf : S1T f) (hg : S1T g) : S1T fun A c => jn (f A c) (g A c) := by
  have h : S1T fun (A : ZModel.{u}) (c : Fin 2 → A) => SetModel.jn (c 0) (c 1) := by
    refine .of_graph (P := fun A c w =>
      (IsFunc (c 0) (omega : A) omega ∧ IsFunc (c 1) (omega : A) omega → IsFunc w (omega : A) omega ∧
        evn w = c 0 ∧ odd w = c 1) ∧
      (¬ (IsFunc (c 0) (omega : A) omega ∧ IsFunc (c 1) (omega : A) omega) → w = ∅)) ?_ fun A c w => ?_
    · refine .and (.imp (by prove_s1) (.and (by prove_s1) (.and (.eq (.evn (.var _)) (.var _))
        (.eq (.odd (.var _)) (.var _))))) (by prove_s1)
    · simp only [← mem_Rl]
      by_cases hc : c 0 ∈ Rl A ∧ c 1 ∈ Rl A
      · constructor
        · rintro rfl
          exact ⟨fun _ => ⟨jn_mem hc.1 hc.2, evn_jn hc.1 hc.2, odd_jn hc.1 hc.2⟩, fun h => (h hc).elim⟩
        · rintro ⟨h, -⟩
          obtain ⟨h1, h2, h3⟩ := h hc
          rw [← h2, ← h3, jn_evn_odd h1]
      · have h1 : SetModel.jn (c 0) (c 1) = ∅ := by
          refine eq_empty_iff.2 fun z hz => ?_
          obtain ⟨w, hw, -⟩ := mem_sUnion.1 hz
          obtain ⟨h1, h2, h3⟩ := (mem_sep).1 hw
          exact hc ⟨h2 ▸ evn_mem h1, h3 ▸ odd_mem h1⟩
        rw [h1]
        exact ⟨fun h => ⟨fun h' => (hc h').elim, fun _ => h⟩, fun h => h.2 hc⟩
  exact h.comp (θ := ![f, g]) fun i => by fin_cases i <;> assumption

theorem S1T.cstR (hf : S1T f) : S1T fun A c => cstR (f A c) := by
  have hf' := hf.comp_init
  unfold SetModel.cstR; prove_s1

theorem S1T.mk (hf : S1T f) (hg : S1T g) : S1T fun A c => mk (f A c) (g A c) := by
  unfold SetModel.mk; exact S1T.jn (S1T.cstR hf) hg

theorem S1T.cmp (hf : S1T f) (hg : S1T g) : S1T fun A c => cmp (f A c) (g A c) := by
  have hf' := hf.comp_init
  have hg' := hg.comp_init
  unfold SetModel.cmp; prove_s1

theorem S1T.hfe (h₁ : S1T f) : S1T fun A c => hfe (f A c) := by
  unfold SetModel.hfe
  refine .recV ?_ h₁
  refine .sep (.union (S1T.ran (.var _)) (.sUnion (S1T.ran (.var _)))) ?_
  refine D1.congr (P := fun A (c : Fin (n + 3) → A) => ∃ m, m ∈ (SetModel.omega : A) ∧
    ∃ k, k ∈ (SetModel.omega : A) ∧ Fin.init (Fin.init c) (Fin.last n) = SetModel.pr m k ∧
      (c (Fin.last (n + 2)) = SetModel.app (Fin.init c (Fin.last (n + 1))) m ∨
        c (Fin.last (n + 2)) ∈ SetModel.app (Fin.init c (Fin.last (n + 1))) k)) ?_ fun A c => ?_
  · refine .bex .omega (.bex .omega (.and (.eq (.var _) (S1T.pr (.var _) (.var _))) ?_))
    prove_s1
  · exact ⟨fun ⟨m, k, h1, h2, h3⟩ => ⟨m, h1, k, h2, h3⟩, fun ⟨m, h1, k, h2, h3⟩ => ⟨m, k, h1, h2, h3⟩⟩

theorem D1.tr (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) (h₅ : S1T f₅) :
    D1 fun A c => Tr (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold Tr
  exact .mem (.snoc (.snoc (.snoc .empty h₁) h₅) (S1T.rst h₂ h₃)) (.Sat (.Lv h₁ (.app h₂ h₃)) (S1T.hfe h₄))

theorem S1T.fv (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) :
    S1T fun A c => Fv (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  have h : S1T fun (A : ZModel.{u}) (c : Fin 4 → A) => Fv (c 0) (c 1) (c 2) (c 3) := by
    unfold Fv
    refine .sUnion (.sep (.Lv (.var _) (.app (.var _) (.var _)))
      (.ball (.Lv (.var _) (.app (.var _) (.var _))) (.iff (.mem ?_ (.Sat (.Lv (.var _)
        (.app (.var _) (.var _))) (S1T.hfe (S1T.tg (.var _))))) (.eq (.var _) (.var _)))))
    exact .snoc (.snoc (.snoc (.snoc .empty (.var _)) (.odd (.var _))) (S1T.rst (.var _) (.var _))) (.var _)
  exact h.comp (θ := ![f₁, f₂, f₃, f₄]) fun i => by fin_cases i <;> assumption

theorem D1.incS (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) :
    D1 fun A c => IncS (f₁ A c) (f₂ A c) (f₃ A c) := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 3 → A) => IncS (c 0) (c 1) (c 2) := by
    unfold IncS; prove_s1
  exact h.comp (θ := ![f₁, f₂, f₃]) fun i => by fin_cases i <;> assumption

end Calculus

/-! ### The numbers of the codes of formulas -/

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

theorem num_dbl : ∀ k : ℕ, dbl (num k : V) = num (2 * k)
  | 0 => dbl_empty
  | k + 1 => by
    rw [num, dbl_succ (num_mem_omega k), num_dbl k]; rfl

theorem num_pr (a b : ℕ) : pr (num a : V) (num b) = num (2 ^ a * (2 * b + 1)) := by
  induction a with
  | zero => rw [num, pr_empty, num_dbl, pow_zero, one_mul]; rfl
  | succ a ih => rw [num, pr_succ _ (num_mem_omega a), ih, num_dbl, pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]

/-- One number stands for the set `x` in all models of ZF. -/
def Nb (x : ∀ A : ZModel.{u}, A) : Prop := ∃ K : ℕ, ∀ A : ZModel.{u}, hfe (num K : A) = x A

theorem Nb.empty : Nb fun A : ZModel.{u} => (∅ : A) := ⟨0, fun _ => hfe_empty⟩

theorem Nb.ins {x y : ∀ A : ZModel.{u}, A} (hx : Nb x) (hy : Nb y) :
    Nb fun A => x A ∪ upair (y A) (y A) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨_, fun A => by rw [← num_pr, hfe_pr (num_mem_omega b) (num_mem_omega a), ha, hb]⟩

theorem Nb.congr {x y : ∀ A : ZModel.{u}, A} (hx : Nb x) (h : ∀ A, y A = x A) : Nb y :=
  let ⟨a, ha⟩ := hx
  ⟨a, fun A => (ha A).trans (h A).symm⟩

theorem Nb.upair {x y : ∀ A : ZModel.{u}, A} (hx : Nb x) (hy : Nb y) : Nb fun A => upair (x A) (y A) :=
  ((Nb.empty.ins hx).ins hy).congr fun A => SetModel.ext fun z => by simp

theorem Nb.opair {x y : ∀ A : ZModel.{u}, A} (hx : Nb x) (hy : Nb y) : Nb fun A => opair (x A) (y A) :=
  (hx.upair hx).upair (hx.upair hy)

theorem Nb.succ {x : ∀ A : ZModel.{u}, A} (hx : Nb x) : Nb fun A => succ (x A) :=
  (hx.ins hx).congr fun A => SetModel.ext fun z => by rw [mem_succ, mem_union, mem_upair, or_self]

theorem Nb.num : ∀ k : ℕ, Nb fun A : ZModel.{u} => (num k : A)
  | 0 => .empty
  | k + 1 => (Nb.num k).succ

theorem Nb.codeT {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : Nb fun A : ZModel.{u} => (codeT t : A) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact Nb.num i
  | func f _ => exact f.elim

/-- The code of a formula has one number in all models. -/
theorem Nb.code : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), Nb fun A : ZModel.{u} => (code φ : A)
  | _, .falsum => .empty
  | _, .equal s t => Nb.empty.opair ((Nb.codeT s).opair (Nb.codeT t))
  | _, .rel r ts => by
    cases r
    exact Nb.empty.succ.opair ((Nb.codeT (ts 0)).opair (Nb.codeT (ts 1)))
  | _, .imp φ ψ => Nb.empty.succ.succ.opair ((Nb.code φ).opair (Nb.code ψ))
  | _, .all φ => Nb.empty.succ.succ.succ.opair (Nb.code φ)

end Codes

/-! ### Levels that are models of ZF -/

section Levels

/-- `Σ₁` functions commute with end embeddings. -/
theorem s1t_map {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {n : ℕ}
    {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (h : S1T f) (e : EndEmb W U) (c : Fin n → W) :
    e (f ⟨W⟩ c) = f ⟨U⟩ fun i => e (c i) := by
  have h1 := S1.endEmb h e (c := Fin.snoc (α := fun _ => W) c (f ⟨W⟩ c)) (by simp [Fin.init_def])
  simpa [Fin.init_def] using h1

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M : V}

/-- In a transitive model of ZF a `Δ₁` relation has the same meaning as in the universe. -/
theorem rIn_iff_of_d1 (hM : IsZFs M) {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D1 P)
    {φ : L.BoundedFormula Empty n} (hφ : ∀ A c, P A c ↔ φ.Realize Empty.elim c) {c : Fin n → V}
    (hc : ∀ i, c i ∈ M) : RIn M φ c ↔ P ⟨V⟩ c := by
  have := hM.isZF
  have h1 := hP.endEmb_iff (setEmb hM.1) fun i => (⟨c i, hc i⟩ : setSub M)
  have h2 := rIn_iff φ fun i => (⟨c i, hc i⟩ : setSub M)
  exact (h2.trans (hφ ⟨setSub M⟩ _).symm).trans h1.symm

/-- A transitive model of ZF is closed under `Σ₁` functions. -/
theorem mem_of_s1t (hM : IsZFs M) {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) {c : Fin n → V}
    (hc : ∀ i, c i ∈ M) : f ⟨V⟩ c ∈ M := by
  have := hM.isZF
  have h1 := s1t_map hf (setEmb hM.1) fun i => (⟨c i, hc i⟩ : setSub M)
  have h2 : f ⟨V⟩ c = setEmb hM.1 (f ⟨setSub M⟩ fun i => (⟨c i, hc i⟩ : setSub M)) := h1.symm
  rw [h2]
  exact (f ⟨setSub M⟩ fun i => (⟨c i, hc i⟩ : setSub M)).property

theorem mem_of_s1t₁ (hM : IsZFs M) {F : ∀ A : ZModel.{u}, A → A}
    (hF : S1T fun A (c : Fin 1 → A) => F A (c 0)) {x : V} (hx : x ∈ M) : F ⟨V⟩ x ∈ M :=
  mem_of_s1t hM hF (c := ![x]) fun i => by fin_cases i; exact hx

theorem mem_of_s1t₂ (hM : IsZFs M) {F : ∀ A : ZModel.{u}, A → A → A}
    (hF : S1T fun A (c : Fin 2 → A) => F A (c 0) (c 1)) {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    F ⟨V⟩ x y ∈ M :=
  mem_of_s1t hM hF (c := ![x, y]) fun i => by fin_cases i <;> assumption

theorem omega_mem (hM : IsZFs M) : (omega : V) ∈ M :=
  mem_of_s1t hM (f := fun A (_ : Fin 0 → A) => (omega : A)) .omega (c := ![]) fun i => i.elim0

theorem empty_mem (hM : IsZFs M) : (∅ : V) ∈ M :=
  mem_of_s1t hM (f := fun A (_ : Fin 0 → A) => (∅ : A)) .empty (c := ![]) fun i => i.elim0

theorem Vs_omega_mem (hM : IsZFs M) : Vs (omega : V) ∈ M :=
  mem_of_s1t hM (f := fun A (_ : Fin 0 → A) => (Vs omega : A)) .Vs_omega (c := ![]) fun i => i.elim0

/-- Finite sequences of elements of `M` are in `M`. -/
theorem FinSeq_mem (hM : IsZFs M) {q : V} (hq : q ∈ FinSeq M) : q ∈ M := by
  obtain ⟨n, hn, h⟩ := mem_FinSeq.1 hq
  have h1 : ∀ m, m ∈ (omega : V) → m ⊆ n → rst q m ∈ M := fun m hm => by
    refine omega_induction (P := fun m => m ⊆ n → rst q m ∈ M) (by prove_def) (fun _ => ?_)
      (fun m hm' ih h' => ?_) hm
    · rw [show rst q (∅ : V) = ∅ from eq_empty_iff.2 fun p hp => by
        obtain ⟨-, x, hx, -⟩ := mem_rst_iff.1 hp
        exact notMem_empty x hx]
      exact empty_mem hM
    · have h2 : m ∈ n := h' m (mem_succ.2 (.inr rfl))
      have h3 := ih fun z hz => h' z (mem_succ.2 (.inl hz))
      have h4 : opair m (app q m) ∈ M :=
        mem_of_s1t₂ hM (F := fun _ x y => opair x y) (.opair (.var _) (.var _))
          (hM.1 _ (omega_mem hM) m hm') (h.app_mem h2)
      have h5 : rst q (succ m) = rst q m ∪ upair (opair m (app q m)) (opair m (app q m)) :=
        SetModel.ext fun p => by
          rw [mem_union, mem_upair, or_self, mem_rst_iff, mem_rst_iff]
          constructor
          · rintro ⟨h6, x, hx, y, rfl⟩
            rcases mem_succ.1 hx with hx | rfl
            · exact .inl ⟨h6, x, hx, y, rfl⟩
            · exact .inr (by rw [(h.opair_mem_iff h2).1 h6])
          · rintro (⟨h6, x, hx, h7⟩ | rfl)
            · exact ⟨h6, x, mem_succ.2 (.inl hx), h7⟩
            · exact ⟨h.opair_app_mem h2, m, mem_succ.2 (.inr rfl), _, rfl⟩
      rw [h5]
      exact mem_of_s1t₂ hM (F := fun _ x y => x ∪ upair y y) (.union (.var _) (.upair (.var _) (.var _)))
        h3 h4
  have h2 := h1 n hn (Subset.refl _)
  rwa [h.rst_self] at h2

end Levels

end Sharp

end DerivedModel
