module

public import SetModel.Forcing.Iteration

/-!
# Ultrapowers of a model of ZF by an ultrafilter with choice functions

Let `V` be a model of ZF. The ultrafilter `J` on `κ ∈ V` consists of sets of `V` and need not be in
`V`. If every sequence `⟨S_α : α < κ⟩` of nonempty sets in `V` has a function in `V` that chooses an
element of `S_α` for almost all `α` (`Sharp.ChUlt`), then Łoś's theorem holds for the ultrapower of
`V` by the functions in `V`. The axiom of choice is not needed in `V`.

* `Sharp.ChUlt.los`: Łoś's theorem.
* `Sharp.ChUlt.realize_j`, `Sharp.ChUlt.up_j`: the embedding `j` by the constant functions is
  elementary.
* The ultrapower is a model of ZF.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {κ : V}

/-- An ultrafilter on the set `κ` of the model `V`, not necessarily in `V`, such that every sequence
of nonempty sets has a choice function almost everywhere. -/
structure ChUlt (κ : V) where
  /-- The sets in the ultrafilter. -/
  U : Set V
  sub : ∀ X, X ∈ U → X ⊆ κ
  up : ∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ κ → Y ∈ U
  inter : ∀ X Y, X ∈ U → Y ∈ U → X ∩ Y ∈ U
  dich : ∀ X, X ⊆ κ → X ∈ U ∨ κ \ X ∈ U
  ne : ∅ ∉ U
  choice : ∀ S : V, (∀ α, α ∈ κ → ∃ y, y ∈ app S α) →
    ∃ g X : V, X ∈ U ∧ ∀ α, α ∈ X → app g α ∈ app S α

namespace ChUlt

variable (J : ChUlt κ) {P Q : V → Prop} {f g h : V}

/-- The property `P` holds almost everywhere. -/
def Al (P : V → Prop) : Prop := ∃ X, X ∈ J.U ∧ ∀ α, α ∈ X → P α

variable {J}

theorem Al.and (hP : J.Al P) (hQ : J.Al Q) : J.Al fun α => P α ∧ Q α :=
  let ⟨X, hX, h1⟩ := hP; let ⟨Y, hY, h2⟩ := hQ
  ⟨X ∩ Y, J.inter X Y hX hY, fun α hα => ⟨h1 α (mem_inter.1 hα).1, h2 α (mem_inter.1 hα).2⟩⟩

theorem Al.mono (hP : J.Al P) (h : ∀ α, α ∈ κ → P α → Q α) : J.Al Q :=
  let ⟨X, hX, h1⟩ := hP; ⟨X, hX, fun α hα => h α (J.sub X hX α hα) (h1 α hα)⟩

theorem Al.exists (hP : J.Al P) : ∃ α, α ∈ κ ∧ P α := by
  obtain ⟨X, hX, h1⟩ := hP
  obtain ⟨α, hα⟩ := nonempty_iff.1 fun h => J.ne (h ▸ hX)
  exact ⟨α, J.sub X hX α hα, h1 α hα⟩

variable (J)

theorem top : κ ∈ J.U :=
  (J.dich κ (Subset.refl _)).resolve_right fun h => J.ne (by
    rwa [show κ \ κ = ∅ from eq_empty_iff.2 fun z hz => (mem_sdiff.1 hz).2 (mem_sdiff.1 hz).1] at h)

theorem al_of (h : ∀ α, α ∈ κ → P α) : J.Al P := ⟨κ, J.top, h⟩

theorem al_or (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : J.Al P ∨ J.Al fun α => ¬ P α := by
  have hm : ∀ α, α ∈ sep κ P ↔ α ∈ κ ∧ P α := fun α => mem_sep
  rcases J.dich (sep κ P) fun α hα => ((hm α).1 hα).1 with h | h
  · exact .inl ⟨_, h, fun α hα => ((hm α).1 hα).2⟩
  · exact .inr ⟨_, h, fun α hα h1 => (mem_sdiff.1 hα).2 ((hm α).2 ⟨(mem_sdiff.1 hα).1, h1⟩)⟩

theorem al_iff_sep (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : J.Al P ↔ sep κ P ∈ J.U := by
  have hm : ∀ α, α ∈ sep κ P ↔ α ∈ κ ∧ P α := fun α => mem_sep
  exact ⟨fun ⟨X, hX, h1⟩ => J.up X _ hX (fun α hα => (hm α).2 ⟨J.sub X hX α hα, h1 α hα⟩)
    fun α hα => ((hm α).1 hα).1, fun h => ⟨_, h, fun α hα => ((hm α).1 hα).2⟩⟩

/-- Witnesses for a definable relation can be chosen almost everywhere. -/
theorem exists_choice {R : V → V → Prop} (h : J.Al fun α => ∃ y, R α y)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) : ∃ g, J.Al fun α => R α (app g α) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨X, hX, h1⟩ := h
  obtain ⟨b, hb⟩ := exists_collection (F := fun α y => R α y) X h1 hR
  have hm : ∀ α y, y ∈ sep (b ∪ upair ∅ ∅) (fun y => α ∈ X → R α y) ↔ y ∈ b ∪ upair ∅ ∅ ∧ (α ∈ X → R α y) :=
    fun α y => mem_sep
  obtain ⟨g, Y, hY, h2⟩ := J.choice (lam κ fun α => sep (b ∪ upair ∅ ∅) fun y => α ∈ X → R α y) fun α hα => by
    rw [app_lam hα]
    by_cases h3 : α ∈ X
    · obtain ⟨y, hy, h4⟩ := hb α h3
      exact ⟨y, (hm α y).2 ⟨mem_union.2 (.inl hy), fun _ => h4⟩⟩
    · exact ⟨∅, (hm α ∅).2 ⟨mem_union.2 (.inr (by simp)), fun h4 => (h3 h4).elim⟩⟩
  refine ⟨g, X ∩ Y, J.inter X Y hX hY, fun α hα => ?_⟩
  obtain ⟨h3, h4⟩ := mem_inter.1 hα
  have h5 := h2 α h4
  rw [app_lam (J.sub X hX α h3)] at h5
  exact ((hm α _).1 h5).2 h3

/-! ### The ultrapower -/

/-- Equality of functions almost everywhere. Every set of `V` counts as a function. -/
def setoid : Setoid V where
  r f g := J.Al fun α => app f α = app g α
  iseqv := ⟨fun _ => J.al_of fun _ _ => rfl, fun h => h.mono fun _ _ h => h.symm,
    fun h h' => (h.and h').mono fun _ _ h => h.1.trans h.2⟩

/-- The ultrapower of `V` by the functions in `V`. -/
def Ult : Type u := Quotient J.setoid

/-- The class of a function. -/
def cls (f : V) : J.Ult := Quotient.mk J.setoid f

theorem cls_surjective : Function.Surjective J.cls := Quotient.mk_surjective

variable {J} in
theorem cls_eq : J.cls f = J.cls g ↔ J.Al fun α => app f α = app g α :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Membership in the ultrapower. -/
def memUlt : J.Ult → J.Ult → Prop :=
  Quotient.lift₂ (fun f g => J.Al fun α => app f α ∈ app g α) fun _ _ _ _ h h' => propext
    ⟨fun h1 => ((h.and h').and h1).mono fun _ _ h2 => h2.1.1 ▸ h2.1.2 ▸ h2.2,
      fun h1 => ((h.and h').and h1).mono fun _ _ h2 => h2.1.1.symm ▸ h2.1.2.symm ▸ h2.2⟩

instance : L.Structure J.Ult where
  funMap f := f.elim
  RelMap | .mem => fun w => J.memUlt (w 0) (w 1)

variable {J} in
theorem cls_mem : J.cls f ∈ J.cls g ↔ J.Al fun α => app f α ∈ app g α := Iff.rfl

/-- The embedding of `V` in its ultrapower by the constant functions. -/
noncomputable def j (x : V) : J.Ult := J.cls (lam κ fun _ => x)

variable {J} in
theorem cls_eq_j {x : V} : J.cls f = J.j x ↔ J.Al fun α => app f α = x :=
  cls_eq.trans ⟨fun h => h.mono fun α hα h => by rwa [app_lam hα] at h,
    fun h => h.mono fun α hα h => by rwa [app_lam hα]⟩

variable {J} in
theorem cls_mem_j {x : V} : J.cls f ∈ J.j x ↔ J.Al fun α => app f α ∈ x :=
  cls_mem.trans ⟨fun h => h.mono fun α hα h => by rwa [app_lam hα] at h,
    fun h => h.mono fun α hα h => by rwa [app_lam hα]⟩

/-- **Łoś's theorem.** -/
theorem los {n : ℕ} (φ : L.BoundedFormula Empty n) (f : Fin n → V) :
    φ.Realize Empty.elim (fun i => J.cls (f i)) ↔ J.Al fun α => φ.Realize Empty.elim fun i => app (f i) α := by
  have hterm : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), ∃ i, t = Term.var (Sum.inr i) := by
    intro n t
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨i, rfl⟩
    | func f _ => exact f.elim
  have hdef : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (f : Fin n → V),
      DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => app (f i) (c 0) := fun φ f =>
    (DP.of_formula φ).subst (t := fun i (c : Fin 1 → V) => app (f i) (c 0)) fun i => by prove_def
  induction φ with
  | falsum => exact ⟨fun h => h.elim, fun h => let ⟨_, _, h⟩ := h.exists; h⟩
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := hterm t₁
    obtain ⟨j, rfl⟩ := hterm t₂
    exact cls_eq
  | rel r ts =>
    cases r
    obtain ⟨i, hi⟩ := hterm (ts 0)
    obtain ⟨j, hj⟩ := hterm (ts 1)
    have h1 : ∀ {W : Type u} [L.Structure W] (w : Fin _ → W),
        (BoundedFormula.rel Rel.mem ts : L.BoundedFormula Empty _).Realize Empty.elim w ↔ w i ∈ w j := by
      intro W _ w
      change Structure.RelMap (L := L) (M := W) Rel.mem _ ↔ Structure.RelMap (L := L) (M := W) Rel.mem _
      refine iff_of_eq (congrArg _ (funext fun k => ?_))
      fin_cases k
      · change (ts 0).realize _ = _; rw [hi]; rfl
      · change (ts 1).realize _ = _; rw [hj]; rfl
    rw [h1]
    simp only [h1]
    exact cls_mem
  | imp φ ψ ih₁ ih₂ =>
    refine (BoundedFormula.realize_imp.trans (imp_congr (ih₁ f) (ih₂ f))).trans ?_
    constructor
    · intro h
      rcases J.al_or (P := fun α => φ.Realize Empty.elim fun i => app (f i) α) (hdef φ f) with h1 | h1
      · exact (h h1).mono fun _ _ h _ => h
      · exact h1.mono fun _ _ h h' => (h h').elim
    · intro h h'
      exact (h.and h').mono fun _ _ h => h.1 h.2
  | @all k φ ih =>
    have hsnoc : ∀ g : V, (Fin.snoc (fun i => J.cls (f i)) (J.cls g) : Fin (k + 1) → J.Ult) =
        fun i => J.cls ((Fin.snoc f g : Fin (k + 1) → V) i) := fun g => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hsnoc' : ∀ g x : V, (fun i => app ((Fin.snoc f g : Fin (k + 1) → V) i) x) =
        Fin.snoc (fun i => app (f i) x) (app g x) := fun g x => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [BoundedFormula.realize_all, J.cls_surjective.forall]
    simp only [hsnoc, ih, hsnoc']
    constructor
    · intro h
      refine (J.al_or (P := fun α => φ.all.Realize Empty.elim fun i => app (f i) α)
        (hdef φ.all f)).resolve_right fun h1 => ?_
      have hd : DP fun d : Fin 2 → V =>
          ¬ φ.Realize Empty.elim (Fin.snoc (fun i => app (f i) (d 0)) (d 1) : Fin (k + 1) → V) := by
        refine DP.not (((DP.of_formula φ).subst (t := Fin.snoc (α := fun _ => (Fin 2 → V) → V)
          (fun i d => app (f i) (d 0)) fun d => d 1) ?_).congr fun d => iff_of_eq (congrArg _ ?_))
        · refine Fin.lastCases ?_ fun i => ?_
          · simpa using DT.var (V := V) (1 : Fin 2)
          · simpa using (by prove_def : DT fun d : Fin 2 → V => app (f i) (d 0))
        · ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      obtain ⟨g, hg⟩ := J.exists_choice (R := fun α y => ¬ φ.Realize Empty.elim
        (Fin.snoc (fun i => app (f i) α) y : Fin (k + 1) → V)) (h1.mono fun α _ h2 => by
          rw [BoundedFormula.realize_all] at h2
          push Not at h2; exact h2) hd
      obtain ⟨α, -, h2, h3⟩ := ((h g).and hg).exists
      exact h3 h2
    · exact fun h g => h.mono fun α _ h1 => BoundedFormula.realize_all.1 h1 _

/-- The embedding of a model in its ultrapower is elementary. -/
theorem realize_j {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V) :
    φ.Realize Empty.elim (fun i => J.j (v i)) ↔ φ.Realize Empty.elim v := by
  have h1 : ∀ α, α ∈ κ → (fun i => app (lam κ fun _ => v i) α) = v := fun α hα => funext fun i => app_lam hα
  refine (J.los φ fun i => lam κ fun _ => v i).trans ⟨fun h => ?_, fun h => J.al_of fun α hα => ?_⟩
  · obtain ⟨α, hα, h2⟩ := h.exists
    rwa [h1 α hα] at h2
  · rwa [h1 α hα]

instance : IsZF J.Ult := by
  have h : J.Ult ⊨ ZF := (Theory.model_iff _).2 fun φ hφ => by
    have h1 := (J.realize_j (φ : L.BoundedFormula Empty 0) default).2 (by
      have := (Theory.model_iff _).1 (models_ZF (V := V)) φ hφ
      rw [Sentence.Realize, Formula.Realize] at this
      convert this using 1)
    rw [Sentence.Realize, Formula.Realize]
    convert h1 using 1
  infer_instance

/-- The embedding preserves the predicates that one formula defines in all models of ZF. -/
theorem up_j {n : ℕ} {p : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hp : UP p) (c : Fin n → V) :
    p ⟨J.Ult⟩ (fun i => J.j (c i)) ↔ p ⟨V⟩ c :=
  let ⟨φ, h⟩ := hp; (h ⟨J.Ult⟩ _).trans ((J.realize_j φ c).trans (h ⟨V⟩ c).symm)

end ChUlt

end Sharp

end DerivedModel
