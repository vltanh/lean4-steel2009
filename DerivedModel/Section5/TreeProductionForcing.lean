module

public import DerivedModel.Section5.TreeProductionSetForcing

/-!
# The complexity of the forcing relation, and the lift of an embedding to a generic extension

* `StrF φ Q`: the relation `Q` between conditions and names is a strong forcing relation for `φ`: it is
  preserved by stronger conditions, and `φ` is true in `V[G]` if and only if `Q` holds for a
  condition in `G`. `exists_strF_delta0`, `exists_strF`: a bounded formula has such a relation that is
  `Σ₁` together with its negation, and a `Σ_k` formula has one that is `Σ_{k+1}`.
* `StrN`, `StrNS`: the same over a transitive set `N` with a generic filter `g`: a formula is true in
  `N[g]` if and only if the image of a condition in `g` satisfies the relation `Q` of the universe. For a
  `Σ_k` formula this needs an embedding of `N` that is `Σ_{k+3}`-elementary.
* `SigmaElem.sf_ex`: a witness for a `Σ_k` relation between elements of the range of an embedding can be
  taken in the range.
* `SigmaElem.lift`: a sufficiently elementary embedding lifts to the generic extensions by posets that it
  fixes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {n : ℕ} {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A}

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

/-- `Q` is a strong forcing relation for the bounded formula `φ` over transitive sets. -/
def StrN {m : ℕ} (φ : L.BoundedFormula Empty m)
    (Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop) : Prop :=
  ∀ {A : ZModel.{u}} {N j P R g : A}, SetGen 1 N j P R g → ∀ v : Fin m → A, (∀ i, v i ∈ N) →
    (φ.Realize Empty.elim (fun i => ev g (v i)) ↔ ∃ p, p ∈ g ∧ Q A P R p v)

theorem snoc_ev {V : Type u} [L.Structure V] [IsZF V] {g : V} {m : ℕ} (v : Fin m → V) (a : V) :
    (Fin.snoc (fun i => ev g (v i)) (ev g a) : Fin (m + 1) → V) =
      fun i => ev g ((Fin.snoc v a : Fin (m + 1) → V) i) :=
  funext fun i => Fin.lastCases (by simp) (fun i => by simp) i

/-- The set of the conditions with a `Δ₁` property belongs to the transitive set. -/
theorem SetGen.sep_mem {V : Type u} [L.Structure V] [IsZF V] {N j P R g : V} (h : SetGen 1 N j P R g)
    {m : ℕ} {θ : ∀ A : ZModel.{u}, (Fin (2 + m) → A) → A → Prop}
    (hθ : D1 fun A (c : Fin (2 + m + 1) → A) => θ A (Fin.init c) (c (Fin.last _))) {v : Fin m → V}
    (hv : ∀ i, v i ∈ N) {D : V → Prop} (hD : ∀ p, θ ⟨V⟩ (Fin.append ![P, R] v) p ↔ D p) :
    ∃ D', D' ∈ N ∧ ∀ p, p ∈ D' ↔ p ∈ P ∧ D p := by
  have h1 : S1T fun A (c : Fin (2 + m) → A) => sep (c (Fin.castAdd m 0)) (θ A c) :=
    .sep (.var _) hθ
  have h2 := (h.elem.s1t le_rfl h.trans h1 (c := Fin.append ![P, R] v) fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; fin_cases i
      exacts [h.memP, h.memR]
    · rw [Fin.append_right]; exact hv i).1
  refine ⟨_, h2, fun p => ?_⟩
  have hd : DP fun d : Fin 1 → V => θ ⟨V⟩ (Fin.append ![P, R] v) (d 0) := by
    have h3 := (UP.dp hθ.pos.up ⟨V⟩).subst (t := Fin.snoc (α := fun _ => (Fin 1 → V) → V)
      (fun i _ => (Fin.append ![P, R] v : Fin (2 + m) → V) i) fun d => d 0)
        (Fin.lastCases (by simpa using DT.var 0) fun i => by
          simpa using DT.const ((Fin.append ![P, R] v : Fin (2 + m) → V) i))
    exact h3.congr fun d => by simp [Fin.init_def]
  rw [mem_sep hd, hD, Fin.append_left]; rfl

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
      (∀ {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
        {v : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A}, S1T f → S1T g → S1T h →
          (∀ i, S1T (v i)) → D1 fun A c => Q A (f A c) (g A c) (h A c) fun i => v i A c) ∧
      StrN φ Q := by
  have htv : ∀ {n m : ℕ} (s : L.Term (Empty ⊕ Fin m)) {v : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A},
      (∀ i, S1T (v i)) → S1T fun A c => tv s fun i => v i A c := fun s v hv => by
    cases s with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact hv i
    | func f _ => exact f.elim
  have htv' : ∀ {m : ℕ} (s : L.Term (Empty ⊕ Fin m)) {A : ZModel.{u}} {N g : A} (v : Fin m → A),
      (∀ i, v i ∈ N) → tv s v ∈ N ∧
        s.realize (Sum.elim Empty.elim fun i => ev g (v i)) = ev g (tv s v) := fun s A N g v hv => by
    cases s with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨hv i, rfl⟩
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
        .of_d0 ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩, fun _ _ _ => ⟨fun h => h.elim, fun ⟨_, _, h⟩ => h.elim⟩⟩
  | equal s t =>
    refine ⟨fun A P R p v => FEq P R p (tv s v) (tv t v), ⟨fun h => h.mem, fun hP h => h.mono hP,
      fun h => ?_, fun G v => ?_⟩, fun hf hg hh hv => D1.fEq hf hg hh (htv s hv) (htv t hv),
      fun {A N j P R g} h v hv => ?_⟩
    · simp only [FEq, Bisim, Match, h]
    · change _ = _ ↔ _
      rw [G.tv_val, G.tv_val, G.val_eq]
    · change _ = _ ↔ _
      rw [(htv' s v hv).2, (htv' t v hv).2]
      exact h.ev_eq_iff le_rfl (htv' (g := g) s v hv).1 (htv' (g := g) t v hv).1
  | mem s t =>
    refine ⟨fun A P R p v => FMem P R p (tv s v) (tv t v), ⟨fun h => h.1, fun hP h => h.mono hP,
      fun h => ?_, fun G v => ?_⟩, fun hf hg hh hv => D1.fMem hf hg hh (htv s hv) (htv t hv),
      fun {A N j P R g} h v hv => ?_⟩
    · simp only [FMem, FEq, Bisim, Match, h]
    · rw [realize_memF, G.tv_val, G.tv_val, G.val_mem_val]
    · rw [realize_memF, (htv' s v hv).2, (htv' t v hv).2]
      exact h.ev_mem_iff le_rfl (htv' (g := g) s v hv).1 (htv' (g := g) t v hv).1
  | @imp m φ ψ _ _ ih ih' =>
    obtain ⟨Q, hQ, h1, hN⟩ := ih
    obtain ⟨Q', hQ', h1', hN'⟩ := ih'
    refine ⟨fun A P R p v => p ∈ P ∧ ∀ q, q ∈ P → Le P R q p → Q A P R q v →
      ∃ r, r ∈ P ∧ Le P R r q ∧ Q' A P R r v, ⟨fun h => h.1, fun hP h hq => ⟨hq.1, fun r hr hrq =>
        h.2 r hr (hP.trans hrq hq)⟩, fun h => ?_, fun {A ℙ} G v => ?_⟩, fun hf hg hh hv => ?_,
          fun {A N j P R g} h v hv => ?_⟩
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
    · rw [BoundedFormula.realize_imp, hN h v hv, hN' h v hv]
      have hP := h.poset
      constructor
      · intro h2
        obtain ⟨D, hD, hD'⟩ := h.sep_mem (v := v) (D := fun p => (∀ q, q ∈ P →
          Le P R q p → Q A P R q v → ∃ r, r ∈ P ∧ Le P R r q ∧ Q' A P R r v) ∨
            (Q A P R p v ∧ ∀ r, r ∈ P → Le P R r p → ¬ Q' A P R r v))
          (θ := fun A c p => (∀ q, q ∈ c (Fin.castAdd m 0) →
            Le (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q p →
              Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q (fun i => c (Fin.natAdd 2 i)) →
                ∃ r, r ∈ c (Fin.castAdd m 0) ∧ Le (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) r q ∧
                  Q' A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) r fun i => c (Fin.natAdd 2 i)) ∨
            (Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) p (fun i => c (Fin.natAdd 2 i)) ∧
              ∀ r, r ∈ c (Fin.castAdd m 0) → Le (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) r p →
                ¬ Q' A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) r fun i => c (Fin.natAdd 2 i)))
          (by
            have a1 := fun {k : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin k → A) → A}
              {v : Fin m → ∀ A : ZModel.{u}, (Fin k → A) → A} => @h1 k f g h v
            have a2 := fun {k : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin k → A) → A}
              {v : Fin m → ∀ A : ZModel.{u}, (Fin k → A) → A} => @h1' k f g h v
            simp only [Fin.init]
            repeat' first
              | exact fun _ => S1T.var _
              | refine a1 ?_ ?_ ?_ ?_
              | refine a2 ?_ ?_ ?_ ?_
              | s1_step) hv fun p => by simp only [Fin.append_left, Fin.append_right]; rfl
        obtain ⟨p, hp, hpg⟩ := h.gen.2.2.2 D hD fun p hp => by
          by_cases h' : ∀ q, q ∈ P → Le P R q p → Q A P R q v → ∃ r, r ∈ P ∧ Le P R r q ∧ Q' A P R r v
          · exact ⟨p, (hD' p).2 ⟨hp, .inl h'⟩, hP.refl hp⟩
          · push Not at h'
            obtain ⟨q, _, h3, h4, h5⟩ := h'
            exact ⟨q, (hD' q).2 ⟨h3.1, .inr ⟨h4, fun r hr hrq => h5 r hr hrq⟩⟩, h3⟩
        obtain ⟨hpP, h3 | ⟨h3, h4⟩⟩ := (hD' p).1 hp
        · exact ⟨p, hpg, hpP, h3⟩
        · obtain ⟨q, hq, h5⟩ := h2 ⟨p, hpg, h3⟩
          obtain ⟨r, -, h6, h7⟩ := h.dir hpg hq
          exact (h4 r h6.1 h6 (hQ'.mono hP h5 h7)).elim
      · rintro ⟨p, hp, -, h2⟩ ⟨q, hq, h3⟩
        obtain ⟨r, hr, h4, h5⟩ := h.dir hp hq
        obtain ⟨D, hD, hD'⟩ := h.sep_mem (v := v) (D := fun p => Q' A P R p v)
          (θ := fun A c p => Q' A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) p
            fun i => c (Fin.natAdd 2 i))
          (by
            simp only [Fin.init]
            exact h1' (.var _) (.var _) (.var _) fun i => .var _) hv fun p => by
              simp only [Fin.append_left, Fin.append_right]; rfl
        obtain ⟨t, ht, htg⟩ := h.meets_below le_rfl hD hr fun t ht => by
          obtain ⟨w, hw, h6, h7⟩ := h2 t ht.1 (hP.trans ht h4) (hQ.mono hP h3 (hP.trans ht h5))
          exact ⟨w, (hD' w).2 ⟨hw, h7⟩, h6⟩
        exact ⟨t, htg, ((hD' t).1 ht).2⟩
  | @ball m i φ _ ih =>
    obtain ⟨Q, hQ, h1, hN⟩ := ih
    refine ⟨fun A P R p v => p ∈ P ∧ ∀ c, c ∈ el (v i) → ∀ s, s ∈ P → NE P (v i) c s →
      ∀ q, q ∈ P → Le P R q p → Le P R q s → ∃ r, r ∈ P ∧ Le P R r q ∧ Q A P R r (Fin.snoc v c),
        ⟨fun h => h.1, fun hP h hq => ⟨hq.1, fun c hc s hs h2 r hr h3 =>
          h.2 c hc s hs h2 r hr (hP.trans h3 hq)⟩, fun h => ?_, fun {A ℙ} G v => ?_⟩,
          fun hf hg hh hv => ?_, fun {A N j P R g} h v hv => ?_⟩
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
    · have hP := h.poset
      have a1 := fun {k : ℕ} {f g h w : ∀ A : ZModel.{u}, (Fin k → A) → A}
        {v : Fin m → ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : S1T f) (hg : S1T g) (hh : S1T h)
        (hv : ∀ i, S1T (v i)) (hw : S1T w) =>
        (h1 (v := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin k → A) → A) v w) hf hg hh
          (Fin.lastCases (by simpa using hw) fun i => by simpa using hv i)).congr
            (Q := fun A c => Q A (f A c) (g A c) (h A c) (Fin.snoc (fun i => v i A c) (w A c)))
              fun A c => iff_of_eq (congrArg _
                (funext fun i => Fin.lastCases (by simp) (fun i => by simp) i))
      have hsN : ∀ {c}, c ∈ N → ∀ i, (Fin.snoc v c : Fin (m + 1) → A) i ∈ N := fun hc =>
        Fin.lastCases (by simpa using hc) fun i => by simpa using hv i
      have h2 : ((∀' ((Term.var (Sum.inr (Fin.last m)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ φ)) :
          L.BoundedFormula Empty m).Realize Empty.elim (fun i => ev g (v i)) ↔
            ∀ x, x ∈ ev g (v i) → φ.Realize Empty.elim (Fin.snoc (fun i => ev g (v i)) x) := by
        rw [BoundedFormula.realize_all]
        refine forall_congr' fun x => ?_
        rw [BoundedFormula.realize_imp, realize_memF]
        simp
      rw [h2]
      constructor
      · intro h3
        obtain ⟨D, hD, hD'⟩ := h.sep_mem (v := v) (D := fun p =>
          (∀ c, c ∈ el (v i) → ∀ s, s ∈ P → NE P (v i) c s → ∀ q, q ∈ P → Le P R q p → Le P R q s →
            ∃ r, r ∈ P ∧ Le P R r q ∧ Q A P R r (Fin.snoc v c)) ∨
          ∃ c, c ∈ el (v i) ∧ ∃ s, s ∈ P ∧ NE P (v i) c s ∧ Le P R p s ∧
            ∀ r, r ∈ P → Le P R r p → ¬ Q A P R r (Fin.snoc v c))
          (θ := fun A e p =>
            (∀ c, c ∈ el (e (Fin.natAdd 2 i)) → ∀ s, s ∈ e (Fin.castAdd m 0) →
              NE (e (Fin.castAdd m 0)) (e (Fin.natAdd 2 i)) c s → ∀ q, q ∈ e (Fin.castAdd m 0) →
                Le (e (Fin.castAdd m 0)) (e (Fin.castAdd m 1)) q p →
                  Le (e (Fin.castAdd m 0)) (e (Fin.castAdd m 1)) q s → ∃ r, r ∈ e (Fin.castAdd m 0) ∧
                    Le (e (Fin.castAdd m 0)) (e (Fin.castAdd m 1)) r q ∧
                      Q A (e (Fin.castAdd m 0)) (e (Fin.castAdd m 1)) r
                        (Fin.snoc (fun i => e (Fin.natAdd 2 i)) c)) ∨
            ∃ c, c ∈ el (e (Fin.natAdd 2 i)) ∧ ∃ s, s ∈ e (Fin.castAdd m 0) ∧
              NE (e (Fin.castAdd m 0)) (e (Fin.natAdd 2 i)) c s ∧
                Le (e (Fin.castAdd m 0)) (e (Fin.castAdd m 1)) p s ∧
                  ∀ r, r ∈ e (Fin.castAdd m 0) → Le (e (Fin.castAdd m 0)) (e (Fin.castAdd m 1)) r p →
                    ¬ Q A (e (Fin.castAdd m 0)) (e (Fin.castAdd m 1)) r
                      (Fin.snoc (fun i => e (Fin.natAdd 2 i)) c))
          (by
            simp only [Fin.init]
            repeat' first
              | exact fun _ => S1T.var _
              | refine a1 ?_ ?_ ?_ ?_ ?_
              | s1_step) hv fun p => by simp only [Fin.append_left, Fin.append_right]; rfl
        obtain ⟨p, hp, hpg⟩ := h.gen.2.2.2 D hD fun p hp => by
          by_cases h' : ∀ c, c ∈ el (v i) → ∀ s, s ∈ P → NE P (v i) c s → ∀ q, q ∈ P →
            Le P R q p → Le P R q s → ∃ r, r ∈ P ∧ Le P R r q ∧ Q A P R r (Fin.snoc v c)
          · exact ⟨p, (hD' p).2 ⟨hp, .inl h'⟩, hP.refl hp⟩
          · push Not at h'
            obtain ⟨c, hc, s, hs, h4, q, hq, h5, h6, h7⟩ := h'
            exact ⟨q, (hD' q).2 ⟨hq, .inr ⟨c, hc, s, hs, h4, h6, fun r hr hrq => h7 r hr hrq⟩⟩, h5⟩
        obtain ⟨hpP, h4 | ⟨c, -, s, -, h4, h5, h6⟩⟩ := (hD' p).1 hp
        · exact ⟨p, hpg, hpP, h4⟩
        · have hc := h.ne_mem le_rfl (hv i) h4
          have h7 := h3 (ev g c) (h.mem_ev.2 ⟨c, s, h4, h.up hpg h5, rfl⟩)
          rw [snoc_ev, hN h _ (hsN hc)] at h7
          obtain ⟨q, hq, h7⟩ := h7
          obtain ⟨r, -, h8, h9⟩ := h.dir hpg hq
          exact (h6 r h8.1 h8 (hQ.mono hP h7 h9)).elim
      · rintro ⟨p, hp, -, h3⟩ x hx
        obtain ⟨c, s, h4, hs, rfl⟩ := h.mem_ev.1 hx
        have hc := h.ne_mem le_rfl (hv i) h4
        rw [snoc_ev, hN h _ (hsN hc)]
        obtain ⟨q, hq, h5, h6⟩ := h.dir hp hs
        obtain ⟨D, hD, hD'⟩ := h.sep_mem (v := Fin.snoc v c) (D := fun p => Q A P R p (Fin.snoc v c))
          (θ := fun A e p => Q A (e (Fin.castAdd (m + 1) 0)) (e (Fin.castAdd (m + 1) 1)) p
            fun i => e (Fin.natAdd 2 i))
          (by
            simp only [Fin.init]
            exact h1 (.var _) (.var _) (.var _) fun i => .var _) (hsN hc) fun p => by
              simp only [Fin.append_left, Fin.append_right]; rfl
        obtain ⟨t, ht, htg⟩ := h.meets_below le_rfl hD hq fun t ht => by
          obtain ⟨w, hw, h7, h8⟩ := h3 c (mem_el h4) s h4.1 h4 t ht.1 (hP.trans ht h5) (hP.trans ht h6)
          exact ⟨w, (hD' w).2 ⟨hw, h8⟩, h7⟩
        exact ⟨t, htg, ((hD' t).1 ht).2⟩

theorem UP.of_sf {k n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : SF k P) : UP P :=
  let ⟨φ, _, h⟩ := h; ⟨φ, h⟩

/-- An existential statement about the images of elements of `M` has a witness in the range of `σ`. -/
theorem SigmaElem.sf_ex {V : Type u} [L.Structure V] [IsZF V] {k l m : ℕ} {M σ : V}
    (h : SigmaElem l M σ) {P : ∀ A : ZModel.{u}, (Fin m → A) → A → Prop}
    (hP : SF (k + 1) fun A (c : Fin (m + 1) → A) => P A (Fin.init c) (c (Fin.last m))) (hk : k + 1 ≤ l)
    {c : Fin m → V} (hc : ∀ i, c i ∈ M) (hx : ∃ x, P ⟨V⟩ (fun i => app σ (c i)) x) :
    ∃ x, x ∈ M ∧ P ⟨V⟩ (fun i => app σ (c i)) (app σ x) := by
  obtain ⟨ψ, hψ, h1⟩ := hP
  obtain ⟨x, hx⟩ := hx
  have h2 : (∃' ψ).Realize Empty.elim fun i => app σ (c i) := by
    rw [BoundedFormula.realize_ex]
    exact ⟨x, (h1 ⟨V⟩ _).1 (by simpa using hx)⟩
  obtain ⟨y, hy, h3⟩ := rIn_ex.1 ((h.realize hk (.ex hψ) hc).2 h2)
  refine ⟨y, hy, ?_⟩
  have h4 := (h1 ⟨V⟩ _).2 ((h.realize hk hψ (Fin.lastCases (by simpa using hy) fun i => by
    simpa using hc i)).1 h3)
  simpa [Fin.init_def] using h4

/-- `Q` is a strong forcing relation for the `Σ_k` formula `φ` over transitive sets `N` with a
`Σ_{k+3}`-elementary embedding in the universe. The relation is evaluated at the images. -/
def StrNS {m : ℕ} (k : ℕ) (φ : L.BoundedFormula Empty m)
    (Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop) : Prop :=
  ∀ {A : ZModel.{u}} {N j P R g : A}, SetGen (k + 3) N j P R g → ∀ v : Fin m → A, (∀ i, v i ∈ N) →
    (RIn (repl N (ev g)) φ (fun i => ev g (v i)) ↔
      ∃ p, p ∈ g ∧ Q A (app j P) (app j R) (app j p) fun i => app j (v i))

/-- A strong forcing relation of a `Σ_k` formula that is `Σ_{k+1}`. -/
theorem exists_strF {k m : ℕ} {φ : L.BoundedFormula Empty m} (hφ : IsSigmaF k φ) :
    ∃ Q : ∀ A : ZModel.{u}, A → A → A → (Fin m → A) → Prop, StrF φ Q ∧
      (SF (k + 1) fun A (c : Fin (3 + m) → A) => Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1))
        (c (Fin.castAdd m 2)) fun i => c (Fin.natAdd 3 i)) ∧ StrNS k φ Q := by
  induction hφ with
  | @zero m φ h =>
    obtain ⟨Q, hQ, h1, hN⟩ := exists_strF_delta0 h
    refine ⟨Q, hQ, .of_s1 (h1 (.var _) (.var _) (.var _) fun i => .var _).pos,
      fun {A N j P R g} h' v hv => ?_⟩
    rw [rIn_iff_of_delta0 (h'.isTrans_ext (by omega)) h fun i => (mem_repl).2 ⟨_, hv i, rfl⟩,
      hN (h'.of_le (by omega)) v hv]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have h2 := h'.elem.d1 (by omega) h'.trans (h1 (f := fun _ c => c (Fin.castAdd m 0))
      (g := fun _ c => c (Fin.castAdd m 1)) (h := fun _ c => c (Fin.castAdd m 2))
        (v := fun i _ c => c (Fin.natAdd 3 i)) (.var _) (.var _) (.var _) fun i => .var _)
          (c := Fin.append ![P, R, p] v) (Fin.addCases (fun i => by
            rw [Fin.append_left]; fin_cases i
            exacts [h'.memP, h'.memR, h'.mem_N (h'.mem_P hp)]) fun i => by
              rw [Fin.append_right]; exact hv i)
    simp only [Fin.append_left, Fin.append_right] at h2
    exact h2.symm
  | @neg k m φ _ ih =>
    obtain ⟨Q, hQ, h1, hN⟩ := ih
    refine ⟨fun A P R p v => p ∈ P ∧ ∀ q, Le P R q p → ¬ Q A P R q v, ⟨fun h => h.1,
      fun hP h hq => ⟨hq.1, fun r hr => h.2 r (hP.trans hr hq)⟩, fun h => ?_, fun {A ℙ} G v => ?_⟩, ?_, fun {A N j P R g} h v hv => ?_⟩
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
    · have hP := h.isPoset_image (by omega)
      have h0 : ∀ {p}, p ∈ g → ∀ i, (Fin.append ![P, R, p] v : Fin (3 + m) → A) i ∈ N := fun hp =>
        Fin.addCases (fun i => by
          rw [Fin.append_left]; fin_cases i
          exacts [h.memP, h.memR, h.mem_N (h.mem_P hp)]) fun i => by rw [Fin.append_right]; exact hv i
      rw [show RIn (repl N (ev g)) φ.not (fun i => ev g (v i)) ↔
        ¬ RIn (repl N (ev g)) φ fun i => ev g (v i) from Iff.rfl, hN (h.of_le (by omega)) v hv]
      constructor
      · intro h2
        -- the set of the conditions that decide the formula
        let P₁ : ∀ A : ZModel.{u}, (Fin (2 + m) → A) → A → Prop := fun A c D =>
          ∀ p, p ∈ c (Fin.castAdd m 0) → (p ∈ D ↔
            Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) p (fun i => c (Fin.natAdd 2 i)) ∨
              ¬ ∃ q, Le (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q p ∧
                Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q fun i => c (Fin.natAdd 2 i))
        have hQr : ∀ {l : ℕ} (i₀ i₁ i₂ : Fin l) (w : Fin m → Fin l), SF (k + 1) fun A (c : Fin l → A) =>
            Q A (c i₀) (c i₁) (c i₂) fun i => c (w i) := fun i₀ i₁ i₂ w =>
          (h1.rename (Fin.append ![i₀, i₁, i₂] w)).congr fun A c => by
            simp only [Function.comp, Fin.append_left, Fin.append_right]; rfl
        have hF : ∀ {l : ℕ} (i₀ i₁ i₂ : Fin l) (w : Fin m → Fin l), SF (k + 1) fun A (c : Fin l → A) =>
            ∃ q, Le (c i₀) (c i₁) q (c i₂) ∧ Q A (c i₀) (c i₁) q fun i => c (w i) := fun i₀ i₁ i₂ w =>
          SF.ex (P := fun A c q => Le (c i₀) (c i₁) q (c i₂) ∧ Q A (c i₀) (c i₁) q fun i => c (w i))
            (.and ((SF.of_s1 (D1.le (.var i₀.castSucc) (.var i₁.castSucc) (.var (Fin.last _))
              (.var i₂.castSucc)).pos).mono (by omega))
                (hQr i₀.castSucc i₁.castSucc (Fin.last _) fun i => (w i).castSucc))
        have hP₁ : SF (k + 3) fun A (c : Fin (2 + m + 1) → A) =>
            P₁ A (Fin.init c) (c (Fin.last _)) := by
          have h3 := hQr (l := 2 + m + 2) (Fin.castAdd m 0).castSucc.castSucc
            (Fin.castAdd m 1).castSucc.castSucc (Fin.last _) fun i => (Fin.natAdd 2 i).castSucc.castSucc
          have h4 := hF (l := 2 + m + 2) (Fin.castAdd m 0).castSucc.castSucc
            (Fin.castAdd m 1).castSucc.castSucc (Fin.last _) fun i => (Fin.natAdd 2 i).castSucc.castSucc
          have h5 : D1 fun A (c : Fin (2 + m + 2) → A) =>
            c (Fin.last _) ∈ c (Fin.last (2 + m)).castSucc := .mem (.var _) (.var _)
          have h6 : D1 fun A (c : Fin (2 + m + 2) → A) =>
            c (Fin.last _) ∈ c (Fin.castAdd m 0).castSucc.castSucc := .mem (.var _) (.var _)
          have h7 := SF.ex (k := k + 1) (n := 2 + m + 1) (P := fun A c p => p ∈ c (Fin.castAdd m 0).castSucc ∧
            ((p ∈ c (Fin.last _) ∧ (¬ Q A (c (Fin.castAdd m 0).castSucc) (c (Fin.castAdd m 1).castSucc) p
                (fun i => c (Fin.natAdd 2 i).castSucc) ∧
              ∃ q, Le (c (Fin.castAdd m 0).castSucc) (c (Fin.castAdd m 1).castSucc) q p ∧
                Q A (c (Fin.castAdd m 0).castSucc) (c (Fin.castAdd m 1).castSucc) q
                  fun i => c (Fin.natAdd 2 i).castSucc)) ∨
            (p ∉ c (Fin.last _) ∧ (Q A (c (Fin.castAdd m 0).castSucc) (c (Fin.castAdd m 1).castSucc) p
                (fun i => c (Fin.natAdd 2 i).castSucc) ∨
              ¬ ∃ q, Le (c (Fin.castAdd m 0).castSucc) (c (Fin.castAdd m 1).castSucc) q p ∧
                Q A (c (Fin.castAdd m 0).castSucc) (c (Fin.castAdd m 1).castSucc) q
                  fun i => c (Fin.natAdd 2 i).castSucc))))
            (.and ((SF.of_s1 h6.pos).mono (by omega)) (.or
              (.and ((SF.of_s1 h5.pos).mono (by omega)) (.and h3.not (h4.mono (by omega))))
              (.and ((SF.of_s1 h5.neg).mono (by omega)) (.or (h3.mono (by omega)) h4.not))))
          refine h7.not.congr fun A c => ?_
          rw [not_exists]
          have h8 : ∀ a b c d : Prop, (a → (b ↔ c ∨ ¬ d)) ↔
              ¬ (a ∧ ((b ∧ (¬ c ∧ d)) ∨ (¬ b ∧ (c ∨ ¬ d)))) := fun a b c d => by tauto
          exact forall_congr' fun p => h8 _ _ _ _
        obtain ⟨D, hD, hD'⟩ := h.elem.sf_ex (k := k + 2) hP₁ (by omega) (c := Fin.append ![P, R] v)
          (Fin.addCases (fun i => by
            rw [Fin.append_left]; fin_cases i
            exacts [h.memP, h.memR]) fun i => by rw [Fin.append_right]; exact hv i) (by
              have hd : DP fun d : Fin 1 → A =>
                  Q A (app j P) (app j R) (d 0) (fun i => app j (v i)) ∨
                    ¬ ∃ q, Le (app j P) (app j R) q (d 0) ∧
                      Q A (app j P) (app j R) q fun i => app j (v i) := by
                have hd1 := fun {n} {f : (Fin n → A) → A} (hf : DT f) =>
                  UP.dp_app (UP.of_sf h1) (.const (app j P)) (.const (app j R)) hf
                    fun i => .const (app j (v i))
                prove_def
              refine ⟨sep (app j P) fun p => Q A (app j P) (app j R) p (fun i => app j (v i)) ∨
                ¬ ∃ q, Le (app j P) (app j R) q p ∧
                  Q A (app j P) (app j R) q fun i => app j (v i), ?_⟩
              simp only [P₁, Fin.append_left, Fin.append_right]
              exact fun p hp => (mem_sep hd).trans (and_iff_right hp))
        simp only [P₁, Fin.append_left, Fin.append_right] at hD'
        replace hD' : ∀ p, p ∈ P → (p ∈ D ↔ Q A (app j P) (app j R) (app j p) (fun i => app j (v i)) ∨
            ¬ ∃ q, Le (app j P) (app j R) q (app j p) ∧
              Q A (app j P) (app j R) q fun i => app j (v i)) := fun p hp =>
          (h.app_mem_iff (by omega) (h.mem_N hp) hD).symm.trans (hD' _ (h.mem_image (by omega) hp))
        obtain ⟨p, hp, hpg⟩ := h.gen.2.2.2 D hD fun p hp => by
          by_cases h3 : ∃ q, Le (app j P) (app j R) q (app j p) ∧
              Q A (app j P) (app j R) q fun i => app j (v i)
          · obtain ⟨q, hq, h4, h5⟩ := h.elem.sf_ex (k := k) (P := fun A c q =>
              Le (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q (c (Fin.castAdd m 2)) ∧
                Q A (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) q fun i => c (Fin.natAdd 3 i))
              (.and ((SF.of_s1 (D1.le (.var (Fin.castAdd m 0).castSucc) (.var (Fin.castAdd m 1).castSucc)
                (.var (Fin.last _)) (.var (Fin.castAdd m 2).castSucc)).pos).mono (by omega))
                  (hQr (Fin.castAdd m 0).castSucc (Fin.castAdd m 1).castSucc (Fin.last _)
                    fun i => (Fin.natAdd 3 i).castSucc)) (by omega) (c := Fin.append ![P, R, p] v)
              (Fin.addCases (fun i => by
                rw [Fin.append_left]; fin_cases i
                exacts [h.memP, h.memR, h.mem_N hp]) fun i => by rw [Fin.append_right]; exact hv i)
              (by simp only [Fin.append_left, Fin.append_right]; exact h3)
            simp only [Fin.append_left, Fin.append_right] at h4 h5
            have hqP : q ∈ P := (h.app_mem_iff (by omega) hq h.memP).1 h4.1
            exact ⟨q, (hD' q hqP).2 (.inl h5), (h.le_iff (by omega) hqP hp).1 h4⟩
          · exact ⟨p, (hD' p hp).2 (.inr h3), h.poset.refl hp⟩
        rcases (hD' p (h.mem_P hpg)).1 hp with h3 | h3
        · exact (h2 ⟨p, hpg, h3⟩).elim
        · exact ⟨p, hpg, h.mem_image (by omega) (h.mem_P hpg), fun q hq h4 => h3 ⟨q, hq, h4⟩⟩
      · rintro ⟨p, hp, -, h2⟩ ⟨q, hq, h3⟩
        obtain ⟨r, hr, h4, h5⟩ := h.dir hp hq
        exact h2 _ ((h.le_iff (by omega) (h.mem_P hr) (h.mem_P hp)).2 h4)
          (hQ.mono hP h3 ((h.le_iff (by omega) (h.mem_P hr) (h.mem_P hq)).2 h5))
  | @ex k m φ _ ih =>
    obtain ⟨Q, hQ, h1, hN⟩ := ih
    refine ⟨fun A P R p v => ∃ a, Q A P R p (Fin.snoc v a), ⟨fun ⟨a, h⟩ => hQ.mem h,
      fun hP ⟨a, h⟩ hq => ⟨a, hQ.mono hP h hq⟩, fun h => exists_congr fun a => hQ.congr h,
        fun {A ℙ} G v => ?_⟩, SF.ex (P := fun A c a => Q A (c (Fin.castAdd m 0))
          (c (Fin.castAdd m 1)) (c (Fin.castAdd m 2)) (Fin.snoc (fun i => c (Fin.natAdd 3 i)) a))
            (h1.congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))),
              fun {A N j P R g} h v hv => ?_⟩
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
    · have hs : ∀ {a}, a ∈ N → ∀ i, (Fin.snoc v a : Fin (m + 1) → A) i ∈ N := fun ha =>
        Fin.lastCases (by simpa using ha) fun i => by simpa using hv i
      have hs' : ∀ a, (fun i => app j ((Fin.snoc v a : Fin (m + 1) → A) i)) =
          Fin.snoc (fun i => app j (v i)) (app j a) := fun a =>
        funext (Fin.lastCases (by simp) fun i => by simp)
      rw [rIn_ex]
      constructor
      · rintro ⟨x, hx, h2⟩
        obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hx
        rw [snoc_ev, hN h _ (hs ha)] at h2
        obtain ⟨p, hp, h2⟩ := h2
        exact ⟨p, hp, app j a, by rwa [hs'] at h2⟩
      · rintro ⟨p, hp, a, h2⟩
        obtain ⟨b, hb, h3⟩ := h.elem.sf_ex (P := fun A c a => Q A (c (Fin.castAdd m 0))
          (c (Fin.castAdd m 1)) (c (Fin.castAdd m 2)) (Fin.snoc (fun i => c (Fin.natAdd 3 i)) a))
            (h1.congr fun A c => iff_of_eq (congrArg _ (funext fun i =>
              Fin.lastCases (by simp) (fun i => by simp; rfl) i))) (by omega)
            (c := Fin.append ![P, R, p] v) (Fin.addCases (fun i => by
              rw [Fin.append_left]; fin_cases i
              exacts [h.memP, h.memR, h.mem_N (h.mem_P hp)]) fun i => by
                rw [Fin.append_right]; exact hv i)
            ⟨a, by simp only [Fin.append_left, Fin.append_right]; exact h2⟩
        simp only [Fin.append_left, Fin.append_right] at h3
        refine ⟨ev g b, (mem_repl).2 ⟨b, hb, rfl⟩, ?_⟩
        rw [snoc_ev, hN h _ (hs hb)]
        exact ⟨p, hp, by rw [hs']; exact h3⟩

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
    obtain ⟨Q, hQ, h1, -⟩ := exists_strF_delta0 hφ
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
      obtain ⟨Q, hQ, ⟨ψ, hψ, h1⟩, -⟩ := exists_strF.{u} hφ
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
