module

public import DerivedModel.Section6.RstarForcing
public import DerivedModel.Section7.ReflectionHomogeneity

/-!
# One formula for the statements about `ℝ*` and `Hom*`

Let `l` be an ordinal of a countable model `A` of ZFC. A statement about `ℝ*`, `Hom*` and elements
of `A` that is interpreted in the extension of `A` by `Col(ω, <l)` is a statement about `A`, because
the collapse is homogeneous. In the proof of Theorem 9.3 of J. R. Steel, *The derived model
theorem*, such statements about the collapse are moved by an elementary embedding. For this one
formula has to define them in all models `A`.

* `UDecided P`: the relation `P` between a model `A`, an ordinal `l`, a generic filter `G` on
  `Col(ω, <l)` and elements of `A` is decided by the conditions in `G`, by one formula for all `A`.
  This is the uniform version of `Decided`.
* `UDecided.eq_Rstar`, `UDecided.eq_Homstar`: the relations `G.val ρ = ℝ*` and `G.val η = Hom*`.
* `exists_up_homstar`: one formula defines in all models the statements about `ℝ*`, `Hom*` and
  elements of the ground model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- Relations between a model `A`, an element `l`, a generic filter on `Col(ω, <l)` and `n` elements
of `A`. -/
abbrev ColRel (n : ℕ) : Type (u + 1) :=
  ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l : A), Generic (levyCol l) → (Fin n → A) → Prop

/-- The relation `P` is decided by the conditions in the generic filter, by one formula for all
countable models of ZFC and all ordinals `l`. -/
def UDecided {n : ℕ} (P : ColRel.{u} n) : Prop :=
  ∃ S : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A → Prop,
    (UP.{u} fun A (c : Fin (n + 2) → A) => S A (Fin.init c) (c (Fin.last _))) ∧
      ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l : A), IsOrd l →
        ∀ (G : Generic (levyCol l)) (c : Fin n → A), P A l G c ↔ ∃ p, p ∈ G ∧ S ⟨A⟩ (Fin.cons l c) p

namespace UDecided

variable {n k : ℕ} {P Q : ColRel.{u} n}

theorem congr (h : UDecided P) (h1 : ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l : A),
    IsOrd l → ∀ (G : Generic (levyCol l)) (c : Fin n → A), Q A l G c ↔ P A l G c) : UDecided Q :=
  let ⟨S, hS, h⟩ := h; ⟨S, hS, fun A _ _ _ l hl G c => (h1 A l hl G c).trans (h A l hl G c)⟩

theorem up₀ {Q : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hQ : UP.{u} Q) :
    UDecided fun A _ _ _ l _ c => Q ⟨A⟩ (Fin.cons l c) :=
  ⟨fun A c _ => Q A c, hQ.init, fun _ _ _ _ _ _ G _ => let ⟨p, hp⟩ := G.exists_mem
    ⟨fun h => ⟨p, hp, h⟩, fun ⟨_, _, h⟩ => h⟩⟩

theorem mem {f : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A} (hf : UT f) :
    UDecided fun A _ _ _ l G c => f ⟨A⟩ (Fin.cons l c) ∈ G :=
  ⟨fun A c p => p = f A c, .eq (.var _) hf.comp_init, fun _ _ _ _ _ _ _ _ =>
    ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩⟩

/-- The truth of a uniformly definable predicate at values of names. -/
theorem up {Q : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hQ : UP.{u} Q)
    {t : Fin k → ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A} (ht : ∀ i, UT (t i)) :
    UDecided fun A _ _ _ l G c => Q ⟨G.Ext⟩ fun i => G.val (t i ⟨A⟩ (Fin.cons l c)) := by
  obtain ⟨φ, hφ⟩ := hQ
  refine ⟨fun A c p => Forces (colP (c 0)) (colR (c 0)) φ p fun i => t i A c, ?_, fun A _ _ _ l _ G c =>
    (hφ ⟨G.Ext⟩ _).trans (G.realize_iff φ _)⟩
  exact .forces φ (f := fun _ c => colP (Fin.init c 0)) (g := fun _ c => colR (Fin.init c 0))
    (h := fun _ c => c (Fin.last _)) (v := fun i A c => t i A (Fin.init c)) (by unfold Fin.init; prove_up)
      (by unfold Fin.init; prove_up) (.var _) fun i => (ht i).comp_init

theorem and (hP : UDecided P) (hQ : UDecided Q) : UDecided fun A _ _ _ l G c => P A l G c ∧ Q A l G c := by
  obtain ⟨S, hS, h⟩ := hP
  obtain ⟨S', hS', h'⟩ := hQ
  refine ⟨fun A c p => (∃ q, S A c q ∧ Le (colP (c 0)) (colR (c 0)) p q) ∧
    ∃ q, S' A c q ∧ Le (colP (c 0)) (colR (c 0)) p q, ?_, fun A _ _ _ l hl G c => ?_⟩
  · have h0 : UP.{u} fun A (c : Fin (n + 3) → A) => Le (colP (Fin.init (Fin.init c) 0))
        (colR (Fin.init (Fin.init c) 0)) (Fin.init c (Fin.last _)) (c (Fin.last _)) := by
      unfold Fin.init Le; prove_up
    exact .and (.ex (.and hS.last₂ h0)) (.ex (.and hS'.last₂ h0))
  refine (and_congr (h A l hl G c) (h' A l hl G c)).trans ?_
  constructor
  · rintro ⟨⟨p, hp, h1⟩, q, hq, h2⟩
    obtain ⟨r, hr, h3, h4⟩ := G.dir hp hq
    exact ⟨r, hr, ⟨p, h1, h3⟩, q, h2, h4⟩
  · rintro ⟨p, hp, ⟨q, h1, h2⟩, r, h3, h4⟩
    exact ⟨⟨q, G.up hp h2, h1⟩, r, G.up hp h4, h3⟩

theorem not (hP : UDecided P) : UDecided fun A _ _ _ l G c => ¬ P A l G c := by
  obtain ⟨S, hS, h⟩ := hP
  refine ⟨fun A c p => p ∈ colP (c 0) ∧ ∀ q r, Le (colP (c 0)) (colR (c 0)) q p →
    Le (colP (c 0)) (colR (c 0)) q r → ¬ S A c r, ?_, fun A _ _ _ l hl G c => ?_⟩
  · refine .and (by unfold Fin.init; prove_up) (.all (.all (.imp ?_ (.imp ?_ hS.last₃.not)))) <;>
      · unfold Fin.init Le; prove_up
  constructor
  · intro hn
    let D : A → Prop := fun p => (p ∈ colP l ∧ ∀ q r, Le (colP l) (colR l) q p → Le (colP l) (colR l) q r →
        ¬ S ⟨A⟩ (Fin.cons l c) r) ∨ ∃ r, Le (colP l) (colR l) p r ∧ S ⟨A⟩ (Fin.cons l c) r
    have hd : DP fun d : Fin 1 → A => D (d 0) := by
      have h1 : DP fun d : Fin 1 → A => S ⟨A⟩ (Fin.cons l c) (d 0) := (hS.dp ⟨A⟩).fix (Fin.cons l c)
      have h2 : ∀ {m : ℕ} {f : (Fin m → A) → A}, DT f → DP fun d => S ⟨A⟩ (Fin.cons l c) (f d) := fun hf =>
        DP.comp₁ h1 hf
      prove_def
    obtain ⟨p, hp, h1 | ⟨r, h1, h2⟩⟩ := G.meets' (D := D) hd fun q hq => by
      by_cases h1 : ∀ q' r, Le (colP l) (colR l) q' q → Le (colP l) (colR l) q' r → ¬ S ⟨A⟩ (Fin.cons l c) r
      · exact ⟨q, (levyCol l).isPoset.refl hq, .inl ⟨hq, h1⟩⟩
      · simp only [not_forall, not_not] at h1
        obtain ⟨q', r, h2, h3, h4⟩ := h1
        exact ⟨q', h2, .inr ⟨r, h3, h4⟩⟩
    · exact ⟨p, hp, h1⟩
    · exact (hn ((h A l hl G c).2 ⟨r, G.up hp h1, h2⟩)).elim
  · rintro ⟨p, hp, -, h1⟩ h2
    obtain ⟨r, hr, h3⟩ := (h A l hl G c).1 h2
    obtain ⟨q, -, h4, h5⟩ := G.dir hp hr
    exact h1 q r h4 h5 h3

theorem imp (hP : UDecided P) (hQ : UDecided Q) : UDecided fun A _ _ _ l G c => P A l G c → Q A l G c :=
  (hP.and hQ.not).not.congr fun _ _ _ _ _ _ _ _ => by tauto

theorem iff (hP : UDecided P) (hQ : UDecided Q) : UDecided fun A _ _ _ l G c => P A l G c ↔ Q A l G c :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ _ _ _ _ _ _ _ => iff_iff_implies_and_implies

/-- Quantifiers over the ground model, hence also over the names. -/
theorem ex {P : ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l : A), Generic (levyCol l) →
      (Fin n → A) → A → Prop}
    (h : UDecided fun A _ _ _ l G (c : Fin (n + 1) → A) => P A l G (Fin.init c) (c (Fin.last n))) :
    UDecided fun A _ _ _ l G c => ∃ x, P A l G c x := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨fun A c p => ∃ x, S A (Fin.snoc c x) p, .ex ?_, fun A _ _ _ l hl G c => ?_⟩
  · refine (hS.rename (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _))
      (Fin.last (n + 1)).castSucc)).congr fun A c => ?_
    refine iff_of_eq (congrArg₂ (S A) (funext fun i => ?_) ?_)
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
    · simp [Fin.init]
  have h1 : ∀ x, P A l G c x ↔ ∃ p, p ∈ G ∧ S ⟨A⟩ (Fin.snoc (Fin.cons l c) x) p := fun x => by
    have h1 := h A l hl G (Fin.snoc c x)
    rw [Fin.cons_snoc_eq_snoc_cons] at h1
    simpa using h1
  simp only [h1]
  exact ⟨fun ⟨x, p, hp, h⟩ => ⟨p, hp, x, h⟩, fun ⟨p, hp, x, h⟩ => ⟨x, p, hp, h⟩⟩

theorem all {P : ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l : A), Generic (levyCol l) →
      (Fin n → A) → A → Prop}
    (h : UDecided fun A _ _ _ l G (c : Fin (n + 1) → A) => P A l G (Fin.init c) (c (Fin.last n))) :
    UDecided fun A _ _ _ l G c => ∀ x, P A l G c x :=
  (UDecided.ex (P := fun A _ _ _ l G c x => ¬ P A l G c x) h.not).not.congr fun _ _ _ _ _ _ _ _ => by simp

/-- The relation `G.val ρ = ℝ*`. -/
theorem eq_Rstar (i : Fin n) : UDecided.{u} fun _ _ _ _ _ G c => G.val (c i) = Rstar G := by
  have h1 : UP.{u} fun M (c : Fin 2 → M) => c 0 ∈ c 1 := by prove_up
  have h2 : UP.{u} fun M (c : Fin 1 → M) => c 0 ∈ Rl M := by prove_up
  have h3 : UP.{u} fun M (c : Fin 4 → M) => c 0 = ev (c 1 ∩ c 2) (c 3) := by prove_up
  have hQ : UDecided fun A _ _ _ l G (c : Fin n → A) => ∀ σ, G.val σ ∈ G.val (c i) ↔
      G.val σ ∈ Rl G.Ext ∧ ∃ α, α ∈ l ∧ ∃ a, G.val σ =
        ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk a)) := by
    refine .all (.iff ?_ (.and ?_ (.ex (.and ?_ (.ex ?_)))))
    · refine (up h1 (t := ![fun _ d => d (Fin.last n).succ, fun _ d => d i.castSucc.succ]) fun j => ?_).congr
        fun _ _ _ _ _ _ _ _ => Iff.rfl
      fin_cases j <;> exact .var _
    · refine (up h2 (t := ![fun _ d => d (Fin.last n).succ]) fun j => ?_).congr fun _ _ _ _ _ _ _ _ => Iff.rfl
      fin_cases j; exact .var _
    · exact (up₀ (Q := fun _ d => d (Fin.last (n + 1)).succ ∈ d 0) (.mem (.var _) (.var _))).congr
        fun _ _ _ _ _ _ _ _ => Iff.rfl
    · refine (up h3 (t := ![fun _ d => d (Fin.last n).castSucc.castSucc.succ, fun _ d => genN (colP (d 0)),
        fun _ d => chk (colP (d (Fin.last (n + 1)).castSucc.succ)), fun _ d => chk (d (Fin.last (n + 2)).succ)])
          fun j => ?_).congr fun _ _ _ _ _ _ _ _ => Iff.rfl
      fin_cases j
      · exact .var _
      · exact show UT fun _ d => genN (colP (d 0)) by prove_up
      · exact show UT fun _ d => chk (colP (d (Fin.last (n + 1)).castSucc.succ)) by prove_up
      · exact show UT fun _ d => chk (d (Fin.last (n + 2)).succ) by prove_up
  refine hQ.congr fun A _ _ _ l hl G c => ?_
  constructor
  · intro h σ
    rw [h, mem_Rstar hl]; rfl
  · intro h
    refine SetModel.ext fun x => ?_
    obtain ⟨σ, rfl⟩ := G.val_surjective x
    rw [h, mem_Rstar hl]; rfl

/-- The relation `G.val η = Hom*`. -/
theorem eq_Homstar (i : Fin n) : UDecided.{u} fun _ _ _ _ _ G c => G.val (c i) = Homstar G := by
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  have h1 : UP.{u} fun M (c : Fin 2 → M) => c 0 ∈ c 1 := by prove_up
  have h3 : UP.{u} fun M (c : Fin 6 → M) => c 0 =
      proj (ev (c 1 ∩ c 2) (c 3)) (ev (c 1 ∩ c 2) (c 4)) ∩ c 5 := by prove_up
  have hQ : UDecided fun A _ _ _ l G (c : Fin n → A) => ∀ σ, G.val σ ∈ G.val (c i) ↔
      ∃ α, α ∈ l ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧ ∃ t y ρ,
        Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧ G.val ρ = Rstar G ∧ G.val σ =
          proj (ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk t)))
            (ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk y))) ∩ G.val ρ := by
    refine .all (.iff ?_ (.ex (.and ?_ (.ex (.and ?_ (.and ?_
      (.ex (.ex (.ex (.and ?_ (.and (eq_Rstar _) ?_)))))))))))
    · refine (up h1 (t := ![fun _ d => d (Fin.last n).succ, fun _ d => d i.castSucc.succ]) fun j => ?_).congr
        fun _ _ _ _ _ _ _ _ => Iff.rfl
      fin_cases j <;> exact .var _
    · exact (up₀ (Q := fun _ d => d (Fin.last (n + 1)).succ ∈ d 0) (.mem (.var _) (.var _))).congr
        fun _ _ _ _ _ _ _ _ => Iff.rfl
    · exact (mem (f := fun _ d => d (Fin.last (n + 2)).succ) (.var _)).congr fun _ _ _ _ _ _ _ _ => Iff.rfl
    · exact (up₀ (Q := fun _ d => d (Fin.last (n + 2)).succ ∈ colP (d (Fin.last (n + 1)).castSucc.succ))
        (by prove_up)).congr fun _ _ _ _ _ _ _ _ => Iff.rfl
    · refine (up₀ (Q := fun _ d => Forces (colP (d (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc.succ))
        (colR (d (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc.succ)) χ
          (d (Fin.last (n + 2)).castSucc.castSucc.castSucc.succ) fun j => ![chk (d 0), chk omega,
            d (Fin.last (n + 4)).castSucc.succ, d (Fin.last (n + 3)).castSucc.castSucc.succ] j)
              (.forces χ (v := fun j _ d => ![chk (d 0), chk omega,
                d (Fin.last (n + 4)).castSucc.succ, d (Fin.last (n + 3)).castSucc.castSucc.succ] j)
                (by prove_up) (by prove_up) (by prove_up) fun j => ?_)).congr fun _ _ _ _ _ _ _ _ => Iff.rfl
      fin_cases j <;> prove_up
    · refine (up h3 (t := ![fun _ d => d (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.succ,
        fun _ d => genN (colP (d 0)),
        fun _ d => chk (colP (d (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc.succ)),
        fun _ d => chk (d (Fin.last (n + 3)).castSucc.castSucc.succ),
        fun _ d => chk (d (Fin.last (n + 4)).castSucc.succ), fun _ d => d (Fin.last (n + 5)).succ])
          fun j => ?_).congr fun _ _ _ _ _ _ _ _ => Iff.rfl
      fin_cases j
      · exact .var _
      · exact show UT fun _ d => genN (colP (d 0)) by prove_up
      · exact show UT fun _ d => chk (colP
          (d (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc.succ)) by prove_up
      · exact show UT fun _ d => chk (d (Fin.last (n + 3)).castSucc.castSucc.succ) by prove_up
      · exact show UT fun _ d => chk (d (Fin.last (n + 4)).castSucc.succ) by prove_up
      · exact .var _
  refine hQ.congr fun A _ _ _ l hl G c => ?_
  have key : ∀ B : G.Ext, B ∈ Homstar G ↔ ∃ α, α ∈ l ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧ ∃ t y ρ,
        Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧ G.val ρ = Rstar G ∧ B =
          proj (ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk t)))
            (ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk y))) ∩ G.val ρ := fun B => by
    rw [mem_Homstar hl, isHomstar_iff hl hχ]
    refine exists_congr fun α => and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun t => exists_congr fun y => ?_
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨ρ, hρ⟩ := G.val_surjective (Rstar G)
      exact ⟨ρ, h1, hρ, by rw [hρ]; exact h2⟩
    · rintro ⟨ρ, h1, hρ, h2⟩
      exact ⟨h1, by rw [hρ] at h2; exact h2⟩
  constructor
  · intro h σ
    rw [h, key]
  · intro h
    refine SetModel.ext fun x => ?_
    obtain ⟨σ, rfl⟩ := G.val_surjective x
    rw [h, key]

end UDecided

/-- The names of `ℝ*`, of `Hom*` and of elements of the ground model, as terms in these elements and
in names of `ℝ*` and `Hom*`. -/
noncomputable def nmHom {n : ℕ} : Fin (n + 2) → ∀ A : ZModel.{u}, (Fin (n + 3) → A) → A :=
  Fin.cons (fun _ d => d (Fin.last n).castSucc.succ) (Fin.cons (fun _ d => d (Fin.last (n + 1)).succ)
    fun i _ d => chk (d i.castSucc.castSucc.succ))

/-- A property of `ℝ*`, `Hom*` and elements of the ground model is decided by the conditions. -/
theorem UDecided.homstar {n : ℕ} {Q : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → Prop} (hQ : UP.{u} Q) :
    UDecided.{u} fun _ _ _ _ _ H (v : Fin n → _) =>
      Q ⟨H.Ext⟩ (Fin.cons (Rstar H) (Fin.cons (Homstar H) fun i => H.chkEmb (v i))) := by
  have h1 : UDecided.{u} fun A _ _ _ l H (c : Fin (n + 2) → A) =>
      Q ⟨H.Ext⟩ fun j => H.val (nmHom j ⟨A⟩ (Fin.cons l c)) := by
    refine .up hQ fun j => ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
    · exact .var _
    · exact .var _
    · exact show UT fun _ d => chk (d i.castSucc.castSucc.succ) by prove_up
  have h2 : UDecided.{u} fun A _ _ _ l H (v : Fin n → A) => ∃ ρ η, H.val ρ = Rstar H ∧
      H.val η = Homstar H ∧ Q ⟨H.Ext⟩ fun j => H.val (nmHom j ⟨A⟩
        (Fin.cons l (Fin.snoc (Fin.snoc v ρ : Fin (n + 1) → A) η : Fin (n + 2) → A))) := by
    refine .ex (.ex (.and ?_ (.and ?_ ?_)))
    · exact .eq_Rstar (Fin.last n).castSucc
    · exact .eq_Homstar (Fin.last (n + 1))
    · exact h1.congr fun _ _ _ _ _ _ _ _ => by rw [Fin.snoc_init_self, Fin.snoc_init_self]
  refine h2.congr fun A _ _ _ l _ H v => ?_
  have key : ∀ {ρ η : A}, H.val ρ = Rstar H → H.val η = Homstar H →
      (fun j => H.val (nmHom j ⟨A⟩
        (Fin.cons l (Fin.snoc (Fin.snoc v ρ : Fin (n + 1) → A) η : Fin (n + 2) → A)))) =
        (Fin.cons (Rstar H) (Fin.cons (Homstar H) fun i => H.chkEmb (v i)) : Fin (n + 2) → H.Ext) := by
    intro ρ η h3 h4
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
    · simp [nmHom, h3]
    · simp only [nmHom, Fin.cons_zero, Fin.cons_succ, Fin.snoc_last, h4]
    · simp only [nmHom, Fin.cons_succ, Fin.snoc_castSucc]; rfl
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := H.val_surjective (Rstar H)
    obtain ⟨η, hη⟩ := H.val_surjective (Homstar H)
    exact ⟨ρ, η, hρ, hη, by rw [key hρ hη]; exact h⟩
  · rintro ⟨ρ, η, hρ, hη, h⟩
    rw [key hρ hη] at h; exact h

/-- **Properties of `ℝ*` and `Hom*` in the ground model.** -/
theorem exists_up_homstar {n : ℕ} {Q : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → Prop} (hQ : UP.{u} Q) :
    ∃ P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop, UP.{u} P ∧
      ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l : A) (v : Fin n → A), IsOrd l →
        ∀ H : Generic (levyCol l), P ⟨A⟩ (Fin.cons l v) ↔
          Q ⟨H.Ext⟩ (Fin.cons (Rstar H) (Fin.cons (Homstar H) fun i => H.chkEmb (v i))) := by
  obtain ⟨S, hS, h⟩ := UDecided.homstar hQ
  refine ⟨fun A c => ∃ q, q ∈ colP (c 0) ∧ S A c q, .ex (.and (by prove_up) hS),
    fun A _ _ _ l v hl H => ⟨?_, fun h1 => ?_⟩⟩
  · rintro ⟨q, hq, h1⟩
    obtain ⟨s, hs, h6⟩ := exists_swap_mem isOrd_empty H hq (by
      obtain ⟨p, hp⟩ := H.exists_mem
      have h7 : q ∩ colS ∅ = ∅ := SetModel.ext fun z => by
        refine ⟨fun hz => ?_, fun hz => (notMem_empty z hz).elim⟩
        obtain ⟨β, n, v, ⟨hβ, -, -⟩, -⟩ := mem_colS.1 (mem_inter.1 hz).2
        exact (notMem_empty β hβ).elim
      rw [h7]
      exact H.up hp (le_colR.2 ⟨H.mem_P hp, mem_colP.2 ⟨empty_mem_fins _,
        fun _ _ _ hz => (notMem_empty _ hz).elim, fun _ _ _ hz => (notMem_empty _ hz).elim⟩,
          fun z hz => (notMem_empty z hz).elim⟩))
    obtain ⟨E, hE, -, hR, hH⟩ := exists_swG_equiv hl (fun z hz => (notMem_empty z hz).elim) H hs
    have h2 := (UP.iff_equiv hQ E _).2 ((h A l hl (swG H ∅ hs) v).2 ⟨q, h6, h1⟩)
    refine (iff_of_eq (congrArg (Q ⟨H.Ext⟩) (funext fun j => ?_))).1 h2
    refine Fin.cases hR (Fin.cases hH fun i => ?_) j
    exact hE (v i)
  · obtain ⟨q, hq, h2⟩ := (h A l hl H v).1 h1
    exact ⟨q, H.mem_P hq, h2⟩

end DerivedModel
