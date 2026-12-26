module

public import DerivedModel.Section7.Homstar

/-!
# Relations between names that are decided by conditions

Let `ℙ` be a forcing notion of a model `V` of ZF. A relation `P G c` between generic filters `G` on
`ℙ` and finite sequences `c` of elements of `V` is *decided by conditions* (`Decided ℙ P`) if there
is a definable relation `S` of `V` such that for all `G` and `c` the relation `P G c` holds if and
only if `S c p` for some `p ∈ G`. An example is the truth in `V[G]` of a formula at the values of
the names `c`. In contrast to formulas over `V[G]`, the class contains the relations that speak
about `V` as a subclass of `V[G]`.

* The class contains the definable relations of `V` (`Decided.dp`), the relation `f c ∈ G`
  (`Decided.mem`) and the truth of formulas and of uniformly definable predicates at values of names
  (`Decided.realize`, `Decided.up`). It is closed under propositional connectives and under
  quantifiers over `V`.
* For the Levy collapse, `G.val ρ = ℝ*`, `G.val η = HomSym l G` and `G.val η = Hom*` are decided by
  conditions (`Decided.eq_Rstar`, `Decided.eq_HomSym`, `Decided.eq_Homstar`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V} {n k : ℕ}

/-- The relation `P` between generic filters and finite sequences of elements of `V` is decided by
conditions, by a definable relation of `V`. -/
def Decided (ℙ : ForcingNotion V) (P : Generic ℙ → (Fin n → V) → Prop) : Prop :=
  ∃ S : (Fin n → V) → V → Prop, (DP fun c : Fin (n + 1) → V => S (Fin.init c) (c (Fin.last n))) ∧
    ∀ G c, P G c ↔ ∃ p, p ∈ G ∧ S c p

namespace Decided

variable {P Q : Generic ℙ → (Fin n → V) → Prop}

theorem congr (h : Decided ℙ P) (h1 : ∀ G c, Q G c ↔ P G c) : Decided ℙ Q :=
  let ⟨S, hS, h⟩ := h; ⟨S, hS, fun G c => (h1 G c).trans (h G c)⟩

theorem dp {Q : (Fin n → V) → Prop} (hQ : DP Q) : Decided ℙ fun _ c => Q c :=
  ⟨fun c _ => Q c, hQ.init, fun G _ => let ⟨p, hp⟩ := G.exists_mem
    ⟨fun h => ⟨p, hp, h⟩, fun ⟨_, _, h⟩ => h⟩⟩

theorem mem {f : (Fin n → V) → V} (hf : DT f) : Decided ℙ fun G c => f c ∈ G :=
  ⟨fun c p => p = f c, by prove_def, fun _ _ =>
    ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩⟩

/-- The truth of a formula at values of names. -/
theorem realize (φ : L.BoundedFormula Empty k) {t : Fin k → (Fin n → V) → V} (ht : ∀ i, DT (t i)) :
    Decided ℙ fun G c => φ.Realize Empty.elim fun i => G.val (t i c) :=
  ⟨fun c p => Forces ℙ.P ℙ.R φ p fun i => t i c,
    DP.forces φ (.const _) (.const _) (.var _) fun i => (ht i).comp_init,
    fun G _ => G.realize_iff φ _⟩

/-- The truth of a uniformly definable predicate at values of names. -/
theorem up {Q : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hQ : UP.{u} Q) {t : Fin k → (Fin n → V) → V}
    (ht : ∀ i, DT (t i)) : Decided ℙ fun G c => Q ⟨G.Ext⟩ fun i => G.val (t i c) :=
  let ⟨φ, hφ⟩ := hQ
  (realize φ ht).congr fun G _ => hφ ⟨G.Ext⟩ _

theorem and (hP : Decided ℙ P) (hQ : Decided ℙ Q) : Decided ℙ fun G c => P G c ∧ Q G c := by
  obtain ⟨S, hS, h⟩ := hP
  obtain ⟨S', hS', h'⟩ := hQ
  have hS₁ : DP fun c : Fin (n + 2) → V => S (Fin.init (Fin.init c)) (c (Fin.last _)) :=
    (hS.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _))).congr fun c => by
      refine iff_of_eq (congrArg₂ S (funext fun i => ?_) ?_) <;> simp [Fin.init]
  have hS₂ : DP fun c : Fin (n + 2) → V => S' (Fin.init (Fin.init c)) (c (Fin.last _)) :=
    (hS'.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _))).congr fun c => by
      refine iff_of_eq (congrArg₂ S' (funext fun i => ?_) ?_) <;> simp [Fin.init]
  refine ⟨fun c p => (∃ q, S c q ∧ Le ℙ.P ℙ.R p q) ∧ ∃ q, S' c q ∧ Le ℙ.P ℙ.R p q,
    .and (.ex (.and hS₁ (by prove_def))) (.ex (.and hS₂ (by prove_def))), fun G c => ?_⟩
  refine (and_congr (h G c) (h' G c)).trans ?_
  constructor
  · rintro ⟨⟨p, hp, h1⟩, q, hq, h2⟩
    obtain ⟨r, hr, h3, h4⟩ := G.dir hp hq
    exact ⟨r, hr, ⟨p, h1, h3⟩, q, h2, h4⟩
  · rintro ⟨p, hp, ⟨q, h1, h2⟩, r, h3, h4⟩
    exact ⟨⟨q, G.up hp h2, h1⟩, r, G.up hp h4, h3⟩

theorem not (hP : Decided ℙ P) : Decided ℙ fun G c => ¬ P G c := by
  obtain ⟨S, hS, h⟩ := hP
  have hS₁ : DP fun c : Fin (n + 3) → V =>
      S (Fin.init (Fin.init (Fin.init c))) (c (Fin.last _)) :=
    (hS.rename (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last _))).congr fun c => by
      refine iff_of_eq (congrArg₂ S (funext fun i => ?_) ?_) <;> simp [Fin.init]
  refine ⟨fun c p => p ∈ ℙ.P ∧ ∀ q r, Le ℙ.P ℙ.R q p → Le ℙ.P ℙ.R q r → ¬ S c r,
    .and (by prove_def) (.all (.all (.imp (by prove_def) (.imp (by prove_def) hS₁.not)))),
    fun G c => ?_⟩
  constructor
  · intro hn
    let D : V → Prop := fun p => (p ∈ ℙ.P ∧ ∀ q r, Le ℙ.P ℙ.R q p → Le ℙ.P ℙ.R q r →
        ¬ S c r) ∨ ∃ r, Le ℙ.P ℙ.R p r ∧ S c r
    have hd : DP fun d : Fin 1 → V => D (d 0) := by
      have h1 : DP fun d : Fin 1 → V => S c (d 0) := hS.fix c
      have h2 : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun d => S c (f d) := fun hf =>
        DP.comp₁ h1 hf
      prove_def
    obtain ⟨p, hp, h1 | ⟨r, h1, h2⟩⟩ := G.meets' (D := D) hd fun q hq => by
      by_cases h1 : ∀ q' r, Le ℙ.P ℙ.R q' q → Le ℙ.P ℙ.R q' r → ¬ S c r
      · exact ⟨q, ℙ.isPoset.refl hq, .inl ⟨hq, h1⟩⟩
      · simp only [not_forall, not_not] at h1
        obtain ⟨q', r, h2, h3, h4⟩ := h1
        exact ⟨q', h2, .inr ⟨r, h3, h4⟩⟩
    · exact ⟨p, hp, h1⟩
    · exact (hn ((h G c).2 ⟨r, G.up hp h1, h2⟩)).elim
  · rintro ⟨p, hp, -, h1⟩ h2
    obtain ⟨r, hr, h3⟩ := (h G c).1 h2
    obtain ⟨q, -, h4, h5⟩ := G.dir hp hr
    exact h1 q r h4 h5 h3

theorem or (hP : Decided ℙ P) (hQ : Decided ℙ Q) : Decided ℙ fun G c => P G c ∨ Q G c :=
  (hP.not.and hQ.not).not.congr fun _ _ => by tauto

theorem imp (hP : Decided ℙ P) (hQ : Decided ℙ Q) : Decided ℙ fun G c => P G c → Q G c :=
  (hP.and hQ.not).not.congr fun _ _ => by tauto

theorem iff (hP : Decided ℙ P) (hQ : Decided ℙ Q) : Decided ℙ fun G c => P G c ↔ Q G c :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ _ => iff_iff_implies_and_implies

/-- Quantifiers over `V`, hence also over the names. -/
theorem ex {P : Generic ℙ → (Fin n → V) → V → Prop}
    (h : Decided ℙ fun G (c : Fin (n + 1) → V) => P G (Fin.init c) (c (Fin.last n))) :
    Decided ℙ fun G c => ∃ x, P G c x := by
  obtain ⟨S, hS, h⟩ := h
  have hS₁ : DP fun c : Fin (n + 2) → V =>
      S (Fin.snoc (Fin.init (Fin.init c)) (c (Fin.last _))) (Fin.init c (Fin.last n)) :=
    (hS.rename (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _))
      (Fin.last n).castSucc)).congr fun c => by
      refine iff_of_eq (congrArg₂ S (funext fun i => ?_) ?_)
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
      · simp [Fin.init]
  refine ⟨fun c p => ∃ x, S (Fin.snoc c x) p, .ex hS₁, fun G c => ?_⟩
  have h1 : ∀ x, P G c x ↔ ∃ p, p ∈ G ∧ S (Fin.snoc c x) p := fun x => by
    have h1 := h G (Fin.snoc c x)
    simpa using h1
  simp only [h1]
  exact ⟨fun ⟨x, p, hp, h⟩ => ⟨p, hp, x, h⟩, fun ⟨p, hp, x, h⟩ => ⟨x, p, hp, h⟩⟩

theorem all {P : Generic ℙ → (Fin n → V) → V → Prop}
    (h : Decided ℙ fun G (c : Fin (n + 1) → V) => P G (Fin.init c) (c (Fin.last n))) :
    Decided ℙ fun G c => ∀ x, P G c x :=
  (Decided.ex (P := fun G c x => ¬ P G c x) h.not).not.congr fun _ _ => by simp

/-- Substitution of definable functions. -/
theorem subst {P : Generic ℙ → (Fin k → V) → Prop} (h : Decided ℙ P) {t : Fin k → (Fin n → V) → V}
    (ht : ∀ i, DT (t i)) : Decided ℙ fun G c => P G fun i => t i c := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨fun c p => S (fun i => t i c) p, ?_, fun G c => h G _⟩
  exact DP.closed₁ (P := S) hS (fun i => (ht i).comp_init) (.var _)

/-- A subset of a set of `V[G]` that is given by a relation decided by conditions belongs to
`V[G]`. -/
theorem exists_sep {G : Generic ℙ} {Q : G.Ext → Prop} (b : G.Ext)
    {P : Generic ℙ → (Fin (n + 1) → V) → Prop} (hP : Decided ℙ P) (c : Fin n → V)
    (h : ∀ σ, Q (G.val σ) ↔ P G (Fin.snoc c σ)) : ∃ d : G.Ext, ∀ x, x ∈ d ↔ x ∈ b ∧ Q x := by
  obtain ⟨S, hS, h1⟩ := hP
  refine exists_set_of_forced G b (S := fun σ q => S (Fin.snoc c σ) q) ?_ fun σ _ =>
    (h σ).trans (h1 G _)
  refine DP.closed₁ (P := S) hS (t := Fin.snoc (fun i _ => c i) fun d => d 0) (fun i => ?_) (.var 1)
    |>.congr fun d => iff_of_eq (congrArg₂ S (funext fun i => ?_) rfl)
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using DT.var _
    · simpa using DT.const _
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end Decided

/-! ### The Levy collapse -/

section Collapse

variable {V : Type u} [L.Structure V] [IsZFC V] {l : V} {n : ℕ}

theorem Decided.eq_Rstar (hl : IsOrd l) {f : (Fin n → V) → V} (hf : DT f) :
    Decided (levyCol l) fun G c => G.val (f c) = Rstar G := by
  have h1 : UP.{u} fun M (c : Fin 2 → M) => c 0 ∈ c 1 := by prove_up
  have h2 : UP.{u} fun M (c : Fin 1 → M) => c 0 ∈ Rl M := by prove_up
  have h3 : UP.{u} fun M (c : Fin 4 → M) => c 0 = ev (c 1 ∩ c 2) (c 3) := by prove_up
  have hQ : Decided (levyCol l) fun G (c : Fin n → V) => ∀ σ, G.val σ ∈ G.val (f c) ↔
      G.val σ ∈ Rl G.Ext ∧ ∃ α, α ∈ l ∧ ∃ a, G.val σ =
        ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk a)) := by
    refine .all (.iff ?_ (.and ?_ (.ex (.and (.dp ?_) (.ex ?_)))))
    · exact .up h1 (t := ![_, _]) fun i => by fin_cases i; exacts [.var _, hf.comp_init]
    · exact .up h2 (t := ![_]) fun i => by fin_cases i; exact .var _
    · prove_def
    · refine .up h3 (t := ![_, _, _, _]) fun i => ?_
      fin_cases i
      · exact .var (Fin.last n).castSucc.castSucc
      · exact .const _
      · exact .chk (.colP (.var (Fin.last _).castSucc))
      · exact .chk (.var _)
  refine hQ.congr fun G c => ?_
  constructor
  · intro h σ
    rw [h, mem_Rstar hl]; rfl
  · intro h
    refine SetModel.ext fun x => ?_
    obtain ⟨σ, rfl⟩ := G.val_surjective x
    rw [h, mem_Rstar hl]; rfl

/-- The relation `G.val η = HomSym l G` is decided by conditions. -/
theorem Decided.eq_HomSym [Countable V] {κ : V} (hκ : IsOrd κ) (l : V) {f : (Fin n → V) → V} (hf : DT f) :
    Decided (levyCol κ) fun G c => G.val (f c) = HomSym l G := by
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  have h1 : UP.{u} fun M (c : Fin 2 → M) => c 0 ∈ c 1 := by prove_up
  have h3 : UP.{u} fun M (c : Fin 6 → M) => c 0 =
      proj (ev (c 1 ∩ c 2) (c 3)) (ev (c 1 ∩ c 2) (c 4)) ∩ c 5 := by prove_up
  have hQ : Decided (levyCol κ) fun G (c : Fin n → V) => ∀ σ, G.val σ ∈ G.val (f c) ↔
      ∃ α, α ∈ κ ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧ ∃ t y ρ,
        Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧ G.val ρ = Rstar G ∧ G.val σ =
          proj (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk t)))
            (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk y))) ∩ G.val ρ := by
    refine .all (.iff ?_ (.ex (.and (.dp ?_) (.ex (.and (.mem ?_) (.and (.dp ?_)
      (.ex (.ex (.ex (.and (.dp ?_) (.and (.eq_Rstar hκ ?_) ?_)))))))))))
    · exact .up h1 (t := ![_, _]) fun i => by fin_cases i; exacts [.var _, hf.comp_init]
    · prove_def
    · exact .var _
    · prove_def
    · refine DP.forces χ (by prove_def) (by prove_def) (by prove_def) fun i => ?_
      fin_cases i <;> prove_def
    · exact .var _
    · refine .up h3 (t := ![_, _, _, _, _, _]) fun i => ?_
      fin_cases i
      · exact .var (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
      · exact .const _
      · exact .chk (.colP (.var (Fin.last _).castSucc.castSucc.castSucc.castSucc))
      · exact .chk (.var (Fin.last _).castSucc.castSucc)
      · exact .chk (.var (Fin.last _).castSucc)
      · exact .var _
  refine hQ.congr fun G c => ?_
  have key : ∀ A : G.Ext, A ∈ HomSym l G ↔ ∃ α, α ∈ κ ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧ ∃ t y ρ,
        Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧ G.val ρ = Rstar G ∧ A =
          proj (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk t)))
            (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk y))) ∩ G.val ρ := fun A => by
    rw [mem_homSym hκ, isHomSym_iff hκ hχ]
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

theorem Decided.eq_Homstar [Countable V] (hl : IsOrd l) {f : (Fin n → V) → V} (hf : DT f) :
    Decided (levyCol l) fun G c => G.val (f c) = Homstar G := .eq_HomSym hl l hf

end Collapse

end DerivedModel
