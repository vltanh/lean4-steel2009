module

public import DerivedModel.Section3.Closure
public import DerivedModel.Section7.ReflectionCodes
public import DerivedModel.Section8.Lemma8_2Formulas

/-!
# Theorem 3.6 with hereditarily countable parameters

Theorem 3.6 of J. R. Steel, *The derived model theorem*, for formulas whose parameters are
hereditarily countable sets. The parameters are replaced by reals that code them (`HCode`).

* `IsCo.wfr`, `NodeCode.map`: a code of a hereditarily countable set in the sense of `NodeCode`
  codes the same set in larger models.
* `HP.exFin`, `HP.allFin`: finitely many quantifiers and finite conjunctions in formulas over the
  hereditarily countable sets.
* `HP.hCode`: one formula over the hereditarily countable sets says that three reals code a set.
* `exists_formula_on_hCodes`: for every formula `φ` over the hereditarily countable sets there is one
  that holds at the codes of `c_0, …, c_{n-1}` if and only if `φ` holds at `c_0, …, c_{n-1}`.
* `hcSat_iff_ext`: if `B` is the extension `A^{V[G]}` of `A ∈ Hom_{<l}` in a `<l`-generic extension
  `V[G]`, then `(HC, ∈, A)` is an elementary substructure of `(HC^{V[G]}, ∈, B)`, for finitely many
  sets `A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Codes in larger models -/

/-- A relation on `ω` that has a collapse is well-founded. -/
theorem IsCo.wfr {W : Type u} [L.Structure W] [IsZF W] {z c : W} (h : IsCo z c) : WFR z := by
  rintro ⟨d, hd, hz⟩
  have hd := mem_Rl.1 hd
  have h0 : (app c (app d ∅)) ∈ repl omega fun m => app c (app d m) :=
    (mem_repl).2 ⟨∅, empty_mem_omega, rfl⟩
  obtain ⟨y, hy, hmin⟩ := IsZ.foundation _ ⟨_, h0⟩
  obtain ⟨m, hm, rfl⟩ := (mem_repl).1 hy
  exact hmin _ ((h _ (hd.app_mem hm) _).2 ⟨_, hd.app_mem (succ_mem_omega hm), hz m hm, rfl⟩)
    ((mem_repl).2 ⟨succ m, succ_mem_omega hm, rfl⟩)

/-- A code of a hereditarily countable set codes the same set in larger models. -/
theorem NodeCode.map {W N : Type u} [L.Structure W] [L.Structure N] [IsZF W] [IsZF N] (e : EndEmb W N)
    {z x : W} (h : NodeCode z x) : NodeCode (e z) (e x) := by
  obtain ⟨hz, -, c, hc, rfl⟩ := h
  have hr : ∀ {i j}, NodeRel (e z) (e j) (e i) ↔ NodeRel z j i := fun {i j} => by
    rw [NodeRel, NodeRel, ← e.map_pr, ← e.map_app, ← e.map_empty, e.eq_iff]
  have h1 : IsCo (e z) (e c) := fun i hi w => by
    rw [← e.map_omega] at hi
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    rw [← e.map_app]
    constructor
    · intro hw
      obtain ⟨w, hw', rfl⟩ := e.mem_map.1 hw
      obtain ⟨j, hj, h2, rfl⟩ := (hc i hi' w).1 hw'
      exact ⟨e j, by rw [← e.map_omega]; exact e.mem_iff.2 hj, hr.2 h2, e.map_app _ _⟩
    · rintro ⟨j, hj, h2, rfl⟩
      rw [← e.map_omega] at hj
      obtain ⟨j, hj', rfl⟩ := e.mem_map.1 hj
      rw [← e.map_app]
      exact e.mem_iff.2 ((hc i hi' _).2 ⟨j, hj', hr.1 h2, rfl⟩)
  exact ⟨e.mem_Rl_iff.2 hz, h1.wfr, e c, h1, by rw [← e.map_empty, ← e.map_app]⟩

/-! ### One formula on the codes -/

section Codes

variable {k n : ℕ}

/-- Finitely many existential quantifiers over the hereditarily countable sets. -/
theorem HP.exFin {n : ℕ} : ∀ {m : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin k → A) → (Fin n → HC A) → (Fin m → HC A) → Prop},
    (HP fun A E (c : Fin (n + m) → HC A) => P A E (fun i => c (i.castAdd m)) fun i => c (i.natAdd n)) →
      HP fun A E c => ∃ z : Fin m → HC A, P A E c z
  | 0, _, h => h.congr fun A E c => ⟨fun ⟨z, h⟩ => by
      have h1 : z = fun i => c (i.natAdd n) := funext fun i => i.elim0
      exact h1 ▸ h, fun h => ⟨_, h⟩⟩
  | m + 1, P, h => by
    refine (HP.exFin (m := m) (P := fun A E c z => ∃ y : HC A, P A E c (Fin.snoc z y))
      (.ex (h.congr fun A E c => iff_of_eq (congrArg _ (funext fun i =>
        Fin.lastCases (by simp) (fun i => by simp [Fin.init]) i))))).congr fun A E c => ?_
    constructor
    · rintro ⟨z, h⟩
      exact ⟨Fin.init z, z (Fin.last m), by simpa using h⟩
    · rintro ⟨z, y, h⟩
      exact ⟨_, h⟩

/-- A finite conjunction of formulas over the hereditarily countable sets. -/
theorem HP.allFin {n : ℕ} : ∀ {m : ℕ} {P : Fin m → ∀ A : ZModel.{u}, (Fin k → A) → (Fin n → HC A) → Prop},
    (∀ i, HP (P i)) → HP fun A E c => ∀ i, P i A E c
  | 0, _, _ => HP.false.not.congr fun _ _ _ => by simp
  | _ + 1, _, h => ((h 0).and (HP.allFin fun i => h i.succ)).congr fun _ _ _ => Fin.forall_fin_succ

/-- The function and the transitive set in the definition of a code are hereditarily countable. -/
theorem HCode₀.isHC_witness {V : Type u} [L.Structure V] [IsZF V] {z p q u f t : V}
    (h : HCode₀ z p q u f t) : IsHC f ∧ IsHC t := by
  have h1 : IsHC t := isHC_of_subset h.2.1 (Subset.refl _)
    (leC_of_surj_ord isOrd_omega (F := app f) fun b hb => let ⟨n, hn, h⟩ := h.2.2.1 b hb; ⟨n, hn, h.symm⟩)
  exact ⟨isHC_of_isFunc h.1 isHC_omega h1, h1⟩

/-- One formula over the hereditarily countable sets says that three reals code a set. -/
theorem HP.hCode (i j l r : Fin n) : HP.{u} fun A (_ : Fin k → A) (c : Fin n → HC A) =>
    ∃ f t, HCode₀ (c i).1 (c j).1 (c l).1 (c r).1 f t := by
  have h : D0.{u} fun _ (c : Fin (n + 3) → _) => c (Fin.last _) = omega ∧
      HCode₀ (c i.castSucc.castSucc.castSucc) (c j.castSucc.castSucc.castSucc) (c l.castSucc.castSucc.castSucc)
        (c r.castSucc.castSucc.castSucc) (c (Fin.last n).castSucc.castSucc) (c (Fin.last _).castSucc) :=
    d0_hCode₀.rename ![i.castSucc.castSucc.castSucc, j.castSucc.castSucc.castSucc, l.castSucc.castSucc.castSucc,
      r.castSucc.castSucc.castSucc, (Fin.last n).castSucc.castSucc, (Fin.last _).castSucc, Fin.last _]
  have h' : HP.{u} fun A (_ : Fin k → A) (c : Fin n → HC A) => ∃ f t w : HC A, w.1 = omega ∧
      HCode₀ (c i).1 (c j).1 (c l).1 (c r).1 f.1 t.1 := .ex (.ex (.ex (.of_d0 h)))
  refine h'.congr fun A E c => ?_
  constructor
  · rintro ⟨f, t, h⟩
    exact ⟨⟨f, h.isHC_witness.1⟩, ⟨t, h.isHC_witness.2⟩, ⟨omega, isHC_omega⟩, rfl, h⟩
  · rintro ⟨f, t, w, -, h⟩
    exact ⟨f.1, t.1, h⟩

theorem append_hCode_mem {V : Type u} [L.Structure V] [IsZF V] {z p q : Fin n → V} {u : Fin n → HC V}
    (h : ∀ i, HCode (z i) (p i) (q i) (u i).1) : ∀ i, Fin.append z (Fin.append p q) i ∈ Rl V := by
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) fun i => ?_)
  · rw [Fin.append_left]; exact (h i).1.1
  · rw [Fin.append_right, Fin.append_left]; exact (h i).1.2.1
  · rw [Fin.append_right, Fin.append_right]; exact (h i).1.2.2

/-- The sets that three finite sequences of reals code satisfy `φ`. -/
def OnHCodes (φ : (LP k).BoundedFormula Empty n) {V : Type u} [L.Structure V] [IsZF V] (E : Fin k → V)
    (z p q : Fin n → V) : Prop :=
  ∃ c : Fin n → HC V, (∀ i, ∃ f t, HCode₀ (z i) (p i) (q i) (c i).1 f t) ∧ HCSat E φ c

theorem onHCodes_iff {φ : (LP k).BoundedFormula Empty n} {V : Type u} [L.Structure V] [IsZF V] {E : Fin k → V}
    {z p q : Fin n → V} {c : Fin n → HC V} (hc : ∀ i, HCode (z i) (p i) (q i) (c i).1) :
    OnHCodes φ E z p q ↔ HCSat E φ c := by
  refine ⟨fun ⟨c', h1, h⟩ => ?_, fun h => ⟨c, fun i => (hc i).2, h⟩⟩
  have h2 : c' = c := funext fun i => Subtype.ext (HCode.unique ⟨(hc i).1, h1 i⟩ (hc i))
  exact h2 ▸ h

/-- One formula over the hereditarily countable sets defines `OnHCodes φ`. The codes are given by one
sequence of sets, and `r₁`, `r₂`, `r₃` are the places of the three reals. -/
theorem HP.onHCodes (φ : (LP k).BoundedFormula Empty n) {m : ℕ} (r₁ r₂ r₃ : Fin n → Fin m) :
    HP.{u} fun A (E : Fin k → A) (d : Fin m → HC A) =>
      OnHCodes φ E (fun i => (d (r₁ i)).1) (fun i => (d (r₂ i)).1) fun i => (d (r₃ i)).1 := by
  have h0 : HP.{u} fun A (_ : Fin k → A) (d : Fin (m + n) → HC A) => ∀ i : Fin n, ∃ f t,
      HCode₀ (d ((r₁ i).castAdd n)).1 (d ((r₂ i).castAdd n)).1 (d ((r₃ i).castAdd n)).1 (d (i.natAdd m)).1 f t :=
    HP.allFin (P := fun i A (_ : Fin k → A) (d : Fin (m + n) → HC A) => ∃ f t, HCode₀ (d ((r₁ i).castAdd n)).1
      (d ((r₂ i).castAdd n)).1 (d ((r₃ i).castAdd n)).1 (d (i.natAdd m)).1 f t) fun i => HP.hCode _ _ _ _
  have h1 : HP.{u} fun A (E : Fin k → A) (d : Fin (m + n) → HC A) => HCSat E φ fun i => d (i.natAdd m) :=
    HP.subst_var φ (fun _ E => E) (fun i {_} j => .pred i j) fun i => i.natAdd m
  exact HP.exFin (P := fun A E d c => (∀ i, ∃ f t, HCode₀ (d (r₁ i)).1 (d (r₂ i)).1 (d (r₃ i)).1 (c i).1 f t) ∧
    HCSat E φ c) (h0.and h1)

/-- **Formulas on codes.** For every formula `φ` over the hereditarily countable sets there is a formula
that holds at the reals `z_i`, `p_i`, `q_i` that code sets `c_i` if and only if `φ` holds at the
sets `c_i`. -/
theorem exists_formula_on_hCodes (φ : (LP k).BoundedFormula Empty n) :
    ∃ χ : (LP k).BoundedFormula Empty (n + (n + n)), ∀ (A : ZModel.{u}) (E : Fin k → A) (z p q : Fin n → A)
      (c : Fin n → HC A), (∀ i, HCode (z i) (p i) (q i) (c i).1) →
        (HCSatR E χ (Fin.append z (Fin.append p q)) ↔ HCSat E φ c) := by
  obtain ⟨χ, hχ⟩ := HP.onHCodes.{u} φ (fun i => i.castAdd (n + n)) (fun i => (i.castAdd n).natAdd n)
    fun i => (i.natAdd n).natAdd n
  refine ⟨χ, fun A E z p q c hc => ?_⟩
  have h1 : ∀ d : Fin (n + (n + n)) → HC A, (∀ i, (d i).1 = Fin.append z (Fin.append p q) i) →
      (HCSat E χ d ↔ HCSat E φ c) := fun d hd => by
    rw [← hχ A E d, ← onHCodes_iff hc]
    simp only [hd, Fin.append_left, Fin.append_right]
  have h2 : ∀ i, IsHC (Fin.append z (Fin.append p q) i) := fun i =>
    isHC_real (append_hCode_mem hc i)
  exact ⟨fun ⟨d, hd, h⟩ => (h1 d hd).1 h, fun h => ⟨fun i => ⟨_, h2 i⟩, fun _ => rfl, (h1 _ fun _ => rfl).2 h⟩⟩

end Codes

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- **Theorem 3.6 with hereditarily countable parameters.** If `B_i = A_i^{V[G]}` for
`A_i ∈ Hom_{<l}` and a `<l`-generic extension `V[G]`, then `(HC, ∈, A)` is an elementary
substructure of `(HC^{V[G]}, ∈, B)`. This is the form with real parameters (`theorem3_6_params`) for
the formula on the codes of the parameters. -/
theorem hcSat_iff_ext (hl : IsLimWoodin l) {ℙ : ForcingNotion V} {G : Generic ℙ} (hℙ : SizeLt ℙ.P l)
    {k n : ℕ} {A : Fin k → V} {B : Fin k → G.Ext} (hA : ∀ i, A i ∈ HomLt l omega)
    (hB : ∀ i, Continues l G (A i) (B i)) (φ : (LP k).BoundedFormula Empty n) (c : Fin n → HC V)
    (d : Fin n → HC G.Ext) (hcd : ∀ i, (d i).1 = G.chkEmb (c i).1) : HCSat A φ c ↔ HCSat B φ d := by
  obtain ⟨χ, hχ⟩ := exists_formula_on_hCodes.{u} φ
  choose z p q hc using fun i => exists_hCode (c i).2
  have h1 := theorem3_6_params hl hA hℙ G hB χ (Fin.append z (Fin.append p q)) (append_hCode_mem hc)
  have h2 : (fun i => G.chkEmb (Fin.append z (Fin.append p q) i)) = Fin.append (fun i => G.chkEmb (z i))
      (Fin.append (fun i => G.chkEmb (p i)) fun i => G.chkEmb (q i)) := funext <| Fin.addCases
    (fun i => by rw [Fin.append_left, Fin.append_left]) (Fin.addCases
      (fun i => by rw [Fin.append_right, Fin.append_right, Fin.append_left, Fin.append_left])
      fun i => by rw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right])
  rw [h2] at h1
  exact (hχ ⟨V⟩ A z p q c hc).symm.trans (h1.trans
    (hχ ⟨G.Ext⟩ B _ _ _ d fun i => hcd i ▸ (hc i).map G.chkEmb))

end DerivedModel
