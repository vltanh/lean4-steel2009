module

public import DerivedModel.Section3.ClosureTransfer
public import DerivedModel.Section6.RealCorrectness
public import DerivedModel.Section6.RealOrder
public import DerivedModel.Section6.SharpHom
public import DerivedModel.Section6.SharpTruth
public import DerivedModel.Section8.Lemma8_2Formulas

/-!
# The sharp of the reals and the theory of `L(ℝ)`

Remark 6.6 of J. R. Steel, *The derived model theorem*. Let `l` be a limit of Woodin cardinals below
a measurable cardinal.

* `remark6_6_sharp`: the sharp of `ℝ` exists and belongs to `Hom_{<l}`.
* `remark6_6_truth`: one `(Σ²₁)^{Hom_{<l}}` formula defines the truth in `L(ℝ)`, for the codes of
  the formulas and of their real parameters.
* `remark6_6_reduction`: a many-one reduction of the theory of `L(ℝ)`, with real parameters, to the
  set of the true `(Σ²₁)^{Hom_{<l}}` statements. The reduction is one map on formulas for all
  models.
* `realize_inL_iff_ext`: the theory of `L(ℝ)`, with real parameters, is the same in the extensions
  by partial orders of size less than `l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- One real formula says in all models of ZF and dependent choice for the reals that a set of reals
is the sharp of `ℝ`. -/
theorem exists_real_isSharp : ∃ σ : RF 0, ∀ (A : ZModel.{u}) (B : A), DCon (Rl A) → B ⊆ Rl A →
    (IsSharp ∅ B ↔ σ.Real B ![]) := by
  obtain ⟨φ, hφ⟩ := exists_formula_isSharp.{u}
  obtain ⟨ψ, hψ⟩ := HP.subst_var.{u} φ (fun _ (E : Fin 1 → _) => ![∅, E 0]) (fun i {m} j => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact HP.false.congr fun A E c => iff_of_false (notMem_empty _) id
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact HP.pred 0 j) (m := 0) Fin.elim0
  obtain ⟨σ, hσ⟩ := exists_real_of_HCSat.{u} ψ
  refine ⟨σ, fun A B hD hB => ?_⟩
  rw [← hσ A B hB, ← hφ A ∅ B hD (fun z hz => (notMem_empty z hz).elim) hB]
  have h1 := hψ A ![B] ![]
  rw [← h1]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

theorem URT.en {m : ℕ} : ∀ {n : ℕ} {f : Fin n → ∀ A : ZModel.{u}, A → (Fin m → A) → A}, (∀ i, URT (f i)) →
    URT fun A E c => Sharp.en fun i => f i A E c
  | 0, _, _ => by
    change URT fun A _ (_ : Fin m → A) => cstR (∅ : A)
    exact URT.cstR (.num 0)
  | n + 1, f, h => .jn (h 0) (URT.en fun i => h i.succ)

/-- The relation "`E` is the sharp of `ℝ`, and `E` contains `mk 0 r`", for a real `r`, is given by
one real formula. -/
theorem exists_UR_mem_sharp : ∃ P : ∀ A : ZModel.{u}, A → (Fin 1 → A) → Prop, UR P ∧
    ∀ (A : ZModel.{u}) (B : A) (c : Fin 1 → A), DCon (Rl A) → B ⊆ Rl A →
      (P A B c ↔ IsSharp ∅ B ∧ mk ∅ (c 0) ∈ B) := by
  obtain ⟨σ, hσ⟩ := exists_real_isSharp.{u}
  have h1 : UR.{u} fun A E (c : Fin 1 → A) => σ.Real E ![] :=
    (UR.comp (P := fun _ E c => σ.Real E c) ⟨σ, fun _ _ _ _ => Iff.rfl⟩
      (θ := fun i => i.elim0) fun i => i.elim0).congr fun A E c _ =>
        iff_of_eq (congrArg (σ.Real E) (Subsingleton.elim _ _))
  have h2 : UR.{u} fun A E (c : Fin 1 → A) => mk (num 0) (c 0) ∈ E := by prove_ur
  exact ⟨_, h1.and h2, fun A B c hD hB => and_congr_left fun _ => (hσ A B hD hB).symm⟩

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l κ : V}

/-- **Remark 6.6** (`rem:6.6-sharp`). If `l` is a limit of Woodin cardinals and there is a
measurable cardinal above `l`, then the sharp of `ℝ` exists and belongs to `Hom_{<l}`. -/
theorem remark6_6_sharp (hl : IsLimWoodin l) (hκ : l ∈ κ) (hm : IsMeasurable κ) :
    ∃ B, IsSharp ∅ B ∧ B ∈ HomLt l omega :=
  exists_isSharp_homLt hl hκ hm

end ZFC

/-- For every formula `φ` one real formula defines a relation `P` such that the truth of `φ` in
`L(ℝ)` at the reals `x` is the statement `∃ B ∈ Hom_{<l}, P(B, x)`, in all models with a limit `l`
of Woodin cardinals below a measurable cardinal. The number `K` codes `φ`, and `P₁` does not depend
on `φ`. -/
theorem exists_UR_truth : ∃ P₁ : ∀ A : ZModel.{u}, A → (Fin 1 → A) → Prop, UR P₁ ∧
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), ∃ K : ℕ, ∀ {V : Type u} [L.Structure V] [IsZFC V]
      [Countable V] {l κ : V}, IsLimWoodin l → l ∈ κ → IsMeasurable κ →
        ∀ x : Fin n → classSub (InL (Rl V)), (∀ i, (x i : V) ∈ Rl V) →
          (φ.Realize Empty.elim x ↔ ∃ B, B ∈ HomLt l omega ∧
            P₁ ⟨V⟩ B ![mk (num K) (Sharp.en fun i => (x i : V))]) := by
  obtain ⟨P₁, hP, h1⟩ := exists_UR_mem_sharp.{u}
  refine ⟨P₁, hP, fun {n} φ => ?_⟩
  obtain ⟨K, hK⟩ := exists_sharp_number φ
  refine ⟨K, fun {V} _ _ _ {l κ} hl hκ hm x hx => ?_⟩
  obtain ⟨B, hB, hBl⟩ := remark6_6_sharp hl hκ hm
  rw [← hK hB x hx]
  constructor
  · exact fun h => ⟨B, hBl, (h1 ⟨V⟩ B _ (dcon_of_choice _) hB.1).2 ⟨hB, h⟩⟩
  · rintro ⟨B', hB', h⟩
    obtain ⟨h2, h3⟩ := (h1 ⟨V⟩ B' _ (dcon_of_choice _) (mem_HomLt.1 hB').1).1 h
    rw [hB.unique h2]; exact h3

/-- **Remark 6.6**: one `(Σ²₁)^{Hom_{<l}}` formula `θ` defines the truth in `L(ℝ)`. The natural
number `K` is the code of the formula `φ`, and `mk K (en x)` codes this number and the reals `x`.
(`rem:6.6-truth`) -/
theorem remark6_6_truth : ∃ θ : (LP 1).BoundedFormula Empty 1,
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), ∃ K : ℕ, ∀ {V : Type u} [L.Structure V] [IsZFC V]
      [Countable V] {l κ : V}, IsLimWoodin l → l ∈ κ → IsMeasurable κ →
        ∀ (x : Fin n → classSub (InL (Rl V))) (c : HC V), (∀ i, (x i : V) ∈ Rl V) →
          c.1 = mk (num K) (Sharp.en fun i => (x i : V)) →
            (φ.Realize Empty.elim x ↔ SigHom l θ ![c]) := by
  obtain ⟨P₁, hP, h1⟩ := exists_UR_truth.{u}
  obtain ⟨θ, hθ⟩ := exists_sigHom_of_UR hP
  refine ⟨θ, fun {n} φ => ?_⟩
  obtain ⟨K, hK⟩ := h1 φ
  refine ⟨K, fun {V} _ _ _ {l κ} hl hκ hm x c hx hc => (hK hl hκ hm x hx).trans ?_⟩
  have h2 : (fun i => ((![c] : Fin 1 → HC V) i).1) = ![mk (num K) (Sharp.en fun i => (x i : V))] := by
    funext i; fin_cases i; exact hc
  rw [hθ l ![c] fun i => by
    rw [congrFun h2 i]; fin_cases i
    exact mk_mem (num_mem_omega K) (Sharp.en_mem (cstR_mem empty_mem_omega) (fun _ _ => jn_mem) hx), h2]

/-- For every formula `φ` one real formula defines a relation `P` such that the truth of `φ` in
`L(ℝ)` at the reals `x` is the statement `∃ B ∈ Hom_{<l}, P(B, x)`. -/
theorem exists_UR_truth_of_formula {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop, UR P ∧ ∀ {V : Type u} [L.Structure V] [IsZFC V]
      [Countable V] {l κ : V}, IsLimWoodin l → l ∈ κ → IsMeasurable κ →
        ∀ x : Fin n → classSub (InL (Rl V)), (∀ i, (x i : V) ∈ Rl V) →
          (φ.Realize Empty.elim x ↔ ∃ B, B ∈ HomLt l omega ∧ P ⟨V⟩ B fun i => (x i : V)) := by
  obtain ⟨P₁, hP, h1⟩ := exists_UR_truth.{u}
  obtain ⟨K, hK⟩ := h1 φ
  refine ⟨_, hP.comp (θ := fun _ _ _ c => mk (num K) (Sharp.en c)) fun _ => ?_, fun hl hκ hm x hx =>
    (hK hl hκ hm x hx).trans ?_⟩
  · have h2 := URT.en.{u} (n := n) (f := fun i _ _ c => c i) fun i => .var i
    prove_ur
  · refine exists_congr fun B => and_congr_right fun _ => iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i; rfl

/-- **Remark 6.6** (`rem:6.6-reduction`): a many-one reduction of the theory of `L(ℝ)`, with real
parameters, to the set of the true `(Σ²₁)^{Hom_{<l}}` statements. There is one map `f` on formulas
such that in every model in which `l` is a limit of Woodin cardinals below a measurable cardinal,
the formula `φ` is true in `L(ℝ)` at the reals `x` if and only if
`∃ B ∈ Hom_{<l}, (HC, ∈, B) ⊨ f(φ)[x]`. For sentences this is the theory of `L(ℝ)`. -/
theorem remark6_6_reduction : ∃ f : ∀ {n : ℕ}, L.BoundedFormula Empty n → (LP 1).BoundedFormula Empty n,
    ∀ {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l κ : V}, IsLimWoodin l → l ∈ κ →
      IsMeasurable κ → ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (x : Fin n → classSub (InL (Rl V)))
        (c : Fin n → HC V), (∀ i, (x i : V) ∈ Rl V) → (∀ i, (c i).1 = x i) →
          (φ.Realize Empty.elim x ↔ SigHom l (f φ) c) := by
  have h : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), ∃ ψ : (LP 1).BoundedFormula Empty n,
      ∀ {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l κ : V}, IsLimWoodin l → l ∈ κ →
        IsMeasurable κ → ∀ (x : Fin n → classSub (InL (Rl V))) (c : Fin n → HC V),
          (∀ i, (x i : V) ∈ Rl V) → (∀ i, (c i).1 = x i) → (φ.Realize Empty.elim x ↔ SigHom l ψ c) :=
    fun n φ => by
      obtain ⟨P, hP, h1⟩ := exists_UR_truth_of_formula φ
      obtain ⟨ψ, hψ⟩ := exists_sigHom_of_UR hP
      refine ⟨ψ, fun {V} _ _ _ {l κ} hl hκ hm x c hx hc => (h1 hl hκ hm x hx).trans ?_⟩
      rw [hψ l c fun i => hc i ▸ hx i, show (fun i => (c i).1) = fun i => (x i : V) from funext hc]
  choose f hf using h
  exact ⟨fun {n} φ => f n φ, fun {V} _ _ _ {l κ} hl hκ hm {n} φ => hf n φ hl hκ hm⟩

/-- **Generic absoluteness of the theory of `L(ℝ)`.** The truth of a formula in `L(ℝ)` at reals of
`V` is the same in `V` and in the extensions by partial orders of size less than `l`. By the
reduction the truth is a `(Σ²₁)^{Hom_{<l}}` statement in both models, and Theorem 6.1 applies. -/
theorem realize_inL_iff_ext {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l κ : V}
    (hl : IsLimWoodin l) (hκ : l ∈ κ) (hm : IsMeasurable κ) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l)
    (G : Generic ℙ) {n : ℕ} (φ : L.BoundedFormula Empty n) (x : Fin n → classSub (InL (Rl V)))
    (y : Fin n → classSub (InL (Rl G.Ext))) (hx : ∀ i, (x i : V) ∈ Rl V)
    (hxy : ∀ i, (y i : G.Ext) = G.chkEmb (x i)) :
    φ.Realize Empty.elim x ↔ φ.Realize Empty.elim y := by
  obtain ⟨P, hP, h1⟩ := exists_UR_truth_of_formula φ
  have hy : ∀ i, (y i : G.Ext) ∈ Rl G.Ext := fun i => by rw [hxy]; exact G.chkEmb.mem_Rl_iff.2 (hx i)
  have hℙκ : SizeLt ℙ.P κ :=
    let ⟨β, hβ, h⟩ := hℙ; ⟨β, hm.isInacc.isLim.1.trans hβ hκ, h⟩
  rw [h1 hl hκ hm x hx, h1 (hl.ext hℙ G) (G.chkEmb.mem_iff.2 hκ) (IsMeasurable.chk_of_sizeLt hm hℙκ G) y hy,
    exists_UR_iff_ext hl hℙ G hP hx]
  simp only [hxy]

end DerivedModel
