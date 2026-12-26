module

public import DerivedModel.Section8.Lemma8_3OmegaLevel
public import DerivedModel.Section8.Lemma8_3Trees
public import DerivedModel.Section8.Lemma8_3Wadge

/-!
# The tree of a `Σ²₁(A)` scale

The construction of the scale in the proof of Lemma 8.3 of J. R. Steel, *The derived model theorem*.

* `IsLeaf φ R A Z Y β α ξ m T`: the tree `T` on `ω × β` is defined from `A` by `(α, ξ, m)` in the
  level `L_β(D, ℝ)` for some `D ∈ Z`, where `β ≥ ω`, and every real in `p[T]` has a witness for `φ`
  in `Y`. For the scale, `Z` is the set of the sets of reals of Wadge rank `η`, so the level is the
  same for all `D ∈ Z` (`Lv_eq_of_mem_lvE`), and `Y` is the set of the sets of reals of Wadge rank
  less than `μ`.
* `am6`: the amalgamation of these trees over all `(μ, η, β, α, ξ, m)`. `scTree φ θ A`: the tree of
  the scale, whose branches start with a bound of all their elements.
* `isSigma21_of_wkOn`: a set of reals is `Σ²₁(A)` if membership is decided by a `Δ₁` relation of
  every long enough initial segment of the Wadge order.
* `hasScale21_proj_scTree`: the norms of the leftmost branches of `scTree φ θ A` are a `Σ²₁(A)`
  scale.
* `exists_isLeaf`: a tree with bounded witnesses that is ordinal definable from `A` in some `L(B,
  ℝ)` can be replaced by a tree that belongs to the amalgamation.

The first norm of the paper compares tuples of ordinals `(η, β, γ, φ)`, where `φ` defines a tree
from `γ` over `L_β(D, ℝ)` for some (equivalently all) `D` of Wadge rank `η`. The two forms are
equivalent if `β ≥ ω`. For `β < ω` they are not: the set `D` can be definable in `L_β(D, ℝ)`,
because there it can be the only set of reals. So the data here have `β ≥ ω`.

Departure from the paper: bounds of the witnesses and of the data come before these tuples, see
`am6`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The tree -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The bounded form of the relation `(HC, ∈, A, C) ⊨ φ[y]`. -/
def HCV (φ : (LP 2).BoundedFormula Empty 1) (R A C y : V) : Prop :=
  (exists_real_of_HCSatR.{u} φ).choose.realV R omega (join2 R A C) ![y]

/-- The set of the elements of `P` with a rank in `η`. -/
noncomputable def lvl (c P η : V) : V := sep P fun B => app c B ∈ η

/-- The set of the elements of `P` with the rank `η`. -/
noncomputable def lvE (c P η : V) : V := sep P fun B => app c B = η

/-- The tree `T` on `ω × β` is defined from `A` by `(α, ξ, m)` in the level `L_β(D, R)` for some
`D ∈ Z`, where `β ≥ ω`, and every real in its projection has a witness for `φ` in `Y`. -/
def IsLeaf (φ : (LP 2).BoundedFormula Empty 1) (R A Z Y β α ξ m T : V) : Prop :=
  (omega ⊆ β ∧ ∃ D, D ∈ Z ∧ LvDef (opair D R) A β α ξ m T) ∧ IsTreeOn T β ∧
    ∀ y, y ∈ R → InProj T β y → ∃ C, C ∈ Y ∧ HCV φ R A C y

/-- The tree `T` with `IsLeaf φ R A Z Y β α ξ m T` if there is one, and the empty tree if not. -/
noncomputable def leaf (φ : (LP 2).BoundedFormula Empty 1) (R A Z Y β α ξ m : V) : V :=
  sep (bigU Z fun D => sUnion (Lv (opair D R) β)) fun z =>
    ∃ D, D ∈ Z ∧ ∃ T, T ∈ Lv (opair D R) β ∧ IsLeaf φ R A Z Y β α ξ m T ∧ z ∈ T

/-- The amalgamation of the trees `leaf` over `m`, `ξ`, `α` and `β`. -/
noncomputable def am1 (φ : (LP 2).BoundedFormula Empty 1) (l R A Z Y β α ξ : V) : V :=
  amalg l fun m => leaf φ R A Z Y β α ξ m

@[inherit_doc am1]
noncomputable def am2 (φ : (LP 2).BoundedFormula Empty 1) (l R A Z Y β α : V) : V :=
  amalg l fun ξ => am1 φ l R A Z Y β α ξ

@[inherit_doc am1]
noncomputable def am3 (φ : (LP 2).BoundedFormula Empty 1) (l R A Z Y β : V) : V :=
  amalg l fun α => am2 φ l R A Z Y β α

@[inherit_doc am1]
noncomputable def am4 (φ : (LP 2).BoundedFormula Empty 1) (l R A Z Y : V) : V :=
  amalg l fun β => am3 φ l R A Z Y β

/-- The amalgamation over `η` of the trees that are defined in the levels over the sets of rank `η`.
-/
noncomputable def am5 (φ : (LP 2).BoundedFormula Empty 1) (l R A c P Y : V) : V :=
  amalg l fun η => am4 φ l R A (lvE c P η) Y

/-- **The amalgamation of the trees with bounded witnesses.** The first elements of a branch are
`μ`, `η`, `β`, `α`, `ξ` and `m`. The rest is a branch of the tree that `(α, ξ, m)` defines from `A`
in `L_β(D, ℝ)` for the sets `D` of Wadge rank `η`, if all reals in the projection of this tree have
witnesses of Wadge rank less than `μ`.

Departure from the paper: the first norm of the paper compares `η`, `β` and the definition, for the
trees `T` with `p[T] ⊆ U`. To compare two reals one has to verify that the smaller tuples do not
work for the second real `y`. A smaller tuple can define a tree with `y` in its projection that is
not contained in `U`, and the statement that `p[T]` is not contained in `U` is `Π²₁`, not `Σ²₁`.
With `μ` first, the condition on a tree is that the reals in its projection have witnesses of rank
less than `μ`, and one set of reals decides this condition for all smaller tuples. The levels of the
smaller tuples need a bound for the same reason. `scTree` puts it in front of `μ`. -/
noncomputable def am6 (φ : (LP 2).BoundedFormula Empty 1) (l R A c P : V) : V :=
  amalg l fun μ => am5 φ l R A c P (lvl c P μ)

end Defs

section S1

variable {n : ℕ} (φ : (LP 2).BoundedFormula Empty 1)
  {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem _root_.SetModel.D1.hcV (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) :
    D1 fun A c => HCV φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) :=
  (D1.realV (exists_real_of_HCSatR.{u} φ).choose h₁ (.join2 h₁ h₂ h₃) (t := ![f₄]) fun i => by
    fin_cases i; exact h₄).congr fun A c => iff_of_eq (congrArg _ (funext fun i => by
      fin_cases i; rfl))

theorem _root_.SetModel.S1T.lvl (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) :
    S1T fun A c => lvl (f₁ A c) (f₂ A c) (f₃ A c) := by
  have h1 := h₁.comp_init
  have h3 := h₃.comp_init
  unfold DerivedModel.lvl; prove_s1

theorem _root_.SetModel.S1T.lvE (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) :
    S1T fun A c => lvE (f₁ A c) (f₂ A c) (f₃ A c) := by
  have h1 := h₁.comp_init
  have h3 := h₃.comp_init
  unfold DerivedModel.lvE; prove_s1

theorem s1t_leaf : S1T fun (A : ZModel.{u}) (c : Fin 8 → A) =>
    leaf φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := by
  unfold leaf IsLeaf
  repeat' first
    | refine D1.hcV φ ?_ ?_ ?_ ?_
    | refine D1.inProj ?_ ?_ ?_
    | refine D1.isTreeOn ?_ ?_
    | refine D1.lvDef ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | s1_step

theorem d1_isLeaf : D1 fun (A : ZModel.{u}) (c : Fin 9 → A) =>
    IsLeaf φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) := by
  unfold IsLeaf
  repeat' first
    | refine D1.hcV φ ?_ ?_ ?_ ?_
    | refine D1.inProj ?_ ?_ ?_
    | refine D1.isTreeOn ?_ ?_
    | refine D1.lvDef ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | s1_step

theorem s1t_am1 : S1T fun (A : ZModel.{u}) (c : Fin 8 → A) =>
    am1 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) :=
  .amalg (F := fun A c m => leaf φ (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) m) (.var _) <|
    (s1t_leaf φ).comp (θ := ![fun _ c => c 1, fun _ c => c 2, fun _ c => c 3, fun _ c => c 4,
      fun _ c => c 5,
      fun _ c => c 6, fun _ c => c 7, fun _ c => c 8]) fun i => by fin_cases i <;> exact .var _

theorem s1t_am2 : S1T fun (A : ZModel.{u}) (c : Fin 7 → A) =>
    am2 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) :=
  .amalg (F := fun _ c ξ => am1 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) ξ) (.var _) (s1t_am1 φ)

theorem s1t_am3 : S1T fun (A : ZModel.{u}) (c : Fin 6 → A) =>
    am3 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) :=
  .amalg (F := fun _ c α => am2 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) α) (.var _) (s1t_am2 φ)

theorem s1t_am4 : S1T fun (A : ZModel.{u}) (c : Fin 5 → A) => am4 φ (c 0) (c 1) (c 2) (c 3) (c 4) :=
  .amalg (F := fun _ c β => am3 φ (c 0) (c 1) (c 2) (c 3) (c 4) β) (.var _) (s1t_am3 φ)

theorem s1t_am5 : S1T fun (A : ZModel.{u}) (c : Fin 6 → A) =>
    am5 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) :=
  .amalg (F := fun A c η => am4 φ (c 0) (c 1) (c 2) (lvE (c 3) (c 4) η) (c 5)) (.var _) <|
    (s1t_am4 φ).comp (θ := ![fun _ c => c 0, fun _ c => c 1, fun _ c => c 2, fun _ c =>
      lvE (c 3) (c 4) (c 6),
      fun _ c => c 5]) fun i => by
        fin_cases i <;> first | exact .var _ | exact .lvE (.var _) (.var _) (.var _)

theorem s1t_am6 : S1T fun (A : ZModel.{u}) (c : Fin 5 → A) => am6 φ (c 0) (c 1) (c 2) (c 3) (c 4) :=
  .amalg (F := fun A c μ => am5 φ (c 0) (c 1) (c 2) (c 3) (c 4) (lvl (c 3) (c 4) μ)) (.var _) <|
    (s1t_am5 φ).comp (θ := ![fun _ c => c 0, fun _ c => c 1, fun _ c => c 2, fun _ c => c 3,
      fun _ c => c 4,
      fun _ c => lvl (c 3) (c 4) (c 5)]) fun i => by
        fin_cases i <;> first | exact .var _ | exact .lvl (.var _) (.var _) (.var _)

end S1

section Tree

variable {V : Type u} [L.Structure V] [IsZF V] (φ : (LP 2).BoundedFormula Empty 1)
  {l γ δ R A Z Y T c P c' P' β α ξ m η μ x s t : V}

/-- `Σ₁` functions of parameters and one more variable are definable. -/
theorem dt_leaf : DT fun d : Fin 1 → V => leaf φ R A Z Y β α ξ (d 0) :=
  (s1t_leaf φ).dt₁ (F := fun _ c d => leaf φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) d) ⟨V⟩
    ![R, A, Z, Y, β, α, ξ]

theorem dt_am1 : DT fun d : Fin 1 → V => am1 φ l R A Z Y β α (d 0) :=
  (s1t_am1 φ).dt₁ (F := fun _ c d => am1 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) d) ⟨V⟩
    ![l, R, A, Z, Y, β, α]

theorem dt_am2 : DT fun d : Fin 1 → V => am2 φ l R A Z Y β (d 0) :=
  (s1t_am2 φ).dt₁ (F := fun _ c d => am2 φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) d) ⟨V⟩
    ![l, R, A, Z, Y, β]

theorem dt_am3 : DT fun d : Fin 1 → V => am3 φ l R A Z Y (d 0) :=
  (s1t_am3 φ).dt₁ (F := fun _ c d => am3 φ (c 0) (c 1) (c 2) (c 3) (c 4) d) ⟨V⟩ ![l, R, A, Z, Y]

theorem dt_lvl : DT fun d : Fin 1 → V => lvl c P (d 0) := by unfold lvl; prove_def

theorem dt_lvE : DT fun d : Fin 1 → V => lvE c P (d 0) := by unfold lvE; prove_def

theorem dt_am4 : DT fun d : Fin 1 → V => am4 φ l R A (lvE c P (d 0)) Y :=
  ((s1t_am4 φ).ut.dt ⟨V⟩).subst (t := ![fun _ => l, fun _ => R, fun _ => A, fun d => lvE c P (d 0),
    fun _ => Y])
    fun i => by fin_cases i <;> first | exact .const _ | exact dt_lvE

theorem dt_am5 : DT fun d : Fin 1 → V => am5 φ l R A c P (lvl c P (d 0)) :=
  ((s1t_am5 φ).ut.dt ⟨V⟩).subst (t := ![fun _ => l, fun _ => R, fun _ => A, fun _ => c, fun _ => P,
    fun d => lvl c P (d 0)]) fun i => by fin_cases i <;> first | exact .const _ | exact dt_lvl

variable {φ}

/-- **The projection of the amalgamation.** -/
theorem mem_proj_am6 : x ∈ proj (am6 φ l R A c P) l ↔ ∃ μ, μ ∈ l ∧ ∃ η, η ∈ l ∧ ∃ β, β ∈ l ∧
    ∃ α, α ∈ l ∧
    ∃ ξ, ξ ∈ l ∧ ∃ m, m ∈ l ∧ x ∈ proj (leaf φ R A (lvE c P η) (lvl c P μ) β α ξ m) l := by
  rw [am6, mem_proj_amalg (dt_am5 φ)]
  refine exists_congr fun μ => and_congr_right fun _ => ?_
  rw [am5, mem_proj_amalg (dt_am4 φ)]
  refine exists_congr fun η => and_congr_right fun _ => ?_
  rw [am4, mem_proj_amalg (dt_am3 φ)]
  refine exists_congr fun β => and_congr_right fun _ => ?_
  rw [am3, mem_proj_amalg (dt_am2 φ)]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  rw [am2, mem_proj_amalg (dt_am1 φ)]
  refine exists_congr fun ξ => and_congr_right fun _ => ?_
  rw [am1, mem_proj_amalg (dt_leaf φ)]

/-- The part of the amalgamation with sequences of elements of `γ` depends only on the levels below
`γ`. -/
theorem opair_mem_am6_congr (hγ : γ ⊆ l) (h : ∀ i, i ∈ γ → lvl c P i = lvl c' P' i)
    (h' : ∀ i, i ∈ γ → lvE c P i = lvE c' P' i) (ht : t ∈ FinSeq γ) :
    opair s t ∈ am6 φ l R A c P ↔ opair s t ∈ am6 φ γ R A c' P' := by
  refine opair_mem_amalg_congr (dt_am5 φ) (dt_am5 φ) hγ (fun μ hμ s t ht => ?_) ht
  rw [h μ hμ]
  refine opair_mem_amalg_congr (dt_am4 φ) (dt_am4 φ) hγ (fun η hη s t ht => ?_) ht
  rw [h' η hη]
  refine opair_mem_amalg_congr (dt_am3 φ) (dt_am3 φ) hγ (fun β _ s t ht => ?_) ht
  refine opair_mem_amalg_congr (dt_am2 φ) (dt_am2 φ) hγ (fun α _ s t ht => ?_) ht
  refine opair_mem_amalg_congr (dt_am1 φ) (dt_am1 φ) hγ (fun ξ _ s t ht => ?_) ht
  exact opair_mem_amalg_congr (dt_leaf φ) (dt_leaf φ) hγ (fun m _ s t _ => Iff.rfl) ht

variable (φ) in
theorem dp_leaf : DP fun d : Fin 1 → V => ∃ D, D ∈ Z ∧ ∃ T, T ∈ Lv (opair D R) β ∧
    IsLeaf φ R A Z Y β α ξ m T ∧ d 0 ∈ T := by
  have h2 : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => IsLeaf φ R A Z Y β α ξ m (f c) :=
    fun {_ f} hf =>
    ((d1_isLeaf φ).pos.up.dp ⟨V⟩).subst (t := ![fun _ => R, fun _ => A, fun _ => Z, fun _ =>
      Y, fun _ => β,
      fun _ => α, fun _ => ξ, fun _ => m, f]) fun i => by
        fin_cases i <;> first | exact .const _ | exact hf
  prove_def

/-- If the levels over the elements of `Z` are the same, then the data determine the tree. -/
theorem IsLeaf.leaf_eq (h : IsLeaf φ R A Z Y β α ξ m T)
    (hZ : ∀ D, D ∈ Z → ∀ D', D' ∈ Z → Lv (opair D R) β = Lv (opair D' R) β) :
      leaf φ R A Z Y β α ξ m = T := by
  obtain ⟨D, hD, h0⟩ := h.1.2
  have h1 := h0.2.2.2.2.2.1
  refine SetModel.ext fun z => (mem_sep (dp_leaf φ)).trans ⟨?_, fun hz => ⟨(mem_bigU).2 ⟨D, hD,
    mem_sUnion.2 ⟨T, h1, hz⟩⟩, D, hD, T, h1, h, hz⟩⟩
  rintro ⟨-, _, -, T', -, h2, hz⟩
  obtain ⟨D', hD', h3⟩ := h2.1.2
  have h4 : LvDef (opair D R) A β α ξ m T' := by
    rw [LvDef, hZ D hD D' hD']; exact h3
  rwa [h0.unique h4]

end Tree

/-! ### Small witnesses -/

/-- A block of existential quantifiers over a formula. -/
theorem exists_formula_exs {k : ℕ} : ∀ {j : ℕ} (χ : L.BoundedFormula Empty (k + j)),
    ∃ χ' : L.BoundedFormula Empty k, ∀ (A : ZModel.{u}) (N : A) (c : Fin k → A),
      RIn N χ' c ↔ ∃ w : Fin j → A, (∀ i, w i ∈ N) ∧ RIn N χ (Fin.append c w)
  | 0, χ => ⟨χ, fun A N c => by
      constructor
      · exact fun h => ⟨Fin.elim0, fun i => i.elim0, by simpa using h⟩
      · rintro ⟨w, -, h⟩
        obtain rfl : w = Fin.elim0 := funext fun i => i.elim0
        simpa using h⟩
  | j + 1, χ => by
      obtain ⟨χ', h⟩ := exists_formula_exs (j := j) (∃' χ)
      refine ⟨χ', fun A N c => (h A N c).trans ?_⟩
      constructor
      · rintro ⟨w, hw, h1⟩
        obtain ⟨y, hy, h2⟩ := rIn_ex.1 h1
        refine ⟨Fin.snoc w y, Fin.lastCases (by simpa using hy) fun i => by simpa using hw i, ?_⟩
        rwa [append_snoc_right]
      · rintro ⟨w, hw, h1⟩
        refine ⟨Fin.init w, fun i => hw _, rIn_ex.2 ⟨w (Fin.last j), hw _, ?_⟩⟩
        rwa [← append_snoc_right, Fin.snoc_init_self]

/-- Finitely many sets are elements of one set. -/
theorem exists_mem_all {V : Type u} [L.Structure V] [IsZF V] : ∀ {m : ℕ} (c : Fin m → V), ∃ P :
    V, ∀ i, c i ∈ P
  | 0, _ => ⟨∅, fun i => i.elim0⟩
  | m + 1, c =>
    have ⟨P, h⟩ := exists_mem_all (Fin.init c)
    ⟨P ∪ upair (c (Fin.last m)) (c (Fin.last m)),
      Fin.lastCases (mem_union.2 (.inr (by simp))) fun i => mem_union.2 (.inl (h i))⟩

/-- **Small witnesses.** If every set is in `L(C, ℝ)`, and a `Σ₁` relation holds of some subsets `c`
of a transitive image `T` of the reals and some sets, then it holds of `c` and some elements of a
transitive set that is an image of the reals. -/
theorem exists_small_witness_over {V : Type u} [L.Structure V] [IsZF V] {C T : V} (hC : C ⊆ Rl V)
    (hL : ∀ z : V, InL (opair C (Rl V)) z) (hT : IsTrans T) (hTI : IsImR T) {k j : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin (k + j) → A) → Prop} (hP : S1 P) {c : Fin k → V}
    (hc : ∀ i, c i ⊆ T) {w : Fin j → V} (h : P ⟨V⟩ (Fin.append c w)) :
    ∃ N, IsTrans N ∧ IsImR N ∧ T ⊆ N ∧ ∃ w' : Fin j → V, (∀ i, w' i ∈ N) ∧
      P ⟨V⟩ (Fin.append c w') := by
  obtain ⟨χ, -, -, h1, h2⟩ := hP.exists_rIn
  obtain ⟨χ', hχ⟩ := exists_formula_exs.{u} χ
  obtain ⟨t, ht⟩ := h2 ⟨V⟩ _ h
  obtain ⟨W, hW⟩ := exists_mem_all w
  obtain ⟨N, hN, hNR, hTN, hcN, h3⟩ := exists_small_over hC hL hT hTI (χ := χ') hc
    ⟨W ∪ upair t t, fun N hN hcN htN => by
      refine (hχ ⟨V⟩ N c).2 ⟨w, fun i => hN _ htN _ (mem_union.2 (.inl (hW i))),
        ht N hN (fun i => ?_) (hN _ htN _ (mem_union.2 (.inr (by simp))))⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hcN i
      · rw [Fin.append_right]; exact hN _ htN _ (mem_union.2 (.inl (hW i)))⟩
  obtain ⟨w', hw', h4⟩ := (hχ ⟨V⟩ N c).1 h3
  refine ⟨N, hN, hNR, hTN, w', hw', h1 ⟨V⟩ N _ hN (fun i => ?_) h4⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact hcN i
  · rw [Fin.append_right]; exact hw' i

/-- The form of `exists_small_witness_over` for parameters that are reals and sets of reals. -/
theorem exists_small_witness {V : Type u} [L.Structure V] [IsZF V] {C : V} (hC : C ⊆ Rl V)
    (hL : ∀ z : V, InL (opair C (Rl V)) z) {k j : ℕ}
      {P : ∀ A : ZModel.{u}, (Fin (k + j) → A) → Prop}
    (hP : S1 P) {c : Fin k → V} (hc : ∀ i, c i ⊆ Vs omega ∪ Rl V) {w : Fin j → V}
    (h : P ⟨V⟩ (Fin.append c w)) :
    ∃ N, IsTrans N ∧ IsImR N ∧ Rl V ⊆ N ∧ ∃ w' : Fin j → V, (∀ i, w' i ∈ N) ∧
      P ⟨V⟩ (Fin.append c w') :=
  let ⟨N, h1, h2, h3, h4⟩ :=
    exists_small_witness_over hC hL isTrans_HF_union_Rl (isImR_Vs_omega.union isImR_Rl) hP hc h
  ⟨N, h1, h2, fun y hy => h3 y (mem_union.2 (.inr hy)), h4⟩

/-! ### The scale -/

/-- `Δ₁` relations are absolute for end embeddings. -/
theorem _root_.SetModel.D1.endEmb_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] {n : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D1 P) (e : EndEmb W U) (c : Fin n → W) :
    P ⟨U⟩ (fun i => e (c i)) ↔ P ⟨W⟩ c :=
  ⟨fun h1 => by_contra fun h2 => h.neg.endEmb e h2 h1, h.pos.endEmb e⟩

section Scale

variable {V : Type u} [L.Structure V] [IsZF V] {φ : (LP 2).BoundedFormula Empty 1}
  {θ γ A B C c P x y w η i : V}

theorem hcV_iff (hA : A ⊆ Rl V) (hC : C ⊆ Rl V) (hy : y ∈ Rl V) :
    HCV φ (Rl V) A C y ↔ HCSatR ![A, C] φ ![y] := by
  have h1 : ∀ i, (![y] : Fin 1 → V) i ∈ Rl V := fun i => by fin_cases i; exact hy
  obtain ⟨h2, h3⟩ := secR_join2 hA hC
  rw [HCV, RF.realV_iff (fun _ h => h) _ h1,
    ← (exists_real_of_HCSatR.{u} φ).choose_spec ⟨V⟩ _ _ join2_subset h1]
  refine iff_of_eq (congrArg (fun E => HCSatR E φ ![y]) (funext fun i => ?_))
  fin_cases i
  · exact h2
  · exact h3

/-- The function that sends a set of reals to its Wadge rank. -/
noncomputable def wrF (V : Type u) [L.Structure V] [IsZF V] : V := lam (power (Rl V)) wr

theorem mem_lvl_wrF : B ∈ lvl (wrF V) (power (Rl V)) η ↔ B ⊆ Rl V ∧ wr B ∈ η := by
  rw [lvl, mem_sep, mem_power]
  exact and_congr_right fun hB => by rw [wrF, app_lam (mem_power.2 hB)]

theorem mem_lvE_wrF : B ∈ lvE (wrF V) (power (Rl V)) η ↔ B ⊆ Rl V ∧ wr B = η := by
  rw [lvE, mem_sep, mem_power]
  exact and_congr_right fun hB => by rw [wrF, app_lam (mem_power.2 hB)]

/-- The level `L_β(D, ℝ)` is the same for all sets `D` of reals of Wadge rank `η`, if `β ≥ ω`. -/
theorem Lv_eq_of_mem_lvE (h : IsWadgeWo V) {β : V} (hβ : IsOrd β) (hω : omega ⊆ β) :
    ∀ D, D ∈ lvE (wrF V) (power (Rl V)) η → ∀ D', D' ∈ lvE (wrF V) (power (Rl V)) η →
      Lv (opair D (Rl V)) β = Lv (opair D' (Rl V)) β := fun D hD D' hD' => by
  obtain ⟨h1, h2⟩ := mem_lvE_wrF.1 hD
  obtain ⟨h3, h4⟩ := mem_lvE_wrF.1 hD'
  obtain ⟨h5, h6⟩ := (h.wr_eq_iff h1 h3).1 (h2.trans h4.symm)
  exact Lv_eq_of_wLe h1 h3 h5 h6 hβ hω

/-- The levels of an initial segment of the Wadge order. -/
theorem WkOn.lvl_eq (hW : WkOn (Rl V) c P γ) (h : IsWadgeWo V) (hγ : IsOrd γ) (hi : i ∈ γ) :
    lvl (wrF V) (power (Rl V)) i = lvl c P i := SetModel.ext fun B => by
  rw [mem_lvl_wrF, lvl, mem_sep]
  constructor
  · rintro ⟨hB, h1⟩
    have h2 := (hW.mem_iff h hB).2 (hγ.1 _ hi _ h1)
    exact ⟨h2, by rwa [hW.app_eq h h2]⟩
  · rintro ⟨h2, h1⟩
    rw [hW.app_eq h h2] at h1
    exact ⟨hW.1.2.1 _ h2, h1⟩

@[inherit_doc WkOn.lvl_eq]
theorem WkOn.lvE_eq (hW : WkOn (Rl V) c P γ) (h : IsWadgeWo V) (hi : i ∈ γ) :
    lvE (wrF V) (power (Rl V)) i = lvE c P i := SetModel.ext fun B => by
  rw [mem_lvE_wrF, lvE, mem_sep]
  constructor
  · rintro ⟨hB, rfl⟩
    have h2 := (hW.mem_iff h hB).2 hi
    exact ⟨h2, hW.app_eq h h2⟩
  · rintro ⟨h2, h1⟩
    exact ⟨hW.1.2.1 _ h2, hW.app_eq h h2 ▸ h1⟩

variable (φ) in
/-- **The tree of the scale**, on `ω × θ`: the tree with bounds of the amalgamation of the trees
with bounded witnesses. -/
noncomputable def scTree (θ A : V) : V := treeSc (am6 φ θ (Rl V) A (wrF V) (power (Rl V))) θ

theorem isTreeOn_scTree : IsTreeOn (scTree φ θ A) θ := isTreeOn_treeSc

/-- The part of the tree of the scale below `γ` is defined from the initial segment of the Wadge
order. -/
theorem trT_scTree (h : IsWadgeWo V) (hγ : γ ⊆ θ) (hγo : IsOrd γ) (hW : WkOn (Rl V) c P γ) :
    trT (scTree φ θ A) γ = treeSc (am6 φ γ (Rl V) A c P) γ :=
  trT_treeSc hγ fun _ _ => opair_mem_am6_congr hγ (fun _ hi => hW.lvl_eq h hγo hi) fun _ hi =>
    hW.lvE_eq h hi

end Scale

/-! ### `Σ²₁` definitions from initial segments of the Wadge order -/

/-- **A criterion for `Σ²₁(A)`.** Let `Q` be a `Δ₁` relation of an ordinal `γ`, the set of reals,
the set `A`, the initial segment of the Wadge order with the length `γ`, and a real `w`. If `w ∈ S`
implies `Q` for all large `γ < Θ`, and is implied by `Q` for some `γ < Θ`, then `S` is `Σ²₁(A)`. -/
theorem isSigma21_of_wkOn {V : Type u} [L.Structure V] [IsZF V] {θ A S : V} (h : AD V)
    (hdc : DCon (Rl V))
    (hθ : IsTheta θ) (hA : A ⊆ Rl V) (hS : S ⊆ Rl V) {Q : ∀ M : ZModel.{u}, (Fin 6 → M) →
      Prop} (hQ : D1 Q)
    (hQo : ∀ (M : ZModel.{u}) (c : Fin 6 → M), Q M c → IsOrd (c 0))
    (h1 : ∀ γ, γ ∈ θ → ∀ c P w, w ∈ Rl V → WkOn (Rl V) c P γ → Q ⟨V⟩ ![γ, Rl V, A, c, P, w] → w ∈ S)
    (h2 : ∀ w, w ∈ S → ∃ γ₀, γ₀ ∈ θ ∧ ∀ γ, γ ∈ θ → γ₀ ⊆ γ → ∀ c P, WkOn (Rl V) c P γ →
      Q ⟨V⟩ ![γ, Rl V, A, c, P, w]) : IsSigma21 A S := by
  have hw := h.isWadgeWo hdc
  let R : ∀ M : ZModel.{u}, (Fin (1 + 2) → M) → Prop := fun M c => ∃ γ k P B : M,
    (B ⊆ c 2 ∧ B ∉ P ∧ WkOn (c 2) k P γ) ∧ Q M ![γ, c 2, c 1, k, P, c 0]
  have hR : S1 R := by
    refine .ex (.ex (.ex (.ex (.and (.and ?_ (.and ?_ ?_)) ?_))))
    · exact (D1.subset (.var (Fin.last _)) (.var 2)).pos
    · exact (D1.mem (.var (Fin.last _)) (.var 5)).neg
    · exact (D1.wkOn (.var 2) (.var 4) (.var 5) (.var 3)).pos
    · refine (hQ.pos.comp (θ := ![fun _ c => c 3, fun _ c => c 2, fun _ c => c 1, fun _ c => c 4,
        fun _ c => c 5,
        fun _ c => c 0]) fun i => by fin_cases i <;> exact .var _).congr fun M c => ?_
      exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  obtain ⟨φ, hφ⟩ := exists_formula_of_s1.{u} (k := 2) (n := 1) hR 0 1
  refine ⟨φ, fun w => ?_⟩
  constructor
  · intro hwS
    have hwR := hS w hwS
    obtain ⟨γ₀, hγ₀, h3⟩ := h2 w hwS
    obtain ⟨C, hC, rfl⟩ := (hw.range_wr hθ).1 hγ₀
    -- a set of reals above `A` with a rank that is at least `γ₀`
    obtain ⟨D, hD, hAD, hCD⟩ : ∃ D, D ⊆ Rl V ∧ WLe A D ∧ wr C ⊆ wr D := by
      rcases h.wLe_total hA hC with h4 | h4
      · exact ⟨C, hC, h4, Subset.refl _⟩
      · exact ⟨A, hA, .refl hA, (hw.wr_subset_iff hC hA).2 h4⟩
    refine ⟨hwR, ?_⟩
    obtain ⟨h5, h6⟩ := hφ ⟨V⟩ A ![w] hdc hA fun i => by fin_cases i; exact hwR
    let e := InL.emb (opair D (Rl V))
    have hRl : e (Rl _) = Rl V := InL.coe_Rl D
    have hRe : ∀ y, y ∈ Rl V → ∃ y', e y' = y := fun y hy => InL.exists_real D hy
    obtain ⟨w', rfl⟩ := hRe w hwR
    obtain ⟨a, ha, -, rfl⟩ := hAD.exists_rd
    obtain ⟨a', rfl⟩ := hRe a ha
    have hA' : e (rd (InL.set D) a') = rd D (e a') := e.map_rd hRl (InL.set D) a'
    obtain ⟨c, P, γ, h7, h8, h9⟩ := exists_wkOn_inL h hdc hD
    have h8' : e γ = wr D := h8
    have h10 : Q ⟨V⟩ ![e γ, Rl V, rd D (e a'), e c, e P, e w'] :=
      h3 _ (by rw [h8']; exact hw.wr_mem_theta hθ hD) (by rw [h8']; exact hCD) _ _ h7.map
    have h11 : Q ⟨_⟩ ![γ, Rl _, rd (InL.set D) a', c, P, w'] := by
      refine (hQ.endEmb_iff e _).1 (Eq.mp (congrArg _ (funext fun i => ?_)) h10)
      fin_cases i
      exacts [rfl, hRl.symm, hA'.symm, rfl, rfl, rfl]
    obtain ⟨E, hE, h12⟩ := h6 D hD ⟨![w'], rd (InL.set D) a', fun i => by
      fin_cases i; rfl, hA', γ, c, P,
      InL.set D, ⟨e.subset_iff.1 (hRl.symm ▸ hD), fun h13 => h9 (e.mem_iff.2 h13), h7⟩, h11⟩
    exact ⟨E, hE, h12 _ rfl rfl⟩
  · rintro ⟨hwR, D, hD, h3⟩
    obtain ⟨h5, h6⟩ := hφ ⟨V⟩ A ![w] hdc hA fun i => by fin_cases i; exact hwR
    have h4 : QIn R D A ![w] := h5 ![A, D] rfl h3
    obtain ⟨w', A', hw', hA', γ, c, P, B, ⟨hB, hBP, h7⟩, h8⟩ := h4
    let e := InL.emb (opair D (Rl V))
    have hRl : e (Rl _) = Rl V := InL.coe_Rl D
    have hw0 : e (w' 0) = w := hw' 0
    have hBR : e B ⊆ Rl V := Eq.mp (congrArg (e B ⊆ ·) hRl) (e.subset_iff.2 hB)
    have hγ : IsOrd (e γ) := e.isOrd_iff.2 (hQo _ _ h8)
    have h9 : e γ ∈ θ := by
      have h10 : wr (e B) ∉ e γ := fun h10 => hBP (e.mem_iff.1 ((h7.map.mem_iff hw hBR).2 h10))
      have h11 := ((isOrd_wr _).not_mem_iff hγ).1 h10
      exact hγ.mem_of_subset_of_mem hθ.1 h11 (hw.wr_mem_theta hθ hBR)
    refine h1 _ h9 (e c) (e P) w hwR h7.map (Eq.mp (congrArg _ (funext fun i => ?_))
      ((hQ.endEmb_iff e _).2 h8))
    fin_cases i
    exacts [rfl, hRl, hA', rfl, rfl, hw0]

section Star

variable {V : Type u} [L.Structure V] [IsZF V] {φ : (LP 2).BoundedFormula Empty 1} {θ A : V}

/-- **The norms of the leftmost branches of the tree of the scale are a `Σ²₁(A)` scale.** The
relations of the norms are decided in the part of the tree below any large ordinal `γ < Θ`, and this
part is defined from the initial segment of the Wadge order of length `γ`. -/
theorem hasScale21_proj_scTree (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hA : A ⊆ Rl V) :
    HasScale21 A (proj (scTree φ θ A) θ) := by
  have hw := h.isWadgeWo hdc
  have hl := hθ.isLim
  have hT : S1T fun (M : ZModel.{u}) (c : Fin 6 → M) =>
    treeSc (am6 φ (c 0) (c 1) (c 2) (c 3) (c 4)) (c 0) :=
    .treeSc ((s1t_am6 φ).comp (θ := ![fun _ c => c 0, fun _ c => c 1, fun _ c => c 2,
      fun _ c => c 3,
      fun _ c => c 4]) fun i => by fin_cases i <;> exact .var _) (.var 0)
  have hm : ∀ {w}, w ∈ Rl V → app (evn w) ∅ ∈ (omega : V) := fun hw => tg_mem (evn_mem hw)
  -- large ordinals below `Θ`
  have hx : ∀ {x γ₀ γ : V}, γ₀ ∈ θ → x ∈ proj (trT (scTree φ θ A) γ₀) γ₀ → γ ∈ θ → γ₀ ⊆ γ →
      x ∈ proj (trT (scTree φ θ A) γ) γ := fun h0 hx hγ h1 => by
    obtain ⟨h2, h3⟩ := (mem_proj_trT_treeSc hθ.1 h0).1.1 hx
    exact (mem_proj_trT_treeSc hθ.1 hγ).1.2 ⟨h2, h1 _ h3⟩
  refine ⟨tsc (scTree φ θ A) θ, ⟨isSemiscale_tsc hθ.1, fun s x hs hx hsx hc m hm =>
    tsc_lsc hθ.1 hm hs hx hsx hc⟩,
    ?_, ?_⟩
  · refine isSigma21_of_wkOn h hdc hθ hA (fun w hw => ((mem_sep).1 hw).1)
      (Q := fun M c => CmpLe (treeSc (am6 φ (c 0) (c 1) (c 2) (c 3) (c 4)) (c 0)) (c 0)
        (succ (app (evn (c 5)) ∅)) (evn (odd (c 5))) (odd (odd (c 5))))
      (.cmpLe hT (.var 0) (.succ (.app (.evn (.var 5)) .empty)) (.evn (.odd (.var 5)))
        (.odd (.odd (.var 5))))
      (fun M c hc => hc.1.1) ?_ ?_
    · intro γ hγ c P w hwR hW hQ
      have hγo := hθ.1.mem hγ
      refine (mem_sep).2 ⟨hwR, (tsc_le_iff_exists hl (hm hwR)).2 ⟨γ, hγ, ?_⟩⟩
      have h1 := (cmpLe_iff hγo isTreeOn_treeSc (hm hwR)).1 hQ
      have h2 : trT (scTree φ θ A) γ = _ := trT_scTree hw (hθ.1.1 _ hγ) hγo hW
      rw [scTree] at h2
      rw [h2]; exact h1
    · intro w hwS
      obtain ⟨hwR, h1⟩ := (mem_sep).1 hwS
      obtain ⟨γ₀, hγ₀, h2, -⟩ := (tsc_le_iff_exists hl (hm hwR)).1 h1
      refine ⟨γ₀, hγ₀, fun γ hγ h3 c P hW => ?_⟩
      have hγo := hθ.1.mem hγ
      have h4 := hx hγ₀ h2 hγ h3
      refine (cmpLe_iff hγo isTreeOn_treeSc (hm hwR)).2 ?_
      have h5 : trT (scTree φ θ A) γ = _ := trT_scTree hw (hθ.1.1 _ hγ) hγo hW
      change evn (odd w) ∈ proj (treeSc (am6 φ γ (Rl V) A c P) γ) γ ∧
        (odd (odd w) ∉ proj (treeSc (am6 φ γ (Rl V) A c P) γ) γ ∨
          app (app (tsc (treeSc (am6 φ γ (Rl V) A c P) γ) γ) _) (evn (odd w)) ⊆
            app (app (tsc (treeSc (am6 φ γ (Rl V) A c P) γ) γ) _) (odd (odd w)))
      rw [← h5]
      refine ⟨h4, ?_⟩
      by_cases hy : odd (odd w) ∈ proj (trT (scTree φ θ A) γ) γ
      · refine .inr ?_
        have h6 := ((mem_proj_trT_treeSc hθ.1 hγ).1.1 hy).1
        rw [← (isOrd_tsc hγo (hm hwR) hy).not_mem_iff (isOrd_tsc hγo (hm hwR) h4), scTree,
          tsc_trT_treeSc_iff hθ.1 hγ (hm hwR) hy h4]
        exact ((isOrd_tsc hθ.1 (hm hwR) h6).not_mem_iff (isOrd_tsc hθ.1 (hm hwR) h1.1)).2
          (h1.2.resolve_left fun h => h h6)
      · exact .inl hy
  · refine isSigma21_of_wkOn h hdc hθ hA (fun w hw => ((mem_sep).1 hw).1)
      (Q := fun M c => CmpLt (treeSc (am6 φ (c 0) (c 1) (c 2) (c 3) (c 4)) (c 0)) (c 0)
        (succ (app (evn (c 5)) ∅)) (evn (odd (c 5))) (odd (odd (c 5))))
      (.cmpLt hT (.var 0) (.succ (.app (.evn (.var 5)) .empty)) (.evn (.odd (.var 5)))
        (.odd (.odd (.var 5))))
      (fun M c hc => hc.1.1) ?_ ?_
    · intro γ hγ c P w hwR hW hQ
      have hγo := hθ.1.mem hγ
      refine (mem_sep).2 ⟨hwR, (tsc_lt_iff_exists hl (hm hwR)).2 ⟨γ, hγ, ?_⟩⟩
      have h1 := (cmpLt_iff hγo isTreeOn_treeSc (hm hwR)).1 hQ
      have h2 : trT (scTree φ θ A) γ = _ := trT_scTree hw (hθ.1.1 _ hγ) hγo hW
      rw [scTree] at h2
      rw [h2]; exact h1
    · intro w hwS
      obtain ⟨hwR, h1⟩ := (mem_sep).1 hwS
      obtain ⟨γ₀, hγ₀, h2, -⟩ := (tsc_lt_iff_exists hl (hm hwR)).1 h1
      refine ⟨γ₀, hγ₀, fun γ hγ h3 c P hW => ?_⟩
      have hγo := hθ.1.mem hγ
      have h4 := hx hγ₀ h2 hγ h3
      refine (cmpLt_iff hγo isTreeOn_treeSc (hm hwR)).2 ?_
      have h5 : trT (scTree φ θ A) γ = _ := trT_scTree hw (hθ.1.1 _ hγ) hγo hW
      change evn (odd w) ∈ proj (treeSc (am6 φ γ (Rl V) A c P) γ) γ ∧
        (odd (odd w) ∉ proj (treeSc (am6 φ γ (Rl V) A c P) γ) γ ∨
          app (app (tsc (treeSc (am6 φ γ (Rl V) A c P) γ) γ) _) (evn (odd w)) ∈
            app (app (tsc (treeSc (am6 φ γ (Rl V) A c P) γ) γ) _) (odd (odd w)))
      rw [← h5]
      refine ⟨h4, ?_⟩
      by_cases hy : odd (odd w) ∈ proj (trT (scTree φ θ A) γ) γ
      · refine .inr ?_
        rw [scTree, tsc_trT_treeSc_iff hθ.1 hγ (hm hwR) h4 hy]
        exact h1.2.resolve_left fun h => h ((mem_proj_trT_treeSc hθ.1 hγ).1.1 hy).1
      · exact .inl hy

end Star

section Proj

variable {V : Type u} [L.Structure V] [IsZF V] {φ : (LP 2).BoundedFormula Empty 1}
  {θ A T Y Y' x μ η β α ξ m : V}

/-- The projection of a tree on `ω × Y'` does not depend on the set of which the second components
are sequences. -/
theorem _root_.SetModel.IsTreeOn.proj_subset (hT : IsTreeOn T Y') : proj T Y ⊆ proj T Y' :=
    fun x hx => by
  rw [← projM_omega] at hx ⊢
  exact Leftmost.projM_subset_of_isTr hT x hx

/-- **The reals in the projection of the tree of the scale have witnesses.** -/
theorem exists_of_mem_proj_scTree (h : IsWadgeWo V) (hA : A ⊆ Rl V)
    (hx : x ∈ proj (scTree φ θ A) θ) :
    x ∈ Rl V ∧ ∃ C, C ⊆ Rl V ∧ HCSatR ![A, C] φ ![x] := by
  obtain ⟨hxf, b, hb, -, h1⟩ := mem_proj_treeSc.1 hx
  have hxR := mem_Rl.2 hxf
  have h2 : IsFunc (lam omega fun i => app b (succ i)) omega θ :=
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hb.app_mem (succ_mem_omega hi)
  have h3 : x ∈ proj (am6 φ θ (Rl V) A (wrF V) (power (Rl V))) θ :=
    mem_proj.2 ⟨hxf, _, h2, fun k hk => by
    rw [rst_eq_lam h2 hk, show lam k (app (lam omega fun i => app b (succ i))) = lam k fun i =>
      app b (succ i) from
      (isFn_lam _).ext (isFn_lam _) fun j hj => by
        rw [app_lam hj, app_lam hj, app_lam (mem_omega_subset hk j hj)] ]
    exact h1 k hk⟩
  obtain ⟨μ, -, η, -, β, -, α, -, ξ, -, m, -, h4⟩ := mem_proj_am6.1 h3
  obtain ⟨-, b', hb'⟩ := mem_proj.1 h4
  obtain ⟨-, _, -, T, -, h5, -⟩ := (mem_sep (dp_leaf φ)).1 (hb'.2 ∅ empty_mem_omega)
  obtain ⟨D, -, hD⟩ := h5.1.2
  rw [h5.leaf_eq (Lv_eq_of_mem_lvE h hD.1 h5.1.1)] at h4
  obtain ⟨C, hC, h6⟩ := h5.2.2 x hxR ⟨hD.1, h5.2.1, h5.2.1.proj_subset x h4⟩
  have hCR := (mem_lvl_wrF.1 hC).1
  exact ⟨hxR, C, hCR, (hcV_iff hA hCR hxR).1 h6⟩

/-- Finitely many ordinals below a limit ordinal have a common bound. -/
theorem exists_common_bound (hθ : IsLim θ) : ∀ {n : ℕ} (c : Fin n → V), (∀ i, c i ∈ θ) →
    ∃ δ, δ ∈ θ ∧ ∀ i, c i ∈ δ
  | 0, _, _ => let ⟨δ, h⟩ := hθ.2.1; ⟨δ, h, fun i => i.elim0⟩
  | n + 1, c, hc => by
    obtain ⟨δ, hδ, h1⟩ := exists_common_bound hθ (Fin.init c) fun i => hc _
    have h2 := hc (Fin.last n)
    have hδo := hθ.1.mem hδ
    have hco := hθ.1.mem h2
    rcases hδo.mem_or_subset hco with h | h
    · refine ⟨_, hθ.2.2 _ h2, Fin.lastCases (mem_succ.2 (.inr rfl)) fun i => mem_succ.2 (.inl ?_)⟩
      exact hco.1 _ h _ (h1 i)
    · refine ⟨_, hθ.2.2 _ hδ, Fin.lastCases ((hco.mem_succ_iff hδo).2 h) fun i =>
        mem_succ.2 (.inl (h1 i))⟩

/-- The projections of the trees in the amalgamation are contained in the projection of the tree of
the scale. -/
theorem IsLeaf.mem_proj_scTree (hw : IsWadgeWo V) (hθ : IsTheta θ) (hμ : μ ∈ θ) (hη : η ∈ θ)
    (hβ : β ∈ θ)
    (h : IsLeaf φ (Rl V) A (lvE (wrF V) (power (Rl V)) η) (lvl (wrF V) (power (Rl V)) μ) β α ξ m T)
    (hx : x ∈ proj T β) : x ∈ proj (scTree φ θ A) θ := by
  obtain ⟨D, -, hD⟩ := h.1.2
  have hα := hD.2.1
  have hξ := hD.2.2.1
  have hm := hD.2.2.2.1
  have hβs := hθ.1.1 _ hβ
  obtain ⟨δ, hδ, h1⟩ := exists_common_bound hθ.isLim ![μ, η, β, α, ξ, m] fun i => by
    fin_cases i
    exacts [hμ, hη, hβ, hβs _ hα, hβs _ hξ, hθ.1.1 _ hθ.omega_mem _ hm]
  have hδs := hθ.1.1 _ hδ
  have h2 : x ∈ proj (am6 φ δ (Rl V) A (wrF V) (power (Rl V))) δ := mem_proj_am6.2
    ⟨μ, h1 0, η, h1 1, β, h1 2, α, h1 3, ξ, h1 4, m, h1 5, by
      rw [h.leaf_eq (Lv_eq_of_mem_lvE hw hD.1 h.1.1)]
      obtain ⟨hxf, b, hb⟩ := mem_proj.1 hx
      exact mem_proj.2 ⟨hxf, b, hb.1.isFn.isFunc fun i hi => (hθ.1.mem hδ).1 _ (h1 2) _
        (hb.1.app_mem hi), hb.2⟩⟩
  obtain ⟨hxf, b, hb⟩ := mem_proj.1 h2
  have h3 : ∀ {i}, i ∈ (omega : V) → app (cns δ b) (succ i) = app b i := app_cns_succ δ b
  refine mem_proj_treeSc.2 ⟨hxf, cns δ b, isFunc_cns hδ (hb.1.isFn.isFunc fun i hi =>
    hδs _ (hb.1.app_mem hi)),
    fun i hi => by rw [h3 hi, app_cns_empty]; exact hb.1.app_mem hi, fun k hk => ?_⟩
  rw [show (lam k fun i => app (cns δ b) (succ i)) = rst b k from ?_]
  · exact (opair_mem_am6_congr hδs (fun _ _ => rfl) (fun _ _ => rfl)
      (mem_FinSeq.2 ⟨k, hk, hb.1.rst (mem_omega_subset hk)⟩)).2 (hb.2 k hk)
  · rw [rst_eq_lam hb.1 hk]
    exact (isFn_lam _).ext (isFn_lam _) fun j hj => by
      rw [app_lam hj, app_lam hj, h3 (mem_omega_subset hk j hj)]

end Proj

/-! ### Trees with bounded witnesses have small definitions -/

/-- `X` is an initial segment of the Wadge order, with a set `R` in place of the set of reals. -/
def WInit {V : Type u} [L.Structure V] [IsZF V] (R X : V) : Prop :=
  (∀ B, B ∈ X → B ⊆ R) ∧ ∀ B, B ∈ X → ∀ a, a ∈ R → ∃ B', B' ∈ X ∧ RdV R B' B a

theorem _root_.SetModel.D1.wInit {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f)
    (hg : S1T g) : D1 fun A c => WInit (f A c) (g A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 2 → A) => WInit (c 0) (c 1) := by
    unfold WInit
    repeat' first | refine D1.rdV ?_ ?_ ?_ ?_ | s1_step
  exact h'.comp (θ := ![f, g]) fun i => by fin_cases i <;> assumption

section Small

variable {V : Type u} [L.Structure V] [IsZF V] {φ : (LP 2).BoundedFormula Empty 1}
  {θ A B D F T X x κ : V}

theorem wInit_power : WInit (Rl V) (power (Rl V)) :=
  ⟨fun _ hB => mem_power.1 hB, fun B hB a ha => ⟨_, mem_power.2 (rd_subset B a),
    (rdV_iff (rd_subset B a) (mem_power.1 hB) ha).2 fun _ => rfl⟩⟩

/-- An initial segment of the Wadge order that is an image of the reals is the set of the sets of
reals with a Wadge rank below some ordinal below `Θ`. -/
theorem WInit.exists_eq_lvl (hW : WInit (Rl V) X) (h : IsWadgeWo V) (hθ : IsTheta θ)
    (hX : (∃ B, B ∈ X) → IsImR X) : ∃ η, η ∈ θ ∧ X = lvl (wrF V) (power (Rl V)) η := by
  have hm : ∀ z, z ∈ repl X wr ↔ ∃ B, B ∈ X ∧ z = wr B := fun z => mem_repl
  have hd : ∀ B B', B ∈ X → B' ⊆ Rl V → WLe B' B → B' ∈ X := fun B B' hB hB' h1 => by
    obtain ⟨a, ha, ha1, rfl⟩ := h1.exists_rd
    obtain ⟨B'', h2, h3⟩ := hW.2 B hB a ha
    rwa [← (rdV_iff (hW.1 _ h2) (hW.1 _ hB) ha).1 h3 ha1]
  have ho : IsOrd (repl X wr) := by
    refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := (hm y).1 hy
      obtain ⟨B', hB', h1, rfl⟩ := (h.mem_wr (hW.1 _ hB)).1 hz
      exact (hm _).2 ⟨B', hd B B' hB hB' ((h.1 _ _ (hW.1 _ hB) hB').resolve_left h1), rfl⟩
    · obtain ⟨B, hB, rfl⟩ := (hm y).1 hy
      exact (isOrd_wr B).1
  refine ⟨_, (hθ.2 _).2 ⟨ho, ?_⟩, SetModel.ext fun B => ?_⟩
  · by_cases h1 : ∃ B, B ∈ X
    · exact .inr ((hX h1).image (F := wr) (fun B hB => (hm _).2 ⟨B, hB, rfl⟩) fun z hz =>
        let ⟨B, hB, h2⟩ := (hm z).1 hz; ⟨B, hB, h2.symm⟩)
    · refine .inl (eq_empty_iff.2 fun z hz => ?_)
      obtain ⟨B, hB, -⟩ := (hm z).1 hz; exact h1 ⟨B, hB⟩
  · rw [mem_lvl_wrF]
    constructor
    · exact fun hB => ⟨hW.1 _ hB, (hm _).2 ⟨B, hB, rfl⟩⟩
    · rintro ⟨hB, h1⟩
      obtain ⟨B', hB', h2⟩ := (hm _).1 h1
      exact hd B' B hB' hB ((h.wr_eq_iff hB (hW.1 _ hB')).1 h2).1

/-- A set that is ordinal definable from `A` in `L(B, ℝ)` is defined from `A` in a level `L_β(B, ℝ)`
with `β ≥ ω`. -/
theorem ODIn.exists_level (h : ODIn B A T) : ∃ β α ξ m, omega ⊆ β ∧
    LvDef (opair B (Rl V)) A β α ξ m T ∧
    ∀ ζ, IsOrd ζ → ζ ∈ Lv (opair B (Rl V)) β → ζ ∈ β := by
  obtain ⟨A', T', rfl, rfl, h1⟩ := h
  let e := InL.emb (opair B (Rl V))
  have hRl : e (Rl _) = Rl V := InL.coe_Rl B
  have hX : e (opair (InL.set B) (Rl _)) = opair B (Rl V) :=
    (e.map_opair _ _).trans (congrArg (opair B) hRl)
  obtain ⟨β, α, ξ, m, hβ, h2, h3⟩ := exists_lvDef_of_inL (InL.forall_set B) h1
  refine ⟨e β, e α, e ξ, e m, ?_, ?_, fun ζ hζ h4 => ?_⟩
  · have h4 := e.subset_iff.2 (omega_subset_of_isLim hβ)
    rwa [e.map_omega] at h4
  · have h4 := (D1.lvDef (n := 7) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
      (.var 6)).pos.endEmb e
      (c := ![opair (InL.set B) (Rl _), A', β, α, ξ, m, T']) h2
    exact Eq.mp (congrArg (fun X => LvDef X (e A') (e β) (e α) (e ξ) (e m) (e T')) hX) h4
  · obtain ⟨ζ', h5, rfl⟩ := e.mem_map.1 (Eq.mpr (congrArg (ζ ∈ ·) (e.map_Lv _ β)) (Eq.mpr
      (congrArg (fun X => ζ ∈ Lv X (e β)) hX) h4))
    exact e.mem_iff.2 (h3 ζ' (e.isOrd_iff.1 hζ) h5)

/-- The set of the reals `y` with `jn a y ∈ D` belongs to `L(D, ℝ)`. -/
theorem inL_section {a : V} (ha : a ∈ Rl V) : InL (opair D (Rl V)) (sep (Rl V) fun y =>
    jn a y ∈ D) := by
  let e := InL.emb (opair D (Rl V))
  have hRl : e (Rl _) = Rl V := InL.coe_Rl D
  obtain ⟨a', rfl⟩ : ∃ a', e a' = a := InL.exists_real D ha
  have ha' : a' ∈ Rl _ := e.mem_iff.1 (Eq.mpr (congrArg (e a' ∈ ·) hRl) ha)
  have h1 : e (sep (Rl _) fun y => jn a' y ∈ InL.set D) = sep (Rl V) fun y => jn (e a') y ∈ D := by
    refine (e.map_sep (P := fun y => jn a' y ∈ InL.set D) (P' := fun y => jn (e a') y ∈ D)
      fun y hy => ?_).trans (by rw [hRl])
    rw [← e.map_jn ha' hy]
    change e _ ∈ e (InL.set D) ↔ _
    exact e.mem_iff
  exact h1 ▸ (sep (Rl _) fun y => jn a' y ∈ InL.set D : classSub (InL (opair D (Rl V)))).2

/-- For an image `F` of the reals there is one set `D` of reals such that `L(D, ℝ)` contains `B` and
all sets of reals in `F`. -/
theorem exists_inL_of_isImR (hB : B ⊆ Rl V) (hF : IsImR F) : ∃ D, D ⊆ Rl V ∧
    InL (opair D (Rl V)) B ∧
    ∀ C, C ∈ F → C ⊆ Rl V → InL (opair D (Rl V)) C := by
  obtain ⟨g, hg, hgs⟩ := hF
  let D : V := sep (Rl V) fun w => (tg (evn w) = ∅ ∧ odd w ∈ B) ∨
    (tg (evn w) ≠ ∅ ∧ odd w ∈ app g (odd (evn w)))
  have hD : ∀ a y, a ∈ Rl V → y ∈ Rl V →
      (jn a y ∈ D ↔ (tg a = ∅ ∧ y ∈ B) ∨ (tg a ≠ ∅ ∧ y ∈ app g (odd a))) := fun a y ha hy => by
    rw [mem_sep, evn_jn ha hy, odd_jn ha hy]; exact and_iff_right (jn_mem ha hy)
  have h0 := empty_mem_omega (V := V)
  have h1 := succ_mem_omega h0
  refine ⟨D, fun w hw => ((mem_sep).1 hw).1, ?_, fun C hC hCR => ?_⟩
  · have h2 := inL_section (D := D) (cstR_mem h0)
    rwa [show (sep (Rl V) fun y => jn (cstR ∅) y ∈ D) = B from SetModel.ext fun y => ?_] at h2
    rw [mem_sep]
    refine ⟨fun ⟨hy, h3⟩ => ?_, fun hy => ⟨hB y hy, (hD _ _ (cstR_mem h0) (hB y hy)).2
      (.inl ⟨app_cstR h0, hy⟩)⟩⟩
    exact ((hD _ _ (cstR_mem h0) hy).1 h3).elim And.right fun h4 => (h4.1 (app_cstR h0)).elim
  · obtain ⟨a, ha, rfl⟩ := hgs C hC
    have h3 := mk_mem h1 ha
    have h2 := inL_section (D := D) h3
    rwa [show (sep (Rl V) fun y => jn (mk (succ ∅) a) y ∈ D) = app g a from SetModel.ext
      fun y => ?_] at h2
    have h4 : tg (mk (succ ∅) a) ≠ ∅ := by rw [tg_mk h1 ha]; exact succ_ne_empty _
    rw [mem_sep]
    refine ⟨fun ⟨hy, h5⟩ => ?_, fun hy => ⟨hCR y hy, (hD _ _ h3 (hCR y hy)).2
      (.inr ⟨h4, by rwa [odd_mk h1 ha]⟩)⟩⟩
    have h6 := ((hD _ _ h3 hy).1 h5).resolve_left fun h => h4 h.1
    rw [odd_mk h1 ha] at h6; exact h6.2

end Small

section Exists

variable {V : Type u} [L.Structure V] [IsZF V] {φ : (LP 2).BoundedFormula Empty 1}
  {θ A B F T κ x : V}

/-- The relation of the reflection argument: the tree `c 9` is defined from `c 1` by the data `c 3`
to `c 8`, its projection contains `c 0`, `c 3` is a set of sets of reals, and `c 4` is an initial
segment of the Wadge order. -/
def SmallRel (φ : (LP 2).BoundedFormula Empty 1) (M : ZModel.{u}) (c : Fin (3 + 7) → M) : Prop :=
  (IsLeaf φ (c 2) (c 1) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) ∧ InProj (c 9) (c 5) (c 0)) ∧
    (∀ D, D ∈ c 3 → D ⊆ c 2) ∧ WInit (c 2) (c 4)

theorem d1_smallRel : D1 (SmallRel.{u} φ) :=
  .and (.and ((d1_isLeaf φ).comp (θ := ![fun _ c => c 2, fun _ c => c 1, fun _ c => c 3,
    fun _ c => c 4,
    fun _ c => c 5, fun _ c => c 6, fun _ c => c 7, fun _ c => c 8, fun _ c => c 9]) fun i => by
      fin_cases i <;> exact .var _) (.inProj (.var _) (.var _) (.var _)))
    (.and (.ball (.var 3) (.subset (.var (Fin.last _)) (.var 2))) (.wInit (.var _) (.var _)))

/-- **Trees with bounded witnesses have small definitions.** Let `T` be a tree that is ordinal
definable from `A` in some `L(B, ℝ)`, such that the reals in its projection have witnesses for `φ`
in an image `F` of the reals. For every real `x` in the projection there is a tree with the same
properties and with `x` in its projection that is defined from `A` in a level `L_β(D, ℝ)`, where
`ω ≤ β < Θ` and the Wadge rank of `D` is below `Θ`. The witnesses have their Wadge ranks below some
`μ < Θ`.

The bounds of `μ`, `η` and `β` below `Θ` are the reason for the bound in front of the comparison
of the reals in `am6`: one set of reals decides which data below a common bound are good. -/
theorem exists_isLeaf (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hA : A ⊆ Rl V) (hκ : IsOrd κ)
    (hT : IsTreeOn T κ) (hx : x ∈ proj T κ) (hB : B ⊆ Rl V) (hBT : ODIn B A T) (hF : IsImR F)
    (hw : ∀ y, y ∈ proj T κ → ∃ C, C ∈ F ∧ C ⊆ Rl V ∧ HCSatR ![A, C] φ ![y]) :
    ∃ μ η β α ξ m T', μ ∈ θ ∧ η ∈ θ ∧ β ∈ θ ∧ x ∈ proj T' β ∧
      IsLeaf φ (Rl V) A (lvE (wrF V) (power (Rl V)) η) (lvl (wrF V) (power (Rl V)) μ) β α
        ξ m T' := by
  have hAT : InL (opair B (Rl V)) A ∧ InL (opair B (Rl V)) T := by
    obtain ⟨A', T', rfl, rfl, -⟩ := hBT
    exact ⟨A'.2, T'.2⟩
  obtain ⟨β, α, ξ, m, hω, h1, h3⟩ := hBT.exists_level
  -- `T` is a tree on `ω × β`
  have hTβ : IsTreeOn T β := by
    refine ⟨fun z hz => ?_, hT.2⟩
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 z hz
    refine ⟨n, hn, s, t, hs, ht.isFn.isFunc fun i hi => h3 _ (hκ.mem (ht.app_mem hi)) ?_, rfl⟩
    have htr := isTrans_Lv (opair B (Rl V)) β
    have h4 := htr _ (htr _ h1.2.2.2.2.2.1 _ hz) (upair s t) (by simp [opair])
    have h5 := htr _ (htr _ h4 t (by simp)) _ (ht.opair_app_mem hi)
    exact htr _ (htr _ h5 (upair i (app t i)) (by simp [opair])) _ (by simp)
  have hxβ : InProj T β x := ⟨h1.1, hTβ, hTβ.proj_subset x hx⟩
  have hxR := (mem_proj.1 hx).1
  -- a model `L(D, ℝ)` with all the data
  obtain ⟨D, hD, hBD, hCD⟩ := exists_inL_of_isImR hB hF
  have hsub : ∀ {z}, InL (opair B (Rl V)) z → InL (opair D (Rl V)) z :=
    fun hz => InL.trans (InL.opair_mem hBD (inL_right _ _)) hz
  let e := InL.emb (opair D (Rl V))
  have hRl : e (Rl _) = Rl V := InL.coe_Rl D
  have hRe : ∀ y, y ∈ Rl V → ∃ y', e y' = y := fun y hy => InL.exists_real D hy
  obtain ⟨A', rfl⟩ : ∃ z, e z = A := ⟨⟨A, hsub hAT.1⟩, rfl⟩
  obtain ⟨T', rfl⟩ : ∃ z, e z = T := ⟨⟨T, hsub hAT.2⟩, rfl⟩
  obtain ⟨B', rfl⟩ : ∃ z, e z = B := ⟨⟨B, hBD⟩, rfl⟩
  have hX : e (opair B' (Rl _)) = opair (e B') (Rl V) :=
    (e.map_opair _ _).trans (congrArg (opair (e B')) hRl)
  obtain ⟨β', rfl⟩ : ∃ z, e z = β := ⟨⟨β, InL.ord _ h1.1⟩, rfl⟩
  obtain ⟨α', rfl⟩ : ∃ z, e z = α := ⟨⟨α, InL.ord _ (h1.1.mem h1.2.1)⟩, rfl⟩
  obtain ⟨ξ', rfl⟩ : ∃ z, e z = ξ := ⟨⟨ξ, InL.ord _ (h1.1.mem h1.2.2.1)⟩, rfl⟩
  obtain ⟨m', rfl⟩ : ∃ z, e z = m := ⟨⟨m, InL.ord _ (isOrd_of_mem_omega h1.2.2.2.1)⟩, rfl⟩
  obtain ⟨x', rfl⟩ := hRe x (mem_Rl.2 hxR)
  have hAR' : A' ⊆ Rl _ := e.subset_iff.1 (Eq.mpr (congrArg (e A' ⊆ ·) hRl) hA)
  have hR' : ∀ {y}, e y ∈ Rl V → y ∈ Rl _ := fun {y} hy => e.mem_iff.1
    (Eq.mpr (congrArg (e y ∈ ·) hRl) hy)
  -- the relation holds in the model
  have h4 : SmallRel φ ⟨classSub (InL (opair D (Rl V)))⟩
      (Fin.append ![x', A', Rl _] ![upair B' B', power (Rl _), β', α', ξ', m', T']) := by
    refine ⟨⟨⟨⟨?_, B', (mem_upair).2 (.inl rfl), ?_⟩, ?_, fun y hy hy' => ?_⟩, ?_⟩, fun D' hD' =>
      ?_, wInit_power⟩
    · exact e.subset_iff.1 (by rwa [e.map_omega])
    · exact ((D1.lvDef (n := 7) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
        (.var 6)).endEmb_iff e
        ![opair B' (Rl _), A', β', α', ξ', m', T']).1
        (Eq.mpr (congrArg (fun X => LvDef X (e A') (e β') (e α') (e ξ') (e m') (e T')) hX) h1)
    · exact ((D1.isTreeOn (n := 2) (.var 0) (.var 1)).endEmb_iff e ![T', β']).1 hTβ
    · have h5 : InProj (e T') (e β') (e y) :=
        ((D1.inProj (n := 3) (.var 0) (.var 1) (.var 2)).endEmb_iff e ![T', β', y]).2 hy'
      obtain ⟨C, hC, hCR, h6⟩ := hw _ (hT.proj_subset _ h5.2.2)
      obtain ⟨C', rfl⟩ : ∃ z, e z = C := ⟨⟨C, hCD C hC hCR⟩, rfl⟩
      refine ⟨C', mem_power.2 (e.subset_iff.1 (Eq.mpr (congrArg (e C' ⊆ ·) hRl) hCR)), ?_⟩
      have hyR : e y ∈ Rl V := (mem_Rl.2 (mem_proj.1 h5.2.2).1)
      have h7 := (hcV_iff hA hCR hyR).2 h6
      exact ((D1.hcV (n := 4) φ (.var 0) (.var 1) (.var 2) (.var 3)).endEmb_iff e
        ![Rl _, A', C', y]).1
        (Eq.mpr (congrArg (fun r => HCV φ r (e A') (e C') (e y)) hRl) h7)
    · exact ((D1.inProj (n := 3) (.var 0) (.var 1) (.var 2)).endEmb_iff e ![T', β', x']).1 hxβ
    · obtain rfl : D' = B' := ((mem_upair).1 hD').elim id id
      exact e.subset_iff.1 (Eq.mpr (congrArg (e D' ⊆ ·) hRl) hB)
  obtain ⟨N, hN, hNR, -, w, hwN, h5⟩ := exists_small_witness (C := InL.set D)
    (e.subset_iff.1 (Eq.mpr (congrArg (e (InL.set D) ⊆ ·) hRl) hD)) (InL.forall_set D)
      d1_smallRel.pos
      (c := ![x', A', Rl _]) (fun i z hz => mem_union.2 (by
        fin_cases i
        · exact .inl (Rl_subset_Vs_omega (hR' (mem_Rl.2 hxR)) z hz)
        · exact .inr (hAR' z hz)
        · exact .inr hz)) h4
  -- the small data in the universe
  have hNR' : IsImR (e N) := by
    obtain ⟨g, hg, hgs⟩ := hNR
    refine ⟨e g, Eq.mp (congrArg (IsFunc (e g) · (e N)) hRl) (e.isFunc_iff.2 hg), fun s hs => ?_⟩
    obtain ⟨s', hs', rfl⟩ := e.mem_map.1 hs
    obtain ⟨y, hy, rfl⟩ := hgs s' hs'
    exact ⟨e y, Eq.mp (congrArg (e y ∈ ·) hRl) (e.mem_iff.2 hy), (e.map_app g y).symm⟩
  have hNt : IsTrans (e N) := e.isTrans_iff.2 hN
  have h6 := (d1_smallRel.{u} (φ := φ)).pos.endEmb e h5
  have h7 : IsLeaf φ (e (Rl _)) (e A') (e (w 0)) (e (w 1)) (e (w 2)) (e (w 3)) (e (w 4)) (e (w 5))
    (e (w 6)) :=
    h6.1.1
  have h8 : InProj (e (w 6)) (e (w 2)) (e x') := h6.1.2
  have h9 : ∀ D', D' ∈ e (w 0) → D' ⊆ e (Rl _) := h6.2.1
  have h10 : WInit (e (Rl _)) (e (w 1)) := h6.2.2
  have hs : ∀ i, (∃ z, z ∈ e (w i)) → IsImR (e (w i)) := fun i hi =>
    hNR'.of_subset (hNt _ (e.mem_iff.2 (hwN i))) hi
  have hwd := h.isWadgeWo hdc
  obtain ⟨⟨h13, D₁, hD₁, h14⟩, h15⟩ :=
    Eq.mp (congrArg (fun r => IsLeaf φ r (e A') (e (w 0)) (e (w 1))
    (e (w 2)) (e (w 3)) (e (w 4)) (e (w 5)) (e (w 6))) hRl) h7
  have hD₂ : D₁ ⊆ Rl V := Eq.mp (congrArg (D₁ ⊆ ·) hRl) (h9 D₁ hD₁)
  obtain ⟨μ, hμ, h12⟩ := (Eq.mp (congrArg (fun r => WInit r (e (w 1))) hRl) h10).exists_eq_lvl
    hwd hθ (hs 1)
  refine ⟨μ, wr D₁, e (w 2), e (w 3), e (w 4), e (w 5), e (w 6), hμ, hwd.wr_mem_theta hθ hD₂,
    hθ.mem_of_isImR h14.1 (hs 2 ⟨_, h14.2.1⟩), h8.2.2, ?_⟩
  rw [← h12]
  exact ⟨⟨h13, D₁, mem_lvE_wrF.2 ⟨hD₂, rfl⟩, h14⟩, h15⟩

end Exists

end DerivedModel
