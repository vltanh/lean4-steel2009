module

public import DerivedModel.Section8.Defs
public import DerivedModel.Section8.Remark8_4Definable
public import DerivedModel.Section8.Remark8_4Regular
public import DerivedModel.Section8.Remark8_4Singular
public import DerivedModel.Section8.Theorem8_1Setting

/-!
# Reflection of `Σ₁` statements about the sets of reals

Remark 8.4 of J. R. Steel, *The derived model theorem*, a result of Woodin that the paper quotes, and its
consequence for ordinal definability.

* `rfl8_of_forall_bounded`, `rfl8_of_forall_isSuslin`: the reflection theorem for a model of `V = L(P(ℝ))` in which
  every function from the reals to `Θ` is bounded, and for a model in which all sets of reals are Suslin.
* `remark8_4`, `remark8_4_od`: the statements of the paper. If all sets of reals are Suslin and `Θ` is singular, they
  rest on `rfl8_of_singular`, which is stated with `sorry`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 1 and Lemmas 12 and 13.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- If every set is in `L(X)`, then truth in `L(X)` is truth in the universe. -/
theorem realize_classTop {X : W} (hL : ∀ x : W, InL X x) {φ : L.BoundedFormula Empty 2} {a p : W}
    (h : φ.Realize Empty.elim ![a, p]) :
    φ.Realize Empty.elim (![⟨a, hL a⟩, ⟨p, hL p⟩] : Fin 2 → classSub (InL X)) := by
  refine (StrongHomClass.realize_boundedFormula (classTop hL) φ).1 ?_
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- Reflection in a model of `V = L(P(ℝ))` in which every function from the reals to `Θ` is bounded. -/
theorem rfl8_of_forall_bounded (hW : ADPlus W) (hL : ∀ x : W, InL (power (Rl W)) x) {θ A : W}
    (hθ : IsTheta θ) (hb : ∀ f, IsFunc f (Rl W) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl W → app f x ∈ β)
    (hA : A ⊆ Rl W) {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ)
    (h : φ.Realize Empty.elim ![A, power (Rl W)]) : Rfl8 θ A φ :=
  sigma1_reflection_of_bounded (hW.ad.isWadgeWo hW.dc) hθ hb hA hφ
    ⟨⟨A, hL A⟩, ⟨_, hL _⟩, rfl, rfl, realize_classTop hL h⟩

/-- Reflection in a model of `AD⁺` in which every set of reals is Suslin. The statement is reflected in
`L(P(ℝ))`, where `AD⁺` holds as well. -/
theorem rfl8_of_forall_isSuslin (hW : ADPlus W) (hS : ∀ E, E ⊆ Rl W → IsSuslin E) {θ : W}
    (hθ : IsTheta θ) {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ)
    {a : classSub (InL (power (Rl W)))} (ha : (a : W) ⊆ Rl W)
    (h : φ.Realize Empty.elim ![a, InL.base (power (Rl W))]) : Rfl8 θ (a : W) φ := by
  obtain ⟨t, ht, rfl⟩ := InL.exists_theta hθ
  have hR := InL.map_Rl_power (V := W)
  have hp : InL.base (power (Rl W)) = power (Rl _) :=
    (InL.emb (power (Rl W))).inj (InL.map_power_Rl (V := W)).symm
  have hL : ∀ x : classSub (InL (power (Rl W))), InL (power (Rl _)) x := hp ▸ InL.forall_base (power (Rl W))
  have hV := adPlus_inner hW hS
  have hsub : ∀ {B : classSub (InL (power (Rl W)))}, B ⊆ Rl _ ↔ (B : W) ⊆ Rl W := fun {B} => by
    have h1 := (InL.emb (power (Rl W))).subset_iff (x := B) (y := Rl _)
    rw [hR] at h1
    exact h1.symm
  have hS' : ∀ E : classSub (InL (power (Rl W))), E ⊆ Rl _ → IsSuslin E := fun E hE =>
    isSuslin_inner hW.ad (hS _ (hsub.1 hE))
  rw [hp] at h
  refine Rfl8.of_inner (A := a) ?_
  by_cases hb : ∀ f, IsFunc f (Rl (classSub (InL (power (Rl W))))) t →
      ∃ β, β ∈ t ∧ ∀ x, x ∈ Rl (classSub (InL (power (Rl W)))) → app f x ∈ β
  · exact rfl8_of_forall_bounded hV hL ht hb (hsub.2 ha) hφ h
  · push Not at hb
    obtain ⟨f, hf, hfu⟩ := hb
    exact rfl8_of_singular hV hL hS' ht hf hfu (hsub.2 ha) hφ h

/-- **Remark 8.4** (`rem:8.4`) (Woodin). Under `AD⁺`, let `A` be a set of reals and let `φ(v₀, v₁)` be a `Σ₁`
formula that holds at `A` and `P(ℝ)` in `L(P(ℝ))`. Then it holds at `A` and `P_β(ℝ)`, the set of the sets
of reals of Wadge rank less than `β`, in `L_α(P_β(ℝ))` for some `α, β < Θ`. The set `P_β(ℝ)` is given
as a set `P` of sets of reals that is closed under Wadge reducibility and is not all of `P(ℝ)`. By
`exists_wr_of_wadgeClosed` these are exactly the sets `P_β(ℝ)` with `β < Θ`.

If some set of reals is not Suslin, then every function from the reals to `Θ` is bounded
(`ADPlus.bounded_of_not_isSuslin`), and the statement is reflected by the collapse of a hull of a level of
`L(P(ℝ))` (`sigma1_reflection_of_bounded`). If all sets of reals are Suslin, then `L(P(ℝ))` satisfies `AD⁺`, and
the same argument applies in it unless some function from the reals to `Θ` is unbounded, that is, unless `Θ` is
singular. The proof in this last case, all sets of reals Suslin and `Θ` singular, rests on `rfl8_of_singular`, which
is stated with `sorry`.

The source is J. Steel and N. Trang, *AD⁺, derived models, and Σ₁-reflection*. Their Lemma 12 has a real as the
parameter, where the statement here has a set `A` of reals and `P(ℝ)`, and it asserts only that there is a
transitive model. If `A` is not Suslin, the statement is not contained in their Theorem 1, which is about
parameters in the model of the Suslin and co-Suslin sets. It follows from the proofs of their Lemmas 12 and 13. -/
theorem remark8_4 (hW : ADPlus W) {θ A : W} (hθ : IsTheta θ) (hA : A ⊆ Rl W)
    {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ)
    (h : ∃ a p : classSub (InL (power (Rl W))), (a : W) = A ∧ (p : W) = power (Rl W) ∧
      φ.Realize Empty.elim ![a, p]) :
    ∃ α P, α ∈ θ ∧ P ⊆ power (Rl W) ∧ P ≠ power (Rl W) ∧
      (∀ B C, C ∈ P → B ⊆ Rl W → WLe B C → B ∈ P) ∧ A ∈ P ∧ RIn (Lv P α) φ ![A, P] := by
  by_cases hS : ∀ E, E ⊆ Rl W → IsSuslin E
  · obtain ⟨a, p, rfl, hp, h⟩ := h
    obtain rfl : p = InL.base (power (Rl W)) := Subtype.ext hp
    exact rfl8_of_forall_isSuslin hW hS hθ hφ hA h
  · push Not at hS
    obtain ⟨E, hE, hn⟩ := hS
    exact sigma1_reflection_of_bounded (hW.ad.isWadgeWo hW.dc) hθ
      (fun f hf => hW.bounded_of_not_isSuslin hE hn hθ hf) hA hφ h

/-- The consequence of Remark 8.4: under `AD⁺` and `V = L(P(ℝ))`, a set `A` of reals is ordinal
definable if and only if it is ordinal definable in `L(B, ℝ)` for some set `B` of reals. (`rem:8.4-od`)

The paper does not mention the condition `V = L(P(ℝ))`: Remark 8.4 is about the definability in
`L(P(ℝ))`, and a larger model may define more sets of reals.

A definition of `A` from ordinals in a level of `L(P(ℝ))` is a `Σ₁` statement about `A` and `P(ℝ)`. By Remark 8.4,
`A` is defined from ordinals in some `L_α(P_β(ℝ))`. This level belongs to `L(B, ℝ)` for some set `B` of reals, and
`P_β(ℝ)` is ordinal definable there (`exists_odIn_of_lvDef`).

If all sets of reals are Suslin and `Θ` is singular, Remark 8.4 rests on `rfl8_of_singular`, which is stated with
`sorry`, and so does this consequence. -/
theorem remark8_4_od (hW : ADPlus W) (hL : ∀ x : W, InL (power (Rl W)) x) {A : W}
    (hA : A ⊆ Rl W) : IsOD ∅ A ↔ ∃ B, B ⊆ Rl W ∧ ODIn B ∅ A := by
  refine ⟨fun h => ?_, fun ⟨B, hB, h⟩ => h.isOD hW.ad hW.dc hB⟩
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  obtain ⟨φ, hφ, h1, h2, -⟩ := s1_exists_lvDef.{u}.exists_rIn
  have h3 : φ.Realize Empty.elim ![A, power (Rl W)] := (h1 ⟨W⟩ _).1 (exists_lvDef_power hL h)
  obtain ⟨α, P, -, hP, hPn, hWP, hAP, h4⟩ := remark8_4 hW hθ hA hφ
    ⟨⟨A, hL A⟩, ⟨_, hL _⟩, rfl, rfl, realize_classTop hL h3⟩
  have hPL := self_mem_Lv P α
  obtain ⟨β, α', ξ, m, h5⟩ := h2 ⟨W⟩ (Lv P α) ![A, P] (isTrans_Lv P α)
    (fun i => by fin_cases i <;> [exact isTrans_Lv P α P hPL A hAP; exact hPL]) h4
  exact exists_odIn_of_lvDef hW.ad hW.dc hP hPn hWP hAP h5

end DerivedModel
