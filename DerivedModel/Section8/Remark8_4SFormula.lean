module

public import DerivedModel.Basic.SharpClass
public import DerivedModel.Section8.Lemma8_2Basis

/-!
# One formula for truth in `L(C, ℝ)` over the hereditarily countable sets

* `exists_formula_inL_of_sharp`: for each property of models there is a formula over
  `(HC, ∈, C, C^#)` that says that `L(C, ℝ)` has this property of `C` and a real.

A formula `φ` in the language of set theory with the parameters `(C, ℝ)` and `r` has a number `K`
that is the same in all models of ZF. The real that codes `0`, `K` and `r` belongs to `C^#` if and
only if `φ` is true in `L(C, ℝ)` (`IsSharp.mem_iff_rC`). The map that sends `r` to this real is
definable over the hereditarily countable sets by one formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- **Truth in `L(C, ℝ)` and the sharp of `C`.** For each property of models there is a formula over
`(HC, ∈, C, C^#)` that says, in all models of ZF and dependent choice for the reals, that `L(C, ℝ)`
has this property of `C` and a real. -/
theorem exists_formula_inL_of_sharp {Φ : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop} (hΦ : UP Φ) :
    ∃ ψ : (LP 2).BoundedFormula Empty 1, ∀ (A : ZModel.{u}) (C B r : A) (hr : IsHC r), DCon (Rl A) →
      C ⊆ Rl A → IsSharp C B → r ∈ Rl A →
        (HCSat ![C, B] ψ ![⟨r, hr⟩] ↔ relP (InL (opair C (Rl A))) Φ ![C, r]) := by
  have hΨ : UP.{u} fun A (c : Fin 3 → A) => Φ A ![pfst (c 0), c 1] :=
    (UP.subst hΦ (t := ![fun _ c => pfst (c 0), fun _ c => c 1]) fun i => by
      fin_cases i
      · change UT fun A (c : Fin 3 → A) => pfst (c 0); prove_up
      · change UT fun A (c : Fin 3 → A) => c 1; prove_up).congr
        fun A c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  obtain ⟨φ, hφ⟩ := hΨ
  obtain ⟨K, hK⟩ := Sharp.Nb.code.{u} φ
  obtain ⟨ψ, hψ⟩ : HP fun (A : ZModel.{u}) (E : Fin 2 → A) (c : Fin 1 → HC A) =>
      ∃ y : HC A, y.1 = mk ∅ (mk (num K) (c 0).1) ∧ y.1 ∈ E 1 :=
    .ex (.and ((HP.of_d1 (P := fun A c => c (Fin.last 1) = mk ∅ (mk (num K) (c 0)))
      (.eq (.var _) (Sharp.S1T.mk .empty (Sharp.S1T.mk (S1T.num K) (.var _))))).congr
        fun A E c => Iff.rfl) (.pred _ _))
  refine ⟨ψ, fun A C B r hr _ _ hB hrR => ?_⟩
  rw [← hψ]
  have h1 : mk ∅ (mk (num K) r) ∈ Rl A := mk_mem empty_mem_omega (mk_mem (num_mem_omega K) hrR)
  refine Iff.trans ⟨fun ⟨y, h2, h3⟩ => by rwa [h2] at h3, fun h2 => ⟨⟨_, isHC_real h1⟩, rfl, h2⟩⟩
    ((hB.mem_iff_rC (hK ⟨A⟩) hrR).trans ?_)
  let c : Fin 3 → classSub (InL (opair C (Rl A))) :=
    ![⟨_, inL_self _⟩, ⟨r, (inL_right C (Rl A)).mem hrR⟩, ⟨∅, InL.ord _ isOrd_empty⟩]
  have h2 : (![opair C (Rl A), r, ∅] : Fin 3 → A) = fun i => (c i : A) := by
    funext i; fin_cases i <;> rfl
  let d : Fin 2 → classSub (InL (opair C (Rl A))) := ![InL.set C, c 1]
  have h3 : (![C, r] : Fin 2 → A) = fun i => (d i : A) := by funext i; fin_cases i <;> rfl
  rw [h2, rC_iff, ← hφ ⟨_⟩ c, h3, relP_coe]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i
  · refine (InL.emb (opair C (Rl A))).inj ?_
    exact ((InL.emb _).map_pfst _).trans (pfst_opair _ _)
  · rfl

end DerivedModel
