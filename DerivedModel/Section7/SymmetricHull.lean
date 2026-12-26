module

public import DerivedModel.Section7.SymmetricMatching
public import SetModel.SetTheory.ReflectingExtension

/-!
# Countable hulls of a model and of its set models

A property of the parameters of a model `V` of ZFC that is given by one formula can be checked in a
countable elementary submodel of `V` that contains the parameters (`exists_countable_sub`, `UP.map_iff`).
A set model `N` in the submodel `M` is an elementary submodel of the set model `N` in `V`
(`setSubInc`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-- Every countable set of elements of a model of ZF is contained in a countable elementary submodel. -/
theorem exists_countable_sub [IsZF V] {s : Set V} (hs : s.Countable) :
    ∃ M : L.ElementarySubstructure V, Countable M ∧ s ⊆ M := by
  have hinf : Infinite V := infinite_of_isZF
  obtain ⟨S, hS, hcard⟩ := Language.exists_elementarySubstructure_card_eq L s Cardinal.aleph0.{u} le_rfl
    (by rw [Cardinal.lift_id, Cardinal.lift_id]; exact hs.le_aleph0)
    (by simpa using card_L_le) (by simp)
  refine ⟨S, ?_, hS⟩
  rw [← Cardinal.mk_le_aleph0_iff]
  simpa using hcard.le

/-- The truth of a formula in a set model `N` of the elementary submodel `M` is its truth in the set
model `N` of `V`. -/
theorem realize_setSub_iff (M : L.ElementarySubstructure V) (N : M) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (c : Fin n → setSub N) :
    φ.Realize Empty.elim (fun i => (⟨((c i : M) : V), Sub.coe_mem.2 (c i).2⟩ : setSub (N : V))) ↔
      φ.Realize Empty.elim c := by
  rw [← rIn_iff, ← rIn_iff]
  obtain ⟨ψ, h1, h2⟩ : DP2 (V := M) (W := V) (fun c => RIn (c 0) φ fun i => c (Fin.succ i))
      fun c => RIn (c 0) φ fun i => c (Fin.succ i) := DP2.rIn φ (.var 0) fun i => .var _
  have h3 := h1 (Fin.cons N fun i => (c i : M))
  have h4 := h2 fun j => ((Fin.cons N fun i => (c i : M) : Fin (n + 1) → M) j : V)
  have h5 := M.subtype.map_boundedFormula ψ Empty.elim (Fin.cons N fun i => (c i : M))
  rw [show M.subtype ∘ (Empty.elim : Empty → M) = Empty.elim from funext fun x => x.elim] at h5
  exact h4.trans (h5.trans h3.symm)

/-- The inclusion of the set model `N` of the elementary submodel `M` in the set model `N` of `V`. -/
noncomputable def setSubInc (M : L.ElementarySubstructure V) (N : M) :
    setSub N ↪ₑ[L] setSub (N : V) :=
  elemOf (fun x => ⟨((x : M) : V), Sub.coe_mem.2 x.2⟩) fun _ φ c => realize_setSub_iff M N φ c

@[simp] theorem coe_setSubInc (M : L.ElementarySubstructure V) (N : M) (x : setSub N) :
    ((setSubInc M N x : setSub (N : V)) : V) = ((x : M) : V) := rfl

/-- A set model `N ∈ M` of ZFC in the sense of `V` is a model of ZFC in the sense of `M`. -/
theorem isZFC_setSub (M : L.ElementarySubstructure V) (N : M) (h : IsZFC (setSub (N : V))) :
    IsZFC (setSub N) := by
  have h1 : setSub N ⊨ ZFC := ((setSubInc M N).theory_model_iff ZFC).2 models_ZFC
  infer_instance

end DerivedModel
