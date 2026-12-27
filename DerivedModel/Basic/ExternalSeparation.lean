module

public import SetModel

/-!
# Subsets given by external properties

For a set `a` of a model `V` of ZF and a property `P` of the elements of `V` that need not be
definable, `extSep a P` is the set `{x ∈ a : P x}` if this set belongs to `V`, and `a` otherwise.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- The set `{x ∈ a : P x}`, if it belongs to the model. -/
noncomputable def extSep (a : V) (P : V → Prop) : V :=
  if h : ∃ b : V, ∀ x, x ∈ b ↔ x ∈ a ∧ P x then h.choose else a

omit [IsZF V] in
theorem mem_extSep {a x : V} {P : V → Prop} (h : ∃ b : V, ∀ x, x ∈ b ↔ x ∈ a ∧ P x) :
    x ∈ extSep a P ↔ x ∈ a ∧ P x := by
  rw [extSep, dite_eq_left h]; exact h.choose_spec x

omit [IsZF V] in
theorem extSep_subset (a : V) (P : V → Prop) : extSep a P ⊆ a := by
  by_cases h : ∃ b : V, ∀ x, x ∈ b ↔ x ∈ a ∧ P x
  · exact fun x hx => ((mem_extSep h).1 hx).1
  · rw [extSep, dite_eq_right h]; exact fun x hx => hx

end DerivedModel
