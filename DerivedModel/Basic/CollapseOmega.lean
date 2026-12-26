module

public import SetModel

/-!
# The collapse of a set to `ω`

`colOm κ` is the forcing notion `Col(ω, κ)`: the finite partial functions from `ω` to `κ`, ordered by
reverse inclusion.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The finite partial functions from `ω` to `κ`. -/
noncomputable def omP (κ : V) : V := sep (fins (prod omega κ)) fun p =>
  ∀ m a b, opair m a ∈ p → opair m b ∈ p → a = b

/-- Reverse inclusion on the conditions of `Col(ω, κ)`. -/
noncomputable def omR (κ : V) : V := sep (prod (omP κ) (omP κ)) fun z => psnd z ⊆ pfst z

@[defn] protected theorem DT.omP {f : (Fin n → V) → V} (hf : DT f) : DT fun c => omP (f c) := by
  unfold DerivedModel.omP; prove_def

@[defn] protected theorem DT.omR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => omR (f c) := by
  unfold DerivedModel.omR; prove_def

theorem mem_omP {κ p : V} : p ∈ omP κ ↔ p ∈ fins (prod omega κ) ∧
    ∀ m a b, opair m a ∈ p → opair m b ∈ p → a = b := by rw [omP, mem_sep]

theorem le_omR {κ q p : V} : Le (omP κ) (omR κ) q p ↔ q ∈ omP κ ∧ p ∈ omP κ ∧ p ⊆ q := by
  unfold Le
  refine and_congr_right fun hq => and_congr_right fun hp => ?_
  rw [omR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact and_iff_right ⟨hq, hp⟩

/-- The forcing notion `Col(ω, κ)`. -/
noncomputable def colOm (κ : V) : ForcingNotion V where
  P := omP κ
  R := omR κ
  isPoset := ⟨⟨∅, mem_omP.2 ⟨empty_mem_fins _, fun _ _ _ h => (notMem_empty _ h).elim⟩⟩,
    fun p hp => le_omR.2 ⟨hp, hp, Subset.refl _⟩, fun p q r h h' => by
      obtain ⟨h1, -, h2⟩ := le_omR.1 h
      obtain ⟨-, h3, h4⟩ := le_omR.1 h'
      exact le_omR.2 ⟨h1, h3, fun x hx => h2 x (h4 x hx)⟩⟩

end DerivedModel
