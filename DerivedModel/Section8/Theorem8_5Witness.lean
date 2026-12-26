module

public import DerivedModel.Section8.Theorem8_5Game

/-!
# Witnesses and amalgamations

Facts on the game of `Theorem8_5Game` that the claims in the proof of Theorem 8.5 share.

* `mem_stA_iff_no_wtn`: a real is in `A*` if and only if it has no witness. `exists_leftmost_wtn`.
* `Tle.refl`, `Lle.trans_tle`, `Tle.trans_lle`: the orders of witnesses.
* `zpS x f`: the sequence of the pairs `(x_i, f_i)`.
* `wtn_mix_cases`: a witness for an amalgamation is a witness for the default code, or it comes from a witness
  for the embedded code that is smaller at the exit.
* `gle_mix`: over a finite code the embedded code is below the amalgamation in the relations `Gle φ m`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A φ Θ l S κ N N' X Y P P' Q R b d e x y f h i j k m p q r ρ σ τ : V}

theorem fsq_mem (hP : IsFunc P omega (prod omega κ)) : fsq P ∈ Rl V := mem_Rl.2 (isFunc_fsq hP)

/-- The sequence of the pairs `(x_i, f_i)`. -/
noncomputable def zpS (x f : V) : V := lam omega fun i => opair (app x i) (app f i)

@[defn] protected theorem DT.zpS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => zpS (f c) (g c) := by unfold DerivedModel.zpS; prove_def

theorem isFunc_zpS (hx : x ∈ Rl V) (hf : IsFunc f omega κ) : IsFunc (zpS x f) omega (prod omega κ) := by
  sorry

theorem fsq_zpS (hx : x ∈ Rl V) (hf : IsFunc f omega κ) : fsq (zpS x f) = x := by
  sorry

theorem snq_zpS (hx : x ∈ Rl V) (hf : IsFunc f omega κ) : snq (zpS x f) = f := by
  sorry

theorem zpS_fsq_snq (hP : IsFunc P omega (prod omega κ)) : zpS (fsq P) (snq P) = P := by
  sorry

/-! ### The orders -/

theorem Ple.trans (hκ : IsOrd κ) (h : Ple κ p q) (h' : Ple κ q r) : Ple κ p r := by
  sorry

theorem Ple.antisymm (hκ : IsOrd κ) (h : Ple κ p q) (h' : Ple κ q p) : p = q := by
  sorry

theorem Tle.refl : Tle κ N P P := fun _ _ _ _ => .inl rfl

theorem Lle.tle (h : Lle κ P Q) : Tle κ N P Q := fun i hi _ => h i hi

theorem Lle.trans_tle (hκ : IsOrd κ) (hN : N ∈ (omega : V)) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (hR : IsFunc R omega (prod omega κ)) (h : Lle κ P Q)
    (h' : Tle κ N Q R) : Tle κ N P R := by
  sorry

theorem Tle.trans_lle (hκ : IsOrd κ) (hN : N ∈ (omega : V)) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (hR : IsFunc R omega (prod omega κ)) (h : Tle κ N P Q)
    (h' : Lle κ Q R) : Tle κ N P R := by
  sorry

/-! ### Witnesses -/

theorem GmHyp.mem_stA_iff (H : GmHyp A φ Θ l S κ) (hσ : σ ∈ Rl V) : σ ∈ stA A ↔ ¬ ∃ P, Wtn S κ σ P := by
  sorry

/-- **The leftmost witness.** -/
theorem exists_leftmost_wtn (hκ : IsOrd κ) (hS : IsTreeOn S κ) (hσ : σ ∈ Rl V) (h : ∃ P, Wtn S κ σ P) :
    ∃ P, Wtn S κ σ P ∧ ∀ Q, Wtn S κ σ Q → Lle κ P Q := by
  sorry

section Mix

variable (hN : N ∈ (omega : V)) (hN' : N' ∈ (omega : V)) (hNN : N ⊆ N') (hh : IsSh N' h)
  (hd : d ∈ Rl V) (hb : b ∈ Rl V) (hdb : ∀ i, i ∈ N → app d i = app b i)
include hN hN' hNN hh hd hb hdb

/-- **Witnesses for amalgamations.** A witness `Q` for the amalgamation is a witness for the default code
`d`, or it comes from a witness `P` for the embedded code `b`. Then `P` and `Q` agree up to the exit `e` from
the domain, and the first component of `P` is smaller at `e`. -/
theorem wtn_mix_cases (hQ : Wtn S κ (mix N h d b) Q) : Wtn S κ d Q ∨
    ∃ P e, Wtn S κ b P ∧ IsEx N (fsq P) e ∧ fsq Q = embR N h (fsq P) ∧ rst P e = rst Q e ∧
      snq P = snq Q ∧ app (fsq P) e ∈ app (fsq Q) e := by
  sorry

/-- A witness for the embedded code gives a witness for the amalgamation. -/
theorem wtn_mix_of_wtn (hP : Wtn S κ b P) : ∃ Q, Wtn S κ (mix N h d b) Q := by
  sorry

/-- The amalgamation is above the embedded code in the relations for the elements of the domain. -/
theorem gle_mix (hφ : IsSemiscale φ A) (hm : m ∈ (omega : V)) (hmN : InDm N m)
    (hmix : mix N h d b ∈ stA A) : Gle φ m b (mix N h d b) := by
  sorry

end Mix

end DerivedModel
