module

public import DerivedModel.Section3.Defs

/-!
# Regularity properties of universally Baire sets

The remark after Definition 2.16 of J. R. Steel, *The derived model theorem* (p. 286): each
`(2^ℵ₀)⁺`-universally Baire set of reals is Lebesgue measurable and has the property of Baire. The
reals are the elements of `ω^ω`.

## Measure and category

The measure on `ω^ω` is the product measure `ν` in which each coordinate has the value `n` with
probability `2^{-(n+1)}`. The basic open set of the reals that extend `s` has the measure `2^{-w(s)}`,
where `w(s) = ∑_{i < dom s} (s(i) + 1)`. The definitions avoid real numbers: the sums that occur
are sums of the numbers `2^{-w(s)}`, and `2^m` is the cardinality of the power set of `m`.

* `wgt x n = ∑_{i < n} (x(i) + 1)`.
* `MassLe S k`: `∑_{s ∈ S} 2^{-w(s)} ≤ 2^{-k}` for a set `S` of finite sequences. This is stated as
  `(∑_{s ∈ S, w(s) ≤ m} 2^{m - w(s)}) · 2^k ≤ 2^m` for all `m`, by an injection.
* `IsNullR N`: the outer measure of `N` is `0`.
* `IsBorelR B`: `B` is a Borel set of reals. `IsLebMeas A`: the set `A` is measurable for the
  completion of `ν`, that is, `A` differs from a Borel set by a null set.
* The property of Baire is `HasBP (Rl V) (opR V)` of the library, for the topology `opR V` of `ω^ω`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The sum `∑_{i < n} (x(i) + 1)`. The reals that extend `x ↾ n` form a set of measure
`2^{-wgt x n}`. -/
noncomputable def wgt (x n : V) : V := natRec ∅ (fun i r => succ (addN r (app x i))) n

@[defn] protected theorem _root_.SetModel.DT.wgt {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => wgt (f c) (g c) := by
  unfold DerivedModel.wgt; prove_def

/-- The pairs `(s, t)` with `s ∈ S`, `w(s) ≤ m` and `t ⊆ m \ w(s)`. Their number is
`∑_{s ∈ S, w(s) ≤ m} 2^{m - w(s)}`. -/
noncomputable def massP (S m : V) : V := sep (prod S (power m)) fun p =>
  wgt (pfst p) (dom (pfst p)) ⊆ m ∧ psnd p ⊆ m \ wgt (pfst p) (dom (pfst p))

theorem opair_mem_massP {S m s t : V} : opair s t ∈ massP S m ↔
    s ∈ S ∧ wgt s (dom s) ⊆ m ∧ t ⊆ m \ wgt s (dom s) := by
  rw [massP, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, mem_power]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun x hx => (mem_sdiff.1 (h.2.2 x hx)).1⟩, h.2⟩⟩

/-- For the set `S` of finite sequences, `∑_{s ∈ S} 2^{-w(s)} ≤ 2^{-k}`. -/
def MassLe (S k : V) : Prop := ∀ m, m ∈ (omega : V) → prod (massP S m) (power k) ≼ᶜ power m

/-- The set `N` of reals has the measure `0`: for each `k` it is covered by basic open sets with a sum
of measures that is at most `2^{-k}`. -/
def IsNullR (N : V) : Prop := ∀ k, k ∈ (omega : V) → ∃ S, S ⊆ FinSeq omega ∧ MassLe S k ∧
  ∀ x, x ∈ N → ∃ n, n ∈ (omega : V) ∧ rst x n ∈ S

/-- The set `B` of reals is Borel: it belongs to every set of sets of reals that contains the open sets
and is closed under complements and countable unions. -/
def IsBorelR (B : V) : Prop := ∀ C : V, (∀ O, IsOpenR O → O ∈ C) → (∀ D, D ∈ C → Rl V \ D ∈ C) →
  (∀ F, IsFunc F omega C → bigU omega (app F) ∈ C) → B ∈ C

/-- The set `A` of reals is Lebesgue measurable, for the product measure on `ω^ω`: it differs from a
Borel set by a set of measure `0`. -/
def IsLebMeas (A : V) : Prop := ∃ B, IsBorelR B ∧ IsNullR ((A \ B) ∪ (B \ A))

end Defs

/-- Every `(2^ℵ₀)⁺`-universally Baire set of reals is Lebesgue measurable and has the property of
Baire. Here `c` is the cardinal `2^ℵ₀` and `κ = c⁺`. (`text:regularity`) -/
theorem regularity_of_isUBk {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {c κ A : V}
    (hc : IsCard c) (h1 : power omega ≼ᶜ c) (h2 : c ≼ᶜ power omega) (hκ : IsPlus c κ)
    (hA : IsUBk κ omega A) : IsLebMeas A ∧ HasBP (Rl V) (opR V) A := by
  sorry

end DerivedModel
