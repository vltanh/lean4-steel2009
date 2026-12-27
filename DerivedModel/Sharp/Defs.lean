module

public import DerivedModel.Section8.Lemma8_3Scale

/-!
# Sharps of the models `L(C, ℝ)`: definitions

Let `C` be a set of reals. The sharp `C^#` is the type of a closed unbounded class of indiscernibles
for `L(C, ℝ)`, in the language of set theory with names for `C` and for the reals, coded as a set of
reals. The definition is made inside a model `V` of ZF. A proper class of indiscernibles is given by
its initial segments: for each limit ordinal `α` there is a function `i` on `α` that lists the first
`α` indiscernibles. By `IsSharp.exists_class` a sharp in the sense of this definition is the type of
such a class.

Departure from the paper: J. R. Steel, *The derived model theorem*, p. 312, has names only for the
reals. The proof of Claim 3 of Lemma 7.4 there uses that every set of reals in `L(C, ℝ)` is
reducible to `C^#` (`IsSharp.exists_pre`), and the terms for these sets contain `C`. So the language
here has a name for `C` too.

The codes of the formulas are hereditarily finite sets, and `hfe k` is the hereditarily finite set
with the number `k`.

* `Sharp.Tr X v n k r`: the formula with the number `k` is true in the level `L_{v(n)}(X)` at `X`,
  the real `r` and the finite sequence `v ↾ n`. Here `v` is an increasing sequence of ordinals of
  the length `n + 1`; its last term gives the level.
* `Sharp.Fv X v n t`: the element of `L_{v(n)}(X)` that the term `t` defines from `X`, a real and
  `v ↾ n`. A term is a real: its first digit is the number of a formula, and its odd half is the
  real parameter.
* `Sharp.IsInd c s B α i`: the ordinals `i(ξ)`, `ξ < α`, are indiscernibles for the levels of
  `L(c, s)`. The levels `L_{i(ξ)}(c, s)` are models of ZF and form an elementary chain, and for
  reals in `s` the set `B` is the type of the finite sequences of the indiscernibles.
* `Sharp.IsGam c s B α i`: in addition, the sequence `i` is continuous, and for each limit `γ ≤ α`
  every element of a level `L_{i(ξ)}(c, s)`, `ξ < γ`, is the value of a term at a real in `s` and
  finitely many of the first `γ` indiscernibles. By the last condition two sequences with the same
  type and the same length are equal (`Sharp.IsGam.eq_of_isGam`), so that the sequences of different
  lengths form one class.
* `IsSharp C B`: the set `B` of reals is `C^#`.

A real `y` in `B` stands for the triple of the numbers `n`, `k` and the real `r` with
`y = mk n (mk k r)`: the formula with the number `k` is true at `X`, `r` and the first `n` terms of
an increasing sequence of indiscernibles. So the set `B` is the join of the sets
`B_n = {z : mk n z ∈ B}`, and `B_n` is the type of the sequences of `n` indiscernibles.

## References

* A. Kanamori, *The Higher Infinite*, Section 9 (sharps, the sets of indiscernibles, remarkable
  characters).
* T. Jech, *Set Theory*, Chapter 18.
* R. M. Solovay, *The independence of DC from AD*, Cabal Seminar 76-77 (1978), 171-183 (the sharp of
  the model `L(ℝ)`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The formula with the number `k` is true in `L_{v(n)}(X)` at `X`, `r` and `v ↾ n`. -/
def Tr (X v n k r : V) : Prop :=
  snoc (snoc (snoc ∅ X) r) (rst v n) ∈ Sat (Lv X (app v n)) (hfe k)

/-- The value of the term `t` at `v`: the element `z` of `L_{v(n)}(X)` such that `X`, the odd half
of `t`, `v ↾ n` and `z` satisfy in `L_{v(n)}(X)` the formula whose number is the first digit of `t`,
if there is only one such element. In the other case the value is `∅`. -/
noncomputable def Fv (X v n t : V) : V :=
  sUnion (sep (Lv X (app v n)) fun z => ∀ y, y ∈ Lv X (app v n) →
    (snoc (snoc (snoc (snoc ∅ X) (odd t)) (rst v n)) y ∈ Sat (Lv X (app v n)) (hfe (tg t)) ↔ y = z))

/-- `v` is an increasing sequence of the length `n` of elements of `α`. -/
def IncS (v n α : V) : Prop :=
  IsFunc v n α ∧ ∀ b, b ∈ n → ∀ a, a ∈ b → app v a ∈ app v b

/-- The ordinals `i(ξ)`, `ξ < α`, are indiscernibles for the levels of `L(c, s)`, and `B` is their
type for the reals in `s`. -/
structure IsInd (c s B α i : V) : Prop where
  lim : IsLim α
  isFn : IsFn i α
  isOrd : ∀ ξ, ξ ∈ α → IsOrd (app i ξ)
  mono : ∀ η, η ∈ α → ∀ ξ, ξ ∈ η → app i ξ ∈ app i η
  isZFs : ∀ ξ, ξ ∈ α → IsZFs (Lv (opair c s) (app i ξ))
  chain : ∀ η, η ∈ α → ∀ ξ, ξ ∈ η → ∀ k, k ∈ Vs (omega : V) →
    ∀ q, q ∈ FinSeq (Lv (opair c s) (app i ξ)) →
      (q ∈ Sat (Lv (opair c s) (app i ξ)) k ↔ q ∈ Sat (Lv (opair c s) (app i η)) k)
  type : ∀ y, y ∈ s → ∀ v, IncS v (succ (tg y)) α →
    (y ∈ B ↔ Tr (opair c s) (cmp i v) (tg y) (tg (odd y)) (odd (odd y)))

/-- The ordinals `i(ξ)`, `ξ < α`, are indiscernibles for the levels of `L(c, s)`, and `B` is their
type for the reals in `s`. The sequence `i` is continuous, and for each limit `γ ≤ α` the reals in
`s` and the first `γ` indiscernibles generate the levels `L_{i(ξ)}(c, s)`, `ξ < γ`. -/
structure IsGam (c s B α i : V) : Prop extends IsInd c s B α i where
  cont : ∀ γ, γ ∈ α → IsLim γ → ∀ δ, δ ∈ app i γ → ∃ ξ, ξ ∈ γ ∧ δ ∈ app i ξ
  gen : ∀ γ, γ ∈ succ α → IsLim γ → ∀ ξ, ξ ∈ γ → ∀ x, x ∈ Lv (opair c s) (app i ξ) →
    ∃ n, n ∈ (omega : V) ∧ ∃ v, IncS v (succ n) γ ∧ ∃ t, t ∈ s ∧ x = Fv (opair c s) (cmp i v) n t

end Sharp

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **The sharp of a set of reals.** The set `B` of reals is `C^#`, the type of a closed unbounded
class of indiscernibles for `L(C, ℝ)`. -/
def IsSharp (C B : V) : Prop :=
  B ⊆ Rl V ∧ ∀ α, IsLim α → ∃ i, Sharp.IsGam C (Rl V) B α i

end DerivedModel
