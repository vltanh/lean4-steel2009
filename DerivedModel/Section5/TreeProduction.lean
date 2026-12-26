module

public import DerivedModel.Section5.Defs

/-!
# The tree production lemma

Lemma 5.1 and Theorem 5.2 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ κ a M σ : V}

/-- The trees `T` on `ω × Y` and `U` on `ω × Z` project, in all generic extensions by posets with the
property `S`, to the set of the reals `x` with `φ(x, a)` and to its complement. -/
def ProducesTrees (S : ForcingNotion V → Prop) (φ : L.BoundedFormula Empty 2) (a Y Z T U : V) :
    Prop := IsTr omega Y T ∧ IsTr omega Z U ∧ ∀ ℙ : ForcingNotion V, S ℙ → ∀ (G : Generic ℙ) (x : G.Ext),
  x ∈ Rl G.Ext →
    (x ∈ projM (G.chkEmb T) omega (G.chkEmb Y) ↔ φ.Realize Empty.elim ![x, G.chkEmb a]) ∧
      (x ∈ projM (G.chkEmb U) omega (G.chkEmb Z) ↔ ¬ φ.Realize Empty.elim ![x, G.chkEmb a])

/-- **Lemma 5.1** (`lem:5.1`). Let `φ(v₀, v₁)` be a `Σ_n` formula, `M` a transitive set with `H_κ ∪ {κ} ⊆ M`, and
`σ : M → V` a `Σ_{n+5}`-elementary embedding with `a ∈ ran(σ)` and critical point above `κ`. There
are club many countable `X ⊆ M` for which `σ''X` is `(φ, a, κ)`-generically correct if and only if
there are trees `T` and `U` that project to `{x : φ(x, a)}` and to its complement in all generic
extensions by posets in `H_κ`. -/
theorem lemma5_1 {n : ℕ} {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ) (hκ : IsCard κ)
    (hM : IsTrans M) (hκM : κ ∈ M) (hHM : ∀ x, InHk κ x → x ∈ M) (hσ : SigmaElem (n + 5) M σ)
    (ha : ∃ b, b ∈ M ∧ app σ b = a) (hc : ∀ α, IsOrd α → α ⊆ κ → app σ α = α) :
    (∃ F, IsFunc F (FinSeq M) M ∧ ∀ X, X ⊆ M → X ≼ᶜ omega → κ ∈ X → (∃ b, b ∈ X ∧ app σ b = a) →
      (∀ s, s ∈ FinSeq X → app F s ∈ X) → Correct φ a κ (repl X (app σ))) ↔
    ∃ Y Z T U, ProducesTrees (fun ℙ => InHk κ ℙ.P ∧ InHk κ ℙ.R) φ a Y Z T U := by
  sorry

/-- **Theorem 5.2** (`thm:5.2`) (the tree production lemma, Woodin). Let `δ` be a Woodin cardinal, `φ(v₀, v₁)` a
formula and `a` a parameter, with
(1) generic absoluteness: `V[G] ⊨ φ[x, a]` if and only if `V[G][H] ⊨ φ[x, a]`, for all `<δ`-generic
`G`, all `<δ⁺`-generic `H` over `V[G]` and all reals `x` of `V[G]`;
(2) stationary tower correctness: `V[J] ⊨ φ[x, a]` if and only if `M ⊨ φ[x, j(a)]`, for all generic
`J` on `ℚ_{<δ}` with the embedding `j : V → M` and all reals `x` of `V[J]`.
There are trees `T` and `U` that project to `{x : φ(x, a)}` and to its complement in all `<δ`-generic
extensions. -/
theorem theorem5_2 (hδ : IsWoodin δ) (hl : IsLim δ) (φ : L.BoundedFormula Empty 2)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (φ.Realize Empty.elim ![x, G.chkEmb a] ↔
          φ.Realize Empty.elim ![H.chkEmb x, H.chkEmb (G.chkEmb a)]))
    (h2 : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        (φ.Realize Empty.elim ![π d, J.chkEmb a] ↔
          φ.Realize Empty.elim ![d, (J.uf (.countable hl)).j a])) :
    ∃ Y Z T U, ProducesTrees (fun ℙ => SizeLt ℙ.P δ) φ a Y Z T U := by
  sorry

/-- The last assertion of Theorem 5.2: trees as in the theorem show that `{x : φ(x, a)}` is
`δ`-universally Baire. (`text:5.2-baire`) -/
theorem ProducesTrees.isUBk {φ : L.BoundedFormula Empty 2} {Y Z T U : V}
    (h : ProducesTrees (fun ℙ => SizeLt ℙ.P δ) φ a Y Z T U) (h0 : IsCard δ) (h1 : omega ∈ δ) :
    IsUBk δ omega (sep (Rl V) fun x => φ.Realize Empty.elim ![x, a]) := by
  sorry

end DerivedModel
