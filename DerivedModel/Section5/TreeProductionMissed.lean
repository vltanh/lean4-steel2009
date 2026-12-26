module

public import DerivedModel.Section5.TreeProduction
public import DerivedModel.Section5.TreeProductionBackward
public import DerivedModel.Section5.TreeProductionForward
public import DerivedModel.Section5.TreeProductionTower

/-!
# Tree production with missed names

Proofs of the statements of `lemma5_1` and `theorem5_2` with trees whose nodes are finite parts of a
countable hull in `V_{ρ+1}` and of a descending sequence of conditions that force `φ(ẋ, a)` for a
name `ẋ` in the hull. They use neither the Shoenfield tree of a `Σ¹₂` relation nor the class of the
formula that expresses the property of the trees.

* `lemma5_1_missed`: a real of a generic extension with the property gives a branch through the
  tree. In the universe, the hull of a branch that is generically correct misses no real
  (`not_isStat_missK`), so the branch is over a real with the property
  (`exists_trees_of_clubCorrect`). In the other direction, the trace on `M` of a countable
  elementary submodel that contains the trees is generically correct (`exists_clubCorrect`).
* `theorem5_2_missed`: the countable tower shows that the hulls that miss a real are not stationary
  (`not_isStat_missN`), and one tree serves all posets of `V_ρ`, for all limit ordinals `ρ < δ`
  (`exists_tree_holdsAt_of`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ κ a M σ : V}

/-- **Trees and generically correct hulls, with missed names.** Let `φ(v₀, v₁)` be a `Σ_n` formula,
`M` a transitive set with `H_κ ∪ {κ} ⊆ M`, and `σ : M → V` a `Σ_{n+5}`-elementary embedding with
`a ∈ ran(σ)` that is the identity on the ordinals up to `κ`. There are club many countable `X ⊆ M`
for which `σ''X` is `(φ, a, κ)`-generically correct if and only if there are trees `T` and `U` that
project to `{x : φ(x, a)}` and to its complement in all generic extensions by posets in `H_κ`. -/
theorem lemma5_1_missed {n : ℕ} {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ) (hκ : IsCard κ)
    (hM : IsTrans M) (hκM : κ ∈ M) (hHM : ∀ x, InHk κ x → x ∈ M) (hσ : SigmaElem (n + 5) M σ)
    (ha : ∃ b, b ∈ M ∧ app σ b = a) (hc : ∀ α, IsOrd α → α ⊆ κ → app σ α = α) :
    (∃ F, IsFunc F (FinSeq M) M ∧ ∀ X, X ⊆ M → X ≼ᶜ omega → κ ∈ X → (∃ b, b ∈ X ∧ app σ b = a) →
      (∀ s, s ∈ FinSeq X → app F s ∈ X) → Correct φ a κ (repl X (app σ))) ↔
    ∃ Y Z T U, ProducesTrees (fun ℙ => InHk κ ℙ.P ∧ InHk κ ℙ.R) φ a Y Z T U := by
  have h : HullEmb n κ M σ := ⟨hκ, hM, hκM, hHM, hσ, hc⟩
  obtain ⟨b, hb, hba⟩ := ha
  constructor
  · rintro ⟨F, hF⟩
    by_cases hκω : omega ∈ κ
    · obtain ⟨Y, Z, T, U, hT, hU, h1⟩ := exists_trees_of_clubCorrect h hκω hφ hF hb hba
      exact ⟨Y, Z, T, U, hT, hU, fun ℙ hℙ G x hx => h1 ℙ hℙ.1 hℙ.2 G x hx⟩
    · obtain ⟨Y, Z, T, U, hT⟩ := exists_goodTrees_of_le_omega hκ hκω φ a
      exact ⟨Y, Z, T, U, hT.left, hT.right, fun ℙ hℙ G x hx => hT.generic ℙ hℙ.1 G x hx⟩
  · rintro ⟨Y, Z, T, U, hT, hU, h1⟩
    by_cases hκω : omega ∈ κ
    · exact exists_clubCorrect h hφ hb hba
        (.of_small hκ hκω hT hU fun ℙ hP hR G x hx => h1 ℙ ⟨hP, hR⟩ G x hx)
    · obtain ⟨Y, Z, T, U, hT⟩ := exists_goodTrees_of_le_omega hκ hκω φ a
      exact exists_clubCorrect h hφ hb hba hT

/-- **The tree production lemma, with missed names.** Let `δ` be a Woodin cardinal, and let the
formula `φ` and the parameter `a` satisfy
(1) generic absoluteness: `V[G] ⊨ φ[x, a]` if and only if `V[G][H] ⊨ φ[x, a]`, for all `<δ`-generic
`G`, all `<δ⁺`-generic `H` over `V[G]` and all reals `x` of `V[G]`;
(2) stationary tower correctness: `V[J] ⊨ φ[x, a]` if and only if `M ⊨ φ[x, j(a)]`, for all generic
`J` on `ℚ_{<δ}` with the embedding `j : V → M` and all reals `x` of `V[J]`.

There are trees that project to `{x : φ(x, a)}` and to its complement in all `<δ`-generic
extensions.

One tree searches, for all limit ordinals `ρ < δ` at once, for a countable subset of `V_{ρ+1}` and a
descending sequence of conditions of a poset in `V_ρ` that forces `φ(ẋ, a)`. The hulls are countable
subsets of `V_{ρ+1}`, and their correctness is stated with the forcing relation of the universe, so
the proof does not use an elementary embedding of a transitive set in the universe. -/
theorem theorem5_2_missed (hδ : IsWoodin δ) (hl : IsLim δ) (φ : L.BoundedFormula Empty 2)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (φ.Realize Empty.elim ![x, G.chkEmb a] ↔
          φ.Realize Empty.elim ![H.chkEmb x, H.chkEmb (G.chkEmb a)]))
    (h2 : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        (φ.Realize Empty.elim ![π d, J.chkEmb a] ↔
          φ.Realize Empty.elim ![d, (J.uf (.countable hl)).j a])) :
    ∃ Y Z T U, ProducesTrees (fun ℙ => SizeLt ℙ.P δ) φ a Y Z T U := by
  have hI : ∀ ρ, ρ ∈ sep δ IsLim ↔ ρ ∈ δ ∧ IsLim ρ := fun ρ => by rw [mem_sep]
  have hδ' := hδ.hasStrongEmb
  -- one tree for all `ρ < δ`, for the formula and for its negation
  obtain ⟨T, Y, hY, hT, h3, h4⟩ := exists_tree_holdsAt_of (φ := φ) (c := a) (I := sep δ IsLim)
    (fun ρ hρ => ((hI ρ).1 hρ).2) fun ρ hρ =>
      not_isStat_missN hδ.1 hδ' hl φ h1 h2 ((hI ρ).1 hρ).2 ((hI ρ).1 hρ).1
  obtain ⟨U, Z, hZ, hU, h5, h6⟩ := exists_tree_holdsAt_of (φ := ∼φ) (c := a) (I := sep δ IsLim)
    (fun ρ hρ => ((hI ρ).1 hρ).2) fun ρ hρ =>
      not_isStat_missN hδ.1 hδ' hl (∼φ)
        (fun ℙ hℙ G ℚ hℚ H x hx => by
          rw [holdsAt_not, holdsAt_not]; exact not_congr (h1 ℙ hℙ G ℚ hℚ H x hx))
        (fun J π hπ d hd => by rw [holdsAt_not, holdsAt_not]; exact not_congr (h2 J π hπ d hd))
        ((hI ρ).1 hρ).2 ((hI ρ).1 hρ).1
  refine ⟨Y, Z, T, U, hT, hU, fun ℙ hℙ G x hx => ?_⟩
  -- an isomorphic poset on an ordinal
  obtain ⟨α, hα, h7⟩ := hℙ
  obtain ⟨ℙ', G', e, h8, h9, he⟩ := exists_small_copy h7 G
  have hω : (omega : V) ∈ δ := hδ.1.2.1
  obtain ⟨ρ, hρδ, hρ, h10, -⟩ := hδ.1.exists_succCard (κ := α ∪ omega) (hl.1.union_mem hα hω)
    fun x hx => mem_union.2 (.inr hx)
  have hρl : IsLim ρ := hρ.1.1
  have h11 : α ∈ Vs ρ := by
    refine ord_mem_Vs hρl ?_
    rcases ((hl.1.mem hα).subset_iff ((hl.1.mem hα).union isOrd_omega)).1
      (fun z hz => mem_union.2 (.inl hz)) with h | h
    · exact hρl.1.trans h h10
    · exact h ▸ h10
  have hP : ℙ'.P ∈ Vs ρ := isTrans_mem_Vs hρl h8 h11
  have hR : ℙ'.R ∈ Vs ρ := isTrans_mem_Vs hρl h9 (prod_mem_Vs hρl h11 h11)
  have h12 : ∀ y, y ∈ proj (G.chkEmb T) (G.chkEmb Y) → y ∉ proj (G.chkEmb U) (G.chkEmb Z) :=
      fun y hy hy' => by
    obtain ⟨z, hz, hz'⟩ := (MS.exists_mem_proj_iff G.chkEmb hT hU).1 ⟨y, hy, hy'⟩
    exact holdsAt_not.1 (h5 z hz') (h3 z hz)
  -- the reals of the extension with and without the property are in the projections
  have key : ∀ {S X : V} {ψ : L.BoundedFormula Empty 2},
      (∀ ρ, ρ ∈ sep δ IsLim → ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs ρ → ℙ.R ∈ Vs ρ →
        ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext → HoldsAt ψ x (G.chkEmb a) →
          x ∈ proj (G.chkEmb S) (G.chkEmb X)) → HoldsAt ψ x (G.chkEmb a) →
            x ∈ proj (G.chkEmb S) (G.chkEmb X) := fun {S X ψ} h h' => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he] at h'
    have h13 := h ρ ((hI ρ).2 ⟨hρδ, hρl⟩) ℙ' hP hR G' y
      ((UP.iff_equiv (P := fun _ c => c 0 ∈ Rl _) (by prove_up) e ![y]).1 hx)
      ((UP.iff_equiv (P := fun _ c => HoldsAt ψ (c 0) (c 1)) (by prove_up) e ![y, G'.chkEmb a]).1 h')
    rw [← he, ← he]
    exact (UP.iff_equiv (P := fun _ c => c 0 ∈ proj (c 1) (c 2)) (by prove_up) e
      ![y, G'.chkEmb S, G'.chkEmb X]).2 h13
  change (x ∈ proj _ _ ↔ HoldsAt φ x (G.chkEmb a)) ∧ (x ∈ proj _ _ ↔ ¬ HoldsAt φ x (G.chkEmb a))
  constructor
  · refine ⟨fun h => by_contra fun h' => h12 x h (key h6 (holdsAt_not.2 h')), key h4⟩
  · exact ⟨fun h h' => h12 x (key h4 h') h, fun h => key h6 (holdsAt_not.2 h)⟩

end DerivedModel
