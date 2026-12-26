module

public import DerivedModel.Section3.ClosureWoodin
public import DerivedModel.Section5.Defs
public import DerivedModel.Section5.TreeProductionBackward
public import DerivedModel.Section5.TreeProductionCodes
public import DerivedModel.Section5.TreeProductionReflect
public import DerivedModel.Section5.TreeProductionTower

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
extensions by posets in `H_κ`.

From (1) to (2), let `A(x, y)` say that `y` codes a transitive set `N` with elements `κ̄` and `ā`, and that
there is a filter `g`, generic over `N` for a poset in `H_κ̄^N`, with `x ∈ N[g]` and `N[g] ⊨ φ[x, ā]`
(`CodA`). This relation is `Σ¹₂`, and it has a Shoenfield tree `S`, which projects to `A` in all extensions by
posets of size less than `κ` (`S1.exists_shoenfieldTree`). The nodes of the tree `T` are finite parts of
`(x, y, r, s)` such that `(x, y, r)` is a node of `S` and `s` enumerates a set `X ⊆ M` with collapse `N`, closed
under the function of (1) (`srC`). A branch gives a generically correct hull, so `φ(x, a)` holds
(`holdsAt_of_branch`). If `φ(x, a)` holds in `V[G]`, then `M[G] ⊨ φ[x, σ⁻¹(a)]`, and a countable hull in `V[G]`
gives a branch (`exists_hullCode`). The tree `U` comes from `¬φ` in the same way (`exists_searchTrees`).

From (2) to (1), the property of the trees is `Σ_{n+4}`, so there are trees in `M` whose images under `σ`
have it (`exists_codeGood_mem`). Every countable `X ≺ M` that contains `κ`, `σ⁻¹(a)` and these trees is
generically correct (`correct_of_elemSub`).

Departures from the paper. The sequence with index `i` in the enumeration of `ω^{<ω}` has its values below
`i`. The paper asks this of its domain, but clause (c) of the definition of `T` needs the values. For
`κ ≤ ω`, where there is no Shoenfield tree on `κ`, the posets in `H_κ` are finite, a finite poset adds no
set, and trees with constant branches suffice (`exists_goodTrees_of_le_omega`). -/
theorem lemma5_1 {n : ℕ} {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ) (hκ : IsCard κ)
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
    · obtain ⟨Y, Z, T, U, hT, hU, h1⟩ := exists_searchTrees h hκω hφ hF hb hba
      exact ⟨Y, Z, T, U, hT, hU, fun ℙ hℙ G x hx => h1 ℙ hℙ.1 hℙ.2 G x hx⟩
    · obtain ⟨Y, Z, T, U, hT⟩ := exists_goodTrees_of_le_omega hκ hκω φ a
      exact ⟨Y, Z, T, U, hT.left, hT.right, fun ℙ hℙ G x hx => hT.generic ℙ hℙ.1 G x hx⟩
  · rintro ⟨Y, Z, T, U, hT, hU, h1⟩
    by_cases hκω : omega ∈ κ
    · exact exists_clubCorrect_of_trees h hφ hb hba
        (.of_small hκ hκω hT hU fun ℙ hP hR G x hx => h1 ℙ ⟨hP, hR⟩ G x hx)
    · obtain ⟨Y, Z, T, U, hT⟩ := exists_goodTrees_of_le_omega hκ hκω φ a
      exact exists_clubCorrect_of_trees h hφ hb hba hT

/-- **Theorem 5.2** (`thm:5.2`) (the tree production lemma, Woodin). Let `δ` be a Woodin cardinal, `φ(v₀, v₁)` a
formula and `a` a parameter, with
(1) generic absoluteness: `V[G] ⊨ φ[x, a]` if and only if `V[G][H] ⊨ φ[x, a]`, for all `<δ`-generic
`G`, all `<δ⁺`-generic `H` over `V[G]` and all reals `x` of `V[G]`;
(2) stationary tower correctness: `V[J] ⊨ φ[x, a]` if and only if `M ⊨ φ[x, j(a)]`, for all generic
`J` on `ℚ_{<δ}` with the embedding `j : V → M` and all reals `x` of `V[J]`.
There are trees `T` and `U` that project to `{x : φ(x, a)}` and to its complement in all `<δ`-generic
extensions.

The trees search for a countable hull and a generic filter over its collapse, one tree for all
`ρ < δ` at once (`exists_tree_holdsAt_of`), and the countable tower shows that club many hulls are
generically correct (`not_isStat_missN`). Departure from the paper: the hulls are countable subsets of
`V_{ρ+1}`, and their correctness is stated with the forcing relation of `V` for `φ(ẋ, a)`. The paper
takes hulls of a transitive set `M` with a `Σ_{n+5}`-elementary `σ : M → V`, states the correctness
with the truth of `φ` in `N[g]`, and refers to Lemma 5.1 for the trees. -/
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
    obtain ⟨z, hz, hz'⟩ := (G.chkEmb.disjoint_proj hT hU).1 ⟨y, hy, hy'⟩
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

/-- The last assertion of Theorem 5.2: trees as in the theorem show that `{x : φ(x, a)}` is
`δ`-universally Baire. (`text:5.2-baire`) -/
theorem ProducesTrees.isUBk {φ : L.BoundedFormula Empty 2} {Y Z T U : V}
    (h : ProducesTrees (fun ℙ => SizeLt ℙ.P δ) φ a Y Z T U) (h0 : IsCard δ) (h1 : omega ∈ δ) :
    IsUBk δ omega (sep (Rl V) fun x => φ.Realize Empty.elim ![x, a]) := by
  have _ := h0
  have _ := ‹Countable V›
  refine ⟨Y, T, ⟨Z, U, h.1, h.2.1, fun ℙ hℙ G => SetModel.ext fun x => ?_⟩, SetModel.ext fun x => ?_⟩
  · rw [G.chkEmb.map_omega, mem_sdiff]
    constructor
    · intro hx
      have hR : x ∈ Rl G.Ext := mem_Rl.2 (mem_projM.1 hx).1
      exact ⟨hR, fun hx' => ((h.2.2 ℙ hℙ G x hR).2.1 hx') ((h.2.2 ℙ hℙ G x hR).1.1 hx)⟩
    · rintro ⟨hR, hx⟩
      exact (h.2.2 ℙ hℙ G x hR).1.2 (by_contra fun h' => hx ((h.2.2 ℙ hℙ G x hR).2.2 h'))
  -- the universe is an extension of itself by the poset with one condition
  · obtain ⟨ℙ, G, e, hP, he⟩ := exists_trivial_generic (V := V)
    have hℙ : SizeLt ℙ.P δ := ⟨omega, h1, by
      rw [hP]
      exact leC_of (F := fun _ => ∅) (fun _ _ => empty_mem_omega) fun a b ha hb _ => by
        rw [mem_upair, or_self] at ha hb; rw [ha, hb]⟩
    have h3 : x ∈ Rl V ↔ G.chkEmb x ∈ Rl G.Ext := by
      rw [mem_Rl, mem_Rl, G.chkEmb.isReal_iff]
    have h4 : x ∈ projM T omega Y ↔ G.chkEmb x ∈ projM (G.chkEmb T) omega (G.chkEmb Y) := by
      have h5 := UP.iff_equiv (P := fun _ c => c 0 ∈ projM (c 1) omega (c 2))
        (by unfold projM; prove_up) e ![G.chkEmb x, G.chkEmb T, G.chkEmb Y]
      change e (G.chkEmb x) ∈ projM (e (G.chkEmb T)) omega (e (G.chkEmb Y)) ↔ _ at h5
      rwa [he, he, he] at h5
    have h6 : HoldsAt φ x a ↔ HoldsAt φ (G.chkEmb x) (G.chkEmb a) := by
      have h5 := UP.iff_equiv (P := fun _ c => HoldsAt φ (c 0) (c 1)) (by prove_up) e
        ![G.chkEmb x, G.chkEmb a]
      change HoldsAt φ (e (G.chkEmb x)) (e (G.chkEmb a)) ↔ _ at h5
      rwa [he, he] at h5
    change x ∈ sep (Rl V) (fun x => HoldsAt φ x a) ↔ _
    rw [mem_sep, h4, h6, h3]
    constructor
    · rintro ⟨hx, h7⟩
      exact (h.2.2 ℙ hℙ G _ hx).1.2 h7
    · intro hx
      have hR : G.chkEmb x ∈ Rl G.Ext := mem_Rl.2 (mem_projM.1 hx).1
      exact ⟨hR, (h.2.2 ℙ hℙ G _ hR).1.1 hx⟩

end DerivedModel
