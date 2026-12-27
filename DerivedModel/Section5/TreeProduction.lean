module

public import DerivedModel.Section3.ClosureWoodin
public import DerivedModel.Section5.Defs
public import DerivedModel.Section5.TreeProductionCodes
public import DerivedModel.Section5.TreeProductionReflect
public import DerivedModel.Section5.TreeProductionUltrapower
public import DerivedModel.Section5.TreeProductionUnion

/-!
# The tree production lemma

Lemma 5.1 and Theorem 5.2 of J. R. Steel, *The derived model theorem*.

* `ProducesTrees`: two trees project to `{x : φ(x, a)}` and to its complement in all generic
  extensions by posets with a given property.
* `lemma5_1`: such trees exist for the posets in `H_κ` if and only if club many hulls are
  generically correct.
* `exists_goodTrees_of_lt`, `theorem5_2`: generic absoluteness and stationary tower correctness give
  such trees for the posets of size less than a Woodin cardinal.
* `isUBk_of_genericAbs_of_towerCorrect`: under the hypotheses of Theorem 5.2 the set `{x : φ(x, a)}`
  is universally Baire.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ κ a M σ : V}

/-- The trees `T` on `ω × Y` and `U` on `ω × Z` project, in all generic extensions by posets with
the property `S`, to the set of the reals `x` with `φ(x, a)` and to its complement. -/
def ProducesTrees (S : ForcingNotion V → Prop) (φ : L.BoundedFormula Empty 2) (a Y Z T U : V) :
    Prop := IsTr omega Y T ∧ IsTr omega Z U ∧ ∀ ℙ : ForcingNotion V, S ℙ → ∀ (G : Generic ℙ) (x : G.Ext),
  x ∈ Rl G.Ext →
    (x ∈ projM (G.chkEmb T) omega (G.chkEmb Y) ↔ φ.Realize Empty.elim ![x, G.chkEmb a]) ∧
      (x ∈ projM (G.chkEmb U) omega (G.chkEmb Z) ↔ ¬ φ.Realize Empty.elim ![x, G.chkEmb a])

/-- **Lemma 5.1** (`lem:5.1`). Let `φ(v₀, v₁)` be a `Σ_n` formula, `M` a transitive set with
`H_κ ∪ {κ} ⊆ M`, and `σ : M → V` a `Σ_{n+5}`-elementary embedding with `a ∈ ran(σ)` and critical
point above `κ`. There are club many countable `X ⊆ M` for which `σ''X` is `(φ, a, κ)`-generically
correct if and only if there are trees `T` and `U` that project to `{x : φ(x, a)}` and to its
complement in all generic extensions by posets in `H_κ`.

From (1) to (2), let `A(x, y)` say that `y` codes a transitive set `N` with elements `κ̄` and `ā`,
and that there is a filter `g`, generic over `N` for a poset in `H_κ̄^N`, with `x ∈ N[g]` and
`N[g] ⊨ φ[x, ā]` (`CodA`). This relation is `Σ¹₂`, and it has a Shoenfield tree `S`, which projects
to `A` in all extensions by posets of size less than `κ` (`S1.exists_shoenfieldTree`). The nodes of
the tree `T` are finite parts of `(x, y, r, s)` such that `(x, y, r)` is a node of `S` and `s`
enumerates a set `X ⊆ M` with collapse `N`, closed under the function of (1) (`srC`). A branch gives
a generically correct hull, so `φ(x, a)` holds (`holdsAt_of_branch`). If `φ(x, a)` holds in `V[G]`,
then `M[G] ⊨ φ[x, σ⁻¹(a)]`, and a countable hull in `V[G]` gives a branch (`exists_hullCode`). The
tree `U` comes from `¬φ` in the same way (`exists_searchTrees`).

From (2) to (1), the property of the trees is `Σ_{n+4}`, so there are trees in `M` whose images
under `σ` have it (`exists_codeGood_mem`). Every countable `X ≺ M` that contains `κ`, `σ⁻¹(a)` and
these trees is generically correct (`correct_of_elemSub`).

The definition of generic correctness in the paper asks in addition that `σ''X` is a `Σ_n` elementary
submodel of `V`. This holds for club many `X` (`Correct`). The relation `A(x, y)` in the paper's
proof asks in addition that `N` satisfies the `Σ₅` consequences of ZFC. This is not needed for the
definition of the truth in `N[g]` (`CodA`).

For `κ ≤ ω` the posets in `H_κ` are finite and add no set, and trees with constant branches suffice
(`exists_goodTrees_of_le_omega`). The search tree does not serve there, since `M` need not contain
the reals.

Departures from the paper. The sequence with index `i` in the enumeration of `ω^{<ω}` has its values
below `i`. The paper asks this of its domain, but clause (c) of the definition of `T` needs the
values.

The enumerations of `N` by `y` and of `X` by `s` need not be one to one. The paper asks for
isomorphisms of `(ω, E_y, 0, 1)` with `(N, ∈, κ̄, ā)` and with `(X, ∈, κ, σ⁻¹(a))`. By clause (c),
`s(2k + 2) = F(s ∘ u_k)`, so `s` repeats a value when `F` takes it at two finite sequences of
elements of `X`. By clause (b), `s(0) = s(1)` for `a = κ`. -/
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

/-- **One cardinal.** Let `δ`, `φ` and `a` be as in Theorem 5.2, where `φ` is `Σ_n`, and let `κ < δ`
be an uncountable cardinal. There are trees that project to `{x : φ(x, a)}` and to its complement in
the extensions by posets in `H_κ`.

Let `κ < μ < δ` for a cardinal `μ`. There are a transitive set `M ∈ V_δ` with `H_μ ⊆ M` and a
`Σ_{n+5}`-elementary embedding `σ : M → V` with `a ∈ ran(σ)` that is the identity on `H_μ`
(`exists_sigmaHull`). By the hypotheses (1) and (2) and the countable tower, there are club many
countable `X ⊆ M` for which `σ''X` is generically correct (`exists_clubCorrect_of_tower`), so
Lemma 5.1 gives the trees. -/
theorem exists_goodTrees_of_lt {n : ℕ} {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ)
    (hδ : IsWoodin δ) (hl : IsLim δ)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (HoldsAt φ x (G.chkEmb a) ↔ HoldsAt φ (H.chkEmb x) (H.chkEmb (G.chkEmb a))))
    (h2 : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        (HoldsAt φ (π d) (J.chkEmb a) ↔ HoldsAt φ d ((J.uf (.countable hl)).j a)))
    (hκ : IsCard κ) (hκω : omega ∈ κ) (hκδ : κ ∈ δ) : ∃ Y Z T U, GoodTrees φ a κ Y Z T U := by
  obtain ⟨μ, hμδ, hμ, hκμ, -⟩ := hδ.1.exists_succCard hκδ (hκ.1.1 _ hκω)
  have hμl : IsLim μ := hμ.1.1
  obtain ⟨M, σ, hM, hMδ, hσ, ⟨b, hb, hba⟩, hfix⟩ := exists_sigmaHull hδ.1 hμδ a (n + 5)
  have hH : ∀ x, InHk κ x → x ∈ M := fun x ⟨α, hα, hx⟩ =>
    (hfix x (InHk.mem_Vs hμ ⟨α, hμl.1.trans hα hκμ, hx⟩)).1
  have hκM : κ ∈ M := (hfix κ (ord_mem_Vs hμl hκμ)).1
  have hc : ∀ α, IsOrd α → α ⊆ κ → app σ α = α := fun α hα h =>
    (hfix α (ord_mem_Vs hμl (hα.mem_of_subset_of_mem hμl.1 h hκμ))).2
  obtain ⟨Y, Z, T, U, hT, hU, h3⟩ := (lemma5_1 hφ hκ hM hκM hH hσ ⟨b, hb, hba⟩ hc).1
    (exists_clubCorrect_of_tower hδ.1 hδ.hasStrongEmb hl h1 h2 ⟨hκ, hM, hκM, hH, hσ, hc⟩ hφ hMδ hb hba)
  exact ⟨Y, Z, T, U, .of_small hκ hκω hT hU fun ℙ hP hR G x hx => h3 ℙ ⟨hP, hR⟩ G x hx⟩

/-- **Theorem 5.2** (`thm:5.2`) (the tree production lemma, Woodin). Let `δ` be a Woodin cardinal,
`φ(v₀, v₁)` a formula and `a` a parameter, with
(1) generic absoluteness: `V[G] ⊨ φ[x, a]` if and only if `V[G][H] ⊨ φ[x, a]`, for all `<δ`-generic
`G`, all `<δ⁺`-generic `H` over `V[G]` and all reals `x` of `V[G]`;
(2) stationary tower correctness: `V[J] ⊨ φ[x, a]` if and only if `M ⊨ φ[x, j(a)]`, for all generic
`J` on `ℚ_{<δ}` with the embedding `j : V → M` and all reals `x` of `V[J]`.

There are trees `T` and `U` that project to `{x : φ(x, a)}` and to its complement in all
`<δ`-generic extensions.

For every uncountable cardinal `κ < δ` there are trees `T_κ` and `U_κ` for the posets in `H_κ`, by
Lemma 5.1 (`exists_goodTrees_of_lt`). The trees `T` and `U` are the direct sums `⊕_{κ<δ} T_κ` and
`⊕_{κ<δ} U_κ` (`exists_unionTrees`). A poset of size less than `δ` is isomorphic to a poset in some
`H_κ`. -/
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
  -- a `Σ_n` formula that is equivalent to `φ`
  obtain ⟨n, ψ, hψ, h3⟩ := exists_isSigmaF.{u} φ
  have hψφ : ∀ {A : Type u} [L.Structure A] [IsZF A] {x b : A}, HoldsAt φ x b ↔ HoldsAt ψ x b :=
    fun {A _ _ x b} => h3 ⟨A⟩ ![x, b]
  let I : V := sep δ fun κ => IsCard κ ∧ omega ∈ κ
  have hI : ∀ κ, κ ∈ I ↔ κ ∈ δ ∧ IsCard κ ∧ omega ∈ κ := fun κ => mem_sep
  obtain ⟨Y, Z, T, U, hT, hU, h4⟩ := exists_unionTrees (φ := ψ) (a := a) (I := I) hψ fun κ hκ =>
    exists_goodTrees_of_lt hψ hδ hl
      (fun ℙ hP G ℚ hQ H x hx => hψφ.symm.trans ((h1 ℙ hP G ℚ hQ H x hx).trans hψφ))
      (fun J π hπ d hd => hψφ.symm.trans ((h2 J π hπ d hd).trans hψφ))
      ((hI κ).1 hκ).2.1 ((hI κ).1 hκ).2.2 ((hI κ).1 hκ).1
  refine ⟨Y, Z, T, U, hT, hU, fun ℙ hℙ G x hx => ?_⟩
  -- an isomorphic poset in `H_κ`
  obtain ⟨α, hα, h5⟩ := hℙ
  obtain ⟨ℙ', G', e, h6, -, he⟩ := exists_small_copy h5 G
  have hω : (omega : V) ∈ δ := hδ.1.2.1
  obtain ⟨κ, hκδ, hκ, h7, -⟩ := hδ.1.exists_succCard (κ := α ∪ omega) (hl.1.union_mem hα hω)
    fun x hx => mem_union.2 (.inr hx)
  have hκO := hκ.1.1.1
  have hαO := hl.1.mem hα
  have hακ : α ∈ κ := hαO.mem_of_subset_of_mem hκO (fun z hz => mem_union.2 (.inl hz)) h7
  have h8 : ProjTo ψ (G.chkEmb a) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U) := by
    have h9 := (ProjTo.equiv (φ := ψ) e).2
      (h4 κ ((hI κ).2 ⟨hκδ, hκ.1.isCard, hκ.2.1⟩) ℙ' ⟨α, hακ, leC_of_subset (tc_subset hαO.1 h6)⟩ G')
    rwa [he, he, he, he, he] at h9
  obtain ⟨h10, h11⟩ := h8 x hx
  exact ⟨h10.trans hψφ.symm, h11.trans (not_congr hψφ.symm)⟩

omit [Countable V] in
/-- Trees as in Theorem 5.2 show that `{x : φ(x, a)}` is `δ`-universally Baire: they are absolute
complements for the posets of size less than `δ`, and the universe is a generic extension of
itself. -/
theorem ProducesTrees.isUBk {φ : L.BoundedFormula Empty 2} {Y Z T U : V}
    (h : ProducesTrees (fun ℙ => SizeLt ℙ.P δ) φ a Y Z T U) (h1 : omega ∈ δ) :
    IsUBk δ omega (sep (Rl V) fun x => φ.Realize Empty.elim ![x, a]) := by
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

/-- **The last assertion of Theorem 5.2** (`text:5.2-baire`). If `δ` is a Woodin cardinal, and the
formula `φ` and the parameter `a` satisfy (1) generic absoluteness and (2) stationary tower
correctness, then `{x : φ(x, a)}` is `δ`-universally Baire. -/
theorem isUBk_of_genericAbs_of_towerCorrect (hδ : IsWoodin δ) (hl : IsLim δ)
    (φ : L.BoundedFormula Empty 2)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (φ.Realize Empty.elim ![x, G.chkEmb a] ↔
          φ.Realize Empty.elim ![H.chkEmb x, H.chkEmb (G.chkEmb a)]))
    (h2 : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        (φ.Realize Empty.elim ![π d, J.chkEmb a] ↔
          φ.Realize Empty.elim ![d, (J.uf (.countable hl)).j a])) :
    IsUBk δ omega (sep (Rl V) fun x => φ.Realize Empty.elim ![x, a]) := by
  obtain ⟨Y, Z, T, U, h⟩ := theorem5_2 hδ hl φ h1 h2
  exact h.isUBk hδ.1.2.1

end DerivedModel
