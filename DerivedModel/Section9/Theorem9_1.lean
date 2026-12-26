module

public import DerivedModel.Section8.Measures
public import DerivedModel.Section9.Defs
public import DerivedModel.Section9.Theorem9_1Game
public import DerivedModel.Section9.Theorem9_2Game

/-!
# `AD_ℝ` and Suslin sets

Theorems 9.1 and 9.2 of J. R. Steel, *The derived model theorem*, results of Martin and Woodin that
the paper quotes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The sequence of reals with the digits of the real `z`. -/
noncomputable def unRds (z : W) : W := lam omega fun m => lam omega fun i => app z (pr m i)

theorem unRds_rds {x : W} (hx : IsFunc x omega (Rl W)) : unRds (rds x) = x :=
  (isFn_lam _).ext hx.isFn fun m hm => by
    rw [app_lam hm]
    refine (isFn_lam _).ext (mem_Rl.1 (hx.app_mem hm)).isFn fun i hi => ?_
    rw [app_lam hi, rds, app_lam (pr_mem hm hi), prl_pr hm hi, prr_pr hm hi]

/-- **Theorem 9.1** (`thm:9.1`) (Martin, Woodin). Assume `AD`. If every set of reals is Suslin, then
`AD_ℝ` holds.

The paper quotes this result. The proof is a variant of the one in P. Larson, *Extensions of the
Axiom of Determinacy*, Theorem 13.1, with the normal fine measure of Theorem 13.15 there and with a
rank argument in place of Lemma 13.17.

* The hypothesis gives uniformization and dependent choice for the reals (Larson, Theorem 6.24 and
  Remark 6.25). The digits of the reals of a run are read as one real, so the payoff set and its
  complement are Suslin and co-Suslin sets of reals. By Theorem 8.5 they are the projections of
  homogeneous trees `T'` and `T` on `ω × κ'` and `ω × κ` with `κ, κ' < Θ`.
* The conditions are the nonempty sets of positions of one length that are ordinal definable from
  the trees and their systems of measures. Their number is less than `Θ` (`AD.enN_cdn_mem`). For an
  ordinal `l < Θ` above this number there is a normal fine measure on the countable subsets of `l`
  (`Lg`), which comes from the leftmost branches of a tree for a set of reals that has no tree on a
  smaller ordinal.
* A countable set `X` of indices of conditions gives ranks of the positions for each player. For
  almost all `X` one player has a rank at the empty position, because otherwise the two trees have
  branches over the same real (`exists_common_branch`).
* This player keeps the rank decreasing for almost all `X` and almost all sequences of ordinals,
  with respect to the measures of the system (`PlHyp.opponent`, `PlHyp.exists_move`), and chooses
  the moves by uniformization. In a run that this player loses, the countable completeness of the
  tower of measures gives a descending sequence of ordinals (`PlHyp.exists_wins`).

In Section 13.3 Larson plays auxiliary games, one closed and one open, in models with countably many
reals, and takes an ultraproduct of such models and a generic filter for a partial order from `HOD`.
Here the ranks take the place of the auxiliary games, and countable sets of conditions that of the
models and the generic filters.

Larson also obtains the homogeneous trees without Theorem 8.5: under `AD` and uniformization every
tree on `ω × κ` with `κ < Θ` is weakly homogeneous (Remark 13.8, Lemma 13.9), and so every set of
reals is the projection of a homogeneous tree on `ω × κ` for some `κ < Θ` (Lemma 13.4, Remark
13.10). -/
theorem theorem9_1 (h : AD W) (hS : ∀ A : W, A ⊆ Rl W → IsSuslin A) : ADR W := fun A _ => by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  have hdc := (unifRl_of_isSuslin hS).dcon
  have hSC : ∀ B : W, B ⊆ Rl W → SCS B := fun B hB => ⟨hS B hB, hS _ fun z hz => (mem_sdiff.1 hz).1⟩
  have hB : ∀ z, z ∈ sep (Rl W) (fun z => unRds z ∈ A) ↔ z ∈ Rl W ∧ unRds z ∈ A := fun z =>
    mem_sep (by unfold DerivedModel.unRds; prove_def)
  have hBs : sep (Rl W) (fun z => unRds z ∈ A) ⊆ Rl W := fun z hz => ((hB z).1 hz).1
  obtain ⟨κ', T', hκ', ⟨ν', hT'⟩, h1⟩ := (theorem8_5 h hdc hθ hBs).2 (hSC _ hBs)
  have hBc : Rl W \ sep (Rl W) (fun z => unRds z ∈ A) ⊆ Rl W := fun z hz => (mem_sdiff.1 hz).1
  obtain ⟨κ, T, hκ, ⟨ν, hT⟩, h2⟩ := (theorem8_5 h hdc hθ hBc).2 (hSC _ hBc)
  refine isDet_of_homogeneous h hS hθ hκ hκ' hT hT' (fun z hz hz' => ?_) (fun x hx hxA => ?_)
    fun x hx hxA => ?_
  · rw [← h2] at hz; rw [← h1] at hz'
    exact (mem_sdiff.1 hz).2 hz'
  · rw [← h2]
    exact mem_sdiff.2 ⟨rds_mem hx, fun h3 => hxA (unRds_rds hx ▸ ((hB _).1 h3).2)⟩
  · rw [← h1]
    exact (hB _).2 ⟨rds_mem hx, (unRds_rds hx).symm ▸ hxA⟩

/-- **Theorem 9.2** (`thm:9.2`) (Woodin). Under `AD⁺`, if `AD_ℝ` holds, then every set of reals is
Suslin.

The paper quotes this result without naming the base theory. ZF with dependent choice is enough
(P. Larson, *Extensions of the Axiom of Determinacy*, Remark 6.25 and Theorem 12.12). Here the base
theory is `AD⁺`, which holds in the derived models, to which the paper applies the theorem. Over ZF
alone the result would give that `AD_ℝ` implies the determinacy of the games on the ordinals below
`Θ` (Corollary 7.3 there), and whether this holds is Question (4) there.

The proof plays the game of Larson, Theorems 11.6 and 11.10. The axiom `AD_ℝ` gives uniformization
by a game with one round (Remark 6.25, `unifRl_of_isDet`). Two players build a countable part of a
code of `A`, with moves in the ultrapower of `ω₁` by the cone measure, and the first player has to
describe only elements of `A`. The second player has no winning strategy, the game is determined by
Ordinal Determinacy, and a winning strategy of the first player gives a tree for `A`
(`isSuslin_cdA`). The proof differs from Larson's in the following points.

* The bound below `Θ`. In Theorems 11.11 and 11.13 Larson takes a set of ordinals above the code in
  the order `≤_D` (Corollary 10.17) and bounds the ordinal of the game by Theorems 9.16 and 9.19 in
  a model `L(B, ℝ)`. Here uniformization chooses codes of countable ordinals
  (`UnifRl.exists_isOmNm`), and by the bounding lemma the ordinal of the game is an image of a set
  of reals (`AD.exists_isNm_bndC`).
* The code. Larson's game is played on a generic code, which comes from the Vopěnka algebras of the
  models `L[S, y]`. Here it is played on the infinitary code itself: the moves are represented by
  numbers of its nodes, and the run gives a list of answers to questions about these nodes.
* The second player. Larson refutes a winning strategy of the second player with the embedding `j`
  into the ultrapower, applied to the strategy and to the ranks of the attempts to build a run. Here
  functions that represent the moves are chosen one after the other such that the ranks of the lost
  positions decrease on a cone, which gives a descending sequence of ordinals
  (`exists_not_lost_of_dcon`). -/
theorem theorem9_2 (hW : ADPlus W) (h : ADR W) : ∀ A : W, A ⊆ Rl W → IsSuslin A := fun A hA => by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  obtain ⟨S, l, i, hS, hi, rfl⟩ := hW.infBorel A hA
  exact isSuslin_cdA hW.ad hW.dc (unifRl_of_isDet h) hθ
    (fun l f A hl h0 hf hA => hW.ordDet θ l f A hθ hl h0 hf hA) hS hi

/-- Under `AD⁺`, the axiom `AD_ℝ` is equivalent to the statement that every set of reals is Suslin.
(`text:adr-suslin`)

The paper states the equivalence in the presence of `AD`. Here `AD⁺` takes the place of `AD` because
of the direction from left to right, which is Theorem 9.2: over `AD` alone it would answer Question
(4) of Larson's book, as the docstring of `theorem9_2` explains. The direction from right to left is
Theorem 9.1 and uses only `AD`. -/
theorem adr_iff_suslin (hW : ADPlus W) : ADR W ↔ ∀ A : W, A ⊆ Rl W → IsSuslin A :=
  ⟨theorem9_2 hW, theorem9_1 hW.ad⟩

end DerivedModel
