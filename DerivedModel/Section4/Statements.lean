module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section3.Defs
public import DerivedModel.Section4.WoodinCountable
public import DerivedModel.Section4.WoodinSums
public import DerivedModel.Section7.Defs

/-!
# From universally Baire to weakly homogeneous

Section 4 of J. R. Steel, *The derived model theorem*.

Theorems 4.1 and 4.4, Remark 4.3, and the equality of `Hom_{<λ}` and `UB_λ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' l κ Y Z A T U : V}

/-- A tree on `Y × ∅` has an empty projection. -/
theorem WT.isWHTree_of_not_exists (hT : IsTr Y Z T) (hZ : ¬ ∃ z, z ∈ Z) : IsWHTree κ Y Z T :=
  isWHTree_of_empty hT fun _ hx =>
    let ⟨_, _, hf, _⟩ := mem_projM.1 hx; hZ ⟨_, hf.app_mem empty_mem_omega⟩

/-- **Theorem 4.1** (`thm:4.1`) (Woodin). Let `δ` be a Woodin cardinal, and let `T` and `U` be
`δ⁺`-absolutely complementing trees on `ω × Z`. Then `T` is `κ`-weakly homogeneous for all `κ < δ`.

The paper replaces `T` by a subtree of size `δ`, of the nodes that are definable from elements of
`V_δ`. Here this is the function `e : δ → Z` of `exists_smallT_all`, and `T` is replaced by the tree
of the pairs `(s, t)` on `ω × δ` with `(s, e ∘ t) ∈ T`. -/
theorem theorem4_1 [Countable V] (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') {Z' : V}
    (h : AbsCompl δ' omega Z Z' T U) : ∀ κ, κ ∈ δ → IsWHTree κ omega Z T := by
  intro κ₀ hκ₀
  by_cases hZ : ∃ z, z ∈ Z
  swap
  · exact WT.isWHTree_of_not_exists h.left hZ
  obtain ⟨z₀, hz₀⟩ := hZ
  have hid : ∀ n, n ∈ (omega : V) → app (lam omega fun n => n) n = n := fun n hn => app_lam hn
  -- the tree `T` is replaced by a tree on `ω × δ`, and `κ` reflects this tree
  obtain ⟨e, κ, hκ, hW⟩ := exists_woodinData (α := omega) (b := lam omega fun n => n) hδ hδ' h
    hδ.1.2.1 (fun n hn => by rwa [hid n hn]) (.refl _) hz₀ hκ₀
  -- the claim and the elementarity of the generic embedding give a countable set of measures
  obtain ⟨a, -, haω, hωa, ha⟩ := hW.exists_countable rfl
  refine IsWHTree.mono (κ := κ) ?_ ((hW.isLim.1.mem hW.κ_mem).1 _ hκ)
  have hσ : repl (a ∩ meas κ κ) (cimg κ Z e) ≼ᶜ omega := (repl_leC _).trans
    ((leC_of_subset fun _ hz => (mem_inter.1 hz).1).trans haω)
  refine isWHTree_of_countable h.left (fun μ hμ => ?_) hσ fun x hx => ?_
  · obtain ⟨ν, hν, rfl⟩ := (mem_repl).1 hμ
    exact hW.isMeas_cimg (mem_inter.1 hν).2
  · have hxf := (mem_projM.1 hx).1
    have hcx : cmp (lam omega fun n => n) x = x := (isFn_cmpS hxf).ext hxf.isFn fun n hn => by
      rw [app_cmpS hxf hn, hid _ (hxf.app_mem hn)]
    obtain ⟨t, ht, hta⟩ := ha x hxf (fun n hn => hωa _ (hxf.app_mem hn))
      (hW.compl x hxf (hcx.symm ▸ hx))
    have h1 := hW.cTw_image (S' := repl (a ∩ meas κ κ) (cimg κ Z e)) hxf ht fun n hn =>
      (mem_repl).2 ⟨_, mem_inter.2 ⟨hta n hn, ht.1.app_mem hn⟩, rfl⟩
    exact ⟨_, hcx ▸ h1⟩

/-- **Remark 4.3** (`rem:4.3`). Theorem 4.1 also holds for trees on `Y × Z`, where `|Y| < δ`.

Departure from the paper: the paper says that the proof generalizes easily. For uncountable `Y` the
set `j''Y` is not `j(Y)`, and the claim in the proof of Theorem 4.1 gives towers only for the points
with values in `j''Y`. So the measure `μ_s` is chosen from the closure of `s` under a function on
the finite subsets of `Y` and of `meas_κ(κ)` (`WoodinData.exists_closure`), whose countable closure
points have the property of the claim. -/
theorem remark4_3 [Countable V] (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ) {Z' : V}
    (h : AbsCompl δ' Y Z Z' T U) : ∀ κ, κ ∈ δ → IsWHTree κ Y Z T := by
  intro κ₀ hκ₀
  by_cases hZ : ∃ z, z ∈ Z
  swap
  · exact WT.isWHTree_of_not_exists h.left hZ
  by_cases hY0 : ∃ y, y ∈ Y
  swap
  · exact isWHTree_of_empty h.left fun _ hx =>
      hY0 ⟨_, (mem_projM.1 hx).1.app_mem empty_mem_omega⟩
  obtain ⟨z₀, hz₀⟩ := hZ
  obtain ⟨y₀, hy₀⟩ := hY0
  obtain ⟨α, hα, b₀, hb₀, hinj⟩ := hY
  -- a left inverse of the injection of `Y` into `α`
  obtain ⟨b, -, hb⟩ := exists_fn (R := fun ξ y => y ∈ Y ∧ ∀ y', y' ∈ Y → app b₀ y' = ξ → y = y') α
    fun ξ _ => by
      by_cases h1 : ∃ y, y ∈ Y ∧ app b₀ y = ξ
      · obtain ⟨y, hy, rfl⟩ := h1
        exact ⟨y, hy, fun y' hy' h2 => hinj _ _ hy hy' h2.symm⟩
      · exact ⟨y₀, hy₀, fun y' hy' h2 => (h1 ⟨y', hy', h2⟩).elim⟩
  obtain ⟨e, κ, hκ, hW⟩ := exists_woodinData hδ hδ' h hα (fun ξ hξ => (hb ξ hξ).1)
    ⟨b₀, hb₀, hinj⟩ hz₀ hκ₀
  exact (hW.isWHTree hb₀ fun y hy => (hb _ (hb₀.app_mem hy)).2 y hy rfl).mono
    ((hW.isLim.1.mem hW.κ_mem).1 _ hκ)

/-- If `l` is a limit of Woodin cardinals, then `Hom_{<l}` is the set of the `l`-universally Baire
sets of reals. (`text:hom-eq-ub`)

A set in `Hom_{<l}` is `κ`-universally Baire for all `κ < l` by Theorem 2.20, and the sums of the
trees for all `κ < l` are `l`-absolute complements (`isUBk_of_forall`). For the other direction let
`T` and `U` be `l`-absolute complements and `κ < δ₀ < δ₁ < l` for Woodin cardinals `δ₀` and `δ₁`. By
Theorem 4.1 the tree `U` is `δ₀⁺`-weakly homogeneous, and by Theorem 3.1 the complement `p[T]` of
`p[U]` is `κ`-homogeneous. -/
theorem homLt_eq_uBk [Countable V] (hl : IsLimWoodin l) : HomLt l omega = UBk l := by
  refine SetModel.ext fun A => ⟨fun hA => mem_UBk.2 ?_, fun hA => ?_⟩
  · refine isUBk_of_forall hl.1 fun κ hκ => ?_
    obtain ⟨κ', Z, T, μ, h1, h2, h3, h4, h5⟩ := HomLt.exists_tree hl hA hκ
    obtain ⟨Z', U, h6⟩ := h4.isAbsCompl h3
    exact ⟨Z, T, ⟨Z', U, h6.mono (h3.1.1 _ h2)⟩, h5⟩
  · obtain ⟨Z, T, ⟨Z', U, h⟩, rfl⟩ := mem_UBk.1 hA
    refine mem_HomLt.2 ⟨projM_subset, fun κ hκ => ?_⟩
    obtain ⟨δ₀, δ₀', h1, h2, h3, h4⟩ := hl.exists_isPlus hκ
    obtain ⟨δ₁, δ₁', h5, h6, h7, h8⟩ := hl.exists_isPlus h4
    have h9 := (theorem4_1 h6 h7 (h.mono (hl.isOrd.1 _ h8)).symm δ₀' h5).isWHomK
    have h10 := h9.sdiff h2 h3 ⟨omega, h2.1.2.1, .refl _⟩ κ h1
    rwa [← h.ground ⟨succ ∅, hl.1.2.2 _ (empty_mem_lim hl.1), leC_of_subset fun z hz => by
      rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)⟩] at h10

/-- **Theorem 4.4** (`thm:4.4`) (Woodin). Let `δ` be a Woodin cardinal and `T` a tree on `ω × Z`.
There is a `κ < δ` such that in `V^{Col(ω, κ)}` the tree `T` is `α`-weakly homogeneous for all
`α < δ`. -/
theorem theorem4_4 [Countable V] (hδ : IsWoodin δ) (hT : IsTr omega Z T) :
    ∃ κ, κ ∈ δ ∧ ∀ G : Generic (colOm κ), ∀ α, α ∈ δ →
      IsWHTree (G.chkEmb α) omega (G.chkEmb Z) (G.chkEmb T) := by
  sorry

end DerivedModel
