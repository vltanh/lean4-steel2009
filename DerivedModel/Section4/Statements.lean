module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section3.Defs
public import DerivedModel.Section4.WoodinCollapse
public import DerivedModel.Section4.WoodinCountable
public import DerivedModel.Section4.WoodinSubmodel
public import DerivedModel.Section4.WoodinSums
public import DerivedModel.Section7.Defs

/-!
# From universally Baire to weakly homogeneous

Section 4 of J. R. Steel, *The derived model theorem*.

* `theorem4_1`: absolutely complemented trees on `ω × Z` are weakly homogeneous, below a Woodin
  cardinal. `remark4_2`: the measures in a countable elementary submodel of `V_θ` are witnesses.
  `remark4_3`: trees on `Y × Z` for small sets `Y`.
* `homLt_eq_uBk`: the equality of `Hom_{<λ}` and `UB_λ` for limits `λ` of Woodin cardinals.
* `theorem4_4`: every tree on `ω × Z` is weakly homogeneous after a small collapse.

The proofs rest on the files `Section4/Woodin*.lean`: the reduction to trees on `ω × δ`
(`WoodinReduction`), images of towers of measures (`WoodinTowers`), the measures of a strong
embedding (`WoodinMeasures`), the generic ultrapower (`WoodinGeneric`), the countable set of
measures (`WoodinCountable`), elementary submodels (`WoodinSubmodel`), sums of trees
(`WoodinSums`), reflecting cardinals (`WoodinReflecting`), and averages of measures
(`WoodinCollapse`).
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

"`κ`-weakly homogeneous" is the condition of Proposition 2.13 (`IsWHTree`): a countable set of
`κ`-additive measures has, exactly for the `x ∈ p[T]`, a countably complete tower that concentrates
on `T_x`. This is the notion that the paper uses. Read literally with Definition 2.11, which asks
for an injective system (`IsWHVia`), the theorem fails for the tree of the pairs `(0^n, 0^n)` on
`ω × {0}`, which has too few measures.

The paper first replaces `T` by a tree on `ω × δ`, through the set of the nodes that are definable
over some `V_η` from `T`, `U`, `δ` and elements of `V_δ`. This closes under all functions definable
over `V_η`, and the proof uses only the one that decides the values of a branch over a name for a
real.
Here `e : δ → Z` covers the values of this function (`exists_smallT_all`), and `T` is replaced by
the tree of the pairs `(s, t)` on `ω × δ` with `(s, e ∘ t) ∈ T`. The tree `U` is not reduced, since
the proof uses only that `T` and `U` are complements. -/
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
    exact hW.isMeasOn_cimg (mem_inter.1 hν).2
  · have hxf := (mem_projM.1 hx).1
    have hcx : cmp (lam omega fun n => n) x = x := (isFn_cmpS hxf).ext hxf.isFn fun n hn => by
      rw [app_cmp_of_isFunc hxf hn, hid _ (hxf.app_mem hn)]
    obtain ⟨t, ht, hta⟩ := ha x hxf (fun n hn => hωa _ (hxf.app_mem hn))
      (hW.compl x hxf (hcx.symm ▸ hx))
    have h1 := hW.cTw_image (S' := repl (a ∩ meas κ κ) (cimg κ Z e)) hxf ht fun n hn =>
      (mem_repl).2 ⟨_, mem_inter.2 ⟨hta n hn, ht.1.app_mem hn⟩, rfl⟩
    exact ⟨_, hcx ▸ h1⟩

/-- **Remark 4.2** (`rem:4.2`). Let `T` and `U` be `δ⁺`-absolutely complementing trees, with `T` on
`ω × δ`, as in the proof of Theorem 4.1, and let `κ` be `T`-reflecting in `δ`. Let `X` be a
countable elementary submodel of `V_θ` that contains `κ`, `δ` and `T`. Then the set `σ` of the
`κ`-complete measures `μ ∈ X` that concentrate on some `T_s ∩ V_κ` witnesses that `T` is `κ`-weakly
homogeneous: `σ` is countable, and `x ∈ p[T]` if and only if there is a countably complete tower of
elements of `σ` that concentrates on `T_x`.

"With `θ` large" means that `θ` is a limit ordinal above `δ`. The paper also puts `U` in `X`, which
the statement does not need.

Departure from the paper: the paper sketches another proof of Theorem 4.1, with the extender algebra
at `δ` and iterations that make reals generic. F. Schlutzenberg and J. R. Steel, *Stationary tower
free homogeneously Suslin scales* (arXiv 2406.02727, Remark 1.4), report a gap in the sketch, "for
which a repair is not obvious", at the step that uses only the identities induced by strong
extenders. So the claim is derived from the countable witness that the proof of Theorem 4.1 gives:
by elementarity `X` contains such a witness, and it contains the elements of its countable elements
(`IsElemSub.exists_witness`). -/
theorem remark4_2 [Countable V] (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') {Z' : V}
    (h : AbsCompl δ' omega δ Z' T U) (hκ : κ ∈ δ)
    (hr : ∀ l, l ∈ δ → ∃ μ N j, StrongEmb T κ l μ N j) {θ X : V} (hθ : IsLim θ) (hδθ : δ ∈ θ)
    (hX : IsElemSub X θ) (hXω : X ≼ᶜ omega) (hκX : κ ∈ X) (hδX : δ ∈ X) (hTX : T ∈ X) :
    let σ := sep X fun μ => μ ∈ meas κ κ ∧ ∃ s, s ∈ FinSeq (omega : V) ∧ sect κ T s ∈ μ
    σ ≼ᶜ omega ∧ ∀ x, IsFunc x omega omega → (x ∈ projM T omega δ ↔
      ∃ t, IsFunc t omega σ ∧ IsMeasTower κ omega t ∧ CtblComplete t ∧
        ∀ n, n ∈ (omega : V) → sect κ T (rst x n) ∈ app t n) := by
  intro σ
  have hW := woodinData_id hδ hδ' h hκ hr
  have hσX : σ ⊆ X := fun z hz => ((mem_sep).1 hz).1
  refine ⟨(leC_of_subset hσX).trans hXω, fun x hx => ⟨fun hxT => ?_, fun ⟨t, ht⟩ => ?_⟩⟩
  · obtain ⟨a, -, haω, hωa, ha⟩ := hW.exists_countable rfl
    rw [preT_id h.left] at ha
    obtain ⟨σ₀, -, h1, h2, -, h3⟩ := hX.exists_witness hθ hδθ hW.isLim hδ.1.smallCard hκ
      hW.lim_κ.2 h.left hκX hδX hTX (σ := a ∩ meas κ κ) (fun z hz => (mem_inter.1 hz).2)
      ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans haω) fun x hx => by
        have hx' := (mem_projM.1 hx).1
        obtain ⟨t, ht, hta⟩ := ha x hx' (fun n hn => hωa _ (hx'.app_mem hn)) hx
        exact ⟨t, ht.mono fun n hn => mem_inter.2 ⟨hta n hn, ht.1.app_mem hn⟩⟩
    obtain ⟨t, ht⟩ := h3 x hxT
    exact ⟨t, ht.1.isFn.isFunc fun n hn => (mem_sep).2 ⟨h1 _ (ht.1.app_mem hn),
      h2 _ (ht.1.app_mem hn), _, hx.rst_mem_FinSeq hn, ht.2.2.2 n hn⟩, ht.2⟩
  · obtain ⟨hx, f, hf, h1⟩ := mem_projM.1 (CTw.mem_projM (T := T) (S := σ) ht hx)
    exact mem_projM.2 ⟨hx, f, hf.isFn.isFunc fun n hn =>
      hW.isLim.1.1 _ hκ _ (hf.app_mem hn), h1⟩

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

A set in `Hom_{<l}` is `κ`-universally Baire for all `κ < l` by Corollary 2.21, and the sums of the
trees for all `κ < l` are `l`-absolute complements (`isUBk_of_forall`). For the other direction let
`T` and `U` be `l`-absolute complements and `κ < δ₀ < δ₁ < l` for Woodin cardinals `δ₀` and `δ₁`. By
Theorem 4.1 the tree `U` is `δ₀⁺`-weakly homogeneous, and by Theorem 3.1 the complement `p[T]` of
`p[U]` is `κ`-homogeneous. -/
theorem homLt_eq_uBk [Countable V] (hl : IsLimWoodin l) : HomLt l omega = UBk l := by
  refine SetModel.ext fun A => ⟨fun hA => mem_UBk.2 ?_, fun hA => ?_⟩
  · refine isUBk_of_forall hl.1 fun κ hκ => ?_
    obtain ⟨δ, h1, h2, h3⟩ := hl.2 _ hκ
    obtain ⟨Z, T, ⟨Z', U, h4⟩, h5⟩ :=
      corollary2_21 h3.isCard h3.1.2.1 ((mem_HomLt.1 hA).2 δ h1).isWHomK
    exact ⟨Z, T, ⟨Z', U, h4.mono (h3.isCard.1.1 _ h2)⟩, h5⟩
  · obtain ⟨Z, T, ⟨Z', U, h⟩, rfl⟩ := mem_UBk.1 hA
    refine mem_HomLt.2 ⟨projM_subset, fun κ hκ => ?_⟩
    obtain ⟨δ₀, δ₀', h1, h2, h3, h4⟩ := hl.exists_isPlus hκ
    obtain ⟨δ₁, δ₁', h5, h6, h7, h8⟩ := hl.exists_isPlus h4
    have h9 := (theorem4_1 h6 h7 (h.mono (hl.isOrd.1 _ h8)).symm δ₀' h5).isWHomK
    have h10 := h9.isHomK_compl h2 h3 ⟨omega, h2.1.2.1, .refl _⟩ h1
    rwa [← h.ground ⟨succ ∅, hl.1.2.2 _ (empty_mem_lim hl.1), leC_of_subset fun z hz => by
      rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)⟩] at h10

/-- **Theorem 4.4** (`thm:4.4`) (Woodin). Let `δ` be a Woodin cardinal and `T` a tree on `ω × Z`.
There is a `κ < δ` such that in `V^{Col(ω, κ)}` the tree `T` is `α`-weakly homogeneous for all
`α < δ`.

As in Theorem 4.1, "weakly homogeneous" is the condition of Proposition 2.13 (`IsWHTree`), and not
the literal Definition 2.11. As in the paper, `S` is the set of the cardinals that are reflecting in
`δ` for the tree, `κ₀` is `S`-reflecting, and `κ` is the size of `meas_κ₀(κ₀)`. In the extension the
measures `ν(μ)*`, for `μ ∈ meas_κ₀(κ₀)`, form a countable set of witnesses (`exists_avgS_systems`,
`SigSys.isWHTree_chk`).

As in Theorem 4.1, the tree is reduced to a tree `T'` on `ω × δ`. One function `e : δ → Z` serves
the extensions by all posets `Col(ω, κ)`, `κ < δ` (`exists_smallT_colOm`): it covers the values of
the branches that are chosen for the elements of `p[T]`.

Departure from the paper: `κ₀` reflects `T'` and `S` together. The paper asks only that it is
`S`-reflecting, but the proof uses that `j` agrees with the tree, for `Σ_{λ,j}` and for
`ν(μ)(T_s) = 1`. -/
theorem theorem4_4 [Countable V] (hδ : IsWoodin δ) (hT : IsTr omega Z T) :
    ∃ κ, κ ∈ δ ∧ ∀ G : Generic (colOm κ), ∀ α, α ∈ δ →
      IsWHTree (G.chkEmb α) omega (G.chkEmb Z) (G.chkEmb T) := by
  have hin := hδ.1
  have hl : IsLim δ := hin.1.1
  have hωV := ord_mem_Vs hl hin.2.1
  by_cases hZ : ∃ z, z ∈ Z
  swap
  · refine ⟨∅, empty_mem_lim hl, fun G α _ => WT.isWHTree_of_not_exists ?_ fun ⟨z, hz⟩ => ?_⟩
    · have := EndEmb.isTr G.chkEmb hT; rwa [G.chkEmb.map_omega] at this
    · obtain ⟨z, hz, -⟩ := G.chkEmb.mem_map.1 hz; exact hZ ⟨z, hz⟩
  obtain ⟨z₀, hz₀⟩ := hZ
  -- the reduction to a tree on `ω × δ`
  have hP : ∀ κ, κ ∈ δ → omP κ ∈ Vs δ := fun κ hκ => omP_mem_Vs hl hin.2.1 hκ
  obtain ⟨e, he, hsm⟩ := exists_smallT_colOm (Y := omega) (T := T) hl.1 (hl.1.1 _ hin.2.1)
    (fun κ hκ => (leC_of_subset fun z hz => isTrans_Vs hl.1 _ (hP κ hκ) z hz).trans hin.Vs_leC) hz₀
    fun κ hκ G => funcs_chk_leC_small hin (hP κ hκ) hωV G
  have hT' : IsTr omega δ (preT omega δ (lam omega fun n => n) e T) := isTr_preT hT
  obtain ⟨κ, hκ, hsys⟩ := exists_avgS_systems hδ hT'
  refine ⟨κ, hκ, fun G α hα => ?_⟩
  obtain ⟨l, hlδ, hbr⟩ := (hsm κ hκ G).exists_bound G hin (hP κ hκ)
  -- the systems for `ξ` above `α` and above the size of the poset
  obtain ⟨ρ, hρ, hPρ⟩ := hin.sizeLt_of_mem (hP κ hκ)
  obtain ⟨m, hm, h1, h2⟩ := WT.exists_sup hl.1 hα hρ
  obtain ⟨ξ, hξ, hmξ, hωξ, hE⟩ := hsys m hm
  obtain ⟨E, 𝓜, hE, hE𝓜, h𝓜⟩ := hE l hlδ
  have hξO := hl.1.mem hξ
  have h3 := hE.cimg (Z₂ := Z) (T₂ := T) (e := e) (fun ζ hζ => he ζ (hl.1.1 _ hξ _ hζ))
    fun s u _ hsu => by
      obtain ⟨⟨hs, -⟩, -, h4⟩ := opair_mem_preT.1 hsu
      rwa [WT.cmp_id hs] at h4
  refine (h3.isWHTree_chk (𝓜 := repl 𝓜 (cimg ξ Z e)) G hξO ?_ hωξ hT (fun u hu => ?_) ?_
    hbr).mono ?_
  · refine SizeLt.mono (hPρ.trans (leC_of_subset h2)) ⟨m, hmξ, .refl m⟩
  · rw [app_lam hu]; exact (mem_repl).2 ⟨_, hE𝓜 u hu, rfl⟩
  · exact (G.chkEmb.leC ((repl_leC _).trans h𝓜)).trans (countable_of_colOm G)
  · exact G.chkEmb.subset_iff.2 (Subset.trans h1 (hξO.1 m hmξ))

end DerivedModel
