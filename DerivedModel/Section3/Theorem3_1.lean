module

public import DerivedModel.Section3.Theorem3_1Family

/-!
# From weak homogeneity to homogeneity

Theorem 3.1 of J. R. Steel, *The derived model theorem*, with the continuity claim of Remark 3.2,
and Corollary 3.3.

* `theorem3_1_proj`: Theorem 3.1 together with `p[ms(μ, θ)] = Y^ω \ W_μ`.
* `IsWHomK.isHomK_compl`: the complement of a `δ⁺`-weakly homogeneous set is `κ`-homogeneous for all
  `κ < δ`.
* `IsHomK.isWHomK_exRl`: `∃^ℝ A` is `κ`-weakly homogeneous for a `κ`-homogeneous set `A` of reals.
* `remark3_2_continuous`: the homogeneity systems of Theorem 3.1 depend continuously on `μ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' l κ Y Z T μ A : V}

theorem exists_isPlusOf (Y : V) : ∃ κ, IsPlusOf Y κ := by
  obtain ⟨κ, hκ, h1⟩ := exists_hartogs Y
  exact ⟨κ, hκ, fun h => mem_irrefl κ ((h1 κ).2 ⟨hκ.1, h⟩), fun α hα => ((h1 α).1 hα).2⟩

theorem IsPlusOf.subset_isPlus (h : IsPlusOf Y κ) (hδ : IsCard δ) (hδ' : IsPlus δ δ')
    (hY : SizeLt Y δ) : κ ⊆ δ' := fun α hα => by
  obtain ⟨β, hβ, hYβ⟩ := hY
  refine ((h.1.1.mem hα).mem_or_subset hδ'.1.1).resolve_right fun h1 => ?_
  exact hδ'.1.2 δ hδ'.2.1 (((leC_of_subset h1).trans (h.2.2 α hα)).trans
    (hYβ.trans (leC_of_subset (hδ.1.1 _ hβ))))

/-- **Remark 3.2** (`rem:3.2-continuous`), the claim that the construction of Theorem 3.1 is
continuous in `μ`: "Given `T` in advance, the construction of [6] produces a homogeneity system for
some `ms(μ, θ)` in a way which is continuous in `μ`, in that finite bits `μ ↾ i` are needed to
determine the next measure in the homogeneity system for `ms(μ, θ)`." There is one function `Φ` that
assigns to each `δ⁺`-complete system `μ`, such that `T` is weakly homogeneous via `μ`, a
`κ`-complete homogeneity system `Φ(μ)` for `ms(μ, θ)`, and `Φ(μ)_s` depends only on the finitely
many measures `μ_{s ↾ i}`, `i ≤ dom s`. The systems `Φ(μ)` have a common support `β`, which contains
the ordinals of all the trees. -/
theorem remark3_2_continuous (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ) (Z T : V) :
    ∃ θ₀, IsOrd θ₀ ∧ ∀ θ, IsOrd θ → θ₀ ⊆ θ → ∀ κ, κ ∈ δ → ∃ β Φ : V,
      (∀ μ, IsWHVia δ' Y Z T μ → msB Y Z μ θ ⊆ β ∧ IsHomogFor κ Y β (wmsTree Y Z μ θ) (app Φ μ)) ∧
      ∀ μ μ' s, IsWHVia δ' Y Z T μ → IsWHVia δ' Y Z T μ' → s ∈ FinSeq Y →
        (∀ i, i ⊆ dom s → app μ (rst s i) = app μ' (rst s i)) →
          app (app Φ μ) s = app (app Φ μ') s := by
  obtain ⟨θ₀, hθ₀, h1⟩ := exists_isHomogFor_wmsTree_family hδ hδ' hY Z T
  refine ⟨θ₀, hθ₀, fun θ hθ hθθ κ hκ => ?_⟩
  let M : V := sep (funcs (FinSeq Y) (meas₁ Z)) (IsWHVia δ' Y Z T)
  have hM : ∀ {μ}, μ ∈ M ↔ IsWHVia δ' Y Z T μ := fun {μ} =>
    (mem_sep).trans (and_iff_right_of_imp fun h => mem_funcs.2 h.sys.inj.1)
  have hβ : ∀ {μ}, μ ∈ M → msB Y Z μ θ ⊆ bigU M fun μ => msB Y Z μ θ := fun hμ z hz =>
    (mem_bigU).2 ⟨_, hμ, hz⟩
  obtain ⟨Φ, hΦ⟩ := h1 θ hθ hθθ κ hκ (bigU M fun μ => msB Y Z μ θ) M
    fun μ hμ => ⟨hM.1 hμ, hβ hμ⟩
  exact ⟨_, Φ, fun μ hμ => ⟨hβ (hM.2 hμ), (hΦ μ (hM.2 hμ)).1⟩,
    fun μ μ' s hμ hμ' hs h2 => (hΦ μ (hM.2 hμ)).2 μ' (hM.2 hμ') s hs h2⟩

/-- Theorem 3.1 (`thm:3.1`) together with the projection of the tree: for all sufficiently large
`θ`, `p[ms(μ, θ)] = Y^ω \ W_μ` (`IsWHomog.projM_wmsTree`), and `ms(μ, θ)` is `κ`-homogeneous for all
`κ < δ`. The construction is described at `theorem3_1`. -/
theorem theorem3_1_proj (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ)
    (hμ : IsWHomog δ' Y Z μ) : ∃ θ₀, IsOrd θ₀ ∧ ∀ θ, IsOrd θ → θ₀ ⊆ θ →
      projM (wmsTree Y Z μ θ) Y (msB Y Z μ θ) = funcs omega Y \ whomS Y Z μ ∧
        ∀ κ, κ ∈ δ → IsHomTree κ Y (msB Y Z μ θ) (wmsTree Y Z μ θ) := by
  obtain ⟨κ', hκ'⟩ := exists_isPlusOf Y
  obtain ⟨T, -, hT⟩ := proposition2_12 hκ' (hμ.mono (hκ'.subset_isPlus hδ.1.1.isCard hδ' hY))
  have hT := hT δ' hμ
  obtain ⟨θ₀, hθ₀, h1⟩ := exists_isHomogFor_wmsTree_family hδ hδ' hY Z T
  obtain ⟨θ₁, hθ₁, h01, -, hZ⟩ := MS.exists_ord_not_leC hθ₀ Z
  refine ⟨θ₁, hθ₁, fun θ hθ hθθ => ⟨hμ.projM_wmsTree hθ fun h2 => hZ ((leC_of_subset hθθ).trans h2),
    fun κ hκ => ?_⟩⟩
  obtain ⟨Φ, hΦ⟩ := h1 θ hθ (Subset.trans h01 hθθ) κ hκ (msB Y Z μ θ) (upair μ μ) fun μ' hμ' => by
    obtain rfl : μ' = μ := by simpa using hμ'
    exact ⟨hT, Subset.refl _⟩
  exact ⟨_, (hΦ μ (by simp)).1⟩

/-- **Theorem 3.1** (`thm:3.1`) (Martin, Steel). Let `δ` be a Woodin cardinal and `μ` a
`δ⁺`-complete weak homogeneity system over `Y`, `|Y| < δ`. For all sufficiently large `θ`, the tree
`ms(μ, θ)` is `κ`-homogeneous for all `κ < δ`.

The paper cites D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc.
2 (1989). The proof here follows Remark 3.2. By Proposition 2.12 there is a tree `T` that is weakly
homogeneous via `μ`. The construction of Martin and Steel, in the form of I. Neeman, *Determinacy in
L(ℝ)*, Handbook of Set Theory, gives homogeneity systems for the tree of the attempts to build
functions `u_i` that descend almost everywhere along the measures `μ_{s ↾ i}`. The classes
`[rk ∘ u_i]` of these functions are the ordinals of the tree `ms(μ, θ)`, and the images of the
measures are homogeneity systems for it (Exercise 5.28 of Neeman's chapter). -/
theorem theorem3_1 (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ)
    (hμ : IsWHomog δ' Y Z μ) : ∃ θ₀, IsOrd θ₀ ∧ ∀ θ, IsOrd θ → θ₀ ⊆ θ →
      ∀ κ, κ ∈ δ → IsHomTree κ Y (msB Y Z μ θ) (wmsTree Y Z μ θ) := by
  obtain ⟨θ₀, hθ₀, h⟩ := theorem3_1_proj hδ hδ' hY hμ
  exact ⟨θ₀, hθ₀, fun θ hθ hθθ => (h θ hθ hθθ).2⟩

/-- The complement of a `δ⁺`-weakly homogeneous subset of `Y^ω`, `|Y| < δ`, is `κ`-homogeneous for
all `κ < δ`, if `δ` is a Woodin cardinal. -/
theorem IsWHomK.isHomK_compl (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ)
    (hA : IsWHomK δ' Y A) (hκ : κ ∈ δ) : IsHomK κ Y (funcs omega Y \ A) := by
  obtain ⟨Z, μ, hμ, rfl⟩ := hA
  obtain ⟨θ, hθ, h⟩ := theorem3_1_proj hδ hδ' hY hμ
  obtain ⟨h1, h2⟩ := h θ hθ (Subset.refl _)
  obtain ⟨m, hm⟩ := h2 κ hκ
  exact ⟨_, m, hm.sys, by rw [← h1, hm.proj_eq]⟩

/-- The real `(x, y)` for a sequence of pairs `z = ⟨(x_n, y_n)⟩`. -/
noncomputable def jnP (z : V) : V := jn (fstS z) (lam omega fun n => psnd (app z n))

/-- For a `κ`-homogeneous set `A ⊆ ℝ²` the set `∃^ℝ A` is `κ`-weakly homogeneous. This is the
direction from right to left of Proposition 2.10, for the set of the sequences of pairs that code
elements of `A`. It does not need the measurable cardinal of `proposition2_10`. -/
theorem IsHomK.isWHomK_exRl (hA : IsHomK κ omega A) : IsWHomK κ omega (exRl A) := by
  have hex : ∀ {x}, x ∈ exRl A ↔ x ∈ Rl V ∧ ∃ y, y ∈ Rl V ∧ jn x y ∈ A := mem_sep
  -- the map from the sequences of pairs to the codes of pairs of reals
  have hfst : ∀ {z}, IsFunc z omega (prod omega omega) → fstS z ∈ Rl V := fun hz =>
    mem_Rl.2 (isFunc_lam fun n hn => by
      obtain ⟨a, b, ha, -, h1⟩ := mem_prod.1 (hz.app_mem hn)
      rw [h1, pfst_opair]; exact ha)
  have hsnd : ∀ {z}, IsFunc z omega (prod omega omega) →
      lam omega (fun n => psnd (app z n)) ∈ Rl V := fun hz =>
    mem_Rl.2 (isFunc_lam fun n hn => by
      obtain ⟨a, b, -, hb, h1⟩ := mem_prod.1 (hz.app_mem hn)
      rw [h1, psnd_opair]; exact hb)
  have hD : DT fun c : Fin 1 → V => jnP (c 0) := by unfold jnP fstS; prove_def
  let f : V := lam (funcs omega (prod omega omega)) jnP
  have hf : ∀ {z}, z ∈ funcs omega (prod omega omega) → app f z = jnP z := fun hz =>
    app_lam hz hD
  have hcts : IsCtsYX (prod omega omega) omega f := by
    refine ⟨IsFn.isFunc (isFn_lam _ hD) fun z hz => ?_, fun z k hz hk => ⟨k, hk, fun z' hz' h1 => ?_⟩⟩
    · rw [hf hz]; exact jn_mem (hfst (mem_funcs.1 hz)) (hsnd (mem_funcs.1 hz))
    · have hz1 := mem_funcs.1 hz
      have hz2 := mem_funcs.1 hz'
      have hkω := mem_omega_subset hk
      have h2 : ∀ {i}, i ∈ k → app z' i = app z i := fun hi => by
        rw [← hz2.app_rst hkω hi, h1, hz1.app_rst hkω hi]
      have h3 := mem_Rl.1 (jn_mem (hfst hz1) (hsnd hz1))
      have h4 := mem_Rl.1 (jn_mem (hfst hz2) (hsnd hz2))
      have hjk : ∀ {j}, j ∈ (omega : V) → dbl j ∈ k → j ∈ k := fun hj h5 =>
        (isOrd_of_mem_omega hj).mem_of_subset_of_mem (isOrd_of_mem_omega hk) (subset_dbl hj) h5
      rw [hf hz, hf hz', jnP, jnP]
      refine (h4.isFn.rst hkω).ext (h3.isFn.rst hkω) fun i hi => ?_
      rw [h4.app_rst hkω hi, h3.app_rst hkω hi]
      obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases (hkω _ hi)
      · have hjk := hjk hj hi
        rw [app_jn_dbl (hfst hz2) (hsnd hz2) hj, app_jn_dbl (hfst hz1) (hsnd hz1) hj, fstS, fstS,
          app_lam hj, app_lam hj, h2 hjk]
      · have hjk := hjk hj ((isOrd_of_mem_omega hk).trans (mem_succ.2 (.inr rfl)) hi)
        rw [app_jn_succ_dbl (hfst hz2) (hsnd hz2) hj, app_jn_succ_dbl (hfst hz1) (hsnd hz1) hj,
          app_lam hj, app_lam hj, h2 hjk]
  obtain ⟨Z, ν, hν, hB⟩ := hA.preimage hcts
  convert hν.isWHomK_proj using 1
  refine SetModel.ext fun x => ?_
  rw [hex, mem_sep, ← hB]
  constructor
  · rintro ⟨hx, y, hy, h1⟩
    have hx' := mem_Rl.1 hx
    have hy' := mem_Rl.1 hy
    have hz : IsFunc (lam omega fun n => opair (app x n) (app y n)) omega (prod omega omega) :=
      isFunc_lam fun n hn => opair_mem_prod.2 ⟨hx'.app_mem hn, hy'.app_mem hn⟩
    have e1 : fstS (lam omega fun n => opair (app x n) (app y n)) = x :=
      (isFn_lam _).ext hx'.isFn fun n hn => by
        rw [app_lam (F := fun n => pfst (app (lam omega fun n => opair (app x n) (app y n)) n)) hn,
          app_lam hn, pfst_opair]
    have e2 : lam omega (fun n => psnd (app (lam omega fun n => opair (app x n) (app y n)) n)) =
        y := (isFn_lam _).ext hy'.isFn fun n hn => by
      rw [app_lam (F := fun n => psnd (app (lam omega fun n => opair (app x n) (app y n)) n)) hn,
        app_lam hn, psnd_opair]
    refine ⟨mem_funcs.2 hx', _, mem_pre.2 ⟨mem_funcs.2 hz, ?_⟩, e1.symm⟩
    rw [hf (mem_funcs.2 hz), jnP, e1, e2]; exact h1
  · rintro ⟨-, z, hz, rfl⟩
    obtain ⟨hz, h1⟩ := mem_pre.1 hz
    rw [hf hz] at h1
    exact ⟨hfst (mem_funcs.1 hz), _, hsnd (mem_funcs.1 hz), h1⟩

/-- **Corollary 3.3** (`cor:3.3`). If `A ⊆ ℝ²` is `δ⁺`-homogeneous, `δ` a Woodin cardinal, then
`¬∃^ℝ A` is `κ`-homogeneous for all `κ < δ`. The quantifier `∃^ℝ` acts on the second real of the
pair. By Proposition 2.10 the set `∃^ℝ A` is `δ⁺`-weakly homogeneous (`IsHomK.isWHomK_exRl`), and
Theorem 3.1 gives the homogeneity of its complement. -/
theorem corollary3_3 (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hA : A ∈ HomK δ' omega) :
    ∀ κ, κ ∈ δ → Rl V \ exRl A ∈ HomK κ omega := fun _ hκ =>
  mem_HomK.2 ((mem_HomK.1 hA).isWHomK_exRl.isHomK_compl hδ hδ' ⟨omega, hδ.1.2.1, .refl _⟩ hκ)

end DerivedModel
