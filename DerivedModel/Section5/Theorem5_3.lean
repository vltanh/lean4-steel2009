module

public import DerivedModel.Section2.WeakHomogeneity
public import DerivedModel.Section3.Closure
public import DerivedModel.Section3.ClosureTrees
public import DerivedModel.Section3.Theorem3_1
public import DerivedModel.Section4.Statements
public import DerivedModel.Section5.Corollary5_6
public import DerivedModel.Section5.LeftmostScale
public import DerivedModel.Section5.Theorem5_3FixedPoint
public import DerivedModel.Section5.TreeProduction

/-!
# Scales on homogeneous sets

Theorem 5.3 of J. R. Steel, *The derived model theorem*: every set in `Hom_{<λ}`, `λ` a limit of
Woodin cardinals, has a scale in `Hom_{<λ}`.

Let `γ₀ < δ₀ < δ₁ < δ₂ < λ`, where `Hom_{γ₀} = Hom_{<λ}` and the `δ_i` are Woodin cardinals.

* `mem_homLt_of_isUBk`: a `δ₁⁺`-universally Baire set of reals is in `Hom_{<λ}`, by Theorems 4.1
  and 3.1.
* `towJ_ms`: for a system `μ` of `δ₂⁺`-complete measures and an ordinal `γ` with `j(γ) = γ`, the
  embedding of the countable tower at `δ₂` satisfies `j(ms(μ, γ)) = ms(μ, γ)`, by Corollary 5.6.
* `isUBk_leftR`: the relation of the scale of the leftmost branches of `T = ms(μ, γ)` is
  `δ₂`-universally Baire, by the tree production lemma.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l δ δ' δ₀ δ₁ γ₀ γ θ κ Z μ A S T : V}

/-- An inaccessible cardinal `δ` has a successor cardinal, which is below every larger inaccessible
cardinal. -/
theorem Leftmost.exists_isPlus (hδ : IsInacc δ) :
    ∃ δ', IsPlus δ δ' ∧ ∀ ε : V, IsInacc ε → δ ∈ ε → δ' ∈ ε := by
  obtain ⟨δ', h, h1⟩ := exists_succCard (leC_of_subset (hδ.1.1.1.1 _ hδ.2.1))
  refine ⟨δ', ⟨h.1.isCard, (h1 δ).2 ⟨hδ.1.1.1, .refl δ⟩, fun α hα => ((h1 α).1 hα).2⟩,
    fun (ε : V) hε hδε => ?_⟩
  obtain ⟨ν, hν, h2⟩ := hε.2.2 δ hδε
  refine (h.isOrd.mem_or_subset hε.1.1.1).resolve_right fun h3 => ?_
  exact not_power_leC δ (h2.trans ((h1 ν).1 (h3 ν hν)).2)

/-- There is an ordinal that is at least two given ordinals and does not inject into a given set. -/
theorem Leftmost.exists_isOrd_not_leC (Z : V) {α β : V} (hα : IsOrd α) (hβ : IsOrd β) :
    ∃ θ, IsOrd θ ∧ α ⊆ θ ∧ β ⊆ θ ∧ ¬ θ ≼ᶜ Z := by
  obtain ⟨κ, hκ, h⟩ := exists_hartogs Z
  refine ⟨(α ∪ β) ∪ κ, isOrd_union (isOrd_union hα hβ) hκ.1,
    fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz))),
    fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))), fun h1 => ?_⟩
  exact mem_irrefl κ ((h κ).2 ⟨hκ.1, (leC_of_subset fun z hz => mem_union.2 (.inr hz)).trans h1⟩)

/-- The Martin-Solovay tree is a tree. -/
theorem Leftmost.isTr_ms (Y Z μ θ : V) : IsTr Y (msB Y Z μ θ) (ms Y Z μ θ) := by
  refine ⟨fun z hz => ?_, fun s a k h hk => ?_⟩
  · obtain ⟨s, a, rfl, ⟨hs, ha⟩, hd, -⟩ := mem_ms.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, a, isFunc_of_mem_FinSeq hs,
      hd ▸ isFunc_of_mem_FinSeq ha, rfl⟩
  · obtain ⟨⟨hs, ha⟩, hd, h0, h1⟩ := opair_mem_ms.1 h
    have hs' := isFunc_of_mem_FinSeq hs
    have ha' := isFunc_of_mem_FinSeq ha
    have hdr : ∀ {f x y : V}, IsFunc f x y → ∀ i, i ∈ dom (rst f k) ↔ i ∈ x ∧ i ∈ k :=
      fun {f x y} hf i => by
        rw [mem_dom]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨h2, h3⟩ := opair_mem_rst.1 hw
          exact ⟨hf.dom_eq ▸ mem_dom.2 ⟨w, h2⟩, h3⟩
        · exact fun ⟨h2, h3⟩ => ⟨_, opair_mem_rst.2 ⟨hf.opair_app_mem h2, h3⟩⟩
    have hda : ∀ i, i ∈ dom s → i ∈ k → app (rst a k) i = app a i := fun i hi hik => by
      have h2 := isFunc_of_mem_FinSeq (rst_mem_FinSeq_of_mem_omega ha hk)
      exact ((h2.opair_mem_iff ((hdr ha' i).2 ⟨hd.symm ▸ hi, hik⟩)).1
        (opair_mem_rst.2 ⟨ha'.opair_app_mem (hd.symm ▸ hi), hik⟩)).symm
    refine opair_mem_ms.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hk, rst_mem_FinSeq_of_mem_omega ha hk⟩,
      SetModel.ext fun i => by rw [hdr ha', hdr hs', hd], fun h2 => ?_, fun n hn => ?_⟩
    · obtain ⟨h3, h4⟩ := (hdr hs' _).1 h2
      rw [hda _ h3 h4]; exact h0 h3
    · obtain ⟨h3, h4⟩ := (hdr hs' _).1 hn
      have h5 : n ∈ succ n := mem_succ.2 (.inr rfl)
      have h6 := isOrd_of_mem_omega hk
      have h7 := isOrd_of_mem_omega (dom_mem_omega hs)
      have h8 : succ n ⊆ k := h6.1 _ h4
      rw [rst_rst h8, rst_rst fun z hz => h8 z (mem_succ.2 (.inl hz)), hda _ h3 h4,
        hda _ (h7.trans h5 h3) (h6.trans h5 h4)]
      exact h1 n h3

section Tower

variable [Countable V] {hl : IsLim δ} {J : Generic (towerQ δ hl)}
  {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- **The Martin-Solovay tree is fixed by the generic embedding.** Let `δ` be a Woodin cardinal,
`μ` a homogeneity system of `δ⁺`-complete measures and `γ` an ordinal with `j(γ) = γ`. Then
`j(ms(μ, γ)) = ms(j(μ), γ)^M = ms(μ*, γ)^{V[J]} = ms(μ, γ)`. -/
theorem towJ_ms (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (h : IsHomog δ' omega Z μ) (hγ : IsOrd γ) (hγj : towJ J π γ = J.chkEmb γ) :
    towJ J π (ms omega Z μ γ) = J.chkEmb (ms omega Z μ γ) := by
  have hP : SizeLt (towerQ δ hl).P δ' :=
    ⟨δ, hδ'.2.1, (leC_of_subset fun z hz => (mem_condQ.1 hz).1).trans (TowerFix.Vs_leC_self hδ.1)⟩
  have hFS : J.chkEmb (FinSeq omega) = FinSeq omega := by
    rw [J.chkEmb.map_FinSeq, J.chkEmb.map_omega]
  have hs := h.star J hδ'.1 hP
  rw [J.chkEmb.map_omega] at hs
  have hm : IsFn (J.chkEmb μ) (FinSeq omega) := hFS ▸ J.chkEmb.isFn_iff.2 h.func.isFn
  obtain ⟨d, h1, h2, h3, -⟩ := corollary5_6_1 (Z := Z) hδ hπ hδ' hm (fun s hs' => by
    obtain ⟨t, ht, rfl⟩ := J.chkEmb.mem_map.1 (hFS.symm ▸ hs')
    exact ⟨app μ t, h.compl t ht, (J.chkEmb.map_app _ _).symm⟩) hs
  -- the sequence of the measures `j(μ_s)` is `j(μ)`
  have hjs : ∀ s, s ∈ FinSeq (omega : V) → towJ J π s = J.chkEmb s := fun s hs' => by
    have hf := isFunc_of_mem_FinSeq hs'
    refine hπ.j_fin (dom_mem_omega hs') hf (J.chkEmb.isFn_iff.2 hf.isFn) fun i hi => ?_
    rw [← J.chkEmb.map_app]; exact (hπ.j_omega (hf.app_mem hi)).symm
  have hjμ : IsFn (π ((J.uf (.countable hl)).j μ)) (FinSeq omega) := by
    have h4 : IsFn ((J.uf (.countable hl)).j μ) (FinSeq omega) :=
      (up_j_iff (P := fun _ c => IsFn (c 0) (FinSeq omega)) (by prove_up) (J.uf (.countable hl))
        ![μ]).2 h.func.isFn
    have h5 := hπ.emb.isFn_iff.2 h4
    rwa [hπ.emb.map_FinSeq, hπ.emb.map_omega] at h5
  have hd : d = (J.uf (.countable hl)).j μ := hπ.emb.inj <| h1.ext hjμ fun s hs' => by
    obtain ⟨t, ht, rfl⟩ := J.chkEmb.mem_map.1 (hFS.symm ▸ hs')
    have h4 : (J.uf (.countable hl)).j (app μ t) =
        app ((J.uf (.countable hl)).j μ) ((J.uf (.countable hl)).j t) :=
      (up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) (J.uf (.countable hl))
        ![app μ t, μ, t]).2 rfl
    have h5 := congrArg hπ.emb h4
    rw [hπ.emb.map_app, show hπ.emb ((J.uf (.countable hl)).j t) = J.chkEmb t from hjs t ht] at h5
    exact (h2 _ (app μ t) hs' (J.chkEmb.map_app _ _).symm).trans h5
  have h6 : (J.uf (.countable hl)).j (ms omega Z μ γ) = ms omega ((J.uf (.countable hl)).j Z)
      ((J.uf (.countable hl)).j μ) ((J.uf (.countable hl)).j γ) :=
    (up_j_iff (P := fun _ c => c 0 = ms omega (c 1) (c 2) (c 3)) (by prove_up)
      (J.uf (.countable hl)) ![ms omega Z μ γ, Z, μ, γ]).2 rfl
  rw [ms_star J hδ'.1 hP h hγ, J.chkEmb.map_omega, h3 γ _ hγ hγj, hd, ← h6]
  rfl

end Tower

section Countable

variable [Countable V]

/-- **The relation of the scale of the leftmost branches is universally Baire.** Let `δ` be a Woodin
cardinal, `μ` a homogeneity system of `δ⁺`-complete measures, `γ > δ` a strong limit cardinal of
cofinality greater than `δ`, and `T = ms(μ, γ)`. The tree production lemma applies to the formula
that defines the relation from the parameter `T`: leftmost branches are absolute between `V[G]` and
`V[G][H]`, and between `M` and `V[J]`, and `j(T) = T`. -/
theorem isUBk_leftR (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (h : IsHomog δ' omega Z μ)
    (hγ : IsCard γ) (hs : ∀ α, α ∈ γ → SizeLt (power α) γ) (hδγ : δ ∈ γ)
    (hcof : ∀ s, s ⊆ γ → s ≼ᶜ δ → ∃ β, β ∈ γ ∧ s ⊆ β) :
    IsUBk δ omega (leftR (ms omega Z μ γ)) := by
  have hδl := hδ.1.1.1
  have hω : omega ∈ δ' := hδ'.1.1.trans hδ.1.2.1 hδ'.2.1
  have hB : IsOrd (msB omega Z μ γ) :=
    isOrd_msB hγ.1 fun s hs' => (h.isMeas hs').isMeas₁ hω
  have hT := Leftmost.isTr_ms omega Z μ γ
  obtain ⟨φ, hφ⟩ := up_leftR.{u}
  -- the formula is absolute for end embeddings
  have key : ∀ {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
      {T B x : W}, IsOrd B → IsTr omega B T →
        (φ.Realize Empty.elim ![e x, e T] ↔ φ.Realize Empty.elim ![x, T]) :=
    fun {W U} _ _ _ _ e {T B x} hB hT =>
      ((hφ ⟨U⟩ ![e x, e T]).symm.trans (mem_leftR_emb e hB hT)).trans (hφ ⟨W⟩ ![x, T])
  obtain ⟨Y, Z₁, T₁, U₁, h1⟩ := theorem5_2 (a := ms omega Z μ γ) hδ hδl φ
    (fun ℙ _ G ℚ _ H x _ => (key H.chkEmb (G.chkEmb.isOrd_iff.2 hB) (G.chkEmb.isTreeOn hT)).symm)
    fun J π hπ d _ => by
      have hj : π ((J.uf (.countable hδl)).j (ms omega Z μ γ)) = J.chkEmb (ms omega Z μ γ) :=
        towJ_ms hδ hπ hδ' h hγ.1 (TowerFix.towJ_eq_chk hδ.1 hπ hγ hs hδγ fun s hs' ⟨α, hα, h2⟩ =>
          hcof s hs' (h2.trans (leC_of_subset (hδl.1.1 _ hα))))
      rw [← hj]
      refine key hπ.emb (B := (J.uf (.countable hδl)).j (msB omega Z μ γ)) ?_ ?_
      · exact (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up)
          (J.uf (.countable hδl)) ![msB omega Z μ γ]).2 hB
      · exact (up_j_iff (P := fun _ c => IsTr omega (c 0) (c 1)) (by prove_up)
          (J.uf (.countable hδl)) ![msB omega Z μ γ, ms omega Z μ γ]).2 hT
  have h2 := h1.isUBk hδ.1.1.isCard hδ.1.2.1
  rwa [show (sep (Rl V) fun x => φ.Realize Empty.elim ![x, ms omega Z μ γ]) =
    leftR (ms omega Z μ γ) from ?_] at h2
  refine SetModel.ext fun x => ?_
  simp only [← hφ ⟨V⟩ (![_, ms omega Z μ γ])]
  change x ∈ sep (Rl V) (fun x => x ∈ leftR (ms omega Z μ γ)) ↔ _
  rw [mem_sep (by unfold leftR; prove_def)]
  exact and_iff_right_of_imp fun hx => (Leftmost.mem_scaleRel.1 hx).1

/-- **From universally Baire to homogeneous.** Let `Hom_{γ₀} = Hom_{<l}` and let `γ₀ < δ₀ < δ₁`
with Woodin cardinals `δ₀` and `δ₁`. A `δ₁⁺`-universally Baire set `S` of reals is in `Hom_{<l}`: it
is `δ₀⁺`-weakly homogeneous by Theorem 4.1, so its complement is `γ₀`-homogeneous by Theorem 3.1,
and `Hom_{<l}` is closed under complements. -/
theorem mem_homLt_of_isUBk (hl : IsLimWoodin l) (hγ₀ : Hom γ₀ omega = HomLt l omega)
    (hδ₀ : IsWoodin δ₀) (hγδ : γ₀ ∈ δ₀) (hδ₁ : IsWoodin δ₁) (hδδ : δ₀ ∈ δ₁) (hδ' : IsPlus δ₁ δ')
    (hS : IsUBk δ' omega S) : S ∈ HomLt l omega := by
  obtain ⟨Y, T, ⟨Z', U, h⟩, rfl⟩ := hS
  obtain ⟨ε, hε, hεδ⟩ := Leftmost.exists_isPlus hδ₀.1
  have hωε : omega ∈ ε := hε.1.1.trans hδ₀.1.2.1 hε.2.1
  have hωε' : omega ⊆ ε := hε.1.1.1 _ hωε
  -- `S` is `δ₀⁺`-weakly homogeneous, and so via a tree
  obtain ⟨Z, μ, hμ, hSμ⟩ := (theorem4_1 hδ₁ hδ' h ε (hεδ δ₁ hδ₁.1 hδδ)).isWHomK
  obtain ⟨κ, hκ, hκω⟩ := exists_hartogs (omega : V)
  have hκε : κ ⊆ ε := fun ξ hξ => by
    obtain ⟨h1, h2⟩ := (hκω ξ).1 hξ
    exact (h1.mem_or_subset hε.1.1).resolve_right fun h3 =>
      hε.1.2 _ hωε ((leC_of_subset h3).trans h2)
  obtain ⟨T', -, hT'⟩ := proposition2_12 ⟨hκ, fun h1 => mem_irrefl κ ((hκω κ).2 ⟨hκ.1, h1⟩),
    fun α hα => ((hκω α).1 hα).2⟩ (hμ.mono hκε)
  have hT' := hT' ε hμ
  obtain ⟨θ₀, hθ₀, hhom⟩ := theorem3_1 hδ₀ hε ⟨omega, hδ₀.1.2.1, .refl _⟩ hμ
  obtain ⟨θ, hθ, h1, h2, h3⟩ := Leftmost.exists_isOrd_not_leC T' hθ₀ hε.1.1
  -- the complement of `S` is the projection of the homogeneous tree `ms(μ, θ)`
  have hc := (theorem2_20 hε.1 hT' hθ h3 h2).symm.ground
    ⟨omega, hωε, leC_of_subset fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ empty_mem_omega⟩
  obtain ⟨ν, hν⟩ := hhom θ hθ h1 γ₀ hγδ
  have h4 : Rl V \ projM T omega Y ∈ HomLt l omega := by
    rw [← hγ₀, mem_Hom, hSμ, ← hT'.proj_eq, Rl, ← hc]
    exact ⟨_, ν, hν.sys, hν.proj_eq⟩
  have h5 := (corollary3_4 hl h4).2.1
  rwa [Rl, sdiff_sdiff_of_subset projM_subset] at h5

end Countable

/-- **Theorem 5.3** (`thm:5.3`) (Steel). If `l` is a limit of Woodin cardinals, then every set in
`Hom_{<l}` has a scale whose relation is in `Hom_{<l}`.

The scale is the one of the leftmost branches of `T = ms(μ, γ)`, where `μ` is a homogeneity system
of `δ₂⁺`-complete measures, with support `Z`, for the complement of the set. Departure from the
paper: the strong limit cardinal `γ` of cofinality greater than `δ₂` is taken larger than `|Z|`,
since the equality `p[ms(μ, γ)] = ℝ \ S_μ` needs `γ ≥ |Z|⁺`. -/
theorem theorem5_3 [Countable V] (hl : IsLimWoodin l) {A : V} (hA : A ∈ HomLt l omega) :
    ∃ ψ, IsScale ψ A ∧ scaleRel ψ A ∈ HomLt l omega := by
  -- `γ₀ < δ₀ < δ₁ < δ₂ < l`
  obtain ⟨γ₀, hγ₀l, hγ₀⟩ := theorem3_7 hl
  obtain ⟨δ₀, hδ₀l, hγδ₀, hδ₀⟩ := hl.2 γ₀ hγ₀l
  obtain ⟨δ₁, hδ₁l, hδ₀₁, hδ₁⟩ := hl.2 δ₀ hδ₀l
  obtain ⟨δ₂, hδ₂l, hδ₁₂, hδ₂⟩ := hl.2 δ₁ hδ₁l
  obtain ⟨δ₃, hδ₃l, hδ₂₃, hδ₃⟩ := hl.2 δ₂ hδ₂l
  obtain ⟨δ₁', hδ₁', hδ₁₂'⟩ := Leftmost.exists_isPlus hδ₁.1
  obtain ⟨δ₂', hδ₂', hδ₂₃'⟩ := Leftmost.exists_isPlus hδ₂.1
  -- a homogeneity system of `δ₂⁺`-complete measures for the complement
  obtain ⟨Z, μ, hμ, hAμ⟩ := (mem_HomLt.1 (corollary3_4 hl hA).2.1).2 δ₂'
    (hl.1.1.trans (hδ₂₃' δ₃ hδ₃.1 hδ₂₃) hδ₃l)
  -- the strong limit cardinal `γ`
  have hωδ : omega ⊆ δ₂ := hδ₂.1.1.1.1.1 _ hδ₂.1.2.1
  obtain ⟨α₀, hα₀, h1, -, h2⟩ := Leftmost.exists_isOrd_not_leC Z hδ₂.1.1.1.1.succ isOrd_empty
  obtain ⟨γ, hγ, hs, hαγ, hcof⟩ := TowerFix.exists_strongLimit (leC_of_subset hωδ) hδ₂.1.1.1.1 hα₀
  have hδγ : δ₂ ∈ γ := hγ.1.trans (h1 _ (mem_succ.2 (.inr rfl))) hαγ
  have hγZ : ¬ γ ≼ᶜ Z := fun h => h2 ((leC_of_subset (hγ.1.1 _ hαγ)).trans h)
  have hωγ : omega ⊆ γ := fun z hz => hγ.1.trans (hωδ z hz) hδγ
  -- the tree `T` projects to the set
  have hB : IsOrd (msB omega Z μ γ) := isOrd_msB hγ.1 fun s hs' =>
    (hμ.isMeas hs').isMeas₁ (hδ₂'.1.1.trans hδ₂.1.2.1 hδ₂'.2.1)
  have hp : projM (ms omega Z μ γ) omega (rk (ms omega Z μ γ)) = A := by
    rw [Leftmost.projM_rk hB (Leftmost.isTr_ms omega Z μ γ), projM_ms hμ hγ.1 hγZ hωγ, ← hAμ]
    exact sdiff_sdiff_of_subset (mem_HomLt.1 hA).1
  have hU := isUBk_leftR hδ₂ hδ₂' hμ hγ hs hδγ hcof
  have hU' : IsUBk δ₁' omega (leftR (ms omega Z μ γ)) := by
    obtain ⟨Y, T, ⟨Z', U, h⟩, h3⟩ := hU
    exact ⟨Y, T, ⟨Z', U, h.mono (hδ₂.1.1.1.1.1 _ (hδ₁₂' δ₂ hδ₂.1 hδ₁₂))⟩, h3⟩
  refine ⟨leftN (ms omega Z μ γ) (rk (ms omega Z μ γ)), ?_, ?_⟩
  · have h3 := (isScale_leftmost (T := ms omega Z μ γ) (isOrd_rk (ms omega Z μ γ))).1
    rwa [hp] at h3
  · have h3 := mem_homLt_of_isUBk hl hγ₀ hδ₀ hγδ₀ hδ₁ hδ₀₁ hδ₁' hU'
    rwa [leftR, hp] at h3

end DerivedModel
