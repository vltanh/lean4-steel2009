module

public import DerivedModel.Section8.Lemma8_2
public import DerivedModel.Section9.Theorem9_1
public import DerivedModel.Section9.Theorem9_3Definable
public import DerivedModel.Section9.Theorem9_3Stages

/-!
# Derived models of `AD_ℝ`

Theorem 9.3 of J. R. Steel, *The derived model theorem*, with Corollary 9.5 and the consistency of
`AD_ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- The set `Hom*`, as an element of the derived model. -/
noncomputable def homstarM (G : Generic (levyCol l)) : DerivedM G := ⟨Homstar G, inL_right _ _⟩

/-- In the derived model, `Hom*` is the set of the Suslin and co-Suslin sets of reals. -/
theorem mem_homstarM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (A : DerivedM G) :
    A ∈ homstarM G ↔ A ⊆ Rl (DerivedM G) ∧ SCS A := by
  refine ((theorem7_1 hl G).2 A).trans ⟨?_, fun h => ⟨A, rfl, h⟩⟩
  rintro ⟨B, hB, h⟩
  obtain rfl := Subtype.ext hB
  exact h

/-- The derived model is `L(ℝ*, Hom*)` in its own sense. -/
theorem inL_homstarM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (z : DerivedM G) :
    InL (opair (Rl (DerivedM G)) (homstarM G)) z := by
  have h1 : opair (Rl (DerivedM G)) (homstarM G) = InL.base (opair (Rstar G) (Homstar G)) :=
    Subtype.ext (((InL.emb (opair (Rstar G) (Homstar G))).map_opair _ _).trans
      (congrArg (opair · _) (coe_Rl_derivedM hl G)))
  rw [h1]; exact InL.forall_base _ z

/-- The derived model satisfies `AD_ℝ` if and only if all its sets of reals are in `Hom*`.
(`text:adr-iff`) -/
theorem adr_derivedM_iff (hl : IsLimWoodin l) (G : Generic (levyCol l)) : ADR (DerivedM G) ↔
    ∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G := by
  rw [adr_iff_suslin (theorem7_1 hl G).1]
  refine ⟨fun h A hA => (mem_homstarM hl G A).2 ⟨hA, h A hA, h _ fun x hx => (mem_sdiff.1 hx).1⟩,
    fun h A hA => ((mem_homstarM hl G A).1 (h A hA)).2.1⟩

/-- If a set `B` of reals of the derived model is not in `Hom*`, then in the derived model every set
in `Hom*` is Wadge reducible to `B`, that is, a continuous preimage of `B`, and
`L(ℝ*, Hom*) = L(B, ℝ*)`. (`text:homstar-initial`) -/
theorem derivedM_eq_inL (hl : IsLimWoodin l) (G : Generic (levyCol l)) {B : DerivedM G}
    (hB : B ⊆ Rl (DerivedM G)) (hB' : (B : G.Ext) ∉ Homstar G) :
    (∀ A : DerivedM G, (A : G.Ext) ∈ Homstar G →
        ∃ f, IsCts f ∧ A = SetModel.pre (Rl (DerivedM G)) f B) ∧
      ∀ x : DerivedM G, InL (opair B (Rl (DerivedM G))) x :=
  have h := (theorem7_1 hl G).1
  ⟨fun _ hA => exists_pre_of_not_scs (mem_homstarM hl G) h.ad hB hB' hA,
    inL_of_not_scs (mem_homstarM hl G) h.ad h.dc (inL_homstarM hl G) hB hB'⟩

/-- **Corollary 9.5** (`cor:9.5`). In a derived model `L(ℝ*, Hom*)` every set of reals is in `Hom*`
if and only if for every `A ∈ Hom*`, every `Σ²₁(A)` set of reals is in `Hom*`. -/
theorem corollary9_5 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    (∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G) ↔
      ∀ A U : DerivedM G, (A : G.Ext) ∈ Homstar G → IsSigma21 A U → (U : G.Ext) ∈ Homstar G :=
  scs_iff_sigma21 (mem_homstarM hl G) (theorem7_1 hl G).1.ad (theorem7_1 hl G).1.dc (inL_homstarM hl G)

/-- **The main part of the proof of Theorem 9.3.** Let `l` be a limit of Woodin cardinals and of
`<l`-strong cardinals, and let `A ∈ Hom*`. Every `Σ²₁(A)` set `U` of reals of the derived model that
is Suslin in the derived model is in `Hom*`.

The set `U` is the projection of a tree `T` in the derived model. The tree is in `V[G ↾ α]` for some
`α < l` for which `V[G ↾ α]` has an `l`-absolutely complemented tree for `A`, and `V[G ↾ α]` is
taken as the ground model. By `mem_Homstar_of_collapseEq` the tree `T` is `l`-absolutely
complemented in `V[G ↾ α][g]`, for a filter `g` on `Col(ω, 2^(2^κ))` in the derived model, where `κ`
is `<l`-strong.

The paper proves the case `A = ∅`, in which the tree is in `V` because it is ordinal definable in
the derived model. It says that the general case is a relativization in which `V` is replaced by an
intermediate extension that has a tree for `A`. Every tree on an ordinal in the derived model
belongs to some `V[G ↾ α]` (`exists_tree_stage`), so no definability of `T` is needed. The paper
does not state that the `<l`-strong cardinals of `V` above `α` are `<l`-strong in `V[G ↾ α]`
(`IsLtStrong.ext`). -/
theorem mem_Homstar_of_suslin (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    (G : Generic (levyCol l)) {A U : DerivedM G} (hA : (A : G.Ext) ∈ Homstar G) (hU : IsSigma21 A U)
    (hUs : IsSuslin U) : (U : G.Ext) ∈ Homstar G := by
  let i := InL.emb (opair (Rstar G) (Homstar G))
  obtain ⟨φ, hφ⟩ := id hU
  obtain ⟨T, γ, hγ, hT, hUT⟩ := hUs
  obtain ⟨γ', h1⟩ := G.exists_eq_chk_of_isOrd (i.isOrd_iff.2 hγ)
  obtain ⟨α₁, hα₁, h2⟩ := exists_tree_stage hl.1 T.property (h1 ▸ i.isTreeOn hT)
  obtain ⟨K₁, hK₁⟩ := exists_isRestr G (hl.1.1.mem hα₁) (hl.1.1.1 _ hα₁)
  obtain ⟨T₁, hT₁⟩ := (IsImg.inExt_iff hK₁).1 h2
  -- a tree for `A`, and one model `V[G ↾ α]` that contains both trees
  obtain ⟨α₂, hα₂, K₂, hK₂, Y₂, S₂, hS₂, hAS⟩ := (mem_Homstar hl.1.1 G).1 hA
  obtain ⟨α, hα, h₁, h₂, K, hK⟩ := exists_later G hl.1.1 hα₁ hα₂
  have hT₂ : hK.emb (hK₁.step hK h₁ T₁) = i T := (hK₁.emb_step hK h₁ T₁).trans hT₁.symm
  have hγ₂ : hK.emb (K.chkEmb γ') = i γ := (hK.emb_chk γ').trans h1
  have hUT' : (U : G.Ext) = proj (hK.emb (hK₁.step hK h₁ T₁)) (hK.emb (K.chkEmb γ')) ∩ Rstar G := by
    refine SetModel.ext fun x => ?_
    rw [hT₂, hγ₂, mem_inter]
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := i.mem_map.1 hx
      have hy' := hUT ▸ hy
      exact ⟨(i.mem_proj_iff_of_ord hT (.of_ord hγ)).2 hy',
        (mem_Rl_derivedM_iff hl.1 G y).1 (mem_Rl.2 (mem_proj.1 hy').1)⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨y, rfl⟩ : ∃ y, i y = x := ⟨⟨x, (inL_left _ _).mem h4⟩, rfl⟩
      exact i.mem_iff.2 (hUT ▸ (i.mem_proj_iff_of_ord hT (.of_ord hγ)).1 h3)
  have hT₃ : IsTreeOn (hK₁.step hK h₁ T₁) (K.chkEmb γ') :=
    hK.emb.isTreeOn_iff.1 (by rw [hT₂, hγ₂]; exact i.isTreeOn hT)
  have hS := hS₂.step hl hα₂ hα hK₂ hK h₂
  rw [hUT']
  refine mem_Homstar_of_collapseEq hl hs hα hK hS hT₃
    (collapseEq_of_derivedM hl hα hK (let ⟨_, _, h3⟩ := hS; h3.left) ?_ hφ hT₃ hUT')
  rw [hK₂.emb_step hK h₂, hK₂.emb_step hK h₂]; exact hAS

/-- The case `A = ∅` of the main part of the proof of Theorem 9.3: every `Σ²₁` set of reals of the
derived model is in `Hom*`. By Lemma 8.2 the set has a `Σ²₁` scale in the derived model, and the
tree of the scale projects to it. -/
theorem mem_Homstar_of_isSigma21_empty (hl : IsLimWoodin l)
    (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) (G : Generic (levyCol l)) {U : DerivedM G}
    (hU : IsSigma21 ∅ U) : (U : G.Ext) ∈ Homstar G := by
  obtain ⟨hD, h71⟩ := theorem7_1 hl G
  obtain ⟨ψ, hψ, -, -⟩ := (derivedM_scaleProperty hl G).1 U hU
  have h0 : SCS (∅ : DerivedM G) := isOpenR_empty.scs
  exact mem_Homstar_of_suslin hl hs G ((h71 _).2 ⟨∅, rfl, h0.subset, h0⟩) hU
    ((scaleOn_scC hψ).isSuslin hD.dc.ccRl)

/-- Let `A ∈ Hom*`. Every `Σ²₁(A)` set of reals of the derived model is in `Hom*`, if `l` is a limit
of Woodin cardinals and of `<l`-strong cardinals.

For `A = ∅` this is `mem_Homstar_of_isSigma21_empty`.

Departure from the paper for `A ≠ ∅`: the paper takes the tree for the set from Lemma 8.2 for `A`,
and this lemma is false for general `A ∈ Hom*` (`derivedM_not_scaleProperty_countable`). The proof
needs only that the set is Suslin in the derived model. This is true: it follows from
`lemma8_2_relative`, for a homogeneity system `ν` with `A = S_ν` in the derived model, which exists
by Theorem 8.5. -/
theorem mem_Homstar_of_isSigma21 (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    (G : Generic (levyCol l)) {A U : DerivedM G} (hA : (A : G.Ext) ∈ Homstar G) (hU : IsSigma21 A U) :
    (U : G.Ext) ∈ Homstar G := by
  rcases eq_or_ne A ∅ with rfl | -
  · exact mem_Homstar_of_isSigma21_empty hl hs G hU
  obtain ⟨hD, h71⟩ := theorem7_1 hl G
  have hAs : SCS A := by
    obtain ⟨A', h1, -, h2⟩ := (h71 _).1 hA
    obtain rfl : A' = A := Subtype.ext h1
    exact h2
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := DerivedM G)
  obtain ⟨κ, TA, hκ, ⟨ν, hν⟩, hAν⟩ := (theorem8_5 hD.ad hD.dc hθ hAs.subset).2 hAs
  have hAν' : A = homS omega ν := hAν.trans hν.proj_eq
  obtain ⟨γ, T, hγ, hT, hUT, -⟩ :=
    (lemma8_2_relative hD (scsReflection_derivedM hl G) hθ hκ hν.sys).1 U (hAν' ▸ hU)
  exact mem_Homstar_of_suslin hl hs G hA hU ⟨T, γ, hγ, hT, hUT⟩

/-- **Theorem 9.3** (`thm:9.3`) (Woodin). Let `l` be a limit of Woodin cardinals and of `<l`-strong
cardinals. In a derived model `L(ℝ*, Hom*)` at `l` the sets of reals are the sets in `Hom*`, that
is, `P(ℝ*) ∩ L(ℝ*, Hom*) = Hom*`, and `L(ℝ*, Hom*)` satisfies `AD_ℝ`.

The sets in `Hom*` are sets of reals of the derived model by Theorem 7.1. By Corollary 9.5 it is
enough for the other inclusion that every `Σ²₁(A)` set of reals is in `Hom*`, for `A ∈ Hom*`
(`mem_Homstar_of_isSigma21`). The sets in `Hom*` are Suslin in the derived model by Theorem 7.1, so
`AD_ℝ` follows by Theorem 9.1. The departures from the paper are described at
`mem_Homstar_of_isSigma21` and `StrongAt.mem_proj_of_collapseEq`. -/
theorem theorem9_3 (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    (G : Generic (levyCol l)) :
    (∀ A : G.Ext, A ∈ Homstar G ↔ ∃ B : DerivedM G, (B : G.Ext) = A ∧ B ⊆ Rl (DerivedM G)) ∧
      ADR (DerivedM G) := by
  obtain ⟨hD, h71⟩ := theorem7_1 hl G
  have h := (corollary9_5 hl G).2 fun _ _ hA hU => mem_Homstar_of_isSigma21 hl hs G hA hU
  refine ⟨fun A => ⟨fun hA => ?_, ?_⟩, theorem9_1 hD.ad fun A hA => ((mem_homstarM hl G A).1 (h A hA)).2.1⟩
  · obtain ⟨B, h1, h2, -⟩ := (h71 A).1 hA
    exact ⟨B, h1, h2⟩
  · rintro ⟨B, rfl, hB⟩
    exact h B hB

/-- The consequence of Theorem 9.3 for the consistency strength of `AD_ℝ`, in the form for countable
models: a countable model of ZFC with a limit of Woodin cardinals and of `<l`-strong cardinals gives
a countable model of `ZF + AD_ℝ`. The statement that the consistency of the first theory implies the
consistency of the second one follows by the completeness theorem and the theorem of Löwenheim and
Skolem. (`text:consistency-adr`) -/
theorem exists_model_adr (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZF W), Countable W ∧ ADR W := by
  obtain ⟨p, hp⟩ := (levyCol l).isPoset.1
  obtain ⟨G, -⟩ := exists_generic (levyCol l) hp
  exact ⟨DerivedM G, inferInstance, inferInstance, inferInstance, (theorem9_3 hl hs G).2⟩

end DerivedModel
