module

public import DerivedModel.Section7.Theorem7_2Inner

/-!
# The Suslin and co-Suslin sets of a model of `AD⁺` in terms of one Suslin set

Let `V` be a model of `AD⁺` with a set `E` of reals that is not Suslin.

* `leSt X φ`: the relation `x ≤* y` of a norm `φ` on `X`.
* `exists_normBound`: there is an ordinal below `Θ` that contains the lengths of the norms `φ` such
  that `≤*` is Wadge reducible to a given set of reals.
* `ADPlus.exists_suslinTop`: there is a set `F` of reals such that `L(F, ℝ)` satisfies `AD` and
  dependent choice and has a largest class of Suslin sets, whose complete set `X` is Suslin in `V`
  and whose complement is not Suslin in `V`.
* `exists_pre_of_isSuslin`: a Suslin set of reals is a continuous preimage of every set of reals
  whose complement is not Suslin.
* `scs_iff_of_submodel`: let `W` be a submodel with the reals of `V` and with a Suslin set `X` whose
  complement is not Suslin in `V`. Then the Suslin and co-Suslin sets of reals of `V` are the images
  of those of `W`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The relation of a norm -/

section LeSt

variable {V : Type u} [L.Structure V] [IsZF V] {X X' φ φ' δ δ' E θ x y : V}

/-- The set of the reals that code `x`, `y` with `x ≤* y` for the norm `φ` on `X`: `x` is in `X`,
and `y` is not in `X` or `φ(x) ≤ φ(y)`. -/
noncomputable def leSt (X φ : V) : V :=
  sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ⊆ app φ (odd w))

@[defn] protected theorem DT.leSt {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => leSt (f c) (g c) := by unfold DerivedModel.leSt; prove_def

theorem leSt_subset (X φ : V) : leSt X φ ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

theorem jn_mem_leSt (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    jn x y ∈ leSt X φ ↔ x ∈ X ∧ (y ∉ X ∨ app φ x ⊆ app φ y) := by
  rw [leSt, mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]

/-- A norm is determined by its relation `≤*`. -/
theorem leSt_unique (hX : X ⊆ Rl V) (hX' : X' ⊆ Rl V) (h : IsNm X φ δ) (h' : IsNm X' φ' δ')
    (he : leSt X φ = leSt X' φ') : X = X' ∧ φ = φ' ∧ δ = δ' := by
  have h1 : ∀ {X φ x : V}, x ∈ Rl V → (jn x x ∈ leSt X φ ↔ x ∈ X) := fun hx => by
    rw [jn_mem_leSt hx hx]; exact ⟨fun h => h.1, fun h => ⟨h, .inr (Subset.refl _)⟩⟩
  obtain rfl : X = X' := SetModel.ext fun x =>
    ⟨fun hx => (h1 (hX x hx)).1 (he ▸ (h1 (hX x hx)).2 hx),
      fun hx => (h1 (hX' x hx)).1 (he ▸ (h1 (hX' x hx)).2 hx)⟩
  refine ⟨rfl, h.unique h' fun x y hx hy => ?_⟩
  have h2 : ∀ φ, jn x y ∈ leSt X φ ↔ app φ x ⊆ app φ y := fun φ => by
    rw [jn_mem_leSt (hX x hx) (hX y hy), and_iff_right hx]
    exact or_iff_right (not_not_intro hy)
  rw [← h2, he, h2]

/-- **The lengths of the norms whose relation is Wadge reducible to a set of reals are bounded below
`Θ`.** Wadge reducibility `WLe A E` allows the complement: `A` is a continuous preimage of `E` or of
the complement of `E`. -/
theorem exists_normBound (hE : E ⊆ Rl V) (hθ : IsTheta θ) :
    ∃ β, β ∈ θ ∧ ∀ X φ δ, X ⊆ Rl V → IsNm X φ δ → WLe (leSt X φ) E → δ ⊆ β := by
  obtain ⟨B, hB⟩ : ∃ B, B = sep θ fun γ => ∃ X φ δ, X ⊆ Rl V ∧ IsNm X φ δ ∧ WLe (leSt X φ) E ∧ γ ∈ δ :=
    ⟨_, rfl⟩
  have hBm : ∀ γ, γ ∈ B ↔ γ ∈ θ ∧ ∃ X φ δ, X ⊆ Rl V ∧ IsNm X φ δ ∧ WLe (leSt X φ) E ∧ γ ∈ δ :=
    fun γ => by rw [hB, mem_sep]
  have hsub : ∀ X φ δ, X ⊆ Rl V → IsNm X φ δ → WLe (leSt X φ) E → δ ⊆ B := fun X φ δ hX hφ hW γ hγ => by
    refine (hBm γ).2 ⟨?_, X, φ, δ, hX, hφ, hW, hγ⟩
    obtain ⟨x, hx, -⟩ := hφ.2.2 γ hγ
    have hI : IsImR δ := isImR_Rl.of_subset hX ⟨x, hx⟩ |>.image (F := app φ)
      (fun x hx => hφ.2.1.app_mem hx) hφ.2.2
    exact hθ.1.trans hγ (hθ.mem_of_isImR hφ.1 hI)
  have hBO : IsOrd B := ⟨fun γ hγ ζ hζ => by
    obtain ⟨hγθ, X, φ, δ, hX, hφ, hW, h⟩ := (hBm γ).1 hγ
    exact (hBm ζ).2 ⟨hθ.1.trans hζ hγθ, X, φ, δ, hX, hφ, hW, hφ.1.trans hζ h⟩,
    fun γ hγ => (hθ.1.mem ((hBm γ).1 hγ).1).1⟩
  refine ⟨B, (hθ.2 B).2 ⟨hBO, ?_⟩, hsub⟩
  rcases eq_or_ne B ∅ with h0 | h0
  · exact .inl h0
  refine .inr (((isImR_wLe hE).prod isImR_Rl).of_cover (nonempty_iff.1 h0)
    (F := fun p => lst fun γ => ∃ X φ δ, X ⊆ Rl V ∧ IsNm X φ δ ∧ pfst p = leSt X φ ∧ psnd p ∈ X ∧
      γ = app φ (psnd p)) fun γ hγ => ?_)
  obtain ⟨hγθ, X, φ, δ, hX, hφ, hW, h⟩ := (hBm γ).1 hγ
  obtain ⟨x, hx, rfl⟩ := hφ.2.2 γ h
  refine ⟨opair (leSt X φ) x, opair_mem_prod.2 ⟨(mem_sep).2 ⟨mem_power.2 (leSt_subset _ _), hW⟩, hX x hx⟩, ?_⟩
  have key : ∀ γ, (∃ X' φ' δ', X' ⊆ Rl V ∧ IsNm X' φ' δ' ∧ pfst (opair (leSt X φ) x) = leSt X' φ' ∧
      psnd (opair (leSt X φ) x) ∈ X' ∧ γ = app φ' (psnd (opair (leSt X φ) x))) → γ = app φ x := by
    rintro γ ⟨X', φ', δ', hX', hφ', h1, h2, rfl⟩
    rw [pfst_opair] at h1
    obtain ⟨rfl, rfl, rfl⟩ := leSt_unique hX hX' hφ hφ' h1
    rw [psnd_opair]
  refine Eq.symm <| (lst_eq_iff (P := fun γ => ∃ X' φ' δ', X' ⊆ Rl V ∧ IsNm X' φ' δ' ∧
    pfst (opair (leSt X φ) x) = leSt X' φ' ∧ psnd (opair (leSt X φ) x) ∈ X' ∧
    γ = app φ' (psnd (opair (leSt X φ) x)))).2 (.inl ⟨hφ.isOrd_app hx, ⟨X, φ, δ, hX, hφ,
      by rw [pfst_opair], by rw [psnd_opair]; exact hx, by rw [psnd_opair]⟩, fun γ hγ hγ' => ?_⟩)
  exact mem_irrefl _ (key γ hγ' ▸ hγ)

end LeSt

/-! ### Suslin sets of a submodel with the same reals -/

section Submodel

variable {W V : Type u} [L.Structure W] [L.Structure V] [IsZF W] [IsZF V] {e : EndEmb W V}

theorem isSuslin_map (hR : e (Rl W) = Rl V) {B : W} (hB : IsSuslin B) : IsSuslin (e B) :=
  let ⟨T, α, hα, hT, h⟩ := hB
  ⟨e T, e α, e.isOrd_iff.2 hα, e.isTreeOn hT, by rw [h, e.map_proj hR hT hα]⟩

theorem map_leSt (hR : e (Rl W) = Rl V) (X φ : W) : e (leSt X φ) = leSt (e X) (e φ) := by
  rw [leSt, leSt, ← hR]
  exact e.map_sep fun w _ => by
    rw [← e.map_evn, ← e.map_odd, e.mem_iff, e.mem_iff, ← e.map_app, ← e.map_app, e.subset_iff]

/-- A set of reals of the submodel that is the projection of a tree on an ordinal `κ` of `V` that is
contained in an ordinal below the `Θ` of the submodel is Suslin in the submodel. -/
theorem isSuslin_of_isSus (hR : e (Rl W) = Rl V) (hA : AD V) {κ' : V} {κ B : W} (hκ : IsOrd κ)
    (hI : IsImR κ) (hω : omega ⊆ κ) (hκ' : κ' ⊆ e κ) (h : IsSus κ' (e B)) : IsSuslin B :=
  ((EndEmb.isSus_iff_of_AD hR hA hκ hI hω).1 (h.mono (leC_of_subset hκ'))).isSuslin hκ

end Submodel

/-! ### The choice of the inner model -/

section Choice

variable {V : Type u} [L.Structure V] [IsZF V] {E : V}

/-- **The inner model with a largest Suslin class.** Let `V` be a model of `AD⁺` with a set of reals
that is not Suslin. There is a set `F` of reals such that `L(F, ℝ)` satisfies `AD` and dependent
choice, and its Suslin sets have a largest class with a complete set `X` that is Suslin in `V`,
while `ℝ \ X` is not Suslin in `V`. -/
theorem ADPlus.exists_suslinTop (h : ADPlus V) (hE : E ⊆ Rl V) (hn : ¬ IsSuslin E) :
    ∃ F, F ⊆ Rl V ∧ AD (classSub (InL (opair F (Rl V)))) ∧ DC (classSub (InL (opair F (Rl V)))) ∧
      ∃ S : SuslinTop (classSub (InL (opair F (Rl V)))), IsSuslin (InL.emb (opair F (Rl V)) S.X) ∧
        ¬ IsSuslin (Rl V \ InL.emb (opair F (Rl V)) S.X) := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  obtain ⟨β, hβ, hβ'⟩ := exists_normBound hE hθ
  -- the first model
  obtain ⟨F₀, hF₀, hA₀, hD₀, hO₀, -, ⟨E₀, hE₀, hE₀'⟩, κ₀, hκ₀, hω₀, hI₀, hβ₀⟩ :=
    h.exists_inner hE hE hθ hβ
  have hR₀ := InL.emb_Rl F₀
  obtain ⟨S₀⟩ := nonempty_suslinTop_of_ordDet hA₀ hD₀ hO₀
    ⟨E₀, hE₀, fun h1 => hn (by rw [← hE₀']; exact isSuslin_map hR₀ h1)⟩
  have hX : ∀ {F : V} (S : SuslinTop (classSub (InL (opair F (Rl V))))),
      IsSuslin (InL.emb (opair F (Rl V)) S.X) := fun S =>
    isSuslin_map (InL.emb_Rl _) ⟨_, _, S.reg.1.1, S.tree, S.proj_eq⟩
  by_cases h1 : IsSuslin (Rl V \ InL.emb (opair F₀ (Rl V)) S₀.X)
  swap
  · exact ⟨F₀, hF₀, hA₀, hD₀, S₀, hX S₀, h1⟩
  -- the second model
  obtain ⟨κ', T', hκ', hω', hT', hTe⟩ := h1.exists_tree_lt_theta hθ
  obtain ⟨F₁, hF₁, hA₁, hD₁, hO₁, ⟨C, hC⟩, ⟨E₁, hE₁, hE₁'⟩, κ₁, hκ₁, hω₁, hI₁, hβ₁⟩ :=
    h.exists_inner (D := Rl V \ InL.emb (opair F₀ (Rl V)) S₀.X) (fun z hz => (mem_sdiff.1 hz).1) hE hθ hκ'
  have hR₁ := InL.emb_Rl F₁
  obtain ⟨S₁⟩ := nonempty_suslinTop_of_ordDet hA₁ hD₁ hO₁
    ⟨E₁, hE₁, fun h1 => hn (by rw [← hE₁']; exact isSuslin_map hR₁ h1)⟩
  refine ⟨F₁, hF₁, hA₁, hD₁, S₁, hX S₁, fun h2 => ?_⟩
  have hCs : IsSuslin C := isSuslin_of_isSus hR₁ h.ad hκ₁ hI₁ hω₁ hβ₁ (by rw [hC]; exact ⟨T', hT', hTe⟩)
  obtain ⟨f, hf, hCf⟩ := S₁.complete C hCs
  have hXs : InL.emb (opair F₁ (Rl V)) S₁.X ⊆ Rl V := by
    have h2 := (InL.emb (opair F₁ (Rl V))).subset_iff.2 S₁.sub
    rwa [hR₁] at h2
  have hnm := (InL.emb (opair F₁ (Rl V))).isNm_iff.2 S₁.norm
  -- the relation of the norm is not reducible to `E`
  have h3 : ¬ WLe (leSt (InL.emb (opair F₁ (Rl V)) S₁.X) (InL.emb (opair F₁ (Rl V)) S₁.φ)) E := fun h3 => by
    have hδ := Subset.trans (hβ' _ _ _ hXs hnm h3) hβ₀
    have hsX : IsSus (InL.emb (opair F₁ (Rl V)) S₁.δ) (InL.emb (opair F₁ (Rl V)) S₁.X) :=
      ⟨_, (InL.emb _).isTreeOn S₁.tree, by
        conv_lhs => rw [S₁.proj_eq]
        exact (InL.emb _).map_proj hR₁ S₁.tree S₁.reg.1.1⟩
    -- the complete set belongs to the first model
    obtain ⟨g, hg, hg'⟩ := EndEmb.exists_isCts _ hR₀ (((InL.emb _).isCts_iff hR₁).2 hf)
    obtain ⟨T, hT, hTe⟩ := hsX.mono (leC_of_subset hδ)
    obtain ⟨T, hT', rfl⟩ := EndEmb.exists_eq_of_isTreeOn hR₀ h.ad hκ₀ hI₀ hω₀ hT
    have h4 : InL.emb (opair F₀ (Rl V)) (Rl _ \ S₀.X) =
        InL.emb (opair F₀ (Rl V)) (SetModel.pre (Rl _) g (proj T κ₀)) := by
      rw [EndEmb.map_sdiff, hR₀, EndEmb.map_pre, EndEmb.map_proj _ hR₀ hT' hκ₀, ← hTe, hR₀, hg', ← hC, hCf,
        EndEmb.map_pre, hR₁]
    exact S₀.not_sus ((InL.emb _).inj h4 ▸ IsSuslin.pre ⟨T, κ₀, hκ₀, hT', rfl⟩ hg)
  rcases h.ad.wadge (leSt_subset (InL.emb (opair F₁ (Rl V)) S₁.X) (InL.emb (opair F₁ (Rl V)) S₁.φ)) hE
    with ⟨f, hf, h4⟩ | ⟨f, hf, h4⟩
  · exact h3 ⟨f, hf, .inl h4⟩
  obtain ⟨g, hg, h5⟩ := S₁.complete (leSt S₁.X S₁.φ) S₁.le_sus
  refine hn (h4 ▸ IsSuslin.pre ?_ hf)
  have h6 : Rl V \ leSt (InL.emb (opair F₁ (Rl V)) S₁.X) (InL.emb (opair F₁ (Rl V)) S₁.φ) =
      SetModel.pre (Rl V) (InL.emb (opair F₁ (Rl V)) g) (Rl V \ InL.emb (opair F₁ (Rl V)) S₁.X) := by
    rw [← map_leSt hR₁, h5, EndEmb.map_pre, hR₁]
    refine SetModel.ext fun x => ?_
    rw [mem_sdiff, mem_pre, mem_pre, mem_sdiff]
    exact and_congr_right fun hx => by
      rw [and_iff_right hx, and_iff_right ((((InL.emb _).isCts_iff hR₁).2 hg).1.app_mem hx)]
  rw [h6]
  exact h2.pre (((InL.emb _).isCts_iff hR₁).2 hg)

end Choice

/-! ### The Suslin and co-Suslin sets -/

section SCSets

variable {W V : Type u} [L.Structure W] [L.Structure V] [IsZF W] [IsZF V] {e : EndEmb W V}

/-- A Suslin set is a continuous preimage of every set of reals whose complement is not Suslin. -/
theorem exists_pre_of_isSuslin (hA : AD V) {X B : V} (hX : X ⊆ Rl V) (hn : ¬ IsSuslin (Rl V \ X))
    (hB : IsSuslin B) (hB' : B ⊆ Rl V) : ∃ f, IsCts f ∧ B = SetModel.pre (Rl V) f X := by
  refine (hA.wadge hB' hX).resolve_right fun ⟨f, hf, h⟩ => hn ?_
  have h1 : Rl V \ X = SetModel.pre (Rl V) f B := SetModel.ext fun x => by
    rw [mem_sdiff, mem_pre]
    refine and_congr_right fun hx => ?_
    rw [h, mem_pre, mem_sdiff, and_iff_right hx, and_iff_right (hf.1.app_mem hx), not_not]
  exact h1 ▸ hB.pre hf

/-- **The Suslin and co-Suslin sets of `V` are those of the submodel.** Let `W` be a submodel with
the same reals and a Suslin set `X` such that `ℝ \ X` is not Suslin in `V`. A set of reals of `V` is
Suslin and co-Suslin if and only if it is the image of a set of `W` that is Suslin and co-Suslin in
`W`. -/
theorem scs_iff_of_submodel (hR : e (Rl W) = Rl V) (hA : AD V) {X : W} (hX : IsSuslin X)
    (hn : ¬ IsSuslin (Rl V \ e X)) {B : V} : SCS B ↔ ∃ B' : W, SCS B' ∧ e B' = B := by
  constructor
  · intro hB
    have hXs : e X ⊆ Rl V := hR ▸ e.subset_iff.2 hX.subset
    obtain ⟨f, hf, h1⟩ := exists_pre_of_isSuslin hA hXs hn hB.1 hB.1.subset
    obtain ⟨g, hg, h2⟩ := exists_pre_of_isSuslin hA hXs hn hB.2 hB.2.subset
    obtain ⟨f, hf', rfl⟩ := EndEmb.exists_isCts _ hR hf
    obtain ⟨g, hg', rfl⟩ := EndEmb.exists_isCts _ hR hg
    have h3 : e (SetModel.pre (Rl W) f X) = B := by rw [e.map_pre, hR, h1]
    refine ⟨_, ⟨hX.pre hf', ?_⟩, h3⟩
    have h4 : Rl W \ SetModel.pre (Rl W) f X = SetModel.pre (Rl W) g X :=
      e.inj (by rw [e.map_sdiff, h3, e.map_pre, hR, h2])
    exact h4 ▸ hX.pre hg'
  · rintro ⟨B, hB, rfl⟩
    refine ⟨isSuslin_map hR hB.1, ?_⟩
    have h1 := isSuslin_map hR hB.2
    rwa [e.map_sdiff, hR] at h1

/-- The set of the Suslin and co-Suslin sets of `V` is the image of the one of the submodel. -/
theorem map_scsC_of_submodel (hR : e (Rl W) = Rl V) (hA : AD V) {X : W} (hX : IsSuslin X)
    (hn : ¬ IsSuslin (Rl V \ e X)) {Γ : V} (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl V ∧ SCS A) : e (scsC W) = Γ :=
  SetModel.ext fun B => by
    rw [hΓ, e.mem_map, scs_iff_of_submodel hR hA hX hn]
    constructor
    · rintro ⟨B, hB, rfl⟩
      have h1 := mem_scsC.1 hB
      exact ⟨hR ▸ e.subset_iff.2 h1.subset, B, h1, rfl⟩
    · rintro ⟨-, B, hB, rfl⟩; exact ⟨B, mem_scsC.2 hB, rfl⟩

end SCSets

end DerivedModel
