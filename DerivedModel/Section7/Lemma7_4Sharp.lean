module

public import DerivedModel.Basic.Sharp
public import DerivedModel.Section7.Lemma7_4Models
public import DerivedModel.Section7.ReflectionParameters

/-!
# Lemma 7.4, Case 2: Claims 1 and 2

The first part of Case 2 of the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*
(p. 312 to 313).

* `Case2 φ A'`: the hypothesis of Case 2. There is a `φ`-witness for `A'` in the derived model, and
  there is none in the models `L(C, ℝ*)`, `C ∈ Hom*`.
* `EndEmb.exists_wLe_min`: a transitive submodel whose Wadge order is a well-order has a least
  element in every nonempty family of sets of reals, also in a family that does not belong to the
  submodel.
* `Case2.exists_not_inL`: for every `C ∈ Hom*` there is a set in `Hom*` that is not in `L(C, ℝ*)`.
* `claim7_4_1`: Claim 1, `Hom*` is closed under sharps.
* `IsBStar H A A'`: the set `A'` is `A*`, for `A ∈ Hom_{<l}` of the ground model.
* `claim7_4_2`: Claim 2, `Hom_{<l}` is closed under sharps.
* `Case2.no_witness`: for `C ∈ Hom_{<l}`, the model `L(ℝ, {A : A <_w C})` has no `φ`-witness. This
  is the end of the proof of Claim 3, which is used for Claim 4 too.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Least elements in the Wadge order of a submodel -/

section Least

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

/-- Two models with the same reals have the same notion of a set of reals. -/
theorem subset_Rl_iff_of_emb (e : EndEmb W U) (hR : e (Rl W) = Rl U) {B : W} : e B ⊆ Rl U ↔ B ⊆ Rl W := by
  rw [← hR, e.subset_iff]

/-- **Least elements.** Let the Wadge order of `W` be a well-order, and let `S` be a set of the
larger model `U`. If some set of reals of `W` belongs to `S`, then there is a least one in the Wadge
order of `W`. -/
theorem exists_wLe_min (e : EndEmb W U) (h : IsWadgeWo W) {S : U} {A : W} (hA : A ⊆ Rl W) (hS : e A ∈ S) :
    ∃ A', A' ⊆ Rl W ∧ e A' ∈ S ∧ ∀ B, B ⊆ Rl W → e B ∈ S → WLe A' B := by
  obtain ⟨c, P, hW, -⟩ := exists_wkOn h hA
  by_cases h0 : ∃ B, B ∈ P ∧ e B ∈ S
  · obtain ⟨B, hB, hBS⟩ := h0
    obtain ⟨β, -, ⟨B', hB', h1, rfl⟩, h2⟩ := (e.isOrd_iff.2 (isOrd_wr B)).exists_least
      (P := fun β => ∃ B, B ∈ e P ∧ B ∈ S ∧ app (e c) B = β)
      ⟨e B, e.mem_iff.2 hB, hBS, by rw [← e.map_app, hW.app_eq h hB]⟩
    obtain ⟨A', hA', rfl⟩ := e.mem_map.1 hB'
    have hA'R := hW.1.2.1 _ hA'
    refine ⟨A', hA'R, h1, fun D hD hDS => by_contra fun h3 => ?_⟩
    have h4 : wr D ∈ wr A' := (h.wr_mem_iff hD hA'R).2 h3
    have h5 : D ∈ P := (hW.mem_iff h hD).2 ((isOrd_wr A).trans h4 ((hW.mem_iff h hA'R).1 hA'))
    refine h2 (app (e c) (e D)) ?_ ⟨e D, e.mem_iff.2 h5, hDS, rfl⟩
    rw [← e.map_app, ← e.map_app, e.mem_iff, hW.app_eq h h5, hW.app_eq h hA']
    exact h4
  · refine ⟨A, hA, hS, fun D hD hDS => by_contra fun h3 => h0 ⟨D, (hW.mem_iff h hD).2 ?_, hDS⟩⟩
    exact (h.wr_mem_iff hD hA).2 h3

end Least

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {φ : (LP 2).BoundedFormula Empty 0}

/-! ### The hypothesis of Case 2 -/

/-- **The hypothesis of Case 2** of the proof of Lemma 7.4: there is a `φ`-witness for `A'` in the
derived model, and there is no `φ`-witness in the models `L(C, ℝ*)`, `C ∈ Hom*`. -/
structure Case2 (φ : (LP 2).BoundedFormula Empty 0) (A' : DerivedM G) : Prop where
  wit : ∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSat ![A', B] φ ![]
  not_wit : ∀ C B : DerivedM G, (C : G.Ext) ∈ Homstar G → InL (opair C (Rl (DerivedM G))) B →
    B ⊆ Rl (DerivedM G) → ¬ HCSat ![A', B] φ ![]

/-- The set `Hom*`, as an element of the derived model. -/
noncomputable def homD (G : Generic (levyCol l)) : DerivedM G := ⟨Homstar G, inL_right _ _⟩

omit [Countable V] in
theorem mem_homD {A : DerivedM G} : A ∈ homD G ↔ (A : G.Ext) ∈ Homstar G := SetModel.coe_mem_coe.symm

/-- Every set of the derived model is in `L(ℝ, Hom*)`, computed in the derived model. -/
theorem inL_homD (hl : IsLimWoodin l) (x : DerivedM G) : InL (opair (Rl (DerivedM G)) (homD G)) x := by
  have h1 : opair (Rl (DerivedM G)) (homD G) = InL.base (opair (Rstar G) (Homstar G)) :=
    (InL.emb (opair (Rstar G) (Homstar G))).inj (by
      rw [EndEmb.map_opair]
      exact congrArg (opair · (Homstar G)) (coe_Rl_derivedM hl G))
  rw [h1]
  exact InL.forall_base _ x

variable {A' C : DerivedM G}

/-- **Sets outside `L(C, ℝ*)`.** In Case 2, for every `C ∈ Hom*` there is a set in `Hom*` that is
not in `L(C, ℝ*)`. The proof of Claim 1 in the paper begins with such a set, and does not argue that
there is one.

If `Hom* ⊆ L(C, ℝ*)`, then `Hom* ∈ L(C, ℝ*)`: either `Hom*` is the family of all sets of reals of
`L(C, ℝ*)`, or there is a set `E` that is least in the Wadge order of `L(C, ℝ*)` among the sets
outside `Hom*`, and then `Hom*` consists of the sets `B` with `¬ E ≤_w B`. So the derived model is
contained in `L(C, ℝ*)`, which has no `φ`-witness. -/
theorem Case2.exists_not_inL (hl : IsLimWoodin l) (h : Case2 φ A') (hC : (C : G.Ext) ∈ Homstar G) :
    ∃ D : DerivedM G, (D : G.Ext) ∈ Homstar G ∧ ¬ InL (opair C (Rl (DerivedM G))) D := by
  by_contra hcon
  have h1 : ∀ D : DerivedM G, (D : G.Ext) ∈ Homstar G → InL (opair C (Rl (DerivedM G))) D := fun D hD =>
    by_contra fun h2 => hcon ⟨D, hD, h2⟩
  let e := InL.emb (opair C (Rl (DerivedM G)))
  have hR : e (Rl (LCD C)) = Rl (DerivedM G) := emb_Rl_LCD C
  have hw : IsWadgeWo (LCD C) := (ad_LCD hl hC).isWadgeWo (dcon_LCD hl hC)
  have hsub : ∀ B : LCD C, e B ⊆ Rl (DerivedM G) ↔ B ⊆ Rl (LCD C) := fun B => subset_Rl_iff_of_emb e hR
  have hval : ∀ D : DerivedM G, D ∈ homD G → ∃ B : LCD C, e B = D ∧ B ⊆ Rl (LCD C) := fun D hD =>
    ⟨⟨D, h1 D (mem_homD.1 hD)⟩, rfl, (hsub _).1 (subset_Rl_of_mem_Homstar hl (mem_homD.1 hD))⟩
  -- `Hom*` belongs to `L(C, ℝ*)`
  have h2 : ∃ S : LCD C, e S = homD G := by
    by_cases h3 : ∃ A : LCD C, A ⊆ Rl (LCD C) ∧ e A ∉ homD G
    · obtain ⟨A, hA, h4⟩ := h3
      obtain ⟨S, hS⟩ : ∃ S : DerivedM G, ∀ B, B ∈ S ↔ B ⊆ Rl (DerivedM G) ∧ B ∉ homD G :=
        ⟨sep (power (Rl (DerivedM G))) fun B => B ∉ homD G, fun B => by rw [mem_sep, mem_power]⟩
      obtain ⟨E, hE, h5, h6⟩ := exists_wLe_min e hw (S := S) hA ((hS _).2 ⟨(hsub A).2 hA, h4⟩)
      obtain ⟨T, hT⟩ : ∃ T : LCD C, ∀ B, B ∈ T ↔ B ⊆ Rl (LCD C) ∧ ¬ WLe E B :=
        ⟨sep (power (Rl (LCD C))) fun B => ¬ WLe E B, fun B => by rw [mem_sep, mem_power]⟩
      refine ⟨T, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · obtain ⟨B, hB, rfl⟩ := e.mem_map.1 hx
        obtain ⟨h7, h8⟩ := (hT B).1 hB
        exact by_contra fun h9 => h8 (h6 B h7 ((hS _).2 ⟨(hsub B).2 h7, h9⟩))
      · obtain ⟨B, rfl, hB⟩ := hval x hx
        exact e.mem_iff.2 ((hT B).2 ⟨hB, fun h8 => ((hS _).1 h5).2
          (mem_homD.2 (mem_Homstar_of_wLe hl (mem_homD.1 hx) ((e.wLe_iff hR).2 h8)))⟩)
    · refine ⟨power (Rl (LCD C)), SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · obtain ⟨B, hB, rfl⟩ := e.mem_map.1 hx
        exact by_contra fun h4 => h3 ⟨B, mem_power.1 hB, h4⟩
      · obtain ⟨B, rfl, hB⟩ := hval x hx
        exact e.mem_iff.2 (mem_power.2 hB)
  -- the derived model is contained in `L(C, ℝ*)`
  obtain ⟨S, hS⟩ := h2
  obtain ⟨B, hB, h3⟩ := h.wit
  have h4 : InL (opair C (Rl (DerivedM G))) (homD G) := hS ▸ S.property
  exact h.not_wit C B hC (InL.trans (InL.opair_mem (inL_right _ _) h4) (inL_homD hl B)) hB h3

/-! ### Claim 1 -/

/-- The formula over `(HC, ∈, C, B)` that says that `B` is the sharp of `C`. -/
noncomputable def shpF : (LP 2).BoundedFormula Empty 0 := exists_formula_isSharp.{u}.choose

theorem hcSat_shpF_iff {W : Type u} [L.Structure W] [IsZF W] {C B : W} (hdc : DCon (Rl W)) (hC : C ⊆ Rl W)
    (hB : B ⊆ Rl W) : HCSat ![C, B] shpF.{u} ![] ↔ IsSharp C B :=
  exists_formula_isSharp.{u}.choose_spec ⟨W⟩ C B hdc hC hB

/-- **Claim 1** in the proof of Lemma 7.4 (p. 313): "for all `C ∈ Hom*`, `C^#` exists and
`C^# ∈ Hom*`". The last clause says that `C^#` satisfies the formula over `(HC*, ∈, C, C^#)` that
defines the sharp, which Claim 2 uses.

The proof is the one of the paper. Take `D ∈ Hom*` outside `L(C, ℝ*)`. Then `D` is not Wadge
reducible to `C`, so `C ≤_w D` and `C ∈ L(D, ℝ*)`. This model satisfies `AD` and dependent choice
for the reals, so `C^#` exists there. The model has all the ordinals and all the reals of the
derived model, so it is correct about sharps, and `C^# ≤_w D`.

Two remarks on the printed proof. It has "let `D ∈ Hom*` be such that `C ∉ L(D, ℝ*)`", which is a
misprint: the argument needs `D ∉ L(C, ℝ*)`. And it does not say why there is such a set `D`. This
is `Case2.exists_not_inL`: if `Hom*` were contained in `L(C, ℝ*)`, then it would be an element of
this model, as an initial segment of its Wadge order. So the derived model would be contained in
`L(C, ℝ*)`, against the hypothesis of Case 2. -/
theorem claim7_4_1 (hl : IsLimWoodin l) (h : Case2 φ A') (hC : (C : G.Ext) ∈ Homstar G) :
    ∃ B : DerivedM G, (B : G.Ext) ∈ Homstar G ∧ IsSharp C B ∧ HCSat ![C, B] shpF.{u} ![] := by
  obtain ⟨D, hD, h1⟩ := h.exists_not_inL hl hC
  -- the set `C` is Wadge reducible to `D`
  have h2 : WLe C D := (homstar_wLe_total hl hC hD).resolve_right fun h2 => by
    obtain ⟨c, hc, -, rfl⟩ := h2.exists_rd
    obtain ⟨c, rfl⟩ := InL.exists_real C hc
    have h3 := (rd (InL.set C) c).property
    rw [show ((rd (InL.set C) c : LCD C) : DerivedM G) = _ from
      (InL.emb (opair C (Rl (DerivedM G)))).map_rd (emb_Rl_LCD C) _ _] at h3
    exact h1 h3
  let e := InL.emb (opair D (Rl (DerivedM G)))
  have hR : e (Rl (LCD D)) = Rl (DerivedM G) := emb_Rl_LCD D
  have hAD := ad_LCD hl hD
  have hdc := dcon_LCD hl hD
  obtain ⟨C₀, hC₀, hCR⟩ : ∃ C₀ : LCD D, e C₀ = C ∧ C₀ ⊆ Rl (LCD D) := by
    obtain ⟨c, hc, -, rfl⟩ := h2.exists_rd
    obtain ⟨c, rfl⟩ := InL.exists_real D hc
    exact ⟨rd (InL.set D) c, e.map_rd hR _ _, rd_subset _ _⟩
  let D₀ : LCD D := InL.set D
  have hDR : D₀ ⊆ Rl (LCD D) := (subset_Rl_iff_of_emb e hR).1 (subset_Rl_of_mem_Homstar hl hD)
  have h4 : ¬ InL (opair C₀ (Rl (LCD D))) D₀ := fun h5 => h1 (by
    have h6 := (e.inL_iff fun β hβ => InL.exists_ord _ hβ).2 h5
    rwa [e.map_opair, hC₀, hR] at h6)
  obtain ⟨B₀, hB₀⟩ := exists_isSharp hAD hdc hCR hDR h4
  obtain ⟨f, hf, h5⟩ := hB₀.exists_pre_of_not_inL hAD hdc hDR h4
  have h6 : WLe (e B₀) D := (e.wLe_iff hR (B := D₀)).2 ⟨f, hf, .inl h5⟩
  refine ⟨e B₀, mem_Homstar_of_wLe hl hD h6, hC₀ ▸ e.isSharp_of_isSharp (fun r hr => InL.exists_real D hr)
    (fun β hβ => InL.exists_ord _ hβ) hB₀, ?_⟩
  rw [← hC₀]
  refine (HCSat.iff_of_emb e (fun r hr => InL.exists_real D hr) (fun i x _ => ?_) shpF ![] ![] fun i => i.elim0).1
    ((hcSat_shpF_iff hdc hCR hB₀.1).2 hB₀)
  fin_cases i
  exacts [e.mem_iff, e.mem_iff]

/-! ### Claim 2 -/

section Base

variable {H : Generic (levyCol l)} {A B : V}

/-- The set `A'` is `A*`, for a set `A` in `Hom_{<l}` of the ground model. -/
def IsBStar (H : Generic (levyCol l)) (A : V) (A' : H.Ext) : Prop :=
  ∃ Y T, IsAbsCompl l omega Y T ∧ A = projM T omega Y ∧
    A' = projM (H.chkEmb T) omega (H.chkEmb Y) ∩ Rstar H

/-- The set `A*` for a set `A` of the ground model is `(A^{V[H ↾ α]})*`. -/
theorem IsBStar.exists_isStar (hl : IsLimWoodin l) (hα : α ∈ l) {K : Generic (levyCol α)} (h : IsRestr H K)
    {A' : H.Ext} (hA : IsBStar H A A') : ∃ A₀ : K.Ext, Continues l K A A₀ ∧
      A₀ ∈ HomLt (K.chkEmb l) omega ∧ IsStar h A₀ A' := by
  obtain ⟨Y, T, hT, rfl, rfl⟩ := hA
  have h1 : Continues l K (projM T omega Y) (projM (K.chkEmb T) omega (K.chkEmb Y)) := ⟨Y, T, hT, rfl, rfl⟩
  have hs := sizeLt_levyCol hl hα
  refine ⟨_, h1, h1.mem_HomLt hl hs, K.chkEmb Y, K.chkEmb T, ?_, projM_omega _ _, ?_⟩
  · have h2 := hT.ext hl hs K
    rwa [K.chkEmb.map_omega] at h2
  · rw [h.emb_chk, h.emb_chk, projM_omega]

theorem mem_HomLt_of_isBStar (hl : IsLimWoodin l) {A' : H.Ext} (hA : IsBStar H A A') : A ∈ HomLt l omega := by
  obtain ⟨Y, T, hT, rfl, -⟩ := hA
  rw [homLt_eq_uBk hl, mem_UBk]; exact ⟨Y, T, hT, rfl⟩

/-- For `A ∈ Hom_{<l}` the set `A*` exists, and it is in `Hom*`. -/
theorem exists_isBStar (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hA : A ∈ HomLt l omega) :
    ∃ A' : DerivedM H, (A' : H.Ext) ∈ Homstar H ∧ IsBStar H A A' := by
  rw [homLt_eq_uBk hl] at hA
  obtain ⟨Y, T, hT, rfl⟩ := mem_UBk.1 hA
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr H (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  have h1 : IsBStar H (projM T omega Y) (projM (H.chkEmb T) omega (H.chkEmb Y) ∩ Rstar H) := ⟨Y, T, hT, rfl, rfl⟩
  obtain ⟨A₀, -, h2, h3⟩ := h1.exists_isStar hl h0 h
  have h4 : projM (H.chkEmb T) omega (H.chkEmb Y) ∩ Rstar H ∈ Homstar H :=
    (mem_Homstar_iff_exists_isStar hl _).2 ⟨∅, h0, K, h, A₀, h2, h3⟩
  exact ⟨⟨_, (inL_right _ _).mem h4⟩, h4, h1⟩

theorem IsBStar.mem_Homstar (hl : IsLimWoodin l) {A' : H.Ext} (hA : IsBStar H A A') : A' ∈ Homstar H := by
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr H (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  obtain ⟨A₀, -, h2, h3⟩ := hA.exists_isStar hl h0 h
  exact (mem_Homstar_iff_exists_isStar hl _).2 ⟨∅, h0, K, h, A₀, h2, h3⟩

/-- Lemma 7.3 for two sets of the ground model: the structure `(HC, ∈, A, B)` is an elementary
substructure of `(HC*, ∈, A*, B*)`. -/
theorem hcSat_isBStar_pair (hl : IsLimWoodin l) {A' B' : DerivedM H} (hA : IsBStar H A A') (hB : IsBStar H B B')
    (φ : (LP 2).BoundedFormula Empty 0) : HCSat ![A, B] φ ![] ↔ HCSat ![A', B'] φ ![] := by
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr H (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  have hs := sizeLt_levyCol hl h0
  obtain ⟨A₀, h1, -, h2⟩ := hA.exists_isStar hl h0 h
  obtain ⟨B₀, h3, -, h4⟩ := hB.exists_isStar hl h0 h
  have h5 : IsExtn l K A A₀ := .of_continues hl hs (mem_HomLt_of_isBStar hl hA) h1
  have h6 : IsExtn l K B B₀ := .of_continues hl hs (mem_HomLt_of_isBStar hl hB) h3
  refine (hcSat_iff_ext hl hs (A := ![A, B]) (B := ![A₀, B₀]) (Fin.forall_fin_two.2 ⟨h5, h6⟩) φ
    ![] ![] fun i => i.elim0).trans ?_
  exact hcSat_isStar_pair hl h0 h h2 h4 φ ![] ![] fun i => i.elim0

/-- A `φ`-witness in `Hom*` for `C*`, `C ∈ Hom_{<l}`, gives a `φ`-witness in `Hom_{<l}` for `C`, by
Theorem 6.1. -/
theorem exists_witness_of_homstar (hl : IsLimWoodin l) {C : V} {C' B' : DerivedM H} (hC : IsBStar H C C')
    (hB : (B' : H.Ext) ∈ Homstar H) (h1 : HCSat ![C', B'] φ ![]) :
    ∃ B, B ∈ HomLt l omega ∧ HCSat ![C, B] φ ![] := by
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr H (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  obtain ⟨γ, hγ, h0γ, K', h', B₀, -, hB₀, -, hB₁, -⟩ := exists_common_isStar hl h0 hB hB
  obtain ⟨Y, T, hT, rfl, hC'⟩ := hC
  have hs := sizeLt_levyCol hl h0
  have hT₀ : IsAbsCompl (K.chkEmb l) omega (K.chkEmb Y) (K.chkEmb T) := by
    have h2 := hT.ext hl hs K
    rwa [K.chkEmb.map_omega] at h2
  have h3 : IsStar h' (projM (h.step h' h0γ (K.chkEmb T)) omega (h.step h' h0γ (K.chkEmb Y))) C' :=
    ⟨_, _, hT₀.step hl h0 hγ h h' h0γ, projM_omega _ _, by
      rw [h.emb_step, h.emb_step, h.emb_chk, h.emb_chk, hC', projM_omega]⟩
  have h4 := (hcSat_isStar_pair hl hγ h' h3 hB₁ φ ![] ![] fun i => i.elim0).2 h1
  have hC₀ : projM T omega Y ∈ HomLt l omega := by
    rw [homLt_eq_uBk hl, mem_UBk]; exact ⟨Y, T, hT, rfl⟩
  exact (sigHom_iff_ext hl hC₀ hs K ⟨Y, T, hT, rfl, rfl⟩ φ).2
    (h.exists_witness_down hl h0 hγ h' h0γ hT₀ ⟨B₀, hB₀, h4⟩)

/-- **Claim 2** in the proof of Lemma 7.4: "for any `g ∈ HC*`, `Hom_{<λ}^{V[g]}` is closed under
sharps". Here the ground model `V` stands for `V[g]`. By Claim 1 the sharp of `C*` is in `Hom*`, and
Lemma 7.3 and Theorem 6.1 for the formula that defines the sharp over `(HC, ∈, C, B)` give a sharp
of `C` in `Hom_{<l}`.

Departure from the paper: the paper says that the relation `X = Y^#` is uniformly `Π¹₁` in `X`, `Y`.
This is false (see `exists_formula_isSharp`). The proof uses only that one formula over
`(HC, ∈, C, B)` defines the relation in all models. -/
theorem claim7_4_2 (hl : IsLimWoodin l) {A' : DerivedM H} (h : Case2 φ A') {C : V} (hC : C ∈ HomLt l omega) :
    ∃ B, B ∈ HomLt l omega ∧ IsSharp C B := by
  obtain ⟨C', hC', h1⟩ := exists_isBStar hl H hC
  obtain ⟨B', hB', -, h2⟩ := claim7_4_1 hl h hC'
  obtain ⟨B, hB, h3⟩ := exists_witness_of_homstar hl h1 hB' h2
  exact ⟨B, hB, (hcSat_shpF_iff (dc_of_isZFC V (Rl V)) (mem_HomLt.1 hC).1 (mem_HomLt.1 hB).1).1 h3⟩

/-! ### No witnesses over a proper initial segment -/

/-- The family of the sets that are strictly below `C` in the Wadge order. -/
noncomputable def segW {W : Type u} [L.Structure W] [IsZF W] (C : W) : W :=
  sep (power (Rl W)) fun A => WLe A C ∧ ¬ WLe C A

theorem mem_segW {W : Type u} [L.Structure W] [IsZF W] {A C : W} : A ∈ segW C ↔ WLe A C ∧ ¬ WLe C A := by
  rw [segW, mem_sep, mem_power]
  exact and_iff_right_of_imp fun h => h.1.subset

section SameReals

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {C : W}

/-- A transitive model with all the reals has the sets of reals that are below one of its sets in
the Wadge order. -/
theorem exists_of_wLe_emb (e : EndEmb W U) (hR : e (Rl W) = Rl U) {D : U} (h : WLe D (e C)) : ∃ D', e D' = D := by
  obtain ⟨a, ha, -, rfl⟩ := h.exists_rd
  rw [← hR] at ha
  obtain ⟨a, -, rfl⟩ := e.mem_map.1 ha
  exact ⟨rd C a, e.map_rd hR _ _⟩

/-- Two transitive models with the same reals have the same sets strictly below `C`. -/
theorem map_segW (e : EndEmb W U) (hR : e (Rl W) = Rl U) : e (segW C) = segW (e C) := SetModel.ext fun x => by
  rw [mem_segW]
  constructor
  · intro hx
    obtain ⟨A, hA, rfl⟩ := e.mem_map.1 hx
    have h2 := mem_segW.1 hA
    exact ⟨(e.wLe_iff hR).2 h2.1, fun h3 => h2.2 ((e.wLe_iff hR).1 h3)⟩
  · rintro ⟨h2, h3⟩
    obtain ⟨D, rfl⟩ := exists_of_wLe_emb e hR h2
    exact e.mem_iff.2 (mem_segW.2 ⟨(e.wLe_iff hR).1 h2, fun h5 => h3 ((e.wLe_iff hR).2 h5)⟩)

end SameReals

/-- The sets strictly below `C` form an element of `L(C, ℝ)`. -/
theorem inL_segW {W : Type u} [L.Structure W] [IsZF W] (C : W) : InL (opair C (Rl W)) (segW C) :=
  map_segW (C := InL.set C) (InL.emb (opair C (Rl W))) (InL.coe_Rl C) ▸ (segW (InL.set C)).property

/-- **The end of the proof of Claim 3.** Let the hypothesis of Case 2 hold for `A*`. If
`C ∈ Hom_{<l}`, then there is no `φ`-witness for `A` in `L(ℝ, {B : B <_w C})`. Such a witness is a
set of reals in `L(C, ℝ)`, so it is a continuous preimage of `C^#`. By Claim 2 it is in `Hom_{<l}`,
and by Lemma 7.3 it gives a witness in `Hom*`, against the case hypothesis. -/
theorem Case2.no_witness (hl : IsLimWoodin l) {A' : DerivedM H} (h : Case2 φ A') (hA : IsBStar H A A') {C B : V}
    (hC : C ∈ HomLt l omega) (hi : InL (opair (Rl V) (segW C)) B) (hB : B ⊆ Rl V) : ¬ HCSat ![A, B] φ ![] := by
  intro h1
  have h2 : InL (opair C (Rl V)) B := InL.trans (InL.opair_mem (inL_right _ _) (inL_segW C)) hi
  obtain ⟨S, hS, h3⟩ := claim7_4_2 hl h hC
  obtain ⟨f, hf, h4⟩ := h3.exists_pre hB h2
  have h5 : B ∈ HomLt l omega := HomLt.of_wLe hl hS ⟨f, hf, .inl h4⟩
  obtain ⟨B', hB', h6⟩ := exists_isBStar hl H h5
  exact h.not_wit B' B' hB' (inL_left _ _) (subset_Rl_of_mem_Homstar hl hB')
    ((hcSat_isBStar_pair hl hA h6 φ).1 h1)

end Base

end DerivedModel
