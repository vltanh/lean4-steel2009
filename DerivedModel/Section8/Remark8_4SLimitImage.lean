module

public import DerivedModel.Section8.Remark8_4SLimitDefs
public import DerivedModel.Section8.Remark8_4SLimitTower
public import DerivedModel.Section8.Remark8_4SSealed

/-!
# The image of `Hom_{<l}` in the limit of the generic ultrapowers

Let `κ < l` be limits of Woodin cardinals and let `G` be an ultrafilter on the tower `ℚ_{<κ}` that is generic at
cofinally many Woodin cardinals `δ < κ`, with the collapse `ρ` of `Ult(V, G)` in an outer model `U`. Let `R` be the set
of the reals of the collapse.

* `LimitColl`: these hypotheses.
* `LimitColl.map_stage`: if a set of reals of a stage `V[G ∩ ℚ_{<γ}]` is `p[T]`, for an `l`-absolutely complemented
  tree `T`, then the limit map sends it to `p[T] ∩ R`. The reason is the correctness of the tower at each later Woodin
  cardinal `δ < κ`: the map between the ultrapowers at `γ` and `δ` sends `p[T]` to `p[T]`.
* `LimitColl.mem_map_homLt`: if `Hom_{<l}` is sealed, then the image of `Hom_{<l}` consists of the sets `p[T] ∩ R`, for
  the trees `T` that are `l`-absolutely complemented in some stage. Every element of the image comes from a stage,
  because `Ult(V, G)` is the direct limit of the ultrapowers at the stages, and sealing at the stage says that it is in
  `Hom_{<l}` of the stage.
* `LimitColl.realLevels`: every `V_ξ`, `ξ < κ`, is countable in the limit, and every real of the limit belongs to an
  extension of `V` by a generic filter in the limit for a forcing notion in `V_κ`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, statement (16.1).
* J. R. Steel, *The derived model theorem*, Lemma 7.6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U]

/-- The hypotheses on the limit `G` of the towers below `κ`, which is given by a set `g` of the outer model `U`, and on
the collapse `ρ` of `Ult(V, G)`: the filter is generic at cofinally many Woodin cardinals `δ < κ`, the set of the reals
of `Ult(V, G)` is `R`, the range of `ρ` has the ordinals of `U`, and `ρ` is the identity on the reals. -/
structure LimitColl (G : TowerUF V) (κ : V) (i : EndEmb V U) (g R : U) (ρ : EndEmb G.Ult U) : Prop where
  reals : TowerReals G κ i g R
  ord : ∀ α : U, IsOrd α → ∃ d, ρ d = α
  realOf : ∀ d, d ∈ Rl G.Ult → RealOf G i d (ρ d)

end Defs

namespace LimitColl

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] {G : TowerUF V} {κ l γ δ : V}
  {i : EndEmb V U} {g R : U} {ρ : EndEmb G.Ult U} (h : LimitColl G κ i g R ρ)

include h

/-- The set of the outer model that has the elements of the set `D` of reals of `Ult(V, G)` is `ρ(D)`. -/
theorem map_eq_of_setOf {D : G.Ult} {B : U} (hD : SetOf G i D B) : ρ D = B := by
  refine SetModel.ext fun u => ?_
  rw [ρ.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact (hD.2.2 d _ (h.realOf d (hD.1 d hd))).1 hd
  · intro hu
    obtain ⟨d, hd⟩ := hD.2.1 u hu
    exact ⟨d, (hD.2.2 d u hd).2 hu, hd.unique (h.realOf d hd.1)⟩

variable (hκ : IsLimWoodin κ)

include hκ

/-- The limit map is the identity on the reals of the stages. -/
theorem map_incl_real (t : TowerStage G δ) (hδ : δ ∈ κ) {d : t.M} (hd : d ∈ Rl t.M) :
    ρ (t.incl d) = t.E hκ.1.1 hδ h.reals.mem_iff (t.π d) :=
  (h.realOf _ (t.incl_mem_Rl.2 hd)).unique (t.realOf hκ.1.1 hδ h.reals.mem_iff hd)

/-- Every hereditarily countable set of a stage belongs to the range of the collapse, and is hereditarily countable
there, since it has a code that consists of reals. -/
theorem exists_map_eq_of_isHC (t : TowerStage G δ) (hδ : δ ∈ κ) {x : t.J.Ext} (hx : IsHC x) :
    ∃ w : G.Ult, IsHC w ∧ ρ w = t.E hκ.1.1 hδ h.reals.mem_iff x := by
  obtain ⟨z, p, q, h1⟩ := exists_hCode hx
  obtain ⟨z', hz, rfl⟩ := t.exists_real_eq h1.1.1
  obtain ⟨p', hp, rfl⟩ := t.exists_real_eq h1.1.2.1
  obtain ⟨q', hq, rfl⟩ := t.exists_real_eq h1.1.2.2
  have h2 := h1.map (t.E hκ.1.1 hδ h.reals.mem_iff)
  rw [← h.map_incl_real hκ t hδ hz, ← h.map_incl_real hκ t hδ hp, ← h.map_incl_real hκ t hδ hq] at h2
  obtain ⟨w, hw, h3⟩ := HCode.exists_eq ρ h2
  exact ⟨w, h3.isHC, hw⟩

omit [IsZF U] h hκ in
/-- The sets in `V_δ` are hereditarily countable at the stage `δ`. -/
theorem isHC_chk (t : TowerStage G δ) {a : V} (ha : a ∈ Vs δ) : IsHC (t.J.chkEmb a) := by
  obtain ⟨ξ, hξ, h1⟩ := (mem_Vs' (V := V)).1 ha
  have h2 : tc a ∈ Vs δ := isTrans_mem_Vs t.lim (tc_subset (isTrans_Vs (t.lim.1.mem hξ)) h1) (Vs_mem_Vs t.lim hξ)
  have h3 := Generic.chk_leC_omega t.hasStrongEmb t.J h2
  rwa [t.J.chkEmb.map_tc] at h3

/-- **The levels of the limit.** The sets `V_ξ`, `ξ < κ`, are countable in the limit, and every real of the limit
belongs to an extension of `V` by a generic filter that is in the limit, for a forcing notion in `V_κ`. -/
theorem realLevels : RealLevels i ρ κ where
  isLim := hκ.1
  omega_mem := hκ.omega_mem
  level ξ hξ := by
    obtain ⟨δ, hδ, hξδ, ⟨t⟩⟩ := h.reals.exists_stage ξ hξ
    obtain ⟨w, hw, h1⟩ := h.exists_map_eq_of_isHC hκ t hδ (isHC_chk t (Vs_mem_Vs t.lim hξδ))
    exact ⟨w, (leC_of_subset (subset_tc w)).trans hw, by rw [h1, t.E_chk]⟩
  sizeLt α hα := IsBeth.sizeLt_Vs hκ.isBeth hα
  real z hz := by
    obtain ⟨γ, hγ, -, s, d, rfl⟩ := h.reals.exists_stage_incl hκ (empty_mem_lim hκ.1) z
    obtain ⟨δ, hδ, hγδ, ⟨t⟩⟩ := h.reals.exists_stage γ hγ
    have hγδ' : γ ⊆ δ := t.lim.1.1 _ hγδ
    have h1 : IsHC (t.J.gen ∩ t.J.chkEmb (condQ γ)) := (isHC_chk t (isTrans_mem_Vs t.lim
      (fun x hx => (mem_condQ.1 hx).1) (Vs_mem_Vs t.lim hγδ))).subset fun x hx => (mem_inter.1 hx).2
    obtain ⟨w, -, hw⟩ := h.exists_map_eq_of_isHC hκ t hδ h1
    have h2 : ρ w = g ∩ i (condQ γ) := by
      refine SetModel.ext fun u => ?_
      rw [hw, (t.E hκ.1.1 hδ h.reals.mem_iff).map_inter, t.E_chk, TowerStage.E, IsImg.emb_gen, mem_inter, mem_inter,
        mem_inter]
      exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1,
        i.subset_iff.2 (condQ_mono s.lim.1 t.lim.1 hγδ') _ h1.2⟩, h1.2⟩⟩
    refine ⟨_, isTrans_mem_Vs hκ.1 (fun x hx => (mem_condQ.1 hx).1) (Vs_mem_Vs hκ.1 hγ), s.J, w, ?_, ?_⟩
    · rw [h2]; exact s.isImg hκ.1.1 hγ h.reals.mem_iff
    · rw [h2, h.map_incl_real hκ s hγ (s.incl_mem_Rl.1 hz)]
      exact (s.isImg hκ.1.1 hγ h.reals.mem_iff).inExt_iff.2 ⟨_, rfl⟩

variable [Countable V] (hl : IsLimWoodin l) (hκl : κ ∈ l)

include hl hκl

/-- **The limit map on the projections of trees.** If the set `D` of reals of the ultrapower at the stage `γ` is `p[T]`
in `V[G ∩ ℚ_{<γ}]`, for an `l`-absolutely complemented tree `T`, then its image in the limit is `p[T] ∩ R`. -/
theorem map_stage (s : TowerStage G γ) (hγ : γ ∈ κ) {D : s.M} {Y T : s.J.Ext}
    (hT : IsAbsCompl (s.J.chkEmb l) omega Y T) (hD : s.π D = projM T omega Y) : ρ (s.incl D) =
      projM (s.E hκ.1.1 hγ h.reals.mem_iff T) omega (s.E hκ.1.1 hγ h.reals.mem_iff Y) ∩ R :=
  h.map_eq_of_setOf (h.reals.setOf_stage_of_subset hκ hl (hl.1.1.1 _ hκl) s hγ hT hD)

/-- **The image of `Hom_{<l}` in the limit.** If `Hom_{<l}` is sealed, then the image consists of the sets `p[T] ∩ R`,
where `T` is an `l`-absolutely complemented tree of some stage `V[G ∩ ℚ_{<δ}]`, `δ < κ`. An element of the image is the
image of some `D` at a stage `δ`. By sealing, the embedding at `δ` sends `Hom_{<l}` to `Hom_{<l}` of the stage, so that
`D = p[T]` for some `T`. -/
theorem mem_map_homLt (hs : SealedTow l) {A : U} : A ∈ ρ (G.j (HomLt l omega)) ↔ ∃ δ, ∃ hδ : δ ∈ κ,
    ∃ (t : TowerStage G δ) (Y T : t.J.Ext), IsAbsCompl (t.J.chkEmb l) omega Y T ∧ A =
      projM (t.E hκ.1.1 hδ h.reals.mem_iff T) omega (t.E hκ.1.1 hδ h.reals.mem_iff Y) ∩ R := by
  have hseal : ∀ {δ} (_ : δ ∈ κ) (t : TowerStage G δ), t.π (t.uf.j (HomLt l omega)) = UBk (t.J.chkEmb l) :=
    fun hδ t => by
      have hδl := hl.1.1.trans hδ hκl
      rw [← homLt_eq_uBk (hl.ext (t.sizeLt_P hδl) t.J)]
      exact hs _ t.lim t.woodin hδl t.J t.π t.col
  rw [ρ.mem_map]
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨δ, hδ, -, t, D, rfl⟩ := h.reals.exists_stage_incl hκ (empty_mem_lim hκ.1) D
    rw [← t.incl_j, t.incl_mem_iff, ← t.col.mem_iff, hseal hδ t] at hD
    obtain ⟨Y, T, hT, h1⟩ := mem_UBk.1 hD
    exact ⟨δ, hδ, t, Y, T, hT, h.map_stage hκ hl hκl t hδ hT h1⟩
  · rintro ⟨δ, hδ, t, Y, T, hT, rfl⟩
    have h1 : projM T omega Y ∈ t.π (t.uf.j (HomLt l omega)) := by
      rw [hseal hδ t]; exact mem_UBk.2 ⟨Y, T, hT, rfl⟩
    obtain ⟨D, hD⟩ := t.col.trans _ _ h1
    rw [hD] at h1
    refine ⟨t.incl D, ?_, (h.map_stage hκ hl hκl t hδ hT hD.symm).symm⟩
    rw [← t.incl_j, t.incl_mem_iff]
    exact (t.col.mem_iff _ _).1 h1

/-- The image in the limit of the projection of an `l`-absolutely complemented tree of `V`. -/
theorem map_j_proj {Y T : V} (hT : IsAbsCompl l omega Y T) :
    ρ (G.j (proj T Y)) = projM (i T) omega (i Y) ∩ R := by
  obtain ⟨δ, hδ, -, ⟨t⟩⟩ := h.reals.exists_stage _ (empty_mem_lim hκ.1)
  have hδl := hl.1.1.trans hδ hκl
  have h1 := hT.ext hl (t.sizeLt_P hδl) t.J
  rw [t.J.chkEmb.map_omega] at h1
  have h2 : t.π (t.uf.j (proj T Y)) = projM (t.J.chkEmb T) omega (t.J.chkEmb Y) :=
    (Continues.eq_towJ t.woodin hδl t.col ⟨Y, T, hT, by rw [projM_omega], rfl⟩).symm
  have h3 := h.map_stage hκ hl hκl t hδ h1 h2
  rwa [t.incl_j, t.E_chk, t.E_chk] at h3

omit hκ [Countable V] hl hκl in
/-- The limit map is the identity on the reals of `V`. -/
theorem map_j_real {r : V} (hr : r ∈ Rl V) : ρ (G.j r) = i r := by
  have h1 : G.j r ∈ Rl G.Ult := (up_j_iff (P := fun _ c => c 0 ∈ Rl _) (by prove_up) G ![r]).2 hr
  refine (h.realOf _ h1).unique ⟨h1, i.mem_Rl_iff.2 hr, fun n m _ _ => ?_⟩
  rw [← i.map_app, i.eq_iff]
  exact (up_j_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) G ![r, n, m]).symm

end LimitColl

end DerivedModel
