module

public import DerivedModel.Section2.MeasureLemmas

/-!
# Measures and Martin-Solovay trees in small generic extensions

Let `V[G]` be a generic extension by a poset `P`. A measure `μ ∈ V` on `I` that is closed under the
intersections of the families indexed by `P` extends to the measure
`μ* = {A ⊆ I : ∃ B ∈ μ, B ⊆ A}` of `V[G]` (Section 2 of J. R. Steel, *The derived model theorem*,
after Definition 2.17). The lemmas are stated for this closure property, `InterCl P I μ`; it holds
for the `κ`-additive measures if `|P| < κ`. The auxiliary lemmas are in the namespace `MS`.

## One measure

* `InterCl J I μ`: the ultrafilter `μ` on `I` is closed under the intersections of the families that
  are indexed by `J`; `IsMeasOn.interCl`, `IsMeasOn₁.interCl`, `InterCl.sep_mem`.
* `MS.exists_agree_of_interCl`: a function of `V[G]` on `I` with values in `V` agrees with a
  function of `V` on a set of `μ`.
* `MS.mem_ustar_chk`, `MS.chk_mem_ustar_iff`: membership in `μ*`; `MS.ustar_inj`: `μ*` determines
  `μ`; `MS.isUltOn_ustar`: `μ*` is an ultrafilter.
* `isMeasOn_star_small`: `μ*` is a `κ`-additive measure in `V[G]`; `MS.isMeasOn₁_ustar`: it is
  countably additive if `μ` is.
* `IsMeasFor P I μ`: `μ` is countably additive and `InterCl P I μ` holds. With this hypothesis:
  `IsMeasFor.ae_star_iff` (almost everywhere for `μ*` and for `μ`), `IsMeasFor.exists_ground`
  (functions to ordinals), `IsMeasFor.uord_star` (`[f]_{μ*} = [f]_μ` for `f ∈ V`).

## Measures on `Z^{<ω}` and systems

* `MS.stm G Z μ` is `μ*` for a measure `μ` on `Z^{<ω}`; `MS.isDim_star_iff`, `MS.projects_star_iff`,
  `MS.piMap_star_iff`: dimensions, projections and the maps `π` are the same for `μ*` and `μ`.
* `MS.sysS G Z μ` is the system `μ*`, and `IsSysFor P Y Z μ` says that `μ` is a function on `Y^{<ω}`
  whose values satisfy `IsMeasFor P`; `IsHomog.isSysFor`, `IsWHomog.isSysFor`,
  `IsSysFor.app_sysS`: `(μ*)_s = (μ_s)*`.
* `MS.isHomog_sysS`, `MS.isWHomog_sysS`: `μ*` is a (weak) homogeneity system if `μ` is one.
* `IsSysFor.msB_star`, `IsSysFor.msTree_star`, `IsSysFor.wmsTree_star`: the Martin-Solovay trees of
  `μ` and `μ*` are equal.

## Cardinalities

* `MS.leC_prod_of_chk`: if `A` injects into `B` in `V[G]`, then `A` injects into `P × B` in `V`.
* `MS.not_leC_chk`, `MS.not_leC_chk_of_leC`: an ordinal `θ` that does not inject into `S` in `V`
  does not do so in `V[G]`, if `θ ≥ κ > |P|`, or if `S` is infinite and `|P| ≤ |S|`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

namespace MS
end MS

open MS

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Closure under intersections -/

/-- The set `μ` of subsets of `I` is closed under the intersections of the families that are indexed
by `J`. -/
def InterCl (J I μ : V) : Prop := ∀ F, (∀ j, j ∈ J → app F j ∈ μ) →
  sep I (fun u => ∀ j, j ∈ J → u ∈ app F j) ∈ μ

theorem IsMeasOn.interCl {κ I μ J : V} (h : IsMeasOn κ I μ) (hκ : IsOrd κ) (hJ : SizeLt J κ) :
    InterCl J I μ := fun _ hF => h.iInter_mem hκ hJ hF

theorem IsMeasOn₁.interCl {I μ : V} (h : IsMeasOn₁ I μ) : InterCl omega I μ :=
  fun _ hF => h.iInter_mem (LeC.refl _) hF

variable {ℙ : ForcingNotion V} (G : Generic ℙ) {I μ J A B : V}

/-- **Agreement with functions of the ground model** (`text:ground-functions`). Let `μ ∈ V` be an
ultrafilter on `I` that is closed under the intersections of the families indexed by the poset. A
function of `V[G]` on `I` with values in `V` agrees with a function of `V` on a set of `μ`: the sets
`{u : p decides f(u)}` for `p ∈ G` cover `I`, so that one of them is in `μ`. -/
theorem MS.exists_agree_of_interCl (hμ : IsUltOn I μ) (hP : InterCl ℙ.P I μ) {f : G.Ext}
    (hV : ∀ u, u ∈ I → ∃ v, app f (G.chkEmb u) = G.chkEmb v) :
    ∃ g B, IsFn g I ∧ B ∈ μ ∧ ∀ u, u ∈ B → app f (G.chkEmb u) = G.chkEmb (app g u) := by
  classical
  obtain ⟨Q, hQ, hQ1, -⟩ := G.exists_decides f
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  let Yp : V → V := fun p => sep I fun u => ∃ v, Q p u v
  have hYp : ∀ p u, u ∈ Yp p ↔ u ∈ I ∧ ∃ v, Q p u v := fun p u => mem_sep
  have hYpd : DT fun c : Fin 1 → V => Yp (c 0) := by prove_def
  have hYpd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Yp (f c) :=
    fun hf => hYpd.subst (t := ![_]) fun i => by fin_cases i; exact hf
  obtain ⟨p, hp, h1⟩ : ∃ p, p ∈ G ∧ Yp p ∈ μ := by
    by_contra hcon
    push Not at hcon
    have h1 := hP (lam ℙ.P fun p => if Yp p ∈ μ then I else I \ Yp p) fun p hp => by
      rw [app_lam hp]; split_ifs with h2
      · exact hμ.top_mem
      · exact (hμ.dich _ fun u hu => ((hYp p u).1 hu).1).resolve_left h2
    obtain ⟨u, hu, h2⟩ := ae_exists hμ h1
    obtain ⟨v, hv⟩ := hV u hu
    obtain ⟨p, hp, h3⟩ := (hQ1 u v).2 hv
    have h4 := h2 p (G.mem_P hp)
    rw [app_lam (G.mem_P hp), ite_eq_right (hcon p hp)] at h4
    exact (mem_sdiff.1 h4).2 ((hYp p u).2 ⟨hu, v, h3⟩)
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun u v => u ∈ Yp p → Q p u v) I fun u _ => by
    by_cases h2 : u ∈ Yp p
    · obtain ⟨v, hv⟩ := ((hYp p u).1 h2).2; exact ⟨v, fun _ => hv⟩
    · exact ⟨∅, fun h3 => (h2 h3).elim⟩
  exact ⟨g, _, hg, h1, fun u hu => (hQ1 _ _).1 ⟨p, hp, hg' u ((hYp p u).1 hu).1 hu⟩⟩


/-! ### The filter `μ*` -/

theorem MS.mem_ustar_chk {A : G.Ext} : A ∈ ustar (G.chkEmb I) (G.chkEmb μ) ↔ A ⊆ G.chkEmb I ∧
    ∃ B, B ∈ μ ∧ G.chkEmb B ⊆ A := by
  rw [mem_ustar]
  exact and_congr_right fun _ => ⟨fun ⟨B, hB, h⟩ => by
    obtain ⟨B, hB', rfl⟩ := G.chkEmb.mem_map.1 hB; exact ⟨B, hB', h⟩,
    fun ⟨B, hB, h⟩ => ⟨_, G.chkEmb.mem_iff.2 hB, h⟩⟩

theorem MS.chk_mem_ustar_iff (hμ : IsUltOn I μ) :
    G.chkEmb A ∈ ustar (G.chkEmb I) (G.chkEmb μ) ↔ A ∈ μ := by
  rw [mem_ustar_chk]
  constructor
  · rintro ⟨h1, B, hB, h2⟩
    exact hμ.up _ _ hB (G.chkEmb.subset_iff.1 h2) (G.chkEmb.subset_iff.1 h1)
  · exact fun h => ⟨G.chkEmb.subset_iff.2 (hμ.sub _ h), A, h, Subset.refl _⟩

/-- The filter `μ*` determines `μ`. -/
theorem MS.ustar_inj {ν : V} (hμ : IsUltOn I μ) (hν : IsUltOn I ν)
    (h : ustar (G.chkEmb I) (G.chkEmb μ) = ustar (G.chkEmb I) (G.chkEmb ν)) : μ = ν :=
  SetModel.ext fun A => by
    rw [← chk_mem_ustar_iff G hμ, h, chk_mem_ustar_iff G hν]

/-- The filter `μ*` is an ultrafilter if it contains `A` or `I \ A` for every set `A ⊆ I` of
`V[G]`. -/
theorem MS.isUltOn_ustar_of_dich (hμ : IsUltOn I μ) (hd : ∀ A : G.Ext, A ⊆ G.chkEmb I →
    A ∈ ustar (G.chkEmb I) (G.chkEmb μ) ∨ G.chkEmb I \ A ∈ ustar (G.chkEmb I) (G.chkEmb μ)) :
    IsUltOn (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) where
  sub _ hA := ((mem_ustar_chk G).1 hA).1
  up A A' hA h1 h2 := by
    obtain ⟨-, B, hB, h3⟩ := (mem_ustar_chk G).1 hA
    exact (mem_ustar_chk G).2 ⟨h2, B, hB, fun u hu => h1 u (h3 u hu)⟩
  inter A A' hA hA' := by
    obtain ⟨h1, B, hB, h2⟩ := (mem_ustar_chk G).1 hA
    obtain ⟨-, B', hB', h3⟩ := (mem_ustar_chk G).1 hA'
    refine (mem_ustar_chk G).2 ⟨fun u hu => h1 u (mem_inter.1 hu).1, _, hμ.inter _ _ hB hB', ?_⟩
    rw [G.chkEmb.map_inter]
    exact fun u hu => mem_inter.2 ⟨h2 u (mem_inter.1 hu).1, h3 u (mem_inter.1 hu).2⟩
  dich := hd
  ne h := by
    obtain ⟨-, B, hB, h1⟩ := (mem_ustar_chk G).1 h
    obtain ⟨u, hu⟩ := nonempty_iff.1 fun h2 : B = ∅ => hμ.ne (h2 ▸ hB)
    exact notMem_empty _ (h1 _ (G.chkEmb.mem_iff.2 hu))

/-- The filter `μ*` is an ultrafilter: a set `A ⊆ I` of `V[G]` has a characteristic function, which
agrees with a function of `V` on a set of `μ`. -/
theorem MS.isUltOn_ustar (hμ : IsUltOn I μ) (hP : InterCl ℙ.P I μ) :
    IsUltOn (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) :=
  isUltOn_ustar_of_dich G hμ fun A hA => by
    classical
    obtain ⟨g, B, -, hB, h1⟩ := exists_agree_of_interCl G hμ hP
      (f := lam (G.chkEmb I) fun u => if u ∈ A then G.chkEmb ∅ else G.chkEmb (succ ∅))
      fun u hu => by
        rw [app_lam (G.chkEmb.mem_iff.2 hu)]; split_ifs <;> exact ⟨_, rfl⟩
    have h2 : ∀ u, u ∈ B → (G.chkEmb u ∈ A ↔ app g u = ∅) := fun u hu => by
      have h3 := h1 u hu
      rw [app_lam (G.chkEmb.mem_iff.2 (hμ.sub _ hB u hu))] at h3
      split_ifs at h3 with h4
      · exact iff_of_true h4 (G.chkEmb.eq_iff.1 h3).symm
      · refine iff_of_false h4 fun h5 => ?_
        rw [h5, G.chkEmb.eq_iff] at h3; exact succ_ne_empty _ h3
    rcases hμ.dich (sep I fun u => app g u = ∅) fun u hu => ((mem_sep).1 hu).1 with h3 | h3
    · refine .inl ((mem_ustar_chk G).2 ⟨hA, _, hμ.inter _ _ hB h3, fun u hu => ?_⟩)
      obtain ⟨u, hu', rfl⟩ := G.chkEmb.mem_map.1 hu
      exact (h2 u (mem_inter.1 hu').1).2 ((mem_sep).1 (mem_inter.1 hu').2).2
    · refine .inr ((mem_ustar_chk G).2 ⟨fun u hu => (mem_sdiff.1 hu).1, _, hμ.inter _ _ hB h3,
        fun u hu => ?_⟩)
      obtain ⟨u, hu', rfl⟩ := G.chkEmb.mem_map.1 hu
      obtain ⟨h4, h5⟩ := mem_inter.1 hu'
      obtain ⟨h5, h6⟩ := mem_sdiff.1 h5
      exact mem_sdiff.2 ⟨G.chkEmb.mem_iff.2 h5, fun h7 => h6 ((mem_sep).2 ⟨h5, (h2 u h4).1 h7⟩)⟩

/-- The filter `μ*` is closed under the intersections of the families of `V[G]` that are indexed by
`J ∈ V`, if `μ` is closed under those of `V` that are indexed by `J` and by the poset. -/
theorem MS.interCl_ustar (hμ : IsUltOn I μ) (hP : InterCl ℙ.P I μ) (hJ : InterCl J I μ) :
    InterCl (G.chkEmb J) (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) := fun F hF => by
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun j c => c ∈ G.chkEmb μ ∧ c ⊆ app F j) (G.chkEmb J)
    fun j hj => (mem_ustar.1 (hF j hj)).2
  obtain ⟨Q, hQ, hQ1, -⟩ := G.exists_decides C
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun z c => c ∈ μ ∧
      ((∃ c, c ∈ μ ∧ Q (pfst z) (psnd z) c) → Q (pfst z) (psnd z) c)) (prod ℙ.P J) fun z _ => by
    by_cases h : ∃ c, c ∈ μ ∧ Q (pfst z) (psnd z) c
    · obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h1, fun _ => h2⟩
    · exact ⟨_, hμ.top_mem, fun h' => (h h').elim⟩
  have h1 := hP (lam ℙ.P fun p => sep I fun u => ∀ j, j ∈ J → u ∈ app H (opair p j)) fun p hp => by
    rw [app_lam hp]
    have h2 := hJ (lam J fun j => app H (opair p j)) fun j hj => by
      rw [app_lam hj]; exact (hH _ (opair_mem_prod.2 ⟨hp, hj⟩)).1
    exact ae_mono hμ (P := fun u => ∀ j, j ∈ J → u ∈ app (lam J fun j => app H (opair p j)) j) h2
      fun u _ hu j hj => by have := hu j hj; rwa [app_lam hj] at this
  refine (mem_ustar_chk G).2 ⟨fun u hu => ((mem_sep).1 hu).1, _, h1, fun u hu => ?_⟩
  obtain ⟨u, hu', rfl⟩ := G.chkEmb.mem_map.1 hu
  obtain ⟨huI, hu⟩ := (mem_sep).1 hu'
  refine (mem_sep).2 ⟨G.chkEmb.mem_iff.2 huI, fun j hj => ?_⟩
  obtain ⟨h2, h3⟩ := hC j hj
  obtain ⟨j, hj', rfl⟩ := G.chkEmb.mem_map.1 hj
  replace hj := hj'
  obtain ⟨c, hc, h4⟩ := G.chkEmb.mem_map.1 h2
  obtain ⟨p, hp, h5⟩ := (hQ1 j c).2 h4
  have h6 := (hH _ (opair_mem_prod.2 ⟨G.mem_P hp, hj⟩)).2
  simp only [pfst_opair, psnd_opair] at h6
  have h7 := (hQ1 _ _).1 ⟨p, hp, h6 ⟨c, hc, h5⟩⟩
  have h8 := hu p (G.mem_P hp)
  rw [app_lam (G.mem_P hp)] at h8
  exact h3 _ (h7 ▸ G.chkEmb.mem_iff.2 (((mem_sep).1 h8).2 j hj))

/-- An ultrafilter that is closed under `J`-indexed intersections contains the intersection of each
of its subsets that inject into `J`. -/
theorem InterCl.sep_mem {V : Type u} [L.Structure V] [IsZFC V] {I J μ F : V} (h : InterCl J I μ)
    (hμ : IsUltOn I μ) (hF : F ⊆ μ) (hJ : F ≼ᶜ J) :
    sep I (fun u => ∀ A, A ∈ F → u ∈ A) ∈ μ := by
  obtain ⟨e, he, hinj⟩ := hJ
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun j A => A ∈ μ ∧ ∀ B, B ∈ F → app e B = j → A = B) J
    fun j _ => by
      by_cases h1 : ∃ B, B ∈ F ∧ app e B = j
      · obtain ⟨B, hB, rfl⟩ := h1
        exact ⟨B, hF B hB, fun B' hB' h2 => hinj _ _ hB hB' h2.symm⟩
      · exact ⟨_, hμ.top_mem, fun B hB h2 => (h1 ⟨B, hB, h2⟩).elim⟩
  refine ae_mono hμ (h H fun j hj => (hH j hj).1) fun u _ hu A hA => ?_
  have h1 := hu _ (he.app_mem hA)
  rwa [(hH _ (he.app_mem hA)).2 A hA rfl] at h1

/-- The filter `μ*` is countably additive. -/
theorem MS.isMeasOn₁_ustar (h : IsMeasOn₁ I μ) (hP : InterCl ℙ.P I μ) :
    IsMeasOn₁ (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) := by
  have h1 := isUltOn_ustar G h.ult hP
  have h2 := interCl_ustar G h.ult hP h.interCl
  rw [G.chkEmb.map_omega] at h2
  exact ⟨h1, fun F hF hJ => h2.sep_mem h1 hF hJ⟩

/-- If `μ` is a `κ`-additive measure on `I` and `μ*` is an ultrafilter in a generic extension by a
poset of size less than `κ`, then `μ*` is `κ`-additive. -/
theorem MS.isMeasOn_ustar_of_isUltOn {κ : V} (hκ : IsOrd κ) (h : IsMeasOn κ I μ)
    (hℙ : SizeLt ℙ.P κ) (h1 : IsUltOn (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ))) :
    IsMeasOn (G.chkEmb κ) (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) := by
  refine ⟨h1, fun F hF ⟨α, hα, hJ⟩ => ?_⟩
  obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
  exact (interCl_ustar G h.ult (h.interCl hκ hℙ) (h.interCl hκ ⟨α, hα', .refl α⟩)).sep_mem h1 hF hJ

/-- **The measure `μ*`.** If `μ` is a `κ`-additive measure on `I`, then `μ*` is one in a generic
extension by a poset of size less than `κ`. -/
theorem isMeasOn_star_small {κ : V} (hκ : IsOrd κ) (h : IsMeasOn κ I μ) (hℙ : SizeLt ℙ.P κ) :
    IsMeasOn (G.chkEmb κ) (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) :=
  isMeasOn_ustar_of_isUltOn G hκ h hℙ (isUltOn_ustar G h.ult (h.interCl hκ hℙ))

/-! ### The ordinals of the ultrapower by `μ*` -/

/-- The measure `μ` on `I` is countably additive and closed under the intersections of the families
that are indexed by the set `P`. -/
structure IsMeasFor (P I μ : V) : Prop where
  meas : IsMeasOn₁ I μ
  inter : InterCl P I μ

theorem IsMeasOn₁.isMeasFor {κ P : V} (h : IsMeasOn₁ I μ) (h' : IsMeasOn κ I μ) (hκ : IsOrd κ)
    (hP : SizeLt P κ) : IsMeasFor P I μ := ⟨h, h'.interCl hκ hP⟩

section Star

variable (h : IsMeasFor ℙ.P I μ) {β : V}

include h

theorem IsMeasFor.isMeasOn₁_star : IsMeasOn₁ (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) :=
  isMeasOn₁_ustar G h.meas h.inter

/-- A property of elements of `V` holds `μ*`-almost everywhere if and only if it holds `μ`-almost
everywhere. -/
theorem IsMeasFor.ae_star_iff {P : V → Prop} {P' : G.Ext → Prop}
    (hPP' : ∀ u, u ∈ I → (P' (G.chkEmb u) ↔ P u))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hP' : DP fun c : Fin 1 → G.Ext => P' (c 0) := by prove_def) :
    sep (G.chkEmb I) P' ∈ ustar (G.chkEmb I) (G.chkEmb μ) ↔ sep I P ∈ μ := by
  rw [← G.chkEmb.map_sep hPP' hP hP', chk_mem_ustar_iff G h.meas.ult]

/-- **Functions of the ground model represent all ordinals.** A function of `V[G]` from `I` to an
ordinal agrees `μ*`-almost everywhere with one of `V`. -/
theorem IsMeasFor.exists_ground {f : G.Ext} (hf : IsFunc f (G.chkEmb I) (G.chkEmb β)) :
    ∃ g, IsFunc g I β ∧ sep (G.chkEmb I) (fun u => app f u = app (G.chkEmb g) u) ∈
      ustar (G.chkEmb I) (G.chkEmb μ) := by
  have hv : ∀ u, u ∈ I → ∃ v, v ∈ β ∧ app f (G.chkEmb u) = G.chkEmb v := fun u hu =>
    G.chkEmb.mem_map.1 (hf.app_mem (G.chkEmb.mem_iff.2 hu))
  obtain ⟨g, B, -, hB, h1⟩ := exists_agree_of_interCl G h.meas.ult h.inter
    fun u hu => let ⟨v, _, h2⟩ := hv u hu; ⟨v, h2⟩
  obtain ⟨g', hg', h2⟩ := exists_fn (R := fun u v => v ∈ β ∧ (u ∈ B → v = app g u)) I fun u hu => by
    obtain ⟨v, hvβ, h3⟩ := hv u hu
    exact ⟨v, hvβ, fun hu' => G.chkEmb.eq_iff.1 (h3.symm.trans (h1 u hu'))⟩
  refine ⟨g', hg'.isFunc fun u hu => (h2 u hu).1, (mem_ustar_chk G).2
    ⟨fun u hu => ((mem_sep).1 hu).1, B, hB, fun u hu => ?_⟩⟩
  obtain ⟨u, hu', rfl⟩ := G.chkEmb.mem_map.1 hu
  have huI := h.meas.ult.sub _ hB u hu'
  refine (mem_sep).2 ⟨G.chkEmb.mem_iff.2 huI, ?_⟩
  rw [h1 u hu', ← (h2 u huI).2 hu', G.chkEmb.map_app]

/-- **The ordinals `[f]_{μ*} = [f]_μ`** for the functions `f ∈ V`. -/
theorem IsMeasFor.uord_star (hβ : IsOrd β) {f : V} (hf : IsFunc f I β) :
    uord (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) (G.chkEmb β) (G.chkEmb f) =
      G.chkEmb (uord I μ β f) := by
  have h' := h.isMeasOn₁_star G
  have hβ' : IsOrd (G.chkEmb β) := G.chkEmb.isOrd_iff.2 hβ
  have key := (h'.isWfT hβ').induction (x := G.chkEmb f)
    (P := fun F => F ∈ G.chkEmb (funcs I β) →
      app (wrk (ltU (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) (G.chkEmb β))
        (funcs (G.chkEmb I) (G.chkEmb β))) F = app (G.chkEmb (wrk (ltU I μ β) (funcs I β))) F)
    (fun F _ ih hF => ?_) (mem_funcs.2 (G.chkEmb.isFunc_iff.2 hf)) (by prove_def)
    (G.chkEmb.mem_iff.2 (mem_funcs.2 hf))
  · rw [uord, key, uord, G.chkEmb.map_app]
  obtain ⟨f, hf, rfl⟩ := G.chkEmb.mem_map.1 hF
  replace hf := mem_funcs.1 hf
  have hf' := G.chkEmb.isFunc_iff.2 hf
  have ih' : ∀ g, IsFunc g I β → sep I (fun i => app g i ∈ app f i) ∈ μ →
      uord (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) (G.chkEmb β) (G.chkEmb g) =
        G.chkEmb (uord I μ β g) := fun g hg h1 => by
    have hg' := G.chkEmb.isFunc_iff.2 hg
    have h2 := ih _ (mem_funcs.2 hg') (opair_mem_ltU.2 ⟨⟨hg', hf'⟩, (h.ae_star_iff G
      fun u _ => by rw [← G.chkEmb.map_app, ← G.chkEmb.map_app, G.chkEmb.mem_iff]).2 h1⟩)
      (G.chkEmb.mem_iff.2 (mem_funcs.2 hg))
    rw [uord, h2, uord, G.chkEmb.map_app]
  rw [← G.chkEmb.map_app]
  change uord _ _ _ _ = G.chkEmb (uord I μ β f)
  refine SetModel.ext fun α => ?_
  rw [mem_uord h' hβ' hf', G.chkEmb.mem_map]
  constructor
  · rintro ⟨g, hg, h1, rfl⟩
    obtain ⟨g₀, hg₀, h2⟩ := h.exists_ground G hg
    have h3 : sep I (fun i => app g₀ i ∈ app f i) ∈ μ := (h.ae_star_iff G
      (P' := fun u => app (G.chkEmb g₀) u ∈ app (G.chkEmb f) u)
      fun u _ => by rw [← G.chkEmb.map_app, ← G.chkEmb.map_app, G.chkEmb.mem_iff]).1
      (ae_mono h'.ult (ae_and h'.ult h1 h2) fun u _ hu => hu.2 ▸ hu.1)
    refine ⟨_, (mem_uord h.meas hβ hf).2 ⟨g₀, hg₀, h3, rfl⟩, ?_⟩
    rw [← ih' g₀ hg₀ h3]
    exact (uord_eq_iff h' hβ' hβ' hg (G.chkEmb.isFunc_iff.2 hg₀)).2 h2
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨g, hg, h1, rfl⟩ := (mem_uord h.meas hβ hf).1 hw
    exact ⟨_, G.chkEmb.isFunc_iff.2 hg, (h.ae_star_iff G fun u _ => by
      rw [← G.chkEmb.map_app, ← G.chkEmb.map_app, G.chkEmb.mem_iff]).2 h1, (ih' g hg h1).symm⟩

end Star


/-! ### Dimensions, projections and the embeddings `π` -/

section Projections

variable {Z ν m n α α' β : V}

theorem MS.map_pw {W : Type*} {U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (Z n : W) : e (pw Z n) = pw (e Z) (e n) := by
  rw [pw, pw, ← e.map_FinSeq]
  exact e.map_sep fun u _ => by rw [← e.map_dom, e.eq_iff]

theorem MS.map_sect {W : Type*} {U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (Z T s : W) : e (sect Z T s) = sect (e Z) (e T) (e s) := by
  rw [sect, sect, ← e.map_FinSeq]
  exact e.map_sep fun u _ => by rw [← e.map_opair, e.mem_iff]

/-- The filter `μ*` for a measure `μ` on `Z^{<ω}`. -/
noncomputable abbrev MS.stm (Z μ : V) : G.Ext := ustar (FinSeq (G.chkEmb Z)) (G.chkEmb μ)

theorem MS.stm_eq : stm G Z μ = ustar (G.chkEmb (FinSeq Z)) (G.chkEmb μ) := by
  rw [stm, G.chkEmb.map_FinSeq]

/-- The dimension of `μ*` is that of `μ`. -/
theorem MS.isDim_star_iff (hμ : IsUltOn (FinSeq Z) μ) :
    IsDim (G.chkEmb Z) (stm G Z μ) (G.chkEmb n) ↔ IsDim Z μ n := by
  rw [IsDim, IsDim, G.chkEmb.mem_omega_iff, ← map_pw, stm_eq, chk_mem_ustar_iff G hμ]

theorem MS.exists_eq_of_isDim_star (hμ : IsUltOn (FinSeq Z) μ) {n : G.Ext}
    (hn : IsDim (G.chkEmb Z) (stm G Z μ) n) : ∃ n₀, n = G.chkEmb n₀ ∧ IsDim Z μ n₀ := by
  obtain ⟨n₀, -, rfl⟩ := G.chkEmb.exists_omega hn.1
  exact ⟨n₀, rfl, (isDim_star_iff G hμ).1 hn⟩

variable (h : IsMeasFor ℙ.P (FinSeq Z) μ) (h' : IsMeasFor ℙ.P (FinSeq Z) ν)

include h in
theorem IsMeasFor.isMeasOn₁_stm : IsMeasOn₁ (FinSeq (G.chkEmb Z)) (stm G Z μ) := by
  rw [stm_eq, ← G.chkEmb.map_FinSeq]; exact h.isMeasOn₁_star G

include h h'

/-- `μ*` projects to `ν*` if and only if `μ` projects to `ν`. -/
theorem MS.projects_star_iff :
    Projects (G.chkEmb Z) (stm G Z μ) (stm G Z ν) ↔ Projects Z μ ν := by
  have hs : ∀ A m : V, G.chkEmb (sep (FinSeq Z) fun u => rst u m ∈ A) =
      sep (FinSeq (G.chkEmb Z)) fun u => rst u (G.chkEmb m) ∈ G.chkEmb A := fun A m => by
    rw [← G.chkEmb.map_FinSeq]
    exact G.chkEmb.map_sep fun u _ => by rw [← G.chkEmb.map_rst, G.chkEmb.mem_iff]
  constructor
  · intro hp
    obtain ⟨m, n, hmn, hn, hm, -⟩ := id hp
    obtain ⟨m, rfl, hm₀⟩ := exists_eq_of_isDim_star G h'.meas.ult hm
    obtain ⟨n, rfl, hn₀⟩ := exists_eq_of_isDim_star G h.meas.ult hn
    refine projects_of h.meas.ult h'.meas.ult hn₀ hm₀ (G.chkEmb.subset_iff.1 hmn) fun A hA => ?_
    have h1 := (hp.mem_iff (h.isMeasOn₁_stm G).ult (h'.isMeasOn₁_stm G).ult hm (A := G.chkEmb A) (by
      rw [← G.chkEmb.map_FinSeq]; exact G.chkEmb.subset_iff.2 (h'.meas.ult.sub _ hA))).1
      (by rw [stm_eq]; exact (chk_mem_ustar_iff G h'.meas.ult).2 hA)
    rwa [← hs, stm_eq, chk_mem_ustar_iff G h.meas.ult] at h1
  · intro hp
    obtain ⟨m, n, hmn, hn, hm, -⟩ := id hp
    refine projects_of (h.isMeasOn₁_stm G).ult (h'.isMeasOn₁_stm G).ult
      ((isDim_star_iff G h.meas.ult).2 hn) ((isDim_star_iff G h'.meas.ult).2 hm)
      (G.chkEmb.subset_iff.2 hmn) fun A hA => ?_
    rw [stm_eq] at hA
    obtain ⟨-, B, hB, h1⟩ := (mem_ustar_chk G).1 hA
    have h2 := (chk_mem_ustar_iff G h.meas.ult).2
      ((hp.mem_iff h.meas.ult h'.meas.ult hm (h'.meas.ult.sub _ hB)).1 hB)
    rw [← stm_eq, hs] at h2
    exact ae_mono (h.isMeasOn₁_stm G).ult h2 fun u _ hu => h1 _ hu

omit h' in
theorem IsMeasFor.uord_stm (hβ : IsOrd β) {f : V} (hf : IsFunc f (FinSeq Z) β) :
    uord (FinSeq (G.chkEmb Z)) (stm G Z μ) (G.chkEmb β) (G.chkEmb f) =
      G.chkEmb (uord (FinSeq Z) μ β f) := by
  have h1 := h.uord_star G hβ hf
  rwa [← stm_eq, G.chkEmb.map_FinSeq] at h1

/-- **The embeddings `π_{ν*,μ*}` and `π_{ν,μ}` agree on the ordinals.** -/
theorem MS.piMap_star_iff (hp : Projects Z μ ν) {a b : G.Ext} :
    PiMap (G.chkEmb Z) (stm G Z ν) (stm G Z μ) a b ↔
      ∃ α α', a = G.chkEmb α ∧ b = G.chkEmb α' ∧ PiMap Z ν μ α α' := by
  have hr : ∀ f m : V, G.chkEmb (lam (FinSeq Z) fun u => app f (rst u m)) =
      lam (FinSeq (G.chkEmb Z)) fun u => app (G.chkEmb f) (rst u (G.chkEmb m)) := fun f m => by
    rw [← G.chkEmb.map_FinSeq]
    exact G.chkEmb.map_lam fun u _ => by rw [← G.chkEmb.map_rst, G.chkEmb.map_app]
  have hback : ∀ m β f, IsDim Z ν m → IsOrd β → IsFunc f (FinSeq Z) β →
      PiMap (G.chkEmb Z) (stm G Z ν) (stm G Z μ) (G.chkEmb (uord (FinSeq Z) ν β f))
        (G.chkEmb (uord (FinSeq Z) μ β (lam (FinSeq Z) fun u => app f (rst u m)))) :=
    fun m β f hm hβ hf => by
      refine ⟨G.chkEmb m, G.chkEmb β, G.chkEmb f, (isDim_star_iff G h'.meas.ult).2 hm,
        G.chkEmb.isOrd_iff.2 hβ, ?_, (h'.uord_stm G hβ hf).symm, ?_⟩
      · rw [← G.chkEmb.map_FinSeq]; exact G.chkEmb.isFunc_iff.2 hf
      · rw [← h.uord_stm G hβ (isFunc_restr hf hm.1), hr]
  constructor
  · intro hab
    obtain ⟨m, β, f, hm, hβ, hf, rfl, hb⟩ := id hab
    obtain ⟨m, rfl, hm₀⟩ := exists_eq_of_isDim_star G h'.meas.ult hm
    obtain ⟨β, rfl⟩ := G.exists_eq_chk_of_isOrd hβ
    have hβ₀ := G.chkEmb.isOrd_iff.1 hβ
    rw [← G.chkEmb.map_FinSeq] at hf
    obtain ⟨g, hg, h1⟩ := h'.exists_ground G hf
    rw [G.chkEmb.map_FinSeq] at hf h1
    have hg' : IsFunc (G.chkEmb g) (FinSeq (G.chkEmb Z)) (G.chkEmb β) := by
      rw [← G.chkEmb.map_FinSeq]; exact G.chkEmb.isFunc_iff.2 hg
    have h2 : uord (FinSeq (G.chkEmb Z)) (stm G Z ν) (G.chkEmb β) f =
        G.chkEmb (uord (FinSeq Z) ν β g) := by
      rw [← h'.uord_stm G hβ₀ hg]; exact (uord_eq_iff (h'.isMeasOn₁_stm G) hβ hβ hf hg').2 h1
    refine ⟨_, _, h2, ?_, piMap_uord hm₀ hβ₀ hg⟩
    exact (hab.eq_iff (h.isMeasOn₁_stm G) (h'.isMeasOn₁_stm G) ((projects_star_iff G h h').2 hp)
      (hback m β g hm₀ hβ₀ hg)).2 h2
  · rintro ⟨α, α', rfl, rfl, m, β, f, hm, hβ, hf, rfl, rfl⟩
    exact hback m β f hm hβ hf

/-- The condition of the Martin-Solovay trees is the same in `V` and in `V[G]`. -/
theorem MS.exists_mem_piMap_star_iff (hp : Projects Z μ ν) :
    (∃ a, G.chkEmb β ∈ a ∧ PiMap (G.chkEmb Z) (stm G Z ν) (stm G Z μ) (G.chkEmb α) a) ↔
      ∃ α', β ∈ α' ∧ PiMap Z ν μ α α' := by
  constructor
  · rintro ⟨a, h1, h2⟩
    obtain ⟨α₀, α', h3, rfl, h4⟩ := (piMap_star_iff G h h' hp).1 h2
    rw [G.chkEmb.eq_iff.1 h3]
    exact ⟨α', G.chkEmb.mem_iff.1 h1, h4⟩
  · rintro ⟨α', h1, h2⟩
    exact ⟨_, G.chkEmb.mem_iff.2 h1, (piMap_star_iff G h h' hp).2 ⟨_, _, rfl, rfl, h2⟩⟩

end Projections


/-! ### Systems of measures -/

/-- `μ` is a function on `Y^{<ω}` whose values are countably additive measures on `Z^{<ω}` that are
closed under the intersections of the families that are indexed by the set `P`. -/
structure IsSysFor (P Y Z μ : V) : Prop where
  fn : IsFn μ (FinSeq Y)
  meas : ∀ s, s ∈ FinSeq Y → IsMeasFor P (FinSeq Z) (app μ s)

section Systems

variable {κ Y Z T θ s x : V}

theorem IsHomog.isSysFor {P : V} (h : IsHomog κ Y Z μ) (hκ : IsOrd κ) (hP : SizeLt P κ) :
    IsSysFor P Y Z μ := ⟨h.func.isFn, fun _ hs => (h.app_mem hs).isMeasFor (h.isMeasOn hs) hκ hP⟩

theorem IsWHomog.isSysFor {P : V} (h : IsWHomog κ Y Z μ) (hκ : IsOrd κ) (hP : SizeLt P κ) :
    IsSysFor P Y Z μ := ⟨h.inj.1.isFn, fun _ hs => (h.app_mem hs).isMeasFor (h.isMeasOn hs) hκ hP⟩

/-- The system `μ*` of a generic extension. -/
noncomputable abbrev MS.sysS (Z μ : V) : G.Ext := sysStar (G.chkEmb Z) (G.chkEmb μ)

variable (h : IsSysFor ℙ.P Y Z μ)

include h

theorem IsSysFor.dom_sysS : dom (sysS G Z μ) = FinSeq (G.chkEmb Y) := by
  rw [sysS, dom_sysStar, ← G.chkEmb.map_dom, h.fn.dom_eq, G.chkEmb.map_FinSeq]

theorem IsSysFor.app_sysS (hs : s ∈ FinSeq Y) :
    app (sysS G Z μ) (G.chkEmb s) = stm G Z (app μ s) := by
  rw [sysS, app_sysStar (by
    rw [← G.chkEmb.map_dom, G.chkEmb.mem_iff, h.fn.dom_eq]; exact hs), ← G.chkEmb.map_app]

theorem IsSysFor.isMeasOn₁_sysS {s : G.Ext} (hs : s ∈ FinSeq (G.chkEmb Y)) :
    IsMeasOn₁ (FinSeq (G.chkEmb Z)) (app (sysS G Z μ) s) := by
  rw [← G.chkEmb.map_FinSeq] at hs
  obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
  rw [h.app_sysS G hs']; exact (h.meas s hs').isMeasOn₁_stm G

theorem IsSysFor.app_sysS_rst (hs : s ∈ FinSeq Y) {n : V} (hn : n ∈ (omega : V)) :
    app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb n)) = stm G Z (app μ (rst s n)) := by
  rw [← G.chkEmb.map_rst, h.app_sysS G (rst_mem_FinSeq_of_mem_omega hs hn)]

/-- The ordinals of the Martin-Solovay tree are the same for `μ*` as for `μ`. -/
theorem IsSysFor.msB_star (hθ : IsOrd θ) :
    G.chkEmb (msB Y Z μ θ) = msB (G.chkEmb Y) (G.chkEmb Z) (sysS G Z μ) (G.chkEmb θ) := by
  rw [msB, msB, G.chkEmb.map_union, ← G.chkEmb.map_FinSeq Y]
  refine congrArg _ (G.chkEmb.map_bigU fun s hs => ?_)
  rw [h.app_sysS G hs, ← G.chkEmb.map_succ, ← (h.meas s hs).uord_stm G hθ.succ
    (isFunc_const (mem_succ.2 (.inr rfl))), ← G.chkEmb.map_FinSeq Z,
    G.chkEmb.map_lam (F' := fun _ => G.chkEmb θ) fun _ _ => rfl]

/-- The condition on two entries of an element of a Martin-Solovay tree is absolute. -/
theorem IsSysFor.cond_star_iff {a k l : V} (hs : s ∈ FinSeq Y) (hk : k ∈ (omega : V))
    (hl : l ∈ (omega : V)) (hp : Projects Z (app μ (rst s l)) (app μ (rst s k))) :
    (∃ α, app (G.chkEmb a) (G.chkEmb l) ∈ α ∧
      PiMap (G.chkEmb Z) (app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb k)))
        (app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb l))) (app (G.chkEmb a) (G.chkEmb k)) α) ↔
      ∃ α, app a l ∈ α ∧ PiMap Z (app μ (rst s k)) (app μ (rst s l)) (app a k) α := by
  rw [h.app_sysS_rst G hs hk, h.app_sysS_rst G hs hl, ← G.chkEmb.map_app, ← G.chkEmb.map_app]
  exact exists_mem_piMap_star_iff G (h.meas _ (rst_mem_FinSeq_of_mem_omega hs hl))
    (h.meas _ (rst_mem_FinSeq_of_mem_omega hs hk)) hp

/-- **The Martin-Solovay tree of `μ*` is that of `μ`**, for systems in which the measure at `s`
projects to the measures at the initial segments of `s`. -/
theorem IsSysFor.msTree_star (hθ : IsOrd θ) (hp : ∀ s n, s ∈ FinSeq Y → succ n ∈ dom s →
      Projects Z (app μ (rst s (succ n))) (app μ (rst s n))) :
    G.chkEmb (msTree Y Z μ θ) = msTree (G.chkEmb Y) (G.chkEmb Z) (sysS G Z μ) (G.chkEmb θ) := by
  rw [msTree, msTree, ← h.msB_star G hθ, ← G.chkEmb.map_FinSeq, ← G.chkEmb.map_FinSeq,
    ← G.chkEmb.map_prod]
  refine G.chkEmb.map_sep fun p hp' => ?_
  obtain ⟨s, a, hs, -, rfl⟩ := mem_prod.1 hp'
  rw [← G.chkEmb.map_pfst, ← G.chkEmb.map_psnd, pfst_opair, psnd_opair]
  have hd := dom_mem_omega hs
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← G.chkEmb.map_dom, ← G.chkEmb.map_dom, G.chkEmb.eq_iff]
  · rw [← G.chkEmb.map_dom, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, G.chkEmb.mem_iff,
      G.chkEmb.mem_iff]
  · have key : ∀ n, succ n ∈ dom s → _ := fun n hn => h.cond_star_iff G (a := a) hs
      (mem_omega_of_mem (mem_omega_of_mem hd hn) (mem_succ.2 (.inr rfl)))
      (mem_omega_of_mem hd hn) (hp s n hs hn)
    constructor
    · intro h1 n hn
      refine (key n hn).1 ?_
      rw [G.chkEmb.map_succ]
      exact h1 _ (by rw [← G.chkEmb.map_succ, ← G.chkEmb.map_dom, G.chkEmb.mem_iff]; exact hn)
    · intro h1 n hn
      rw [← G.chkEmb.map_dom] at hn
      obtain ⟨n', hn', h2⟩ := G.chkEmb.mem_map.1 hn
      obtain ⟨n, -, rfl⟩ := G.chkEmb.mem_map.1 (h2 ▸ mem_succ.2 (.inr rfl) : n ∈ G.chkEmb n')
      rw [← G.chkEmb.map_succ, G.chkEmb.eq_iff] at h2
      subst h2
      have h3 := (key n hn').2 (h1 n hn')
      rwa [G.chkEmb.map_succ] at h3

/-- The Martin-Solovay tree of `μ*` in the sense of Definition 2.18 is that of `μ`. -/
theorem IsSysFor.wmsTree_star (hθ : IsOrd θ) :
    G.chkEmb (wmsTree Y Z μ θ) = wmsTree (G.chkEmb Y) (G.chkEmb Z) (sysS G Z μ) (G.chkEmb θ) := by
  rw [wmsTree, wmsTree, ← h.msB_star G hθ, ← G.chkEmb.map_FinSeq, ← G.chkEmb.map_FinSeq,
    ← G.chkEmb.map_prod]
  refine G.chkEmb.map_sep fun p hp' => ?_
  obtain ⟨s, a, hs, -, rfl⟩ := mem_prod.1 hp'
  rw [← G.chkEmb.map_pfst, ← G.chkEmb.map_psnd, pfst_opair, psnd_opair]
  have hd := dom_mem_omega hs
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← G.chkEmb.map_dom, ← G.chkEmb.map_dom, G.chkEmb.eq_iff]
  · rw [← G.chkEmb.map_dom, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, G.chkEmb.mem_iff,
      G.chkEmb.mem_iff]
  · have hpr : ∀ e k, e ∈ (omega : V) → k ∈ (omega : V) →
        (Projects (G.chkEmb Z) (app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb k)))
          (app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb e))) ↔
          Projects Z (app μ (rst s k)) (app μ (rst s e))) := fun e k he hk => by
      rw [h.app_sysS_rst G hs hk, h.app_sysS_rst G hs he]
      exact projects_star_iff G (h.meas _ (rst_mem_FinSeq_of_mem_omega hs hk))
        (h.meas _ (rst_mem_FinSeq_of_mem_omega hs he))
    constructor
    · intro h1 e k hek hk hp
      have hk' := mem_omega_of_mem hd hk
      have he' := mem_omega_of_mem hk' hek
      exact (h.cond_star_iff G hs he' hk' hp).1 (h1 _ _ (G.chkEmb.mem_iff.2 hek)
        (by rw [← G.chkEmb.map_dom, G.chkEmb.mem_iff]; exact hk) ((hpr e k he' hk').2 hp))
    · intro h1 e k hek hk hp
      rw [← G.chkEmb.map_dom] at hk
      obtain ⟨k, hk₀, rfl⟩ := G.chkEmb.mem_map.1 hk
      obtain ⟨e, he₀, rfl⟩ := G.chkEmb.mem_map.1 hek
      have hk' := mem_omega_of_mem hd hk₀
      have he' := mem_omega_of_mem hk' he₀
      have hp' := (hpr e k he' hk').1 hp
      exact (h.cond_star_iff G hs he' hk' hp').2 (h1 e k he₀ hk₀ hp')

end Systems

section SystemsOfV

variable {κ Y Z T θ s x : V}

theorem IsSysFor.isMeasOn_sysS (hκ : IsOrd κ) (hℙ : SizeLt ℙ.P κ) (h : IsSysFor ℙ.P Y Z μ)
    (h' : ∀ s, s ∈ FinSeq Y → IsMeasOn κ (FinSeq Z) (app μ s)) {s : G.Ext}
    (hs : s ∈ FinSeq (G.chkEmb Y)) :
    IsMeasOn (G.chkEmb κ) (FinSeq (G.chkEmb Z)) (app (sysS G Z μ) s) := by
  rw [← G.chkEmb.map_FinSeq] at hs
  obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
  rw [h.app_sysS G hs', stm_eq, ← G.chkEmb.map_FinSeq]
  exact isMeasOn_star_small G hκ (h' s hs') hℙ

theorem IsSysFor.isFunc_sysS (h : IsSysFor ℙ.P Y Z μ) :
    IsFunc (sysS G Z μ) (FinSeq (G.chkEmb Y)) (meas₁ (G.chkEmb Z)) := by
  have h1 := isFn_sysStar (G.chkEmb Z) (G.chkEmb μ)
  rw [← dom_sysStar (Z := G.chkEmb Z), h.dom_sysS G] at h1
  exact h1.isFunc fun s hs => mem_meas₁.2 (h.isMeasOn₁_sysS G hs)

/-- The system `μ*` of a homogeneity system `μ` is a homogeneity system. -/
theorem MS.isHomog_sysS (hκ : IsOrd κ) (hℙ : SizeLt ℙ.P κ) (h : IsHomog κ Y Z μ) :
    IsHomog (G.chkEmb κ) (G.chkEmb Y) (G.chkEmb Z) (sysS G Z μ) := by
  have h0 := h.isSysFor hκ hℙ
  refine ⟨h0.isFunc_sysS G, fun s hs => mem_meas.2 (h0.isMeasOn_sysS G hκ hℙ
    (fun _ => h.isMeasOn) hs), fun t ht => ?_, fun s t hs ht hst => ?_⟩
  · rw [← G.chkEmb.map_FinSeq] at ht
    obtain ⟨t, ht', rfl⟩ := G.chkEmb.mem_map.1 ht
    rw [h0.app_sysS G ht', ← G.chkEmb.map_dom]
    exact (isDim_star_iff G (h.app_mem ht').ult).2 (h.dim t ht')
  · rw [← G.chkEmb.map_FinSeq] at hs ht
    obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
    obtain ⟨t, ht', rfl⟩ := G.chkEmb.mem_map.1 ht
    rw [h0.app_sysS G hs', h0.app_sysS G ht']
    exact (projects_star_iff G (h0.meas t ht') (h0.meas s hs')).2
      (h.proj s t hs' ht' (G.chkEmb.subset_iff.1 hst))

/-- The system `μ*` of a weak homogeneity system `μ` is a weak homogeneity system. -/
theorem MS.isWHomog_sysS (hκ : IsOrd κ) (hℙ : SizeLt ℙ.P κ) (h : IsWHomog κ Y Z μ) :
    IsWHomog (G.chkEmb κ) (G.chkEmb Y) (G.chkEmb Z) (sysS G Z μ) := by
  have h0 := h.isSysFor hκ hℙ
  refine ⟨⟨h0.isFunc_sysS G, fun s t hs ht hst => ?_⟩, fun s hs => mem_meas.2 (h0.isMeasOn_sysS G hκ
    hℙ (fun _ => h.isMeasOn) hs), fun s hs => ?_, fun s ν hs hν hp => ?_⟩
  · rw [← G.chkEmb.map_FinSeq] at hs ht
    obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
    obtain ⟨t, ht', rfl⟩ := G.chkEmb.mem_map.1 ht
    rw [h0.app_sysS G hs', h0.app_sysS G ht', stm_eq, stm_eq] at hst
    rw [h.inj.2 s t hs' ht' (ustar_inj G (h.app_mem hs').ult (h.app_mem ht').ult hst)]
  · rw [← G.chkEmb.map_FinSeq] at hs
    obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
    obtain ⟨n, hn, hd⟩ := h.dim s hs'
    refine ⟨G.chkEmb n, ?_, ?_⟩
    · rw [← G.chkEmb.map_dom]; exact G.chkEmb.subset_iff.2 hn
    · rw [h0.app_sysS G hs']; exact (isDim_star_iff G (h.app_mem hs').ult).2 hd
  · rw [← G.chkEmb.map_FinSeq] at hs
    obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
    rw [h0.app_sysS G hs'] at hp
    have hμs := h.app_mem hs'
    have hS := (h0.meas s hs').isMeasOn₁_stm G
    have hνU := (mem_meas₁.1 hν).ult
    obtain ⟨m, n, hmn, hn, hm, -⟩ := id hp
    obtain ⟨n, rfl, hn'⟩ := exists_eq_of_isDim_star G hμs.ult hn
    obtain ⟨m, hm', rfl⟩ := G.chkEmb.exists_omega hm.1
    replace hmn := G.chkEmb.subset_iff.1 hmn
    have hρ := hμs.mprj hm'
    obtain ⟨i, hi, h1⟩ := h.proj s _ hs' (mem_meas₁.2 hρ) (projects_mprj hμs.ult hn' hm' hmn)
    refine ⟨G.chkEmb i, G.chkEmb.mem_omega_iff.2 hi, ?_⟩
    have hsi := h0.meas _ (rst_mem_FinSeq_of_mem_omega hs' hi)
    rw [h0.app_sysS_rst G hs' hi]
    refine ((projects_star_iff G (h0.meas s hs') hsi).2 ?_).unique hS.ult
      (hsi.isMeasOn₁_stm G).ult hνU hp ((isDim_star_iff G hsi.meas.ult).2 ?_) hm
    · rw [h1]; exact projects_mprj hμs.ult hn' hm' hmn
    · rw [h1]; exact isDim_mprj hμs.ult hn' hm' hmn

end SystemsOfV

/-! ### Cardinalities in small extensions -/

section Cardinals

variable {κ θ S A B : V}

/-- If `A ∈ V` injects into `B ∈ V` in `V[G]`, then `A` injects into `P × B` in `V`. -/
theorem MS.leC_prod_of_chk (h : G.chkEmb A ≼ᶜ G.chkEmb B) : A ≼ᶜ prod ℙ.P B := by
  obtain ⟨f, hf, hinj⟩ := h
  obtain ⟨Q, hQ, hQ1, -⟩ := G.exists_decides f
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨H, hH, h1⟩ := exists_fn (R := fun a z => z ∈ prod ℙ.P B ∧ Q (pfst z) a (psnd z) ∧
      ∀ a', a' ∈ A → Q (pfst z) a' (psnd z) → a' = a) A fun a ha => by
    obtain ⟨b, hb, h2⟩ := G.chkEmb.mem_map.1 (hf.app_mem (G.chkEmb.mem_iff.2 ha))
    obtain ⟨p, hp, h3⟩ := (hQ1 a b).2 h2
    refine ⟨opair p b, opair_mem_prod.2 ⟨G.mem_P hp, hb⟩, ?_⟩
    simp only [pfst_opair, psnd_opair]
    exact ⟨h3, fun a' ha' h4 => G.chkEmb.eq_iff.1 (hinj _ _ (G.chkEmb.mem_iff.2 ha')
      (G.chkEmb.mem_iff.2 ha) (((hQ1 a' b).1 ⟨p, hp, h4⟩).trans h2.symm))⟩
  refine ⟨H, hH.isFunc fun a ha => (h1 a ha).1, fun a a' ha ha' he => ?_⟩
  exact (h1 a' ha').2.2 a ha (he ▸ (h1 a ha).2.1)

/-- An ordinal that does not inject into an infinite set `S ∈ V` does not inject into it in an
extension by a poset that injects into `S`. -/
theorem MS.not_leC_chk_of_leC (hS : ¬ θ ≼ᶜ S) (hω : omega ≼ᶜ S) (hP : ℙ.P ≼ᶜ S) :
    ¬ G.chkEmb θ ≼ᶜ G.chkEmb S := fun h =>
  hS ((leC_prod_of_chk G h).trans ((prod_leC hP (LeC.refl S)).trans (square_leC hω)))

/-- If a product is infinite, then so is one of the factors. -/
theorem MS.omega_leC_or_of_prod (h : (omega : V) ≼ᶜ prod A B) : omega ≼ᶜ A ∨ omega ≼ᶜ B := by
  by_contra hcon
  push Not at hcon
  have key : ∀ C : V, ¬ omega ≼ᶜ C → ∃ k, k ∈ (omega : V) ∧ C ≼ᶜ k := fun C hC => by
    obtain ⟨k, hk, h1, h2⟩ := exists_card C
    exact ⟨k, (hk.1.mem_or_subset isOrd_omega).resolve_right fun h3 =>
      hC ((leC_of_subset h3).trans h2), h1⟩
  obtain ⟨k, hk, h1⟩ := key A hcon.1
  obtain ⟨m, hm, h2⟩ := key B hcon.2
  obtain ⟨j, hj, h3⟩ := mem_Vs'.1 (prod_mem_Vs isLim_omega (ord_mem_Vs isLim_omega hk)
    (ord_mem_Vs isLim_omega hm))
  exact not_omega_leC_of_mem_fins (Vs_mem_fins hj)
    ((h.trans (prod_leC h1 h2)).trans (leC_of_subset h3))

/-- **Small extensions do not collapse the bound of the Martin-Solovay trees.** Let `θ ≥ κ` be an
ordinal that does not inject into `S ∈ V`. Then it does not inject into `S` in an extension by a
poset of size less than the cardinal `κ`. -/
theorem MS.not_leC_chk (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (hθ : IsOrd θ) (hκθ : κ ⊆ θ)
    (hS : ¬ θ ≼ᶜ S) : ¬ G.chkEmb θ ≼ᶜ G.chkEmb S := fun h => by
  rcases hθ.mem_or_subset isOrd_omega with h1 | h1
  · obtain ⟨f, hf, hinj⟩ := h
    obtain ⟨f, -, rfl⟩ := G.chkEmb.exists_fin_func h1 hf
    exact hS ⟨f, G.chkEmb.isInj_iff.1 ⟨hf, hinj⟩⟩
  · have h2 := leC_prod_of_chk G h
    have key : omega ≼ᶜ ℙ.P → S ≼ᶜ ℙ.P → False := fun h3 h4 => by
      have h5 : θ ≼ᶜ ℙ.P := h2.trans ((prod_leC (LeC.refl _) h4).trans (square_leC h3))
      obtain ⟨α, hα, h6⟩ := hℙ
      exact hκ.2 α hα (((leC_of_subset hκθ).trans h5).trans h6)
    rcases leC_total S ℙ.P with h3 | h3
    · exact key ((omega_leC_or_of_prod ((leC_of_subset h1).trans h2)).elim id (·.trans h3)) h3
    · exact not_leC_chk_of_leC G hS
        ((omega_leC_or_of_prod ((leC_of_subset h1).trans h2)).elim (·.trans h3) id) h3 h

end Cardinals

end DerivedModel
