module

public import DerivedModel.Section2.Closure
public import DerivedModel.Section2.MartinSolovaySmall
public import DerivedModel.Section5.NormalUltrafilters
public import DerivedModel.Section6.Indiscernibles

/-!
# Normal measures on measurable cardinals and small forcing

The measure for the indiscernibles of Remark 6.6 of J. R. Steel, *The derived model theorem*.

* `IsMeasurable.exists_isNormalUlt`: a measurable cardinal carries a normal ultrafilter.
* `NrmBase κ B`: the set `B` is a base of a normal ultrafilter on the inaccessible cardinal `κ`. The
  sharp is defined from a base, since a normal ultrafilter of `V` is only a base of a normal
  ultrafilter in a generic extension.
* `IsNormalUlt.nrmBase_chk`: a normal ultrafilter on `κ` is a base of a normal ultrafilter in the
  extensions by partial orders of size less than `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V] {n : ℕ}

/-- `B` is a base of a normal ultrafilter on the inaccessible cardinal `κ`. -/
def NrmBase (κ B : V) : Prop :=
  ∃ U, IsNrm κ U ∧ B ⊆ U ∧ ∀ Z, Z ∈ U → ∃ C, C ∈ B ∧ C ⊆ Z ∧ C ⊆ κ

end Defs

section Normal

variable [IsZFC V] {κ μ ν : V}

/-- A measurable cardinal carries a normal ultrafilter: the image of a nonprincipal `κ`-additive
measure under a function that represents the least ordinal above the constant functions. -/
theorem IsMeasurable.exists_isNormalUlt (h : IsMeasurable κ) :
    ∃ ν, IsNormalUlt κ ν := by
  classical
  obtain ⟨hκ, hω, μ, hμ, hnp⟩ := h
  have hlim := isLim_of_isCard hκ hω
  have hκo := hκ.1
  have hμ₁ : IsMeasOn₁ κ μ := ⟨hμ.ult, fun F hF hFω => hμ.add F hF ⟨omega, hω, hFω⟩⟩
  -- every bounded function is constant almost everywhere
  have hbd : ∀ {G : V → V}, (DT fun c : Fin 1 → V => G (c 0)) → ∀ γ, γ ∈ κ →
      sep κ (fun α => G α ∈ γ) ∈ μ → ∃ β, β ∈ γ ∧ sep κ (fun α => G α = β) ∈ μ :=
    fun {G} hG γ hγ h1 => by
      have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
        hG.subst (t := fun _ => _) fun _ => hf
      exact hμ.ae_bex hκo ⟨γ, hγ, .refl γ⟩ (P := fun β α => G α = β)
        (ae_mono hμ.ult h1 fun α _ h2 => ⟨_, h2, rfl⟩)
  let B : V := sep (funcs κ κ) fun f => ∀ γ, γ ∈ κ → sep κ (fun α => γ ∈ app f α) ∈ μ
  have hid : lam κ (fun α => α) ∈ B := by
    refine (mem_sep).2 ⟨mem_funcs.2 ((isFn_lam _).isFunc fun α hα => by rwa [app_lam hα]),
      fun γ hγ => ?_⟩
    by_contra hcon
    obtain ⟨β, -, h2⟩ := hbd (G := fun α => α) (by prove_def) _ (hlim.2.2 γ hγ)
      (ae_mono hμ.ult ((ae_not_iff hμ.ult).2 hcon) fun α hα h2 => by
        rw [app_lam hα] at h2
        exact ((hκo.mem hα).mem_succ_iff (hκo.mem hγ)).2
          (((hκo.mem hγ).not_mem_iff (hκo.mem hα)).1 h2))
    refine hnp β (hμ.ult.up _ _ h2 (fun x hx => mem_upair.2 (.inl ((mem_sep).1 hx).2)) fun x hx => ?_)
    obtain ⟨α, hα, h3⟩ := ae_exists hμ.ult h2
    rcases mem_upair.1 hx with rfl | rfl <;> exact h3 ▸ hα
  obtain ⟨f, hfB, hmin⟩ := exists_min_memU hμ₁ (S := funcs κ κ) (B := B)
    (fun x hx => ((mem_sep).1 hx).1) ⟨_, hid⟩
  obtain ⟨hf, hfu⟩ := (mem_sep).1 hfB
  have hf := mem_funcs.1 hf
  have hJ : sep κ (fun α => app f α ∈ κ) ∈ μ := ae_of_forall hμ.ult fun α hα => hf.app_mem hα
  refine ⟨img κ κ (app f) μ, hκ, hω, hμ.image hJ, fun α hα h1 => ?_, fun g hg h1 => ?_⟩
  · obtain ⟨-, h2⟩ := (mem_img (by prove_def)).1 h1
    obtain ⟨β, -, h3, h4⟩ := ae_exists hμ.ult (ae_and hμ.ult h2 (hfu α hα))
    rcases mem_upair.1 h3 with h5 | h5 <;> exact mem_irrefl _ (h5 ▸ h4 : α ∈ α)
  · have h2 := (ae_img_iff hμ.ult hJ (P := fun β => app g β ∈ β) (by prove_def) (by prove_def)).1 h1
    let k : V := lam κ fun α => if app g (app f α) ∈ κ then app g (app f α) else ∅
    have hkd : DT fun c : Fin 1 → V => if app g (app f (c 0)) ∈ κ then app g (app f (c 0)) else ∅ :=
      .ite (by prove_def) (by prove_def) (by prove_def)
    have hk : ∀ α, α ∈ κ → app g (app f α) ∈ κ → app k α = app g (app f α) := fun α hα h3 => by
      rw [app_lam hα hkd, ite_eq_left h3]
    have hkm : MemU κ μ k f := ae_mono hμ.ult h2 fun α hα h3 => by
      rw [hk α hα (hκo.trans h3 (hf.app_mem hα))]; exact h3
    have hkB : k ∉ B := fun h3 => hmin k h3 hkm
    have hkf : k ∈ funcs κ κ := mem_funcs.2 ((isFn_lam _ hkd).isFunc fun α hα => by
      rw [app_lam hα hkd]; split_ifs with h3
      · exact h3
      · exact empty_mem_lim hlim)
    have h3 : ∃ γ, γ ∈ κ ∧ sep κ (fun α => γ ∈ app k α) ∉ μ := by
      by_contra h4; push Not at h4; exact hkB ((mem_sep).2 ⟨hkf, h4⟩)
    obtain ⟨γ, hγ, h3⟩ := h3
    obtain ⟨β, -, h4⟩ := hbd (G := app k) (by prove_def) _ (hlim.2.2 γ hγ)
      (ae_mono hμ.ult ((ae_not_iff hμ.ult).2 h3) fun α hα h2 =>
        ((hκo.mem ((mem_funcs.1 hkf).app_mem hα)).mem_succ_iff (hκo.mem hγ)).2
          (((hκo.mem hγ).not_mem_iff (hκo.mem ((mem_funcs.1 hkf).app_mem hα))).1 h2))
    refine ⟨β, (ae_img_iff hμ.ult hJ (P := fun α => app g α = β) (by prove_def) (by prove_def)).2
      (ae_mono hμ.ult (ae_and hμ.ult h2 h4) fun α hα h5 => ?_)⟩
    rw [← hk α hα (hκo.trans h5.1 (hf.app_mem hα))]; exact h5.2

/-- The ultrafilter on `V_κ` that is generated by a normal ultrafilter on `κ`. -/
theorem IsNormalUlt.isNrm (h : IsNormalUlt κ ν) (hκ : IsInacc κ) :
    IsNrm κ (sep (power (Vs κ)) fun Z => Z ∩ κ ∈ ν) := by
  have hu := h.meas.ult
  have hκo := hκ.isLim.1
  have hκV : κ ⊆ Vs κ := fun z hz => ord_mem_Vs hκ.isLim hz
  have hm : ∀ Z, Z ∈ sep (power (Vs κ)) (fun Z => Z ∩ κ ∈ ν) ↔ Z ⊆ Vs κ ∧ Z ∩ κ ∈ ν := fun Z => by
    rw [mem_sep, mem_power]
  have hs : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) → sep κ P ∈ ν →
      sep κ P ∈ sep (power (Vs κ)) fun Z => Z ∩ κ ∈ ν := fun hP h1 =>
    (hm _).2 ⟨fun z hz => hκV z ((mem_sep hP).1 hz).1, by
      rwa [show sep κ _ ∩ κ = sep κ _ from SetModel.ext fun z => by
        rw [mem_inter]; exact and_iff_left_of_imp fun hz => ((mem_sep hP).1 hz).1] ⟩
  have hae : ∀ {Z}, Z ∩ κ ∈ ν ↔ sep κ (fun y => y ∈ Z) ∈ ν := fun {Z} => by
    rw [show Z ∩ κ = sep κ (fun y => y ∈ Z) from SetModel.ext fun z => by
      rw [mem_inter, mem_sep, and_comm] ]
  refine ⟨hκ, ⟨fun Z hZ => ((hm Z).1 hZ).1, fun Z Z' hZ h1 h2 => (hm _).2 ⟨h2, hae.2 (ae_mono hu
    (hae.1 ((hm Z).1 hZ).2) fun y _ hy => h1 y hy)⟩, fun I F hI hF => (hm _).2
      ⟨fun z hz => ((mem_sep).1 hz).1, hae.2 (ae_mono hu (h.meas.ae_ball hκo (hκ.sizeLt_of_mem hI)
        (P := fun i y => y ∈ app F i) fun i hi => hae.1 ((hm _).1 (hF i hi)).2) fun y hy h1 =>
          (mem_sep).2 ⟨hκV y hy, h1⟩)⟩, fun I F hI hF h1 => ?_⟩, ?_, fun γ hγ => hs (by prove_def)
            (h.ae_gt hγ), fun F hF => hs (by prove_def) ?_⟩
  · obtain ⟨i, hi, h2⟩ := h.meas.ae_bex hκo (hκ.sizeLt_of_mem hI) (P := fun i y => y ∈ app F i)
      (ae_mono hu (hae.1 ((hm _).1 h1).2) fun y _ hy => ((mem_sep).1 hy).2)
    exact ⟨i, hi, (hm _).2 ⟨hF i hi, hae.2 h2⟩⟩
  · refine (hm _).2 ⟨hκV, ?_⟩
    rw [show κ ∩ κ = κ from SetModel.ext fun z => by rw [mem_inter, and_self] ]; exact hu.top_mem
  · by_contra hcon
    have h1 := (ae_not_iff hu).2 hcon
    let g : V := lam κ fun β => lst fun α => α ∈ β ∧ β ∉ app F α
    have hg : ∀ β, β ∈ κ → (¬ ∀ α, α ∈ β → β ∈ app F α) → app g β ∈ β ∧ β ∉ app F (app g β) :=
      fun β hβ h2 => by
        push Not at h2
        obtain ⟨α, hα, h3⟩ := h2
        rw [app_lam hβ]
        exact (lst_spec (P := fun α => α ∈ β ∧ β ∉ app F α) (hκo.mem (hκo.trans hα hβ)) ⟨hα, h3⟩
          (by prove_def)).2.1
    obtain ⟨γ, h2⟩ := h.normal g (isFn_lam _) (ae_mono hu h1 fun β hβ h2 => (hg β hβ h2).1)
    have h3 := ae_and hu h1 h2
    obtain ⟨β₀, hβ₀, h4, h5⟩ := ae_exists hu h3
    have hγ : γ ∈ κ := h5 ▸ hκo.trans (hg β₀ hβ₀ h4).1 hβ₀
    obtain ⟨β, hβ, h6, h7⟩ := ae_exists hu (ae_and hu h3 (hae.1 ((hm _).1 (hF γ hγ)).2))
    exact (hg β hβ h6.1).2 (h6.2 ▸ h7)

theorem IsNormalUlt.nrmBase (h : IsNormalUlt κ ν) (hκ : IsInacc κ) : NrmBase κ ν := by
  have hκV : κ ⊆ Vs κ := fun z hz => ord_mem_Vs hκ.isLim hz
  refine ⟨_, h.isNrm hκ, fun Z hZ => ?_, fun Z hZ => ⟨Z ∩ κ, ((mem_sep).1 hZ).2,
    fun z hz => (mem_inter.1 hz).1, fun z hz => (mem_inter.1 hz).2⟩⟩
  have h1 := h.meas.ult.sub Z hZ
  refine (mem_sep).2 ⟨mem_power.2 fun z hz => hκV z (h1 z hz), ?_⟩
  rwa [show Z ∩ κ = Z from SetModel.ext fun z => by
    rw [mem_inter]; exact and_iff_left_of_imp (h1 z)]

end Normal

section Forcing

variable [IsZFC V] {κ ν : V} {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- A normal ultrafilter on `κ` generates a normal ultrafilter in the extensions by partial orders
of size less than `κ`. -/
theorem IsNormalUlt.star (h : IsNormalUlt κ ν) (hκ : IsInacc κ) (hℙ : SizeLt ℙ.P κ)
    (hκG : IsInacc (G.chkEmb κ)) :
    IsNormalUlt (G.chkEmb κ) (ustar (G.chkEmb κ) (G.chkEmb ν)) := by
  classical
  have hκo := hκ.isLim.1
  have hν₁ : IsMeasOn₁ κ ν := ⟨h.meas.ult, fun F hF hFω => h.meas.add F hF ⟨omega, hκ.2.1, hFω⟩⟩
  have hF := hν₁.isMeasFor h.meas hκo hℙ
  have h1 := isMeasOn_star_small G hκo h.meas hℙ
  refine ⟨hκG.1.isCard, by rw [← G.chkEmb.map_omega, G.chkEmb.mem_iff]; exact hκ.2.1, h1,
    fun α hα h2 => ?_, fun f hf h2 => ?_⟩
  · obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    rw [← G.chkEmb.map_upair, MS.chk_mem_ustar_iff G h.meas.ult] at h2
    exact h.nonprincipal α hα' h2
  · have hlim := hκG.isLim
    let f' : G.Ext := lam (G.chkEmb κ) fun α => if app f α ∈ G.chkEmb κ then app f α else ∅
    have hd : DT fun c : Fin 1 → G.Ext => if app f (c 0) ∈ G.chkEmb κ then app f (c 0) else ∅ :=
      .ite (by prove_def) (by prove_def) (by prove_def)
    have hf' : IsFunc f' (G.chkEmb κ) (G.chkEmb κ) := (isFn_lam _ hd).isFunc fun α hα => by
      rw [app_lam hα hd]; split_ifs with h3
      · exact h3
      · exact empty_mem_lim hlim
    obtain ⟨g, hg, h3⟩ := hF.exists_ground G hf'
    have h4 : sep (G.chkEmb κ) (fun α => app f α = app (G.chkEmb g) α ∧ app f α ∈ α) ∈
        ustar (G.chkEmb κ) (G.chkEmb ν) := ae_mono h1.ult (ae_and h1.ult h2 h3) fun α hα h5 => by
      have h6 : app f α ∈ G.chkEmb κ := hlim.1.trans h5.1 hα
      have h7 := h5.2
      rw [app_lam hα hd, ite_eq_left h6] at h7
      exact ⟨h7, h5.1⟩
    obtain ⟨β, h5⟩ := h.normal g hg.isFn ((hF.ae_star_iff G (P := fun α => app g α ∈ α)
      (P' := fun α => app (G.chkEmb g) α ∈ α) fun u _ => by
        rw [← G.chkEmb.map_app, G.chkEmb.mem_iff]).1 (ae_mono h1.ult h4 fun α _ h5 => h5.1 ▸ h5.2))
    refine ⟨G.chkEmb β, ae_mono h1.ult (ae_and h1.ult h4 ((hF.ae_star_iff G
      (P := fun α => app g α = β) (P' := fun α => app (G.chkEmb g) α = G.chkEmb β) fun u _ => by
        rw [← G.chkEmb.map_app, G.chkEmb.eq_iff]).2 h5)) fun α _ h6 => h6.1.1.trans h6.2⟩

theorem IsNormalUlt.nrmBase_chk (h : IsNormalUlt κ ν) (hκ : IsInacc κ) (hℙ : SizeLt ℙ.P κ)
    (hκG : IsInacc (G.chkEmb κ)) : NrmBase (G.chkEmb κ) (G.chkEmb ν) := by
  obtain ⟨U, hU, h1, h2⟩ := (h.star G hκ hℙ hκG).nrmBase hκG
  refine ⟨U, hU, fun Z hZ => ?_, fun Z hZ => ?_⟩
  · obtain ⟨Z, hZ', rfl⟩ := G.chkEmb.mem_map.1 hZ
    exact h1 _ ((MS.chk_mem_ustar_iff G h.meas.ult).2 hZ')
  · obtain ⟨C, hC, h3, h4⟩ := h2 Z hZ
    obtain ⟨-, C', hC', h5⟩ := (MS.mem_ustar_chk G).1 hC
    exact ⟨_, G.chkEmb.mem_iff.2 hC', fun z hz => h3 z (h5 z hz), fun z hz => h4 z (h5 z hz)⟩

end Forcing

end DerivedModel
