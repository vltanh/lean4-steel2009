module

public import DerivedModel.Basic.Sharp
public import DerivedModel.Section6.SharpForcing
public import DerivedModel.Section6.SharpNormal
public import DerivedModel.Section7.Lemma7_4Production

/-!
# The sharp of the reals from a normal measure, and `Hom_{<l}`

Let `κ` be a measurable cardinal above a limit `l` of Woodin cardinals.

* `shp κ B`: the set of the reals that code a formula, a real and a natural number `n` such that the
  formula is true in `L_κ(ℝ)` at the real and at `n` indiscernibles, for the base `B` of a normal
  ultrafilter on `κ`.
* `mem_shp_iff_ext`: the set `shp κ B` has the same meaning in `V` and in its extensions by partial
  orders of size less than `l`.
* `exists_isSharp_homLt`: the sharp of `ℝ` exists and belongs to `Hom_{<l}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The real `y` belongs to the sharp of `ℝ`. -/
def InShp (y : V) : Prop := ∃ B, IsSharp (∅ : V) B ∧ y ∈ B

theorem IsSharp.inShp_iff {B y : V} (h : IsSharp ∅ B) : InShp y ↔ y ∈ B :=
  ⟨fun ⟨B', h1, h2⟩ => by rwa [h1.unique h] at h2, fun h1 => ⟨B, h, h1⟩⟩

end Defs

section Definability

open Sharp

variable {k : ℕ} {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin k → A) → A}

@[defnu] theorem up_sharpTr (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => Sharp.Tr (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold Sharp.Tr; prove_up

@[defnu] theorem ut_sharpFv (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => Fv (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold Fv; prove_up

@[defnu] theorem up_sharpIncS (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => IncS (f₁ A c) (f₂ A c) (f₃ A c) := by unfold IncS; prove_up

@[defnu] theorem up_isGam (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsGam (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  have h : ∀ (A : ZModel.{u}) (c s B α i : A), IsGam c s B α i ↔ (IsLim α ∧ IsFn i α ∧
      (∀ ξ, ξ ∈ α → IsOrd (app i ξ)) ∧
      (∀ η, η ∈ α → ∀ ξ, ξ ∈ η → app i ξ ∈ app i η) ∧ (∀ ξ, ξ ∈ α → IsZFs (Lv (opair c s) (app i ξ))) ∧
      (∀ η, η ∈ α → ∀ ξ, ξ ∈ η → ∀ k, k ∈ Vs (omega : A) → ∀ q, q ∈ FinSeq (Lv (opair c s) (app i ξ)) →
        (q ∈ Sat (Lv (opair c s) (app i ξ)) k ↔ q ∈ Sat (Lv (opair c s) (app i η)) k)) ∧
      ∀ y, y ∈ s → ∀ v, IncS v (succ (tg y)) α →
        (y ∈ B ↔ Sharp.Tr (opair c s) (cmp i v) (tg y) (tg (odd y)) (odd (odd y)))) ∧
      (∀ γ, γ ∈ α → IsLim γ → ∀ δ, δ ∈ app i γ → ∃ ξ, ξ ∈ γ ∧ δ ∈ app i ξ) ∧
      ∀ γ, γ ∈ succ α → IsLim γ → ∀ ξ, ξ ∈ γ → ∀ x, x ∈ Lv (opair c s) (app i ξ) →
        ∃ n, n ∈ (omega : A) ∧ ∃ v, IncS v (succ n) γ ∧ ∃ t, t ∈ s ∧ x = Fv (opair c s) (cmp i v) n t :=
    fun A c s B α i =>
      ⟨fun h => ⟨⟨h.lim, h.isFn, h.isOrd, h.mono, h.isZFs, h.chain, h.type⟩, h.cont, h.gen⟩,
        fun ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩⟩
  simp only [h]
  prove_up

@[defnu] theorem up_isSharp (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => IsSharp (f₁ A c) (f₂ A c) := by
  unfold IsSharp; prove_up

theorem up_inShp : UP.{u} fun _ (c : Fin 1 → _) => InShp (c 0) := by unfold InShp; prove_up

end Definability

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l κ B y : V}

theorem map_hfe_endEmb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (k : W) : e (hfe k) = hfe (e k) :=
  Sharp.s1t_map (f := fun _ c => hfe (c 0)) (Sharp.S1T.hfe (.var 0)) e ![k]

omit [Countable V] in
/-- The axiom of choice gives dependent choice for relations on a set. -/
theorem dcon_of_choice (S : V) : DCon S := fun R x₀ hx₀ h => by
  obtain ⟨f, hf, h0, h1⟩ := exists_dc (S := S) (s₀ := x₀) (R := fun _ x y => opair x y ∈ R)
    (by prove_def) hx₀
    (fun _ _ x hx => h x hx)
  exact ⟨f, hf, h0, h1⟩

/-- The set `shp κ B` has the same elements among the reals of `V` in `V` and in the extensions of
`V` by partial orders of size less than `l`. -/
theorem mem_shp_iff_ext (hl : IsLimWoodin l) (hB : NrmBase κ B) (hlκ : l ∈ κ) (hy : y ∈ Rl V)
    {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ)
    (hBG : NrmBase (G.chkEmb κ) (G.chkEmb B)) :
    y ∈ shp κ B ↔ G.chkEmb y ∈ shp (G.chkEmb κ) (G.chkEmb B) := by
  rw [mem_shp, mem_shp, and_iff_right hy, and_iff_right (G.chkEmb.mem_Rl_iff.2 hy),
    nrmTr_iff_ext hl hB hlκ (tg_mem hy) (hfe_mem (tg_mem (odd_mem hy))) (odd_mem (odd_mem hy)) hℙ G hBG,
    G.chkEmb.map_tg, G.chkEmb.map_odd, G.chkEmb.map_odd, map_hfe_endEmb, G.chkEmb.map_tg,
    G.chkEmb.map_odd]

omit [Countable V] in
theorem IsNormalUlt.isInacc_chk {ν : V} (h : IsNormalUlt κ ν) (hκ : IsInacc κ) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P κ) (G : Generic ℙ) : IsInacc (G.chkEmb κ) := by
  have h1 := isMeas_star_small G hκ.isLim.1 h.meas hℙ
  have h2 := G.smallCard_chk hκ.smallCard hℙ
  refine IsMeas.isInacc h1 h2.1.isCard h2.2.1 fun α h3 => ?_
  have hα : α ∈ G.chkEmb κ := h1.ult.sub _ h3 _ (by simp)
  obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
  rw [← G.chkEmb.map_upair, MS.chk_mem_ustar_iff G h.meas.ult] at h3
  exact h.nonprincipal α hα' h3

omit [Countable V] in
theorem IsNormalUlt.isMeasurable {ν : V} (h : IsNormalUlt κ ν) : IsMeasurable κ :=
  ⟨h.card, h.omega_mem, ν, h.meas, fun α h1 => h.nonprincipal α (h.meas.ult.sub _ h1 _ (by simp)) h1⟩

omit [Countable V] in
/-- A measurable cardinal remains measurable in the extensions by partial orders of smaller size. -/
theorem IsMeasurable.chk_of_sizeLt (h : IsMeasurable κ) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P κ)
    (G : Generic ℙ) : IsMeasurable (G.chkEmb κ) := by
  obtain ⟨ν, hν⟩ := h.exists_isNormalUlt
  exact (hν.star G h.isInacc hℙ (hν.isInacc_chk h.isInacc hℙ G)).isMeasurable

omit [Countable V] in
theorem NrmBase.of_subset {B' : V} (h : NrmBase κ B) (h1 : B' ⊆ B)
    (h2 : ∀ Z, Z ∈ B → ∃ C, C ∈ B' ∧ C ⊆ Z) : NrmBase κ B' := by
  obtain ⟨U, hU, h3, h4⟩ := h
  refine ⟨U, hU, fun z hz => h3 z (h1 z hz), fun Z hZ => ?_⟩
  obtain ⟨C, hC, h5, h6⟩ := h4 Z hZ
  obtain ⟨C', hC', h7⟩ := h2 C hC
  exact ⟨C', hC', fun z hz => h5 z (h7 z hz), fun z hz => h6 z (h7 z hz)⟩

theorem exists_isSharp_homLt (hl : IsLimWoodin l) (hlκ : l ∈ κ) (hm : IsMeasurable κ) :
    ∃ B, IsSharp ∅ B ∧ B ∈ HomLt l omega := by
  have hκ := hm.isInacc
  obtain ⟨ν, hν⟩ := hm.exists_isNormalUlt
  have hB := hν.nrmBase hκ
  have hsz : ∀ {X : V}, SizeLt X l → SizeLt X κ := fun ⟨β, hβ, h⟩ => ⟨β, hκ.isLim.1.trans hβ hlκ, h⟩
  refine ⟨shp κ ν, hB.isSharp_shp, ?_⟩
  obtain ⟨φ, hφ⟩ := up_inShp.{u}.subst (t := (![fun _ c => c 0] : Fin 1 → ∀ A : ZModel.{u}, (Fin 2 → A) → A))
    fun i => by fin_cases i; exact .var _
  have hφ' : ∀ (A : ZModel.{u}) (x a : A), φ.Realize Empty.elim ![x, a] ↔ InShp x := fun A x a =>
    (hφ A ![x, a]).symm
  have hφd : DP fun c : Fin 1 → V => φ.Realize Empty.elim ![c 0, (∅ : V)] :=
    (DP.of_formula φ).subst (t := ![fun c => c 0, fun _ => ∅]) (fun i => by
      fin_cases i <;> [exact .var _; exact .const _]) |>.congr fun c => by
        refine iff_of_eq (congrArg _ (funext fun i => ?_)); fin_cases i <;> rfl
  have h0 : shp κ ν = sep (Rl V) fun x => φ.Realize Empty.elim ![x, ∅] := SetModel.ext fun x => by
    rw [(mem_sep (h := hφd)), hφ' ⟨V⟩ x ∅, hB.isSharp_shp.inShp_iff]
    exact ⟨fun h => ⟨(mem_shp.1 h).1, h⟩, fun h => h.2⟩
  rw [h0]
  refine mem_HomLt_of_correct hl φ ∅ (fun ℙ hℙ G ℚ hℚ H x hx => ?_) fun α hα => ?_
  · rw [hφ' ⟨G.Ext⟩, hφ' ⟨H.Ext⟩]
    have hκG := hν.isInacc_chk hκ (hsz hℙ) G
    have hνG := hν.star G hκ (hsz hℙ) hκG
    have hBG := hν.nrmBase_chk G hκ (hsz hℙ) hκG
    have hℚ' : SizeLt ℚ.P (G.chkEmb κ) := by
      obtain ⟨β, hβ, h⟩ := hℚ
      exact ⟨β, hκG.isLim.1.trans hβ (G.chkEmb.mem_iff.2 hlκ), h⟩
    have hκH := hνG.isInacc_chk hκG hℚ' H
    have hBH : NrmBase (H.chkEmb (G.chkEmb κ)) (H.chkEmb (G.chkEmb ν)) := by
      refine (hνG.nrmBase_chk H hκG hℚ' hκH).of_subset (H.chkEmb.subset_iff.2 fun Z hZ => ?_) fun Z hZ => ?_
      · obtain ⟨Z, hZ', rfl⟩ := G.chkEmb.mem_map.1 hZ
        exact (MS.chk_mem_ustar_iff G hν.meas.ult).2 hZ'
      · obtain ⟨Z, hZ', rfl⟩ := H.chkEmb.mem_map.1 hZ
        obtain ⟨-, C, hC, h5⟩ := (MS.mem_ustar_chk G).1 hZ'
        exact ⟨_, H.chkEmb.mem_iff.2 (G.chkEmb.mem_iff.2 hC), H.chkEmb.subset_iff.2 h5⟩
    exact hBG.isSharp_shp.inShp_iff.trans ((mem_shp_iff_ext (hl.ext hℙ G) hBG (G.chkEmb.mem_iff.2 hlκ) hx hℚ H
      hBH).trans hBH.isSharp_shp.inShp_iff.symm)
  · obtain ⟨δ, hδl, hαδ, hδ⟩ := hl.2 α hα
    refine ⟨δ, hδl, hαδ, hδ, fun hlim J π hπ d hd => ?_⟩
    rw [hφ' ⟨J.Ext⟩, hφ' ⟨(J.uf (.countable hlim)).Ult⟩]
    obtain ⟨B, hB'⟩ : ∃ B, IsSharp (∅ : (J.uf (.countable hlim)).Ult) B :=
      (up_j_iff (P := fun A (_ : Fin 0 → A) => ∃ B, IsSharp (∅ : A) B) (by prove_up) (J.uf _) ![]).2
        ⟨_, hB.isSharp_shp⟩
    have hR : ∀ x, x ∈ Rl J.Ext → ∃ y, hπ.emb y = x := fun x hx => by
      rw [← hπ.j_Rl hδ.hasStrongEmb] at hx
      obtain ⟨y, -, h⟩ := hπ.emb.mem_map.1 hx
      exact ⟨y, h.symm⟩
    have h3 := (hπ.emb.isSharp_iff hR (dcon_of_choice _) (C := ∅) (B := B)
      (fun z hz => (notMem_empty z hz).elim) hB'.1).2 hB'
    rw [hπ.emb.map_empty] at h3
    rw [h3.inShp_iff, hB'.inShp_iff, hπ.emb.mem_iff]

end ZFC

end DerivedModel
