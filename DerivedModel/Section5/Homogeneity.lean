module

public import DerivedModel.Section2.Ultrapowers
public import DerivedModel.Section5.Defs
public import DerivedModel.Section5.HomogeneityOrdinals
public import DerivedModel.Section7.Defs

/-!
# Homogeneity systems and the generic embedding

The measures of a small generic extension and of the generic ultrapower by the countable tower
(Section 5 of J. R. Steel, *The derived model theorem*).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' l κ I μ : V}

/-- For a `κ`-complete ultrafilter `μ` on `I` and a `<κ`-generic extension `V[G]`, the set
`μ* = {A ⊆ I : ∃ B ∈ μ, B ⊆ A}` is a `κ`-complete ultrafilter on `I` in `V[G]`. (`text:star-measure`) -/
theorem isMeasOn_ustar (hκ : IsCard κ) (h : IsMeasOn κ I μ) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P κ) (G : Generic ℙ) :
    IsMeasOn (G.chkEmb κ) (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) :=
  isMeasOn_star_small G hκ.1 h hℙ

/-- **Proposition 5.4** (`prop:5.4`). Every `κ`-complete ultrafilter on a set `I ∈ V` in a
`<κ`-generic extension is `μ*` for some `μ ∈ V`. -/
theorem proposition5_4 (hκ : IsCard κ) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P κ) (G : Generic ℙ)
    {ν : G.Ext} (h : IsMeasOn (G.chkEmb κ) (G.chkEmb I) ν) :
    ∃ μ, IsMeasOn κ I μ ∧ ν = ustar (G.chkEmb I) (G.chkEmb μ) :=
  h.exists_ustar_eq hκ hℙ

section Tower

-- The statements keep the hypotheses of the paper, also where the proof does not use them.
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable [Countable V] {hl : IsLim δ} {J : Generic (towerQ δ hl)}
  {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- **Lemma 5.5(1)** (`lem:5.5-1`). Let `μ` be a `δ⁺`-complete ultrafilter on `I`, `δ` a Woodin
cardinal, and `j : V → M ⊆ V[J]` the generic embedding. A set `A ⊆ j(I)` of `M` is in `j(μ)` if and
only if `j(B) ⊆ A` for some `B ∈ μ`. -/
theorem lemma5_5_1 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeasOn δ' I μ) (d : (J.uf (.countable hl)).Ult) (hd : π d ⊆ towJ J π I) :
    π d ∈ towJ J π μ ↔ ∃ B, B ∈ μ ∧ towJ J π B ⊆ π d := by
  refine (hπ.mem_iff _ _).trans ((mem_j_iff_subset (hδ'.towerQ_mem hl) hδ'.1.1
    (hμ.isCM_self hδ'.1.1) (hπ.emb.subset_iff.1 hd)).trans ?_)
  exact exists_congr fun B => and_congr_right fun _ => hπ.emb.subset_iff.symm

/-- The claim in the proof of Lemma 5.5: each function `f : I → M` of `V[J]` agrees on a set
`B ∈ μ` with `u ↦ h(j(u))` for a function `h ∈ M`. (`lem:5.5-claim`) -/
theorem lemma5_5_claim (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeasOn δ' I μ) {f : J.Ext} (hf : IsFn f (J.chkEmb I))
    (hM : ∀ u, u ∈ I → ∃ d, π d = app f (J.chkEmb u)) :
    ∃ h B, B ∈ μ ∧ IsFn (π h) (towJ J π I) ∧
      ∀ u, u ∈ B → app f (J.chkEmb u) = app (π h) (towJ J π u) := by
  obtain ⟨h, B, hB, h1, h2⟩ := exists_eq_app_j hπ (hδ'.towerQ_mem hl) (hδ'.isLim hl)
    (hμ.isCM_self hδ'.1.1) hμ.ult hM
  exact ⟨h, B, hB, hπ.emb.isFn_iff.2 h1, fun u hu => (h2 u hu).trans (hπ.emb.map_app _ _)⟩

/-- The functions `f : I → M` of `V[J]`, where `M` is the range of `π`. -/
def FncM (π : (J.uf (.countable hl)).Ult → J.Ext) (I : V) : Type u :=
  {f : J.Ext // IsFn f (J.chkEmb I) ∧ ∀ u, u ∈ I → ∃ d, π d = app f (J.chkEmb u)}

/-- The ultrapower `Ult*(M, μ*)`, formed with the functions `f : I → M` of `V[J]`. -/
def UltM (π : (J.uf (.countable hl)).Ult → J.Ext) (I μ : V) : Type u :=
  Quot fun f g : FncM π I => EqU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f.1 g.1

/-- **Lemma 5.5(2)** (`lem:5.5-2`). The ultrapower `Ult(M, j(μ))`, formed with the functions of `M`,
is isomorphic to `Ult*(M, μ*)`, formed with the functions `f : I → M` of `V[J]`. The isomorphism
sends the class of `f` to the class of a function `h ∈ M` with `f(u) = h(j(u))` for almost all `u`.

Departure from the paper: the paper says that the functions `f : I → M` with `f ∈ V` give the same
ultrapower `Ult*(M, μ*)`. This is false: a constant function whose value is a real of `M` that is
not in `V` agrees with no function of `V`. It is true for functions with values in `V`
(`lemma5_5_2_ground`). -/
theorem lemma5_5_2 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeasOn δ' I μ) :
    ∃ F : UltM π I μ ≃ MUlt ((J.uf (.countable hl)).j I) ((J.uf (.countable hl)).j μ),
      (∀ (f : FncM π I) (h : Fnc ((J.uf (.countable hl)).j I)),
        F (Quot.mk _ f) = .mk _ h ↔ ∃ B, B ∈ μ ∧ ∀ u, u ∈ B →
          app f.1 (J.chkEmb u) = app (π h.1) (towJ J π u)) ∧
      ∀ (f g : FncM π I), (F (Quot.mk _ f)).Mem (F (Quot.mk _ g)) ↔
        MemU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f.1 g.1 := by
  let K := J.uf (.countable hl)
  have hP := hδ'.towerQ_mem hl
  have hκ := hδ'.isLim hl
  have hC := hμ.isCM_self hδ'.1.1
  have hj := isUltOn_j J (.countable hl) hμ.ult
  let E : FncM π I → Fnc (K.j I) → Prop := fun f h =>
    ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f.1 (J.chkEmb u) = π (app h.1 (K.j u))
  have hE : ∀ f h, E f h ↔ ∃ B, B ∈ μ ∧ ∀ u, u ∈ B →
      app f.1 (J.chkEmb u) = app (π h.1) (towJ J π u) := fun f h =>
    exists_congr fun B => and_congr_right fun _ => forall_congr' fun u =>
      imp_congr_right fun _ => by rw [show app (π h.1) (towJ J π u) = _ from
        (hπ.emb.map_app h.1 (K.j u)).symm]; rfl
  have h1 : ∀ f, ∃ h, E f h := fun f => by
    obtain ⟨h, B, hB, h1, h2⟩ := exists_eq_app_j hπ hP hκ hC hμ.ult f.2.2
    exact ⟨⟨h, h1⟩, B, hB, h2⟩
  have h2 : ∀ h, ∃ f, E f h := fun h => by
    obtain ⟨f, hf, h3⟩ := exists_app_j hπ I h.1
    exact ⟨⟨f, hf, fun u hu => ⟨_, (h3 u hu).symm⟩⟩, I, IsUltOn.top_mem hμ.ult, h3⟩
  have h3 : ∀ {f g h h'}, E f h → E g h' →
      (EqU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f.1 g.1 ↔
        EqU (K.j I) (K.j μ) h.1 h'.1) := fun hf hg =>
    eqU_ustar_iff hπ hP hκ.1 hC hμ.ult hf hg
  have hrefl : ∀ f : FncM π I, EqU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f.1 f.1 :=
    fun f => by
      obtain ⟨h, hh⟩ := h1 f
      exact (h3 hh hh).2 ((EqU.equivalence hj).refl h)
  choose H hH using h1
  let F₀ : UltM π I μ → MUlt (K.j I) (K.j μ) :=
    Quot.lift (fun f => .mk _ (H f)) fun f g hfg => (MUlt.mk_eq_iff hj).2 ((h3 (hH f) (hH g)).1 hfg)
  have h4 : ∀ f h, F₀ (Quot.mk _ f) = .mk _ h ↔ E f h := fun f h => by
    refine (MUlt.mk_eq_iff hj (f := H f) (g := h)).trans ⟨fun h5 => ?_, fun h5 =>
      (h3 (hH f) h5).1 (hrefl f)⟩
    obtain ⟨B, hB, h6⟩ := hH f
    obtain ⟨B', hB', h7⟩ := (sep_mem_j_iff hP hκ.1 hC hμ.ult).1 h5
    refine ⟨B ∩ B', hμ.ult.inter _ _ hB hB', fun u hu => ?_⟩
    obtain ⟨hu1, hu2⟩ := mem_inter.1 hu
    rw [h6 u hu1, h7 u hu2]
  have hbij : Function.Bijective F₀ := by
    constructor
    · intro x y hxy
      obtain ⟨f, rfl⟩ := Quot.exists_rep x
      obtain ⟨g, rfl⟩ := Quot.exists_rep y
      exact Quot.sound ((h3 (hH f) (hH g)).2 ((MUlt.mk_eq_iff hj).1 hxy))
    · intro y
      obtain ⟨h, rfl⟩ := MUlt.mk_surjective y
      obtain ⟨f, hf⟩ := h2 h
      exact ⟨Quot.mk _ f, (h4 f h).2 hf⟩
  refine ⟨Equiv.ofBijective F₀ hbij, fun f h => (h4 f h).trans (hE f h), fun f g => ?_⟩
  exact (MUlt.mk_mem_iff hj (f := H f) (g := H g)).trans
    (memU_ustar_iff hπ hP hκ.1 hC hμ.ult (hH f) (hH g)).symm

/-- The functions of `V[J]` from `I` to `V` represent the same elements of an ultrapower by `μ*` as
the functions of `V`. (`lem:5.5-2-ground`) This is the part that is true of the second description
of `Ult*(M, μ*)` in Lemma 5.5(2), by functions in `V`. -/
theorem lemma5_5_2_ground (hδ : IsCard δ) (hδ' : IsPlus δ δ') (hμ : IsMeasOn δ' I μ) {f : J.Ext}
    (hf : IsFn f (J.chkEmb I)) (hV : ∀ u, u ∈ I → ∃ v, app f (J.chkEmb u) = J.chkEmb v) :
    ∃ g B, IsFn g I ∧ B ∈ μ ∧ ∀ u, u ∈ B → app f (J.chkEmb u) = J.chkEmb (app g u) := by
  obtain ⟨B, g, hB, h1⟩ := J.exists_mem_agree_on (hδ'.isLim hl) (hδ'.towerQ_mem hl)
    (hμ.isCM_self hδ'.1.1) hV
  refine ⟨lam I (app g), B, isFn_lam _, hB, fun u hu => ?_⟩
  rw [h1 u hu, show app (lam I (app g)) u = _ from app_lam (hμ.ult.sub B hB u hu)]

/-- **Lemma 5.5(3)** (`lem:5.5-3`). Let `p : I → K`, let `ν = {A ⊆ K : p⁻¹(A) ∈ μ}`, and let
`i : Ult(V, ν) → Ult(V, μ)` be the embedding `[f]_ν ↦ [f ∘ p]_μ`. Then `j(i)` agrees with `i` on the
ordinals: if `f : K → α` represents the ordinal `ξ` for `ν` and `f ∘ p` represents `i(ξ)` for `μ`,
then `j(i)(ξ)`, computed in `M` from `j(ν)`, `j(μ)` and `j(p)`, is `i(ξ)`.

The ordinal that `f` represents is the rank `uord` of `f` in the order of the functions modulo the
measure. The equality of the maps on the ultrapowers is `lemma5_5_3_diagram`. -/
theorem lemma5_5_3 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeasOn δ' I μ) {K p : V} (hp : IsFunc p I K) {α f : V} (hα : IsOrd α)
    (hf : IsFunc f K α) (g : (J.uf (.countable hl)).Ult)
    (hg : IsFunc g ((J.uf (.countable hl)).j K) ((J.uf (.countable hl)).j α))
    (hr : π (uord ((J.uf (.countable hl)).j K) ((J.uf (.countable hl)).j
        (sep (power K) fun A => pre I p A ∈ μ)) ((J.uf (.countable hl)).j α) g) =
      J.chkEmb (uord K (sep (power K) fun A => pre I p A ∈ μ) α f)) :
    π (uord ((J.uf (.countable hl)).j I) ((J.uf (.countable hl)).j μ) ((J.uf (.countable hl)).j α)
        (cmp g ((J.uf (.countable hl)).j p))) =
      J.chkEmb (uord I μ α (cmp f p)) := by
  let K' := J.uf (.countable hl)
  let i := J.chkEmb
  have hκ := hδ'.isLim hl
  have hω := hδ'.omega_mem hl
  have hP := hδ'.towerQ_sizeLt hl hδ.1
  have hP' := hδ'.towerQ_mem hl
  have hν := isMeasOn_image hμ hp
  have hω' : omega ∈ i δ' := by rw [← i.map_omega]; exact i.mem_iff.2 hω
  have hα' : IsOrd (K'.j α) :=
    (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) K' ![α]).2 hα
  -- the values of the functions `u ↦ h(j(u))`
  have hfn : ∀ {Y : V} {h : K'.Ult}, IsFunc h (K'.j Y) (K'.j α) → ∃ F : J.Ext,
      IsFunc F (i Y) (π (K'.j α)) ∧ ∀ u, u ∈ Y → app F (i u) = π (app h (K'.j u)) :=
    fun {Y h} hh => by
      obtain ⟨F, hF, h1⟩ := exists_app_j hπ Y h
      refine ⟨F, hF.isFunc fun x hx => ?_, h1⟩
      obtain ⟨u, hu, rfl⟩ := i.mem_map.1 hx
      rw [h1 u hu, hπ.mem_iff]
      exact hh.app_mem ((j_mem_iff J (.countable hl)).2 hu)
  obtain ⟨F, hF, hFv⟩ := hfn hg
  -- the ordinals `ξ` and `j(i)(ξ)` in the ultrapower by `ν*`
  have h1 := j_uord hπ hκ hω hP hP' hν hα' hg hF ⟨K, IsUltOn.top_mem hν.ult, hFv⟩
  have h2 := chk_uord hκ hω hP hP' J hν hα hf (i.isFunc_iff.2 hf)
    ⟨K, IsUltOn.top_mem hν.ult, fun u _ => (i.map_app f u).symm⟩
  obtain ⟨B, hB, h3⟩ := (sep_mem_ustar_iff J hν.ult).1 ((uord_eq_iff
    ((isMeasOn_star_small J hκ.1 hν hP).isMeasOn₁ hω') (hπ.emb.isOrd_iff.2 hα')
      (i.isOrd_iff.2 hα) hF
      (i.isFunc_iff.2 hf)).1 (h1.symm.trans (hr.trans h2)))
  -- the images in the ultrapower by `μ*`
  have hcg : IsFunc (cmp g (K'.j p)) (K'.j I) (K'.j α) :=
    isFunc_cmp_of (isFunc_j J (.countable hl) hp) hg
  have hcf : IsFunc (cmp f p) I α := isFunc_cmp_of hp hf
  obtain ⟨F', hF', hFv'⟩ := hfn hcg
  have h4 := j_uord hπ hκ hω hP hP' hμ hα' hcg hF' ⟨I, IsUltOn.top_mem hμ.ult, hFv'⟩
  have h5 := chk_uord hκ hω hP hP' J hμ hα hcf (i.isFunc_iff.2 hcf)
    ⟨I, IsUltOn.top_mem hμ.ult, fun u _ => (i.map_app (cmp f p) u).symm⟩
  refine h4.trans (((uord_eq_iff ((isMeasOn_star_small J hκ.1 hμ hP).isMeasOn₁ hω')
    (hπ.emb.isOrd_iff.2 hα') (i.isOrd_iff.2 hα) hF' (i.isFunc_iff.2 hcf)).2 ((sep_mem_ustar_iff J hμ.ult).2
      ⟨pre I p B, ((mem_sep).1 hB).2, fun u hu => ?_⟩)).trans h5.symm)
  obtain ⟨huI, hu⟩ := mem_pre.1 hu
  rw [hFv' u huI, app_cmp_of_isFunc (isFunc_j J (.countable hl) hp)
    ((j_mem_iff J (.countable hl)).2 huI), ← j_app, ← hFv _ (hp.app_mem huI), h3 _ hu,
    ← i.map_app, ← i.map_app, app_cmp_of_isFunc hp huI]

/-- The commutative diagram of Lemma 5.5(3), which says that `j(i)` is the restriction of `i*` to
`Ult(M, j(ν))`. Let `F_ν` and `F_μ` be the isomorphisms of Lemma 5.5(2). If `F_ν` sends the class of
`f : K → M` to the class of `h`, then `F_μ` sends the class of `f ∘ p` to the class of `h ∘ j(p)`.
(`lem:5.5-3-diagram`) -/
theorem lemma5_5_3_diagram (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π)
    (hδ' : IsPlus δ δ') (hμ : IsMeasOn δ' I μ) {K p ν : V} (hp : IsFunc p I K)
    (hν : ν = sep (power K) fun A => pre I p A ∈ μ)
    {Fν : UltM π K ν ≃ MUlt ((J.uf (.countable hl)).j K) ((J.uf (.countable hl)).j ν)}
    (hFν : ∀ (f : FncM π K) (h : Fnc ((J.uf (.countable hl)).j K)),
      Fν (Quot.mk _ f) = .mk _ h ↔ ∃ B, B ∈ ν ∧ ∀ u, u ∈ B →
        app f.1 (J.chkEmb u) = app (π h.1) (towJ J π u))
    {Fμ : UltM π I μ ≃ MUlt ((J.uf (.countable hl)).j I) ((J.uf (.countable hl)).j μ)}
    (hFμ : ∀ (f : FncM π I) (h : Fnc ((J.uf (.countable hl)).j I)),
      Fμ (Quot.mk _ f) = .mk _ h ↔ ∃ B, B ∈ μ ∧ ∀ u, u ∈ B →
        app f.1 (J.chkEmb u) = app (π h.1) (towJ J π u))
    (f : FncM π K) (g : FncM π I) (hg : g.1 = cmp f.1 (J.chkEmb p))
    (h : Fnc ((J.uf (.countable hl)).j K)) (h' : Fnc ((J.uf (.countable hl)).j I))
    (hh : h'.1 = cmp h.1 ((J.uf (.countable hl)).j p)) (he : Fν (Quot.mk _ f) = .mk _ h) :
    Fμ (Quot.mk _ g) = .mk _ h' := by
  obtain ⟨B, hB, h1⟩ := (hFν f h).1 he
  refine (hFμ g h').2 ⟨pre I p B, ?_, fun u hu => ?_⟩
  · rw [hν] at hB; exact ((mem_sep).1 hB).2
  obtain ⟨huI, hu⟩ := mem_pre.1 hu
  have h2 : app h'.1 ((J.uf (.countable hl)).j u) =
      app h.1 ((J.uf (.countable hl)).j (app p u)) := by
    rw [hh, app_cmp_of_isFunc (isFunc_j J (.countable hl) hp) ((j_mem_iff J (.countable hl)).2 huI),
      j_app]
  rw [hg, app_cmp_of_isFunc (J.chkEmb.isFunc_iff.2 hp) (J.chkEmb.mem_iff.2 huI), ← J.chkEmb.map_app,
    h1 _ hu]
  exact (hπ.emb.map_app _ _).symm.trans ((congrArg π h2.symm).trans (hπ.emb.map_app _ _))

end Tower

end DerivedModel
