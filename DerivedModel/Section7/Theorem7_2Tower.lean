module

public import DerivedModel.Section5.TreeProduction
public import DerivedModel.Section7.Lemma7_6
public import DerivedModel.Section7.Theorem7_2Norms

/-!
# New elements of the complete set in a tower ultrapower

Let `l` be a limit of Woodin cardinals, `H` a generic filter on `Col(ω, <l)`, and `T` a tree on
`ω × κ` whose projection codes the relations of a norm on a set of reals (`Theorem7_2Norms`). The
set `ptStar H T κ` consists of the elements of `ℝ*` that `T` puts in the set. If this set is not in
`Hom*`, then the image of the set in the ultrapower by some tower ultrafilter as in Lemma 7.6 has a
new element in `ℝ*` (`exists_new_point`).

* `exists_absCompl_of_tower`: if the generic ultrapowers by `ℚ_{<δ}` have no new elements, then the
  tree production lemma (Theorem 5.2) gives absolute complements for the set.
* `ptStar_mem_Homstar`: such trees for cofinally many `δ < l` put the set in `Hom*`.
* `DigB`, `digB_cls`: the digits of a real of the generic ultrapower, in terms of the filter and the
  function. A condition that forces a property of this real gives the property for the filter of
  Lemma 7.6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {l T κ : V}

/-- The set `X*` of the reals `y ∈ ℝ*` that the tree `T` on `ω × κ` puts in the complete set. -/
noncomputable def ptStar [Countable V] (H : Generic (levyCol l)) (T κ : V) : H.Ext :=
  sep (Rstar H) fun y => PtA (proj (H.chkEmb T) (H.chkEmb κ)) y

/-- Membership in the set given by a tree is absolute. -/
theorem ptA_proj_iff {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb V U) (hT : IsTreeOn T κ) {x : V}
    (hx : x ∈ Rl V) : PtA (proj (e T) (e κ)) (e x) ↔ PtA (proj T κ) x :=
  ptA_map_iff e (fun _ _ => e.mem_proj_iff hT) hx

end Defs

section Production

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l T κ δ : V}

/-- **Trees for the complement of the complete set.** Let `δ` be a Woodin cardinal such that the
image of the complete set in the generic ultrapower by `ℚ_{<δ}` has no new elements. Then there are
absolute complements for `<δ`-generic extensions that project to the complete set. -/
theorem exists_absCompl_of_tower (hT : IsTreeOn T κ) (hδ : IsWoodin δ) (hl : IsLim δ)
    (h : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        PtA (proj ((J.uf (.countable hl)).j T) ((J.uf (.countable hl)).j κ)) d →
          PtA (proj (J.chkEmb T) (J.chkEmb κ)) (π d)) :
    ∃ Y Z S U, AbsCompl δ omega Y Z S U ∧ ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (x : G.Ext),
      x ∈ Rl G.Ext → (x ∈ projM (G.chkEmb S) omega (G.chkEmb Y) ↔
        PtA (proj (G.chkEmb T) (G.chkEmb κ)) x) := by
  obtain ⟨φ, hφ⟩ : UP.{u} fun A (c : Fin 2 → A) => PtA (proj (pfst (c 1)) (psnd (c 1))) (c 0) := by prove_up
  have hφ' : ∀ {W : Type u} [L.Structure W] [IsZF W] (x a b : W),
      PtA (proj a b) x ↔ φ.Realize Empty.elim ![x, opair a b] := fun x a b => by
    have h1 := hφ ⟨_⟩ ![x, opair a b]
    simpa using h1
  obtain ⟨Y, Z, S, U, h1⟩ := theorem5_2 (a := opair T κ) hδ hl φ
    (fun ℙ _ G ℚ _ H x hx => by
      rw [G.chkEmb.map_opair, H.chkEmb.map_opair, ← hφ', ← hφ',
        ptA_proj_iff H.chkEmb (G.chkEmb.isTreeOn hT) hx])
    fun J π hπ d hd => by
      have h2 : (J.uf (.countable hl)).j (opair T κ) =
          opair ((J.uf (.countable hl)).j T) ((J.uf (.countable hl)).j κ) :=
        (up_j_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) (J.uf _) ![opair T κ, T, κ]).2 rfl
      rw [J.chkEmb.map_opair, h2, ← hφ', ← hφ']
      refine ⟨fun h3 => ?_, h J π hπ d hd⟩
      -- the projection of a tree of `V` is contained in the projection of its image
      have hd' : d ∈ Rl (J.uf (.countable hl)).Ult := hπ.emb.mem_Rl_iff.1 hd
      have hT' : IsTreeOn ((J.uf (.countable hl)).j T) ((J.uf (.countable hl)).j κ) :=
        (up_j_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) (J.uf _) ![T, κ]).2 hT
      exact (ptA_proj_iff hπ.emb hT' hd').1 (hπ.proj_subset T κ _ h3)
  have h2 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
      (x ∈ projM (G.chkEmb S) omega (G.chkEmb Y) ↔ PtA (proj (G.chkEmb T) (G.chkEmb κ)) x) ∧
      (x ∈ projM (G.chkEmb U) omega (G.chkEmb Z) ↔ ¬ PtA (proj (G.chkEmb T) (G.chkEmb κ)) x) :=
    fun ℙ hℙ G x hx => by
      have h2 := h1.2.2 ℙ hℙ G x hx
      rwa [G.chkEmb.map_opair, ← hφ'] at h2
  refine ⟨Y, Z, S, U, ⟨h1.1, h1.2.1, fun ℙ hℙ G => SetModel.ext fun x => ?_⟩, fun ℙ hℙ G x hx =>
    (h2 ℙ hℙ G x hx).1⟩
  rw [G.chkEmb.map_omega, mem_sdiff]
  constructor
  · intro hx
    have hR : x ∈ Rl G.Ext := mem_Rl.2 (mem_projM.1 hx).1
    exact ⟨hR, fun hx' => (h2 ℙ hℙ G x hR).2.1 hx' ((h2 ℙ hℙ G x hR).1.1 hx)⟩
  · rintro ⟨hR, hx⟩
    exact (h2 ℙ hℙ G x hR).1.2 (by_contra fun h' => hx ((h2 ℙ hℙ G x hR).2.2 h'))

/-- If absolute complements as in `exists_absCompl_of_tower` exist for cofinally many `δ < l`, then
`X*` belongs to `Hom*`. -/
theorem ptStar_mem_Homstar (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hT : IsTreeOn T κ)
    (h : ∀ β, β ∈ l → ∃ δ, δ ∈ l ∧ β ∈ δ ∧ IsWoodin δ ∧ ∃ Y Z S U, AbsCompl δ omega Y Z S U ∧
      ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        (x ∈ projM (G.chkEmb S) omega (G.chkEmb Y) ↔ PtA (proj (G.chkEmb T) (G.chkEmb κ)) x)) :
    ptStar H T κ ∈ Homstar H := by
  -- in `V` the trees project to the complete set
  obtain ⟨A, hA⟩ : ∃ A, A = sep (Rl V) fun x => PtA (proj T κ) x := ⟨_, rfl⟩
  have h1 : ∀ {δ Y Z S U}, IsWoodin δ → AbsCompl δ omega Y Z S U →
      (∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        (x ∈ projM (G.chkEmb S) omega (G.chkEmb Y) ↔ PtA (proj (G.chkEmb T) (G.chkEmb κ)) x)) →
      A = projM S omega Y := fun {δ Y Z S U} hδ hS h2 => by
    obtain ⟨ℙ, G, e, hP, he⟩ := exists_trivial_generic (V := V)
    have hℙ : SizeLt ℙ.P δ := ⟨omega, hδ.1.2.1, by
      rw [hP]
      exact leC_of (F := fun _ => ∅) (fun _ _ => empty_mem_omega) fun a b ha hb _ => by
        rw [mem_upair, or_self] at ha hb; rw [ha, hb]⟩
    refine SetModel.ext fun x => ?_
    have h3 : x ∈ projM S omega Y ↔ G.chkEmb x ∈ projM (G.chkEmb S) omega (G.chkEmb Y) := by
      have := G.chkEmb.mem_projM_iff (x := x) hS.left
      rwa [G.chkEmb.map_omega, iff_comm] at this
    rw [hA, mem_sep, h3]
    constructor
    · rintro ⟨hx, h4⟩
      exact (h2 ℙ hℙ G _ (G.chkEmb.mem_Rl_iff.2 hx)).2 ((ptA_proj_iff G.chkEmb hT hx).2 h4)
    · intro h4
      have hx : x ∈ Rl V := G.chkEmb.mem_Rl_iff.1 (mem_Rl.2 (mem_projM.1 h4).1)
      exact ⟨hx, (ptA_proj_iff G.chkEmb hT hx).1 ((h2 ℙ hℙ G _ (G.chkEmb.mem_Rl_iff.2 hx)).1 h4)⟩
  -- one tree for all `δ < l`
  obtain ⟨Y, S, ⟨Z, U, hS⟩, hAS⟩ : IsUBk l omega A := isUBk_of_forall hl.1 fun β hβ => by
    obtain ⟨δ, -, hβδ, hδ, Y, Z, S, U, h2, h3⟩ := h β hβ
    exact ⟨Y, S, ⟨Z, U, h2.mono (hδ.1.1.1.1.1 _ hβδ)⟩, h1 hδ h2 h3⟩
  -- the projections of the trees agree in the small extensions
  have h2 : ∀ {α} (K : Generic (levyCol α)), α ∈ l → ∀ x, x ∈ Rl K.Ext →
      (x ∈ projM (K.chkEmb S) omega (K.chkEmb Y) ↔ PtA (proj (K.chkEmb T) (K.chkEmb κ)) x) :=
    fun {α} K hα x hx => by
      obtain ⟨γ, hγ, h2⟩ := sizeLt_colP hl hα
      obtain ⟨δ, hδl, hγδ, hδ, Y', Z', S', U', h3, h4⟩ := h γ hγ
      have hℙ : SizeLt (levyCol α).P δ := ⟨γ, hγδ, h2⟩
      have h5 := projM_eq_ext (hS.mono (hl.1.1.1 _ hδl)) h3 (hAS.symm.trans (h1 hδ h3 h4)) hℙ K
      rw [K.chkEmb.map_omega] at h5
      rw [h5, h4 _ hℙ K x hx]
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, hK⟩ := exists_isRestr H (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  have h3 : IsAbsCompl (K.chkEmb l) omega (K.chkEmb Y) (K.chkEmb S) := by
    have := (hS.ext hl (sizeLt_levyCol hl h0) K)
    rw [K.chkEmb.map_omega] at this
    exact ⟨_, _, this⟩
  refine (mem_Homstar hl.1.1 H).2 ⟨∅, h0, K, hK, _, _, h3, SetModel.ext fun y => ?_⟩
  rw [ptStar, mem_sep, mem_inter, and_comm, hK.emb_chk, hK.emb_chk]
  refine and_congr_left fun hy => ?_
  obtain ⟨α, hα, K', hK', y, hyR, rfl⟩ := exists_stage hl.1.1 hy
  rw [← hK'.emb_chk, ← hK'.emb_chk, ← hK'.emb_chk, ← hK'.emb_chk,
    ptA_proj_iff hK'.emb (K'.chkEmb.isTreeOn hT) hyR, ← h2 K' hα y hyR]
  have h4 := hK'.emb.mem_projM_iff (x := y) (K'.chkEmb.isTr hS.left)
  rw [K'.chkEmb.map_omega, hK'.emb.map_omega] at h4
  exact h4.symm

end Production

/-! ### Digits of a real of a generic ultrapower -/

section Digits

/-- The digits of the real `r` are those of the class of the function `F` with domain `a`, in the
generic ultrapower by the filter `γ` on a tower. -/
def DigB {W : Type u} [L.Structure W] [IsZF W] (γ F a r : W) : Prop :=
  ∀ n, n ∈ (omega : W) → ∀ m, m ∈ (omega : W) →
    (app r n = m ↔ ∃ c, c ∈ γ ∧ Pr c a ∧ ∀ x, x ∈ c → app (app F (x ∩ sUnion a)) n = m)

theorem DigB.unique {W : Type u} [L.Structure W] [IsZF W] {γ F a r r' : W} (h : DigB γ F a r)
    (h' : DigB γ F a r') (hr : r ∈ Rl W) (hr' : r' ∈ Rl W) : r = r' :=
  Rl_ext hr hr' fun n hn =>
    ((h' n hn _ ((mem_Rl.1 hr).app_mem hn)).2 ((h n hn _ ((mem_Rl.1 hr).app_mem hn)).1 rfl)).symm

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {hl : IsLim δ} {J : Generic (towerQ δ hl)}
  {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- The digits of the collapse of a class are those of the function. -/
theorem digB_cls (hπ : J.IsCollapse (.countable hl) π) (f : (J.uf (.countable hl)).Fnc) :
    DigB J.gen (J.chkEmb f.val) (J.chkEmb f.dm) (π ((J.uf (.countable hl)).cls f)) := by
  intro n' hn' m' hm'
  obtain ⟨n, hn, rfl⟩ := J.chkEmb.exists_omega hn'
  obtain ⟨m, hm, rfl⟩ := J.chkEmb.exists_omega hm'
  let G := J.uf (.countable hl)
  have h1 : app (π (G.cls f)) (J.chkEmb n) = J.chkEmb m ↔ app (G.cls f) (G.j n) = G.j m := by
    rw [← hπ.j_omega hn, ← hπ.j_omega hm]
    exact (iff_of_eq (congrArg (· = _) (hπ.emb.map_app (G.cls f) (G.j n)).symm)).trans hπ.emb.eq_iff
  have h2 : app (G.cls f) (G.j n) = G.j m ↔ ∃ c, c ∈ G.J ∧ Pr c f.dm ∧ ∀ x, x ∈ c → app (f.ev x) n = m := by
    refine (up_cls_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) G ![f, G.cst n, G.cst m]).trans ?_
    constructor
    · rintro ⟨c, hc, h3, h4⟩
      refine ⟨c, hc, h3 0, fun x hx => ?_⟩
      have h5 : app (f.ev x) ((G.cst n).ev x) = (G.cst m).ev x := h4 x hx
      rwa [G.cst_ev n (h3 1) hx, G.cst_ev m (h3 2) hx] at h5
    · rintro ⟨c, hc, h3, h4⟩
      obtain ⟨d, hd, hdc, h5⟩ := TowerUF.exists_common ![f, G.cst n, G.cst m] c hc
      refine ⟨d, hd, h5, fun x hx => ?_⟩
      change app (f.ev x) ((G.cst n).ev x) = (G.cst m).ev x
      rw [G.cst_ev n (h5 1) hx, G.cst_ev m (h5 2) hx, ← f.ev_inter h3]
      exact h4 _ (hdc.2 x hx)
  rw [h1, h2]
  constructor
  · rintro ⟨c, hc, h3, h4⟩
    refine ⟨J.chkEmb c, J.mem_gen.2 ⟨c, hc, rfl⟩, J.chkEmb.pr_iff.2 h3, J.chkEmb.forall_mem.2 fun x hx => ?_⟩
    rw [← J.chkEmb.map_sUnion, ← J.chkEmb.map_inter, ← J.chkEmb.map_app, ← J.chkEmb.map_app, J.chkEmb.eq_iff]
    exact h4 x hx
  · rintro ⟨c, hc', h3, h4⟩
    obtain ⟨c, hc, rfl⟩ := J.mem_gen.1 hc'
    refine ⟨c, hc, J.chkEmb.pr_iff.1 h3, fun x hx => ?_⟩
    have h5 := h4 _ (J.chkEmb.mem_iff.2 hx)
    rwa [← J.chkEmb.map_sUnion, ← J.chkEmb.map_inter, ← J.chkEmb.map_app, ← J.chkEmb.map_app,
      J.chkEmb.eq_iff] at h5

end Digits

/-! ### An element of the image of the complete set outside `X*` -/

section Point

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l T κ : V}

/-- **New elements.** If `X*` is not in `Hom*`, then for some ultrafilter `G` as in Lemma 7.6 the
image of the complete set in `Ult(V, G)` has an element that is a real of `ℝ*` outside `X*`. -/
theorem exists_new_point (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hT : IsTreeOn T κ)
    (hX : ptStar H T κ ∉ Homstar H) : ∃ (ℍ : ForcingNotion H.Ext) (K : Generic ℍ) (g : K.Ext) (G : TowerUF V),
      TowerReals G l (K.chkEmb.comp H.chkEmb) g (K.chkEmb (Rstar H)) ∧
      ∃ d y, y ∈ Rstar H ∧ RealOf G (K.chkEmb.comp H.chkEmb) d (K.chkEmb y) ∧
        PtA (proj (G.j T) (G.j κ)) d ∧ ¬ PtA (proj (H.chkEmb T) (H.chkEmb κ)) y := by
  -- a Woodin cardinal below `l` with a new element in a generic ultrapower
  obtain ⟨δ, hδ, J, π, hπ, d, hd, hd1, hd2⟩ : ∃ δ, ∃ hδ : GoodWd l (upair ∅ ∅) δ,
      ∃ (J : Generic (towerQ δ hδ.isLim)) (π : (J.uf (.countable hδ.isLim)).Ult → J.Ext),
        J.IsCollapse (.countable hδ.isLim) π ∧ ∃ d, π d ∈ Rl J.Ext ∧
          PtA (proj ((J.uf (.countable hδ.isLim)).j T) ((J.uf (.countable hδ.isLim)).j κ)) d ∧
            ¬ PtA (proj (J.chkEmb T) (J.chkEmb κ)) (π d) := by
    by_contra h
    refine hX (ptStar_mem_Homstar hl H hT fun β hβ => ?_)
    obtain ⟨δ, hβδ, hδ⟩ := exists_goodWd hl (one_mem_Vs hl.1) hβ
    refine ⟨δ, hδ.1, hβδ, hδ.isWoodin, exists_absCompl_of_tower hT hδ.isWoodin hδ.isLim
      fun J π hπ d hd h1 => ?_⟩
    by_contra h2
    exact h ⟨δ, hδ, J, π, hπ, d, hd, h1, h2⟩
  have hδl := hδ.1
  have hlim := hδ.isLim
  let U := J.uf (.countable hδ.isLim)
  obtain ⟨f, rfl⟩ := U.cls_surjective d
  -- a condition that forces the properties of the real given by `f`
  obtain ⟨q, hq, h1⟩ := UP.exists_forced (Q := fun M (c : Fin 5 → M) => ∃ r : M, r ∈ Rl M ∧
    DigB (c 0) (c 1) (c 2) r ∧ ¬ PtA (proj (c 3) (c 4)) r) (by unfold DigB; prove_up) J
    ![genN _, chk f.val, chk f.dm, chk T, chk κ] ⟨_, hd, digB_cls hπ f, hd2⟩
  obtain ⟨c, hc, h2, h3⟩ : ∃ c, c ∈ U.J ∧ Pr c f.dm ∧ ∀ x, x ∈ c → f.ev x ∈ Rl V ∧
      PtA (proj T κ) (f.ev x) := by
    obtain ⟨c, hc, h3, h4⟩ := (up_cls_iff (P := fun M (c : Fin 3 → M) => c 0 ∈ Rl M ∧ PtA (proj (c 1) (c 2)) (c 0))
      (by prove_up) U ![f, U.cst T, U.cst κ]).1 ⟨hπ.emb.mem_Rl_iff.1 hd, hd1⟩
    refine ⟨c, hc, h3 0, fun x hx => ?_⟩
    have h5 : f.ev x ∈ Rl V ∧ PtA (proj ((U.cst T).ev x) ((U.cst κ).ev x)) (f.ev x) := h4 x hx
    rwa [U.cst_ev T (h3 1) hx, U.cst_ev κ (h3 2) hx] at h5
  obtain ⟨b₁, hb₁, hb₂, hb₃⟩ := J.dir hq hc
  obtain ⟨b, hb, hb₄, hb₅⟩ := J.dir hb₁ f.dm_mem
  have hbq := (towerQ δ hlim).isPoset.2.2 _ _ _ hb₄ hb₂
  have hbc := (towerQ δ hlim).isPoset.2.2 _ _ _ hb₄ hb₃
  have hbδ : b ∈ condQ δ := J.mem_P hb
  -- an ultrafilter that contains the condition
  obtain ⟨ℍ, K, g, G, h4, hbG, h5, -, h6, h7⟩ := exists_tower_ultrafilter hl H isOrd_empty
    (condQ_mono hlim.1 hl.1.1 (hl.1.1.1 _ hδl) _ hbδ)
  have hG : TowerReals G l (K.chkEmb.comp H.chkEmb) g (K.chkEmb (Rstar H)) := by
    refine ⟨h4, fun β hβ => ?_, h6, fun x hx => (h7 x hx).trans K.chkEmb.mem_map.symm⟩
    obtain ⟨δ, hβδ, hδ⟩ := exists_goodWd hl
      (mem_condQ.1 (condQ_mono hlim.1 hl.1.1 (hl.1.1.1 _ hδl) _ hbδ)).1 hβ
    obtain ⟨J, hJ⟩ := h5 δ hδ.isLim hδ.1 hδ.2.1 hδ.2.2
    exact ⟨δ, hδ.1, hβδ, exists_towerStage hδ.isWoodin hδ.isLim hJ⟩
  obtain ⟨J', hJ'⟩ := h5 δ hlim hδl hδ.2.1 (sUnion_mem_Vs hlim (mem_condQ.1 hbδ).1)
  obtain ⟨t⟩ := exists_towerStage hδ.isWoodin hlim hJ'
  have hbt : b ∈ t.J := (t.mem_J b).2 ⟨hbG, hbδ⟩
  refine ⟨ℍ, K, g, G, hG, ?_⟩
  -- the class of `f` in the new ultrapower
  let f' : t.uf.Fnc := ⟨f.val, f.dm, t.J.up hbt hb₅, f.isFn⟩
  have hf' : t.uf.cls f' ∈ Rl t.M ∧ PtA (proj (t.uf.j T) (t.uf.j κ)) (t.uf.cls f') := by
    refine (up_cls_iff (P := fun M (c : Fin 3 → M) => c 0 ∈ Rl M ∧ PtA (proj (c 1) (c 2)) (c 0))
      (by prove_up) t.uf ![f', t.uf.cst T, t.uf.cst κ]).2 ?_
    obtain ⟨e, he, hec, h8⟩ := TowerUF.exists_common ![f', t.uf.cst T, t.uf.cst κ] c (t.J.up hbt hbc)
    refine ⟨e, he, h8, fun x hx => ?_⟩
    change f.ev x ∈ Rl V ∧ PtA (proj ((t.uf.cst T).ev x) ((t.uf.cst κ).ev x)) (f.ev x)
    rw [t.uf.cst_ev T (h8 1) hx, t.uf.cst_ev κ (h8 2) hx, ← f.ev_inter h2]
    exact h3 _ (hec.2 x hx)
  obtain ⟨r, hr, h8, h9⟩ := h1 t.J (t.J.up hbt hbq)
  have h10 : r = t.π (t.uf.cls f') :=
    DigB.unique h8 (digB_cls t.col f') hr (t.col.emb.mem_Rl_iff.2 hf'.1)
  have h11 := hG.E_mem hl hδl hr
  obtain ⟨y, hy, hy'⟩ := K.chkEmb.mem_map.1 h11
  refine ⟨t.incl (t.uf.cls f'), y, hy, ?_, ?_, fun h12 => h9 ?_⟩
  · rw [← hy', h10]
    exact t.realOf hl.1.1 hδl h4 hf'.1
  · rw [← t.incl_j, ← t.incl_j]
    exact (TowerUF.up_incl_iff (P := fun _ c => PtA (proj (c 1) (c 2)) (c 0)) (by prove_up) t.uf_sub
      ![t.uf.cls f', t.uf.j T, t.uf.j κ]).2 hf'.2
  · have hyR : y ∈ Rl H.Ext := ((mem_Rstar hl.1.1 H).1 hy).1
    have h13 := (ptA_proj_iff K.chkEmb (H.chkEmb.isTreeOn hT) hyR).2 h12
    rw [← hy'] at h13
    have h14 := ptA_proj_iff (t.E hl.1.1 hδl h4) (t.J.chkEmb.isTreeOn hT) hr
    rw [t.E_chk, t.E_chk] at h14
    exact h14.1 h13

end Point

end DerivedModel
