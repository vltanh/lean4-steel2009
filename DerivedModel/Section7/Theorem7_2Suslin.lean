module

public import DerivedModel.Section7.Theorem7_2Model

/-!
# The Suslin and co-Suslin sets of a model of determinacy as a set `Hom*`

Let `W` be a countable model of `AD` and `DC` with a complete set `X` for the largest class of
Suslin sets, as in `SuslinTop`. Let `T` be a tree on `ω × κ` whose projection codes the relations of
the norm on `X` (`TopTree`), and let `N`, `l` and `H` be the model of ZFC, the limit of Woodin
cardinals and the generic filter of a `SymModel` for `T`. The derived model of `N` at `l` given by
`H` is the class `L(ℝ, Γ)` of `W`, for the set `Γ` of the Suslin and co-Suslin sets of `W`
(`SymModel.nonempty_equiv_derivedM`).

* `SymModel.map_ptStar`, `SymModel.ptStar_not_mem`: the set `X*` that `T` gives in `ℝ*` is `X`, and
  it is not in `Hom*`, because a set in `Hom*` is co-Suslin in `W`.
* `SymModel.exists_scs_of_mem_Homstar`: `Hom* ⊆ Γ`, by `homstar_form`.
* `SymModel.exists_mem_Homstar_of_scs`: `Γ ⊆ Hom*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Isomorphisms of constructible classes -/

section Iso

variable {A B U : Type u} [L.Structure A] [L.Structure B] [L.Structure U] [IsZF A] [IsZF B] [IsZF U]

/-- The classes `L(X)` of `A` and `L(Y)` of `B` are isomorphic, if `X` and `Y` are the same set of
an outer model with the same ordinals. -/
theorem nonempty_inL_equiv (e : EndEmb A U) (f : EndEmb B U) (he : ∀ α : U, IsOrd α → ∃ β, e β = α)
    (hf : ∀ α : U, IsOrd α → ∃ β, f β = α) {X : A} {Y : B} (h : e X = f Y) :
    Nonempty (classSub (InL X) ≃[L] classSub (InL Y)) := by
  have h1 : ∀ x : classSub (InL X), ∃ y : classSub (InL Y), f y = e x := fun x => by
    have h2 : InL (f Y) (e x) := h ▸ (e.inL_iff he).2 x.property
    obtain ⟨y, hy⟩ := f.exists_of_inL hf h2
    exact ⟨⟨y, (f.inL_iff hf).1 (hy ▸ h2)⟩, hy.symm⟩
  have h1' : ∀ y : classSub (InL Y), ∃ x : classSub (InL X), e x = f y := fun y => by
    have h2 : InL (e X) (f y) := h ▸ (f.inL_iff hf).2 y.property
    obtain ⟨x, hx⟩ := e.exists_of_inL he h2
    exact ⟨⟨x, (e.inL_iff he).1 (hx ▸ h2)⟩, hx.symm⟩
  choose F hF using h1
  refine ⟨equivOfMem (Equiv.ofBijective F ⟨fun x y hxy => ?_, fun y => ?_⟩) fun x y => ?_⟩
  · exact Subtype.ext (e.inj ((hF x).symm.trans ((congrArg (fun z : classSub (InL Y) => f z) hxy).trans (hF y))))
  · obtain ⟨x, hx⟩ := h1' y
    exact ⟨x, Subtype.ext (f.inj ((hF x).trans hx))⟩
  · change F x ∈ F y ↔ x ∈ y
    rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe, ← f.mem_iff, hF, hF, e.mem_iff]

end Iso

/-! ### The complete set in the symmetric collapse -/

section Main

variable {W : Type u} [L.Structure W] [IsZF W] {T κ : W}

/-- The tree `T` on `ω × κ` projects to a set that codes the relations of the norm of the complete
Suslin set `X`, as in `SuslinTop.exists_nmSet`. -/
structure TopTree (S : SuslinTop W) (T κ : W) : Prop where
  ord : IsOrd κ
  tree : IsTreeOn T κ
  rel : NRel (Rl W) (proj T κ)
  pt : ∀ z, z ∈ Rl W → (PtA (proj T κ) z ↔ z ∈ S.X)
  le : ∀ u v, u ∈ Rl W → v ∈ Rl W → (LeA (proj T κ) u v ↔ LeN' S.X S.φ u v)

theorem exists_topTree (S : SuslinTop W) : ∃ T κ, TopTree S T κ := by
  obtain ⟨A, ⟨T, κ, hκ, hT, rfl⟩, h1, h2, h3⟩ := S.exists_nmSet
  exact ⟨T, κ, hκ, hT, h1, h2, h3⟩

namespace SymModel

variable (M : SymModel T κ) {S : SuslinTop W} (hS : TopTree S T κ)

/-- The projection of the tree in `N[H]`. -/
noncomputable abbrev pr : M.H.Ext := proj (M.H.chkEmb M.T') (M.H.chkEmb M.κ')

/-- The elements of `ℝ*` are the reals of `W`. -/
theorem exists_real {x : M.H.Ext} (hx : x ∈ Rstar M.H) : ∃ z, z ∈ Rl W ∧ M.f x = M.i z :=
  M.i.mem_map.1 (M.real_eq ▸ M.f.mem_iff.2 hx)

theorem exists_real' {z : W} (hz : z ∈ Rl W) : ∃ x, x ∈ Rstar M.H ∧ M.i z = M.f x :=
  M.f.mem_map.1 (M.real_eq ▸ M.i.mem_iff.2 hz)

theorem mem_Rl {x : M.H.Ext} (hx : x ∈ Rstar M.H) : x ∈ Rl M.H.Ext := ((mem_Rstar M.lim.1.1 M.H).1 hx).1

/-- A subset of `ℝ*` and a set of reals of `W` are equal, if they have the same elements. -/
theorem map_eq {A : M.H.Ext} {B : W} (hA : A ⊆ Rstar M.H) (hB : B ⊆ Rl W)
    (h : ∀ x z, x ∈ Rstar M.H → z ∈ Rl W → M.f x = M.i z → (x ∈ A ↔ z ∈ B)) : M.f A = M.i B := by
  refine M.f.eq_of fun u => ?_
  rw [M.i.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, h1⟩ := M.exists_real' (hB z hz)
    exact ⟨x, (h x z hx (hB z hz) h1.symm).2 hz, h1⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, h1⟩ := M.exists_real (hA x hx)
    exact ⟨z, (h x z (hA x hx) hz h1).1 hx, h1⟩

theorem mem_iff_of_map_eq {A : M.H.Ext} {B : W} (h : M.f A = M.i B) {x : M.H.Ext} {z : W} (hxz : M.f x = M.i z) :
    x ∈ A ↔ z ∈ B := by
  rw [← M.f.mem_iff, h, hxz, M.i.mem_iff]

/-- The complement of a set in `ℝ*`. -/
theorem map_compl {A : M.H.Ext} {B : W} (h : M.f A = M.i B) : M.f (Rstar M.H \ A) = M.i (Rl W \ B) :=
  M.map_eq (fun _ hx => (mem_sdiff.1 hx).1) (fun _ hx => (mem_sdiff.1 hx).1) fun x z hx hz hxz => by
    rw [mem_sdiff, mem_sdiff, and_iff_right hx, and_iff_right hz, M.mem_iff_of_map_eq h hxz]

/-- A set in `Hom*` is a Suslin set of `W`. -/
theorem isSuslin_of_mem_Homstar {A : M.H.Ext} {B : W} (hA : A ∈ Homstar M.H) (hB : B ⊆ Rl W)
    (h : M.f A = M.i B) : IsSuslin B := by
  obtain ⟨α, hα, K, hK, Y, T₁, ⟨Z, U, h1⟩, rfl⟩ := (mem_Homstar M.lim.1.1 M.H).1 hA
  have hT₁ : IsTreeOn T₁ Y := h1.left
  refine M.sus hα hK T₁ Y B hT₁ hB fun z hz => ?_
  obtain ⟨x, hx, hxz⟩ := M.exists_real' hz
  rw [← M.mem_iff_of_map_eq h hxz.symm, mem_inter, and_iff_left hx, hxz]
  exact (M.f.mem_proj_iff (hK.emb.isTreeOn hT₁)).symm

/-- A set in `Hom*` is a Suslin and co-Suslin set of `W`. -/
theorem scs_of_mem_Homstar {A : M.H.Ext} {B : W} (hA : A ∈ Homstar M.H) (hB : B ⊆ Rl W)
    (h : M.f A = M.i B) : B ∈ scsC W :=
  mem_scsC.2 ⟨M.isSuslin_of_mem_Homstar hA hB h,
    M.isSuslin_of_mem_Homstar (compl_mem_Homstar M.lim hA) (fun _ hx => (mem_sdiff.1 hx).1) (M.map_compl h)⟩

include hS

theorem tree' : IsTreeOn M.T' M.κ' := by
  rw [← M.H.chkEmb.isTreeOn_iff, ← M.f.isTreeOn_iff, M.tree_eq, M.ord_eq]
  exact M.i.isTreeOn hS.tree

theorem ord' : IsOrd M.κ' := by
  rw [← M.H.chkEmb.isOrd_iff, ← M.f.isOrd_iff, M.ord_eq]
  exact M.i.isOrd_iff.2 hS.ord

theorem mem_pr_iff (x : M.H.Ext) (_ : x ∈ Rl M.H.Ext) : M.f x ∈ proj (M.i T) (M.i κ) ↔ x ∈ M.pr := by
  rw [← M.tree_eq, ← M.ord_eq]
  exact M.f.mem_proj_iff (M.H.chkEmb.isTreeOn (M.tree' hS))

theorem mem_proj_iff (z : W) (_ : z ∈ Rl W) : M.i z ∈ proj (M.i T) (M.i κ) ↔ z ∈ proj T κ :=
  M.i.mem_proj_iff_of_ord hS.tree (.of_ord hS.ord)

/-- The relations of the norm for corresponding reals. -/
theorem norm_iff {x y : M.H.Ext} {z w : W} (hx : x ∈ Rl M.H.Ext) (hy : y ∈ Rl M.H.Ext) (hz : z ∈ Rl W)
    (hw : w ∈ Rl W) (hxz : M.f x = M.i z) (hyw : M.f y = M.i w) :
    (PtA M.pr x ↔ PtA (proj T κ) z) ∧ (LeA M.pr x y ↔ LeA (proj T κ) z w) ∧
      (RiA M.pr x y ↔ RiA (proj T κ) z w) ∧ (UnA M.pr x y ↔ UnA (proj T κ) z w) := by
  have h1 := M.mem_pr_iff hS
  have h2 := M.mem_proj_iff hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ptA_map_iff M.f h1 hx, hxz, ptA_map_iff M.i h2 hz]
  · rw [← leA_map_iff M.f h1 hx hy, hxz, hyw, leA_map_iff M.i h2 hz hw]
  · rw [← riA_map_iff M.f h1 hx hy, hxz, hyw, riA_map_iff M.i h2 hz hw]
  · rw [← unA_map_iff M.f h1 hx hy, hxz, hyw, unA_map_iff M.i h2 hz hw]

/-- The set `X*` is the complete set of `W`. -/
theorem map_ptStar : M.f (ptStar M.H M.T' M.κ') = M.i S.X := by
  refine M.map_eq (fun x hx => (mem_ptStar.1 hx).1) S.sub fun x z hx hz hxz => ?_
  rw [mem_ptStar, and_iff_right hx, ← hS.pt z hz]
  exact (M.norm_iff hS (M.mem_Rl hx) (M.mem_Rl hx) hz hz hxz hxz).1

theorem ptStar_nonempty : ∃ x, x ∈ ptStar M.H M.T' M.κ' := by
  obtain ⟨z, hz, -⟩ := S.norm.2.2 _ S.unc
  obtain ⟨x, hx, h1⟩ := M.exists_real' (S.sub z hz)
  exact ⟨x, (M.mem_iff_of_map_eq (M.map_ptStar hS) h1.symm).2 hz⟩

/-- The set `X*` is not in `Hom*`, because the complete set of `W` is not co-Suslin. -/
theorem ptStar_not_mem : ptStar M.H M.T' M.κ' ∉ Homstar M.H := fun h => S.not_sus
  (mem_scsC.1 (M.scs_of_mem_Homstar h S.sub (M.map_ptStar hS))).2

/-- The tree satisfies the hypotheses of `homstar_form`. The element of least norm of a set of reals
of `N` is the element of least norm in `W`. -/
theorem normTree : NormTree M.H M.T' M.κ' := by
  refine ⟨M.ord' hS, M.tree' hS, ?_, fun Z hZ hne hZP => ?_⟩
  · refine (nRel_map_iff M.f (M.mem_pr_iff hS) fun x hx => M.mem_Rl hx).1 ?_
    rw [M.real_eq]
    exact (nRel_map_iff M.i (M.mem_proj_iff hS) (Subset.refl _)).2 hS.rel
  · have h1 : ∀ a, a ∈ Rl M.N → ∃ z, z ∈ Rl W ∧ M.f (M.H.chkEmb a) = M.i z := fun a ha =>
      M.exists_real (chk_mem_Rstar M.lim M.H ha)
    have h2 : ∀ a, a ∈ Rl M.N → (M.H.chkEmb a ∈ M.pr ↔ a ∈ proj M.T' M.κ') := fun a _ =>
      M.H.chkEmb.mem_proj_iff (M.tree' hS)
    have h3 : ∀ {a z}, a ∈ Z → M.f (M.H.chkEmb a) = M.i z → z ∈ Rl W ∧ z ∈ S.X := fun {a z} ha haz => by
      have ha' := hZ a ha
      have hzR : z ∈ Rl W := M.i.mem_Rl_iff.1 (haz ▸ M.f.mem_Rl_iff.2 (M.H.chkEmb.mem_Rl_iff.2 ha'))
      have hx := M.H.chkEmb.mem_Rl_iff.2 ha'
      refine ⟨hzR, (hS.pt z hzR).1 ((M.norm_iff hS hx hx hzR hzR haz haz).1.1 ?_)⟩
      exact (ptA_map_iff M.H.chkEmb h2 ha').2 (hZP a ha)
    obtain ⟨a, ha, h4⟩ := exists_least_app (i := M.i) (e := M.f.comp M.H.chkEmb) (g := S.φ) hne fun a ha => by
      obtain ⟨z, -, hz⟩ := h1 a (hZ a ha)
      exact ⟨z, hz.symm, S.norm.1.mem (S.norm.2.1.app_mem (h3 ha hz).2)⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨z, hz, hz'⟩ := h1 a (hZ a ha)
    obtain ⟨w, hw, hw'⟩ := h1 b (hZ b hb)
    rw [← leA_map_iff M.H.chkEmb h2 (hZ a ha) (hZ b hb)]
    refine (M.norm_iff hS (M.H.chkEmb.mem_Rl_iff.2 (hZ a ha)) (M.H.chkEmb.mem_Rl_iff.2 (hZ b hb)) hz hw
      hz' hw').2.1.2 ((hS.le z w hz hw).2 ⟨(h3 ha hz').2, .inr (h4 b z w hb hz'.symm hw'.symm)⟩)

/-- **`Hom*` is contained in the set of the Suslin and co-Suslin sets of `W`.** By `homstar_form` a
set in `Hom*` is the preimage of the complete set, or of a proper initial segment of its norm, under
a continuous function with a code in `ℝ*`, or the complement of such a set. So it is a set of `W`.
-/
theorem exists_scs_of_mem_Homstar {A : M.H.Ext} (hA : A ∈ Homstar M.H) : ∃ B, B ∈ scsC W ∧ M.f A = M.i B := by
  suffices h : ∃ B, B ⊆ Rl W ∧ M.f A = M.i B from
    let ⟨B, hB, h1⟩ := h
    ⟨B, M.scs_of_mem_Homstar hA hB h1, h1⟩
  have hAR : A ⊆ Rstar M.H := fun x hx => by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (mem_Homstar M.lim.1.1 M.H).1 hA
    exact (mem_inter.1 hx).2
  obtain ⟨c, hc, h1⟩ := homstar_form M.lim (M.normTree hS) (M.ptStar_nonempty hS) (M.ptStar_not_mem hS) hA
  obtain ⟨c₀, hc₀, hcc⟩ := M.exists_real hc
  have hcR := M.mem_Rl hc
  have htg : tg c = ∅ ↔ tg c₀ = ∅ := by
    rw [← M.f.eq_iff, M.f.map_tg, hcc, ← M.i.map_tg, M.f.map_empty, ← M.i.map_empty, M.i.eq_iff]
  have hcf : ∀ {x z}, M.f x = M.i z → M.f (cf (odd c) x) = M.i (cf (odd c₀) z) := fun {x z} h => by
    rw [M.f.map_cf, M.f.map_odd, hcc, h, ← M.i.map_odd, ← M.i.map_cf]
  rcases h1 with ⟨y, hy, h1⟩ | h1
  · obtain ⟨hyR, -⟩ := mem_ptStar.1 hy
    obtain ⟨y₀, hy₀, hyy⟩ := M.exists_real hyR
    refine ⟨rd (gsc (num 3) (proj T κ) y₀) c₀, rd_subset _ _, M.map_eq hAR (rd_subset _ _) fun x z hx hz hxz => ?_⟩
    have hz' := cf_mem (odd_mem hc₀) hz
    rw [h1 x hx, mem_rd, and_iff_right hz, mem_gsc, and_iff_right hz', htg]
    exact iff_congr Iff.rfl (M.norm_iff hS (M.mem_Rl hyR) (cf_mem (odd_mem hcR) (M.mem_Rl hx)) hy₀ hz' hyy
      (hcf hxz)).2.2.1
  · refine ⟨rd S.X c₀, rd_subset _ _, M.map_eq hAR (rd_subset _ _) fun x z hx hz hxz => ?_⟩
    have hz' := cf_mem (odd_mem hc₀) hz
    have hx' := cf_mem (odd_mem hcR) (M.mem_Rl hx)
    rw [h1 x hx, mem_rd, and_iff_right hz, htg, ← hS.pt _ hz',
      (M.norm_iff hS hx' hx' hz' hz' (hcf hxz) (hcf hxz)).1]

/-- **The Suslin and co-Suslin sets of `W` are in `Hom*`.** The set and its complement are preimages
of the complete set under continuous functions. The codes of the functions belong to some
`N[H ↾ α]`, and there the sections of the tree at the codes are absolute complements. -/
theorem exists_mem_Homstar_of_scs (hA : AD W) {B : W} (hB : B ∈ scsC W) :
    ∃ A, A ∈ Homstar M.H ∧ M.f A = M.i B := by
  have hBs := mem_scsC.1 hB
  obtain ⟨g₁, hg₁, h1⟩ := exists_pre_of_isSuslin hA S.sub S.not_sus hBs.1 hBs.subset
  obtain ⟨g₂, hg₂, h2⟩ := exists_pre_of_isSuslin hA S.sub S.not_sus hBs.2 hBs.2.subset
  obtain ⟨c₁, hc₁, h3⟩ := exists_code_cts hg₁
  obtain ⟨c₂, hc₂, h4⟩ := exists_code_cts hg₂
  have h5 : ∀ z, z ∈ Rl W → (UnA (proj T κ) c₁ z ↔ z ∈ B) := fun z hz => by
    rw [hS.rel.un c₁ z hc₁ hz, hS.pt _ (cf_mem hc₁ hz), h3 z hz, h1, mem_pre, and_iff_right hz]
  have h6 : ∀ z, z ∈ Rl W → (UnA (proj T κ) c₂ z ↔ z ∉ B) := fun z hz => by
    rw [hS.rel.un c₂ z hc₂ hz, hS.pt _ (cf_mem hc₂ hz), h4 z hz]
    have h7 : z ∈ Rl W \ B ↔ z ∈ Rl W ∧ app g₂ z ∈ S.X := by rw [h2, mem_pre]
    rw [mem_sdiff, and_iff_right hz, and_iff_right hz] at h7
    exact h7.symm
  obtain ⟨x₁, hx₁, hcx₁⟩ := M.exists_real' hc₁
  obtain ⟨x₂, hx₂, hcx₂⟩ := M.exists_real' hc₂
  have h7 : ∀ x z, x ∈ Rstar M.H → z ∈ Rl W → M.f x = M.i z → (UnA M.pr x₁ x ↔ z ∈ B) ∧ (UnA M.pr x₂ x ↔ z ∉ B) :=
    fun x z hx hz hxz =>
      ⟨((M.norm_iff hS (M.mem_Rl hx₁) (M.mem_Rl hx) hc₁ hz hcx₁.symm hxz).2.2.2).trans (h5 z hz),
        ((M.norm_iff hS (M.mem_Rl hx₂) (M.mem_Rl hx) hc₂ hz hcx₂.symm hxz).2.2.2).trans (h6 z hz)⟩
  -- the codes belong to `N[H ↾ α]`
  obtain ⟨α, hα, -, K, h, y, hy, hxy⟩ := exists_common_stage M.H M.lim.1.1 (empty_mem_lim M.lim.1) ![x₁, x₂]
    fun j => by
      fin_cases j
      exacts [hx₁, hx₂]
  have hy₁ : y 0 ∈ Rl K.Ext := hy 0
  have hy₂ : y 1 ∈ Rl K.Ext := hy 1
  have hxy₁ : x₁ = h.emb (y 0) := hxy 0
  have hxy₂ : x₂ = h.emb (y 1) := hxy 1
  have hT := K.chkEmb.isTreeOn (M.tree' hS)
  have hκ := K.chkEmb.isOrd_iff.2 (M.ord' hS)
  have h8 : ∀ {c}, c ∈ Rl K.Ext → ∀ {x}, x ∈ Rl M.H.Ext →
      (x ∈ proj (h.emb (sctT (num 5) c (K.chkEmb M.T') (K.chkEmb M.κ'))) (h.emb (K.chkEmb M.κ')) ↔
        UnA M.pr (h.emb c) x) := fun {c} hc {x} hx => by
    rw [h.emb.mem_proj_sctT (num_mem_omega 5) hc hx, h.emb.map_num, h.emb_chk, h.emb_chk]
    exact Iff.rfl
  have hT₁ := isTreeOn_sctT (num_mem_omega 5) hy₁ hT
  have hT₂ := isTreeOn_sctT (num_mem_omega 5) hy₂ hT
  have h9 := absCompl_of_derivedM M.lim hα h hκ hT₁ hT₂ (fun x hx hx' => by
    have hxR : x ∈ Rl K.Ext := SetModel.mem_Rl.2 (mem_proj.1 hx).1
    have hxR' := (h.emb_mem_Rstar M.lim.1.1 hα).2 hxR
    obtain ⟨z, hz, hxz⟩ := M.exists_real hxR'
    have h10 := (h8 hy₁ (M.mem_Rl hxR')).1 ((h.emb.mem_proj_iff hT₁).2 hx)
    have h11 := (h8 hy₂ (M.mem_Rl hxR')).1 ((h.emb.mem_proj_iff hT₂).2 hx')
    rw [← hxy₁] at h10
    rw [← hxy₂] at h11
    exact (h7 _ z hxR' hz hxz).2.1 h11 ((h7 _ z hxR' hz hxz).1.1 h10)) fun x hx => by
    obtain ⟨z, hz, hxz⟩ := M.exists_real hx
    rw [h8 hy₁ (M.mem_Rl hx), h8 hy₂ (M.mem_Rl hx), ← hxy₁, ← hxy₂, (h7 x z hx hz hxz).1, (h7 x z hx hz hxz).2]
    exact em _
  refine ⟨_, (mem_Homstar M.lim.1.1 M.H).2 ⟨α, hα, K, h, _, _, ⟨_, _, h9⟩, rfl⟩, ?_⟩
  refine M.map_eq (fun x hx => (mem_inter.1 hx).2) hBs.subset fun x z hx hz hxz => ?_
  rw [mem_inter, and_iff_left hx, h8 hy₁ (M.mem_Rl hx), ← hxy₁, (h7 x z hx hz hxz).1]

/-- **`Hom*` is the set of the Suslin and co-Suslin sets of `W`.** -/
theorem map_Homstar (hA : AD W) : M.f (Homstar M.H) = M.i (scsC W) := by
  refine SetModel.ext fun u => ?_
  rw [M.f.mem_map, M.i.mem_map]
  constructor
  · rintro ⟨A, hA', rfl⟩
    exact M.exists_scs_of_mem_Homstar hS hA'
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨A, hA', h1⟩ := M.exists_mem_Homstar_of_scs hS hA hB
    exact ⟨A, hA', h1.symm⟩

/-- The derived model of `N` at `l` given by `H` is `L(ℝ, Γ)` of `W`, for the set `Γ` of the Suslin
and co-Suslin sets of `W`. -/
theorem nonempty_equiv_derivedM (hA : AD W) :
    Nonempty (classSub (InL (opair (Rl W) (scsC W))) ≃[L] DerivedM M.H) :=
  nonempty_inL_equiv M.i M.f M.ord_i M.ord_f (by
    rw [M.i.map_opair, M.f.map_opair, M.real_eq, M.map_Homstar hS hA])

end SymModel

end Main

end DerivedModel
