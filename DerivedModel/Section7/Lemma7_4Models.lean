module

public import DerivedModel.Section7.ADPlusTransfer
public import DerivedModel.Section7.Lemma7_4Case1
public import DerivedModel.Section7.Lemma7_4Wadge

/-!
# `AD⁺` in the models `L(C, ℝ*)`

The first step of Case 2 in the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*
(p. 312): "From Case 1 and our proof of the derived model theorem modulo Lemma 7.4, we get
`∀C ∈ Hom* (L(C, ℝ*) ⊨ AD⁺)`". Claim 1 uses only the axiom of determinacy and dependent choice for
the reals (`ad_LCD`, `dcon_LCD`), as footnote 15 does. All models `L(C, ℝ*)` are considered as
submodels of the derived model.

* `LCD C`: the model `L(C, ℝ*)`, for a set `C` of the derived model.
* `lemma7_4_case1_derivedM`: Case 1 for a witness in `L(C, ℝ*)`, stated in the derived model.
* `UR.exists_mem_HomLt_of_inL`: Case 1 for a statement with quantifiers over the reals.
* `ad_LCD`, `dcon_LCD`: the axiom of determinacy and dependent choice for the reals in `L(C, ℝ*)`.
* `adPlus_LCD`: `AD⁺` in `L(C, ℝ*)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- Two models with the same reals agree on the statements with quantifiers over the reals. -/
theorem UR.iff_of_emb {W N : Type u} [L.Structure W] [L.Structure N] [IsZF W] [IsZF N]
    {P : ∀ A : ZModel.{u}, A → Prop} (hP : UR fun A E (_ : Fin 0 → A) => P A E) (e : EndEmb W N)
    (hR : e (Rl W) = Rl N) {E : W} : P ⟨N⟩ (e E) ↔ P ⟨W⟩ E := by
  obtain ⟨φ, hφ⟩ := hP
  have h1 := RF.real_endEmb e (fun y hy => by rw [← hR] at hy; exact (e.mem_map.1 hy).imp fun _ h => h.2)
    (E := E) φ ![]
  rw [show (fun i => e ((![] : Fin 0 → W) i)) = ![] from funext fun i => i.elim0] at h1
  exact (hφ ⟨N⟩ (e E) ![] fun i => i.elim0).trans (h1.trans (hφ ⟨W⟩ E ![] fun i => i.elim0).symm)

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)} {φ : (LP 2).BoundedFormula Empty 0}

/-- The model `L(C, ℝ*)`, as a submodel of the derived model. -/
noncomputable abbrev LCD (C : DerivedM G) : L.Substructure (DerivedM G) :=
  classSub (InL (opair C (Rl (DerivedM G))))

omit [Countable V] in
/-- The ordinals of the extension are in the derived model. -/
theorem exists_ord_derivedM (x : G.Ext) (hx : IsOrd x) :
    ∃ β : DerivedM G, InL.emb (opair (Rstar G) (Homstar G)) β = x := InL.exists_ord _ hx

/-- The levels over `(C, ℝ*)` are the same in the derived model and in the extension. -/
theorem inL_derivedM_iff (hl : IsLimWoodin l) {C x : DerivedM G} :
    InL (opair (C : G.Ext) (Rstar G)) (x : G.Ext) ↔ InL (opair C (Rl (DerivedM G))) x := by
  have h1 := (InL.emb (opair (Rstar G) (Homstar G))).inL_iff exists_ord_derivedM
    (X := opair C (Rl (DerivedM G))) (x := x)
  rw [EndEmb.map_opair] at h1
  change InL (opair (C : G.Ext) ((Rl (DerivedM G) : DerivedM G) : G.Ext)) (x : G.Ext) ↔ _ at h1
  rwa [coe_Rl_derivedM hl G] at h1

/-- **Case 1 of Lemma 7.4 in the derived model.** If `L(C, ℝ*)` has a `φ`-witness for `A*`, for some
`C ∈ Hom*`, then `V[G ↾ α]` has a `φ`-witness for `A` in `Hom_{<l}`. -/
theorem lemma7_4_case1_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) {A' : DerivedM G} (hA' : IsStar h A A') {C B : DerivedM G}
    (hC : (C : G.Ext) ∈ Homstar G) (hi : InL (opair C (Rl (DerivedM G))) B) (hB : B ⊆ Rl (DerivedM G))
    (hφ : HCSat ![A', B] φ ![]) :
    ∃ B, B ∈ HomLt (K.chkEmb l) (omega : K.Ext) ∧ HCSat ![A, B] φ ![] := by
  let e := InL.emb (opair (Rstar G) (Homstar G))
  have hR : e (Rl (DerivedM G)) = Rstar G := coe_Rl_derivedM hl G
  have hA₁ : A' ⊆ Rl (DerivedM G) :=
    subset_Rl_of_mem_Homstar hl ((mem_Homstar_iff_exists_isStar hl _).2 ⟨α, hα, K, h, A, hA, hA'⟩)
  have h1 := (D1.witV φ (n := 3) (.var 0) (.var 1) (.var 2)).endEmb_iff e ![Rl _, A', B]
  refine lemma7_4_case1 hl hα h hA' hC ((inL_derivedM_iff hl).2 hi) (hR ▸ e.subset_iff.2 hB) ?_
  rw [← hR]
  exact h1.2 ((witV_iff hA₁ hB).2 hφ)

variable {C : DerivedM G}

omit [Countable V] in
/-- The reals of `L(C, ℝ*)`. -/
theorem emb_Rl_LCD (C : DerivedM G) : InL.emb (opair C (Rl (DerivedM G))) (Rl (LCD C)) = Rl (DerivedM G) :=
  InL.coe_Rl C

/-- **Case 1 of Lemma 7.4 for statements with quantifiers over the reals.** If the statement `P` is
true in `L(C, ℝ*)` of some set of reals, `C ∈ Hom*`, then it is true in `V[G ↾ α]` of a set in
`Hom_{<l}`. -/
theorem UR.exists_mem_HomLt_of_inL {P : ∀ A : ZModel.{u}, A → Prop} (hP : UR fun A E (_ : Fin 0 → A) => P A E)
    (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) (hC : (C : G.Ext) ∈ Homstar G) {E : LCD C}
    (hE : E ⊆ Rl (LCD C)) (h1 : P ⟨LCD C⟩ E) : ∃ B : K.Ext, B ∈ HomLt (K.chkEmb l) omega ∧ P ⟨K.Ext⟩ B := by
  have h1' := (UR.iff_of_emb hP (InL.emb (opair C (Rl (DerivedM G)))) (emb_Rl_LCD C)).2 h1
  have hE' : (E : DerivedM G) ⊆ Rl (DerivedM G) := by
    have h2 := (InL.emb (opair C (Rl (DerivedM G)))).subset_iff.2 hE
    rwa [emb_Rl_LCD] at h2
  obtain ⟨ψ, hψ⟩ := hP
  obtain ⟨φ, hφ⟩ := HP.exists_real.{u} (1 : Fin 2) ψ
  -- the first predicate is not used
  have hA := singleton_mem_HomLt (hl.ext (sizeLt_levyCol hl hα) K) (cstR_mem empty_mem_omega)
  obtain ⟨A', -, hA'⟩ := exists_isStar hl hα h hA
  have h0 : ∀ (M : ZModel.{u}) (c : Fin 0 → HC M), c = ![] := fun _ _ => Subsingleton.elim _ _
  obtain ⟨B, hB, h2⟩ := lemma7_4_case1_derivedM hl hα h hA hA' hC E.property hE' (φ := φ) (by
    obtain ⟨c, -, h3⟩ := (hφ ⟨DerivedM G⟩ ![A', E] ![] fun i => i.elim0).2
      ((hψ ⟨DerivedM G⟩ E ![] fun i => i.elim0).1 h1')
    exact h0 ⟨DerivedM G⟩ c ▸ h3)
  exact ⟨B, hB, (hψ ⟨K.Ext⟩ B ![] fun i => i.elim0).2
    ((hφ ⟨K.Ext⟩ ![_, B] ![] fun i => i.elim0).1 ⟨![], fun i => i.elim0, h2⟩)⟩

/-- The axiom of determinacy in `L(C, ℝ*)`, for `C ∈ Hom*`. -/
theorem ad_LCD (hl : IsLimWoodin l) (hC : (C : G.Ext) ∈ Homstar G) : AD (LCD C) := fun E hE => by
  by_contra h1
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  obtain ⟨B, hB, h2⟩ := UR.exists_mem_HomLt_of_inL (P := fun _ E => ¬ SDet E) UR.sDet.not hl h0 h hC hE
    (mt isDet_iff_sDet.2 h1)
  exact h2 (isDet_iff_sDet.1 (HomLt.isDet (hl.ext (sizeLt_levyCol hl h0) K) hB))

/-- Dependent choice for the reals in `L(C, ℝ*)`, for `C ∈ Hom*`. -/
theorem dcon_LCD (hl : IsLimWoodin l) (hC : (C : G.Ext) ∈ Homstar G) : DCon (Rl (LCD C)) :=
  dcon_iff_cDcn.2 fun E hE => by
    by_contra h1
    have h0 := empty_mem_lim hl.1
    obtain ⟨K, h⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
    obtain ⟨B, hB, h2⟩ := UR.exists_mem_HomLt_of_inL (P := fun _ E => ¬ CDcn E) UR.cDcn.not hl h0 h hC hE h1
    exact h2 (dcon_iff_cDcn.1 (dc_of_isZFC K.Ext (Rl K.Ext)) B (mem_HomLt.1 hB).1)

/-- Every set in `Hom*` is Suslin and co-Suslin in `L(E, ℝ*)` for some `E ∈ Hom*`: the set `E` codes
scales on the set and on its complement, by Theorem 5.3. -/
theorem exists_scs_LCD (hl : IsLimWoodin l) {A : DerivedM G} (hA : (A : G.Ext) ∈ Homstar G) :
    ∃ E : DerivedM G, (E : G.Ext) ∈ Homstar G ∧ ∃ A₀ : LCD E, (A₀ : DerivedM G) = A ∧ SCS A₀ := by
  have hA' : ((Rl (DerivedM G) \ A : DerivedM G) : G.Ext) ∈ Homstar G := by
    have h1 := compl_mem_Homstar hl hA
    rw [← coe_Rl_derivedM hl G] at h1
    have h2 := (InL.emb (opair (Rstar G) (Homstar G))).map_sdiff (Rl (DerivedM G)) A
    exact (congrArg (· ∈ Homstar G) h2).mpr h1
  obtain ⟨D₁, hD₁, h1, h2⟩ := exists_rScl_of_mem_Homstar hl hA
  obtain ⟨D₂, hD₂, h3, h4⟩ := exists_rScl_of_mem_Homstar hl hA'
  obtain ⟨E, hE, rfl, rfl, -⟩ := exists_join_Homstar hl (empty_mem_lim hl.1) hD₁ hD₂
  let e := InL.emb (opair E (Rl (DerivedM G)))
  have hR : e (Rl (LCD E)) = Rl (DerivedM G) := emb_Rl_LCD E
  have hdc := dcon_LCD hl hE
  let E₀ : LCD E := InL.set E
  have hE₀ : e E₀ = E := rfl
  have h5 : ∀ i j, e (tsec j (tsec i E₀)) = tsec j (tsec i E) := fun i j => by
    rw [map_tsec_of_eq hR, map_tsec_of_eq hR, hE₀]
  have key : ∀ i, RScl (tsec 0 (tsec i E)) (tsec 1 (tsec i E)) → IsSuslin (tsec 1 (tsec i E₀)) := fun i h6 => by
    have h7 : RScl (tsec 0 (tsec i E₀)) (tsec 1 (tsec i E₀)) := by
      refine (UR.iff_of_emb (P := fun _ A => RScl (tsec 0 A) (tsec 1 A)) (UR.rScl 0 1) e hR).1 ?_
      rwa [map_tsec_of_eq hR, hE₀]
    exact (h7.scaleOn hdc (tsec_subset _ _) (tsec_subset _ _)).isSuslin hdc.ccRl
  refine ⟨E, hE, tsec 1 (tsec 0 E₀), (h5 0 1).trans h1, key 0 h2, ?_⟩
  have h8 : Rl (LCD E) \ tsec 1 (tsec 0 E₀) = tsec 1 (tsec 1 E₀) := e.inj (by
    rw [e.map_sdiff, hR, h5, h5, h1, h3])
  rw [h8]
  exact key 1 h4

/-- **`AD⁺` in the models `L(C, ℝ*)`** (`text:7.4-adplus`), for `C ∈ Hom*`. This is the beginning of
Case 2 (p. 312): "From Case 1 and our proof of the derived model theorem modulo Lemma 7.4, we get
`∀C ∈ Hom* (L(C, ℝ*) ⊨ AD⁺)`".

A failure of `AD⁺` is coded by a set `E` of reals, by a statement with quantifiers over the reals.
By Case 1 there is such a set `E` in `Hom_{<l}` of `V[G ↾ 0]`, and by Lemma 7.3 the set `E*` codes a
failure too. But `E*` is Suslin and co-Suslin in a model `L(D, ℝ*)`, `D ∈ Hom*`, that satisfies `AD`
and dependent choice for the reals. -/
theorem adPlus_LCD (hl : IsLimWoodin l) (hC : (C : G.Ext) ∈ Homstar G) : ADPlus (LCD C) := by
  refine adPlus_of_noCtr fun E hE => ?_
  by_contra h1
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  obtain ⟨B, hB, h2⟩ := UR.exists_mem_HomLt_of_inL (P := fun _ E => ¬ NoCtr E) UR.noCtr.not hl h0 h hC hE h1
  obtain ⟨B', hB', h3⟩ := exists_isStar hl h0 h hB
  obtain ⟨D, hD, A₀, rfl, hS⟩ := exists_scs_LCD hl hB'
  have hW := ad_LCD hl hD
  have hdc := dcon_LCD hl hD
  have hA₀ : A₀ ⊆ Rl (LCD D) := (InL.emb (opair D (Rl (DerivedM G)))).subset_iff.1 (by
    rw [emb_Rl_LCD]; exact subset_Rl_of_mem_Homstar hl hB')
  have h4 : NoCtr A₀ := ⟨isDet_iff_sDet.1 (hW _ hA₀), dcon_iff_cDcn.1 hdc _ hA₀, hW.not_ctrOD hdc hS,
    hW.not_ctrBo hdc hS⟩
  exact h2 ((UR.isStar_iff₀ (P := fun _ E => NoCtr E) UR.noCtr hl h0 h hB h3).2
    ((noCtr_iff_of_emb (InL.emb (opair D (Rl (DerivedM G)))) (emb_Rl_LCD D)).2 h4))

end DerivedModel
