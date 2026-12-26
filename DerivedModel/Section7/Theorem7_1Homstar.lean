module

public import DerivedModel.Section7.HomstarScales
public import DerivedModel.Section7.Lemma7_4
public import DerivedModel.Section7.Theorem7_1Borel

/-!
# The sets in `Hom*` in the derived model

Facts on `Hom*` for the proof of Theorem 7.1 of J. R. Steel, *The derived model theorem*, that use
Lemma 7.4.

* `reflectsGood_Homstar`: real formulas reflect to `Hom*`, by Corollary 7.8.
* `dcon_derivedM`: dependent choice for the reals of the derived model.
* `scs_of_mem_Homstar`: the sets in `Hom*` are Suslin and co-Suslin in the derived model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {G : Generic (levyCol l)}
  {A' : DerivedM G}

/-- **Reflection to `Hom*`.** If a real formula is true of a real `x` of the derived model and of some set of reals
there, then it is true of `x` and of a set in `Hom*`. This is Corollary 7.8 for the set `{x}` in `Hom*`. -/
theorem reflectsGood_Homstar (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ReflectsGood fun E : DerivedM G => (E : G.Ext) ∈ Homstar G := by
  intro ψ x hx ⟨E, hE, h1⟩
  obtain ⟨α, hα, K, h, y, hy, hxy⟩ := exists_stage hl.1.1 ((mem_Rl_derivedM_iff hl.1 G x).1 hx)
  obtain ⟨A, hA, hyA⟩ := exists_isStar hl hα h (singleton_mem_HomLt (hl.ext (sizeLt_levyCol hl hα) K) hy)
  have hz := hyA.singleton hl hα h hy hxy
  obtain ⟨φ, hφ⟩ : HP fun M (E : Fin 2 → M) (_ : Fin 0 → HC M) => ∃ x : HC M, x.1 ∈ E 0 ∧
      (x.1 ∈ Rl M ∧ ψ.Real (E 1) ![x.1]) := .ex (.and (.pred 0 (Fin.last 0)) (.real₁ 1 ψ (Fin.last 0)))
  obtain ⟨B, hB, h2⟩ := corollary7_8 hl G hA φ ⟨E, hE, (hφ ⟨DerivedM G⟩ ![A, E] ![]).1
    ⟨⟨x, isHC_real hx⟩, ((hz x).2 rfl).1, hx, h1⟩⟩
  obtain ⟨z, h3, h4, h5⟩ := (hφ ⟨DerivedM G⟩ ![A, B] ![]).2 h2
  have h6 : z.1 = x := (hz z.1).1 ⟨h3, h4⟩
  rw [h6] at h5
  exact ⟨B, hB, h5⟩

/-- Dependent choice for the reals of the derived model. -/
theorem dcon_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) : DCon (Rl (DerivedM G)) :=
  (reflectsGood_Homstar hl G).dcon fun _ hE => cDcn_of_mem_Homstar hl hE

/-- The sets in `Hom*` are Suslin in the derived model: they have scales that are coded by sets of reals. -/
theorem isSuslin_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) : IsSuslin A' := by
  obtain ⟨D', -, h1, h2⟩ := exists_rScl_of_mem_Homstar hl hA
  have hdc := dcon_derivedM hl G
  exact h1 ▸ (h2.scaleOn hdc (tsec_subset _ _) (tsec_subset _ _)).isSuslin hdc.ccRl

/-- **The sets in `Hom*` are Suslin and co-Suslin in the derived model.** -/
theorem scs_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) : SCS A' := by
  refine ⟨isSuslin_of_mem_Homstar hl hA, isSuslin_of_mem_Homstar hl ?_⟩
  have h1 := compl_mem_Homstar hl hA
  rw [← coe_Rl_derivedM hl G] at h1
  have h2 := (InL.emb (opair (Rstar G) (Homstar G))).map_sdiff (Rl (DerivedM G)) A'
  exact (congrArg (· ∈ Homstar G) h2).mpr h1

/-- **`AD⁺` in the derived model** from Corollary 7.8. -/
theorem adPlus_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) : ADPlus (DerivedM G) :=
  adPlus_of_reflectsGood (reflectsGood_Homstar hl G) (fun _ hE => isDet_of_mem_Homstar hl hE)
    (fun _ hE => cDcn_of_mem_Homstar hl hE) fun _ hE => scs_of_mem_Homstar hl hE

end DerivedModel
