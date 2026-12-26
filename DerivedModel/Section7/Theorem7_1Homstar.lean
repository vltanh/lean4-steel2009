module

public import DerivedModel.Section7.Theorem7_1Determinacy

/-!
# The sets in `Hom*` are Suslin and co-Suslin in the derived model

One half of the last part of Theorem 7.1 of J. R. Steel, *The derived model theorem* (p. 307). The
other half is in `Theorem7_1Converse.lean`.

* `isSuslin_of_mem_Homstar`: every set in `Hom*` is Suslin in `L(ℝ*, Hom*)`.
* `scs_of_mem_Homstar`: it is also co-Suslin there, since `Hom*` is closed under complements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {G : Generic (levyCol l)}
  {A' : DerivedM G}

/-- The sets in `Hom*` are Suslin in the derived model: a set in `Hom*` codes a scale on them, by
Theorem 5.3 and Lemma 7.3 (`exists_rScl_of_mem_Homstar`). -/
theorem isSuslin_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) :
    IsSuslin A' := by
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

end DerivedModel
