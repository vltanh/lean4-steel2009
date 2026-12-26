module

public import DerivedModel.Section6.Continuation
public import DerivedModel.Section7.ADPlusTransfer
public import DerivedModel.Section7.Theorem7_1Homstar

/-!
# `AD⁺` for models whose sets of reals are in `Hom_{<l}`

Let `l` be a limit of Woodin cardinals of a countable model `V` of ZFC, and let `D` be a derived model of `V` at
`l`. A set `E ∈ Hom_{<l}` continues to a set `E*` in `Hom*`, and the structures `(HC, ∈, E)` and `(HC*, ∈, E*)` have
the same theory (Lemma 7.3). So if `D` satisfies `AD⁺`, then `E` does not code a failure of `AD⁺`
(`noCtr_of_adPlus_derivedM`), and every model of ZF with the reals of `V` in which all sets of reals are in
`Hom_{<l}` satisfies `AD⁺` (`adPlus_of_adPlus_derivedM`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- If a derived model at `l` satisfies `AD⁺`, then no set in `Hom_{<l}` codes a failure of `AD⁺`. -/
theorem noCtr_of_adPlus_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (h : ADPlus (DerivedM G)) {E : V}
    (hE : E ∈ HomLt l omega) : NoCtr E := by
  obtain ⟨α, h0⟩ := hl.1.2.1
  obtain ⟨K, hK⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 α h0)
  have hs := sizeLt_levyCol hl h0
  obtain ⟨E₁, h1⟩ := exists_continues hl hE K
  obtain ⟨E₂, h2, h3⟩ := exists_isStar hl h0 hK (h1.mem_HomLt hl hs)
  have h4 : NoCtr E₂ := h.noCtr (subset_Rl_of_mem_Homstar hl h2) (scs_of_mem_Homstar hl h2)
  have h5 : NoCtr E₁ := (UR.isStar_iff₀ (P := fun _ E => NoCtr E) UR.noCtr hl h0 hK (h1.mem_HomLt hl hs) h3).2 h4
  obtain ⟨φ, hφ⟩ := UR.noCtr.{u} (n := 0)
  have h6 := (IsExtn.of_continues hl hs hE h1).real_iff hl hs φ (c := ![]) fun i => i.elim0
  rw [show (fun i => K.chkEmb ((![] : Fin 0 → V) i)) = ![] from funext fun i => i.elim0] at h6
  exact (hφ ⟨V⟩ E ![] fun i => i.elim0).2 (h6.1 ((hφ ⟨K.Ext⟩ E₁ ![] fun i => i.elim0).1 h5))

/-- **`AD⁺` from sets in `Hom_{<l}`, for a derived model of `AD⁺`.** -/
theorem adPlus_of_adPlus_derivedM {M : Type u} [L.Structure M] [IsZF M] (hl : IsLimWoodin l) (G : Generic (levyCol l))
    (hG : ADPlus (DerivedM G)) (e : EndEmb M V) (hR : e (Rl M) = Rl V)
    (h : ∀ A : M, A ⊆ Rl M → e A ∈ HomLt l omega) : ADPlus M :=
  adPlus_of_noCtr fun E hE => (noCtr_iff_of_emb e hR).1 (noCtr_of_adPlus_derivedM hl G hG (h E hE))

end DerivedModel
