module

public import DerivedModel.Section8.Theorem8_5Witness

/-!
# The homogeneity measures are ultrafilters

Claims 1 and 2 in the proof of Theorem 1.1 of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is
homogeneous*, for Theorem 8.5 of J. R. Steel, *The derived model theorem*.

* `GmHyp.gmM_dich`: Claim 1. `GmHyp.gmM_inter`: Claim 2 for two sets. `GmHyp.isUltOn_gmM`.
* `GmHyp.sect_mem_gmM`: the measure `μ_ρ` concentrates on the section of the tree at `ρ`.

Departure from the source: Claim 2 is proved for two sets. The countable additivity holds for all ultrafilters
under `AD` (`AD.ult_countable`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A φ Θ l S κ X Y ρ : V}

/-- The second player wins by copying the moves of the first player. -/
theorem GmHyp.sect_mem_gmM (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    sect l (thT A Θ l) ρ ∈ gmM A Θ l S κ ρ := by
  sorry

theorem GmHyp.empty_notMem_gmM (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    ∅ ∉ gmM A Θ l S κ ρ := by
  sorry

theorem gmM_up (h : X ∈ gmM A Θ l S κ ρ) (hXY : X ⊆ Y) (hY : Y ⊆ FinSeq l) : Y ∈ gmM A Θ l S κ ρ := by
  sorry

/-- **Claim 1.** -/
theorem GmHyp.gmM_dich (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) (hX : X ⊆ FinSeq l) :
    X ∈ gmM A Θ l S κ ρ ∨ FinSeq l \ X ∈ gmM A Θ l S κ ρ := by
  sorry

/-- **Claim 2**, for two sets. -/
theorem GmHyp.gmM_inter (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) (hX : X ∈ gmM A Θ l S κ ρ)
    (hY : Y ∈ gmM A Θ l S κ ρ) : X ∩ Y ∈ gmM A Θ l S κ ρ := by
  sorry

theorem GmHyp.isUltOn_gmM (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    IsUltOn (FinSeq l) (gmM A Θ l S κ ρ) where
  sub _ hZ := (mem_gmM.1 hZ).1
  up _ _ hZ h1 h2 := gmM_up hZ h1 h2
  inter _ _ hZ hZ' := H.gmM_inter hρ hZ hZ'
  dich _ hZ := H.gmM_dich hρ hZ
  ne := H.empty_notMem_gmM hρ

end DerivedModel
