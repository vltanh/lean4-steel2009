module

public import DerivedModel.Section6.Continuation
public import DerivedModel.Section7.ADPlusTransfer
public import DerivedModel.Section7.Theorem7_1ADPlus

/-!
# The sets in `Hom_{<l}` do not code a failure of `AD⁺`

Let `l` be a limit of Woodin cardinals of a countable model `V` of ZFC. The sets in `Hom_{<l}` are
determined (Theorem 2.7), and `V` satisfies the axiom of choice. By the claim in the proof of
Theorem 7.1 (`not_ctr_of_mem_HomLt`) no set in `Hom_{<l}` codes a counterexample to the other two
axioms of `AD⁺`. The claim is about the models `V[G ↾ α]`, and a set `E ∈ Hom_{<l}` of `V` and its
continuation to `V[G ↾ α]` have the same properties with quantifiers over the reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- If `l` is a limit of Woodin cardinals of a countable model, then no set in `Hom_{<l}` codes a
failure of `AD⁺`. -/
theorem noCtr_of_mem_HomLt_of_countable (hl : IsLimWoodin l) {E : V} (hE : E ∈ HomLt l omega) :
    NoCtr E := by
  obtain ⟨G, -⟩ := exists_generic (levyCol l) (empty_mem_colP l)
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, hK⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  have hs := sizeLt_levyCol hl h0
  obtain ⟨E₁, h1⟩ := exists_continues hl hE K
  have hP : UR fun A E (_ : Fin 0 → A) => ¬ CtrOD E ∧ ¬ CtrBo E := .and UR.ctrOD.not UR.ctrBo.not
  obtain ⟨φ, hφ⟩ := hP
  have h2 := (IsExtn.of_continues hl hs hE h1).real_iff hl hs φ (c := ![]) fun i => i.elim0
  rw [show (fun i => K.chkEmb ((![] : Fin 0 → V) i)) = ![] from funext fun i => i.elim0] at h2
  exact ⟨isDet_iff_sDet.1 (HomLt.isDet hl hE),
    dcon_iff_cDcn.1 (dc_of_isZFC V (Rl V)) E (mem_HomLt.1 hE).1,
    (hφ ⟨V⟩ E ![] fun i => i.elim0).2 (h2.1 ((hφ ⟨K.Ext⟩ E₁ ![] fun i => i.elim0).1
      (not_ctr_of_mem_HomLt hl h0 hK (h1.mem_HomLt hl hs))))⟩

end DerivedModel
