module

public import DerivedModel.Section7.ReflectionParameters
public import DerivedModel.Section7.ReflectionStages

/-!
# The elementary chain of the structures of the hereditarily countable sets

Let `l` be a limit of Woodin cardinals, `G` a generic filter on `Col(ω, <l)`, and `α ⊆ β` elements
of `l`. For `l`-absolutely complemented trees `T_i` of `V[G ↾ α]`, the structure `(HC, ∈, p[T_i])`
of `V[G ↾ α]` is an elementary substructure of the structure `(HC, ∈, p[T_i])` of `V[G ↾ β]`
(`hcSat_step`). This is the step of the elementary chain in the proof of Lemma 7.3 of J. R. Steel,
*The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l α β : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)} {K' : Generic (levyCol β)}

/-- The step from `V[G ↾ α]` to `V[G ↾ β]` is elementary for the hereditarily countable sets with
the projections of absolutely complemented trees. -/
theorem hcSat_step (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) (h : IsRestr G K) (h' : IsRestr G K')
    (hαβ : α ⊆ β) {k n : ℕ} {Y T : Fin k → K.Ext}
    (hT : ∀ i, IsAbsCompl (K.chkEmb l) omega (Y i) (T i)) (φ : (LP k).BoundedFormula Empty n)
    (c : Fin n → HC K.Ext) (d : Fin n → HC K'.Ext) (hcd : ∀ i, (d i).1 = h.step h' hαβ (c i).1) :
    HCSat (fun i => proj (T i) (Y i)) φ c ↔
      HCSat (fun i => proj (h.step h' hαβ (T i)) (h.step h' hαβ (Y i))) φ d := by
  obtain ⟨𝕋, h𝕋, J, e, he⟩ := h.exists_small hl hβ h' hαβ
  have hl' := hl.ext (sizeLt_levyCol hl hα) K
  have h1 : ∀ i, proj (T i) (Y i) ∈ HomLt (K.chkEmb l) omega := fun i => by
    rw [homLt_eq_uBk hl']; exact mem_UBk.2 ⟨_, _, hT i, rfl⟩
  have h1' : ∀ i, Continues (K.chkEmb l) J (proj (T i) (Y i)) (proj (J.chkEmb (T i)) (J.chkEmb (Y i))) :=
    fun i => ⟨_, _, hT i, rfl, rfl⟩
  have hc : ∀ i, IsHC (J.chkEmb (c i).1) := fun i => J.chkEmb.isHC (c i).2
  refine (hcSat_iff_ext hl' h𝕋 h1 h1' φ c (fun i => ⟨_, hc i⟩) fun _ => rfl).trans ?_
  refine HCSat.iff_of_emb (equivEmb e) (fun r _ => ⟨e.symm r, e.apply_symm_apply r⟩) (fun i x _ => ?_)
    φ _ d fun i => (hcd i).trans (he _).symm
  have h2 : (h.step h' hαβ).toFun (T i) = e (J.chkEmb (T i)) := (he _).symm
  have h3 : (h.step h' hαβ).toFun (Y i) = e (J.chkEmb (Y i)) := (he _).symm
  obtain ⟨_, _, hS⟩ := hT i
  have h4 := (equivEmb e).mem_projM_iff (x := x) (J.chkEmb.isTr hS.left)
  rw [J.chkEmb.map_omega, (equivEmb e).map_omega] at h4
  rw [h2, h3]
  exact h4

end DerivedModel
