module

public import DerivedModel.Section7.HomstarScales
public import DerivedModel.Section7.Lemma7_4

/-!
# Determinacy and dependent choice in the derived model

The first steps of the proof of Theorem 7.1 of J. R. Steel, *The derived model theorem* (p. 306).

* `UR.exists_mem_HomLt`: Lemma 7.4 for a statement with quantifiers over the reals. If it is true of
  some set of reals of the derived model, then it is true in `V[G ↾ α]` of a set in `Hom_{<l}`.
* `ad_derivedM`: the derived model satisfies the axiom of determinacy.
* `dcon_derivedM`: the derived model satisfies dependent choice for the relations on the reals.

The paper takes `α = 0`, so that `V[G ↾ α]` is `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

/-- **Lemma 7.4 for statements with quantifiers over the reals.** If the statement `P` is true of some
set of reals of the derived model, then it is true in `V[G ↾ α]` of a set in `Hom_{<l}`. -/
theorem UR.exists_mem_HomLt {P : ∀ A : ZModel.{u}, A → Prop}
    (hP : UR fun A E (_ : Fin 0 → A) => P A E) (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K)
    {E : DerivedM G} (hE : E ⊆ Rl (DerivedM G)) (h1 : P ⟨DerivedM G⟩ E) :
    ∃ B : K.Ext, B ∈ HomLt (K.chkEmb l) omega ∧ P ⟨K.Ext⟩ B := by
  obtain ⟨ψ, hψ⟩ := hP
  obtain ⟨φ, hφ⟩ := HP.exists_real.{u} (1 : Fin 2) ψ
  -- the first predicate is not used
  have hA := singleton_mem_HomLt (hl.ext (sizeLt_levyCol hl hα) K) (cstR_mem empty_mem_omega)
  obtain ⟨A', -, hA'⟩ := exists_isStar hl hα h hA
  have h0 : ∀ (M : ZModel.{u}) (c : Fin 0 → HC M), c = ![] := fun _ _ => Subsingleton.elim _ _
  obtain ⟨B, hB, h2⟩ := lemma7_4 hl hα h hA hA' φ ⟨E, hE, by
    obtain ⟨c, -, h3⟩ := (hφ ⟨DerivedM G⟩ ![A', E] ![] fun i => i.elim0).2
      ((hψ ⟨DerivedM G⟩ E ![] fun i => i.elim0).1 h1)
    exact h0 ⟨DerivedM G⟩ c ▸ h3⟩
  exact ⟨B, hB, (hψ ⟨K.Ext⟩ B ![] fun i => i.elim0).2
    ((hφ ⟨K.Ext⟩ ![_, B] ![] fun i => i.elim0).1 ⟨![], fun i => i.elim0, h2⟩)⟩

/-- **The axiom of determinacy in the derived model.** If the game with the payoff `E` is not determined
in the derived model, then by Lemma 7.4 there is a set in `Hom_{<l}` with a game that is not
determined, against Theorem 2.7. -/
theorem ad_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) : AD (DerivedM G) := fun E hE => by
  by_contra h1
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  obtain ⟨B, hB, h2⟩ := UR.exists_mem_HomLt (P := fun _ E => ¬ SDet E) UR.sDet.not hl h0 h hE
    (mt isDet_iff_sDet.2 h1)
  exact h2 (isDet_iff_sDet.1 (HomLt.isDet (hl.ext (sizeLt_levyCol hl h0) K) hB))

/-- **Dependent choice for the reals of the derived model.** A relation without a sequence would give one
in `Hom_{<l}` by Lemma 7.4, against the axiom of choice. -/
theorem dcon_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) : DCon (Rl (DerivedM G)) :=
  dcon_iff_cDcn.2 fun E hE => by
    by_contra h1
    have h0 := empty_mem_lim hl.1
    obtain ⟨K, h⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
    obtain ⟨B, hB, h2⟩ := UR.exists_mem_HomLt (P := fun _ E => ¬ CDcn E) UR.cDcn.not hl h0 h hE h1
    exact h2 (dcon_iff_cDcn.1 (dc_of_isZFC K.Ext (Rl K.Ext)) B (mem_HomLt.1 hB).1)

end DerivedModel
