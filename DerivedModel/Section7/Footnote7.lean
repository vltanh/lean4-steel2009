module

public import DerivedModel.Section7.ADPlusHomLt
public import DerivedModel.Section7.SymmetricHull
public import DerivedModel.Section7.Theorem7_1

/-!
# Models whose sets of reals are in `Hom_{<l}`

Footnote 7 of J. R. Steel, *The derived model theorem*.

The paper gives the statement as a special case of the sentence that `AD⁺` holds in a model `W` if all sets of
reals of `W` are Suslin in a model of AD with the same reals. A model of ZFC is not a model of AD, so
the proof here is another one: a failure of `AD⁺` in `M` is coded by a set in `Hom_{<l}`, and such sets pass to a
derived model, which satisfies `AD⁺` by Theorem 7.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l : V}

/-- If `l` is a limit of Woodin cardinals, then no set in `Hom_{<l}` codes a failure of `AD⁺`. For a countable model
this follows from Theorem 7.1, and it is checked in a countable elementary submodel. -/
theorem noCtr_of_mem_HomLt (hl : IsLimWoodin l) {E : V} (hE : E ∈ HomLt l omega) : NoCtr E := by
  obtain ⟨M, hM, hs⟩ := exists_countable_sub (s := {l, E}) (by simp)
  let l' : M := ⟨l, hs (by simp)⟩
  let E' : M := ⟨E, hs (by simp)⟩
  have h1 : IsLimWoodin l' ∧ E' ∈ HomLt l' omega :=
    (UP.map_iff (P := fun B (c : Fin 2 → B) => IsLimWoodin (c 0) ∧ c 1 ∈ HomLt (c 0) omega)
      (by unfold IsLimWoodin; prove_up) M.subtype ![l', E']).1 ⟨hl, hE⟩
  obtain ⟨G, -⟩ := exists_generic (levyCol l') (empty_mem_colP l')
  have h2 := noCtr_of_adPlus_derivedM h1.1 G (theorem7_1 h1.1 G).1 h1.2
  obtain ⟨φ, hφ⟩ := UR.noCtr.{u} (n := 0)
  have h3 := (UP.real φ (f := fun _ (c : Fin 1 → _) => c 0) (t := fun i _ _ => i.elim0) (.var 0)
    fun i => i.elim0).map_iff M.subtype ![E']
  exact (hφ ⟨V⟩ E _ fun i => i.elim0).2 (h3.2 ((hφ ⟨M⟩ E' _ fun i => i.elim0).1 h2))

/-- **Footnote 7** (`fn:7`). Let `M ⊆ V` be a model of ZF with the reals of `V`, and let `l` be a limit of Woodin
cardinals of `V`. If every set of reals of `M` is in `Hom_{<l}`, then `M` satisfies `AD⁺`. -/
theorem footnote7 {M : Type u} [L.Structure M] [IsZF M] (hl : IsLimWoodin l) (e : EndEmb M V)
    (hR : e (Rl M) = Rl V) (h : ∀ A : M, A ⊆ Rl M → e A ∈ HomLt l omega) : ADPlus M :=
  adPlus_of_noCtr fun E hE => (noCtr_iff_of_emb e hR).1 (noCtr_of_mem_HomLt hl (h E hE))

end DerivedModel
