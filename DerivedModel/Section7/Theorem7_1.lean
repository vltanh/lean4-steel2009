module

public import DerivedModel.Section6.HCTransfer
public import DerivedModel.Section7.Reflection
public import DerivedModel.Section7.Theorem7_1ADPlus
public import DerivedModel.Section7.Theorem7_1Converse

/-!
# The derived model theorem

Theorem 7.1 of J. R. Steel, *The derived model theorem*. The steps of the proof are in these files.

* `Theorem7_1Determinacy.lean`: the axiom of determinacy and dependent choice in the derived model.
* `Theorem7_1Homstar.lean`: the sets in `Hom*` are Suslin and co-Suslin there.
* `Theorem7_1ADPlus.lean`: the other two axioms of `AD⁺`.
* `Theorem7_1Converse.lean`: the sets of reals that are Suslin and co-Suslin there are in `Hom*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- The reals of the derived model are the elements of `ℝ*`. -/
theorem coe_mem_Rl_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (x : DerivedM G) :
    x ∈ Rl (DerivedM G) ↔ (x : G.Ext) ∈ Rstar G := mem_Rl_derivedM_iff hl.1 G x

/-- **Theorem 7.1** (`thm:7.1`) (Woodin, the derived model theorem). Let `l` be a limit of Woodin
cardinals, and let `L(ℝ*, Hom*)` be a derived model at `l`. Then `L(ℝ*, Hom*)` satisfies `AD⁺`, and
`Hom*` is the set of the sets `A ⊆ ℝ*` that are Suslin and co-Suslin in `L(ℝ*, Hom*)`.

The proof is the paper's. The failure of an axiom of `AD⁺` for a set of reals is a statement about
`(HC*, ∈, B)`. By Lemma 7.4 a failure in `L(ℝ*, Hom*)` gives one in `V = V[G ↾ 0]` for a set `B` in
`Hom_{<l}`, and there is none (`ad_derivedM`, `dcon_derivedM`, `adPlus_derivedM`). The sets in
`Hom*` are Suslin and co-Suslin in `L(ℝ*, Hom*)` by Theorem 5.3 and Lemma 7.3
(`scs_of_mem_Homstar`), and the converse holds by the homogeneity and the universality of the
collapse (`mem_Homstar_of_scs`).

Departure from the paper: the paper derives from `Hom_{<l}`-determinacy and the scales of Theorem
5.3 that no set in `Hom_{<l}` codes a counterexample to Ordinal Determinacy or to the existence of
`∞`-Borel codes. The theorem on games on ordinals to which it refers in footnote 11, and the
locality of the codes (footnote 10), are about models of AD, and `V` is a model of choice. Here they
are applied in `L(ℝ*, Hom*)`, which satisfies AD and dependent choice for the reals by the first two
steps, to the set `B*`, which is Suslin and co-Suslin there, and Lemma 7.3 gives the claim for `B`
(`not_ctr_of_mem_HomLt`). -/
theorem theorem7_1 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ADPlus (DerivedM G) ∧ ∀ A : G.Ext, A ∈ Homstar G ↔
      ∃ B : DerivedM G, (B : G.Ext) = A ∧ B ⊆ Rl (DerivedM G) ∧ SCS B := by
  refine ⟨adPlus_derivedM hl G, fun A => ⟨fun hA => ?_, ?_⟩⟩
  · have hA' : ((⟨A, (inL_right _ _).mem hA⟩ : DerivedM G) : G.Ext) ∈ Homstar G := hA
    exact ⟨_, rfl, subset_Rl_of_mem_Homstar hl hA', scs_of_mem_Homstar hl hA'⟩
  · rintro ⟨B, rfl, hB, h⟩
    exact mem_Homstar_of_scs hl hB h

end DerivedModel
