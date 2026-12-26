module

public import DerivedModel.Section6.HCTransfer
public import DerivedModel.Section7.Reflection
public import DerivedModel.Section7.Theorem7_1Converse
public import DerivedModel.Section7.Theorem7_1Homstar

/-!
# The derived model theorem

Theorem 7.1 of J. R. Steel, *The derived model theorem*. The two halves of the proof are in
`Theorem7_1Homstar.lean` and `Theorem7_1Converse.lean`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- The reals of the derived model are the elements of `ℝ*`. -/
theorem coe_mem_Rl_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (x : DerivedM G) :
    x ∈ Rl (DerivedM G) ↔ (x : G.Ext) ∈ Rstar G := mem_Rl_derivedM_iff hl.1 G x

/-- **Theorem 7.1** (`thm:7.1`) (Woodin, the derived model theorem). Let `l` be a limit of Woodin cardinals, and
let `L(ℝ*, Hom*)` be a derived model at `l`. Then `L(ℝ*, Hom*)` satisfies `AD⁺`, and `Hom*` is the set
of the sets `A ⊆ ℝ*` that are Suslin and co-Suslin in `L(ℝ*, Hom*)`.

The proof is the paper's. The failure of an axiom of `AD⁺` for a set of reals is a statement about `(HC*, ∈, B)`, so by
the reflection of Lemma 7.4 it occurs for a set `B` in `Hom*` (`adPlus_of_reflectsGood`). The sets in `Hom*` are
Suslin and co-Suslin in `L(ℝ*, Hom*)` by Theorem 5.3 and Lemma 7.3 (`scs_of_mem_Homstar`), and conversely by the
homogeneity and the universality of the collapse (`mem_Homstar_of_scs`).

Departure from the paper: for Ordinal Determinacy and `∞`-Borel codes the contradiction is drawn in `L(ℝ*, Hom*)`
and not in `V[G ↾ α]`. The argument of footnote 11 uses the axiom of determinacy, which holds in the derived model
at that point of the proof, and fails in the models `V[G ↾ α]` of the axiom of choice. -/
theorem theorem7_1 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ADPlus (DerivedM G) ∧ ∀ A : G.Ext, A ∈ Homstar G ↔
      ∃ B : DerivedM G, (B : G.Ext) = A ∧ B ⊆ Rl (DerivedM G) ∧ SCS B := by
  refine ⟨adPlus_derivedM hl G, fun A => ⟨fun hA => ?_, ?_⟩⟩
  · have hA' : ((⟨A, (inL_right _ _).mem hA⟩ : DerivedM G) : G.Ext) ∈ Homstar G := hA
    exact ⟨_, rfl, subset_Rl_of_mem_Homstar hl hA', scs_of_mem_Homstar hl hA'⟩
  · rintro ⟨B, rfl, hB, h⟩
    exact mem_Homstar_of_scs hl hB h

end DerivedModel
