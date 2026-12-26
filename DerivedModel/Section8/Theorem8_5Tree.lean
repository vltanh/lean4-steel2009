module

public import DerivedModel.Section8.Theorem8_5Compatibility
public import DerivedModel.Section8.Theorem8_5Norms
public import DerivedModel.Section8.Theorem8_5Towers
public import DerivedModel.Section8.Theorem8_5Ultrafilter

/-!
# Homogeneous trees for Suslin and co-Suslin sets

The direction from right to left of Theorem 8.5 of J. R. Steel, *The derived model theorem*, by the argument of
D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is homogeneous*, Theorem 1.1.

* `GmHyp.isHomogFor`: the tree of the Moschovakis scale on `A*` is homogeneous.
* `IsHomogFor.exists_pre`: the preimage of the projection of a homogeneous tree under a Lipschitz function is
  the projection of a homogeneous tree.
* `dnS A`: the set `{x : evn x ∈ A or odd x is not constantly 0}`. The set `A` reduces to it, and every finite
  code has an extension in `(dnS A)*`.
* `exists_isHomogFor_of_scs`: a Suslin and co-Suslin set is the projection of a homogeneous tree.

Departure from the source: the authors' preprint of December 2, 2002 treats `A*` for every nonempty `A` and
says on p. 4 that `∅` is not in the measure `μ_ρ`. This fails if no element of `A*` extends `ρ`, because then
the second player wins by copying. The set `dnS A` in place of `A` excludes this case.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {A φ Θ l S κ T g θ μ : V}

/-! ### The tree of the scale -/

theorem isTr_thT : IsTr omega l (thT A Θ l) := by
  sorry

theorem GmHyp.proj_thT (H : GmHyp A φ Θ l S κ) : proj (thT A Θ l) l = stA A := by
  sorry

/-- **The tree of the Moschovakis scale is homogeneous.** -/
theorem GmHyp.isHomogFor (H : GmHyp A φ Θ l S κ) :
    IsHomogFor omega omega l (thT A Θ l) (gmS A Θ l S κ) := by
  sorry

/-! ### The reduction -/

theorem IsHomogFor.exists_pre (hμ : IsHomogFor omega omega κ T μ) (hg : IsLip g) :
    ∃ T' μ', IsHomogFor omega omega κ T' μ' ∧ proj T' κ = pre (Rl V) g (proj T κ) := by
  sorry

/-- The reals `x` such that `evn x ∈ A` or `odd x` is not constantly `0`. -/
noncomputable def dnS (A : V) : V := sep (Rl V) fun x => evn x ∈ A ∨ odd x ≠ cstR ∅

@[defn] protected theorem DT.dnS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dnS (f c) := by
  unfold DerivedModel.dnS; prove_def

theorem scs_dnS (hA : SCS A) : SCS (dnS A) := by
  sorry

theorem exists_mem_stA_dnS (A : V) : ∀ z k, z ∈ Rl V → k ∈ (omega : V) →
    ∃ σ, σ ∈ stA (dnS A) ∧ rst σ k = rst z k := by
  sorry

/-- The set `A` reduces to `(dnS A)*`: a real `y` is sent to the code of the constant function with the value
`⟨y, 0⟩`. -/
theorem exists_isLip_stA_dnS (hA : A ⊆ Rl V) : ∃ g, IsLip g ∧ pre (Rl V) g (stA (dnS A)) = A := by
  sorry

/-- **Theorem 8.5, from right to left** (Martin). Under `AD` and dependent choice for the reals, a Suslin and
co-Suslin set of reals is the projection of a homogeneous tree on `ω × κ` for some `κ < Θ`. -/
theorem exists_isHomogFor_of_scs (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hA : SCS A) :
    ∃ κ T μ, κ ∈ θ ∧ IsHomogFor omega omega κ T μ ∧ A = proj T κ := by
  obtain ⟨φ, Θ, l, S, κ, hl, H⟩ := exists_gmHyp h hdc hθ (scs_dnS hA) (exists_mem_stA_dnS A)
  obtain ⟨g, hg, h1⟩ := exists_isLip_stA_dnS hA.subset
  obtain ⟨T, μ, hμ, h2⟩ := H.isHomogFor.exists_pre hg
  exact ⟨l, T, μ, hl, hμ, by rw [h2, H.proj_thT, h1]⟩

end DerivedModel
