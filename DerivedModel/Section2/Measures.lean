module

public import DerivedModel.Section2.Ultrapowers

/-!
# Measures and towers

Facts about measures on `Z^{<ω}`, the embeddings between their ultrapowers and towers of measures that
are stated in the text of Section 2 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {Z μ ν ρ α β γ : V}

/-- A measure `μ ∈ meas(Z)` has exactly one dimension: `μ(Z^n) = 1` for exactly one `n < ω`. (`text:dimension`) -/
theorem existsUnique_isDim (h : μ ∈ meas₁ Z) : ∃! n, IsDim Z μ n := by
  sorry

/-- The map `π_{ν,μ}` is well defined on the ordinals: `[f]_ν = [g]_ν` implies `[f*]_μ = [g*]_μ`. (`text:pi-unique`) -/
theorem PiMap.unique (hμ : μ ∈ meas₁ Z) (hν : ν ∈ meas₁ Z) (hp : Projects Z μ ν)
    (h : PiMap Z ν μ α β) (h' : PiMap Z ν μ α γ) : β = γ := by
  sorry

/-- The maps `π_{ν,μ}` commute with one another. (`text:pi-commute`) -/
theorem PiMap.comp (hμ : μ ∈ meas₁ Z) (hν : ν ∈ meas₁ Z) (hρ : ρ ∈ meas₁ Z) (h1 : Projects Z μ ν)
    (h2 : Projects Z ν ρ) (h : PiMap Z ρ ν α β) (h' : PiMap Z ν μ β γ) : PiMap Z ρ μ α γ := by
  sorry

/-- If `μ` projects to `ν`, then `π([f]_ν) = [f*]_μ`, `f*(u) = f(u ↾ m)`, defines an elementary
embedding of `Ult(V, ν)` in `Ult(V, μ)`. (`text:pi-embedding`) -/
theorem exists_piEmb (hμ : μ ∈ meas₁ Z) (hν : ν ∈ meas₁ Z) (hp : Projects Z μ ν) {m : V}
    (hm : IsDim Z ν m) : ∃ F : MUlt (FinSeq Z) ν ↪ₑ[L] MUlt (FinSeq Z) μ,
      ∀ f g : Fnc (FinSeq Z), g.1 = pull Z m f.1 → F (.mk ν f) = .mk μ g := by
  sorry

/-- In a tower the measure `μ_0` is principal, and `Ult(V, μ_0) = V`: the constant functions
represent all elements. (`text:ult-zero`) -/
theorem exists_equiv_ult_zero (h : μ ∈ meas₁ Z) (h0 : IsDim Z μ ∅) :
    ∃ F : V ≃[L] MUlt (FinSeq Z) μ, ∀ (x : V) (f : Fnc (FinSeq Z)),
      f.1 = lam (FinSeq Z) (fun _ => x) → F x = .mk μ f := by
  sorry

/-- **A tower of measures is countably complete if and only if its ultrapower is well-founded** (`text:complete-iff-wf`). -/
theorem ctblComplete_iff_towerWF (h : IsTower Z omega μ) : CtblComplete μ ↔ TowerWF Z μ := by
  sorry

end DerivedModel
