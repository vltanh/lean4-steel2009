module

public import DerivedModel.Section9.Defs
public import DerivedModel.Section8.Remark8_4SPrikry
public import SetModel.HODWoodin.DegreeModels

/-!
# An ultrafilter on the sequences of degrees

Let `D` be a set with an ultrafilter `U_s` for each finite sequence `s` of elements of `D`. A set `C` of
`ω`-sequences is large if there is a function `Φ` with `Φ(s) ∈ U_s` such that each sequence `x` with
`x(k) ∈ Φ(x ↾ k)` for all `k` belongs to `C`. These sets form a filter.

* `trf D U`: this filter.
* `trf_dich`: under `AD_ℝ`, for the degrees relative to `Y` and the cone measure, every set of sequences is large or
  has a large complement.
* `isUltOn_trf`, `ctblCompl_trf`: so the filter is an ultrafilter, and it is closed under countable intersections,
  like every ultrafilter in a model of AD.
* `mem_trf_iff_section`: a set `C` is large if and only if for almost all `d` the set of the sequences `x` with
  `d ⌢ x ∈ C` is large.

The proof of `trf_dich` is by the game in which the players choose reals `x_0, x_1, …` and the `n`-th degree is the
degree of the join of `x_0, …, x_{2n+1}`. A strategy of the first player gives the cones above its answers to the
reals in the given degrees, which are countably many. For a strategy `τ` of the second player, the degrees
of the reals `y ⊕ τ(y)` contain a cone, because every cone contains such a degree.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {C D U Y : V}

/-- The set of the large sets of `ω`-sequences for the ultrafilters `U(s)`. -/
noncomputable def trf (D U : V) : V := sep (power (funcs omega D)) fun C =>
  ∃ Φ, IsFunc Φ (FinSeq D) (power D) ∧ (∀ s, s ∈ FinSeq D → app Φ s ∈ app U s) ∧
    ∀ x, IsFunc x omega D → (∀ k, k ∈ (omega : V) → app x k ∈ app Φ (rst x k)) → x ∈ C

@[defn] protected theorem DT.trf {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => trf (f c) (g c) := by unfold DerivedModel.trf; prove_def

/-- The cone measure on the degrees relative to `Y`, for each finite sequence of degrees. -/
noncomputable def cnU (Y : V) : V := lam (FinSeq (𝔻 Y)) fun _ => μD Y

@[defn] protected theorem DT.cnU {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cnU (f c) := by
  unfold DerivedModel.cnU; prove_def

theorem isNodeUlt_cnU (h : AD V) (Y : V) : IsNodeUlt (𝔻 Y) (cnU Y) := fun s hs => by
  rw [cnU, app_lam (F := fun _ => μD Y) hs]; exact h.isUltOn_μD Y

/-- **The Ramsey property for the degrees.** Under `AD_ℝ` every set of `ω`-sequences of degrees is large or has a
large complement. -/
theorem trf_dich (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hC : C ⊆ funcs omega (𝔻 Y)) :
    C ∈ trf (𝔻 Y) (cnU Y) ∨ funcs omega (𝔻 Y) \ C ∈ trf (𝔻 Y) (cnU Y) := by
  sorry

/-- Under `AD_ℝ` the large sets of `ω`-sequences of degrees form an ultrafilter. -/
theorem isUltOn_trf (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (Y : V) :
    IsUltOn (funcs omega (𝔻 Y)) (trf (𝔻 Y) (cnU Y)) := by
  sorry

/-- The ultrafilter is closed under countable intersections. -/
theorem ctblCompl_trf (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (Y : V) :
    CtblCompl (funcs omega (𝔻 Y)) (trf (𝔻 Y) (cnU Y)) :=
  h.ctblCompl (isUltOn_trf h hdc hR Y)

/-- The sequence without its first term. -/
noncomputable def shf (x : V) : V := lam omega fun k => app x (succ k)

@[defn] protected theorem DT.shf {f : (Fin n → V) → V} (hf : DT f) : DT fun c => shf (f c) := by
  unfold DerivedModel.shf; prove_def

/-- **The first term of a sequence.** A set `C` of sequences of degrees is large if and only if for almost all
degrees `d` the set of the sequences `x` with `d ⌢ x ∈ C` is large. -/
theorem mem_trf_iff_section (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hC : C ⊆ funcs omega (𝔻 Y)) :
    C ∈ trf (𝔻 Y) (cnU Y) ↔ sep (𝔻 Y) (fun d => sep (funcs omega (𝔻 Y)) (fun x =>
      ∃ z, z ∈ C ∧ app z ∅ = d ∧ shf z = x) ∈ trf (𝔻 Y) (cnU Y)) ∈ μD Y := by
  sorry

end DerivedModel
