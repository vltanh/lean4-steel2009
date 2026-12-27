module

public import DerivedModel.Section8.Remark8_4SBound
public import DerivedModel.Section8.Remark8_4SLevelStar
public import DerivedModel.Section8.Remark8_4SUltrapower

/-!
# The least level over `Hom_{<l}` in a counterexample

Let `V` be a countable model of `AD⁺` and `V = L(P(ℝ))` in which all sets of reals are Suslin, and
let `N` be the model of a `HomModel` for `V`.

* `HomModel.exists_star_of_mem_homLt`: each set in `Hom_{<l}` of `N` gives a set of reals of `V`.
* `HomModel.not_level_segW`: if reflection fails in `V` for the set given by `T`, then no level over
  the sets below some `C ∈ Hom_{<l}` satisfies the formula at `p[T]`. The levels over the sets below
  one set satisfy the same formulas in `N` and in `V` (`HomModel.level_star_iff_of`), and in `V`
  there is such a level below `Θ` (`exists_level_lt_theta`).
* `HomModel.leastFor_of_rflCtr`: if `V` is a counterexample, then `LeastFor` holds in `N` for
  `Hom_{<l}`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 26 and 31.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The existence of a level with a given property, as a relation in all models. -/
theorem up_level (φ : L.BoundedFormula Empty 2) : UP.{u} fun _ (c : Fin 2 → _) =>
    ∃ ζ, IsOrd ζ ∧ RIn (Lv (c 1) ζ) φ ![c 0, c 1] := by
  prove_up

namespace HomModel

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V]

/-- A set in `Hom_{<l}` is given by a tree, and the tree gives a set of reals of `V`. -/
theorem exists_star_of_mem_homLt (M : HomModel V) (hL : ∀ x : V, InL (power (Rl V)) x) {C : M.N}
    (hC : C ∈ HomLt M.l omega) : ∃ Z S C', C = proj S Z ∧ M.Star Z S C' := by
  rw [homLt_eq_uBk M.lim, mem_UBk] at hC
  obtain ⟨Z, S, hS, rfl⟩ := hC
  have h1 : IsBStar M.H (projM S omega Z) (projM (M.H.chkEmb S) omega (M.H.chkEmb Z) ∩ Rstar M.H) := ⟨Z, S, hS, rfl, rfl⟩
  have h2 := M.f.mem_iff.2 (h1.mem_Homstar M.lim)
  rw [M.homstar_eq hL] at h2
  obtain ⟨C', -, h3⟩ := M.G.chkEmb.mem_map.1 h2
  exact ⟨Z, S, C', rfl, hS, h3⟩

/-- **No level over the sets below one set.** If reflection fails in `V` for `φ` and the set `A`
given by `T`, then for no `C ∈ Hom_{<l}` above `p[T]` does a level over the sets below `C` satisfy
`φ` at `p[T]`. -/
theorem not_level_segW (M : HomModel V) (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {φ : L.BoundedFormula Empty 2} {A θ : V} (hθ : IsTheta θ) (hn : ¬ Rfl8 θ A φ)
    {Y T : M.N} (hA : M.Star Y T A) {C : M.N} (hC : C ∈ HomLt M.l omega) (hTC : proj T Y ∈ segW C) {ζ : M.N}
    (hζ : IsOrd ζ) : ¬ RIn (Lv (segW C) ζ) φ ![proj T Y, segW C] := fun h => by
  obtain ⟨Z, S, C', rfl, hC'⟩ := M.exists_star_of_mem_homLt hL hC
  obtain ⟨h1, h2⟩ := M.level_star_iff_of hV hL hS hA hC' hTC φ
  have hCR : C' ⊆ Rl V := (star_iff.1 hC').2
  obtain ⟨α, hα, h3⟩ := exists_level_lt_theta hθ hCR h1 (h2.1 ⟨ζ, hζ, h⟩)
  refine hn ⟨α, segW C', hα, fun B hB => mem_power.2 (mem_segW.1 hB).1.subset, fun h4 => ?_, fun B D hD hB hBD => ?_, h1, h3⟩
  · exact (mem_segW.1 (h4 ▸ mem_power.2 hCR : C' ∈ segW C')).2 (.refl hCR)
  · obtain ⟨h5, h6⟩ := mem_segW.1 hD
    exact mem_segW.2 ⟨hBD.trans h5, fun h7 => h6 (h7.trans hBD)⟩

/-- **A counterexample in `N`.** Let `V` be a counterexample to reflection for `φ` and the set `A`,
and let the tree `T` of `N` give `A`. Then `LeastFor` holds in `N` for `Hom_{<l}` and `p[T]`.

By `not_level_segW` no level over the sets below a set in `Hom_{<l}` satisfies `φ`. Let `γ` be an
ordinal such that `L_γ(P(ℝ))` satisfies `φ` in `V`, and let `j` be the embedding of Lemma 7.6 with
this level in the well-founded part of the ultrapower (`HomModel.exists_ultComp`). The set `P(ℝ)` of
`V` is an initial segment of `j(Hom_{<l})`. If it were a proper one, then it would be the set of the
sets below some `C ∈ j(Hom_{<l})`, and by elementarity there would be such a level in `N`. So it is
`j(Hom_{<l})`, and the ultrapower satisfies that some level over this set satisfies `φ`. -/
theorem leastFor_of_rflCtr (M : HomModel V) (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ) {A θ : V} (hθ : IsTheta θ)
    (h : φ.Realize Empty.elim ![A, power (Rl V)]) (hn : ¬ Rfl8 θ A φ) {Y T : M.N} (hA : M.Star Y T A) :
    LeastFor φ (HomLt M.l omega) (proj T Y) := by
  have hno := fun {C} hC hTC {ζ} hζ => M.not_level_segW hV hL hS (φ := φ) hθ hn hA (C := C) hC hTC (ζ := ζ) hζ
  have hT : proj T Y ∈ HomLt M.l omega := by
    rw [homLt_eq_uBk M.lim, mem_UBk]; exact ⟨Y, T, hA.1, rfl⟩
  refine ⟨hT, ?_, fun C hC hTC ζ hζ => hno hC hTC hζ⟩
  -- a level `L_γ(P(ℝ))` in which the formula holds
  obtain ⟨t, ht⟩ := hφ.exists_rIn _ h
  obtain ⟨γ, hγ, h1⟩ := InL.exists_level_of_fin ![A, power (Rl V), t] fun i => hL _
  have h2 : RIn (Lv (power (Rl V)) γ) φ ![A, power (Rl V)] :=
    ht _ (isTrans_Lv _ _) (fun i => by fin_cases i <;> [exact h1 0; exact h1 1]) (h1 2)
  obtain ⟨U⟩ := M.exists_ultComp hL hγ
  have hTA := U.star hA
  rcases U.eq_or_segW with hQ | ⟨C, hC, hQ⟩
  · exact (up_j_iff (up_level φ) U.G ![proj T Y, HomLt M.l omega]).1 (U.level φ hQ hTA h2)
  · obtain ⟨C, hC, hTC, ζ, hζ, h3⟩ := (up_j_iff (up_exists_segW φ) U.G ![proj T Y, HomLt M.l omega]).1
      ⟨C, hC, (hQ _).2 ⟨A, hTA⟩, U.level φ hQ hTA h2⟩
    exact (hno hC hTC hζ h3).elim

end HomModel

end DerivedModel
