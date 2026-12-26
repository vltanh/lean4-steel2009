module

public import DerivedModel.Section6.SharpHom
public import DerivedModel.Section8.Remark8_4SBound
public import DerivedModel.Section8.Remark8_4SFormula
public import DerivedModel.Section8.Remark8_4SSeal
public import DerivedModel.Section8.Remark8_4SUltrapower
public import DerivedModel.Section9.Theorem9_1Conditions
public import DerivedModel.Section9.Theorem9_3Collapse

/-!
# Levels over the sets below one set, in the model with Woodin cardinals and in the derived model

Let `V` be a countable model of `AD⁺` and `V = L(P(ℝ))` in which all sets of reals are Suslin, and
let `N` be the model of a `HomModel` for `V`. Let the trees `S` and `T` of `N` give the sets `A` and
`C` of reals of `V`, where `p[S]` is strictly below `p[T]` in the Wadge order of `N`.

* `HomModel.level_star_iff_of`: some level over the sets strictly below `p[T]` satisfies a formula
  at `p[S]` in `N` if and only if some level over the sets strictly below `C` satisfies it at `A` in
  `V`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 26 and 31.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- Some level over the sets strictly below `C` satisfies `χ` at the set that the real `r` reduces
to `C`. The arguments are `C` and `r`. -/
def LevelRd (χ : L.BoundedFormula Empty 2) (A : ZModel.{u}) (c : Fin 2 → A) : Prop :=
  ∃ ζ, IsOrd ζ ∧ RIn (Lv (segW (c 0)) ζ) χ ![rd (c 0) (c 1), segW (c 0)]

/-- One formula defines `LevelRd χ` in all models. -/
theorem up_levelRd (χ : L.BoundedFormula Empty 2) : UP.{u} (LevelRd χ) := by
  unfold LevelRd; prove_up

/-- The property `LevelRd` is absolute between `L(C, ℝ)` and the model. -/
theorem relP_levelRd_iff {V : Type u} [L.Structure V] [IsZF V] (χ : L.BoundedFormula Empty 2)
    {C r : V} (hr : r ∈ Rl V) :
    relP (InL (opair C (Rl V))) (LevelRd χ) ![C, r] ↔ LevelRd χ ⟨V⟩ ![C, r] := by
  let r' : classSub (InL (opair C (Rl V))) := ⟨r, (inL_right C (Rl V)).mem hr⟩
  let c : Fin 2 → classSub (InL (opair C (Rl V))) := ![InL.set C, r']
  have h1 : (![C, r] : Fin 2 → V) = fun i => (c i : V) := by funext i; fin_cases i <;> rfl
  have h2 : ((rd (InL.set C) r' : classSub (InL (opair C (Rl V)))) : V) = rd C r :=
    EndEmb.map_rd (InL.emb (opair C (Rl V))) (InL.coe_Rl C) (InL.set C) r'
  have h3 := exists_level_iff_inL χ (rd (InL.set C) r')
  rw [h2] at h3
  rw [h1, relP_coe, ← h1]
  exact h3

/-- Satisfaction over `HC` at one real, for elements of the model and for elements of `HC`. -/
theorem hcSatR_vec_iff {W : Type u} [L.Structure W] [IsZF W] {k : ℕ} {E : Fin k → W}
    {φ : (LP k).BoundedFormula Empty 1} {x : W} (hx : x ∈ Rl W) :
    HCSatR E φ ![x] ↔ HCSat E φ ![⟨x, isHC_of_real hx⟩] :=
  (hcSatR_real_iff hx).trans
    (iff_of_eq (congrArg (HCSat E φ) (funext fun i => by fin_cases i; rfl)))

namespace HomModel

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V]

/-- **Levels over the sets below one set.** Let the trees `S` and `T` of `N` give the sets `A` and
`C` of reals of `V`, and let `p[S]` be strictly below `p[T]` in the Wadge order of `N`. Then `A` is
strictly below `C`. Some level over the sets strictly below `p[T]` satisfies the formula `χ` at
`p[S]` in `N` if and only if some level over the sets strictly below `C` satisfies `χ` at `A` in
`V`.

Since all sets of reals of `V` are Suslin, some set of reals is not ordinal definable from `C` and a
real. It is not in `L(C, ℝ)`, so `C^#` exists. Let `j` be the embedding of `N` into the ultrapower
of Lemma 7.6. The ultrapower has the reals of `V`, and it contains the set `C = j(p[T])` and the set
`C^#`. By `exists_formula_isSharp` it satisfies that `C^#` is the sharp of `C`.

Let `r` be a real of `N` that reduces `p[S]` to `p[T]`. By elementarity, `LevelRd χ` holds in `N` at
`p[T]` and `r` if and only if it holds in the ultrapower at `C` and `j(r)`. In the ultrapower and in
`V` this property is absolute to `L(C, ℝ)` (`relP_levelRd_iff`), where it is expressed by one
formula over `(HC, ∈, C, C^#)` (`exists_formula_inL_of_sharp`). The ultrapower and `V` satisfy the
same formulas over this structure.

Steel and Trang use the elementarity of `j` at this point (after Lemma 26). The ultrapower can be
ill-founded, and a level with the property that exists in the ultrapower need not belong to its
well-founded part. For this reason the truth in the levels is expressed by the sharp. -/
theorem level_star_iff_of (M : HomModel V) (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {Y Z S T : M.N} {A C : V} (hA : M.Star Y S A)
    (hC : M.Star Z T C) (hAC : proj S Y ∈ segW (proj T Z)) (χ : L.BoundedFormula Empty 2) :
    A ∈ segW C ∧ ((∃ ζ, IsOrd ζ ∧ RIn (Lv (segW (proj T Z)) ζ) χ ![proj S Y, segW (proj T Z)]) ↔
      ∃ ζ, IsOrd ζ ∧ RIn (Lv (segW C) ζ) χ ![A, segW C]) := by
  obtain ⟨U⟩ := M.exists_ultComp hL (γ := ∅) isOrd_empty
  have hsA := U.star hA
  have hsC := U.star hC
  obtain ⟨hC₀, hCR⟩ := U.subset hsC
  -- the sharp of `C`, in `V` and in the ultrapower
  obtain ⟨E, hE, hE'⟩ := AD.exists_not_isODR hV.ad hS C
  obtain ⟨B, hB⟩ := exists_isSharp hV.ad hV.dc hCR hE fun h => hE' (isODR_of_inL hCR h)
  obtain ⟨D, -, hD⟩ := U.hom hB.1
  have hdc : DCon (Rl U.G.Ult) :=
    (up_j_iff (P := fun A (_ : Fin 0 → A) => DCon (Rl A)) (by prove_up) U.G ![]).2
      (dcon_of_choice _)
  have hB' : IsSharp (U.G.j (proj T Z)) D := by
    obtain ⟨φ, hφ⟩ := exists_formula_isSharp.{u}
    refine (hφ ⟨U.G.Ult⟩ _ _ hdc hC₀ (U.subset hD).1).1 (hcSatR_zero (x := ![]).1 ?_)
    exact (U.hcSatR_iff φ (x := ![]) hsC hD fun i => i.elim0).2
      (hcSatR_zero.2 ((hφ ⟨V⟩ C B hV.dc hCR hB.1).2 hB))
  -- the real that reduces `p[S]` to `p[T]`
  obtain ⟨r, hr, -, hrA⟩ := (mem_segW.1 hAC).1.exists_rd
  have hjr : U.G.j r ∈ Rl U.G.Ult :=
    (up_j_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) U.G ![r]).2 hr
  obtain ⟨x, hx⟩ := U.exists_real hjr
  have hxR := (U.mem_Rl hx).2
  have hjA : U.G.j (proj S Y) = rd (U.G.j (proj T Z)) (U.G.j r) :=
    (up_j_iff (P := fun _ c => c 0 = rd (c 1) (c 2)) (by prove_up) U.G
      ![proj S Y, proj T Z, r]).2 hrA
  have hxA : A = rd C x := U.eq_right (hjA ▸ hsA) (U.rd hsC hx)
  constructor
  · exact (U.mem_segW_iff hsA hsC).1
      ((up_j_iff (P := fun _ c => c 0 ∈ segW (c 1)) (by prove_up) U.G ![proj S Y, proj T Z]).2 hAC)
  obtain ⟨ψ, hψ⟩ := exists_formula_inL_of_sharp (up_levelRd.{u} χ)
  have h1 : LevelRd χ ⟨M.N⟩ ![proj T Z, r] ↔ LevelRd χ ⟨U.G.Ult⟩ ![U.G.j (proj T Z), U.G.j r] := by
    refine (up_j_iff (up_levelRd χ) U.G ![proj T Z, r]).symm.trans (iff_of_eq (congrArg _ ?_))
    funext i; fin_cases i <;> rfl
  have h2 := hψ ⟨U.G.Ult⟩ _ D _ (isHC_of_real hjr) hdc hC₀ hB' hjr
  have h3 := hψ ⟨V⟩ C B x (isHC_of_real hxR) hV.dc hCR hB hxR
  have h4 := U.hcSatR_iff ψ (d := ![U.G.j r]) (x := ![x]) hsC hD fun i => by fin_cases i; exact hx
  have h5 : LevelRd χ ⟨M.N⟩ ![proj T Z, r] ↔ LevelRd χ ⟨V⟩ ![C, x] := by
    rw [h1, ← relP_levelRd_iff χ hjr, ← relP_levelRd_iff χ hxR]
    exact h2.symm.trans ((hcSatR_vec_iff hjr).symm.trans (h4.trans ((hcSatR_vec_iff hxR).trans h3)))
  rw [hrA, hxA]
  exact h5

end HomModel

end DerivedModel
