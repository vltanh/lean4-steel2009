module

public import DerivedModel.Section7.Lemma7_4Claim4
public import DerivedModel.Section8.Remark8_4SDefs

/-!
# Sealing of `Hom_{<l}` from a least level

Let `N` be a countable model of ZFC, let `l` be a limit of Woodin cardinals, and let `δ < l` be a
Woodin cardinal. If `LeastFor` holds for `Hom_{<l}` in `N` and in the extension `N[J]` by the
countable tower at `δ`, then the embedding by this tower sends `Hom_{<l}` to `Hom_{<l}` of `N[J]`.
The argument is that of Claim 4 in the proof of Lemma 7.4 (`claim7_4_4`), with a level
`L_ζ(Hom_{<l})` that satisfies a formula in place of a canonical witness.

* `towJ_homLt_eq_of_leastFor`: the theorem.

## References

* J. R. Steel, *The derived model theorem*, Claim 4 in the proof of Lemma 7.4.
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 31.

Departure from the proof of Lemma 31: Steel and Trang factor the embedding of `N` in a model with
the reals of `V` as `k ∘ j`, where `j` is the embedding by the tower, and they derive the equality
from the inclusion of `P(ℝ)` of `V` in the image under `k` of `Hom_{<l}` of `N[J]`. They consider
the case that `P(ℝ)` of `V` is the image of `Hom_{<l}` of `N` under `k ∘ j`, and they give no
argument for the inclusion. In this case it is equivalent to the equality: if `Hom_{<l}` of `N[J]` is
the set of the sets below some `C ∈ j(Hom_{<l})`, then its image under `k` is the set of the sets
below `k(C)`, and `k(C)` is in `P(ℝ)` of `V`. Here the least level with the property is compared in `N`
and in `N[J]`, as Claim 4 compares the canonical witnesses.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- One formula defines, in all models, that some level over the sets strictly below some `C ∈ X`
satisfies `φ`. -/
theorem up_exists_segW (φ : L.BoundedFormula Empty 2) : UP.{u} fun _ (c : Fin 2 → _) =>
    ∃ C, C ∈ c 1 ∧ c 0 ∈ segW C ∧ ∃ ζ, IsOrd ζ ∧ RIn (Lv (segW C) ζ) φ ![c 0, segW C] := by
  prove_up

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l δ : N}

/-- **Sealing.** Let `δ < l` be a Woodin cardinal, and let `j : N → M ⊆ N[J]` be the embedding by
the countable tower at `δ`. If `LeastFor` holds for `Hom_{<l}` and a set `p[T]` in `N` and in
`N[J]`, then `j(Hom_{<l})` is `Hom_{<l}` of `N[J]`.

By Corollary 5.6(2) `Hom_{<l}` of `N[J]` is an initial segment of `j(Hom_{<l})`. If it were a proper
one, it would be the set of the sets below some `C ∈ j(Hom_{<l})` (`exists_segW_eq_of_towJ_ne`).
Some level over it satisfies `φ`, and this holds in `M` as well, because `M` and `N[J]` have the
same reals and the same ordinals. This contradicts `LeastFor` in `N` and the elementarity of `j`. -/
theorem towJ_homLt_eq_of_leastFor (hl : IsLimWoodin l) (hδ : IsWoodin δ) (hδl : δ ∈ l) (hδ' : IsLim δ)
    (J : Generic (towerQ δ hδ')) {π : (J.uf (.countable hδ')).Ult → J.Ext} (hπ : J.IsCollapse (.countable hδ') π)
    {φ : L.BoundedFormula Empty 2} {Y T : N} (hT : IsAbsCompl l omega Y T)
    (h : LeastFor φ (HomLt l omega) (proj T Y))
    (h' : LeastFor φ (HomLt (J.chkEmb l) omega) (proj (J.chkEmb T) (J.chkEmb Y))) :
    towJ J π (HomLt l omega) = HomLt (J.chkEmb l) omega := by
  by_contra hne
  let G := J.uf (.countable hδ')
  let ι : EndEmb G.Ult J.Ext := hπ.emb
  obtain ⟨C, hC, hseg⟩ := exists_segW_eq_of_towJ_ne hl hδ hδl hπ hne
  change ι (segW C) = _ at hseg
  have hA : proj (J.chkEmb T) (J.chkEmb Y) = ι (G.j (proj T Y)) :=
    Continues.eq_towJ hδ hδl hπ ⟨Y, T, hT, rfl, rfl⟩
  obtain ⟨hmem, ⟨ζ, hζ, hφ⟩, -⟩ := h'
  rw [hA, ← hseg] at hmem hφ
  obtain ⟨ζ, rfl⟩ := hπ.exists_eq_of_isOrd ζ hζ
  change RIn (Lv (ι (segW C)) (ι ζ)) φ _ at hφ
  rw [← ι.map_Lv] at hφ
  have hφ' : RIn (Lv (segW C) ζ) φ ![G.j (proj T Y), segW C] := (ι.rIn_iff φ _).1 (by
    convert hφ using 1; funext i; fin_cases i <;> rfl)
  obtain ⟨C, hC, hA, ζ, hζ, hφ⟩ := (up_j_iff (up_exists_segW φ) G ![proj T Y, HomLt l omega]).1
    ⟨C, hC, ι.mem_iff.1 hmem, ζ, ι.isOrd_iff.1 hζ, hφ'⟩
  exact h.2.2 C hC hA ζ hζ hφ

end DerivedModel
