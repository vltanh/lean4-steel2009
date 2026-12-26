module

public import DerivedModel.Section5.Corollary5_6
public import DerivedModel.Section5.TreeProduction
public import DerivedModel.Section7.Lemma7_4Star
public import DerivedModel.Section8.Remark8_4SDefs
public import DerivedModel.Section8.Remark8_4SLevels

/-!
# Sealing of `Hom_{<l}`, and the sets of reals in `L(Hom_{<l})`

Let `N` be a countable model of ZFC and let `l` be a limit of limits of Woodin cardinals. The theorems of this file are
about `N` only.

* `towJ_homLt_eq_of_leastFor`: sealing. Let `δ < l` be a Woodin cardinal, and let `j` be the embedding by the countable
  tower at `δ`. If `LeastFor` holds for `Hom_{<l}` in `N` and in `N[J]`, then `j(Hom_{<l})` is `Hom_{<l}` of `N[J]`.
* `SealedLt l`: this equality holds in all small extensions of `N` for all Woodin cardinals below `l`.
* `SealedLt.relP_iff`: then `L(Hom_{<l})` satisfies the same formulas in `N` and in a small extension.
* `SealedLt.mem_homLt_of_inL`: so every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 31 and 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l δ : N}

/-- **Sealing.** Let `δ < l` be a Woodin cardinal, and let `j : N → M ⊆ N[J]` be the embedding by the countable tower
at `δ`. If `LeastFor` holds for `Hom_{<l}` and a set `p[T]` in `N` and in `N[J]`, then `j(Hom_{<l})` is `Hom_{<l}` of
`N[J]`.

By Corollary 5.6(2) `Hom_{<l}` of `N[J]` is an initial segment of `j(Hom_{<l})`. If it were a proper one, it would be the
set of the sets below some `C ∈ j(Hom_{<l})`. Some level over it satisfies `φ`, and this holds in `M` as well, because
`M` and `N[J]` have the same reals and the same ordinals. This contradicts `LeastFor` in `N` and the elementarity of
`j`. -/
theorem towJ_homLt_eq_of_leastFor (hl : IsLimWoodin l) (hδ : IsWoodin δ) (hδl : δ ∈ l) (hδ' : IsLim δ)
    (J : Generic (towerQ δ hδ')) {π : (J.uf (.countable hδ')).Ult → J.Ext} (hπ : J.IsCollapse (.countable hδ') π)
    {φ : L.BoundedFormula Empty 2} {Y T : N} (hT : IsAbsCompl l omega Y T)
    (h : LeastFor φ (HomLt l omega) (proj T Y))
    (h' : LeastFor φ (HomLt (J.chkEmb l) omega) (proj (J.chkEmb T) (J.chkEmb Y))) :
    towJ J π (HomLt l omega) = HomLt (J.chkEmb l) omega := by
  sorry

/-- In all extensions of `N` by forcing notions in `V_l`, the embedding by the countable tower at a Woodin cardinal
below `l` sends `Hom_{<l}` to `Hom_{<l}` of the extension by the tower. -/
def SealedLt (l : N) : Prop :=
  ∀ ℙ : ForcingNotion N, ℙ.P ∈ Vs l → ∀ (G : Generic ℙ) (δ : G.Ext) (hδ : IsLim δ), IsWoodin δ → δ ∈ G.chkEmb l →
    ∀ (J : Generic (towerQ δ hδ)) (π : (J.uf (.countable hδ)).Ult → J.Ext), J.IsCollapse (.countable hδ) π →
      towJ J π (HomLt (G.chkEmb l) omega) = HomLt (J.chkEmb (G.chkEmb l)) omega

/-- **Generic absoluteness of `L(Hom_{<l})`** (Steel, Trang, (16.1)). Let `l` be a limit of limits of Woodin cardinals,
and let `Hom_{<l}` be sealed. Then a property of `Hom_{<l}`, the projection of an `l`-absolutely complemented tree and a
real holds in `L(Hom_{<l})` of `N` if and only if it holds there for the extension by a forcing notion in `V_l`.

The proof takes a limit `κ < l` of Woodin cardinals above the forcing notion and a Woodin cardinal between `κ` and `l`.
The direct limit of the ultrapowers by the towers at the Woodin cardinals below `κ` embeds in the ultrapower by the
tower above `κ`, so it is well-founded, and it sends `Hom_{<l}` to `Hom_{<l}` of the symmetric extension at `κ`. This
symmetric extension is the same for `N` and for its extension. -/
theorem SealedLt.relP_iff (hl : IsLimLimWoodin l) (hs : SealedLt l) {Φ : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop}
    (hΦ : UP Φ) {Y T r : N} (hT : IsAbsCompl l omega Y T) (hr : r ∈ Rl N) {ℙ : ForcingNotion N} (hℙ : ℙ.P ∈ Vs l)
    (G : Generic ℙ) :
    relP (InL (HomLt l omega)) Φ ![HomLt l omega, proj T Y, r] ↔ relP (InL (HomLt (G.chkEmb l) omega)) Φ
      ![HomLt (G.chkEmb l) omega, proj (G.chkEmb T) (G.chkEmb Y), G.chkEmb r] := by
  sorry

/-- **The sets of reals in `L(Hom_{<l})`** (Steel, Trang, Lemma 32). Let `l` be a limit of limits of Woodin cardinals,
and let `Hom_{<l}` be sealed. Then every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`.

A new set of reals in the least level is defined there from a set in `Hom_{<l}` and a real. The formula for it satisfies
the hypotheses of the tree production lemma (Theorem 5.2) at every Woodin cardinal below `l`: generic absoluteness by
`SealedLt.relP_iff`, and the correctness of the stationary tower by `SealedLt`. -/
theorem SealedLt.mem_homLt_of_inL (hl : IsLimLimWoodin l) (hs : SealedLt l) {E : N} (hE : E ⊆ Rl N)
    (h : InL (HomLt l omega) E) : E ∈ HomLt l omega := by
  sorry

end DerivedModel
