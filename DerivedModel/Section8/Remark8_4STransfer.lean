module

public import SetModel.HODWoodin.WoodinModel

/-!
# Inner models of an extension with the same small sets as a model of definable sets

Let `P` be a set in a generic extension of `V`, and let `N = HM P` be the model of the sets of the
extension that are hereditarily ordinal definable from `P`. Let `K = HM ⟨Y, p⟩` be the model of the
sets of `V` that are hereditarily ordinal definable from `Y` and a finite sequence `p` of degrees
relative to `Y`.

* `SmEq G P Y p`: the elements of `K` belong to `N`, and the subsets of the countable ordinal
  `thP Y p` that belong to `N` are in `K`.
* `SmEq.mem_RP_iff`: then the level of `N` of the height `etP Y p` is the set `RP Y p` of `V`.
* `SmEq.isWoodinB`: a Woodin cardinal `dlP Y p` of `K` is a Woodin cardinal of `N`.
* `SmEq.generic`: each real of the model of the last degree of `p` is given by a filter that is
  generic over `N`.
* `SmEq.exists_capture`: if a subset `S` of an element `W` of `K` is ordinal definable from such a
  real `z` and an element of `V` that is ordinal definable from `Y` and `p`, then `S` is given by
  the same filter and a function in `N`.

The first statements are proved for the model `L(X)` of the theorem of Koellner and Woodin in the
library (`StG.mem_RP_iff`, `StG.isWoodinB`, `StG.generic`). For the last one, `S` is defined by a
code `c` from `z` and `u`. The function sends `t ∈ W` to the index, in the enumeration `voI`, of the
set of the reals `z'` such that `t` is in the set with the code `c` that is defined from `z'` and
`u`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V} {G : Generic ℙ} {P : G.Ext} {Y p l : V}

/-- The model of the sets that are hereditarily ordinal definable from `P` contains the sets of `V`
that are hereditarily ordinal definable from `Y` and `p`, and it has no further subsets of the
ordinal `thP Y p`. -/
structure SmEq (G : Generic ℙ) (P : G.Ext) (Y p : V) : Prop where
  up : ∀ x, HD (opair Y p) x → HD P (G.chkEmb x)
  down : ∀ a : G.Ext, IsOD P a → a ⊆ G.chkEmb (thP Y p) → ∃ a', IsOD (opair Y p) a' ∧ G.chkEmb a' = a

/-- **The levels of the model below the height of `RP Y p`.** -/
theorem SmEq.mem_RP_iff (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) {x : G.Ext} :
    x ∈ G.chkEmb (RP Y p) ↔ HD P x ∧ rk x ∈ G.chkEmb (etP Y p) := by
  sorry

/-- **Woodin cardinals of the model.** -/
theorem SmEq.isWoodinB (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l)
    (hw : relP (HD (opair Y p)) (fun _ (c : Fin 1 → _) => IsWoodinB (c 0)) ![dlP Y p]) :
    IsWoodinB (⟨G.chkEmb (dlP Y p), .ord (G.chkEmb.isOrd_iff.2 (hl.1.mem (h.dlP_mem hl Y p)))⟩ : HM P) := by
  sorry

/-- **Generic reals.** Each real of the model of the last degree of `p` is given by a filter on a
countable ordinal that is generic over the model. -/
theorem SmEq.generic (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) (hp : p ∈ FinSeq (𝔻 Y)) (h0 : p ≠ ∅) {z : V}
    (hz : z ∈ Rd Y (lstE p)) :
    ∃ ν ro en g : V, ν ∈ l ∧ IsPoset ν ro ∧ HD P (G.chkEmb ro) ∧ HD P (G.chkEmb en) ∧ g ⊆ ν ∧
      GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (HD P)) (G.chkEmb g) ∧
        ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
          (app z n = m ↔ ∃ ξ, ξ ∈ g ∧ opair (opair n m) ξ ∈ en) := by
  sorry

/-- **Sets that are defined from a generic real.** Let `S ⊆ W` be ordinal definable from a real `z`
of the model of the last degree of `p` and from a set `u` that is ordinal definable from `Y` and
`p`. Then there are a function `I` in the model and a filter `g` on a countable ordinal, generic
over the model, such that `S` is the set of the `t ∈ W` with `I(t) ∈ g`. -/
theorem SmEq.exists_capture (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) (hp : p ∈ FinSeq (𝔻 Y)) (h0 : p ≠ ∅)
    {z u S W : V} (hz : z ∈ Rd Y (lstE p)) (hu : IsOD (opair Y p) u) (hW : HD (opair Y p) W) (hSW : S ⊆ W)
    (hS : IsOD (opair z u) S) :
    ∃ ν ro g I : V, ν ∈ l ∧ IsPoset ν ro ∧ HD P (G.chkEmb ro) ∧ HD P (G.chkEmb I) ∧ g ⊆ ν ∧
      GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (HD P)) (G.chkEmb g) ∧
        ∀ t, t ∈ W → (t ∈ S ↔ app I t ∈ g) := by
  sorry

end DerivedModel
