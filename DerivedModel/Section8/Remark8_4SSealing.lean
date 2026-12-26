module

public import DerivedModel.Section5.Corollary5_6
public import DerivedModel.Section5.TreeProduction
public import DerivedModel.Section7.Lemma7_4Star
public import DerivedModel.Section8.Remark8_4SSeal
public import DerivedModel.Section8.Remark8_4SSealed

/-!
# Sealing of `Hom_{<l}`, and the sets of reals in `L(Hom_{<l})`

Let `N` be a countable model of ZFC and let `l` be a limit of limits of Woodin cardinals. The theorems of this file are
about `N` only.

* `SealedLt.relP_iff`: if `Hom_{<l}` is sealed, then `L(Hom_{<l})` satisfies the same formulas in `N` and in a small
  extension.
* `SealedLt.mem_homLt_of_inL`: so every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 31 and 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l : N}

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

Otherwise some set of reals outside `Hom_{<l}` is ordinal definable in `L(Hom_{<l})` from `Hom_{<l}`, a set in `Hom_{<l}`
and a real. For the first such set the ordinals are not needed. The formula for it satisfies
the hypotheses of the tree production lemma (Theorem 5.2) at every Woodin cardinal below `l`: generic absoluteness by
`SealedLt.relP_iff`, and the correctness of the stationary tower by `SealedLt`. -/
theorem SealedLt.mem_homLt_of_inL (hl : IsLimLimWoodin l) (hs : SealedLt l) {E : N} (hE : E ⊆ Rl N)
    (h : InL (HomLt l omega) E) : E ∈ HomLt l omega :=
  mem_homLt_of_inL_of_absolute (fun hl hs _ hΦ _ _ _ hT hr _ hℙ G => hs.relP_iff hl hΦ hT hr hℙ G) hl hs hE h

end DerivedModel
