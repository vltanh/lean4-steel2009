module

public import DerivedModel.Section8.Remark8_4SLimit
public import DerivedModel.Section8.Remark8_4SSeal
public import DerivedModel.Section8.Remark8_4SSealed

/-!
# The sets of reals in `L(Hom_{<l})`

Let `N` be a countable model of ZFC and let `l` be a limit of limits of Woodin cardinals. If `Hom_{<l}` is sealed, then
`L(Hom_{<l})` satisfies the same formulas in `N` and in a small extension (`SealedLt.relP_iff`), and every set of reals in
`L(Hom_{<l})` belongs to `Hom_{<l}` (`SealedLt.mem_homLt_of_inL`).

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 31 and 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l : N}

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
