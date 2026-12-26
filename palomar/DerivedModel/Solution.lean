module

public import DerivedModel.MainResults

/-!
# The derived model theorem: proofs

The theorems of the Challenge, proved from the library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace DerivedModelChallenge

open SetModel DerivedModel

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V} (hP : IsPoset P R) (hp : p ∈ P) :
    ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧ ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i :=
  exists_isGenExt hP hp

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G)
    {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x :=
  hi.exists_equiv_of hP hG hk

/-- The sets `ℝ*` and `Hom*` exist in `V[J]` and are unique. -/
theorem exists_star {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) :
    ∃ r h, IsRStar l J i r ∧ IsHomStar l J i r h ∧ (∀ r', IsRStar l J i r' → r' = r) ∧ ∀ h', IsHomStar l J i r h' → h' = h :=
  main_exists_star hl hJ hW

/-- **Theorem 7.1** (Woodin, the derived model theorem). Let `l` be a limit of Woodin cardinals, and let `L(ℝ*, Hom*)` be a derived model at `l`. Then
`L(ℝ*, Hom*)` satisfies `AD⁺`, and `Hom*` is the set of the sets `A ⊆ ℝ*` that are Suslin and co-Suslin in `L(ℝ*, Hom*)`. -/
theorem theorem7_1 {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) {r h : W} (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) :
    ∃ _ : IsZF (DM r h), ADPlus (DM r h) ∧ ∀ A : W, A ∈ h ↔ ∃ B : DM r h, (B : W) = A ∧ B ⊆ Rl (DM r h) ∧ SCS B :=
  main_theorem7_1 hl hJ hW hr hh

/-- **Theorem 9.3** (Woodin). Let `l` be a limit of Woodin cardinals and of cardinals that are `<l`-strong. In a derived model at `l` the sets of reals are
the elements of `Hom*`, and the derived model satisfies `AD_ℝ`. -/
theorem theorem9_3 {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) {r h : W}
    (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) :
    ∃ _ : IsZF (DM r h), (∀ A : DM r h, A ⊆ Rl (DM r h) ↔ (A : W) ∈ h) ∧ ADR (DM r h) :=
  main_theorem9_3 hl hs hJ hW hr hh

/-- **Theorem 5.3** (Steel). If `l` is a limit of Woodin cardinals, then every set in `Hom_{<l}` has a scale whose relation is in `Hom_{<l}`. -/
theorem theorem5_3 {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} (hl : IsLimWoodin l) {A : V} (hA : A ∈ HomLt l omega) :
    ∃ ψ, IsScale ψ A ∧ scaleRel ψ A ∈ HomLt l omega :=
  DerivedModel.theorem5_3 hl hA

end DerivedModelChallenge
