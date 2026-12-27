module

public import DerivedModel.Section7.Defs
public import DerivedModel.Section7.Theorem7_2Singular
public import DerivedModel.Section7.Theorem7_2Suslin

/-!
# Models of `AD⁺` as derived models

Theorem 7.2 of J. R. Steel, *The derived model theorem*, a result of Woodin that the paper quotes
without proof (`theorem7_2`), and the two sentences of the paper about the model `N` and the
ordinal `λ` of this theorem (`theorem7_2_extension`, `theorem7_2_extension_singular`,
`theorem7_2_lambda`).

## The proof

Let `M` be a countable model of `AD⁺`, and let `Γ` be the set of its Suslin and co-Suslin sets of
reals. First let some set of reals of `M` be not Suslin.

* `Theorem7_2SuslinTop.lean`, `Theorem7_2Inner.lean`, `Theorem7_2Choice.lean`: some inner model
  `W = L(F, ℝ)` of `M` satisfies `AD` and dependent choice, has the same Suslin and co-Suslin sets
  as `M`, and has a complete set `X` for its largest class of Suslin sets.
* `Theorem7_2Norms.lean`: one tree `T` for `X` and for the relations of its norm.
* `Theorem7_2Model.lean`: a Prikry forcing over `W` for the degrees relative to `T` gives a model
  `N` of ZFC that contains `T`, in which `l = ω₁` of `W` is a limit of Woodin cardinals, and `ℝ` of
  `M` is the set `ℝ*` of a symmetric collapse over `N`. A tree on an ordinal in the Prikry extension
  gives a Suslin set in `W`.
* `Theorem7_2Suslin.lean`: `Γ ⊆ Hom*`, because a set in `Γ` is given by two sections of `T` at
  reals, and they are absolute complements.
* `Theorem7_2Tower.lean`, `Theorem7_2Homstar.lean`: `Hom* ⊆ Γ`. The set `X` is not in `Hom*`,
  because it is not co-Suslin. By the tree production lemma (Theorem 5.2) the image of `X` in some
  generic ultrapower by the stationary tower has a new element, and by Lemma 7.6 there is an
  ultrapower with this property that has the reals `ℝ*` and has `Hom*` as an initial segment of the
  image of `Hom_{<l}`. The initial segments of the norm of the image of `X` belong to the image of
  `Hom_{<l}`, and a comparison in the Wadge order shows that each set in `Hom*` is reducible to `X`
  or to an initial segment of its norm (`homstar_form`). So it is a set of `W`, and it is Suslin and
  co-Suslin there.

If all sets of reals of `M` are Suslin, then `Γ` is the set of all sets of reals, `L(ℝ, Γ)` is the
inner model `V = L(P(ℝ))` of `M`, and there is no largest class of Suslin sets. Let `Θ` be singular
in `V`.

* `Section8/Remark8_4SPrikry.lean`, `Section8/Remark8_4SModel.lean`: a Prikry forcing over `V`,
  whose generic sequence consists of countable subsets of `Θ` and `ω`-sequences of degrees, gives a
  model `N` in which `l = ω₁` of `V` is a limit of limits of Woodin cardinals, `ℝ` of `V` is the set
  `ℝ*` of a symmetric collapse over `N`, and every set of reals of `V` is in `Hom*`. For a set `B`
  of reals, trees for `B` and its complement are definable from a sequence of ordinals below `Θ` of
  length `ω` (Theorem 8.5). The subset of `Θ` in some term of the generic sequence contains the
  values of this sequence, so both trees belong to an extension of `N` by a small generic filter.
* `Section8/Remark8_4SClass.lean`: the model `N` is a class `L(X)`.
* `Section8/Remark8_4SDerived.lean`: every set in `Hom*` belongs to `V`. Otherwise `P(ℝ)` of `V` is
  a proper initial segment of `Hom*` in the Wadge order. Then an ultrapower of `V` by an ultrafilter
  of the derived model gives an elementary embedding of `V` into `V`, which is impossible.
* `Theorem7_2Singular.lean`: the transfer from `V` to `M`.

`Theorem7_2Omega1.lean` contains the theorem on the first uncountable ordinal of a derived model.

## The sources

The model `N` and the symmetric collapse are from P. Koellner and W. H. Woodin, *Large cardinals
from determinacy*: Theorems 6.2 and 6.20 for the Prikry forcing through the degrees and the Woodin
cardinals, and the proof of Theorem 6.21 for the supremum `ω₁` of the Woodin cardinals and for the
symmetric extension. Their Theorem 8.13 states the converse of the derived model theorem for the
models of `AD⁺` and `V = L(P(ℝ))`. They say that its proof generalizes the one of Theorem 6.20, and
do not give it. If some set of reals of `M` is not Suslin, the proof here differs from the proofs of
Theorems 6.20 and 6.21 in the following points. The model `N` is a class `L(X)`, where they have a
class HOD. The forcing is a forcing of the inner model `W`. The derived model is `L(ℝ, Γ)`, where
Theorem 8.13 has `L(P(ℝ))`.

That there is a largest Suslin cardinal if some set of reals is not Suslin is in P. B. Larson,
*Extensions of the axiom of determinacy*, Corollaries 6.19 and 11.23. The set `X` replaces it here.

The inclusion `Hom* ⊆ Γ` is stated by J. Steel and N. Trang, *AD⁺, derived models, and
Σ₁-reflection*, Theorem 3 and Remark 4, for the models with a largest Suslin cardinal with reference
to unpublished notes of Steel. Their proof for the models in which all sets of reals are Suslin uses
sharps: a set of reals of the derived model that is not in the given model would give a sharp for
this model in a generic extension of it. The argument here, by tree production, Lemma 7.6 and a
comparison in the Wadge order, is a different one.

The case that all sets of reals are Suslin and `Θ` is singular is proved by Steel and Trang (Theorem
3, with Lemma 25 for cofinality `ω`, and the text after Lemma 29). Their generic sequences consist
of countable sets `σ` of subsets of a cardinal `κ < Θ` for cofinality `ω`, and of bounded subsets of
an ordinal `Θ_α` for uncountable cofinality. The Woodin cardinals come from `Θ` of the models
`HOD_{σ ∪ {σ}}`, which satisfy `AD⁺` and not `AD_ℝ` in the first case, and `AD_ℝ` in the second one.
The forcing notion here serves for both cases. It has countable sets of ordinals in place of the
sets `σ`, and `ω`-sequences of degrees in place of these models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {M : Type u} [L.Structure M] [IsZF M]

/-- **The model `N` of Theorem 7.2 in a generic extension of `M`** (`text:7.2-extension`). Let `M`
be a countable model of `AD⁺` with a set of reals that is not Suslin, and let `Γ` be the set of its
Suslin and co-Suslin sets of reals. There are `N`, `l` and `G` as in Theorem 7.2, a forcing notion
`ℙ` of `M`, a filter `K` on `ℙ` that is generic over `M`, and an element `X` of `M[K]` such that `N`
is isomorphic to the class `L(X)` of `M[K]`. The isomorphism sends `l` to `ω₁` of `M`.

The forcing notion is a Prikry forcing of an inner model `W` of `M`. A filter that is generic over
`M` is generic over `W`, so it gives the model `N` by the construction over `W`.

The same holds if all sets of reals of `M` are Suslin and `Θ` is singular in `L(P(ℝ))`
(`theorem7_2_extension_singular`). -/
theorem theorem7_2_extension [Countable M] (h : ADPlus M) (hS : ∃ A : M, A ⊆ Rl M ∧ ¬ IsSuslin A) {Γ : M}
    (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl M ∧ SCS A) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : IsZFC N) (_ : Countable N) (l : N) (G : Generic (levyCol l)),
      IsLimWoodin l ∧
      (∃ e : classSub (InL (opair (Rl M) Γ)) ≃[L] DerivedM G,
        (∀ x : classSub (InL (opair (Rl M) Γ)), (x : M) = Rl M → ((e x : DerivedM G) : G.Ext) = Rstar G) ∧
        ∀ x : classSub (InL (opair (Rl M) Γ)), (x : M) = Γ → ((e x : DerivedM G) : G.Ext) = Homstar G) ∧
      ∃ (ℙ : ForcingNotion M) (K : Generic ℙ) (X : K.Ext) (i : N ≃[L] classSub (InL X)),
        ∀ w, IsOmega1 w → (i l : K.Ext) = K.chkEmb w := by
  obtain ⟨E, hE, hE'⟩ := hS
  obtain ⟨F, -, hA, hD, S, -, hn⟩ := h.exists_suslinTop hE hE'
  have hR := InL.emb_Rl F
  have hO : ∀ α : M, IsOrd α → ∃ β, InL.emb (opair F (Rl M)) β = α := fun α hα => ⟨⟨α, InL.ord _ hα⟩, rfl⟩
  have hXs : IsSuslin S.X := ⟨S.T, S.δ, S.norm.1, S.tree, S.proj_eq⟩
  have hΓ' : InL.emb (opair F (Rl M)) (scsC _) = Γ := map_scsC_of_submodel hR h.ad hXs hn hΓ
  -- the class `L(ℝ, Γ)` is the same in `L(F, ℝ)`
  obtain ⟨e₁, h₁⟩ := exists_outer_equiv (X := opair (Rl M) Γ)
    (Y := opair (Rl (classSub (InL (opair F (Rl M))))) (scsC _))
    (EndEmb.id M) (InL.emb (opair F (Rl M))) (fun α _ => ⟨α, rfl⟩) hO
    (by rw [(InL.emb _).map_opair, hR, hΓ']; rfl)
  -- the symmetric collapse
  obtain ⟨T, κ, hT⟩ := exists_topTree S
  obtain ⟨N, ℙ, K, X, i, hi⟩ := hA.exists_symModel_outer hD hT.tree hT.ord (InL.emb (opair F (Rl M))) hO
  obtain ⟨e₂, h₂⟩ := N.exists_equiv_derivedM hT hA
  refine ⟨N.N, N.str, N.zfc, N.ctbl, N.l, N.H, N.lim, ⟨e₂.comp e₁, fun x hx => ?_, fun x hx => ?_⟩, ℙ, K, X, i,
    fun w hw => ?_⟩
  · refine N.f.inj ((h₂ (e₁ x)).trans ?_)
    rw [N.real_eq]
    refine congrArg N.i ((InL.emb (opair F (Rl M))).inj ((h₁ x).trans ?_))
    rw [hR]; exact hx
  · refine N.f.inj ((h₂ (e₁ x)).trans ?_)
    rw [N.map_Homstar hT hA]
    refine congrArg N.i ((InL.emb (opair F (Rl M))).inj ((h₁ x).trans ?_))
    rw [hΓ']; exact hx
  · obtain ⟨l, hl⟩ := exists_omega1 (V := classSub (InL (opair F (Rl M))))
    rw [hi l hl, ((InL.emb (opair F (Rl M))).isOmega1 hR hO hl).eq hw]

/-- **Theorem 7.2** (`thm:7.2`) (Woodin). Let `M` be a countable model of `AD⁺`, and let `Γ` be the
set of the sets of reals that are Suslin and co-Suslin in `M`. Suppose that some set of reals of `M`
is not Suslin or that `Θ` is singular in `L(P(ℝ))` of `M`. Then `L(ℝ, Γ)` of `M` is a derived model
of a model `N`: there are a model `N` of ZFC, a limit `l` of Woodin cardinals of `N`, a generic
filter `G` on `Col(ω, <l)`, and an isomorphism of `L(ℝ, Γ)` with the derived model of `N` given by
`G`, which sends `ℝ` to `ℝ*` and `Γ` to `Hom*`.

The generic filters are filters outside the models that they extend, and `M` is countable because
then these filters exist.

The paper states the theorem for every model `M` of `AD⁺`. The case that all sets of reals of `M`
are Suslin and `Θ` is regular in `L(P(ℝ))` is left out. For this case the converse of the derived
model theorem is stated without a proof by P. Koellner and W. H. Woodin, *Large cardinals from
determinacy* (Theorem 8.13), by P. B. Larson, *An introduction to AD⁺* (Theorem 3.15), by R.
Ketchersid, *More structural consequences of AD* (section 7), and by D. Levinson, N. Trang and T.
Wilson, *More derived models in PFA* (introduction), but J. Steel and N. Trang, *AD⁺, derived
models, and Σ₁-reflection* (Remark 4), say that it is not known whether such a model is a derived
model. The proof for singular `Θ` uses an unbounded function from the reals to `Θ`. Under `AD⁺` all
sets of reals are Suslin if and only if `AD_ℝ` holds (`theorem9_1`, `theorem9_2`), so the case left
out is `AD_ℝ` with `Θ` regular.

The derived model of Koellner and Woodin and of Larson is `L(𝒜, ℝ*)`, where `𝒜` is the set of the
`A ⊆ ℝ*` in the symmetric extension with `L(A, ℝ*) ⊨ AD⁺`. The sets in `Hom*` are those that are
Suslin and co-Suslin in this model (Y. Zhu, *Realizing an AD⁺ model as a derived model of a
premouse*, Theorem 1.1), so their statements imply the one about `Γ` and `Hom*`. Ketchersid states
that `Hom*` is the set of the Suslin sets of `M` (item (4)). If all sets of reals are Suslin, this
set is `Γ`.

If all sets of reals of `M` are Suslin, then `L(ℝ, Γ)` is `L(P(ℝ))`, so the theorem is about this
class, and the condition on `Θ` refers to it. For `M = L(P(ℝ))` this is the condition that `Θ` is
singular in `M`. In general, `Θ` is regular in `L(P(ℝ))` if it is regular in `M`, and the theorem
does not cover the models `M` in which `Θ` is singular but regular in `L(P(ℝ))`.

The proof and its sources are described at the beginning of this file. -/
theorem theorem7_2 [Countable M] (h : ADPlus M)
    (hS : ¬ ((∀ A : M, A ⊆ Rl M → IsSuslin A) ∧ ∃ θ : classSub (InL (power (Rl M))), IsTheta θ ∧ IsReg θ)) {Γ : M}
    (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl M ∧ SCS A) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : IsZFC N) (_ : Countable N) (l : N) (G : Generic (levyCol l)),
      IsLimWoodin l ∧ ∃ e : classSub (InL (opair (Rl M) Γ)) ≃[L] DerivedM G,
        (∀ x : classSub (InL (opair (Rl M) Γ)), (x : M) = Rl M → ((e x : DerivedM G) : G.Ext) = Rstar G) ∧
        ∀ x : classSub (InL (opair (Rl M) Γ)), (x : M) = Γ → ((e x : DerivedM G) : G.Ext) = Homstar G := by
  by_cases hA : ∀ A : M, A ⊆ Rl M → IsSuslin A
  · obtain ⟨θ, hθ⟩ := exists_isTheta (V := classSub (InL (power (Rl M))))
    obtain ⟨N, i₁, i₂, i₃, l, G, h1, h2, -⟩ :=
      theorem7_2_extension_singular h hA hθ (fun hr => hS ⟨hA, θ, hθ, hr⟩) hΓ
    exact ⟨N, i₁, i₂, i₃, l, G, h1, h2⟩
  · push Not at hA
    obtain ⟨N, i₁, i₂, i₃, l, G, h1, h2, -⟩ := theorem7_2_extension h hA hΓ
    exact ⟨N, i₁, i₂, i₃, l, G, h1, h2⟩

/-- **The ordinal `λ` of Theorem 7.2 is `ω₁` of `M`** (`text:7.2-lambda`). Every isomorphism between
`L(ℝ, Γ)` of `M` and a derived model of a model `N` at a limit `l` of Woodin cardinals sends `ω₁` of
`M` to `l`. This holds for every set `Γ` of `M`: the reals of `M` are the reals of `L(ℝ, Γ)`, so
both have the same `ω₁`, and `ω₁` of the derived model is `l`. -/
theorem theorem7_2_lambda {Γ : M} {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l : N}
    (hl : IsLimWoodin l) (G : Generic (levyCol l)) (e : classSub (InL (opair (Rl M) Γ)) ≃[L] DerivedM G)
    (x : classSub (InL (opair (Rl M) Γ))) (hx : IsOmega1 (x : M)) :
    ((e x : DerivedM G) : G.Ext) = G.chkEmb l :=
  hx.eq_of_equiv (inL_left _ _) hl G e x rfl

end DerivedModel
