module

public import DerivedModel.Section2.Ultrapowers
public import DerivedModel.Section5.Defs
public import DerivedModel.Section7.Defs

/-!
# Homogeneity systems and the generic embedding

Scales on the sets of `Hom_{<λ}`, and the measures of a small generic extension and of the generic
ultrapower by the countable tower (Section 5 of J. R. Steel, *The derived model theorem*).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' l κ I μ : V}

/-- **Theorem 5.3** (`thm:5.3`) (Steel). If `l` is a limit of Woodin cardinals, then every set in `Hom_{<l}` has a
scale whose relation is in `Hom_{<l}`. -/
theorem theorem5_3 [Countable V] (hl : IsLimWoodin l) {A : V} (hA : A ∈ HomLt l omega) :
    ∃ ψ, IsScale ψ A ∧ scaleRel ψ A ∈ HomLt l omega := by
  sorry

/-- For a `κ`-complete ultrafilter `μ` on `I` and a `<κ`-generic extension `V[G]`, the set
`μ* = {A ⊆ I : ∃ B ∈ μ, B ⊆ A}` is a `κ`-complete ultrafilter on `I` in `V[G]`. (`text:star-measure`) -/
theorem isMeas_ustar (hκ : IsCard κ) (h : IsMeas κ I μ) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P κ) (G : Generic ℙ) :
    IsMeas (G.chkEmb κ) (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) := by
  sorry

/-- **Proposition 5.4** (`prop:5.4`). Every `κ`-complete ultrafilter on a set `I ∈ V` in a `<κ`-generic extension
is `μ*` for some `μ ∈ V`. -/
theorem proposition5_4 (hκ : IsCard κ) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P κ) (G : Generic ℙ)
    {ν : G.Ext} (h : IsMeas (G.chkEmb κ) (G.chkEmb I) ν) :
    ∃ μ, IsMeas κ I μ ∧ ν = ustar (G.chkEmb I) (G.chkEmb μ) := by
  sorry

section Tower

variable [Countable V] {hl : IsLim δ} {J : Generic (towerQ δ hl)}
  {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- **Lemma 5.5(1)** (`lem:5.5-1`). Let `μ` be a `δ⁺`-complete ultrafilter on `I`, `δ` a Woodin cardinal, and
`j : V → M ⊆ V[J]` the generic embedding. A set `A ⊆ j(I)` of `M` is in `j(μ)` if and only if
`j(B) ⊆ A` for some `B ∈ μ`. -/
theorem lemma5_5_1 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeas δ' I μ) (d : (J.uf (.countable hl)).Ult) (hd : π d ⊆ towJ J π I) :
    π d ∈ towJ J π μ ↔ ∃ B, B ∈ μ ∧ towJ J π B ⊆ π d := by
  sorry

/-- The claim in the proof of Lemma 5.5: each function `f : I → M` of `V[J]` agrees on a set
`B ∈ μ` with `u ↦ h(j(u))` for a function `h ∈ M`. (`lem:5.5-claim`) -/
theorem lemma5_5_claim (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeas δ' I μ) {f : J.Ext} (hf : IsFn f (J.chkEmb I))
    (hM : ∀ u, u ∈ I → ∃ d, π d = app f (J.chkEmb u)) :
    ∃ h B, B ∈ μ ∧ IsFn (π h) (towJ J π I) ∧
      ∀ u, u ∈ B → app f (J.chkEmb u) = app (π h) (towJ J π u) := by
  sorry

/-- The functions `f : I → M` of `V[J]`, where `M` is the range of `π`. -/
def FncM (π : (J.uf (.countable hl)).Ult → J.Ext) (I : V) : Type u :=
  {f : J.Ext // IsFn f (J.chkEmb I) ∧ ∀ u, u ∈ I → ∃ d, π d = app f (J.chkEmb u)}

/-- The ultrapower `Ult*(M, μ*)`, formed with the functions `f : I → M` of `V[J]`. -/
def UltM (π : (J.uf (.countable hl)).Ult → J.Ext) (I μ : V) : Type u :=
  Quot fun f g : FncM π I => EqU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f.1 g.1

/-- **Lemma 5.5(2)** (`lem:5.5-2`). The ultrapower `Ult(M, j(μ))`, formed with the functions of `M`, is isomorphic to
`Ult*(M, μ*)`, formed with the functions `f : I → M` of `V[J]`. The isomorphism sends the class of `f`
to the class of a function `h ∈ M` with `f(u) = h(j(u))` for almost all `u`. -/
theorem lemma5_5_2 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeas δ' I μ) :
    ∃ F : UltM π I μ ≃ MUlt ((J.uf (.countable hl)).j I) ((J.uf (.countable hl)).j μ),
      (∀ (f : FncM π I) (h : Fnc ((J.uf (.countable hl)).j I)),
        F (Quot.mk _ f) = .mk _ h ↔ ∃ B, B ∈ μ ∧ ∀ u, u ∈ B →
          app f.1 (J.chkEmb u) = app (π h.1) (towJ J π u)) ∧
      ∀ (f g : FncM π I), (F (Quot.mk _ f)).Mem (F (Quot.mk _ g)) ↔
        MemU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f.1 g.1 := by
  sorry

/-- The functions of `V[J]` from `I` to `V` represent the same elements of an ultrapower by `μ*` as
the functions of `V`. (`lem:5.5-2-ground`) -/
theorem lemma5_5_2_ground (hδ : IsCard δ) (hδ' : IsPlus δ δ') (hμ : IsMeas δ' I μ) {f : J.Ext}
    (hf : IsFn f (J.chkEmb I)) (hV : ∀ u, u ∈ I → ∃ v, app f (J.chkEmb u) = J.chkEmb v) :
    ∃ g B, IsFn g I ∧ B ∈ μ ∧ ∀ u, u ∈ B → app f (J.chkEmb u) = J.chkEmb (app g u) := by
  sorry

/-- **Lemma 5.5(3)** (`lem:5.5-3`). Let `p : I → K`, let `ν = {A ⊆ K : p⁻¹(A) ∈ μ}`, and let `i : Ult(V, ν) → Ult(V, μ)`
be the embedding `[f]_ν ↦ [f ∘ p]_μ`. Then `j(i)` agrees with `i` on the ordinals: if
`f : K → α` represents the ordinal `ξ` for `ν` and `f ∘ p` represents `i(ξ)` for `μ`, then `j(i)(ξ)`,
computed in `M` from `j(ν)`, `j(μ)` and `j(p)`, is `i(ξ)`. -/
theorem lemma5_5_3 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    (hμ : IsMeas δ' I μ) {K p : V} (hp : IsFunc p I K) {α f : V} (hα : IsOrd α)
    (hf : IsFunc f K α) (g : (J.uf (.countable hl)).Ult)
    (hg : IsFunc g ((J.uf (.countable hl)).j K) ((J.uf (.countable hl)).j α))
    (hr : π (uord ((J.uf (.countable hl)).j K) ((J.uf (.countable hl)).j
        (sep (power K) fun A => pre I p A ∈ μ)) ((J.uf (.countable hl)).j α) g) =
      J.chkEmb (uord K (sep (power K) fun A => pre I p A ∈ μ) α f)) :
    π (uord ((J.uf (.countable hl)).j I) ((J.uf (.countable hl)).j μ) ((J.uf (.countable hl)).j α)
        (cmp g ((J.uf (.countable hl)).j p))) =
      J.chkEmb (uord I μ α (cmp f p)) := by
  sorry

/-- The commutative diagram of Lemma 5.5(3), which says that `j(i)` is the restriction of `i*` to
`Ult(M, j(ν))`. Let `F_ν` and `F_μ` be the isomorphisms of Lemma 5.5(2). If `F_ν` sends the class of
`f : K → M` to the class of `h`, then `F_μ` sends the class of `f ∘ p` to the class of `h ∘ j(p)`.
(`lem:5.5-3-diagram`) -/
theorem lemma5_5_3_diagram (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π)
    (hδ' : IsPlus δ δ') (hμ : IsMeas δ' I μ) {K p ν : V} (hp : IsFunc p I K)
    (hν : ν = sep (power K) fun A => pre I p A ∈ μ)
    {Fν : UltM π K ν ≃ MUlt ((J.uf (.countable hl)).j K) ((J.uf (.countable hl)).j ν)}
    (hFν : ∀ (f : FncM π K) (h : Fnc ((J.uf (.countable hl)).j K)),
      Fν (Quot.mk _ f) = .mk _ h ↔ ∃ B, B ∈ ν ∧ ∀ u, u ∈ B →
        app f.1 (J.chkEmb u) = app (π h.1) (towJ J π u))
    {Fμ : UltM π I μ ≃ MUlt ((J.uf (.countable hl)).j I) ((J.uf (.countable hl)).j μ)}
    (hFμ : ∀ (f : FncM π I) (h : Fnc ((J.uf (.countable hl)).j I)),
      Fμ (Quot.mk _ f) = .mk _ h ↔ ∃ B, B ∈ μ ∧ ∀ u, u ∈ B →
        app f.1 (J.chkEmb u) = app (π h.1) (towJ J π u))
    (f : FncM π K) (g : FncM π I) (hg : g.1 = cmp f.1 (J.chkEmb p))
    (h : Fnc ((J.uf (.countable hl)).j K)) (h' : Fnc ((J.uf (.countable hl)).j I))
    (hh : h'.1 = cmp h.1 ((J.uf (.countable hl)).j p)) (he : Fν (Quot.mk _ f) = .mk _ h) :
    Fμ (Quot.mk _ g) = .mk _ h' := by
  sorry

end Tower

end DerivedModel
