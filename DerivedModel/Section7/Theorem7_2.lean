module

public import DerivedModel.Section7.Defs
public import DerivedModel.Section7.Theorem7_2Suslin

/-!
# Models of `AD⁺` as derived models

Theorem 7.2 of J. R. Steel, *The derived model theorem*, a result of Woodin that the paper quotes.
The parts of the proof are in the following files.

* `Theorem7_2SuslinTop.lean`, `Theorem7_2Inner.lean`, `Theorem7_2Choice.lean`: an inner model
  `L(F, ℝ)` with a largest class of Suslin sets that has the same Suslin and co-Suslin sets.
* `Theorem7_2Norms.lean`: one Suslin set for the relations of a norm.
* `Theorem7_2Tower.lean`, `Theorem7_2Homstar.lean`: the sets in `Hom*` are reducible to the complete
  set or to an initial segment of its norm.
* `Theorem7_2Model.lean`: the model `N` and the symmetric collapse.
* `Theorem7_2Suslin.lean`: `Hom*` is the set of the Suslin and co-Suslin sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- **Theorem 7.2** (`thm:7.2`) (Woodin). Let `M` be a countable model of `AD⁺`, and let `Γ` be the
set of the sets of reals that are Suslin and co-Suslin in `M`. If some set of reals of `M` is not
Suslin, then `L(ℝ, Γ)` of `M` is a derived model of a model `N`: there are a model `N` of ZFC, a
limit `l` of Woodin cardinals of `N`, a generic filter `G` on `Col(ω, <l)`, and an isomorphism of
`L(ℝ, Γ)` with the derived model of `N` given by `G`.

The paper states the theorem, without proof, for every model `M` of `AD⁺`. If all sets of reals of
`M` are Suslin, it says that `L(P(ℝ))` of `M` is a derived model. This is reported as open for
regular `Θ` by Steel and Trang, *AD⁺, derived models, and Σ₁-reflection*, Remark 4.

The proof starts as in the work of Woodin (P. Koellner and W. H. Woodin, *Large cardinals from
determinacy*, and P. B. Larson, *Extensions of the axiom of determinacy*). Some `W = L(F, ℝ)` of `M`
satisfies `AD` and dependent choice, has the same Suslin and co-Suslin sets as `M`, and has a
complete set `X` for its largest class of Suslin sets. A Prikry forcing over `W` for the degrees
relative to a tree `T` for `X` and its norm gives a model `N` of ZFC that contains `T`, in which
`l = ω₁` of `W` is a limit of Woodin cardinals, and `ℝ` of `M` is the set `ℝ*` of a symmetric
collapse over `N`. A tree on an ordinal in the Prikry extension gives a Suslin set in `W`.

It remains to show that `Hom*` is `Γ`. A set in `Γ` is given by two sections of `T` at reals, which
are absolute complements, so `Γ ⊆ Hom*`.

The argument for `Hom* ⊆ Γ` is not taken from a source: the works cited here do not contain this
inclusion. The set `X` is not in `Hom*`, because it is not co-Suslin. By the tree production lemma
(Theorem 5.2) the image of `X` in some generic ultrapower by the stationary tower has a new element,
and by Lemma 7.6 there is an ultrapower with this property that has the reals `ℝ*` and has `Hom*` as
an initial segment of the image of `Hom_{<l}`. The initial segments of the norm of the image of `X`
belong to the image of `Hom_{<l}`, and a comparison in the Wadge order shows that each set in `Hom*`
is reducible to `X` or to an initial segment of its norm (`homstar_form`). So it is a set of `W`,
and it is Suslin and co-Suslin there. -/
theorem theorem7_2 {M : Type u} [L.Structure M] [IsZF M] [Countable M] (h : ADPlus M)
    (hS : ∃ A : M, A ⊆ Rl M ∧ ¬ IsSuslin A) {Γ : M}
    (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl M ∧ SCS A) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : IsZFC N) (_ : Countable N) (l : N)
      (G : Generic (levyCol l)), IsLimWoodin l ∧
        Nonempty (classSub (InL (opair (Rl M) Γ)) ≃[L] DerivedM G) := by
  obtain ⟨E, hE, hE'⟩ := hS
  obtain ⟨F, -, hA, hD, S, -, hn⟩ := h.exists_suslinTop hE hE'
  have hR := InL.emb_Rl F
  have hXs : IsSuslin S.X := ⟨S.T, S.δ, S.norm.1, S.tree, S.proj_eq⟩
  have hΓ' : InL.emb (opair F (Rl M)) (scsC _) = Γ := map_scsC_of_submodel hR h.ad hXs hn hΓ
  -- the class `L(ℝ, Γ)` is the same in `L(F, ℝ)`
  obtain ⟨e₁⟩ : Nonempty (classSub (InL (opair (Rl M) Γ)) ≃[L]
      classSub (InL (opair (Rl (classSub (InL (opair F (Rl M))))) (scsC _)))) :=
    nonempty_inL_equiv (EndEmb.id M) (InL.emb (opair F (Rl M))) (fun α _ => ⟨α, rfl⟩)
      (fun α hα => ⟨⟨α, InL.ord _ hα⟩, rfl⟩) (by rw [(InL.emb _).map_opair, hR, hΓ']; rfl)
  -- the symmetric collapse
  obtain ⟨T, κ, hT⟩ := exists_topTree S
  obtain ⟨N⟩ := hA.exists_symModel hD hT.tree hT.ord
  obtain ⟨e₂⟩ := N.nonempty_equiv_derivedM hT hA
  exact ⟨N.N, N.str, N.zfc, N.ctbl, N.l, N.H, N.lim, ⟨e₂.comp e₁⟩⟩

end DerivedModel
