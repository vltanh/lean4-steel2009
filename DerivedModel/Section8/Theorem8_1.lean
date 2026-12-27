module

public import DerivedModel.Section7.Theorem7_2Inner
public import DerivedModel.Section7.Theorem7_2SuslinTop
public import DerivedModel.Section8.Theorem8_1Reflection

/-!
# Scales and bases for `Σ²₁` under `AD⁺`

Theorem 8.1 of J. R. Steel, *The derived model theorem*, a result of Woodin that the paper quotes.

By Lemma 8.2 it is enough that every `Σ²₁` fact about a Suslin and co-Suslin set has a Suslin and
co-Suslin witness (`scsReflection_of_adPlus`). If all sets of reals are Suslin, there is nothing to
prove. Otherwise the fact holds in a submodel `L(C, ℝ)` that satisfies AD and DC and in which some
set of reals is not Suslin (`exists_goodTree_submodel`). This submodel has a good tree for its
largest Suslin cardinal, and the reflection theorem for models with such a tree (`exists_scs`)
applies. The proof does not use that models of `AD⁺` are derived models.

The argument is not the one of Steel and Trang, who refer to unpublished notes for the case of a
largest Suslin cardinal. It goes through the reflection theorem of the library and the comparison of
models in the thesis of Wilson, with types over a tree in place of the envelope.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 1.
* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of
  California, Berkeley, 2012, Theorems 3.6.5 and 3.7.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Submodels with a good tree.** Assume `AD⁺`, and let `E` be a set of reals that is not Suslin.
Every set `D` of reals belongs to a transitive submodel `L(C, ℝ)`, with the same reals, that
satisfies AD and DC and has a good tree for its largest Suslin cardinal. -/
theorem exists_goodTree_submodel (h : ADPlus W) {E D : W} (hE : E ⊆ Rl W) (hn : ¬ IsSuslin E)
    (hD : D ⊆ Rl W) : ∃ (M : Type u) (_ : L.Structure M) (_ : IsZF M) (j : EndEmb M W),
      j (Rl M) = Rl W ∧ AD M ∧ DC M ∧ (∃ C, C ⊆ Rl M ∧ ∀ x, InL (opair C (Rl M)) x) ∧
        (∃ (e : Fin 5 → ℕ) (κ T : M), IsGT e κ T (trS T κ) ∧ Last κ T) ∧ ∃ D', j D' = D := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  obtain ⟨F, hF, hAD, hDC, hO, hD', ⟨E', hB, hE'⟩, -⟩ := h.exists_inner hD hE hθ hθ.omega_mem
  have hR : InL.emb (opair F (Rl W)) (Rl _) = Rl W := InL.emb_Rl F
  have hn' : ¬ IsSuslin E' := fun ⟨T, α, hα, hT, h1⟩ => hn (hE' ▸
    ⟨_, _, (InL.emb _).isOrd_iff.2 hα, (InL.emb _).isTreeOn hT, by rw [h1, (InL.emb _).map_proj hR hT hα]⟩)
  obtain ⟨S⟩ := nonempty_suslinTop_of_ordDet hAD hDC hO ⟨E', hB, hn'⟩
  have hFW : InL.set F ⊆ Rl (classSub (InL (opair F (Rl W)))) :=
    (InL.emb (opair F (Rl W))).subset_iff.1 (show F ⊆ InL.emb (opair F (Rl W)) (Rl _) by rw [hR]; exact hF)
  exact ⟨_, inferInstance, inferInstance, InL.emb _, hR, hAD, hDC, ⟨InL.set F, hFW, InL.forall_set F⟩,
    S.exists_isGT hAD, hD'⟩

/-- **`AD⁺` implies the reflection hypothesis of Lemma 8.2** (Woodin): every `Σ²₁` fact about a
Suslin and co-Suslin set has a Suslin and co-Suslin witness.

The argument is not the one of J. Steel and N. Trang, who refer to unpublished notes for a largest
Suslin cardinal. It goes through the reflection theorem of the library and the comparison of T. M.
Wilson's thesis (Theorems 3.6.5 and 3.7.1), with types over a tree in place of the envelope. -/
theorem scsReflection_of_adPlus (h : ADPlus W) : SCSReflection W :=
  scsReflection_of_submodels h.ad fun _ hE hn _ hD => exists_goodTree_submodel h hE hn hD

/-- **Theorem 8.1** (`thm:8.1`) (Woodin). Under `AD⁺` the pointclass `Σ²₁` has the scale property,
and every nonempty lightface `Σ²₁` collection of sets of reals has a lightface `Δ²₁` member.

This is Lemma 8.2 with the reflection hypothesis from `scsReflection_of_adPlus`. -/
theorem theorem8_1 (h : ADPlus W) : ScaleProperty (∅ : W) ∧
    ∀ S : W → Prop, Sigma21Coll ∅ S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 ∅ B :=
  lemma8_2 h (scsReflection_of_adPlus h)

end DerivedModel
