module

public import DerivedModel.Section8.Lemma8_3ScaleTree

/-!
# Scales from ordinal definable trees

Lemma 8.3 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {A κ : W}

/-- **From trees with bounded witnesses to the scale property of `Σ²₁(A)`** (`lem:8.3-bounded`).
Assume `AD` and dependent choice for the reals, and let `A` be a set of reals. Suppose that whenever
`(HC, ∈, A, C) ⊨ φ[x]` for some set `C` of reals, there are a tree `T` on some `ω × κ` with `x ∈
p[T]` that is ordinal definable from `A` in some `L(B, ℝ)`, and an image `F` of the reals, such that
every `y ∈ p[T]` has a set `C ∈ F` of reals with `(HC, ∈, A, C) ⊨ φ[y]`. Then `Σ²₁(A)` has the scale
property.

Departure from the paper: the paper asks only for `p[T] ⊆ U`. The family `F` is what allows one set
of reals to witness this inclusion, which the comparison of the norms of two reals requires. -/
theorem scaleProperty_of_bounded_trees (h : AD W) (hdc : DCon (Rl W)) (hA : A ⊆ Rl W)
    (hT : ∀ (φ : (LP 2).BoundedFormula Empty 1) (x : W), x ∈ Rl W →
      (∃ C, C ⊆ Rl W ∧ HCSatR ![A, C] φ ![x]) →
        ∃ κ T B F : W, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧ B ⊆ Rl W ∧ ODIn B A T ∧ IsImR F ∧
          ∀ y, y ∈ proj T κ → ∃ C, C ∈ F ∧ C ⊆ Rl W ∧ HCSatR ![A, C] φ ![y]) :
    ScaleProperty A := by
  rintro U ⟨φ, hφ⟩
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  have hU : U = proj (scTree φ θ A) θ := SetModel.ext fun x => by
    rw [hφ x]
    constructor
    · rintro ⟨hx, h1⟩
      obtain ⟨κ, T, B, F, hκ, hT1, hxT, hB, hBT, hF, hw⟩ := hT φ x hx h1
      obtain ⟨μ, η, β, α, ξ, m, T', hμ, hη, hβ, h2, h3⟩ :=
        exists_isLeaf h hdc hθ hA hκ hT1 hxT hB hBT hF hw
      exact h3.mem_proj_scTree (h.isWadgeWo hdc) hθ hμ hη hβ h2
    · exact exists_of_mem_proj_scTree (h.isWadgeWo hdc) hA
  exact hU ▸ hasScale21_proj_scTree h hdc hθ hA

/-- **Lemma 8.3** (`lem:8.3`) (Woodin). Assume `AD` and dependent choice for the reals, and suppose
that for each formula `φ` one set `B` of reals bounds the witnesses: every real `x` with `(HC, ∈, ∅,
C) ⊨ φ[x]` for some set `C` of reals has such a set `C` that is at most `B` in the Wadge order. The
pointclass `Σ²₁` has the scale property if and only if for every `Σ²₁` set `U` and every `x ∈ U`
there is a tree `T` on some `ω × κ` with `x ∈ p[T] ⊆ U` that is ordinal definable in `L(A, ℝ)` for
some set `A` of reals.

The paper states the lemma under `AD` and dependent choice for the reals alone. Both directions of
its proof need the bound: the relation of a `Σ²₁` scale has to be ordinal definable in one `L(A,
ℝ)`, and one set of reals has to witness the inclusion `p[T] ⊆ U`. The bound exists if `Θ` is
regular (`lemma8_3_of_regular`). Under `AD⁺` the equivalence holds for every `Θ`
(`lemma8_3_adPlus`). Under `AD` and dependent choice for the reals alone the bound follows if the
boldface pointclasses `Σ²₁(A)` are closed under quantifiers over the reals. This is open in general:
it is question (18) at the end of P. B. Larson, *Extensions of the Axiom of Determinacy*. -/
theorem lemma8_3 (h : AD W) (hdc : DCon (Rl W))
    (hb : ∀ φ : (LP 2).BoundedFormula Empty 1, ∃ B : W, B ⊆ Rl W ∧ ∀ x, x ∈ Rl W →
      (∃ C, C ⊆ Rl W ∧ HCSatR ![∅, C] φ ![x]) →
        ∃ C, C ⊆ Rl W ∧ WLe C B ∧ HCSatR ![∅, C] φ ![x]) :
    ScaleProperty (∅ : W) ↔
      ∀ U : W, IsSigma21 ∅ U → ∀ x, x ∈ U → ∃ κ T A, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧
        proj T κ ⊆ U ∧ A ⊆ Rl W ∧ ODIn A ∅ T := by
  have h0 : (∅ : W) ⊆ Rl W := fun _ h => (notMem_empty _ h).elim
  constructor
  · intro hsp U hU x hx
    obtain ⟨ψ, hψ, ⟨φ, hφ⟩, -⟩ := hsp U hU
    obtain ⟨B, hB, h1⟩ := hb φ
    have h2 : ODIn B ∅ (leStar ψ U) :=
      odIn_of_wLe (φ := φ) h hdc h0 hB (InL.ord _ isOrd_empty) fun w =>
        ⟨fun hw => ⟨((hφ w).1 hw).1, h1 w ((hφ w).1 hw).1 ((hφ w).1 hw).2⟩,
          fun ⟨hw, C, hC, _, h3⟩ => (hφ w).2 ⟨hw, C, hC, h3⟩⟩
    obtain ⟨κ, T, hκ, hT, hTU, hTO⟩ := exists_tree_odIn hdc hψ.toIsSemiscale h2
    exact ⟨κ, T, B, hκ, hT, hTU ▸ hx, hTU ▸ Subset.refl _, hB, hTO⟩
  · intro hT
    refine scaleProperty_of_bounded_trees h hdc h0 fun φ x hx hxφ => ?_
    let U : W := sep (Rl W) fun x => ∃ C, C ∈ power (Rl W) ∧ HCV φ (Rl W) ∅ C x
    have hU : ∀ y, y ∈ U ↔ y ∈ Rl W ∧ ∃ C, C ⊆ Rl W ∧ HCSatR ![∅, C] φ ![y] := fun y => by
      rw [mem_sep]
      exact and_congr_right fun hy => exists_congr fun C => by
        rw [mem_power]; exact and_congr_right fun hC => hcV_iff h0 hC hy
    obtain ⟨κ, T, A, hκ, hT1, hxT, hTU, hA, hAT⟩ := hT U ⟨φ, hU⟩ x ((hU x).2 ⟨hx, hxφ⟩)
    obtain ⟨B, hB, h1⟩ := hb φ
    refine ⟨κ, T, A, _, hκ, hT1, hxT, hA, hAT, isImR_wLe hB, fun y hy => ?_⟩
    obtain ⟨h4, h5⟩ := (hU y).1 (hTU y hy)
    obtain ⟨C, hC, h2, h3⟩ := h1 y h4 h5
    exact ⟨C, (mem_sep).2 ⟨mem_power.2 hC, h2⟩, hC, h3⟩

/-- **Lemma 8.3 for regular `Θ`** (`lem:8.3-regular`): the bound for the witnesses in `lemma8_3`
exists if every function from the reals to `Θ` is bounded. -/
theorem lemma8_3_of_regular (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ)
    (hreg : ∀ f, IsFunc f (Rl W) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl W → app f x ∈ β) :
    ScaleProperty (∅ : W) ↔
      ∀ U : W, IsSigma21 ∅ U → ∀ x, x ∈ U → ∃ κ T A, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧
        proj T κ ⊆ U ∧ A ⊆ Rl W ∧ ODIn A ∅ T := by
  have h0 : (∅ : W) ⊆ Rl W := fun _ h => (notMem_empty _ h).elim
  refine lemma8_3 h hdc fun φ => ?_
  let U : W := sep (Rl W) fun x => ∃ C, C ∈ power (Rl W) ∧ HCV φ (Rl W) ∅ C x
  have hU : ∀ y, y ∈ U ↔ y ∈ Rl W ∧ ∃ C, C ⊆ Rl W ∧ HCSatR ![∅, C] φ ![y] := fun y => by
    rw [mem_sep]
    exact and_congr_right fun hy => exists_congr fun C => by
      rw [mem_power]; exact and_congr_right fun hC => hcV_iff h0 hC hy
  obtain ⟨B, hB, h1⟩ := exists_wLe_bound (φ := φ) h hdc hθ hreg h0 fun y hy => (hU y).1 hy
  exact ⟨B, hB, fun x hx hxφ => h1 x ((hU x).2 ⟨hx, hxφ⟩)⟩

/-- The collection of the sets of reals that are ordinal definable in some `L(B, ℝ)` is `Σ²₁`.
(`text:od-sigma21`) -/
theorem sigma21Coll_odIn (h : AD W) (hdc : DCon (Rl W)) :
    Sigma21Coll (∅ : W) fun A => A ⊆ Rl W ∧ ∃ B, B ⊆ Rl W ∧ ODIn B ∅ A := by
  obtain ⟨φ, hφ⟩ := exists_formula_of_s1.{u} (k := 3) (n := 0)
    (Q := fun A c => LvOD (c (Fin.last 1)) ∅ (c (Fin.last 0).castSucc))
      (.lvOD (.var _) .empty (.var _)) 1 2
  have hR : ∀ E : Fin 3 → W, HCSatR E φ (![] : Fin 0 → W) ↔ HCSat E φ ![] := fun E =>
    ⟨fun ⟨c, _, h⟩ => Subsingleton.elim c ![] ▸ h, fun h => ⟨![], fun i => i.elim0, h⟩⟩
  have hQ : ∀ C A : W, C ⊆ Rl W →
    (QIn (fun A c => LvOD (c (Fin.last 1)) ∅ (c (Fin.last 0).castSucc))
      C A (![] : Fin 0 → W) ↔ ODIn C ∅ A) := fun C A hC => by
    rw [odIn_iff hC h hdc]
    constructor
    · rintro ⟨x', A', -, hA, h1⟩
      exact ⟨∅, A', (InL.emb _).map_empty, hA, h1⟩
    · rintro ⟨q', A', hq, hA, h1⟩
      obtain rfl : q' = ∅ := (InL.emb (opair C (Rl W))).inj (hq.trans (InL.emb _).map_empty.symm)
      exact ⟨![], A', fun i => i.elim0, hA, h1⟩
  refine ⟨φ, fun A => and_congr_right fun hA => ?_⟩
  obtain ⟨h1, h2⟩ := hφ ⟨W⟩ A ![] hdc hA fun i => i.elim0
  constructor
  · rintro ⟨B, hB, h3⟩
    obtain ⟨D, hD, h4⟩ := h2 B hB ((hQ B A hB).2 h3)
    exact ⟨D, hD, (hR _).1 (h4 ![∅, A, D] rfl rfl)⟩
  · rintro ⟨D, hD, h3⟩
    exact ⟨D, hD, (hQ D A hD).1 (h1 ![∅, A, D] rfl ((hR _).2 h3))⟩

end DerivedModel
