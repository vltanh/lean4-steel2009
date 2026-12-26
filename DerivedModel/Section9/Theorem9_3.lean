module

public import DerivedModel.Section9.Theorem9_1
public import DerivedModel.Section9.Theorem9_3Definable

/-!
# Derived models of `AD_ℝ`

Theorem 9.3 of J. R. Steel, *The derived model theorem*, with Corollary 9.5 and the consistency of
`AD_ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- The set `Hom*`, as an element of the derived model. -/
noncomputable def homstarM (G : Generic (levyCol l)) : DerivedM G := ⟨Homstar G, inL_right _ _⟩

/-- In the derived model, `Hom*` is the set of the Suslin and co-Suslin sets of reals. -/
theorem mem_homstarM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (A : DerivedM G) :
    A ∈ homstarM G ↔ A ⊆ Rl (DerivedM G) ∧ SCS A := by
  refine ((theorem7_1 hl G).2 A).trans ⟨?_, fun h => ⟨A, rfl, h⟩⟩
  rintro ⟨B, hB, h⟩
  obtain rfl := Subtype.ext hB
  exact h

/-- The derived model is `L(ℝ*, Hom*)` in its own sense. -/
theorem inL_homstarM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (z : DerivedM G) :
    InL (opair (Rl (DerivedM G)) (homstarM G)) z := by
  have h1 : opair (Rl (DerivedM G)) (homstarM G) = InL.base (opair (Rstar G) (Homstar G)) :=
    Subtype.ext (((InL.emb (opair (Rstar G) (Homstar G))).map_opair _ _).trans
      (congrArg (opair · _) (coe_Rl_derivedM hl G)))
  rw [h1]; exact InL.forall_base _ z

/-- The derived model satisfies `AD_ℝ` if and only if all its sets of reals are in `Hom*`.
(`text:adr-iff`) -/
theorem adr_derivedM_iff (hl : IsLimWoodin l) (G : Generic (levyCol l)) : ADR (DerivedM G) ↔
    ∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G := by
  rw [adr_iff_suslin (theorem7_1 hl G).1]
  refine ⟨fun h A hA => (mem_homstarM hl G A).2 ⟨hA, h A hA, h _ fun x hx => (mem_sdiff.1 hx).1⟩,
    fun h A hA => ((mem_homstarM hl G A).1 (h A hA)).2.1⟩

/-- If a set `B` of reals of the derived model is not in `Hom*`, then every set in `Hom*` is Wadge
reducible to `B` in the derived model, and `L(ℝ*, Hom*) = L(B, ℝ*)`. (`text:homstar-initial`) -/
theorem derivedM_eq_inL (hl : IsLimWoodin l) (G : Generic (levyCol l)) {B : DerivedM G}
    (hB : B ⊆ Rl (DerivedM G)) (hB' : (B : G.Ext) ∉ Homstar G) :
    (∀ A : DerivedM G, (A : G.Ext) ∈ Homstar G → WLe A B) ∧
      ∀ x : DerivedM G, InL (opair B (Rl (DerivedM G))) x :=
  have h := (theorem7_1 hl G).1
  ⟨fun _ hA => (wLe_of_not_scs (mem_homstarM hl G) h.ad hB hB' hA).1,
    inL_of_not_scs (mem_homstarM hl G) h.ad h.dc (inL_homstarM hl G) hB hB'⟩

/-- **Corollary 9.5** (`cor:9.5`). In a derived model `L(ℝ*, Hom*)` every set of reals is in `Hom*`
if and only if for every `A ∈ Hom*`, every `Σ²₁(A)` set of reals is in `Hom*`. -/
theorem corollary9_5 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    (∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G) ↔
      ∀ A U : DerivedM G, (A : G.Ext) ∈ Homstar G → IsSigma21 A U → (U : G.Ext) ∈ Homstar G :=
  scs_iff_sigma21 (mem_homstarM hl G) (theorem7_1 hl G).1.ad (theorem7_1 hl G).1.dc (inL_homstarM hl G)

/-- **Theorem 9.3** (`thm:9.3`) (Woodin). Let `l` be a limit of Woodin cardinals and of `<l`-strong
cardinals. In a derived model `L(ℝ*, Hom*)` at `l` every set of reals is in `Hom*`, so `L(ℝ*, Hom*)`
satisfies `AD_ℝ`. -/
theorem theorem9_3 (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    (G : Generic (levyCol l)) :
    (∀ A : DerivedM G, A ⊆ Rl (DerivedM G) → (A : G.Ext) ∈ Homstar G) ∧ ADR (DerivedM G) := by
  sorry

/-- The consistency consequence of Theorem 9.3: a countable model of ZFC with a limit of Woodin
cardinals and of `<l`-strong cardinals gives a countable model of `ZF + AD_ℝ`.
(`text:consistency-adr`) -/
theorem exists_model_adr (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZF W), Countable W ∧ ADR W := by
  sorry

end DerivedModel
