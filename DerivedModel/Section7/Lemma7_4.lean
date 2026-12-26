module

public import DerivedModel.Section7.Lemma7_4Star

/-!
# Reflection of `Σ²₁` facts from the derived model

Lemma 7.4 and Corollary 7.8 of J. R. Steel, *The derived model theorem*: a set of reals of the derived
model with a first order property over `(HC*, ∈, A*)` reflects to a set in `Hom_{<λ}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

/-- **Lemma 7.4** (`lem:7.4`). Let `A ∈ Hom_{<l}` of `V[G ↾ α]`, `α < l`, and let `φ` be a sentence with two
additional predicate symbols. If `(HC*, ∈, A*, B) ⊨ φ` for some `B ⊆ ℝ*` in `L(ℝ*, Hom*)`, then
`(HC, ∈, A, B) ⊨ φ` in `V[G ↾ α]` for some `B ∈ Hom_{<l}` of `V[G ↾ α]`. -/
theorem lemma7_4 (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) {A' : DerivedM G} (hA' : IsStar h A A')
    (φ : (LP 2).BoundedFormula Empty 0)
    (hB : ∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSat ![A', B] φ ![]) :
    ∃ B, B ∈ HomLt (K.chkEmb l) (omega : K.Ext) ∧ HCSat ![A, B] φ ![] := by
  sorry

/-- **Corollary 7.8** (`cor:7.8`). If `A ∈ Hom*` and there is a `B ⊆ ℝ*` in `L(ℝ*, Hom*)` with
`(HC*, ∈, A, B) ⊨ φ`, then there is such a set in `Hom*`. -/
theorem corollary7_8 (hl : IsLimWoodin l) (G : Generic (levyCol l)) {A : DerivedM G}
    (hA : (A : G.Ext) ∈ Homstar G) (φ : (LP 2).BoundedFormula Empty 0)
    (hB : ∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSat ![A, B] φ ![]) :
    ∃ B : DerivedM G, (B : G.Ext) ∈ Homstar G ∧ HCSat ![A, B] φ ![] := by
  obtain ⟨α, hα, K, h, A₀, hA₀, hA'⟩ := (mem_Homstar_iff_exists_isStar hl _).1 hA
  obtain ⟨B₀, hB₀, h1⟩ := lemma7_4 hl hα h hA₀ hA' φ hB
  obtain ⟨B', hB', h2⟩ := exists_isStar hl hα h hB₀
  exact ⟨B', hB', (hcSat_isStar_pair hl hα h hA' h2 φ ![] ![] fun i => i.elim0).1 h1⟩

end DerivedModel
