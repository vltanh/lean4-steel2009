module

public import DerivedModel.Section7.Reflection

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

/-- For every `A ∈ Hom_{<l}` of `V[G ↾ α]` the set `A*` exists, and it belongs to `Hom*`. -/
theorem exists_isStar (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) :
    ∃ A' : DerivedM G, (A' : G.Ext) ∈ Homstar G ∧ IsStar h A A' := by
  have hA' := hA
  rw [homLt_eq_uBk (hl.ext (sizeLt_levyCol hl hα) K)] at hA'
  obtain ⟨Y, T, h1, h2⟩ := mem_UBk.1 hA'
  have h3 : proj (h.emb T) (h.emb Y) ∩ Rstar G ∈ Homstar G :=
    (mem_Homstar hl.1.1 G).2 ⟨α, hα, K, h, Y, T, h1, rfl⟩
  exact ⟨⟨_, (inL_right _ _).mem h3⟩, h3, Y, T, h1, h2, rfl⟩

/-- Lemma 7.3 for two sets: the structure `(HC, ∈, A, B)` of `V[G ↾ α]` is an elementary substructure of
`(HC*, ∈, A*, B*)`. -/
theorem hcSat_isStar_pair (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A B : K.Ext}
    {A' B' : DerivedM G} (hA : IsStar h A A') (hB : IsStar h B B') {n : ℕ}
    (φ : (LP 2).BoundedFormula Empty n) (c : Fin n → HC K.Ext) (c' : Fin n → HC (DerivedM G))
    (hc : ∀ i, ((c' i).1 : G.Ext) = h.emb (c i).1) : HCSat ![A, B] φ c ↔ HCSat ![A', B'] φ c' := by
  obtain ⟨Y, T, hT, rfl, h1⟩ := hA
  obtain ⟨Z, U, hU, rfl, h2⟩ := hB
  have h3 := hcSat_star_iff hl (B := ![A', B']) φ hα h (Y := ![Y, Z]) (T := ![T, U])
    (Fin.forall_fin_two.2 ⟨hT, hU⟩) (Fin.forall_fin_two.2 ⟨h1, h2⟩) c c' hc
  rwa [show (fun i => proj (![T, U] i) (![Y, Z] i)) = ![proj T Y, proj U Z] from funext
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at h3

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
