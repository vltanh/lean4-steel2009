module

public import DerivedModel.Section7.Reflection

/-!
# The sets `A*`

For `A ∈ Hom_{<λ}` of `V[G ↾ α]` the set `A*` of Section 7 of J. R. Steel, *The derived model theorem*, exists and
belongs to `Hom*` (`exists_isStar`), and Lemma 7.3 holds for two sets (`hcSat_isStar_pair`).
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

end DerivedModel
