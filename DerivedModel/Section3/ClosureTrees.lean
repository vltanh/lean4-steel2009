module

public import DerivedModel.Section2.MartinSolovay
public import DerivedModel.Section2.AbsComplFormula

/-!
# Projections of trees in small generic extensions

Lemmas for Section 3 of J. R. Steel, *The derived model theorem*.

* `exists_trivial_generic`: every model of ZFC is the extension of itself by a poset with one
  condition.
* `AbsCompl.ground`: `κ`-absolute complements, `1 < κ`, project to complementary sets in `V`.
  `AbsCompl.symm`, `AbsCompl.mono`.
* `projM_eq_ext`: Lemma 3.5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A model of ZFC is the extension of itself by a poset with one condition. -/
theorem exists_trivial_generic : ∃ (ℙ : ForcingNotion V) (G : Generic ℙ) (e : G.Ext ≃[L] V),
    ℙ.P = upair ∅ ∅ ∧ ∀ x, e (G.chkEmb x) = x := by
  let ℙ : ForcingNotion V :=
    ⟨upair ∅ ∅, prod (upair ∅ ∅) (upair ∅ ∅),
      ⟨⟨∅, by simp⟩, fun p hp => ⟨hp, hp, opair_mem_prod.2 ⟨hp, hp⟩⟩, fun p q r h1 h2 =>
        ⟨h1.1, h2.2.1, opair_mem_prod.2 ⟨h1.1, h2.2.1⟩⟩⟩⟩
  have h0 : ∀ p, p ∈ ℙ.P ↔ p = ∅ := fun p => by change p ∈ upair (∅ : V) ∅ ↔ _; simp
  let G : Generic ℙ :=
    { carrier := {p | p = ∅}
      mem_P := fun h => (h0 _).2 h
      up := fun _ h => (h0 _).1 h.2.1
      dir := by
        rintro p q rfl rfl
        exact ⟨∅, rfl, ℙ.isPoset.refl ((h0 _).2 rfl), ℙ.isPoset.refl ((h0 _).2 rfl)⟩
      meets := fun D hD => by
        obtain ⟨d, hd, h⟩ := hD ∅ ((h0 _).2 rfl)
        exact ⟨d, hd, (h0 _).1 h.1⟩ }
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := G) (W := V) (i := id)
      ⟨fun _ _ => Iff.rfl, fun _ w _ => ⟨w, rfl⟩, upair ∅ ∅, fun w => by
    constructor
    · intro hw
      exact ⟨∅, rfl, by simpa using hw⟩
    · rintro ⟨p, hp, rfl⟩
      exact G.mem_P hp, fun N _ hN _ _ w => hN w⟩
  exact ⟨ℙ, G, e, rfl, he⟩

variable {κ κ' X Y Z Z₁ Z₂ T U : V}

theorem AbsCompl.mono (h : AbsCompl κ X Y Z T U) (hκ : κ' ⊆ κ) : AbsCompl κ' X Y Z T U :=
  ⟨h.left, h.right, fun ℙ ⟨α, hα, h1⟩ G => h.generic ℙ ⟨α, hκ α hα, h1⟩ G⟩

theorem projM_subset {V : Type u} [L.Structure V] [IsZF V] {T X Y : V} :
    projM T X Y ⊆ funcs omega X := fun _ h => mem_funcs.2 (mem_projM.1 h).1

theorem sdiff_sdiff_of_subset {V : Type u} [L.Structure V] [IsZF V] {A B : V} (h : A ⊆ B) :
    B \ (B \ A) = A := SetModel.ext fun x => by
  rw [mem_sdiff, mem_sdiff]
  exact ⟨fun h1 => by_contra fun h2 => h1.2 ⟨h1.1, h2⟩, fun h1 => ⟨h x h1, fun h2 => h2.2 h1⟩⟩

theorem AbsCompl.symm (h : AbsCompl κ X Y Z T U) : AbsCompl κ X Z Y U T :=
  ⟨h.right, h.left, fun ℙ hℙ G => by
    rw [h.generic ℙ hℙ G, sdiff_sdiff_of_subset projM_subset]⟩

/-- Absolute complements project to complementary sets in `V`. -/
theorem AbsCompl.ground (h : AbsCompl κ X Y Z T U) (hκ : SizeLt (upair ∅ ∅) κ) :
    projM T X Y = funcs omega X \ projM U X Z := by
  obtain ⟨ℙ, G, e, hP, he⟩ := exists_trivial_generic (V := V)
  have h2 : ComplProj (G.chkEmb X) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U) :=
    h.generic ℙ (hP ▸ hκ) G
  have h3 := (UP.complProj.map_iff e.toElementaryEmbedding
    ![G.chkEmb X, G.chkEmb Y, G.chkEmb Z, G.chkEmb T, G.chkEmb U]).2 h2
  change ComplProj (e (G.chkEmb X)) (e (G.chkEmb Y)) (e (G.chkEmb Z)) (e (G.chkEmb T))
    (e (G.chkEmb U)) at h3
  rwa [he, he, he, he, he] at h3

/-- The size of a poset is at least one. -/
theorem sizeLt_one {ℙ : ForcingNotion V} (h : SizeLt ℙ.P κ) : SizeLt (upair ∅ ∅) κ := by
  obtain ⟨p, hp⟩ := ℙ.isPoset.1
  exact .mono (leC_of (F := fun _ => p) (fun _ _ => hp) fun a b ha hb _ => by
    rw [mem_upair, or_self] at ha hb; rw [ha, hb]) h

/-- **Lemma 3.5** (`lem:3.5`). Two `κ`-absolutely complemented trees with the same projection in `V`
have the same projection in every `<κ`-generic extension. -/
theorem projM_eq_ext {Z₃ Z₄ R S : V} (h : AbsCompl κ X Z₁ Z₂ T U) (h' : AbsCompl κ X Z₃ Z₄ R S)
    (hp : projM T X Z₁ = projM R X Z₃) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P κ) (G : Generic ℙ) :
    projM (G.chkEmb T) (G.chkEmb X) (G.chkEmb Z₁) =
      projM (G.chkEmb R) (G.chkEmb X) (G.chkEmb Z₃) := by
  have key : ∀ {Z₁ Z₂ Z₃ Z₄ T U R S : V}, AbsCompl κ X Z₁ Z₂ T U → AbsCompl κ X Z₃ Z₄ R S →
      projM T X Z₁ = projM R X Z₃ → projM (G.chkEmb T) (G.chkEmb X) (G.chkEmb Z₁) ⊆
        projM (G.chkEmb R) (G.chkEmb X) (G.chkEmb Z₃) := fun h h' hp x hx => by
    have h1 := h'.ground (sizeLt_one hℙ)
    rw [h'.generic ℙ hℙ G]
    refine mem_sdiff.2 ⟨projM_subset _ hx, projM_disjoint_ext h.left h'.right (fun y hy hy' => ?_) G
      x hx⟩
    rw [hp, h1] at hy
    exact (mem_sdiff.1 hy).2 hy'
  exact SetModel.ext fun x => ⟨fun hx => key h h' hp x hx, fun hx => key h' h hp.symm x hx⟩

end DerivedModel
