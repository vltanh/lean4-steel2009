module

public import DerivedModel.Section8.Lemma8_3Scale

/-!
# Unions of projections of ordinal definable trees

This file supports the form of Lemma 8.2 of J. R. Steel, *The derived model theorem*, for `Σ²₁(A)`.
If a set `U` of reals is ordinal definable from `p`, and each of its elements is in `p[T] ⊆ U` for
some tree `T` on some `ω × δ` that is ordinal definable from `p`, then `U` is the projection of one
such tree (`exists_isOD_tree_of_local`): the amalgamation of all these trees, which are given by
triples of ordinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The tree on `ω × δ` that `(α, ξ, m)` defines from `p` if its projection is a subset of `U`, and
the empty tree if not. -/
noncomputable def odLeaf (p U δ α ξ m : V) : V :=
  sep (odc p α ξ m) fun _ => IsTreeOn (odc p α ξ m) δ ∧ proj (odc p α ξ m) δ ⊆ U

/-- The amalgamation of the trees `odLeaf` for the data below `γ`. -/
noncomputable def odAm (p U γ : V) : V :=
  amalg γ fun δ => amalg γ fun α => amalg γ fun ξ => amalg γ fun m => odLeaf p U δ α ξ m

end Defs

theorem ut_odLeaf : UT fun (A : ZModel.{u}) (c : Fin 6 → A) =>
    odLeaf (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  unfold odLeaf; prove_up

@[defnu] protected theorem UT.odLeaf {n : ℕ} {f g h k i j : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g)
    (hh : UT h) (hk : UT k) (hi : UT i) (hj : UT j) :
    UT fun A c => odLeaf (f A c) (g A c) (h A c) (k A c) (i A c) (j A c) :=
  ut_odLeaf.subst (t := ![f, g, h, k, i, j]) fun i => by fin_cases i <;> assumption

theorem ut_odAm : UT fun (A : ZModel.{u}) (c : Fin 3 → A) => odAm (c 0) (c 1) (c 2) := by
  unfold odAm amalg iniTree; prove_up

section Union

variable {V : Type u} [L.Structure V] [IsZF V] {p U T T' Y Y' γ δ α ξ m x : V}

theorem isOD_odAm (hU : IsOD p U) (hγ : IsOrd γ) : IsOD p (odAm p U γ) :=
  .of_UT (f := fun _ c => odAm (c 0) (c 1) (c 2)) ut_odAm (c := ![p, U, γ]) fun i => by
    fin_cases i
    exacts [.self p, hU, .ord hγ]

@[defn] protected theorem DT.odLeaf {n : ℕ} {f g h k i j : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) (hh : DT h)
    (hk : DT k) (hi : DT i) (hj : DT j) :
    DT fun c => odLeaf (f c) (g c) (h c) (k c) (i c) (j c) := by
      unfold DerivedModel.odLeaf; prove_def

theorem isTreeOn_odAm : IsTreeOn (odAm p U γ) γ :=
    isTreeOn_amalg (by unfold amalg iniTree; prove_def)

theorem mem_proj_odAm : x ∈ proj (odAm p U γ) γ ↔ ∃ δ, δ ∈ γ ∧ ∃ α, α ∈ γ ∧ ∃ ξ, ξ ∈ γ ∧
    ∃ m, m ∈ γ ∧
    x ∈ proj (odLeaf p U δ α ξ m) γ := by
  rw [odAm, mem_proj_amalg (by unfold amalg iniTree; prove_def)]
  refine exists_congr fun δ => and_congr_right fun _ => ?_
  rw [mem_proj_amalg (by unfold amalg iniTree; prove_def)]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  rw [mem_proj_amalg (by unfold amalg iniTree; prove_def)]
  refine exists_congr fun ξ => and_congr_right fun _ => ?_
  rw [mem_proj_amalg (by prove_def)]

theorem mem_odLeaf {z : V} : z ∈ odLeaf p U δ α ξ m ↔
    z ∈ odc p α ξ m ∧ IsTreeOn (odc p α ξ m) δ ∧ proj (odc p α ξ m) δ ⊆ U := mem_sep

/-- **Unions of projections of ordinal definable trees.** Let `U` be ordinal definable from `p`, and
suppose that every `x ∈ U` is in `p[T] ⊆ U` for some tree `T` on some `ω × δ` that is ordinal
definable from `p`. Then `U` is the projection of a tree on some `ω × γ` that is ordinal definable
from `p`. -/
theorem exists_isOD_tree_of_local (hU : IsOD p U) (h : ∀ x, x ∈ U → ∃ δ T, IsOrd δ ∧
    IsTreeOn T δ ∧ IsOD p T ∧
    x ∈ proj T δ ∧ proj T δ ⊆ U) : ∃ γ T, IsOrd γ ∧ IsTreeOn T γ ∧ U = proj T γ ∧ IsOD p T := by
  obtain ⟨b, hb⟩ := exists_collection (F := fun x y => IsOrd y ∧ ∃ δ, δ ∈ y ∧ ∃ α, α ∈ y ∧
    ∃ ξ, ξ ∈ y ∧ ∃ m, m ∈ y ∧
    x ∈ proj (odc p α ξ m) δ ∧ IsTreeOn (odc p α ξ m) δ ∧ proj (odc p α ξ m) δ ⊆ U) U fun x hx => by
      obtain ⟨δ, T, hδ, hT, hTo, hxT, hTU⟩ := h x hx
      obtain ⟨α, ξ, m, hα, hξ, hm, rfl⟩ := hTo.exists_odc
      have hmo := isOrd_omega.mem hm
      have hy := (hδ.union hα).union (hξ.union hmo)
      have hz : ∀ {z}, IsOrd z → z ⊆ δ ∪ α ∪ (ξ ∪ m) → z ∈ succ (δ ∪ α ∪ (ξ ∪ m)) := fun hz h =>
        (hz.mem_succ_iff hy).2 h
      exact ⟨_, hy.succ, δ, hz hδ fun z h => by
        simp [mem_union, h], α, hz hα fun z h => by simp [mem_union, h],
        ξ, hz hξ fun z h => by simp [mem_union, h], m, hz hmo fun z h => by
          simp [mem_union, h], hxT, hT, hTU⟩
  have hγ : IsOrd (SetModel.sUnion (sep b IsOrd)) := isOrd_sUnion fun y hy => ((mem_sep).1 hy).2
  have hyγ : ∀ {y}, y ∈ b → IsOrd y → y ⊆ SetModel.sUnion (sep b IsOrd) := fun hy hyo z hz =>
    mem_sUnion.2 ⟨_, (mem_sep).2 ⟨hy, hyo⟩, hz⟩
  refine ⟨_, _, hγ, isTreeOn_odAm (p := p) (U := U), SetModel.ext fun x =>
    ⟨fun hx => ?_, fun hx => ?_⟩, isOD_odAm hU hγ⟩
  · obtain ⟨y, hy, hyo, δ, hδ, α, hα, ξ, hξ, m, hm, hxT, hT, hTU⟩ := hb x hx
    have h1 := hyγ hy hyo
    refine mem_proj_odAm.2 ⟨δ, h1 _ hδ, α, h1 _ hα, ξ, h1 _ hξ, m, h1 _ hm, ?_⟩
    rw [show odLeaf p U δ α ξ m = odc p α ξ m from SetModel.ext fun z =>
      mem_odLeaf.trans (and_iff_left ⟨hT, hTU⟩)]
    exact (hT.mono_proj (hγ.1 _ (h1 _ hδ))).2.symm ▸ hxT
  · obtain ⟨δ, -, α, -, ξ, -, m, -, hx⟩ := mem_proj_odAm.1 hx
    obtain ⟨-, b', hb'⟩ := mem_proj.1 hx
    obtain ⟨-, hT, hTU⟩ := mem_odLeaf.1 (hb'.2 ∅ empty_mem_omega)
    rw [show odLeaf p U δ α ξ m = odc p α ξ m from SetModel.ext fun z =>
      mem_odLeaf.trans (and_iff_left ⟨hT, hTU⟩)] at hx
    exact hTU x (hT.proj_subset x hx)

end Union

end DerivedModel
