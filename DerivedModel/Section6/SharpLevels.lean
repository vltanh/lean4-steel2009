module

public import DerivedModel.Basic.SharpExistenceLevels
public import DerivedModel.Section6.Indiscernibles

/-!
# Elementary levels below a measurable cardinal

Let `U` be a normal ultrafilter on `κ` and `X ∈ V_κ`. The set of the ordinals `δ < κ` such that
`L_δ(X)` is an elementary submodel of `L_κ(X)` and a model of ZF belongs to `U`
(`IsNrm.elem_levels_mem`). Elementarity is for all formulas of the model `V`, given by their codes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ U X δ : V}

namespace IsNrm

/-- The set of the ordinals `δ` that are closed under `ξ ↦ ξ + 1` and contain `ω`. -/
theorem isLim_mem (h : IsNrm κ U) : sep κ (fun δ => IsLim δ ∧ omega ∈ δ) ∈ U := by
  have hκ := h.inacc.isLim
  have h1 := h.closed_mem (f := lam κ SetModel.succ) fun ξ hξ => by
    rw [app_lam hξ]; exact hκ.2.2 ξ hξ
  refine h.sep_mem (h.inter_mem h1 (h.gt _ h.inacc.2.1)) fun δ hδ hδκ => ?_
  obtain ⟨h2, h3⟩ := mem_inter.1 hδ
  have h4 := ((mem_sep).1 h3).2
  refine ⟨⟨h.isOrd.mem hδκ, ⟨_, h4⟩, fun ξ hξ => ?_⟩, h4⟩
  have h5 := ((mem_sep).1 h2).2 ξ hξ
  rwa [app_lam (h.isOrd.trans hξ hδκ)] at h5

/-- Let `P` be a definable relation. For almost all `δ`, if `P(x, y)` holds for some `y ∈ L_κ(X)`,
where `x` is a parameter in a level below `δ`, then it holds for some `y ∈ L_δ(X)`. -/
theorem level_closed_mem (h : IsNrm κ U) (hX : X ∈ Vs κ) {P : V → V → Prop}
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep κ (fun δ => ∀ β, β ∈ δ → ∀ x, x ∈ lvPar X β → (∃ y, y ∈ Lv X κ ∧ P x y) →
      ∃ y, y ∈ Lv X δ ∧ P x y) ∈ U := by
  have hκ := h.inacc
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  have h1 : ∀ β, β ∈ κ → ∃ γ, γ ∈ κ ∧ ∀ x, x ∈ lvPar X β → (∃ y, y ∈ Lv X κ ∧ P x y) →
      ∃ y, y ∈ Lv X γ ∧ P x y := fun β hβ => hκ.exists_level (hκ.sizeLt_of_mem (by
    have h2 := hκ.Lv_mem_Vs hX hβ
    exact prod_mem_Vs hκ.isLim (Vs_mem_Vs hκ.isLim hκ.2.1)
      (prod_mem_Vs hκ.isLim (FinSeq_mem_Vs hκ.isLim hκ.2.1 h2) h2))) hP
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun β γ => γ ∈ κ ∧ ∀ x, x ∈ lvPar X β →
    (∃ y, y ∈ Lv X κ ∧ P x y) → ∃ y, y ∈ Lv X γ ∧ P x y) κ h1
  refine h.sep_mem (h.closed_mem fun ξ hξ => (hf ξ hξ).1) fun δ hδ hδκ β hβ x hx hy => ?_
  obtain ⟨y, hy, h2⟩ := (hf β (h.isOrd.trans hβ hδκ)).2 x hx hy
  exact ⟨y, Lv_mono ((h.isOrd.mem hδκ).1 _ (((mem_sep).1 hδ).2 β hβ)) _ hy, h2⟩

/-- **Elementary levels.** For almost all `δ` the level `L_δ(X)` is a model of ZF and an elementary
submodel of `L_κ(X)`, for all formulas of the model `V`. -/
theorem elem_levels_mem (h : IsNrm κ U) (hX : X ∈ Vs κ) :
    sep κ (fun δ => IsZFs (Lv X δ) ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X δ) →
      (s ∈ Sat (Lv X δ) c ↔ s ∈ Sat (Lv X κ) c)) ∈ U := by
  have h1 := h.level_closed_mem hX (P := fun x y => snoc (pfst (psnd x)) y ∉ Sat (Lv X κ) (pfst x))
  have h2 := h.level_closed_mem hX (P := fun x y => y = psnd (psnd x) ∩ lvDef (Lv X κ) x)
  have h3 := h.level_closed_mem hX
    (P := fun x y => ∀ z, z ∈ psnd (psnd x) → ∃ w, w ∈ y ∧ opair z w ∈ lvDef (Lv X κ) x)
  have h4 := h.level_closed_mem hX (P := fun x y => y = sep (Lv X κ) fun z => z ⊆ psnd (psnd x))
  refine h.sep_mem (h.inter_mem h.isLim_mem (h.inter_mem (h.inter_mem h1 h2) (h.inter_mem h3 h4)))
    fun δ hδ hδκ => ?_
  obtain ⟨h0, h5⟩ := mem_inter.1 hδ
  obtain ⟨h5, h6⟩ := mem_inter.1 h5
  obtain ⟨h1, h2⟩ := mem_inter.1 h5
  obtain ⟨h3, h4⟩ := mem_inter.1 h6
  obtain ⟨hl, hω⟩ := ((mem_sep).1 h0).2
  have h1 := ((mem_sep).1 h1).2
  exact ⟨isZFs_Lv_of_closed h.isOrd (h.inacc.isZFs_Lv hX) hδκ hl hω h1 ((mem_sep).1 h2).2 ((mem_sep).1 h3).2
    ((mem_sep).1 h4).2, mem_Sat_Lv_iff_of_closed h.isOrd hδκ hl h1⟩

end IsNrm

end DerivedModel
