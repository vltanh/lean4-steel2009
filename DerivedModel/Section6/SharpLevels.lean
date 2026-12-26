module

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

/-- The code of a formula, a finite sequence of parameters and one more parameter in `L_β(X)`. -/
noncomputable def lvPar (X β : V) : V := prod (Vs omega) (prod (FinSeq (Lv X β)) (Lv X β))

@[defn] theorem DT.lvPar {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => lvPar (f c) (g c) := by unfold DerivedModel.lvPar; prove_def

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
  let M := Lv X κ
  have hM : IsZFs M := h.inacc.isZFs_Lv hX
  let D : V → V := fun x => sep M fun z => snoc (pfst (psnd x)) z ∈ Sat M (pfst x)
  have hD : DT fun c : Fin 1 → V => D (c 0) := by prove_def
  have hD' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => D (f c) := fun hf =>
    hD.subst (t := fun _ => _) fun _ => hf
  have h1 := h.level_closed_mem hX (P := fun x y => snoc (pfst (psnd x)) y ∉ Sat M (pfst x))
  have h2 := h.level_closed_mem hX (P := fun x y => y = psnd (psnd x) ∩ D x)
  have h3 := h.level_closed_mem hX (P := fun x y => ∀ z, z ∈ psnd (psnd x) → ∃ w, w ∈ y ∧ opair z w ∈ D x)
  have h4 := h.level_closed_mem hX (P := fun x y => y = sep M fun z => z ⊆ psnd (psnd x))
  refine h.sep_mem (h.inter_mem h.isLim_mem (h.inter_mem (h.inter_mem h1 h2) (h.inter_mem h3 h4)))
    fun δ hδ hδκ => ?_
  obtain ⟨h0, h5⟩ := mem_inter.1 hδ
  obtain ⟨h5, h6⟩ := mem_inter.1 h5
  obtain ⟨h1, h2⟩ := mem_inter.1 h5
  obtain ⟨h3, h4⟩ := mem_inter.1 h6
  obtain ⟨hl, hω⟩ := ((mem_sep).1 h0).2
  have h1 := ((mem_sep).1 h1).2
  have h2 := ((mem_sep).1 h2).2
  have h3 := ((mem_sep).1 h3).2
  have h4 := ((mem_sep).1 h4).2
  have hNM : Lv X δ ⊆ M := Lv_mono (h.isOrd.1 _ hδκ)
  -- the parameters are in a level below `δ`
  have hpar : ∀ {c s a}, c ∈ Vs (omega : V) → s ∈ FinSeq (Lv X δ) → a ∈ Lv X δ →
      ∃ β, β ∈ δ ∧ opair c (opair s a) ∈ lvPar X β := fun {c s a} hc hs ha => by
    obtain ⟨β, hβ, hs⟩ := exists_level_of_FinSeq hl hs
    rw [Lv_lim hl, mem_bigU] at ha
    obtain ⟨γ, hγ, ha⟩ := ha
    exact ⟨β ∪ γ, hl.1.union_mem hβ hγ, opair_mem_prod.2 ⟨hc, opair_mem_prod.2
      ⟨FinSeq_mono (Lv_mono fun z hz => mem_union.2 (.inl hz)) _ hs,
        Lv_mono (fun z hz => mem_union.2 (.inr hz)) _ ha⟩⟩⟩
  have hel : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X δ) →
      (s ∈ Sat (Lv X δ) c ↔ s ∈ Sat M c) := mem_Sat_iff_of_witness hNM fun c hc s hs hy => by
    obtain ⟨β, hβ, hx⟩ := hpar hc hs (self_mem_Lv X δ)
    have h7 := h1 β hβ _ hx
    simp only [pfst_opair, psnd_opair] at h7
    exact h7 hy
  have hlev : ∀ {x y}, x ∈ Lv X δ → y ∈ Lv X δ → ∃ β, β ∈ δ ∧ x ∈ Lv X β ∧ y ∈ Lv X β := fun hx hy => by
    rw [Lv_lim hl, mem_bigU] at hx hy
    obtain ⟨β, hβ, hx⟩ := hx
    obtain ⟨γ, hγ, hy⟩ := hy
    exact ⟨β ∪ γ, hl.1.union_mem hβ hγ, Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hx,
      Lv_mono (fun _ h => mem_union.2 (.inr h)) _ hy⟩
  have hup : ∀ {β x}, β ∈ δ → x ∈ Lv X (succ β) → x ∈ Lv X δ :=
    fun hβ hx => Lv_mono (hl.1.1 _ (hl.2.2 _ hβ)) _ hx
  have hT := isTrans_Lv X δ
  have hz0 : (∅ : V) ∈ Vs (omega : V) := ord_mem_Vs isLim_omega empty_mem_omega
  refine ⟨⟨hT, ⟨omega, ord_subset_Lv X hl.1 _ hω, empty_mem_omega, fun x hx => succ_mem_omega hx⟩,
    fun x y hx hy => ?_, fun x hx => ?_, fun a ha => ?_, fun E hE => ?_⟩, hel⟩
  · obtain ⟨β, hβ, hx, hy⟩ := hlev hx hy
    exact hup hβ (upair_mem_Lv_succ (hl.1.mem hβ) hx hy)
  · obtain ⟨β, hβ, hx, -⟩ := hlev hx hx
    exact hup hβ (sUnion_mem_Lv_succ (hl.1.mem hβ) hx)
  · obtain ⟨β, hβ, hx⟩ := hpar hz0 (empty_mem_FinSeq _) ha
    have h7 := h4 β hβ _ hx
    simp only [psnd_opair] at h7
    obtain ⟨y, hy, rfl⟩ := h7 ⟨_, hM.2.2.2.2.1 a (hNM a ha), rfl⟩
    rwa [show sep (Lv X δ) (fun y => y ⊆ a) = sep M fun z => z ⊆ a from SetModel.ext fun z => by
      rw [mem_sep, mem_sep]
      exact and_congr_left fun hz => ⟨fun h => hNM z h, fun h => hT _ hy z ((mem_sep).2 ⟨h, hz⟩)⟩]
  · obtain ⟨hEδ, c, hc, s, hs, hE⟩ := mem_PDef.1 hE
    have hx : ∀ {a}, D (opair c (opair s a)) = sep M fun z => snoc s z ∈ Sat M c := fun {a} => by
      simp only [D, pfst_opair, psnd_opair]
    have hDM : sep M (fun z => snoc s z ∈ Sat M c) ∈ PDef M := mem_PDef.2
      ⟨fun z hz => ((mem_sep).1 hz).1, c, hc, s, FinSeq_mono hNM _ hs, fun z hz => by
        rw [mem_sep, and_iff_right hz]⟩
    have hED : ∀ z, z ∈ Lv X δ → (z ∈ E ↔ z ∈ sep M fun z => snoc s z ∈ Sat M c) := fun z hz => by
      rw [hE z hz, mem_sep, and_iff_right (hNM z hz), hel c hc _ (snoc_mem_FinSeq hs hz)]
    refine ⟨fun a ha => ?_, fun a ha h7 => ?_⟩
    · obtain ⟨β, hβ, hxp⟩ := hpar hc hs ha
      have h8 := h2 β hβ _ hxp
      simp only [psnd_opair, hx] at h8
      obtain ⟨y, hy, rfl⟩ := h8 ⟨_, (hM.2.2.2.2.2 _ hDM).1 a (hNM a ha), rfl⟩
      rwa [show a ∩ E = a ∩ sep M fun z => snoc s z ∈ Sat M c from SetModel.ext fun z => by
        rw [mem_inter, mem_inter]; exact and_congr_right fun hz => hED z (hT _ ha z hz)]
    · obtain ⟨β, hβ, hxp⟩ := hpar hc hs ha
      have h8 := h3 β hβ _ hxp
      simp only [psnd_opair, hx] at h8
      obtain ⟨y, hy, h9⟩ := h8 ((hM.2.2.2.2.2 _ hDM).2 a (hNM a ha) fun z hz => by
        obtain ⟨w, hw, h10⟩ := h7 z hz
        exact ⟨w, hNM w hw, (hED _ (hEδ _ h10)).1 h10⟩)
      refine ⟨y, hy, fun z hz => ?_⟩
      obtain ⟨w, hw, h10⟩ := h9 z hz
      refine ⟨w, hw, (hED _ ?_).2 h10⟩
      obtain ⟨β, hβ, h11, h12⟩ := hlev (hT _ ha z hz) (hT _ hy w hw)
      have h13 := hl.2.2 β hβ
      exact hup h13 (upair_mem_Lv_succ (hl.1.mem h13) (upair_mem_Lv_succ (hl.1.mem hβ) h11 h11)
        (upair_mem_Lv_succ (hl.1.mem hβ) h11 h12))

end IsNrm

end DerivedModel
