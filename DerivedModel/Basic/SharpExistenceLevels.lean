module

public import DerivedModel.Basic.SharpExistenceSmall

/-!
# Elementary levels of `L(X)` that are models of ZF

* `isZFs_Lv_of_closed`: if `L_κ(X)` is a model of ZF and `δ < κ` is a limit such that witnesses in
  `L_κ(X)`, for parameters below `δ` and the relations that occur in the axioms, are found in
  `L_δ(X)`, then `L_δ(X)` is a model of ZF and an elementary submodel of `L_κ(X)`. Elementarity is
  for all formulas of the model `V`, given by their codes.
* `Sharp.IsAbv.isZFs_Lv`: if `κ` is above `Θ` in the sense of `Sharp.IsAbv`, then `L_κ(X)` is a
  model of ZF. The subsets in `L_κ(X)` of an element of `L_κ(X)` all appear before some `γ < κ`:
  otherwise, for one real `r`, the subsets that are definable from `r` and ordinals appear at
  unboundedly many levels, and `κ` injects into the power set of a small set.
* `Sharp.IsAbv.exists_club_elem`: the ordinals `δ < κ` for which `L_δ(X)` is a model of ZF and an
  elementary submodel of `L_κ(X)` contain a club.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {κ X δ a Y : V}

/-- The code of a formula, a finite sequence of parameters and one more parameter in `L_β(X)`. -/
noncomputable def lvPar (X β : V) : V := prod (Vs omega) (prod (FinSeq (Lv X β)) (Lv X β))

@[defn] theorem DT.lvPar {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => lvPar (f c) (g c) := by unfold DerivedModel.lvPar; prove_def

/-- Witnesses in `L_κ(X)` for the relation `P`, for parameters in the levels below `δ`, are found in
`L_δ(X)`. -/
def LvCl (X κ : V) (P : V → V → Prop) (δ : V) : Prop :=
  ∀ β, β ∈ δ → ∀ x, x ∈ lvPar X β → (∃ y, y ∈ Lv X κ ∧ P x y) → ∃ y, y ∈ Lv X δ ∧ P x y

/-- The subset of `M` that is defined by a formula and a finite sequence of parameters. -/
noncomputable def lvDef (M x : V) : V := sep M fun z => snoc (pfst (psnd x)) z ∈ Sat M (pfst x)

@[defn] theorem DT.lvDef {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => lvDef (f c) (g c) := by unfold DerivedModel.lvDef; prove_def

/-- **Elementary levels.** A level that contains the witnesses for the formulas is an elementary
submodel. -/
theorem mem_Sat_Lv_iff_of_closed (hκ : IsOrd κ) (hδκ : δ ∈ κ) (hl : IsLim δ)
    (h1 : LvCl X κ (fun x y => snoc (pfst (psnd x)) y ∉ Sat (Lv X κ) (pfst x)) δ) :
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X δ) → (s ∈ Sat (Lv X δ) c ↔ s ∈ Sat (Lv X κ) c) :=
  mem_Sat_iff_of_witness (Lv_mono (hκ.1 _ hδκ)) fun c hc s hs hy => by
    obtain ⟨β, hβ, hs⟩ := exists_level_of_FinSeq hl hs
    have h7 := h1 β hβ (opair c (opair s X)) (opair_mem_prod.2 ⟨hc, opair_mem_prod.2 ⟨hs, self_mem_Lv X β⟩⟩)
    simp only [pfst_opair, psnd_opair] at h7
    exact h7 hy

/-- **Levels that are models of ZF.** -/
theorem isZFs_Lv_of_closed (hκ : IsOrd κ) (hM : IsZFs (Lv X κ)) (hδκ : δ ∈ κ) (hl : IsLim δ) (hω : omega ∈ δ)
    (h1 : LvCl X κ (fun x y => snoc (pfst (psnd x)) y ∉ Sat (Lv X κ) (pfst x)) δ)
    (h2 : LvCl X κ (fun x y => y = psnd (psnd x) ∩ lvDef (Lv X κ) x) δ)
    (h3 : LvCl X κ (fun x y => ∀ z, z ∈ psnd (psnd x) → ∃ w, w ∈ y ∧ opair z w ∈ lvDef (Lv X κ) x) δ)
    (h4 : LvCl X κ (fun x y => y = sep (Lv X κ) fun z => z ⊆ psnd (psnd x)) δ) : IsZFs (Lv X δ) := by
  set M := Lv X κ with hMd
  have hel := mem_Sat_Lv_iff_of_closed hκ hδκ hl h1
  have hNM : Lv X δ ⊆ M := Lv_mono (hκ.1 _ hδκ)
  -- the parameters are in a level below `δ`
  have hpar : ∀ {c s a}, c ∈ Vs (omega : V) → s ∈ FinSeq (Lv X δ) → a ∈ Lv X δ →
      ∃ β, β ∈ δ ∧ opair c (opair s a) ∈ lvPar X β := fun {c s a} hc hs ha => by
    obtain ⟨β, hβ, hs⟩ := exists_level_of_FinSeq hl hs
    rw [Lv_lim hl, mem_bigU] at ha
    obtain ⟨γ, hγ, ha⟩ := ha
    exact ⟨β ∪ γ, hl.1.union_mem hβ hγ, opair_mem_prod.2 ⟨hc, opair_mem_prod.2
      ⟨FinSeq_mono (Lv_mono fun z hz => mem_union.2 (.inl hz)) _ hs,
        Lv_mono (fun z hz => mem_union.2 (.inr hz)) _ ha⟩⟩⟩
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
  refine ⟨hT, ⟨omega, ord_subset_Lv X hl.1 _ hω, empty_mem_omega, fun x hx => succ_mem_omega hx⟩,
    fun x y hx hy => ?_, fun x hx => ?_, fun a ha => ?_, fun E hE => ?_⟩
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
    have hx : ∀ {a}, lvDef M (opair c (opair s a)) = sep M fun z => snoc s z ∈ Sat M c := fun {a} => by
      simp only [lvDef, pfst_opair, psnd_opair]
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

namespace Sharp.IsAbv

variable (h : IsAbv X κ)
include h

theorem isLim : IsLim κ := h.small.1.1

theorem sml_lvPar {β : V} (hβ : β ∈ κ) : IsSml κ (lvPar X β) :=
  h.sml_prod (h.sml_of_isImR isImR_Vs_omega) (h.sml_prod (h.sml_FinSeq (h.sml_Lv hβ)) (h.sml_Lv hβ))

theorem mem_level {x : V} (hx : x ∈ Lv X κ) : ∃ β, β ∈ κ ∧ x ∈ Lv X β := by
  rw [Lv_lim h.isLim, mem_bigU] at hx; exact hx

/-- Witnesses in `L_κ(X)` for the elements of a small set are found in one level below `κ`. -/
theorem exists_level (ha : IsSml κ a) {P : V → V → Prop}
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ β, β ∈ κ ∧ ∀ x, x ∈ a → (∃ y, y ∈ Lv X κ ∧ P x y) → ∃ y, y ∈ Lv X β ∧ P x y := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  let Q : V → V → Prop := fun x γ => γ ∈ κ ∧ ((∃ y, y ∈ Lv X κ ∧ P x y) → ∃ y, y ∈ Lv X γ ∧ P x y)
  have h2 : ∀ x, Q x (lst (Q x)) := fun x => by
    have h1 : ∃ γ, Q x γ := by
      by_cases h' : ∃ y, y ∈ Lv X κ ∧ P x y
      · obtain ⟨y, hy, hxy⟩ := h'
        obtain ⟨γ, hγ, hy⟩ := h.mem_level hy
        exact ⟨γ, hγ, fun _ => ⟨y, hy, hxy⟩⟩
      · exact ⟨∅, h.empty_mem, fun h1 => (h' h1).elim⟩
    obtain ⟨γ, hγ⟩ := h1
    exact (lst_spec (P := Q x) (h.isOrd.mem hγ.1) hγ).2.1
  obtain ⟨β, hβ, h3⟩ := h.bounded ha (F := fun x => lst (Q x)) (fun x _ => (h2 x).1) (by prove_def)
  refine ⟨β, hβ, fun x hx h' => ?_⟩
  obtain ⟨y, hy, hxy⟩ := (h2 x).2 h'
  exact ⟨y, Lv_mono ((h.isOrd.mem hβ).1 _ (h3 x hx)) _ hy, hxy⟩

/-- The ordinals `δ < κ` for which `L_δ(X)` contains the witnesses for a definable relation contain
a club. -/
theorem exists_club_lvCl {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ E, IsClub κ E ∧ ∀ δ, δ ∈ E → LvCl X κ P δ := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  let Q : V → V → Prop := fun β γ => γ ∈ κ ∧ ∀ x, x ∈ lvPar X β → (∃ y, y ∈ Lv X κ ∧ P x y) →
    ∃ y, y ∈ Lv X γ ∧ P x y
  have h1 : ∀ β, β ∈ κ → Q β (lst (Q β)) := fun β hβ => by
    obtain ⟨γ, hγ⟩ := h.exists_level (h.sml_lvPar hβ) hP
    exact (lst_spec (P := Q β) (h.isOrd.mem hγ.1) hγ).2.1
  have hm : ∀ α, α ∈ sep κ (fun α => (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → lst (Q β) ∈ α) ↔
      α ∈ κ ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → lst (Q β) ∈ α := fun α => mem_sep
  refine ⟨_, isClub_closed h.small (F := fun β => lst (Q β)) (by prove_def) fun β hβ => (h1 β hβ).1,
    fun δ hδ β hβ x hx hy => ?_⟩
  obtain ⟨hδκ, -, h2⟩ := (hm δ).1 hδ
  obtain ⟨y, hy, h3⟩ := (h1 β (h.isOrd.trans hβ hδκ)).2 x hx hy
  exact ⟨y, Lv_mono ((h.isOrd.mem hδκ).1 _ (h2 β hβ)) _ hy, h3⟩

/-- The limits above `ω` contain a club. -/
theorem exists_club_isLim : ∃ E, IsClub κ E ∧ ∀ δ, δ ∈ E → IsLim δ ∧ omega ∈ δ := by
  have hm : ∀ {F : V → V}, DT (fun c : Fin 1 → V => F (c 0)) → ∀ α,
      α ∈ sep κ (fun α => (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → F β ∈ α) ↔
      α ∈ κ ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → F β ∈ α := fun hF α => by
    have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => _ := fun hf =>
      hF.subst (t := fun _ => _) fun _ => hf
    exact mem_sep
  refine ⟨_, (isClub_closed h.small (F := SetModel.succ) (by prove_def) fun β hβ => h.small.succ_mem hβ).inter
    h.small (isClub_closed h.small (F := fun _ => omega) (by prove_def) fun β _ => h.small.2.1),
    fun δ hδ => ?_⟩
  obtain ⟨h1, h2⟩ := mem_inter.1 hδ
  obtain ⟨hδκ, ⟨β, hβ⟩, h1⟩ := (hm (by prove_def) δ).1 h1
  exact ⟨⟨h.isOrd.mem hδκ, ⟨β, hβ⟩, h1⟩, ((hm (by prove_def) δ).1 h2).2.2 β hβ⟩

/-- **Reflection.** Above each ordinal below `κ` there is a limit `δ < κ` such that `L_δ(X)` is an
elementary submodel of `L_κ(X)`. -/
theorem exists_reflect {β₀ : V} (hβ₀ : β₀ ∈ κ) : ∃ δ, δ ∈ κ ∧ β₀ ∈ δ ∧ IsLim δ ∧
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X δ) → (s ∈ Sat (Lv X δ) c ↔ s ∈ Sat (Lv X κ) c) := by
  obtain ⟨E, hE, h1⟩ := h.exists_club_isLim
  obtain ⟨E', hE', h2⟩ := h.exists_club_lvCl (P := fun x y => snoc (pfst (psnd x)) y ∉ Sat (Lv X κ) (pfst x))
  have h3 := hE.inter h.small hE'
  obtain ⟨δ, hδ, h4⟩ := h3.2.1 β₀ hβ₀
  obtain ⟨h5, h6⟩ := mem_inter.1 hδ
  exact ⟨δ, h3.1 δ hδ, h4, (h1 δ h5).1, mem_Sat_Lv_iff_of_closed h.isOrd (h3.1 δ hδ) (h1 δ h5).1 (h2 δ h6)⟩

/-- **The subsets of a small set in `L_κ(X)` appear before some `γ < κ`.** Otherwise there is one
real `r` such that the subsets that are definable from `r` and ordinals appear at unboundedly many
levels. A choice of them gives `κ` many subsets of a small set, against `not_leC_power`. -/
theorem exists_level_power (hY : IsSml κ Y) :
    ∃ γ, γ ∈ κ ∧ ∀ y, y ∈ Lv X κ → y ⊆ Y → y ∈ Lv X γ := by
  obtain ⟨P, hP⟩ := h.od
  have hO := h.isOrd
  -- the least level that contains `y`
  let l : V → V := fun y => lst fun γ => y ∈ Lv X γ
  have hl : ∀ {y γ}, γ ∈ κ → y ∈ Lv X γ → l y ∈ κ ∧ y ∈ Lv X (l y) ∧ l y ⊆ γ := fun {y γ} hγ hy => by
    have h1 := lst_subset (P := fun γ => y ∈ Lv X γ) (hO.mem hγ) hy
    obtain ⟨h2, h3, -⟩ := lst_spec (P := fun γ => y ∈ Lv X γ) (hO.mem hγ) hy
    exact ⟨h2.mem_of_subset_of_mem hO h1 hγ, h3, h1⟩
  have hlκ : ∀ y, y ∈ Lv X κ → l y ∈ κ ∧ y ∈ Lv X (l y) := fun y hy => by
    obtain ⟨γ, hγ, hy⟩ := h.mem_level hy; exact ⟨(hl hγ hy).1, (hl hγ hy).2.1⟩
  -- the bound for the subsets that are definable from one real
  let B : V → V → Prop := fun r γ => γ ∈ κ ∧ ∀ y, y ∈ Lv X κ → y ⊆ Y → IsOD (opair P r) y → l y ∈ γ
  have h1 : ∀ r, ∃ γ, B r γ := fun r => by
    by_contra hcon
    have h2 : ∀ γ, γ ∈ κ → ∃ y, IsOD (opair P r) y ∧ y ∈ Lv X κ ∧ y ⊆ Y ∧ l y ∉ γ := fun γ hγ => by
      by_contra h3
      exact hcon ⟨γ, hγ, fun y hy hyY hyr => by_contra fun h4 => h3 ⟨y, hyr, hy, hyY, h4⟩⟩
    let G : V → V := fun γ => pick (opair P r) fun y => y ∈ Lv X κ ∧ y ⊆ Y ∧ l y ∉ γ
    have hGd : DT fun c : Fin 1 → V => G (c 0) := by prove_def
    have hG : ∀ γ, γ ∈ κ → G γ ∈ Lv X κ ∧ G γ ⊆ Y ∧ l (G γ) ∉ γ := fun γ hγ =>
      (pick_spec (P := opair P r) (𝒜 := fun y => y ∈ Lv X κ ∧ y ⊆ Y ∧ l y ∉ γ) (h2 γ hγ)).1
    have hm : ∀ y, y ∈ repl κ G ↔ ∃ γ, γ ∈ κ ∧ y = G γ := fun y => mem_repl hGd
    have h3 := repl_leC_of_leC_ord hO (.refl κ) hGd
    obtain ⟨β, hβ, h4, h5⟩ := exists_ord_of_leC_ord hO h3
    have h6 : κ ⊆ β ∨ β ∈ κ := by
      rcases hβ.trichotomy hO with h6 | h6 | h6
      · exact .inr h6
      · exact .inl (h6 ▸ Subset.refl _)
      · exact .inl (hβ.1 _ h6)
    rcases h6 with h6 | h6
    · refine h.not_leC_power hY (((leC_of_subset h6).trans h5).trans (leC_of_subset fun y hy => ?_))
      obtain ⟨γ, hγ, rfl⟩ := (hm y).1 hy
      exact mem_power.2 (hG γ hγ).2.1
    · obtain ⟨γ, hγ, h7⟩ := h.small.bounded ⟨β, h6, h4⟩ (F := l) (by prove_def) fun y hy => by
        obtain ⟨γ, hγ, rfl⟩ := (hm y).1 hy
        exact (hlκ _ (hG γ hγ).1).1
      exact (hG γ hγ).2.2 (h7 _ ((hm _).2 ⟨γ, hγ, rfl⟩))
  have h2 : ∀ r, B r (lst (B r)) := fun r => by
    obtain ⟨γ, hγ⟩ := h1 r; exact (lst_spec (P := B r) (hO.mem hγ.1) hγ).2.1
  obtain ⟨γ, hγ, h3⟩ := h.bounded (h.sml_of_isImR isImR_Rl) (F := fun r => lst (B r)) (fun r _ => (h2 r).1)
    (by prove_def)
  refine ⟨γ, hγ, fun y hy hyY => ?_⟩
  obtain ⟨r, hr, h4⟩ := hP y
  have h5 := (h2 r).2 y hy hyY h4
  exact Lv_mono ((hO.mem hγ).1 _ ((hO.mem hγ).trans h5 (h3 r hr))) _ (hlκ y hy).2

/-- **The level `L_κ(X)` is a model of ZF.** -/
theorem isZFs_Lv : IsZFs (Lv X κ) := by
  have hO := h.isOrd
  have hS := h.small
  have hup : ∀ {β x}, β ∈ κ → x ∈ Lv X (succ β) → x ∈ Lv X κ :=
    fun hβ hx => Lv_mono (hO.1 _ (hS.succ_mem hβ)) _ hx
  have hjoin : ∀ {x y}, x ∈ Lv X κ → y ∈ Lv X κ → ∃ β, β ∈ κ ∧ x ∈ Lv X β ∧ y ∈ Lv X β := fun hx hy => by
    obtain ⟨β, hβ, hx⟩ := h.mem_level hx
    obtain ⟨γ, hγ, hy⟩ := h.mem_level hy
    exact ⟨β ∪ γ, hO.union_mem hβ hγ, Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hx,
      Lv_mono (fun _ h => mem_union.2 (.inr h)) _ hy⟩
  refine ⟨isTrans_Lv X κ, ⟨omega, ord_subset_Lv X hO _ hS.2.1, empty_mem_omega, fun x hx => succ_mem_omega hx⟩,
    fun x y hx hy => ?_, fun x hx => ?_, fun x hx => ?_, fun D hD => ⟨fun a ha => ?_, fun a ha h' => ?_⟩⟩
  · obtain ⟨β, hβ, hx, hy⟩ := hjoin hx hy
    exact hup hβ (upair_mem_Lv_succ (hO.mem hβ) hx hy)
  · obtain ⟨β, hβ, hx⟩ := h.mem_level hx
    exact hup hβ (sUnion_mem_Lv_succ (hO.mem hβ) hx)
  · -- power sets
    obtain ⟨β, hβ, hx'⟩ := h.mem_level hx
    have h0 : ∀ y, y ∈ sep (Lv X κ) (fun y => y ⊆ x) ↔ y ∈ Lv X κ ∧ y ⊆ x := fun y => mem_sep
    obtain ⟨γ, hγ, h2⟩ := h.exists_level_power ((h.sml_Lv hβ).subset (isTrans_Lv X β _ hx'))
    have hx2 : x ∈ Lv X (β ∪ γ) := Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hx'
    have hβγ := hO.union_mem hβ hγ
    refine hup hβγ (inL_of_subset_Lv (hO.mem hβγ)
      (P := fun y => ∀ z, z ∈ y → z ∈ (⟨x, hx2⟩ : setSub (Lv X (β ∪ γ))))
      (fun y hy => Lv_mono (fun _ h => mem_union.2 (.inr h)) _ (h2 y ((h0 y).1 hy).1 ((h0 y).1 hy).2))
      (by prove_def) fun y => ?_)
    rw [h0, and_iff_right (Lv_mono (hO.1 _ hβγ) _ y.property)]
    exact ⟨fun h z hz => SetModel.coe_mem_coe.1 (h z (SetModel.coe_mem_coe.2 hz)),
      fun h z hz => SetModel.coe_mem_coe.2 (h ⟨z, isTrans_Lv X _ _ y.property z hz⟩
        (SetModel.coe_mem_coe.1 hz))⟩
  · -- separation
    obtain ⟨hDM, c, hc, s, hs, h1⟩ := mem_PDef.1 hD
    obtain ⟨β, hβ, ha⟩ := h.mem_level ha
    obtain ⟨γ, hγ, hs⟩ := exists_level_of_FinSeq h.isLim hs
    obtain ⟨α, hα, h2, hL, h3⟩ := h.exists_reflect (hO.union_mem hβ hγ)
    have hαO := hO.mem hα
    have hs' := FinSeq_mono (Lv_mono fun z hz => hαO.trans (hz : z ∈ γ)
      ((hO.mem hγ).mem_of_subset_of_mem hαO (fun _ h => mem_union.2 (.inr h)) h2)) s hs
    have ha' := Lv_mono (fun z hz => hαO.trans (hz : z ∈ β)
      ((hO.mem hβ).mem_of_subset_of_mem hαO (fun _ h => mem_union.2 (.inl h)) h2)) a ha
    have h4 : D ∩ Lv X α ∈ Lv X (succ α) :=
      PDef_subset_Lv hαO _ (mem_PDef.2 ⟨fun z hz => (mem_inter.1 hz).2, c, hc, s, hs', fun x hx => by
        rw [mem_inter, and_iff_left hx, h1 x (Lv_mono (hO.1 _ hα) _ hx),
          h3 c hc _ (snoc_mem_FinSeq hs' hx)]⟩)
    rw [show a ∩ D = a ∩ (D ∩ Lv X α) from SetModel.ext fun z => by
      simp only [mem_inter]
      exact and_congr_right fun hz => (and_iff_left (isTrans_Lv X α _ ha' z hz)).symm]
    exact hup (hS.succ_mem hα)
      (inter_mem_Lv_succ hαO.succ (Lv_mono (fun _ h => mem_succ.2 (.inl h)) _ ha') h4)
  · -- collection
    obtain ⟨β, hβ, ha'⟩ := h.mem_level ha
    obtain ⟨γ, hγ, h1⟩ := h.exists_level ((h.sml_Lv hβ).subset (isTrans_Lv X β _ ha'))
      (P := fun x y => opair x y ∈ D)
    exact ⟨_, hup hγ (Lv_mem_Lv_succ (hO.mem hγ)), fun x hx => h1 x hx (h' x hx)⟩

/-- **A club of elementary levels.** -/
theorem exists_club_elem : ∃ E, IsClub κ E ∧ ∀ δ, δ ∈ E → IsLim δ ∧ omega ∈ δ ∧ IsZFs (Lv X δ) ∧
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X δ) → (s ∈ Sat (Lv X δ) c ↔ s ∈ Sat (Lv X κ) c) := by
  obtain ⟨E₀, hE₀, h0⟩ := h.exists_club_isLim
  obtain ⟨E₁, hE₁, h1⟩ := h.exists_club_lvCl (P := fun x y => snoc (pfst (psnd x)) y ∉ Sat (Lv X κ) (pfst x))
  obtain ⟨E₂, hE₂, h2⟩ := h.exists_club_lvCl (P := fun x y => y = psnd (psnd x) ∩ lvDef (Lv X κ) x)
  obtain ⟨E₃, hE₃, h3⟩ := h.exists_club_lvCl
    (P := fun x y => ∀ z, z ∈ psnd (psnd x) → ∃ w, w ∈ y ∧ opair z w ∈ lvDef (Lv X κ) x)
  obtain ⟨E₄, hE₄, h4⟩ := h.exists_club_lvCl (P := fun x y => y = sep (Lv X κ) fun z => z ⊆ psnd (psnd x))
  have hE := hE₀.inter h.small ((hE₁.inter h.small hE₂).inter h.small (hE₃.inter h.small hE₄))
  refine ⟨_, hE, fun δ hδ => ?_⟩
  have hδκ := hE.1 δ hδ
  simp only [mem_inter] at hδ
  obtain ⟨hδ0, ⟨hδ1, hδ2⟩, hδ3, hδ4⟩ := hδ
  obtain ⟨hl, hω⟩ := h0 δ hδ0
  exact ⟨hl, hω, isZFs_Lv_of_closed h.isOrd h.isZFs_Lv hδκ hl hω (h1 δ hδ1) (h2 δ hδ2) (h3 δ hδ3) (h4 δ hδ4),
    mem_Sat_Lv_iff_of_closed h.isOrd hδκ hl (h1 δ hδ1)⟩

end Sharp.IsAbv

end DerivedModel
