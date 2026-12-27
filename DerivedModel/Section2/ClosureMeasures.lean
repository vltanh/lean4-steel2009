module

public import DerivedModel.Section2.MeasureLemmas

/-!
# Additivity of measures, and images of measures

General facts about ultrafilters and measures. The closure properties of the homogeneous sets
(`Section2/Closure.lean`) and Proposition 2.5 of J. R. Steel, *The derived model theorem*, rest on
them.

* `IsMeasOn.ae_ball'`, `IsMeasOn.ae_bex'`: fewer than `κ` properties that hold almost everywhere, in
  a model of ZFC. The set `κ` need not be an ordinal.
* `img I J F μ`: the image of the measure `μ` on `I` under the definable operation `F`, as a measure
  on `J`, if `F i ∈ J` for almost all `i`; `mem_img`, `ae_img_iff`, `isUltOn_img`, `IsMeasOn.image`,
  `IsMeasOn₁.image`.
* `IsMeasOn₁.exists_additivity`: the additivity of a nonprincipal countably additive measure is a
  measurable cardinal. `IsMeasOn.isInacc`: measurable cardinals are inaccessible.
  `IsMeasOn₁.prin_or_inacc`: a countably additive measure is principal, or it is `κ`-additive for an
  inaccessible cardinal `κ` that bounds its additivity.
* `IsMeasOn₁.ae_ball_funcs`: a countably additive measure that is `κ`-additive for some `κ > |Y|` is
  closed under the intersections of families that are indexed by `Y^ω`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The calculus for `κ`-additive measures in models of ZFC -/

section Calculus

variable {V : Type u} [L.Structure V] [IsZFC V] {κ I J μ Y : V} {P : V → V → Prop}

theorem SizeLt_repl {x : V} (hx : SizeLt x κ) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : SizeLt (repl x F) κ :=
  .mono (repl_leC x hF) hx

/-- Fewer than `κ` properties that hold almost everywhere hold almost everywhere together. The set
`κ` need not be an ordinal. -/
theorem IsMeasOn.ae_ball' (h : IsMeasOn κ I μ) (hJ : SizeLt J κ) (h1 : ∀ j, j ∈ J → sep I (P j) ∈ μ)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep I (fun i => ∀ j, j ∈ J → P j i) ∈ μ := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  have hd : DT fun c : Fin 1 → V => sep I (P (c 0)) := by prove_def
  refine ae_mono h.ult (h.add (repl J fun j => sep I (P j)) (fun A hA => ?_) (SizeLt_repl hJ hd))
    fun i hi h2 j hj => ?_
  · obtain ⟨j, hj, rfl⟩ := (mem_repl hd).1 hA; exact h1 j hj
  · exact ((mem_sep (hP' (.const j) (.var 0))).1 (h2 _ (mem_repl_of_mem hj hd))).2

/-- If almost every `i` has one of fewer than `κ` properties, one of them holds almost
everywhere. -/
theorem IsMeasOn.ae_bex' (h : IsMeasOn κ I μ) (hJ : SizeLt J κ)
    (h1 : sep I (fun i => ∃ j, j ∈ J ∧ P j i) ∈ μ)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ j, j ∈ J ∧ sep I (P j) ∈ μ := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i, -, ⟨j, hj, h2⟩, h3⟩ := ae_exists h.ult (ae_and h.ult h1
    (h.ae_ball' hJ (P := fun j i => ¬ P j i) fun j hj => (ae_not_iff h.ult).2 (hcon j hj)))
  exact h3 j hj h2

/-- A nonprincipal ultrafilter contains no singleton. -/
theorem singleton_notMem (h : IsUltOn I μ) (hn : ∀ a, a ∈ I → μ ≠ prin I a) (a : V) :
    upair a a ∉ μ := fun h1 =>
  hn a (h.sub _ h1 a (by simp)) (eq_prin_of_mem h h1)

end Calculus

/-! ### Images of measures -/

section Images

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {κ I J K μ A : V} {F : V → V}

/-- The image of the ultrafilter `μ` on `I` under the operation `F`, as an ultrafilter on `J`: the
set `A ⊆ J` has measure one if and only if `F i ∈ A` for `μ`-almost all `i`. -/
noncomputable def img (I J : V) (F : V → V) (μ : V) : V :=
  sep (power J) fun A => sep I (fun i => F i ∈ A) ∈ μ

@[defn] protected theorem DT.img {f g h : (Fin n → V) → V} {F : (Fin n → V) → V → V} (hf : DT f)
    (hg : DT g) (hF : DT fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n))) (hh : DT h) :
    DT fun c => img (f c) (g c) (F c) (h c) := by
  have hF' := @DT.closed₁ _ _ _ F hF
  unfold DerivedModel.img; prove_def

theorem mem_img (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    A ∈ img I J F μ ↔ A ⊆ J ∧ sep I (fun i => F i ∈ A) ∈ μ := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  rw [img, mem_sep, mem_power]

theorem isUltOn_img (h : IsUltOn I μ) (hJ : sep I (fun i => F i ∈ J) ∈ μ)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsUltOn J (img I J F μ) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  refine ⟨fun A hA => ((mem_img hF).1 hA).1, fun A B hA hAB hB => ?_, fun A B hA hB => ?_,
    fun A hA => ?_, fun h1 => ?_⟩
  · exact (mem_img hF).2 ⟨hB, ae_mono h ((mem_img hF).1 hA).2 fun _ _ => hAB _⟩
  · refine (mem_img hF).2 ⟨fun z hz => ((mem_img hF).1 hA).1 z (mem_inter.1 hz).1, ?_⟩
    exact ae_mono h (ae_and h ((mem_img hF).1 hA).2 ((mem_img hF).1 hB).2) fun _ _ h1 =>
      mem_inter.2 h1
  · refine or_iff_not_imp_left.2 fun h1 => (mem_img hF).2 ⟨fun _ hz => (mem_sdiff.1 hz).1, ?_⟩
    refine ae_mono h (ae_and h hJ ((ae_not_iff h).2 fun h2 => h1 ((mem_img hF).2 ⟨hA, h2⟩)))
      fun i _ h2 => mem_sdiff.2 h2
  · obtain ⟨i, -, hi⟩ := ae_exists h ((mem_img hF).1 h1).2
    exact notMem_empty _ hi

/-- A property holds almost everywhere for the image of `μ` if and only if it holds at `F i` for
almost all `i`. -/
theorem ae_img_iff (h : IsUltOn I μ) (hJ : sep I (fun i => F i ∈ J) ∈ μ) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    sep J P ∈ img I J F μ ↔ sep I (fun i => P (F i)) ∈ μ := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    DP.comp₁ hP hf
  rw [mem_img hF, and_iff_right (show sep J P ⊆ J from fun z hz => ((mem_sep hP).1 hz).1)]
  refine ⟨fun h1 => ae_mono h h1 fun i _ h2 => ((mem_sep hP).1 h2).2, fun h1 => ?_⟩
  exact ae_mono h (ae_and h hJ h1) fun i _ h2 => (mem_sep hP).2 h2

end Images

section ImagesZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {κ I J μ : V} {F : V → V}

/-- The image of a `κ`-additive measure is `κ`-additive. -/
theorem IsMeasOn.image (h : IsMeasOn κ I μ) (hJ : sep I (fun i => F i ∈ J) ∈ μ)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsMeasOn κ J (img I J F μ) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  refine ⟨isUltOn_img h.ult hJ hF, fun B hB h1 => (ae_img_iff h.ult hJ (by prove_def) hF).2 ?_⟩
  exact h.ae_ball' h1 (P := fun A i => F i ∈ A) fun A hA => ((mem_img hF).1 (hB A hA)).2

/-- The image of a countably additive measure is countably additive. -/
theorem IsMeasOn₁.image (h : IsMeasOn₁ I μ) (hJ : sep I (fun i => F i ∈ J) ∈ μ)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsMeasOn₁ J (img I J F μ) := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  exact (isMeasOn_omega1_iff hκ).1 (((isMeasOn_omega1_iff hκ).2 h).image hJ hF)

end ImagesZFC

/-! ### The additivity of a measure -/

section Additivity

variable {V : Type u} [L.Structure V] [IsZFC V] {κ κ' I J μ U Y : V}

/-- A family that is indexed by the elements of a set `J`, and a set `F` that injects into `J`. -/
theorem inter_mem_of_leC (h : IsUltOn I μ) {F : V} (hF : F ⊆ μ) (hFJ : F ≼ᶜ J)
    (hJ : ∀ G, (∀ j, j ∈ J → app G j ∈ μ) → sep I (fun i => ∀ j, j ∈ J → i ∈ app G j) ∈ μ) :
    sep I (fun i => ∀ A, A ∈ F → i ∈ A) ∈ μ := by
  obtain ⟨g, hg, hinj⟩ := hFJ
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun j A => A ∈ μ ∧ ∀ B, B ∈ F → app g B = j → A = B) J
    fun j _ => by
      by_cases h1 : ∃ B, B ∈ F ∧ app g B = j
      · obtain ⟨B, hB, rfl⟩ := h1
        exact ⟨B, hF B hB, fun C hC h2 => hinj B C hB hC h2.symm⟩
      · exact ⟨I, h.top_mem, fun B hB h2 => (h1 ⟨B, hB, h2⟩).elim⟩
  refine ae_mono h (hJ G fun j hj => (hG j hj).1) fun i _ h1 A hA => ?_
  have h2 := h1 _ (hg.app_mem hA)
  rwa [(hG _ (hg.app_mem hA)).2 A hA rfl] at h2

/-- **The additivity of a nonprincipal countably additive measure is a measurable cardinal.** For a
nonprincipal `μ` on `I` there are a cardinal `κ > ω`, the largest one such that `μ` is
`κ`-additive, and a nonprincipal `κ`-additive measure on `κ`, an image of `μ`. -/
theorem IsMeasOn₁.exists_additivity (h : IsMeasOn₁ I μ) (hn : ∀ a, a ∈ I → μ ≠ prin I a) :
    ∃ κ, IsCard κ ∧ omega ∈ κ ∧ IsMeasOn κ I μ ∧ (∀ κ', IsOrd κ' → IsMeasOn κ' I μ → κ' ⊆ κ) ∧
      ∃ U, IsMeasOn κ κ U ∧ ∀ α, upair α α ∉ U := by
  have hU := h.ult
  let Q : V → Prop := fun κ => ∃ F, (∀ ξ, ξ ∈ κ → app F ξ ∈ μ) ∧
    sep I (fun i => ∀ ξ, ξ ∈ κ → i ∈ app F ξ) ∉ μ
  have hQ0 : ∃ α, IsOrd α ∧ Q α := by
    obtain ⟨α, f, hα, hf, hfI, -⟩ := exists_ordinal_enum I
    refine ⟨α, hα, lam α fun ξ => I \ upair (app f ξ) (app f ξ), fun ξ hξ => ?_, fun h1 => ?_⟩
    · rw [app_lam hξ]
      have h2 : app f ξ ∈ I := hfI ▸ IsFunc.app_mem hf hξ
      refine (hU.sdiff_mem_iff fun z hz => ?_).2 (singleton_notMem hU hn _)
      rw [mem_upair, or_self] at hz; exact hz ▸ h2
    · obtain ⟨i, hi, h2⟩ := ae_exists hU h1
      rw [← hfI, mem_ran] at hi
      obtain ⟨ξ, hξ⟩ := hi
      have hξα := (opair_mem_prod.1 (hf.1 _ hξ)).1
      have h3 := h2 ξ hξα
      rw [app_lam hξα] at h3
      refine (mem_sdiff.1 h3).2 ?_
      rw [mem_upair, or_self]; exact (hf.opair_mem_iff hξα).1 hξ
  obtain ⟨α, hα, hQα⟩ := hQ0
  obtain ⟨κ, hκ, ⟨F, hF, hF'⟩, hmin⟩ := hα.exists_least (P := Q) hQα
  -- smaller families
  have hgood : ∀ β, β ∈ κ → ∀ A, A ⊆ μ → A ≼ᶜ β → sep I (fun i => ∀ B, B ∈ A → i ∈ B) ∈ μ :=
    fun β hβ A hA hAβ => inter_mem_of_leC hU hA hAβ fun G hG => by
      by_contra hcon; exact hmin β hβ ⟨G, hG, hcon⟩
  have hbad : ¬ sep I (fun i => ∀ B, B ∈ repl κ (app F) → i ∈ B) ∈ μ := fun h1 =>
    hF' (ae_mono hU h1 fun i _ h2 ξ hξ => h2 _ (mem_repl_of_mem hξ))
  have hsub : repl κ (app F) ⊆ μ := fun B hB => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hB; exact hF ξ hξ
  have hκμ : IsMeasOn κ I μ := ⟨hU, fun A hA ⟨β, hβ, h1⟩ => hgood β hβ A hA h1⟩
  have hκc : IsCard κ := ⟨hκ, fun β hβ h1 =>
    hbad (hgood β hβ _ hsub ((repl_leC κ).trans h1))⟩
  have hκω : omega ∈ κ := (isOrd_omega.mem_or_subset hκ).resolve_right fun h1 =>
    hbad (h.add _ hsub ((repl_leC κ).trans (leC_of_subset h1)))
  refine ⟨κ, hκc, hκω, hκμ, fun κ' hκ' h1 => ?_, ?_⟩
  · refine (hκ.not_mem_iff hκ').1 fun h2 => hbad (h1.add _ hsub ⟨κ, h2, repl_leC κ⟩)
  -- the image of `μ` under the least index of a set that omits `i`
  let f : V → V := fun i => lst fun ξ => ξ ∈ κ ∧ i ∉ app F ξ
  have hD : sep I (fun i => ∃ ξ, ξ ∈ κ ∧ i ∉ app F ξ) ∈ μ :=
    ae_mono hU ((ae_not_iff hU).2 hF') fun i _ h1 => by push Not at h1; exact h1
  have hf : ∀ i, (∃ ξ, ξ ∈ κ ∧ i ∉ app F ξ) → f i ∈ κ ∧ i ∉ app F (f i) := fun i ⟨ξ, h1, h2⟩ =>
    (lst_spec (P := fun ξ => ξ ∈ κ ∧ i ∉ app F ξ) (hκ.mem h1) ⟨h1, h2⟩).2.1
  have hfκ : sep I (fun i => f i ∈ κ) ∈ μ := ae_mono hU hD fun i _ h1 => (hf i h1).1
  refine ⟨img I κ f μ, hκμ.image hfκ, fun ξ h1 => ?_⟩
  obtain ⟨h2, h3⟩ := (mem_img).1 h1
  have hξ : ξ ∈ κ := h2 ξ (by simp)
  obtain ⟨i, -, ⟨h4, h5⟩, h6⟩ := ae_exists hU (ae_and hU (ae_and hU h3 hD)
    ((mem_iff_ae (hU.sub _ (hF ξ hξ))).1 (hF ξ hξ)))
  rw [mem_upair, or_self] at h4
  exact (hf i h5).2 (h4 ▸ h6)

/-- A nonprincipal `κ`-additive measure on a cardinal `κ > ω` contains no set of size less than
`κ`. -/
theorem IsMeasOn.notMem_of_sizeLt (hU : IsMeasOn κ I U) (hn : ∀ α, upair α α ∉ U) {A : V}
    (hA : SizeLt A κ) : A ∉ U := fun h1 => by
  obtain ⟨j, hj, h2⟩ := hU.ae_bex' hA (P := fun j i => i = j) (ae_of_mem hU.ult h1 fun i hi =>
    ⟨i, hi, rfl⟩)
  exact hn j (hU.ult.up _ _ h2 (fun i hi => by rw [((mem_sep).1 hi).2]; simp) fun i hi => by
    rw [mem_upair, or_self] at hi; exact hi ▸ hU.ult.sub _ h1 j hj)

/-- **Measurable cardinals are inaccessible.** -/
theorem IsMeasOn.isInacc (hU : IsMeasOn κ κ U) (hκ : IsCard κ) (hω : omega ∈ κ)
    (hn : ∀ α, upair α α ∉ U) : IsInacc κ := by
  have hsmall : ∀ {A}, SizeLt A κ → A ∉ U := fun hA => hU.notMem_of_sizeLt hn hA
  have hself : ∀ {α}, α ∈ κ → SizeLt α κ := fun hα => ⟨_, hα, .refl _⟩
  have hsucc : ∀ α, α ∈ κ → succ α ∈ κ := fun α hα => by
    have hαo := hκ.1.mem hα
    rcases hαo.succ.trichotomy hκ.1 with h1 | h1 | h1
    · exact h1
    · have h2 : upair α α ⊆ κ := fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hα
      refine (hsmall (hself hα) ?_).elim
      refine hU.ult.up _ _ ((hU.ult.sdiff_mem_iff h2).2 (hn α)) (fun z hz => ?_) (hκ.1.1 α hα)
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hz
      rcases mem_succ.1 (h1 ▸ h3) with h5 | rfl
      · exact h5
      · exact (h4 (by simp)).elim
    · rcases mem_succ.1 h1 with h2 | h2
      · exact (mem_asymm h2 hα).elim
      · exact (mem_irrefl α (h2 ▸ hα)).elim
  refine ⟨⟨⟨hκ.1, ⟨_, hω⟩, hsucc⟩, fun α hα f hf => ?_⟩, hω, fun α hα => ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨ξ, hξ, h1⟩ := hU.ae_bex' (hself hα) (P := fun ξ β => β ∈ succ (app f ξ))
      (ae_of_forall hU.ult fun β hβ => by
        obtain ⟨ξ, hξ, h1⟩ := hcon β hβ
        have h2 := hκ.1.mem (hf.app_mem hξ)
        exact ⟨ξ, hξ, ((hκ.1.mem hβ).mem_succ_iff h2).2 ((h2.not_mem_iff (hκ.1.mem hβ)).1 h1)⟩)
    exact hsmall (hself (hsucc _ (hf.app_mem hξ))) (hU.ult.up _ _ h1 (fun β hβ =>
      ((mem_sep).1 hβ).2) (hκ.1.1 _ (hsucc _ (hf.app_mem hξ))))
  · obtain ⟨c, hc, h1, h2⟩ := exists_card (power α)
    rcases hc.1.mem_or_subset hκ.1 with h3 | h3
    · exact ⟨c, h3, h1⟩
    obtain ⟨g, hg, hinj⟩ := (leC_of_subset h3).trans h2
    let b : V := sep α fun ξ => sep κ (fun i => ξ ∈ app g i) ∈ U
    have h4 : sep κ (fun i => ∀ ξ, ξ ∈ α → (ξ ∈ app g i ↔ ξ ∈ b)) ∈ U :=
      hU.ae_ball' (hself hα) (P := fun ξ i => ξ ∈ app g i ↔ ξ ∈ b) fun ξ hξ => by
        by_cases h5 : sep κ (fun i => ξ ∈ app g i) ∈ U
        · exact ae_mono hU.ult h5 fun i _ h6 => iff_of_true h6 ((mem_sep).2 ⟨hξ, h5⟩)
        · exact ae_mono hU.ult ((ae_not_iff hU.ult).2 h5) fun i _ h6 =>
            iff_of_false h6 fun h7 => h5 ((mem_sep).1 h7).2
    have h5 : ∀ i, i ∈ κ → (∀ ξ, ξ ∈ α → (ξ ∈ app g i ↔ ξ ∈ b)) → app g i = b := fun i hi h6 =>
      SetModel.ext fun ξ => ⟨fun h7 => (h6 ξ (mem_power.1 (hg.app_mem hi) ξ h7)).1 h7,
        fun h7 => (h6 ξ ((mem_sep).1 h7).1).2 h7⟩
    obtain ⟨i, hi, h6⟩ := ae_exists hU.ult h4
    refine (hn i (hU.ult.up _ _ h4 (fun j hj => ?_) fun j hj => ?_)).elim
    · obtain ⟨hj, h7⟩ := (mem_sep).1 hj
      rw [hinj j i hj hi ((h5 j hj h7).trans (h5 i hi h6).symm)]; simp
    · rw [mem_upair, or_self] at hj; exact hj ▸ hi

/-- A countably additive measure is principal, or it is `κ`-additive for an inaccessible cardinal
`κ` that bounds the ordinals `κ'` for which it is `κ'`-additive. -/
theorem IsMeasOn₁.prin_or_inacc (h : IsMeasOn₁ I μ) : (∃ a, a ∈ I ∧ μ = prin I a) ∨
    ∃ κ, IsInacc κ ∧ IsMeasOn κ I μ ∧ ∀ κ', IsOrd κ' → IsMeasOn κ' I μ → κ' ⊆ κ := by
  by_cases hn : ∃ a, a ∈ I ∧ μ = prin I a
  · exact .inl hn
  push Not at hn
  obtain ⟨κ, h1, h2, h3, h4, U, h5, h6⟩ := h.exists_additivity hn
  exact .inr ⟨κ, h5.isInacc h1 h2 h6, h3, h4⟩

theorem _root_.SetModel.IsInacc.sizeLt_funcs (hκ : IsInacc κ) (hJ : SizeLt J κ)
    (hY : SizeLt Y κ) : SizeLt (funcs J Y) κ :=
  .mono (leC_of_subset fun _ hf => mem_power.2 (mem_funcs.1 hf).1)
    (hκ.power (hκ.smallCard.prod hJ hY))

/-- **Measures are sufficiently additive.** A countably additive measure that is `κ`-additive for
some `κ` with `|Y| < κ` is closed under the intersections of families that are indexed by `Y^ω`: its
additivity is a measurable cardinal, unless it is principal, and `|Y^ω|` is smaller. -/
theorem IsMeasOn₁.ae_ball_funcs (h₁ : IsMeasOn₁ I μ) (h : IsMeasOn κ I μ) (hκ : IsOrd κ)
    (hY : SizeLt Y κ) {P : V → V → Prop} (h1 : ∀ x, x ∈ funcs omega Y → sep I (P x) ∈ μ)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep I (fun i => ∀ x, x ∈ funcs omega Y → P x i) ∈ μ := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  rcases h₁.prin_or_inacc with ⟨a, ha, rfl⟩ | ⟨κ₁, h2, h3, h4⟩
  · refine mem_prin.2 ⟨fun _ hz => ((mem_sep).1 hz).1, (mem_sep).2 ⟨ha, fun x hx => ?_⟩⟩
    exact ((mem_sep (hP' (.const x) (.var 0))).1 (mem_prin.1 (h1 x hx)).2).2
  · obtain ⟨α, hα, h5⟩ := hY
    exact h3.ae_ball' (h2.sizeLt_funcs ⟨_, h2.2.1, .refl _⟩ ⟨α, h4 κ hκ h α hα, h5⟩) h1

end Additivity

end DerivedModel
