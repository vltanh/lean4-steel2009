module

public import DerivedModel.Section3.Theorem3_1Systems

/-!
# Images of towers, and witnesses for weak homogeneity

The auxiliary facts about towers of measures for the proofs in Section 4 of J. R. Steel, *The
derived model theorem*.

* `WT.isFunc_cmp`, `WT.cmp_mem_FinSeq`, `WT.cmp_mem_pw`, `WT.rst_cmp_FinSeq`: the sequences `e ∘ u`,
  written `cmp e u`, for a function `e` whose values on `Y` are in `Z`. The domain of `e` may be
  larger than `Y`.
* `cimg Y Z e μ`: the image on `Z^{<ω}` of the measure `μ` on `Y^{<ω}` under `u ↦ e ∘ u`, for a
  function `e` from `Y` to `Z`. It has the additivity and the dimension of `μ`, and it respects
  projections: `IsMeasOn.cimg`, `IsMeasOn₁.cimg`, `isDim_cimg`, `projects_cimg`.
* `CTw Z T S x t`: `t` is a countably complete tower of measures from the set `S` that concentrates
  on `T_x`, that is, `t_n(T_{x ↾ n}) = 1` for all `n`. `CTw.mem_projM`: then `x ∈ p[T]`. `CTw.cimg`:
  images of such towers.
* `isWHTree_of`, `isWHTree_of_countable`: criteria for weak homogeneity of trees. The direction from
  towers to branches holds always. `IsWHTree.mono`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Compositions -/

section Cmp

variable {V : Type u} [L.Structure V] [IsZF V] {Y Z e u i k m : V}

namespace WT

theorem isFunc_cmp (he : ∀ y, y ∈ Y → app e y ∈ Z) (hu : IsFunc u k Y) :
    IsFunc (cmp e u) k Z :=
  (isFn_cmpS hu).isFunc fun i hi => by rw [app_cmp_of_isFunc hu hi]; exact he _ (hu.app_mem hi)

theorem cmp_mem_FinSeq (he : ∀ y, y ∈ Y → app e y ∈ Z) (hu : u ∈ FinSeq Y) :
    cmp e u ∈ FinSeq Z :=
  mem_FinSeq.2 ⟨dom u, dom_mem_omega hu, isFunc_cmp he (isFunc_of_mem_FinSeq hu)⟩

theorem cmp_mem_pw (he : ∀ y, y ∈ Y → app e y ∈ Z) (hu : u ∈ pw Y k) : cmp e u ∈ pw Z k :=
  mem_pw.2 ⟨cmp_mem_FinSeq he (mem_pw.1 hu).1, by rw [dom_cmp _]; exact (mem_pw.1 hu).2⟩

/-- Restrictions of `e ∘ u` for a finite sequence `u`, also beyond its length. -/
theorem rst_cmp_FinSeq (hu : u ∈ FinSeq Y) (hm : m ∈ (omega : V)) :
    rst (cmp e u) m = cmp e (rst u m) := by
  have hf := isFunc_of_mem_FinSeq hu
  rcases omega_total hm (dom_mem_omega hu) with h | h
  · exact rst_cmpS hf h
  · have h1 : ∀ v : V, dom v = dom u → IsFn v (dom v) → rst v m = v := fun v hv hv' => by
      refine SetModel.ext fun p => ⟨fun hp => rst_subset p hp, fun hp => ?_⟩
      obtain ⟨x, hx, hxp⟩ := (hv'.mem_iff (p := p)).1 hp
      exact mem_rst_iff.2 ⟨hp, x, h x (hv ▸ hx), _, hxp⟩
    rw [h1 u rfl hf.isFn, h1 (cmp e u) (dom_cmp _ u) (by rw [dom_cmp _]; exact isFn_lam _)]

end WT

end Cmp

/-! ### Images of measures and towers -/

/-- `t` is a countably complete tower of measures on `Z` that belong to `S`, and it concentrates on
the tree `T_x`. -/
def CTw {V : Type u} [L.Structure V] [IsZF V] (Z T S x t : V) : Prop :=
  IsFunc t omega S ∧ IsMeasTower Z omega t ∧ CtblComplete t ∧
    ∀ n, n ∈ (omega : V) → sect Z T (rst x n) ∈ app t n

section Images

variable {V : Type u} [L.Structure V] [IsZFC V] {κ κ' Y Z T S e μ ν m n t x A : V}

/-- The image on `Z^{<ω}` of the measure `μ` on `Y^{<ω}` under the map `u ↦ e ∘ u`. -/
noncomputable def cimg (Y Z e μ : V) : V := img (FinSeq Y) (FinSeq Z) (cmp e) μ

@[defn] protected theorem DT.cimg {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => cimg (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.cimg; prove_def

theorem mem_cimg : A ∈ cimg Y Z e μ ↔ A ⊆ FinSeq Z ∧ sep (FinSeq Y) (fun u => cmp e u ∈ A) ∈ μ :=
  mem_img

theorem cimg_ae (he : ∀ y, y ∈ Y → app e y ∈ Z) (hμ : IsUltOn (FinSeq Y) μ) :
    sep (FinSeq Y) (fun u => cmp e u ∈ FinSeq Z) ∈ μ :=
  ae_of_forall hμ fun _ hu => WT.cmp_mem_FinSeq he hu

theorem isUltOn_cimg (he : ∀ y, y ∈ Y → app e y ∈ Z) (hμ : IsUltOn (FinSeq Y) μ) :
    IsUltOn (FinSeq Z) (cimg Y Z e μ) := isUltOn_img hμ (cimg_ae he hμ)

theorem IsMeasOn.cimg (he : ∀ y, y ∈ Y → app e y ∈ Z) (hμ : IsMeasOn κ (FinSeq Y) μ) :
    IsMeasOn κ (FinSeq Z) (cimg Y Z e μ) := hμ.image (cimg_ae he hμ.ult)

theorem IsMeasOn₁.cimg (he : ∀ y, y ∈ Y → app e y ∈ Z) (hμ : IsMeasOn₁ (FinSeq Y) μ) :
    IsMeasOn₁ (FinSeq Z) (cimg Y Z e μ) := hμ.image (cimg_ae he hμ.ult)

theorem isDim_cimg (he : ∀ y, y ∈ Y → app e y ∈ Z) (hμ : IsUltOn (FinSeq Y) μ)
    (h : IsDim Y μ n) : IsDim Z (cimg Y Z e μ) n :=
  ⟨h.1, mem_cimg.2 ⟨pw_subset, ae_of_mem hμ h.2 fun _ hu => WT.cmp_mem_pw he hu⟩⟩

theorem projects_cimg (he : ∀ y, y ∈ Y → app e y ∈ Z) (hμ : IsUltOn (FinSeq Y) μ)
    (hν : IsUltOn (FinSeq Y) ν) (h : Projects Y μ ν) :
    Projects Z (cimg Y Z e μ) (cimg Y Z e ν) := by
  obtain ⟨m, n, hmn, hn, hm, h1⟩ := h
  refine projects_of (isUltOn_cimg he hμ) (isUltOn_cimg he hν) (isDim_cimg he hμ hn)
    (isDim_cimg he hν hm) hmn fun A hA => mem_cimg.2 ⟨fun _ hz => ((mem_sep).1 hz).1, ?_⟩
  obtain ⟨hA1, hA2⟩ := mem_cimg.1 hA
  have h2 := (Projects.ae_iff hμ hν ⟨m, n, hmn, hn, hm, h1⟩ hm).1 hA2
  exact ae_mono hμ h2 fun u hu h3 => (mem_sep).2 ⟨WT.cmp_mem_FinSeq he hu, by
    rwa [WT.rst_cmp_FinSeq hu hm.1]⟩

/-- The images of the measures of a countably complete tower form a countably complete tower. -/
theorem isMeasTower_cimg (he : ∀ y, y ∈ Y → app e y ∈ Z) (h : IsMeasTower Y omega t) :
    IsMeasTower Z omega (lam omega fun n => cimg Y Z e (app t n)) := by
  refine ⟨Subset.refl _, fun n hn => ?_⟩
  rw [app_lam hn]
  refine ⟨(h.isMeasOn₁ hn).cimg he, isDim_cimg he (h.isUltOn hn) (h.isDim hn), fun m hm hm' => ?_⟩
  rw [app_lam hm']
  exact projects_cimg he (h.isUltOn hn) (h.isUltOn hm') (h.projects hn hm hm')

theorem ctblComplete_cimg (he : ∀ y, y ∈ Y → app e y ∈ Z) (h : IsMeasTower Y omega t)
    (hc : CtblComplete t) : CtblComplete (lam omega fun n => cimg Y Z e (app t n)) := by
  intro A hA
  obtain ⟨f, hf, h1⟩ := (h.ctblComplete_iff).1 hc
    (lam omega fun n => sep (FinSeq Y) fun u => cmp e u ∈ app A n) fun n hn => by
      have h2 := hA n hn
      rw [app_lam hn] at h2 ⊢
      exact (mem_cimg.1 h2).2
  refine ⟨cmp e f, (WT.isFunc_cmp he hf).isFn, fun n hn => ?_⟩
  have h2 := h1 n hn
  rw [app_lam hn] at h2
  rw [rst_cmpS hf (mem_omega_subset hn)]
  exact ((mem_sep).1 h2).2

@[defn] protected theorem DP.cTw {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => CTw (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.CTw; prove_def

theorem CTw.mono {S' : V} (h : CTw Z T S x t) (hS : ∀ n, n ∈ (omega : V) → app t n ∈ S') :
    CTw Z T S' x t := ⟨h.1.isFn.isFunc hS, h.2⟩

/-- If a countably complete tower concentrates on `T_x`, then `T_x` has a branch. -/
theorem exists_branch_of_tower (h : IsMeasTower Z omega t) (hc : CtblComplete t)
    (h1 : ∀ n, n ∈ (omega : V) → sect Z T (rst x n) ∈ app t n) :
    ∃ f, IsFunc f omega Z ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ sect Z T (rst x n) := by
  obtain ⟨f, hf, h2⟩ := h.ctblComplete_iff.1 hc (lam omega fun n => sect Z T (rst x n))
    fun n hn => by rw [app_lam hn]; exact h1 n hn
  exact ⟨f, hf, fun n hn => by have := h2 n hn; rwa [app_lam hn] at this⟩

theorem CTw.mem_projM (h : CTw Z T S x t) (hx : IsFunc x omega Y) : x ∈ projM T Y Z :=
  mem_projM_iff_sect.2 ⟨hx, exists_branch_of_tower h.2.1 h.2.2.1 h.2.2.2⟩

/-- The image of a countably complete tower that concentrates on `T_x`, under a map `e` that sends
`T_x` into `T'_{x'}`. -/
theorem CTw.cimg {T' S' x' : V} (he : ∀ y, y ∈ Y → app e y ∈ Z) (h : CTw Y T S x t)
    (hT : ∀ n u, n ∈ (omega : V) → u ∈ FinSeq Y → opair (rst x n) u ∈ T →
      opair (rst x' n) (cmp e u) ∈ T')
    (hS : ∀ n, n ∈ (omega : V) → DerivedModel.cimg Y Z e (app t n) ∈ S') :
    CTw Z T' S' x' (lam omega fun n => DerivedModel.cimg Y Z e (app t n)) := by
  refine ⟨(isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hS n hn,
    isMeasTower_cimg he h.2.1, ctblComplete_cimg he h.2.1 h.2.2.1, fun n hn => ?_⟩
  rw [app_lam hn]
  refine mem_cimg.2 ⟨sect_subset, ae_of_mem (h.2.1.isUltOn hn) (h.2.2.2 n hn) fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := mem_sect.1 hu
  exact mem_sect.2 ⟨WT.cmp_mem_FinSeq he h1, hT n u hn h1 h2⟩

/-! ### Weak homogeneity -/

/-- **Witnesses for weak homogeneity.** Let `μ_s`, for `s ∈ Y^{<ω}`, be `κ`-additive measures. The
tree `T` is `κ`-weakly homogeneous if each `x ∈ p[T]` has a sequence `⟨i_k⟩` for which the measures
`μ_{x ↾ i_k}` form a countably complete tower that concentrates on `T_x`. -/
theorem isWHTree_of (hT : IsTr Y Z T) {M : V → V}
    (hμ : ∀ s, s ∈ FinSeq Y → IsMeasOn κ (FinSeq Z) (M s) ∧ IsMeasOn₁ (FinSeq Z) (M s))
    (h : ∀ x, x ∈ projM T Y Z → ∃ t, IsMeasTower Z omega t ∧ CtblComplete t ∧
      (∀ n, n ∈ (omega : V) → sect Z T (rst x n) ∈ app t n) ∧
      ∀ n, n ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ app t n = M (rst x i))
    (hM : DT fun c : Fin 1 → V => M (c 0) := by prove_def) : IsWHTree κ Y Z T := by
  have hM' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => M (f c) := fun hf =>
    hM.subst (t := fun _ => _) fun _ => hf
  have hμ' : ∀ s, s ∈ FinSeq Y → app (lam (FinSeq Y) M) s = M s := fun s hs => app_lam hs hM
  refine ⟨hT, lam (FinSeq Y) M, (isFn_lam _ hM).isFunc fun s hs => ?_, fun s hs => ?_,
    fun x hx => ⟨fun hxT => ?_, ?_⟩⟩
  · rw [hμ' s hs]; exact mem_meas₁.2 (hμ s hs).2
  · rw [hμ' s hs]; exact mem_meas.2 (hμ s hs).1
  · obtain ⟨t, ht, htc, h1, h2⟩ := h x hxT
    obtain ⟨i, hi, h3⟩ := exists_fn (R := fun n i => i ∈ (omega : V) ∧ app t n = M (rst x i)) omega
      h2
    have h4 : ∀ n, n ∈ (omega : V) → app t n = app (subTwr (lam (FinSeq Y) M) x i) n :=
      fun n hn => by
        rw [app_subTwr hn, hμ' _ (hx.rst_mem_FinSeq (h3 n hn).1)]; exact (h3 n hn).2
    refine ⟨i, mem_Rl.2 (hi.isFunc fun n hn => (h3 n hn).1), ht.congr h4, htc.congr h4,
      fun n hn => ?_⟩
    rw [← app_subTwr hn, ← h4 n hn]; exact h1 n hn
  · rintro ⟨i, hi, ht, htc, h1⟩
    exact mem_projM_iff_sect.2 ⟨hx, exists_branch_of_tower ht htc fun n hn => by
      rw [app_subTwr hn]; exact h1 n hn⟩

/-- A tree `T` on `ω × Z` is `κ`-weakly homogeneous if a countable set `σ` of `κ`-additive measures
has, for each `x ∈ p[T]`, a countably complete tower of elements of `σ` that concentrates on `T_x`.
This is the direction of Proposition 2.13 that is used in Section 4. -/
theorem isWHTree_of_countable {σ : V} (hT : IsTr omega Z T)
    (h1 : ∀ μ, μ ∈ σ → IsMeasOn κ (FinSeq Z) μ ∧ IsMeasOn₁ (FinSeq Z) μ) (h2 : σ ≼ᶜ omega)
    (h : ∀ x, x ∈ projM T omega Z → ∃ t, CTw Z T σ x t) : IsWHTree κ omega Z T :=
  (isWHTree_omega_iff hT).2 ⟨σ, fun μ hμ => mem_meas.2 (h1 μ hμ).1,
    fun μ hμ => mem_meas₁.2 (h1 μ hμ).2, h2, fun x hx =>
      ⟨fun hxT => h x hxT, fun ⟨_, ht⟩ => CTw.mem_projM ht (mem_Rl.1 hx)⟩⟩

/-- A `κ`-weakly homogeneous tree is `κ'`-weakly homogeneous for `κ' ≤ κ`. -/
theorem IsWHTree.mono (h : IsWHTree κ Y Z T) (hκ : κ' ⊆ κ) : IsWHTree κ' Y Z T :=
  let ⟨h1, μ, h2, h3, h4⟩ := h
  ⟨h1, μ, h2, fun s hs => meas_mono hκ _ (h3 s hs), h4⟩

/-- A tree with an empty projection is weakly homogeneous. -/
theorem isWHTree_of_empty (hT : IsTr Y Z T) (h : ∀ x, x ∉ projM T Y Z) : IsWHTree κ Y Z T :=
  isWHTree_of hT (M := fun _ => prin (FinSeq Z) ∅)
    (fun _ _ => ⟨isMeasOn_prin (empty_mem_FinSeq _) κ, isMeasOn₁_prin (empty_mem_FinSeq _)⟩)
    fun x hx => (h x hx).elim

end Images

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UP.cTw {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => CTw (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.CTw; prove_up

end Uniform

end DerivedModel
