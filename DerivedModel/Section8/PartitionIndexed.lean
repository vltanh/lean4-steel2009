module

public import DerivedModel.Section8.MeasuresOrder
public import DerivedModel.Section8.PartitionFlip

/-!
# The function that flips towers, with the indices of the measures

The function `F` of the construction of Lemma 8.7 (`flF`) commutes with projections, but it is not
injective: a measure of dimension one that is principal at `⟨α⟩` goes to the measure that is given by the
values `f(⟨α⟩)` of the functions `f` alone, and this measure is the same for all `α`. So `F(μ)` can project
to `F(ν)` although `μ` does not project to `ν`. This file corrects the function: each coordinate `α_i` of
the sequences is replaced by a code of the pair of `α_i` and the index of the projection `μ_i` in the
ordinal definable enumeration `measIx κ` of the measures on `κ^{<ω}`.

* `cdp θ a e`: the code of the pair of ordinals `a`, `e` below `θ`, the rank of the pair in the order of
  `θ × θ` in which the maximum comes first. For `θ = Θ` the codes are below `Θ` (`cdp_mem_theta`), and the
  codes of the pairs of elements of `γ` are below the code of `(γ, γ)` (`cdp_mem_cdp`).
* `ixS κ θ μ s`: the sequence of the codes of the pairs of `s(i)` and the index of `mprj κ (i + 1) μ`.
* `ixM κ l θ μ`: the image of `F(μ)` under `ixS κ θ μ`. `ixF κ l θ`: this function on `meas₁ κ`.
* `AD.projects_ixM_iff`: `μ` projects to `ν` if and only if `ixM κ l θ μ` projects to `ixM κ l θ ν`.
* `AD.ctblComplete_ixM_iff`: for a tower the images under `ixM` and under `flM` are both countably complete
  or both not.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The order of the pairs of elements of the ordinal `θ` in which the maximum comes first, then the first
component, then the second component. -/
noncomputable def gpR (θ : V) : V := sep (prod (prod θ θ) (prod θ θ)) fun q =>
  opair (opair (pfst (pfst q) ∪ psnd (pfst q)) (pfst q))
    (opair (pfst (psnd q) ∪ psnd (psnd q)) (psnd q)) ∈
      lexR (memR θ) θ (lexR (memR θ) θ (memR θ) θ) (prod θ θ)

@[defn] protected theorem DT.gpR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => gpR (f c) := by
  unfold DerivedModel.gpR; prove_def

/-- The code of the pair of the ordinals `a` and `e` below `θ`. -/
noncomputable def cdp (θ a e : V) : V := app (wrk (gpR θ) (prod θ θ)) (opair a e)

@[defn] protected theorem DT.cdp {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => cdp (f c) (g c) (h c) := by unfold DerivedModel.cdp; prove_def

/-- The sequence of the codes of the pairs of `s(i)` and the index of the projection of `μ` to
`κ^{i+1}`. -/
noncomputable def ixS (κ θ μ s : V) : V :=
  lam (dom s) fun i => cdp θ (app s i) (measIx κ (mprj κ (succ i) μ))

@[defn] protected theorem DT.ixS {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => ixS (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.ixS; prove_def

/-- The image of the measure `F(μ)` under the map that joins the index of the projection of `μ` to each
coordinate. -/
noncomputable def ixM (κ l θ μ : V) : V := sep (power (FinSeq θ)) fun A =>
  sep (FinSeq θ) (fun s => ixS κ θ μ s ∈ A) ∈ flM κ l θ μ

@[defn] protected theorem DT.ixM {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => ixM (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.ixM; prove_def

/-- **The corrected function** of Lemma 8.7 on the measures on `κ^{<ω}`. -/
noncomputable def ixF (κ l θ : V) : V := lam (meas₁ κ) fun μ => ixM κ l θ μ

@[defn] protected theorem DT.ixF {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => ixF (f₁ c) (f₂ c) (f₃ c) := by
  unfold DerivedModel.ixF; prove_def

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.gpR (h₁ : UT f₁) : UT fun A c => gpR (f₁ A c) := by
  unfold DerivedModel.gpR; prove_up

@[defnu] protected theorem UT.cdp (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => cdp (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.cdp; prove_up

@[defnu] protected theorem UT.ixS (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => ixS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.ixS; prove_up

@[defnu] protected theorem UT.ixM (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => ixM (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.ixM; prove_up

/-- One formula without parameters defines the corrected function in all models of ZF. -/
@[defnu] protected theorem UT.ixF (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => ixF (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.ixF; prove_up

end Uniform

variable {V : Type u} [L.Structure V] [IsZF V] {κ l θ μ ν n m s t a a' e e' γ A : V}

/-! ### Codes of pairs of ordinals -/

theorem opair_mem_gpR {p q : V} (hp : p ∈ prod θ θ) (hq : q ∈ prod θ θ) : opair p q ∈ gpR θ ↔
    opair (opair (pfst p ∪ psnd p) p) (opair (pfst q ∪ psnd q) q) ∈
      lexR (memR θ) θ (lexR (memR θ) θ (memR θ) θ) (prod θ θ) := by
  rw [gpR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨hp, hq⟩]

theorem isWellOn_gpR (hθ : IsOrd θ) : IsWellOn (gpR θ) (prod θ θ) := by
  have hW := isWellOn_memR hθ
  refine (isWellOn_lexR hW (isWellOn_lexR hW hW)).of_inj
    (F := fun p => opair (pfst p ∪ psnd p) p) (fun p hp => ?_)
    (fun p q _ _ h => (opair_inj.1 h).2) fun p q hp hq => opair_mem_gpR hp hq
  obtain ⟨a, e, ha, he, rfl⟩ := mem_prod.1 hp
  rw [pfst_opair, psnd_opair]
  exact opair_mem_prod.2 ⟨hθ.union_mem ha he, hp⟩

theorem isOrd_cdp (hθ : IsOrd θ) (ha : a ∈ θ) (he : e ∈ θ) : IsOrd (cdp θ a e) :=
  (isWellOn_gpR hθ).isOrd_wrk (opair_mem_prod.2 ⟨ha, he⟩)

/-- The code determines the pair. -/
theorem cdp_inj (hθ : IsOrd θ) (ha : a ∈ θ) (he : e ∈ θ) (ha' : a' ∈ θ) (he' : e' ∈ θ)
    (h : cdp θ a e = cdp θ a' e') : a = a' ∧ e = e' :=
  opair_inj.1 ((isWellOn_gpR hθ).wrk_inj (opair_mem_prod.2 ⟨ha, he⟩) (opair_mem_prod.2 ⟨ha', he'⟩) h)

/-- The codes of the pairs of elements of `γ` are below the code of `(γ, γ)`. -/
theorem cdp_mem_cdp (hθ : IsOrd θ) (hγ : γ ∈ θ) (ha : a ∈ γ) (he : e ∈ γ) :
    cdp θ a e ∈ cdp θ γ γ := by
  have ha' := hθ.trans ha hγ
  have he' := hθ.trans he hγ
  have h1 : opair a e ∈ prod θ θ := opair_mem_prod.2 ⟨ha', he'⟩
  have h2 : opair γ γ ∈ prod θ θ := opair_mem_prod.2 ⟨hγ, hγ⟩
  have h3 : γ ∪ γ = γ := SetModel.ext fun z => by rw [mem_union, or_self]
  refine ((isWellOn_gpR hθ).wrk_mem_iff h1 h2).2 ((opair_mem_gpR h1 h2).2 ?_)
  rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair, h3]
  exact opair_mem_lexR.2 ⟨⟨⟨hθ.union_mem ha' he', h1⟩, hγ, h2⟩,
    .inl (opair_mem_memR.2 ⟨hθ.union_mem ha' he', hγ, (hθ.mem hγ).union_mem ha he⟩)⟩

/-- The codes of the pairs of ordinals below `Θ` are below `Θ`. -/
theorem cdp_mem_theta (hθ : IsTheta θ) (ha : a ∈ θ) (he : e ∈ θ) : cdp θ a e ∈ θ := by
  have hO := hθ.isOrd
  have hγ := hO.union_mem ha he
  have hγO := hO.mem hγ
  have hp : opair a e ∈ prod θ θ := opair_mem_prod.2 ⟨ha, he⟩
  have hI : IsImR (succ (a ∪ e)) :=
    hθ.isImR (hθ.isLim.2.2 _ hγ) (succ_ne_empty _)
  refine wrk_mem_theta hθ (isWellOn_gpR hO) hp ((hI.prod hI).of_subset (fun q hq => ?_)
    ⟨_, (mem_sep).2 ⟨hp, .inr rfl⟩⟩)
  have hsub : ∀ {x}, IsOrd x → x ⊆ a ∪ e → x ∈ succ (a ∪ e) := fun hx h1 =>
    (hx.mem_succ_iff hγO).2 h1
  have hl : a ⊆ a ∪ e := fun z hz => mem_union.2 (.inl hz)
  have hr : e ⊆ a ∪ e := fun z hz => mem_union.2 (.inr hz)
  obtain ⟨hq, h1 | rfl⟩ := (mem_sep).1 hq
  · obtain ⟨b, c, hb, hc, rfl⟩ := mem_prod.1 hq
    have h2 := (opair_mem_gpR hq hp).1 h1
    rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair] at h2
    have h3 : b ∪ c ⊆ a ∪ e := (opair_mem_lexR.1 h2).2.elim
      (fun h3 => hγO.1 _ (opair_mem_memR.1 h3).2.2) fun h3 => h3.1 ▸ Subset.refl _
    exact opair_mem_prod.2 ⟨hsub (hO.mem hb) fun z hz => h3 z (mem_union.2 (.inl hz)),
      hsub (hO.mem hc) fun z hz => h3 z (mem_union.2 (.inr hz))⟩
  · exact opair_mem_prod.2 ⟨hsub (hO.mem ha) hl, hsub (hO.mem he) hr⟩

/-! ### The measures with indices -/

theorem dom_ixS : dom (ixS κ θ μ s) = dom s := (isFn_lam _).dom_eq

theorem app_ixS {i : V} (hi : i ∈ dom s) :
    app (ixS κ θ μ s) i = cdp θ (app s i) (measIx κ (mprj κ (succ i) μ)) := app_lam hi

theorem mem_ixM : A ∈ ixM κ l θ μ ↔
    A ⊆ FinSeq θ ∧ sep (FinSeq θ) (fun s => ixS κ θ μ s ∈ A) ∈ flM κ l θ μ := by
  rw [ixM, mem_sep, mem_power]

theorem app_ixF (hμ : μ ∈ meas₁ κ) : app (ixF κ l θ) μ = ixM κ l θ μ := app_lam hμ

/-- The sequence of codes of a restriction, for the projection of the measure. -/
theorem ixS_rst (hs : s ∈ FinSeq θ) (hm : m ∈ (omega : V)) (hmd : m ⊆ dom s) :
    ixS κ θ (mprj κ m μ) (rst s m) = rst (ixS κ θ μ s) m := by
  have hsF := isFunc_of_mem_FinSeq hs
  have hd : dom (rst s m) = m := (hsF.rst hmd).dom_eq
  rw [ixS, ixS, SetModel.rst_lam (by prove_def) hmd, hd]
  exact lam_congr fun i hi => by
    rw [hsF.app_rst hmd hi, mprj_mprj hm (succ_subset_of_mem_omega hm hi)]

variable (hA : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hκ : κ ∈ θ)

section

include hA hdc hθ hκ

theorem AD.measIx_mprj_mem (hμ : IsMeasOn₁ (FinSeq κ) μ) (hm : m ∈ (omega : V)) :
    measIx κ (mprj κ m μ) ∈ θ :=
  AD.measIx_mem_theta hA hdc hθ hκ (mem_meas₁.2 (hμ.mprj hm))

theorem AD.ixS_mem (hμ : IsMeasOn₁ (FinSeq κ) μ) (hs : s ∈ FinSeq θ) : ixS κ θ μ s ∈ FinSeq θ := by
  have hd := dom_mem_omega hs
  exact mem_FinSeq.2 ⟨dom s, hd, (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]
    exact cdp_mem_theta hθ ((isFunc_of_mem_FinSeq hs).app_mem hi)
      (AD.measIx_mprj_mem hA hdc hθ hκ hμ (succ_mem_omega (mem_omega_of_mem hd hi)))⟩

/-- A property holds almost everywhere for the measure with indices if it holds at the sequence of the codes
for almost all sequences. -/
theorem AD.ae_ixM_iff (hμ : IsMeasOn₁ (FinSeq κ) μ) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (FinSeq θ) P ∈ ixM κ l θ μ ↔ sep (FinSeq θ) (fun s => P (ixS κ θ μ s)) ∈ flM κ l θ μ := by
  have hP' : DP fun c : Fin 1 → V => P (ixS κ θ μ (c 0)) := DP.comp₁ hP (by prove_def)
  have hs : sep (FinSeq θ) P ⊆ FinSeq θ := fun _ hz => ((mem_sep hP).1 hz).1
  rw [mem_ixM, and_iff_right hs]
  refine ae_congr (fun s hs => ?_) (by prove_def) hP'
  rw [mem_sep hP, and_iff_right (AD.ixS_mem hA hdc hθ hκ hμ hs)]

end

variable (hF : FlipHyp κ l θ)

include hA hdc hθ hκ hF

theorem AD.isMeasOn₁_ixM (hμ : IsMeasOn₁ (FinSeq κ) μ) : IsMeasOn₁ (FinSeq θ) (ixM κ l θ μ) := by
  have h1 := hF.isMeasOn₁_flM hμ
  refine ⟨h1.ult.map (F := ixS κ θ μ) (by prove_def) fun s hs => AD.ixS_mem hA hdc hθ hκ hμ hs,
    fun F hF' hFc => (AD.ae_ixM_iff hA hdc hθ hκ hμ).2 ?_⟩
  exact h1.ae_ball hFc (P := fun A s => ixS κ θ μ s ∈ A) fun A hA => (mem_ixM.1 (hF' A hA)).2

theorem AD.isDim_ixM (hμ : IsMeasOn₁ (FinSeq κ) μ) (hn : IsDim κ μ n) : IsDim θ (ixM κ l θ μ) n :=
  ⟨hn.1, (AD.ae_ixM_iff hA hdc hθ hκ hμ).2 (ae_mono (hF.isMeasOn₁_flM hμ).ult
    (hF.isDim_flM hμ.ult hn).ae_dom fun _ _ h1 => dom_ixS.trans h1)⟩

theorem AD.isDim_ixM_iff (hμ : IsMeasOn₁ (FinSeq κ) μ) : IsDim κ μ n ↔ IsDim θ (ixM κ l θ μ) n := by
  obtain ⟨m, hm⟩ := hμ.exists_isDim
  have h1 := AD.isDim_ixM hA hdc hθ hκ hF hμ hm
  exact ⟨AD.isDim_ixM hA hdc hθ hκ hF hμ, fun h2 =>
    h1.unique (AD.isMeasOn₁_ixM hA hdc hθ hκ hF hμ).ult h2 ▸ hm⟩

/-- The function with indices commutes with projections. -/
theorem AD.mprj_ixM (hμ : IsMeasOn₁ (FinSeq κ) μ) (hn : IsDim κ μ n) (hm : m ∈ (omega : V))
    (hmn : m ⊆ n) : mprj θ m (ixM κ l θ μ) = ixM κ l θ (mprj κ m μ) := by
  have hν := hμ.mprj hm
  refine (ult_eq_of_subset (AD.isMeasOn₁_ixM hA hdc hθ hκ hF hν).ult
    (isUltOn_mprj (AD.isMeasOn₁_ixM hA hdc hθ hκ hF hμ).ult hm) fun A hA' => ?_).symm
  obtain ⟨hAs, h1⟩ := mem_ixM.1 hA'
  rw [← hF.mprj_flM hμ hn hm hmn] at h1
  refine mem_mprj.2 ⟨hAs, (AD.ae_ixM_iff hA hdc hθ hκ hμ).2 ?_⟩
  have hU := (hF.isMeasOn₁_flM hμ).ult
  refine ae_mono hU (ae_and hU (mem_mprj.1 h1).2 (hF.isDim_flM hμ.ult hn).ae_dom) fun s hs h2 => ?_
  rw [← ixS_rst hs hm (by rw [h2.2]; exact hmn)]; exact ((mem_sep).1 h2.1).2

/-- The last coordinate of almost all sequences of codes contains the index of the measure. -/
theorem AD.ae_ixM_last {j : V} (hμ : IsMeasOn₁ (FinSeq κ) μ) (hj : IsDim κ μ (succ j)) :
    sep (FinSeq θ) (fun s => ∃ a, a ∈ θ ∧ app s j = cdp θ a (measIx κ μ)) ∈ ixM κ l θ μ := by
  refine (AD.ae_ixM_iff hA hdc hθ hκ hμ).2 (ae_mono (hF.isMeasOn₁_flM hμ).ult
    (hF.isDim_flM hμ.ult hj).ae_dom fun s hs h1 => ?_)
  have hjs : j ∈ dom s := h1 ▸ mem_succ.2 (.inr rfl)
  exact ⟨app s j, (isFunc_of_mem_FinSeq hs).app_mem hjs, by rw [app_ixS hjs, mprj_self hμ.ult hj]⟩

/-- **The function with indices is injective.** -/
theorem AD.ixM_inj (hμ : IsMeasOn₁ (FinSeq κ) μ) (hν : IsMeasOn₁ (FinSeq κ) ν)
    (h : ixM κ l θ μ = ixM κ l θ ν) : μ = ν := by
  obtain ⟨n, hn⟩ := hμ.exists_isDim
  have hn' : IsDim κ ν n :=
    (AD.isDim_ixM_iff hA hdc hθ hκ hF hν).2 (h ▸ AD.isDim_ixM hA hdc hθ hκ hF hμ hn)
  rcases omega_cases hn.1 with rfl | ⟨j, -, rfl⟩
  · rw [(isDim_zero_iff hμ.ult).1 hn, (isDim_zero_iff hν.ult).1 hn']
  · have h1 := AD.ae_ixM_last hA hdc hθ hκ hF hμ hn
    have h2 := AD.ae_ixM_last hA hdc hθ hκ hF hν hn'
    rw [← h] at h2
    have hU := (AD.isMeasOn₁_ixM hA hdc hθ hκ hF hμ).ult
    obtain ⟨s, -, ⟨a, ha, h3⟩, b, hb, h4⟩ := ae_exists hU (ae_and hU h1 h2)
    have hμ' := mem_meas₁.2 hμ
    have hν' := mem_meas₁.2 hν
    exact AD.measIx_inj hA hdc hθ hκ hμ' hν' (cdp_inj hθ.isOrd ha
      (AD.measIx_mem_theta hA hdc hθ hκ hμ') hb (AD.measIx_mem_theta hA hdc hθ hκ hν')
      (h3.symm.trans h4)).2

/-- **Clause (b) of Lemma 8.7**: `μ` projects to `ν` if and only if the image of `μ` projects to the image
of `ν`. -/
theorem AD.projects_ixM_iff (hμ : IsMeasOn₁ (FinSeq κ) μ) (hν : IsMeasOn₁ (FinSeq κ) ν) :
    Projects κ μ ν ↔ Projects θ (ixM κ l θ μ) (ixM κ l θ ν) := by
  obtain ⟨n, hn⟩ := hμ.exists_isDim
  obtain ⟨m, hm⟩ := hν.exists_isDim
  have hμ' := (AD.isMeasOn₁_ixM hA hdc hθ hκ hF hμ).ult
  have hν' := (AD.isMeasOn₁_ixM hA hdc hθ hκ hF hν).ult
  have hn' := AD.isDim_ixM hA hdc hθ hκ hF hμ hn
  have hm' := AD.isDim_ixM hA hdc hθ hκ hF hν hm
  constructor
  · intro hp
    have hmn := hp.dim_subset hμ.ult hν.ult hn hm
    rw [hp.eq_mprj hμ.ult hν.ult hm, ← AD.mprj_ixM hA hdc hθ hκ hF hμ hn hm.1 hmn]
    exact projects_mprj hμ' hn' hm.1 hmn
  · intro hp
    have hmn := hp.dim_subset hμ' hν' hn' hm'
    have h1 := hp.eq_mprj hμ' hν' hm'
    rw [AD.mprj_ixM hA hdc hθ hκ hF hμ hn hm.1 hmn] at h1
    rw [AD.ixM_inj hA hdc hθ hκ hF hν (hμ.mprj hm.1) h1]
    exact projects_mprj hμ.ult hn hm.1 hmn

/-- For each measure `μ` there is `β < Θ` such that the measure with indices concentrates on `β^{<ω}`. The
bound depends on the index of `μ`. A common bound for a small set of measures is stated for `flM` only
(`AD.exists_flM_bound`). -/
theorem AD.exists_ixM_bound {β₀ : V} (hμ : IsMeasOn₁ (FinSeq κ) μ) (hβ₀ : β₀ ∈ θ)
    (h1 : FinSeq β₀ ∈ flM κ l θ μ) : ∃ β, β ∈ θ ∧ FinSeq β ∈ ixM κ l θ μ := by
  have hO := hθ.isOrd
  obtain ⟨n, hn⟩ := hμ.exists_isDim
  obtain ⟨ε, hε, h2⟩ : ∃ ε, ε ∈ θ ∧ ∀ i, i ∈ n → measIx κ (mprj κ (succ i) μ) ∈ ε := by
    refine omega_induction (P := fun n => ∃ ε, ε ∈ θ ∧ ∀ i, i ∈ n →
      measIx κ (mprj κ (succ i) μ) ∈ ε) (by prove_def)
      ⟨∅, hO.trans empty_mem_omega hθ.omega_mem, fun i hi => (notMem_empty i hi).elim⟩
      (fun k hk ⟨ε, hε, h2⟩ => ?_) hn.1
    refine ⟨ε ∪ succ (measIx κ (mprj κ (succ k) μ)), hO.union_mem hε
      (hθ.isLim.2.2 _ (AD.measIx_mprj_mem hA hdc hθ hκ hμ (succ_mem_omega hk))), fun i hi => ?_⟩
    rcases mem_succ.1 hi with h3 | rfl
    · exact mem_union.2 (.inl (h2 i h3))
    · exact mem_union.2 (.inr (mem_succ.2 (.inr rfl)))
  have hγ := hO.union_mem hβ₀ hε
  have hβ := cdp_mem_theta hθ hγ hγ
  refine ⟨_, hβ, mem_ixM.2 ⟨fun s hs => ?_, ?_⟩⟩
  · obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨m, hm, hs.isFn.isFunc fun a ha => hO.1 _ hβ _ (hs.app_mem ha)⟩
  · have hU := (hF.isMeasOn₁_flM hμ).ult
    refine ae_of_mem hU (hU.inter _ _ h1 (hF.isDim_flM hμ.ult hn).2) fun s hs => ?_
    obtain ⟨hs, hs'⟩ := mem_inter.1 hs
    have hd := (mem_pw.1 hs').2
    refine mem_FinSeq.2 ⟨dom s, dom_mem_omega hs, (isFn_lam _).isFunc fun i hi => ?_⟩
    rw [app_lam hi]
    exact cdp_mem_cdp hO hγ (mem_union.2 (.inl ((isFunc_of_mem_FinSeq hs).app_mem hi)))
      (mem_union.2 (.inr (h2 i (hd ▸ hi))))

/-- **For a tower the indices do not change the countable completeness** of the image. -/
theorem AD.ctblComplete_ixM_iff (ht : IsMeasTower κ omega t) :
    CtblComplete (lam omega fun n => ixM κ l θ (app t n)) ↔
      CtblComplete (lam omega fun n => flM κ l θ (app t n)) := by
  have hO := hθ.isOrd
  have hix : ∀ {i}, i ∈ (omega : V) → measIx κ (app t (succ i)) ∈ θ := fun hi =>
    AD.measIx_mem_theta hA hdc hθ hκ (mem_meas₁.2 (ht.isMeasOn₁ (succ_mem_omega hi)))
  -- the sequence of codes for the measures of the tower
  have hcd : ∀ {n s i}, n ∈ (omega : V) → dom s = n → i ∈ n →
      app (ixS κ θ (app t n) s) i = cdp θ (app s i) (measIx κ (app t (succ i))) :=
    fun {n s i} hn hs hi => by
      rw [app_ixS (hs.symm ▸ hi), ht.mprj_eq hn (succ_mem_omega (mem_omega_of_mem hn hi))
        (succ_subset_of_mem_omega hn hi)]
  constructor
  · intro hc A hA'
    obtain ⟨B, hB⟩ : ∃ B, ∀ n, n ∈ (omega : V) → app B n = sep (FinSeq θ) fun u =>
        ∃ s, s ∈ FinSeq θ ∧ dom s = n ∧ s ∈ app A n ∧ u = ixS κ θ (app t n) s :=
      ⟨lam omega fun n => sep (FinSeq θ) fun u =>
        ∃ s, s ∈ FinSeq θ ∧ dom s = n ∧ s ∈ app A n ∧ u = ixS κ θ (app t n) s, fun n hn => app_lam hn⟩
    obtain ⟨y, hy, h1⟩ := hc B fun n hn => by
      have h2 := hA' n hn
      have hU := (hF.isMeasOn₁_flM (ht.isMeasOn₁ hn)).ult
      rw [app_lam hn] at h2 ⊢
      rw [hB n hn]
      refine (AD.ae_ixM_iff hA hdc hθ hκ (ht.isMeasOn₁ hn)).2 (ae_of_mem hU
        (hU.inter _ _ h2 (hF.isDim_flM (ht.isUltOn hn) (ht.isDim hn)).2) fun s hs => ?_)
      obtain ⟨hs, hs'⟩ := mem_inter.1 hs
      exact ⟨s, (mem_pw.1 hs').1, (mem_pw.1 hs').2, hs, rfl⟩
    refine ⟨lam omega fun i => sUnion (sep θ fun a => app y i = cdp θ a (measIx κ (app t (succ i)))),
      isFn_lam _, fun n hn => ?_⟩
    have h2 := h1 n hn
    rw [hB n hn] at h2
    obtain ⟨-, s, hs, hd, hsA, h3⟩ := (mem_sep).1 h2
    have hsF := isFunc_of_mem_FinSeq hs
    rw [hd] at hsF
    have hnω := mem_omega_subset hn
    have h4 : rst (lam omega fun i => sUnion (sep θ fun a =>
        app y i = cdp θ a (measIx κ (app t (succ i))))) n = s :=
      ((isFn_lam _).rst hnω).ext hsF.isFn fun i hi => by
        have hiω := hnω i hi
        have h5 : app y i = cdp θ (app s i) (measIx κ (app t (succ i))) := by
          rw [← hcd hn hd hi, ← h3, hy.app_rst hnω hi]
        rw [(isFn_lam _).app_rst hnω hi, app_lam hiω]
        refine SetModel.ext fun z => ?_
        rw [mem_sUnion]
        constructor
        · rintro ⟨a, ha, hz⟩
          obtain ⟨ha, h6⟩ := (mem_sep).1 ha
          rwa [(cdp_inj hO ha (hix hiω) (hsF.app_mem hi) (hix hiω) (h6.symm.trans h5)).1] at hz
        · exact fun hz => ⟨app s i, (mem_sep).2 ⟨hsF.app_mem hi, h5⟩, hz⟩
    rw [h4]; exact hsA
  · intro hc A hA'
    obtain ⟨B, hB⟩ : ∃ B, ∀ n, n ∈ (omega : V) → app B n = sep (FinSeq θ) fun s =>
        dom s = n ∧ ixS κ θ (app t n) s ∈ app A n :=
      ⟨lam omega fun n => sep (FinSeq θ) fun s => dom s = n ∧ ixS κ θ (app t n) s ∈ app A n,
        fun n hn => app_lam hn⟩
    obtain ⟨x, hx, h1⟩ := hc B fun n hn => by
      have h2 := hA' n hn
      have hU := (hF.isMeasOn₁_flM (ht.isMeasOn₁ hn)).ult
      rw [app_lam hn] at h2 ⊢
      rw [hB n hn]
      exact ae_and hU (hF.isDim_flM (ht.isUltOn hn) (ht.isDim hn)).ae_dom (mem_ixM.1 h2).2
    refine ⟨lam omega fun i => cdp θ (app x i) (measIx κ (app t (succ i))), isFn_lam _, fun n hn => ?_⟩
    have h2 := h1 n hn
    rw [hB n hn] at h2
    obtain ⟨-, hd, h3⟩ := (mem_sep).1 h2
    have hnω := mem_omega_subset hn
    have h4 : rst (lam omega fun i => cdp θ (app x i) (measIx κ (app t (succ i)))) n =
        ixS κ θ (app t n) (rst x n) := by
      have h5 : IsFn (ixS κ θ (app t n) (rst x n)) n := by
        have h6 : IsFn (ixS κ θ (app t n) (rst x n)) (dom (rst x n)) := isFn_lam _
        rwa [hd] at h6
      exact ((isFn_lam _).rst hnω).ext h5 fun i hi => by
        rw [(isFn_lam _).app_rst hnω hi, app_lam (hnω i hi), hcd hn hd hi, hx.app_rst hnω hi]
    rw [h4]; exact h3

end DerivedModel
