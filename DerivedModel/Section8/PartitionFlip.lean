module

public import DerivedModel.Section2.MeasureLemmas
public import SetModel.Determinacy.NotExists
public import SetModel.Determinacy.ExistsPartitionCardinals

/-!
# The function on measures that flips towers

The construction of Lemma 8.7 of J. R. Steel, *The derived model theorem* (after Martin). Let `l` be a
partition cardinal and `κ < l`. A measure `μ` on `κ^{<ω}` of dimension `n` is sent to a measure
`F(μ)` on finite sequences of ordinals:

* `wnS κ n` is `W_n`, the set of the sequences in `κ^{<ω}` of length at most `n`. Its order is the
  Brouwer-Kleene order `kbR (memR κ) κ`, in which `u` comes before the proper initial segments of `u`.
* `pm l R S` of the library is the measure `σ_W` on the increasing functions from `W = (S, R)` to `l` that
  the partition relation gives. `footnote19`: it is a countably complete measure.
* `padF κ f` extends a function `f` on `W_n` by the value `0` to `κ^{<ω}`. `flS κ l μ n f` is the sequence
  `⟨[f ↾ κ^1]_{μ_1}, …, [f ↾ κ^n]_{μ_n}⟩`, where `μ_i` is the projection `mprj κ i μ` of `μ` to `κ^i` and
  `[f]_{μ_i}` is the ordinal `ur (FinSeq κ) l μ_i f` that `f` represents modulo `μ_i`.
* `flM κ l θ μ` is `F(μ)`: `A` has measure one if `flS κ l μ n f ∈ A` for `σ_{W_n}`-almost all `f`.
  `flF κ l θ` is the function `F` on `meas₁ κ`, with values in `meas₁ θ`.

The hypotheses on `κ`, `l`, `θ` are collected in `FlipHyp κ l θ`, and `AD.flipHyp` proves them under `AD`
and dependent choice for the reals. For a measure `μ` on `κ^{<ω}`:

* `FlipHyp.isMeas₁_flM`, `FlipHyp.isDim_flM`: `F(μ)` is a countably complete measure of the dimension of
  `μ`.
* `FlipHyp.mprj_flM`, `FlipHyp.projects_flM`: `F` commutes with projections.
* `FlipHyp.flD_mem`: `F(μ)` concentrates on the set `flD κ l θ μ` of the descending chains in the
  ultrapowers: the sequences `⟨α_1, …, α_n⟩` with `α_i ∈ i_{μ_i}(l)` such that `α_i` is below the image of
  `α_k` under the map from the ultrapower by `μ_k` to the ultrapower by `μ_i`, for `k < i`.
* `FlipHyp.finSeq_mem_flM`: `F(μ)` concentrates on `β^{<ω}` if `β` contains the ordinals `i_{μ_i}(l)`.
  `AD.exists_flM_bound`: one `β < Θ` serves for a set of measures of size less than `Θ`.
* `FlipHyp.isTower_flM`, `FlipHyp.ctblComplete_iff`: `F` sends a tower to a tower, and exactly one of the
  two is countably complete.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Definitions -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set `W_n` of the finite sequences of elements of `κ` of length at most `n`. -/
noncomputable def wnS (κ n : V) : V := sep (FinSeq κ) fun u => dom u ⊆ n

@[defn] protected theorem DT.wnS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => wnS (f c) (g c) := by unfold DerivedModel.wnS; prove_def

/-- The dimension of the measure `μ` on `κ^{<ω}`. -/
noncomputable def dimM (κ μ : V) : V := sUnion (sep omega fun n => IsDim κ μ n)

@[defn] protected theorem DT.dimM {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => dimM (f c) (g c) := by unfold DerivedModel.dimM; prove_def

/-- The function `f` on a set of finite sequences, extended by the value `0` to `κ^{<ω}`. -/
noncomputable def padF (κ f : V) : V := lam (FinSeq κ) fun u => app f u

@[defn] protected theorem DT.padF {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => padF (f c) (g c) := by unfold DerivedModel.padF; prove_def

/-- The sequence `⟨[f ↾ κ^1]_{μ_1}, …, [f ↾ κ^n]_{μ_n}⟩` of the ordinals that the restrictions of
`f : W_n → l` represent modulo the projections `μ_i` of `μ`. -/
noncomputable def flS (κ l μ n f : V) : V :=
  lam n fun i => ur (FinSeq κ) l (mprj κ (succ i) μ) (padF κ f)

@[defn] protected theorem DT.flS {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => flS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.flS; prove_def

/-- **The measure `F(μ)`** of Lemma 8.7: `A` has measure one if the sequence `flS κ l μ n f` is in `A` for
almost all `f : W_n → l`, where `n` is the dimension of `μ` and the functions are measured by the
partition measure of the Brouwer-Kleene order of `W_n`. -/
noncomputable def flM (κ l θ μ : V) : V := sep (power (FinSeq θ)) fun A =>
  sep (funcs (wnS κ (dimM κ μ)) l) (fun f => flS κ l μ (dimM κ μ) f ∈ A) ∈
    pm l (kbR (memR κ) κ) (wnS κ (dimM κ μ))

@[defn] protected theorem DT.flM {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => flM (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.flM; prove_def

/-- **The function `F`** of Lemma 8.7 on the measures on `κ^{<ω}`. -/
noncomputable def flF (κ l θ : V) : V := lam (meas₁ κ) fun μ => flM κ l θ μ

@[defn] protected theorem DT.flF {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => flF (f₁ c) (f₂ c) (f₃ c) := by
  unfold DerivedModel.flF; prove_def

/-- The descending chains in the ultrapowers by the projections of `μ`: the sequences `s` of length
`n = dim(μ)` such that `s(i)` is an ordinal of the ultrapower of `l` by `μ_{i+1}`, and is below the image of
`s(k)` for each `k < i`. -/
noncomputable def flD (κ l θ μ : V) : V := sep (FinSeq θ) fun s => dom s = dimM κ μ ∧
  ∀ i, i ∈ dimM κ μ → app s i ∈ jO (FinSeq κ) l (mprj κ (succ i) μ) ∧
    ∀ k, k ∈ i → app s i ∈
      jj (FinSeq κ) l (mprj κ (succ k) μ) (mprj κ (succ i) μ) (succ k) (app s k)

@[defn] protected theorem DT.flD {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => flD (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.flD; prove_def

/-- The hypotheses of the construction: `l` is a partition cardinal above `κ`, the functions from
`κ^{<ω}` to `l` are prewellordered modulo every ultrafilter on `κ^{<ω}`, the ordinals that they represent
are in the ordinal `θ`, and there is dependent choice for these functions and for the subsets of `l`. -/
structure FlipHyp (κ l θ : V) : Prop where
  pc : IsPC l
  mem : κ ∈ l
  ulp : ∀ U, IsUltOn (FinSeq κ) U → IsUlp (FinSeq κ) l U
  bd : ∀ U, IsUltOn (FinSeq κ) U → jO (FinSeq κ) l U ⊆ θ
  dcF : DCon (prod omega (funcs (FinSeq κ) l))
  dcP : DCon (prod omega (power l))

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.wnS (h₁ : UT f₁) (h₂ : UT f₂) : UT fun A c => wnS (f₁ A c) (f₂ A c) := by
  unfold DerivedModel.wnS; prove_up

@[defnu] protected theorem UT.dimM (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => dimM (f₁ A c) (f₂ A c) := by unfold DerivedModel.dimM; prove_up

@[defnu] protected theorem UT.padF (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => padF (f₁ A c) (f₂ A c) := by unfold DerivedModel.padF; prove_up

@[defnu] protected theorem UT.flS (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => flS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.flS; prove_up

@[defnu] protected theorem UT.flM (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => flM (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold DerivedModel.flM; prove_up

/-- One formula without parameters defines the function `F` in all models of ZF. -/
@[defnu] protected theorem UT.flF (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => flF (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.flF; prove_up

end Uniform

variable {V : Type u} [L.Structure V] [IsZF V] {κ l θ μ ν n m k f s t u i A R S β Y Z : V}

/-! ### The partition measures -/

/-- **Footnote 19** (`fn:19`). The measure `σ_W` that the partition relation of `l` gives on the functions
from a well-ordered set `W` of size less than `l` to `l` is a countably complete measure. -/
theorem footnote19 (hl : IsPC l) (hR : IsWellOn R S) (hS : SizeLt S l) :
    IsMeas₁ (funcs S l) (pm l R S) :=
  ⟨isUltOn_pm hl hR hS, fun _ hF hF' =>
    pm_complete hl hR hS ⟨omega, hl.2.1, hF'⟩ (Y := fun A => A) (.var 0) fun A hA => hF A hA⟩

/-! ### Projections and dimensions -/

theorem succ_subset_of_mem_omega (hn : n ∈ (omega : V)) (hi : i ∈ n) : succ i ⊆ n := fun z hz => by
  rcases mem_succ.1 hz with h1 | rfl
  · exact (isOrd_of_mem_omega hn).trans h1 hi
  · exact hi

private theorem subset_of_mem_succ_omega (hn : n ∈ (omega : V)) (hk : k ∈ succ n) : k ⊆ n := by
  rcases mem_succ.1 hk with h1 | rfl
  · exact subset_of_mem_omega hn h1
  · exact Subset.refl _

theorem mprj_mprj (hm : m ∈ (omega : V)) (hkm : k ⊆ m) :
    mprj Z k (mprj Z m μ) = mprj Z k μ := SetModel.ext fun A => by
  have h1 : sep (FinSeq Z) (fun u => rst u k ∈ A) ⊆ FinSeq Z := fun _ h => ((mem_sep).1 h).1
  rw [mem_mprj, mem_mprj, mem_mprj, and_iff_right h1]
  refine and_congr_right fun _ => ae_congr fun u hu => ?_
  rw [mem_sep, rst_rst hkm, and_iff_right (rst_mem_FinSeq_of_mem_omega hu hm)]

theorem mprj_self (hμ : IsUltOn (FinSeq Z) μ) (hn : IsDim Z μ n) : mprj Z n μ = μ :=
  ((Projects.refl hμ hn).eq_mprj hμ hμ hn).symm

/-- The measures of a tower are the projections of the later ones. -/
theorem IsTower.mprj_eq {T : V} (h : IsTower Z T t) (hn : n ∈ T) (hm : m ∈ T) (hmn : m ⊆ n) :
    mprj Z m (app t n) = app t m :=
  ((h.projects hn hmn (h.1 m hm)).eq_mprj (h.isUltOn hn) (h.isUltOn hm) (h.isDim hm)).symm

theorem dimM_eq (hμ : IsUltOn (FinSeq κ) μ) (hn : IsDim κ μ n) : dimM κ μ = n :=
  SetModel.ext fun z => by
    rw [dimM, mem_sUnion]
    constructor
    · rintro ⟨m, hm, hz⟩
      rwa [((mem_sep).1 hm).2.unique hμ hn] at hz
    · exact fun hz => ⟨n, (mem_sep).2 ⟨hn.1, hn⟩, hz⟩

/-! ### The sets `W_n` -/

theorem mem_wnS : u ∈ wnS κ n ↔ u ∈ FinSeq κ ∧ dom u ⊆ n := by rw [wnS, mem_sep]

theorem wnS_subset : wnS κ n ⊆ FinSeq κ := fun _ h => (mem_wnS.1 h).1

theorem wnS_mono (h : m ⊆ n) : wnS κ m ⊆ wnS κ n := fun _ hu =>
  mem_wnS.2 ⟨(mem_wnS.1 hu).1, Subset.trans (mem_wnS.1 hu).2 h⟩

theorem isWellOn_wnS (hκ : IsOrd κ) (hn : n ∈ (omega : V)) : IsWellOn (kbR (memR κ) κ) (wnS κ n) :=
  isWellOn_kbR_of_bounded (isWellOn_memR hκ) wnS_subset hn fun _ hs => (mem_wnS.1 hs).2

/-- A sequence comes before its proper initial segments. -/
theorem opair_rst_mem_kbR (hu : u ∈ FinSeq κ) (hk : k ∈ dom u) :
    opair u (rst u k) ∈ kbR (memR κ) κ := by
  have h1 := rst_mem_FinSeq hu (mem_succ.2 (.inl hk))
  exact opair_mem_kbR.2 ⟨hu, h1.1, k, hk, (rst_rst (Subset.refl k)).symm, .inl h1.2.symm⟩

theorem kbR_trans (hκ : IsOrd κ) : ∀ x, x ∈ FinSeq κ → ∀ y, y ∈ FinSeq κ → ∀ z, z ∈ FinSeq κ →
    opair x y ∈ kbR (memR κ) κ → opair y z ∈ kbR (memR κ) κ → opair x z ∈ kbR (memR κ) κ :=
  fun _ hx _ hy _ hz h1 h2 => opair_mem_kbR.2 ⟨hx, hz,
    (opair_mem_kbR.1 h1).2.2.trans (isWellOn_memR hκ) hx hy hz (opair_mem_kbR.1 h2).2.2⟩

theorem app_padF (hu : u ∈ FinSeq κ) : app (padF κ f) u = app f u := app_lam hu

theorem padF_rst (hf : f ∈ funcs (wnS κ n) l) (h : m ⊆ n) (hu : u ∈ FinSeq κ) (hd : dom u ⊆ m) :
    app (padF κ (rst f (wnS κ m))) u = app (padF κ f) u := by
  rw [app_padF hu, app_padF hu, (mem_funcs.1 hf).app_rst (wnS_mono h) (mem_wnS.2 ⟨hu, hd⟩)]

theorem dom_flS : dom (flS κ l μ n f) = n := (isFn_lam _).dom_eq

theorem app_flS (hi : i ∈ n) :
    app (flS κ l μ n f) i = ur (FinSeq κ) l (mprj κ (succ i) μ) (padF κ f) := app_lam hi

/-! ### The measures `F(μ)` -/

theorem mem_flM (hμ : IsUltOn (FinSeq κ) μ) (hn : IsDim κ μ n) : A ∈ flM κ l θ μ ↔ A ⊆ FinSeq θ ∧
    sep (funcs (wnS κ n) l) (fun f => flS κ l μ n f ∈ A) ∈ pm l (kbR (memR κ) κ) (wnS κ n) := by
  rw [flM, mem_sep, mem_power, dimM_eq hμ hn]

theorem app_flF (hμ : μ ∈ meas₁ κ) : app (flF κ l θ) μ = flM κ l θ μ := app_lam hμ

namespace FlipHyp

variable (h : FlipHyp κ l θ)

include h

theorem isOrd : IsOrd κ := h.pc.smallCard.isOrd.mem h.mem

theorem empty_mem_l : ∅ ∈ l := h.pc.smallCard.isOrd.trans empty_mem_omega h.pc.2.1

/-- The set `κ^{<ω}` has size less than `l`. -/
theorem sizeLt_FinSeq : SizeLt (FinSeq κ) l := by
  have hlO := h.pc.smallCard.isOrd
  refine ⟨κ ∪ omega, hlO.union_mem h.mem h.pc.2.1, (leC_of_subset fun s hs => ?_).trans
    (FinSeq_leC_ord (hlO.mem (hlO.union_mem h.mem h.pc.2.1)) fun _ hz => mem_union.2 (.inr hz))⟩
  obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
  exact mem_FinSeq.2 ⟨m, hm, hs.isFn.isFunc fun a ha => mem_union.2 (.inl (hs.app_mem ha))⟩

theorem sizeLt_wnS : SizeLt (wnS κ n) l := .of_subset wnS_subset h.sizeLt_FinSeq

/-- The measure on the functions from `W_n` to `l` is countably complete. -/
theorem isMeas₁_pm (hn : n ∈ (omega : V)) :
    IsMeas₁ (funcs (wnS κ n) l) (pm l (kbR (memR κ) κ) (wnS κ n)) :=
  footnote19 h.pc (isWellOn_wnS h.isOrd hn) h.sizeLt_wnS

theorem padF_mem (hf : f ∈ funcs (wnS κ n) l) : padF κ f ∈ funcs (FinSeq κ) l :=
  mem_funcs.2 ((isFn_lam _).isFunc fun u hu => by
    rw [app_lam hu]
    by_cases h1 : u ∈ wnS κ n
    · exact (mem_funcs.1 hf).app_mem h1
    · rw [app_eq_empty_of_notMem (by rwa [(mem_funcs.1 hf).dom_eq])]; exact h.empty_mem_l)

theorem flS_mem (hμ : IsUltOn (FinSeq κ) μ) (hn : n ∈ (omega : V)) (hf : f ∈ funcs (wnS κ n) l) :
    flS κ l μ n f ∈ FinSeq θ :=
  mem_FinSeq.2 ⟨n, hn, (isFn_lam _).isFunc fun i hi => by
    have h1 := isUltOn_mprj hμ (succ_mem_omega (mem_omega_of_mem hn hi))
    rw [app_lam hi]; exact h.bd _ h1 _ ((h.ulp _ h1).ur_mem_jO (h.padF_mem hf))⟩

theorem isMeas₁_flM (hμ : IsMeas₁ (FinSeq κ) μ) : IsMeas₁ (FinSeq θ) (flM κ l θ μ) := by
  obtain ⟨n, hn⟩ := hμ.exists_isDim
  have hm : ∀ {A}, A ∈ flM κ l θ μ ↔ _ := mem_flM hμ.ult hn
  have hp := h.isMeas₁_pm hn.1
  refine ⟨?_, fun F hF hF' => hm.2 ⟨fun _ hz => ((mem_sep).1 hz).1, ?_⟩⟩
  · rw [flM, dimM_eq hμ.ult hn]
    exact hp.ult.map (F := flS κ l μ n) (by prove_def) fun f hf => h.flS_mem hμ.ult hn.1 hf
  · refine ae_mono hp.ult (hp.ae_ball hF' (P := fun A f => flS κ l μ n f ∈ A) fun A hA =>
      (hm.1 (hF A hA)).2) fun f hf h1 => (mem_sep).2 ⟨h.flS_mem hμ.ult hn.1 hf, h1⟩

/-- The dimension of `F(μ)` is the dimension of `μ`. -/
theorem isDim_flM (hμ : IsUltOn (FinSeq κ) μ) (hn : IsDim κ μ n) : IsDim θ (flM κ l θ μ) n :=
  ⟨hn.1, (mem_flM hμ hn).2 ⟨pw_subset, ae_of_forall (h.isMeas₁_pm hn.1).ult fun f hf =>
    mem_pw.2 ⟨h.flS_mem hμ hn.1 hf, dom_flS⟩⟩⟩

theorem isDim_flM_iff (hμ : IsMeas₁ (FinSeq κ) μ) : IsDim κ μ n ↔ IsDim θ (flM κ l θ μ) n := by
  obtain ⟨m, hm⟩ := hμ.exists_isDim
  have h1 := h.isDim_flM hμ.ult hm
  exact ⟨h.isDim_flM hμ.ult, fun h2 => h1.unique (h.isMeas₁_flM hμ).ult h2 ▸ hm⟩

/-- The sequence for the restriction of `f` to `W_m` and the projection of `μ` to `κ^m` is the restriction
of the sequence for `f` and `μ`. -/
theorem flS_rst (hμ : IsUltOn (FinSeq κ) μ) (hn : IsDim κ μ n) (hm : m ∈ (omega : V)) (hmn : m ⊆ n)
    (hf : f ∈ funcs (wnS κ n) l) :
    flS κ l (mprj κ m μ) m (rst f (wnS κ m)) = rst (flS κ l μ n f) m := by
  have hf' : rst f (wnS κ m) ∈ funcs (wnS κ m) l :=
    mem_funcs.2 ((mem_funcs.1 hf).rst (wnS_mono hmn))
  rw [flS, flS, SetModel.rst_lam (by prove_def) hmn]
  refine lam_congr fun i hi => ?_
  have hi' := succ_mem_omega (mem_omega_of_mem hm hi)
  have him := succ_subset_of_mem_omega hm hi
  have h1 := isUltOn_mprj hμ hi'
  rw [mprj_mprj hm him, (h.ulp _ h1).ur_eq_iff (h.padF_mem hf') (h.padF_mem hf)]
  refine ae_of_mem h1 (isDim_mprj hμ hn hi' (Subset.trans him hmn)).2 fun u hu => ?_
  obtain ⟨hu, hd⟩ := mem_pw.1 hu
  exact padF_rst hf hmn hu (hd ▸ him)

/-- **`F` commutes with projections.** -/
theorem mprj_flM (hμ : IsMeas₁ (FinSeq κ) μ) (hn : IsDim κ μ n) (hm : m ∈ (omega : V)) (hmn : m ⊆ n) :
    mprj θ m (flM κ l θ μ) = flM κ l θ (mprj κ m μ) := by
  have hν := hμ.mprj hm
  have hd := isDim_mprj hμ.ult hn hm hmn
  refine (ult_eq_of_subset (h.isMeas₁_flM hν).ult (isUltOn_mprj (h.isMeas₁_flM hμ).ult hm)
    fun A hA => ?_).symm
  obtain ⟨hA, h1⟩ := (mem_flM hν.ult hd).1 hA
  refine mem_mprj.2 ⟨hA, (mem_flM hμ.ult hn).2 ⟨fun _ hz => ((mem_sep).1 hz).1, ?_⟩⟩
  refine ae_mono (h.isMeas₁_pm hn.1).ult
    (ae_of_mem (h.isMeas₁_pm hn.1).ult (pm_restrict h.pc.smallCard (wnS_mono hmn) h1)
      (Q := fun f => rst f (wnS κ m) ∈ sep (funcs (wnS κ m) l) fun f => flS κ l (mprj κ m μ) m f ∈ A)
      fun f hf => ((mem_sep).1 hf).2) fun f hf h2 => ?_
  refine (mem_sep).2 ⟨h.flS_mem hμ.ult hn.1 hf, ?_⟩
  rw [← h.flS_rst hμ.ult hn hm hmn hf]; exact ((mem_sep).1 h2).2

/-- If `μ` projects to `ν`, then `F(μ)` projects to `F(ν)`. -/
theorem projects_flM (hμ : IsMeas₁ (FinSeq κ) μ) (hν : IsMeas₁ (FinSeq κ) ν) (hp : Projects κ μ ν) :
    Projects θ (flM κ l θ μ) (flM κ l θ ν) := by
  obtain ⟨m, n, hmn, hn, hm, -⟩ := id hp
  rw [hp.eq_mprj hμ.ult hν.ult hm, ← h.mprj_flM hμ hn hm.1 hmn]
  exact projects_mprj (h.isMeas₁_flM hμ).ult (h.isDim_flM hμ.ult hn) hm.1 hmn

/-- `F` sends a tower to a tower. -/
theorem isTower_flM (ht : IsTower κ omega t) :
    IsTower θ omega (lam omega fun n => flM κ l θ (app t n)) :=
  isTower_of_succ fun n hn => by
    have hs := succ_mem_omega hn
    rw [app_lam hn, app_lam hs]
    exact ⟨h.isMeas₁_flM (ht.isMeas₁ hn), h.isDim_flM (ht.isUltOn hn) (ht.isDim hn),
      h.projects_flM (ht.isMeas₁ hs) (ht.isMeas₁ hn) (ht.projects hs (subset_succ n) hn)⟩

/-! ### Descending chains -/

/-- **`F(μ)` concentrates on the descending chains in the ultrapowers.** An increasing function on `W_n` is
smaller at a sequence than at its proper initial segments. -/
theorem flD_mem (hμ : IsMeas₁ (FinSeq κ) μ) : flD κ l θ μ ∈ flM κ l θ μ := by
  obtain ⟨n, hn⟩ := hμ.exists_isDim
  have hl := h.pc.smallCard
  refine (mem_flM hμ.ult hn).2 ⟨fun a ha => ((mem_sep).1 ha).1,
    mem_pm.2 ⟨fun f hf => ((mem_sep).1 hf).1, l, isClub_self hl, fun f hf => ?_⟩⟩
  have hf' := hf.mem_funcs hl (Subset.refl l)
  refine (mem_sep).2 ⟨hf', (mem_sep).2 ⟨h.flS_mem hμ.ult hn.1 hf', ?_⟩⟩
  rw [dimM_eq hμ.ult hn]
  refine ⟨dom_flS, fun i hi => ?_⟩
  have hiω := mem_omega_of_mem hn.1 hi
  have hsi := succ_mem_omega hiω
  have hin := succ_subset_of_mem_omega hn.1 hi
  have hUi := isUltOn_mprj hμ.ult hsi
  rw [app_flS hi]
  refine ⟨(h.ulp _ hUi).ur_mem_jO (h.padF_mem hf'), fun k hk => ?_⟩
  have hsk := succ_mem_omega (mem_omega_of_mem hiω hk)
  have hki' : succ k ∈ succ i := mem_succ_of_subset hsk hiω (succ_subset_of_mem_omega hiω hk)
  have hki : succ k ⊆ succ i := subset_of_mem_omega hsi hki'
  rw [app_flS ((isOrd_of_mem_omega hn.1).trans hk hi)]
  refine ((h.ulp _ (isUltOn_mprj hμ.ult hsk)).ur_mem_jj_iff (h.ulp _ hUi)
    (fun u hu => rst_mem_FinSeq_of_mem_omega hu hsk) (fun X hX => ?_) (h.padF_mem hf')
    (h.padF_mem hf')).2 ?_
  · rw [← mprj_mprj hsi hki] at hX; exact (mem_mprj.1 hX).2
  · refine ae_of_mem hUi (isDim_mprj hμ.ult hn hsi hin).2 fun u hu => ?_
    obtain ⟨hu, hd⟩ := mem_pw.1 hu
    have hr := rst_mem_FinSeq_of_mem_omega hu hsk
    have hkd : succ k ∈ dom u := hd ▸ hki'
    rw [app_padF hu, app_padF hr]
    refine hf.app_mem hl (Subset.refl l) (mem_wnS.2 ⟨hu, hd ▸ hin⟩) (mem_wnS.2 ⟨hr, ?_⟩)
      (opair_rst_mem_kbR hu hkd)
    rw [(rst_mem_FinSeq hu (mem_succ.2 (.inl hkd))).2]; exact Subset.trans hki hin

/-- `F(μ)` concentrates on `β^{<ω}` if `β` contains the ordinals of the ultrapowers of `l` by the
projections of `μ`. -/
theorem finSeq_mem_flM (hμ : IsMeas₁ (FinSeq κ) μ) (hβ : β ⊆ θ)
    (h1 : ∀ i, i ∈ (omega : V) → jO (FinSeq κ) l (mprj κ (succ i) μ) ⊆ β) :
    FinSeq β ∈ flM κ l θ μ := by
  obtain ⟨n, hn⟩ := hμ.exists_isDim
  refine (mem_flM hμ.ult hn).2 ⟨fun s hs => ?_, ae_of_forall (h.isMeas₁_pm hn.1).ult fun f hf =>
    mem_FinSeq.2 ⟨n, hn.1, (isFn_lam _).isFunc fun i hi => ?_⟩⟩
  · obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨m, hm, hs.isFn.isFunc fun a ha => hβ _ (hs.app_mem ha)⟩
  · have hiω := mem_omega_of_mem hn.1 hi
    rw [app_lam hi]
    exact h1 i hiω _ ((h.ulp _ (isUltOn_mprj hμ.ult (succ_mem_omega hiω))).ur_mem_jO (h.padF_mem hf))

/-! ### Towers -/

/-- **A countably complete tower has an image that is not countably complete.** A thread through the sets of
descending chains would give a descending sequence in the ultrapowers. -/
theorem not_ctblComplete (ht : IsTower κ omega t) (hc : CtblComplete t) :
    ¬ CtblComplete (lam omega fun n => flM κ l θ (app t n)) := fun hc' => by
  have hl := h.pc.smallCard
  have hU : ∀ m, m ∈ (omega : V) → IsUlp (FinSeq κ) l (app t m) := fun m hm => h.ulp _ (ht.isUltOn hm)
  obtain ⟨s, hsF, hs⟩ := hc' (lam omega fun n => flD κ l θ (app t n)) fun n hn => by
    rw [app_lam hn, app_lam hn]; exact h.flD_mem (ht.isMeas₁ hn)
  -- the terms of the thread descend
  have key : ∀ n, n ∈ (omega : V) → ∀ i, i ∈ n → app s i ∈ jO (FinSeq κ) l (app t (succ i)) ∧
      ∀ k, k ∈ i → app s i ∈
        jj (FinSeq κ) l (app t (succ k)) (app t (succ i)) (succ k) (app s k) := fun n hn i hi => by
    have hnO := isOrd_of_mem_omega hn
    have h1 := hs n hn
    rw [app_lam hn] at h1
    obtain ⟨h1F, h1, h2⟩ := (mem_sep).1 h1
    rw [dimM_eq (ht.isUltOn hn) (ht.isDim hn)] at h1 h2
    have hsn : ∀ {j}, j ∈ n → app (rst s n) j = app s j :=
      fun hj => hsF.app_rst (mem_omega_subset hn) hj
    have hsub : ∀ {j}, j ∈ n → succ j ⊆ n := fun hj => succ_subset_of_mem_omega hn hj
    obtain ⟨h3, h4⟩ := h2 i hi
    have hiω := mem_omega_of_mem hn hi
    rw [hsn hi, ht.mprj_eq hn (succ_mem_omega hiω) (hsub hi)] at h3
    refine ⟨h3, fun k hk => ?_⟩
    have hkn := hnO.trans hk hi
    have h5 := h4 k hk
    rwa [hsn hi, hsn hkn, ht.mprj_eq hn (succ_mem_omega hiω) (hsub hi),
      ht.mprj_eq hn (succ_mem_omega (mem_omega_of_mem hn hkn)) (hsub hkn)] at h5
  have h1ω := succ_mem_omega (empty_mem_omega (V := V))
  have h01 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
  obtain ⟨g, hg, hg1⟩ := (hU _ h1ω).mem_jO.1 (key _ h1ω ∅ h01).1
  obtain ⟨β, hβ, hβ1⟩ := hl.bounded h.sizeLt_FinSeq (F := fun u => app g u) (by prove_def) fun u hu =>
    (mem_funcs.1 hg).app_mem hu
  have hb : lam (FinSeq κ) (fun _ => β) ∈ funcs (FinSeq κ) l :=
    mem_funcs.2 ((isFn_lam _).isFunc fun u hu => by rwa [app_lam hu])
  let a₀ : V := ur (FinSeq κ) l (app t ∅) (lam (FinSeq κ) fun _ => β)
  refine ht.isCohSeq.not_descending hU h.dcF (ht.ctblComplete_iff_cc.1 hc)
    (a := lam omega fun m => natRec a₀ (fun i _ => app s i) m) fun m hm => ?_
  have hsm := succ_mem_omega hm
  rw [app_lam hm, app_lam hsm, natRec_succ (by prove_def) hm]
  rcases omega_cases hm with rfl | ⟨j, hj, rfl⟩
  · rw [natRec_empty (by prove_def), ← hg1]
    refine (ht.isCohSeq.ur_mem_jj_iff hU hm hb hg).2 (ae_of_forall (ht.isUltOn hsm) fun u hu => ?_)
    rw [app_lam (rst_mem_FinSeq_of_mem_omega hu hm)]; exact hβ1 u hu
  · rw [natRec_succ (by prove_def) hj]
    exact (key _ hsm (succ j) (mem_succ.2 (.inr rfl))).2 j (mem_succ.2 (.inr rfl))

/-- **A tower that is not countably complete has a countably complete image.** The sequences in sets
`B_n` without a thread form a set `T` that the Brouwer-Kleene order well-orders. For clubs `C_n` that give
the sets `A_n`, there are functions on the sets `W_n` with values in the intersection of the clubs that
agree on `T`, and the ordinals that they represent form a thread. -/
theorem ctblComplete_of_not (ht : IsTower κ omega t) (hc : ¬ CtblComplete t) :
    CtblComplete (lam omega fun n => flM κ l θ (app t n)) := fun A hA => by
  have hκO := h.isOrd
  have hl := h.pc.smallCard
  rw [ht.ctblComplete_iff] at hc
  push Not at hc
  obtain ⟨B, hB, hB'⟩ := hc
  -- the tree of the sequences through the sets `B_n`
  have hT : ∀ {u}, u ∈ sep (FinSeq κ) (fun u => ∀ k, k ∈ succ (dom u) → rst u k ∈ app B k) ↔
      u ∈ FinSeq κ ∧ ∀ k, k ∈ succ (dom u) → rst u k ∈ app B k := mem_sep
  have hTm : ∀ n, n ∈ (omega : V) →
      sep (FinSeq κ) (fun u => ∀ k, k ∈ succ (dom u) → rst u k ∈ app B k) ∈ app t n := fun n hn => by
    have hU := ht.isUltOn hn
    refine ae_mono hU (ae_and hU (hU.sep_forall_mem (succ_mem_omega hn)
      (P := fun k u => rst u k ∈ app B k) (by prove_def) fun k hk => ?_) (ht.isDim hn).ae_dom)
      fun u _ h1 k hk => h1.1 k (by rwa [h1.2] at hk)
    have hkω := mem_omega_of_mem (succ_mem_omega hn) hk
    have h1 := hB k hkω
    rw [← ht.mprj_eq hn hkω (subset_of_mem_succ_omega hn hk)] at h1
    exact (mem_mprj.1 h1).2
  generalize sep (FinSeq κ) (fun u => ∀ k, k ∈ succ (dom u) → rst u k ∈ app B k) = T at hT hTm
  have hTs : T ⊆ FinSeq κ := fun u hu => (hT.1 hu).1
  have hTw : IsWellOn (kbR (memR κ) κ) T :=
    isWellOn_kbR (isWellOn_memR hκO) hTs fun ⟨y, hy, h1⟩ => by
      obtain ⟨n, hn, h2⟩ := hB' y hy
      obtain ⟨u, hu, hnu, h3⟩ := h1 n hn
      exact h2 (h3 ▸ (hT.1 hu).2 n (mem_succ_of_subset hn (dom_mem_omega (hTs u hu)) hnu))
  -- clubs for the given sets, and their intersection
  obtain ⟨Cf, -, hCf⟩ := h.dcP.exists_omega (P := fun n C => IsClub l C ∧
      ∀ f, OfType (kbR (memR κ) κ) (wnS κ n) C f → flS κ l (app t n) n f ∈ app A n) fun n hn => by
    have h1 := hA n hn
    rw [app_lam hn] at h1
    obtain ⟨-, C, hC, h2⟩ := mem_pm.1 ((mem_flM (ht.isUltOn hn) (ht.isDim hn)).1 h1).2
    exact ⟨C, mem_power.2 hC.1, hC, fun f hf => ((mem_sep).1 (h2 f hf)).2⟩
  have hC := isClub_family hl hl.omega_lt (C := fun n => app Cf n) (by prove_def) fun n hn =>
    (hCf n hn).1
  obtain ⟨g, hg⟩ := exists_agree (S := fun n => wnS κ n) hl h.pc.2.2.1 (kbR_trans hκO) hTs hTw
    (.of_subset hTs h.sizeLt_FinSeq) (by prove_def) (fun _ _ => wnS_subset)
    (fun n hn => isWellOn_wnS hκO hn) (fun _ _ => h.sizeLt_wnS) hC
  have hgF : ∀ {n}, n ∈ (omega : V) → app g n ∈ funcs (wnS κ n) l :=
    fun hn => (hg _ hn).1.mem_funcs hl hC.1
  have hgA : ∀ {n}, n ∈ (omega : V) → flS κ l (app t n) n (app g n) ∈ app A n := fun {n} hn =>
    (hCf n hn).2 _ ((hg n hn).1.mono fun α hα => ((mem_sep).1 hα).2 n hn)
  -- the ordinals do not depend on `n`
  have key : ∀ {n i}, n ∈ (omega : V) → i ∈ n → app (flS κ l (app t n) n (app g n)) i =
      ur (FinSeq κ) l (app t (succ i)) (padF κ (app g (succ i))) := fun {n i} hn hi => by
    have hsi := succ_mem_omega (mem_omega_of_mem hn hi)
    have hin := succ_subset_of_mem_omega hn hi
    have hU := ht.isUltOn hsi
    rw [app_flS hi, ht.mprj_eq hn hsi hin,
      (h.ulp _ hU).ur_eq_iff (h.padF_mem (hgF hn)) (h.padF_mem (hgF hsi))]
    refine ae_of_mem hU (hU.inter _ _ (hTm _ hsi) (ht.isDim hsi).2) fun u hu => ?_
    obtain ⟨huT, hu⟩ := mem_inter.1 hu
    obtain ⟨hu, hd⟩ := mem_pw.1 hu
    rw [app_padF hu, app_padF hu]
    exact (hg n hn).2 _ hsi u huT (mem_wnS.2 ⟨hu, hd ▸ hin⟩) (mem_wnS.2 ⟨hu, hd ▸ Subset.refl _⟩)
  refine ⟨lam omega fun i => ur (FinSeq κ) l (app t (succ i)) (padF κ (app g (succ i))), isFn_lam _,
    fun n hn => ?_⟩
  have h1 : rst (lam omega fun i => ur (FinSeq κ) l (app t (succ i)) (padF κ (app g (succ i)))) n =
      flS κ l (app t n) n (app g n) :=
    ((isFn_lam _).rst (mem_omega_subset hn)).ext (isFn_lam _) fun i hi => by
      rw [(isFn_lam _).app_rst (mem_omega_subset hn) hi, app_lam (mem_omega_subset hn i hi),
        key hn hi]
  rw [h1]; exact hgA hn

/-- **Clause (c) of Lemma 8.7**: a tower is countably complete if and only if its image is not. -/
theorem ctblComplete_iff (ht : IsTower κ omega t) :
    CtblComplete t ↔ ¬ CtblComplete (lam omega fun n => flM κ l θ (app t n)) :=
  ⟨h.not_ctblComplete ht, fun h1 => by_contra fun h2 => h1 (h.ctblComplete_of_not ht h2)⟩

end FlipHyp

/-! ### The hypotheses under `AD` -/

variable (hA : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hl : l ∈ θ)

include hA hdc hθ hκ hl

/-- **The hypotheses of the construction hold** under `AD` and dependent choice for the reals, for a
partition cardinal `l` with `κ < l < Θ`. -/
theorem AD.flipHyp (hpc : IsPC l) (hκl : κ ∈ l) : FlipHyp κ l θ := by
  have hlO := hθ.isOrd.mem hl
  have h0 : ∅ ∈ l := hlO.trans empty_mem_omega hpc.2.1
  have hI := hA.isImR_funcs_FinSeq hθ hκ hl ⟨∅, h0⟩
  have hU : ∀ U, IsUltOn (FinSeq κ) U → IsUlp (FinSeq κ) l U := fun U hU =>
    hA.isUlp hU hlO (hI.dcon hdc)
  refine ⟨hpc, hκl, hU, fun U hU' => ?_, (isImR_omega.prod hI).dcon hdc,
    (isImR_omega.prod (hA.isImR_power hlO (hθ.isImR hl fun h1 => notMem_empty _ (h1 ▸ h0)))).dcon hdc⟩
  refine hθ.isOrd.1 _ (hθ.mem_of_isImR (hU U hU').isOrd_jO ?_)
  exact hI.image (F := fun f => ur (FinSeq κ) l U f) (fun f hf => (hU U hU').ur_mem_jO hf)
    fun α hα => (hU U hU').mem_jO.1 hα

/-- **One bound for a small set of measures**: for a set `Y` of size less than `Θ` of measures on
`κ^{<ω}` there is `β < Θ` such that `F(μ)` concentrates on `β^{<ω}` for all `μ ∈ Y`. The ordinals of the
ultrapowers by the projections of the measures in `Y` form an image of the reals. -/
theorem AD.exists_flM_bound (hpc : IsPC l) (hκl : κ ∈ l) (hY : Y ⊆ meas₁ κ) (hYs : SizeLt Y θ) :
    ∃ β, β ∈ θ ∧ ∀ μ, μ ∈ Y → FinSeq β ∈ flM κ l θ μ := by
  have h := AD.flipHyp hA hdc hθ hκ hl hpc hκl
  by_cases h0 : ∃ μ, μ ∈ Y
  · have hYI : IsImR Y := by
      obtain ⟨δ, hδ, j, hj, hinj⟩ := hYs
      obtain ⟨μ₀, hμ₀⟩ := h0
      refine (hθ.isImR hδ fun h1 => notMem_empty _ (h1 ▸ hj.app_mem hμ₀)).of_cover ⟨μ₀, hμ₀⟩
        (F := fun a => sUnion (sep Y fun μ => app j μ = a)) fun μ hμ =>
          ⟨app j μ, hj.app_mem hμ, SetModel.ext fun z => ?_⟩
      rw [mem_sUnion]
      constructor
      · rintro ⟨ν, hν, hz⟩
        obtain ⟨hν, h1⟩ := (mem_sep).1 hν
        rwa [← hinj _ _ hν hμ h1]
      · exact fun hz => ⟨μ, (mem_sep).2 ⟨hμ, rfl⟩, hz⟩
    have hlO := hθ.isOrd.mem hl
    have hI := hA.isImR_funcs_FinSeq hθ hκ hl ⟨∅, h.empty_mem_l⟩
    have hm : ∀ {U}, U ∈ repl (prod Y omega) (fun p => mprj κ (succ (psnd p)) (pfst p)) ↔
        ∃ p, p ∈ prod Y omega ∧ U = mprj κ (succ (psnd p)) (pfst p) := mem_repl
    have hZ : ∀ {μ i}, μ ∈ Y → i ∈ (omega : V) → mprj κ (succ i) μ ∈
        repl (prod Y omega) (fun p => mprj κ (succ (psnd p)) (pfst p)) := fun {μ i} hμ hi =>
      hm.2 ⟨opair μ i, opair_mem_prod.2 ⟨hμ, hi⟩, by rw [pfst_opair, psnd_opair]⟩
    have h1 : jS (FinSeq κ) l (repl (prod Y omega) fun p => mprj κ (succ (psnd p)) (pfst p)) ∈ θ := by
      refine jS_mem_theta hθ ((hYI.prod isImR_omega).image
        (F := fun p => mprj κ (succ (psnd p)) (pfst p)) (fun p hp => hm.2 ⟨p, hp, rfl⟩) fun U hU => ?_)
        hI fun U hU => ?_
      · obtain ⟨p, hp, rfl⟩ := hm.1 hU; exact ⟨p, hp, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := hm.1 hU
        obtain ⟨μ, i, hμ, hi, rfl⟩ := mem_prod.1 hp
        rw [pfst_opair, psnd_opair]
        exact h.ulp _ (isUltOn_mprj (mem_meas₁.1 (hY μ hμ)).ult (succ_mem_omega hi))
    exact ⟨_, h1, fun μ hμ => h.finSeq_mem_flM (mem_meas₁.1 (hY μ hμ)) (hθ.isOrd.1 _ h1) fun i hi _ hz =>
      mem_jS.2 ⟨_, hZ hμ hi, hz⟩⟩
  · exact ⟨∅, hθ.isOrd.trans empty_mem_omega hθ.omega_mem, fun μ hμ => (h0 ⟨μ, hμ⟩).elim⟩

end DerivedModel
