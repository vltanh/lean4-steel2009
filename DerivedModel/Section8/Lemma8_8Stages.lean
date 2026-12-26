module

public import DerivedModel.Section8.Lemma8_8Systems

/-!
# The induction for Lemma 8.8

This file supports Lemma 8.8 of J. R. Steel, *The derived model theorem*. Fix `κ < Θ` and a set `Y`
of measures on `κ^{<ω}` of size less than `Θ`. `StgF p κ Y θ P` says that some local function `E`
sends each system `μ ∈ H^1_Y` to a system over `ω`, with one support `β < Θ` for all `μ`, that
defines the set of the reals `x` with `P μ x`, and that `E` can be chosen ordinal definable from `p`
if `Y` is ordinal definable from `p`.

* `StgF.base`: the given set `S_μ`. `StgF.full`: the set of all reals.
* `StgF.not`: the complement, by the function `F` of Lemma 8.7. One `β` serves for all `μ`, because
  the values of the systems `E(μ)` form a set of size less than `Θ`.
* `StgF.nex`: the step for the quantifier over the reals. For a closed relation `R` it gives the set
  of the reals `x` for which there is no real `y` with `P μ y` and `R(x, y)`. The operator `nex` of
  the library defines the system for this set from the system for `P`. For a formula `∀ y ψ` the
  step is applied to the complement of the set for `ψ`, which `StgF.not` gives (the case `all` of
  `StgF.real`). This is the construction of the paper: there the measure `μ_s` concentrates on the
  sequences of ordinals that descend along the measures `F(π(μ))_t`, for the sequences `t` with a
  code below the length of `s`.
* `StgF.glue`: two systems side by side, for conjunctions.
* `StgF.const`: a fixed set that is given by a homogeneity system.
* `StgF.real`: the induction on the real formula, for a set of reals that is itself given by a
  stage.
* `StgF.at`: the passage from a real `y` to its first section.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {p κ θ Y : V} {P Q : V → V → Prop}

/-- Some local function `E` sends each system `μ ∈ H^1_Y` to a system over `ω` with support `β < Θ`
that defines the set of the reals `x` with `P μ x`. If `Y` is ordinal definable from `p`, then so is
`E`. -/
def StgF (p κ Y θ : V) (P : V → V → Prop) : Prop := ∃ β E, (β ∈ θ ∧ omega ⊆ β) ∧
    IsFn E (HSys (num 1) κ Y) ∧
  (∀ μ, μ ∈ HSys (num 1) κ Y → IsSys β (app E μ) ∧ dom (app E μ) = FinSeq omega ∧
    ∀ x, x ∈ Rl V → (x ∈ SS (app E μ) ↔ P μ x)) ∧
  IsLocal (HSys (num 1) κ Y) (FinSeq (funcs (num 1) omega)) (FinSeq omega) E ∧ (IsOD p Y → IsOD p E)

theorem StgF.congr (h : StgF p κ Y θ P) (h1 : ∀ μ x, μ ∈ HSys (num 1) κ Y → x ∈ Rl V →
    (P μ x ↔ Q μ x)) :
    StgF p κ Y θ Q :=
  let ⟨β, E, h2, h3, h4, h5⟩ := h
  ⟨β, E, h2, h3, fun μ hμ => ⟨(h4 μ hμ).1, (h4 μ hμ).2.1, fun x hx =>
    ((h4 μ hμ).2.2 x hx).trans (h1 μ x hμ hx)⟩, h5⟩

/-- Finitely many nodes have a code below a given number. -/
theorem sep_cod_mem_fins {n : V} (hn : n ∈ (omega : V)) :
    sep (FinSeq omega) (fun u => cod u ∈ n) ∈ fins (FinSeq (omega : V)) := by
  have h1 : repl n (fun m => SetModel.sUnion (sep (FinSeq omega) fun u => cod u = m)) ∈ fins
    (FinSeq (omega : V)) := by
    refine repl_mem_fins (self_mem_fins hn) (fun m hm => ?_) (by prove_def)
    by_cases h : ∃ u, u ∈ FinSeq (omega : V) ∧ cod u = m
    · obtain ⟨u, hu, rfl⟩ := h
      convert hu
      refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz =>
        mem_sUnion.2 ⟨u, (mem_sep).2 ⟨hu, rfl⟩, hz⟩⟩
      obtain ⟨v, hv, hz⟩ := mem_sUnion.1 hz
      obtain ⟨hv, h1⟩ := (mem_sep).1 hv
      exact cod_inj hv hu h1 ▸ hz
    · convert empty_mem_FinSeq (omega : V)
      refine SetModel.ext fun z => iff_of_false (fun hz => ?_) (notMem_empty z)
      obtain ⟨v, hv, hz⟩ := mem_sUnion.1 hz
      exact h ⟨v, (mem_sep).1 hv⟩
  refine fins_of_subset h1 fun u hu => (mem_repl).2 ?_
  obtain ⟨hu, h2⟩ := (mem_sep).1 hu
  refine ⟨cod u, h2, SetModel.ext fun z => ⟨fun hz => mem_sUnion.2 ⟨u, (mem_sep).2 ⟨hu, rfl⟩, hz⟩,
    fun hz => ?_⟩⟩
  obtain ⟨v, hv, hz⟩ := mem_sUnion.1 hz
  obtain ⟨hv, h1⟩ := (mem_sep).1 hv
  exact cod_inj hv hu h1 ▸ hz

theorem finSeq_omega_sizeLt (hθ : IsTheta θ) : SizeLt (FinSeq (omega : V)) θ :=
  SizeLt.finSeq_theta ⟨omega, hθ.omega_mem, .refl _⟩ hθ

theorem isOD_HSys (hκ : IsOrd κ) (hY : IsOD p Y) : IsOD p (HSys (num 1) κ Y) :=
  .op₂ (F := fun _ κ Y => HSys (num 1) κ Y) (by prove_up) (.ord hκ) hY

/-- The set `S_μ`, as a set of reals. -/
noncomputable def rlS (μ : V) : V := repl (homS (funcs (num 1) omega) μ) fun z => tupR 1 z 0

theorem mem_rlS {μ x : V} (hx : x ∈ Rl V) : x ∈ rlS μ ↔ x ∈ homS omega
    (pbS dcS (FinSeq omega) μ) := by
  obtain ⟨z, hz, h1, h2, h3⟩ := exists_dcS_branch hx
  rw [mem_homS_pbS (by prove_def) (mem_Rl.1 hx) hz h2, rlS, mem_repl (by unfold tupR; prove_def)]
  exact ⟨fun ⟨z', h4, h5⟩ => h3 z' (mem_homS.1 h4).1 h5.symm ▸ h4, fun h => ⟨z, h, h1.symm⟩⟩

theorem StgF.base (hθ : IsTheta θ) (hκ : κ ∈ θ) : StgF p κ Y θ fun μ x => x ∈ rlS μ := by
  have hs1 : κ ⊆ κ ∪ omega := fun z hz => mem_union.2 (.inl hz)
  have hH : ∀ μ, μ ∈ HSys (num 1) κ Y → IsHomog omega omega κ
    (pbS dcS (FinSeq omega) μ) := fun μ hμ =>
    isHomog_pbS (by prove_def) dcS_spec (mem_HSys.1 hμ).2
  have hS := fun μ hμ => isSys_of_isHomog (hH μ hμ)
  refine ⟨κ ∪ omega, lam (HSys (num 1) κ Y) fun μ => pushSys κ (κ ∪ omega)
    (lam (FinSeq omega) fun s => app μ (dcS s)), ⟨hθ.isOrd.union_mem hκ hθ.omega_mem,
      fun z hz => mem_union.2 (.inr hz)⟩, isFn_lam _, fun μ hμ => ?_, fun s hs =>
      ⟨_, singleton_mem_fins (dcS_spec s hs).1, fun μ μ' hμ hμ' h1 => ?_⟩, fun hY => ?_⟩
  · rw [app_lam hμ]
    refine ⟨(hS μ hμ).1.push hs1, dom_pushSys.trans (hS μ hμ).2, fun x hx => ?_⟩
    refine Iff.trans ?_ (mem_rlS hx).symm
    rw [← mem_SS_iff_homS (hH μ hμ)]
    exact iff_of_eq (congrArg (x ∈ ·) (SS_pushSys (hS μ hμ).1 hs1))
  · rw [app_lam hμ, app_lam hμ']
    refine app_pushSys_congr (hS μ hμ).1 (hS μ' hμ').1 ?_
    rw [app_lam hs, app_lam hs, h1 _ (by simp)]
  · exact .op₂ (F := fun _ H κ => lam H fun μ => pushSys κ (κ ∪ omega)
      (lam (FinSeq omega) fun s => app μ (dcS s))) (by prove_up)
      (isOD_HSys (hθ.isOrd.mem hκ) hY) (.ord (hθ.isOrd.mem hκ))

/-- A fixed set of reals that is given by a homogeneity system. -/
theorem StgF.const {κ₀ ν : V} (hθ : IsTheta θ) (hκ : κ ∈ θ) (hκ₀ : κ₀ ∈ θ)
    (hν : IsHomog omega omega κ₀ ν)
    (hp : IsOD p ν) : StgF p κ Y θ fun _ x => x ∈ homS omega ν := by
  have hs1 : κ₀ ⊆ κ₀ ∪ omega := fun z hz => mem_union.2 (.inl hz)
  obtain ⟨h1, h2⟩ := isSys_of_isHomog hν
  refine ⟨κ₀ ∪ omega, lam (HSys (num 1) κ Y) fun _ => pushSys κ₀ (κ₀ ∪ omega) ν,
    ⟨hθ.isOrd.union_mem hκ₀ hθ.omega_mem, fun z hz => mem_union.2 (.inr hz)⟩, isFn_lam _,
      fun μ hμ => ?_,
    fun s hs => ⟨∅, empty_mem_fins _, fun μ μ' hμ hμ' _ => by rw [app_lam hμ, app_lam hμ']⟩,
      fun hY => ?_⟩
  · rw [app_lam hμ]
    refine ⟨h1.push hs1, dom_pushSys.trans h2, fun x hx => ?_⟩
    rw [SS_pushSys h1 hs1, mem_SS_iff_homS hν]
  · exact .op₃ (F := fun _ H κ₀ ν => lam H fun _ => pushSys κ₀ (κ₀ ∪ omega) ν) (by prove_up)
      (isOD_HSys (hθ.isOrd.mem hκ) hY) (.ord (hθ.isOrd.mem hκ₀)) hp

section

variable (hAD : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hY' : SizeLt Y θ)
  (hne : ∃ μ, μ ∈ HSys (num 1 : V) κ Y)

include hθ hκ in
theorem StgF.full : StgF p κ Y θ fun _ _ => True := by
  have h0 : (∅ : V) ∈ (omega : V) := empty_mem_omega
  refine ⟨omega, lam (HSys (num 1) κ Y) fun _ => fullSys omega,
    ⟨hθ.omega_mem, Subset.refl _⟩, isFn_lam _,
    fun μ hμ => ?_, fun s hs => ⟨∅, empty_mem_fins _, fun μ μ' hμ hμ' _ => ?_⟩, fun hY => ?_⟩
  · rw [app_lam hμ]
    exact ⟨isSys_fullSys h0, dom_fullSys, fun x hx => by rw [SS_fullSys]; exact iff_true_intro hx⟩
  · rw [app_lam hμ, app_lam hμ']
  · exact .op₁ (F := fun _ H => lam H fun _ => fullSys omega) (by prove_up)
      (isOD_HSys (hθ.isOrd.mem hκ) hY)

include hAD hdc hθ hκ hY'

omit hAD hdc hκ in
/-- The set of the values of the systems `E(μ)` has size less than `Θ`. -/
theorem vals_sizeLt {E : V} (hl : IsLocal (HSys (num 1) κ Y) (FinSeq (funcs (num 1) omega))
    (FinSeq omega) E) :
    SizeLt (valsE (HSys (num 1) κ Y) (FinSeq omega) E) θ :=
  hl.sizeLt_vals hθ (nodes_sizeLt hθ (num_mem_omega 1)) (finSeq_omega_sizeLt hθ) hY'
    fun _ hμ => (mem_HSys.1 hμ).1

/-- **The negation step**, by the function `F` of Lemma 8.7. -/
theorem StgF.not (hP : StgF p κ Y θ P) : StgF p κ Y θ fun μ x => ¬ P μ x := by
  obtain ⟨β, E, ⟨hβ, hω⟩, hE, h1, hl, hOD⟩ := hP
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ := lemma8_7_bounded hAD hdc hθ hβ
  have hH : ∀ μ, μ ∈ HSys (num 1) κ Y → IsHomog omega omega β (app E μ) := fun μ hμ =>
    isHomog_of_isSys hAD (h1 μ hμ).1 (h1 μ hμ).2.1
  obtain ⟨β₀, hβ₀, hb⟩ := hF2 _ (fun U hU => by
    obtain ⟨μ, hμ, s, hs, rfl⟩ := mem_valsE.1 hU
    exact (hH μ hμ).func.app_mem hs) (vals_sizeLt hθ hY' hl)
  have hβ' : β₀ ∪ omega ∈ θ := hθ.isOrd.union_mem hβ₀ hθ.omega_mem
  have hb' : ∀ μ, μ ∈ HSys (num 1) κ Y → ∀ s, s ∈ FinSeq (omega : V) →
      FinSeq (β₀ ∪ omega) ∈ app F (app (app E μ) s) := fun μ hμ s hs =>
    (mem_meas₁.1 (hF1.app_mem ((hH μ hμ).func.app_mem hs))).ult.up _ _
      (hb _ (mem_valsE.2 ⟨μ, hμ, s, hs, rfl⟩)) (FinSeq_mono fun z hz => mem_union.2 (.inl hz))
      (FinSeq_mono (hθ.isOrd.1 _ hβ'))
  have hFl : IsFlip β θ F := ⟨hF1, hF3, hF4, hF5⟩
  refine ⟨β₀ ∪ omega, lam (HSys (num 1) κ Y) fun μ => flipS F (β₀ ∪ omega) (app E μ),
    ⟨hβ', fun z hz => mem_union.2 (.inr hz)⟩, isFn_lam _, fun μ hμ => ?_, ?_, fun hY => ?_⟩
  · rw [app_lam hμ]
    have h2 := isSys_flipS hFl (hH μ hμ) (hθ.isOrd.1 _ hβ') (hb' μ hμ)
    exact ⟨h2, dom_flipS, fun x hx => (mem_SS_flipS hFl (hH μ hμ) (hθ.isOrd.1 _ hβ') (hb' μ hμ)
      hAD hx).trans
      (not_congr ((h1 μ hμ).2.2 x hx))⟩
  · refine hl.comp (G := fun ν => flipS F (β₀ ∪ omega) ν) (by prove_def) fun s hs =>
      ⟨upair s s, singleton_mem_fins hs, fun μ μ' _ _ h2 => ?_⟩
    rw [flipS, flipS, app_lam hs, app_lam hs, h2 s (by simp)]
  · exact .op₄ (F := fun _ H F b E => lam H fun μ => flipS F b (app E μ)) (by prove_up)
      (isOD_HSys (hθ.isOrd.mem hκ) hY) (.of_empty hF) (.ord (hθ.isOrd.mem hβ')) (hOD hY)

include hne in
/-- **The operator of the quantifier step.** The set of the reals `x` for which there is no `y` with
`P μ y` and `R(x, y)`, for a closed relation `R`. -/
theorem StgF.nex (R : Cl) (hP : StgF p κ Y θ P) :
    StgF p κ Y θ fun μ x => ¬ ∃ y, y ∈ Rl V ∧ P μ y ∧ R.rel x y := by
  obtain ⟨β, E, ⟨hβ, hω⟩, hE, h1, hl, hOD⟩ := hP
  obtain ⟨hlθ, hβl, hpc⟩ := hAD.lPC_spec hθ hβ
  have hlO := hθ.isOrd.mem hlθ
  have hF := hAD.isImR_funcs_FinSeq hθ hβ hlθ ⟨β, hβl⟩
  have h0 : (∅ : V) ∈ (omega : V) := empty_mem_omega
  have hS := vals_sizeLt hθ hY' hl
  have hI : IsImR (valsE (HSys (num 1) κ Y) (FinSeq omega) E) := hS.isImR hθ
    (let ⟨μ, hμ⟩ := hne; ⟨_, mem_valsE.2 ⟨μ, hμ, ∅, empty_mem_FinSeq _, rfl⟩⟩)
  have hu : ∀ U, U ∈ valsE (HSys (num 1) κ Y) (FinSeq omega) E → IsUlp (FinSeq β) (lPC β) U :=
      fun U hU => by
    obtain ⟨μ, hμ, s, hs, rfl⟩ := mem_valsE.1 hU
    exact hAD.isUlp ((h1 μ hμ).1.ult s ((h1 μ hμ).2.1.symm ▸ hs)).1 hlO (hF.dcon hdc)
  have hj := jS_mem_theta hθ hI hF hu
  have hρ : jS (FinSeq β) (lPC β) (valsE (HSys (num 1) κ Y) (FinSeq omega) E) ∪ omega ∈ θ :=
    hθ.isOrd.union_mem hj hθ.omega_mem
  have hN : ∀ μ, μ ∈ HSys (num 1) κ Y → NexHyp β (lPC β)
      (jS (FinSeq β) (lPC β) (valsE (HSys (num 1) κ Y) (FinSeq omega) E) ∪ omega)
        (app E μ) := fun μ hμ =>
    { pc := hpc, sys := (h1 μ hμ).1, sub := hω, mem := hβl
      ulp := fun u hu' => hu _ (mem_valsE.2 ⟨μ, hμ, u, (h1 μ hμ).2.1 ▸ hu', rfl⟩)
      bd := fun u hu' z hz => mem_union.2 (.inl (mem_jS.2
        ⟨_, mem_valsE.2 ⟨μ, hμ, u, (h1 μ hμ).2.1 ▸ hu', rfl⟩, hz⟩)) }
  refine ⟨_, lam (HSys (num 1) κ Y) fun μ => SetModel.nex β (lPC β)
    (jS (FinSeq β) (lPC β) (valsE (HSys (num 1) κ Y) (FinSeq omega) E) ∪ omega) R.tree (app E μ),
    ⟨hρ, fun z hz => mem_union.2 (.inr hz)⟩, isFn_lam _, fun μ hμ => ?_, ?_, fun hY => ?_⟩
  · rw [app_lam hμ]
    refine ⟨(hN μ hμ).isSys, dom_nex, fun x hx => ?_⟩
    rw [SS_nex_of_dcon (hN μ hμ) hAD ((isImR_omega.prod hF).dcon hdc)
      ((isImR_omega.prod (hAD.isImR_power hlO (hθ.isImR hlθ fun h =>
        notMem_empty _ (h ▸ hβl)))).dcon hdc)
      hθ hβ R.isPairTree_tree, mem_nexR_tree fun z hz => (mem_SS.1 hz).1, and_iff_right hx]
    exact not_congr (exists_congr fun y => ⟨fun ⟨h2, h3⟩ => ⟨(mem_SS.1 h2).1,
      ((h1 μ hμ).2.2 y (mem_SS.1 h2).1).1 h2, h3⟩, fun ⟨h2, h3, h4⟩ =>
        ⟨((h1 μ hμ).2.2 y h2).2 h3, h4⟩⟩)
  · refine hl.comp (G := fun ν => SetModel.nex β (lPC β)
      (jS (FinSeq β) (lPC β) (valsE (HSys (num 1) κ Y) (FinSeq omega) E) ∪ omega) R.tree ν)
        (by prove_def)
      fun s hs => ⟨_, sep_cod_mem_fins (mem_FinSeq_dom hs).1, fun μ μ' hμ hμ' h2 => ?_⟩
    exact nex_congr (h1 μ hμ).1.mem_dom_iff (h1 μ' hμ').1.mem_dom_iff fun u hu h3 =>
      h2 u ((mem_sep).2 ⟨hu, h3⟩)
  · exact .op₃ (F := fun _ H b E => lam H fun μ => SetModel.nex b (lPC b)
      (jS (FinSeq b) (lPC b) (valsE H (FinSeq omega) E) ∪ omega) R.tree (app E μ)) (by prove_up)
      (isOD_HSys (hθ.isOrd.mem hκ) hY) (.ord (hθ.isOrd.mem hβ)) (hOD hY)

omit hAD hdc hY' in
/-- Two systems side by side. -/
theorem StgF.glue (hP : StgF p κ Y θ P) (hQ : StgF p κ Y θ Q) :
    StgF p κ Y θ fun μ x => (app x ∅ = ∅ ∧ P μ x) ∨ (app x ∅ ≠ ∅ ∧ Q μ x) := by
  obtain ⟨β, E, ⟨hβ, hω⟩, hE, h1, hl, hOD⟩ := hP
  obtain ⟨γ, G, ⟨hγ, -⟩, hG, h1', hl', hOD'⟩ := hQ
  have hs1 : β ⊆ β ∪ γ := fun z hz => mem_union.2 (.inl hz)
  have hs2 : γ ⊆ β ∪ γ := fun z hz => mem_union.2 (.inr hz)
  refine ⟨β ∪ γ, lam (HSys (num 1) κ Y) fun μ => glueSys (pushSys β (β ∪ γ) (app E μ))
    (pushSys γ (β ∪ γ) (app G μ)), ⟨hθ.isOrd.union_mem hβ hγ, fun z hz =>
      hs1 z (hω z hz)⟩, isFn_lam _,
    fun μ hμ => ?_, fun s hs => ?_, fun hY => ?_⟩
  · rw [app_lam hμ]
    obtain ⟨h2, h3, h4⟩ := h1 μ hμ
    obtain ⟨h2', h3', h4'⟩ := h1' μ hμ
    refine ⟨(h2.push hs1).glue (h2'.push hs2), SetModel.ext fun s => ?_, fun x hx => ?_⟩
    · rw [mem_dom_glueSys, dom_pushSys, dom_pushSys, h3, h3']
      tauto
    · rw [SS_glueSys (h2.push hs1) (h2'.push hs2), SS_pushSys h2 hs1, SS_pushSys h2' hs2,
        h4 x hx, h4' x hx]
  · obtain ⟨d, hd, h2⟩ := hl s hs
    obtain ⟨d', hd', h2'⟩ := hl' s hs
    refine ⟨d ∪ d', union_mem_fins hd hd', fun μ μ' hμ hμ' h3 => ?_⟩
    rw [app_lam hμ, app_lam hμ']
    exact app_glueSys_congr ((h1 μ hμ).1.push hs1) ((h1' μ hμ).1.push hs2) ((h1 μ' hμ').1.push hs1)
      ((h1' μ' hμ').1.push hs2)
      (app_pushSys_congr (h1 μ hμ).1 (h1 μ' hμ').1 (h2 μ μ' hμ hμ' fun u hu =>
        h3 u (mem_union.2 (.inl hu))))
      (app_pushSys_congr (h1' μ hμ).1 (h1' μ' hμ').1
        (h2' μ μ' hμ hμ' fun u hu => h3 u (mem_union.2 (.inr hu))))
  · exact IsOD.of_UT (f := fun A c => lam (c 0) fun μ =>
      glueSys (pushSys (c 1) (c 1 ∪ c 2) (app (c 3) μ))
      (pushSys (c 2) (c 1 ∪ c 2) (app (c 4) μ))) (by prove_up)
      (c := ![HSys (num 1) κ Y, β, γ, E, G]) fun i => by
        fin_cases i
        exacts [isOD_HSys (hθ.isOrd.mem hκ) hY, .ord (hθ.isOrd.mem hβ), .ord (hθ.isOrd.mem hγ),
          hOD hY, hOD' hY]

include hne

/-- The intersection of the sets: the reals `x` that are not the odd half of a real `z`, where `z`
begins with `0` and `x` is not in the first set, or `z` does not begin with `0` and `x` is not in
the second set. -/
theorem StgF.and (hP : StgF p κ Y θ P) (hQ : StgF p κ Y θ Q) : StgF p κ Y θ fun μ x =>
    P μ x ∧ Q μ x := by
  have h1 := hP.nex hAD hdc hθ hκ hY' hne .odd
  have h2 := hQ.nex hAD hdc hθ hκ hY' hne .odd
  refine ((h1.glue hθ hκ h2).nex hAD hdc hθ hκ hY' hne .half).congr fun μ x hμ hx => ?_
  have h3 : ∀ {P : V → V → Prop} {z}, z ∈ Rl V →
      ((¬ ∃ y, y ∈ Rl V ∧ P μ y ∧ Cl.odd.rel z y) ↔ ¬ P μ (SetModel.odd z)) := fun {P z} hz =>
    not_congr ⟨fun ⟨y, _, hy, h⟩ => (show y = SetModel.odd z from h) ▸ hy,
      fun h => ⟨_, odd_mem hz, h, rfl⟩⟩
  have h0 := empty_mem_omega (V := V)
  have h0' := succ_mem_omega h0
  refine ⟨fun h => ⟨by_contra fun h4 => h ⟨mk ∅ x, mk_mem h0 hx, .inl ⟨tg_mk h0 hx,
    (h3 (mk_mem h0 hx)).2 ?_⟩, odd_mk h0 hx⟩, by_contra fun h4 => h ⟨mk (succ ∅) x, mk_mem h0' hx,
    .inr ⟨fun h5 => succ_ne_empty _ ((tg_mk h0' hx).symm.trans h5), (h3 (mk_mem h0' hx)).2 ?_⟩,
      odd_mk h0' hx⟩⟩, fun ⟨h4, h5⟩ ⟨z, hz, h6, h7⟩ => ?_⟩
  · rwa [odd_mk h0 hx]
  · rwa [odd_mk h0' hx]
  · have h7 : SetModel.odd z = x := h7
    rcases h6 with ⟨-, h6⟩ | ⟨-, h6⟩
    · exact (h3 hz).1 h6 (h7.symm ▸ h4)
    · exact (h3 hz).1 h6 (h7.symm ▸ h5)

/-- A closed condition on one real. -/
theorem StgF.closed (R : Cl) {C : V → Prop} (hC : ∀ x y : V, R.rel x y ↔ x = y ∧ C x) :
    StgF p κ Y θ fun _ x => C x :=
  (((StgF.full hθ hκ).nex hAD hdc hθ hκ hY' hne R).not hAD hdc hθ hκ hY').congr fun μ x hμ hx => by
    rw [not_not]
    exact ⟨fun ⟨y, _, _, h⟩ => ((hC x y).1 h).2, fun h => ⟨x, hx, trivial, (hC x x).2 ⟨rfl, h⟩⟩⟩

/-- The preimage of a set under the odd half. -/
theorem StgF.odd (hP : StgF p κ Y θ P) : StgF p κ Y θ fun μ x => P μ (SetModel.odd x) :=
  ((hP.nex hAD hdc hθ hκ hY' hne .odd).not hAD hdc hθ hκ hY').congr fun _ x _ hx =>
    (not_congr (not_congr ⟨fun ⟨y, _, hy, h⟩ => (show y = SetModel.odd x from h) ▸ hy,
      fun h => ⟨_, odd_mem hx, h, rfl⟩⟩)).trans not_not

/-- **The induction on the real formula** (`lem:8.8`): Lemma 8.8 with a set `B(μ)` of reals in place of
`S_μ`. If `B(μ)` is given by a stage, then so is the set of the reals whose sections satisfy the formula
for `B(μ)`. Lemma 8.8 is the case `B(μ) = S_μ`, and the proof of Lemma 8.2 uses the case in which `B(μ)`
codes the pair of `S_μ` and a fixed set. -/
theorem StgF.real {B : V → V} (hB : StgF p κ Y θ fun μ x => x ∈ B μ) {n : ℕ} (φ : RF n) :
    StgF p κ Y θ fun μ x => φ.Real (B μ) fun i => sc x (num i) := by
  induction φ with
  | falsum => exact ((StgF.full hθ hκ).not hAD hdc hθ hκ hY').congr fun _ _ _ _ => by simp [RF.Real]
  | mem i =>
    refine (((hB.not hAD hdc hθ hκ hY').nex hAD hdc hθ hκ hY' hne (.sec i))).congr
      fun μ x hμ hx => ?_
    have h1 : (∃ y, y ∈ Rl V ∧ y ∉ B μ ∧ (Cl.sec i).rel x y) ↔ sc x (num i) ∉ B μ :=
      ⟨fun ⟨y, _, hy, h⟩ => (show y = sc x (num i) from h) ▸ hy,
        fun h => ⟨_, sc_mem hx (num_mem_omega _), h, rfl⟩⟩
    exact (not_congr h1).trans not_not
  | jn i j k => exact StgF.closed hAD hdc hθ hκ hY' hne (.atJn i j k) fun _ _ => Iff.rfl
  | sec i j k => exact StgF.closed hAD hdc hθ hκ hY' hne (.atSec i j k) fun _ _ => Iff.rfl
  | val i j k => exact StgF.closed hAD hdc hθ hκ hY' hne (.atVal i j k) fun _ _ => Iff.rfl
  | suc i j => exact StgF.closed hAD hdc hθ hκ hY' hne (.atSuc i j) fun _ _ => Iff.rfl
  | imp φ χ ihφ ihχ =>
    exact ((ihφ.and hAD hdc hθ hκ hY' hne (ihχ.not hAD hdc hθ hκ hY')).not hAD hdc hθ hκ hY').congr
      fun μ x hμ hx => by simp only [RF.Real]; tauto
  | @all n χ ih =>
    refine ((ih.not hAD hdc hθ hκ hY').nex hAD hdc hθ hκ hY' hne (.init n)).congr
      fun μ y hμ hy => ⟨fun h w hw => by_contra fun h1 => ?_, fun h => ?_⟩
    · classical
      obtain ⟨z, hz, h2⟩ :=
          exists_sc_of (F := fun i => if i ∈ (num n : V) then sc y i else w) (fun i hi => by
        by_cases h3 : i ∈ (num n : V)
        · rw [ite_eq_left h3]; exact sc_mem hy hi
        · rwa [ite_eq_right h3]) (.ite (by prove_def) (by prove_def) (by prove_def))
      have h3 : (fun i : Fin (n + 1) => sc z (num i)) =
          Fin.snoc (fun i : Fin n => sc y (num i)) w := funext fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, h2 _ (num_mem_omega _), Fin.val_last]
          exact ite_eq_right (mem_irrefl _)
        · rw [Fin.snoc_castSucc, h2 _ (num_mem_omega _), Fin.val_castSucc]
          exact ite_eq_left (num_mem_num i.isLt)
      refine h ⟨z, hz, by rwa [h3], fun i hi => ?_⟩
      rw [h2 i (mem_omega_subset (num_mem_omega n) i hi)]; exact ite_eq_left hi
    · rintro ⟨z, hz, h2, h1⟩
      refine h2 ?_
      have h3 : (fun i : Fin (n + 1) => sc z (num i)) =
          Fin.snoc (fun i : Fin n => sc y (num i)) (sc z (num n)) := funext fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, Fin.val_last]
        · rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact h1 _ (num_mem_num i.isLt)
      rw [h3]
      exact h _ (sc_mem hz (num_mem_omega n))

omit hAD hdc hθ hκ hY' hne in
/-- The passage from a real `y` to its first section. -/
theorem StgF.at {P : V → V → Prop} (hAD : AD V) (hP : StgF p κ Y θ fun μ y => P μ (sc y (num 0)))
    (hθ : IsTheta θ)
    (hκ : κ ∈ θ) : StgF p κ Y θ P := by
  obtain ⟨β, E, h0, hE, h1, hl, hOD⟩ := hP
  have he : DT fun c : Fin 1 → V => enS (dcS (c 0)) := by prove_def
  have he1 : ∀ s, s ∈ FinSeq (omega : V) → enS (dcS s) ∈ FinSeq (omega : V) ∧
    dom (enS (dcS s)) = dom s ∧
      ∀ i, i ∈ succ (dom s) → enS (dcS (rst s i)) = rst (enS (dcS s)) i := fun s hs => by
    obtain ⟨h2, h3, h4⟩ := dcS_spec s hs
    obtain ⟨h5, h6, h7⟩ := enS_spec _ h2
    exact ⟨h5, h6.trans h3, fun i hi => by rw [h4 i hi, h7 i (h3.symm ▸ hi)]⟩
  have hH := fun μ hμ => isHomog_of_isSys hAD (h1 μ hμ).1 (h1 μ hμ).2.1
  have hH' := fun μ hμ => isHomog_pbS he he1 (hH μ hμ)
  refine ⟨β, lam (HSys (num 1) κ Y) fun μ => lam (FinSeq omega) fun s =>
    app (app E μ) (enS (dcS s)), h0,
    isFn_lam _, fun μ hμ => ?_, ?_, fun hY => ?_⟩
  · rw [app_lam hμ]
    obtain ⟨h2, h3⟩ := isSys_of_isHomog (hH' μ hμ)
    refine ⟨h2, h3, fun x hx => ?_⟩
    obtain ⟨z, hz, h4, h5, -⟩ := exists_dcS_branch hx
    obtain ⟨y, hy, h6, h7⟩ := exists_enS_branch (n := 1) hz
    refine (mem_SS_iff_homS (hH' μ hμ)).trans ((mem_homS_pbS he (mem_Rl.1 hx) (mem_Rl.1 hy)
      fun m hm => by rw [h5 m hm, h6 m hm]).trans ((mem_SS_iff_homS (hH μ hμ)).symm.trans
        (((h1 μ hμ).2.2 y hy).trans ?_)))
    have h8 : sc y (num 0) = x := (h7 0).trans h4
    exact iff_of_eq (congrArg (P μ) h8)
  · exact hl.comp (G := fun ν => lam (FinSeq omega) fun s => app ν (enS (dcS s))) (by prove_def)
      fun s hs => ⟨_, singleton_mem_fins (he1 s hs).1, fun μ μ' _ _ h2 => by
        rw [app_lam hs, app_lam hs, h2 _ (by simp)]⟩
  · exact .op₂ (F := fun _ H E => lam H fun μ => lam (FinSeq omega) fun s =>
      app (app E μ) (enS (dcS s)))
      (by prove_up) (isOD_HSys (hθ.isOrd.mem hκ) hY) (hOD hY)

end

end DerivedModel
