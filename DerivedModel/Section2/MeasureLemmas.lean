module

public import DerivedModel.Section2.AbsComplFormula

/-!
# Measures, towers and the ordinals of ultrapowers

The basic facts about the notions of `Section2/Defs.lean`, on which the proofs of Section 2 and of
the later sections of J. R. Steel, *The derived model theorem*, rest. The paper uses most of them
without proof; the arguments are the standard ones. The facts that do not need the axiom of choice
are proved in models of ZF.

## Definability

* `DP.isMeas`, `DT.meas`, `DP.projects`, `DP.isHomog`, `DT.homS`, `DT.uord`, `DP.piMap`, `DT.ms`,
  ... (attribute `defn`) and `UP.isMeas`, `UT.meas`, ... (attribute `defnu`): the predicates and
  terms of `Section2/Defs.lean` are definable, uniformly in the model. The tactics `prove_def` and
  `prove_up` use them.
* `DP.absCompl`, `DP.isAbsCompl`, `DP.isUBk`, `DT.UBk`: the notions that quantify over generic
  extensions are definable in countable models. `mem_UBk`.
* `isMeas_iff`, `isHomog_iff`, `isWHomog_iff`, ...: the structures as conjunctions.

## Finite sequences

* `mem_pw : u ∈ pw Z n ↔ u ∈ FinSeq Z ∧ dom u = n` and `mem_pw_iff`: `Z^n` is the set of the
  functions from `n` to `Z`; `pw_zero`; `isFunc_of_mem_FinSeq`, `dom_mem_omega`: an element of
  `FinSeq Z` is a function on a natural number.
* `dom_rst`, `rst_mem_pw`, `rst_mem_pw_self`, `rst_rst_inter`: restrictions of finite sequences;
  `rst_branch_mem_pw`, `dom_rst_branch`: restrictions of `x ∈ Y^ω`.
* `FinSeq_subset_iff : s ⊆ t ↔ dom s ⊆ dom t ∧ s = rst t (dom s)`, `subset_branch_iff`,
  `dom_subset_of_subset`; `exists_branch_of_chain`: a chain of finite sequences is a branch.

## Membership

* `mem_meas`, `mem_meas₁`, `mem_homS`, `mem_Hom`, `mem_HomLt`, `mem_sect`, `mem_sectB`,
  `mem_whomS`, `opair_mem_ltU`, `mem_msB`, `mem_ms`, `opair_mem_ms`, `mem_wms`, `opair_mem_wms`,
  `mem_ustar`; and `app_twr`, `app_subTwr`, `app_sysStar`, `dom_sysStar`, `ustar_self`.
* `IsTr.of_mem`, `IsTr.rst_mem`, `IsTr.sect_subset_pw`, `mem_projM_iff_sect`: trees and sections.

## Ultrafilters and measures

A property `P` holds almost everywhere if `sep I P ∈ μ`.

* `ae_mono`, `ae_of_mem`, `ae_of_forall`, `ae_and`, `ae_not_iff`, `ae_exists`, `ae_const_iff`,
  `ae_congr`, `mem_iff_ae`, `ult_eq_of_subset`, `ult_fin_inter`: the calculus for one ultrafilter.
* `prin I a`: the principal ultrafilter at `a`; `mem_prin`, `isMeas_prin`, `isMeas₁_prin`,
  `eq_prin_of_mem`.
* `IsMeas.ae_ball`, `IsMeas₁.ae_ball`, `IsMeas.iInter_mem`, `IsMeas₁.iInter_mem`: intersections of
  families that are indexed by a small set; `IsMeas.ae_bex`, `IsMeas₁.ae_bex`: one of few
  properties holds almost everywhere; `IsMeas.exists_eq_prin`, `IsMeas₁.exists_eq_prin`: a measure
  on a small set is principal.
* `IsMeas.mono`, `meas_mono`; `IsMeas.isMeas₁`, `meas_subset_meas₁`: `meas κ Z ⊆ meas₁ Z` for
  `ω ∈ κ`; `isMeas_iff_isUltOn`, `meas₁_subset_meas`: for `κ ⊆ ω` the `κ`-additive measures are
  the ultrafilters.
* `IsMeas.isCM`, `isMeas_of_isCM`, `isMeas_iff_isCM`, `meas_eq_cms`: the complete ultrafilters
  `IsCM` and `cms` of the library.

## Dimension and projections

* `IsDim.unique`, `IsMeas₁.exists_isDim`, `isDim_zero_iff` (dimension `0` means principal at `∅`).
* `mprj Z m μ`: the projection of `μ` to `Z^m`, with `mem_mprj`, `IsMeas.mprj`, `IsMeas₁.mprj`,
  `isDim_mprj`, `projects_mprj`, `Projects.eq_mprj`, `Projects.unique`.
* `Projects.mem_iff`, `Projects.ae_iff`: `P(u)` holds `ν`-almost everywhere if and only if
  `P(u ↾ m)` holds `μ`-almost everywhere; `projects_of`: one direction is enough.
* `Projects.refl`, `Projects.trans`, `Projects.of_subset`, `Projects.dim_subset`,
  `Projects.eq_of_dim_eq`, `Projects.isMeas`, `Projects.isMeas₁`.

## Towers and homogeneity systems

* `IsTower.isMeas₁`, `IsTower.isDim`, `IsTower.projects`, `IsTower.zero`, `isTower_of_succ`,
  `IsTower.isCohSeq`; `IsTower.ctblComplete_iff`: the threads are in `Z^ω`;
  `IsTower.ctblComplete_iff_cc`: the condition `CC` of the library;
  `IsTower.ctblComplete_of_countable`: towers on a countable set `Z` are countably complete.
* `IsHomog.isMeas`, `IsHomog.app_mem`, `IsHomog.proj_rst`, `IsHomog.mono`, `IsHomog.isTower`,
  `IsHomog.mem_homS_iff`, `IsHomK.mono`, `IsWHomog.isMeas`, `IsWHomog.mono`, `IsWHomK.mono`.
* `IsHomogFor.isHomSys`, `IsHomogFor.isHomSys_of`, `isHomog_of_isHomSys`,
  `isHomogFor_of_isHomSys`: the homogeneity systems `IsHomSys` of the library.

## Ranks and the ordinals `[f]_μ`

* `IsWfOn R S`: a transitive well-founded relation, with `IsWfOn.induction`, `IsWfOn.isOrd_wrk`,
  `IsWfOn.mem_wrk_iff`: the rank function `wrk` for relations that are not linear.
* `exists_min_of_no_desc`, `exists_rank_lt`: a well-founded relation on `S` has a rank function
  with values in each ordinal that does not inject into `S`; `not_leC_FinSeq`,
  `not_leC_prod_FinSeq`.
* `IsMeas₁.isWfOn`: `ltU I μ β` is well-founded for a countably additive `μ`.
* `isOrd_uord`, `mem_uord`, `exists_of_mem_uord`; `uord_mem_iff`, `uord_eq_iff`,
  `uord_subset_iff`: comparison of `[f]_μ` and `[g]_μ`, with two bounds; `uord_bound`:
  independence of the bound; `uord_mono`; `uord_const_mem_iff`, `subset_uord_const`,
  `uord_const_eq`: constant functions; `uord_prin`: principal measures; `exists_ord_bound`: a
  function with ordinal values has a bound; `IsMeas₁.isUlp`, `uord_eq_ur`: the represented
  ordinals of the library.

## The maps `π_{ν,μ}`

* `piMap_uord`, `PiMap.eq_uord`: `π([f]_ν) = [f*]_μ` with `f*(u) = f(u ↾ m)`;
  `uord_mem_piMap_iff`: `[g]_μ < π([f]_ν)` if and only if `g(u) ∈ f(u ↾ m)` almost everywhere.
* `PiMap.eq_iff` (a function, and injective), `PiMap.mem_iff` (strictly increasing),
  `PiMap.subset_iff`, `PiMap.subset`, `PiMap.isOrd_left`, `PiMap.isOrd_right`,
  `PiMap.exists_of_mem` (the domain is closed downwards), `piMap_self`, `PiMap.trans` (the maps
  commute), `piMap_const`, `PiMap.mem_uord_const`, `isOrd_msB`.
* `IsDescT Z μ a`: the sequence `a` of ordinals descends along the tower `μ`.
  `IsTower.not_isDescT`: it does not exist if `μ` is countably complete. `IsTower.exists_desc_fn`,
  `IsTower.exists_isDescT`: it exists below the images of `θ` if `μ` is not countably complete,
  for an ordinal `θ` that does not inject into `Z`. `IsTower.ctblComplete_iff_no_desc`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Definability -/

section Definability

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

theorem isMeas_iff {κ I μ : V} : IsMeas κ I μ ↔ IsUltOn I μ ∧
    ∀ F, F ⊆ μ → SizeLt F κ → sep I (fun u => ∀ A, A ∈ F → u ∈ A) ∈ μ :=
  ⟨fun h => ⟨h.ult, h.add⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isMeas₁_iff {I μ : V} : IsMeas₁ I μ ↔ IsUltOn I μ ∧
    ∀ F, F ⊆ μ → F ≼ᶜ omega → sep I (fun u => ∀ A, A ∈ F → u ∈ A) ∈ μ :=
  ⟨fun h => ⟨h.ult, h.add⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isHomog_iff {κ Y Z μ : V} : IsHomog κ Y Z μ ↔ IsFunc μ (FinSeq Y) (meas₁ Z) ∧
    (∀ s, s ∈ FinSeq Y → app μ s ∈ meas κ Z) ∧
    (∀ t, t ∈ FinSeq Y → IsDim Z (app μ t) (dom t)) ∧
    ∀ s t, s ∈ FinSeq Y → t ∈ FinSeq Y → s ⊆ t → Projects Z (app μ t) (app μ s) :=
  ⟨fun h => ⟨h.func, h.compl, h.dim, h.proj⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem isHomogFor_iff {κ Y Z T μ : V} : IsHomogFor κ Y Z T μ ↔ IsTr Y Z T ∧ IsHomog κ Y Z μ ∧
    projM T Y Z = homS Y μ ∧ ∀ s, s ∈ FinSeq Y → sect Z T s ∈ app μ s :=
  ⟨fun h => ⟨h.tree, h.sys, h.proj_eq, h.large⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem isWHomog_iff {κ Y Z μ : V} : IsWHomog κ Y Z μ ↔ IsInj μ (FinSeq Y) (meas₁ Z) ∧
    (∀ s, s ∈ FinSeq Y → app μ s ∈ meas κ Z) ∧
    (∀ s, s ∈ FinSeq Y → ∃ n, n ⊆ dom s ∧ IsDim Z (app μ s) n) ∧
    ∀ s ν, s ∈ FinSeq Y → ν ∈ meas₁ Z → Projects Z (app μ s) ν →
      ∃ i, i ∈ (omega : V) ∧ app μ (rst s i) = ν :=
  ⟨fun h => ⟨h.inj, h.compl, h.dim, h.proj⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem isWHVia_iff {κ Y Z T μ : V} : IsWHVia κ Y Z T μ ↔ IsTr Y Z T ∧ IsWHomog κ Y Z μ ∧
    projM T Y Z = whomS Y Z μ ∧
    ∀ s, s ∈ FinSeq Y → ∃ k, k ∈ (omega : V) ∧ sect Z T (rst s k) ∈ app μ s :=
  ⟨fun h => ⟨h.tree, h.sys, h.proj_eq, h.large⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

@[defn] protected theorem DP.isMeas {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsMeas (f₁ c) (f₂ c) (f₃ c) := by simp only [isMeas_iff]; prove_def

@[defn] protected theorem DP.isMeas₁ {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DP fun c => IsMeas₁ (f₁ c) (f₂ c) := by simp only [isMeas₁_iff]; prove_def

@[defn] protected theorem DT.meas {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => meas (f₁ c) (f₂ c) := by unfold DerivedModel.meas; prove_def

@[defn] protected theorem DT.meas₁ {f₁ : (Fin n → V) → V}
    (h₁ : DT f₁) :
    DT fun c => meas₁ (f₁ c) := by unfold DerivedModel.meas₁; prove_def

@[defn] protected theorem DT.pw {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => pw (f₁ c) (f₂ c) := by unfold DerivedModel.pw; prove_def

@[defn] protected theorem DP.isDim {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsDim (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.IsDim; prove_def

@[defn] protected theorem DP.projects {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => Projects (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.Projects; prove_def

@[defn] protected theorem DP.isTower {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsTower (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.IsTower; prove_def

@[defn] protected theorem DP.ctblComplete {f₁ : (Fin n → V) → V}
    (h₁ : DT f₁) :
    DP fun c => CtblComplete (f₁ c) := by unfold DerivedModel.CtblComplete; prove_def

@[defn] protected theorem DP.isHomog {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsHomog (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by simp only [isHomog_iff]; prove_def

@[defn] protected theorem DT.twr {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => twr (f₁ c) (f₂ c) := by unfold DerivedModel.twr; prove_def

@[defn] protected theorem DT.homS {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => homS (f₁ c) (f₂ c) := by unfold DerivedModel.homS; prove_def

@[defn] protected theorem DP.isHomK {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsHomK (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.IsHomK; prove_def

@[defn] protected theorem DT.Hom {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => Hom (f₁ c) (f₂ c) := by unfold DerivedModel.Hom; prove_def

@[defn] protected theorem DT.HomLt {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => HomLt (f₁ c) (f₂ c) := by unfold DerivedModel.HomLt; prove_def

@[defn] protected theorem DP.isHomInf {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DP fun c => IsHomInf (f₁ c) (f₂ c) := by unfold DerivedModel.IsHomInf; prove_def

@[defn] protected theorem DP.isTr {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsTr (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.IsTr; prove_def

@[defn] protected theorem DT.sect {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => sect (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.sect; prove_def

@[defn] protected theorem DT.sectB {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => sectB (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.sectB; prove_def

@[defn] protected theorem DP.isHomogFor {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsHomogFor (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  simp only [isHomogFor_iff]; prove_def

@[defn] protected theorem DP.isHomTree {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsHomTree (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.IsHomTree; prove_def

@[defn] protected theorem DP.isWHomog {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsWHomog (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by simp only [isWHomog_iff]; prove_def

@[defn] protected theorem DT.subTwr {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => subTwr (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.subTwr; prove_def

@[defn] protected theorem DT.whomS {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => whomS (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.whomS; prove_def

@[defn] protected theorem DP.isWHomK {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsWHomK (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.IsWHomK; prove_def

@[defn] protected theorem DP.isWHVia {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsWHVia (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by simp only [isWHVia_iff]; prove_def

@[defn] protected theorem DP.isWHTree {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsWHTree (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.IsWHTree; prove_def

@[defn] protected theorem DT.ltU {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => ltU (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.ltU; prove_def

@[defn] protected theorem DT.uord {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => uord (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.uord; prove_def

@[defn] protected theorem DP.piMap {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => PiMap (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.PiMap; prove_def

@[defn] protected theorem DT.msB {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => msB (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.msB; prove_def

@[defn] protected theorem DT.ms {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => ms (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.ms; prove_def

@[defn] protected theorem DT.wms {f₁ f₂ f₃ f₄ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => wms (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.wms; prove_def

@[defn] protected theorem DT.ustar {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => ustar (f₁ c) (f₂ c) := by unfold DerivedModel.ustar; prove_def

@[defn] protected theorem DT.sysStar {f₁ f₂ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => sysStar (f₁ c) (f₂ c) := by unfold DerivedModel.sysStar; prove_def

end Definability

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UP.isMeas {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => IsMeas (f₁ A c) (f₂ A c) (f₃ A c) := by simp only [isMeas_iff]; prove_up

@[defnu] protected theorem UP.isMeas₁ {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UP fun A c => IsMeas₁ (f₁ A c) (f₂ A c) := by simp only [isMeas₁_iff]; prove_up

@[defnu] protected theorem UT.meas {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => meas (f₁ A c) (f₂ A c) := by unfold DerivedModel.meas; prove_up

@[defnu] protected theorem UT.meas₁ {f₁ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) :
    UT fun A c => meas₁ (f₁ A c) := by unfold DerivedModel.meas₁; prove_up

@[defnu] protected theorem UT.pw {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => pw (f₁ A c) (f₂ A c) := by unfold DerivedModel.pw; prove_up

@[defnu] protected theorem UP.isDim {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => IsDim (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.IsDim; prove_up

@[defnu] protected theorem UP.projects {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => Projects (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.Projects; prove_up

@[defnu] protected theorem UP.isTower {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => IsTower (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.IsTower; prove_up

@[defnu] protected theorem UP.ctblComplete {f₁ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) :
    UP fun A c => CtblComplete (f₁ A c) := by unfold DerivedModel.CtblComplete; prove_up

@[defnu] protected theorem UP.isHomog {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => IsHomog (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  simp only [isHomog_iff]; prove_up

@[defnu] protected theorem UT.twr {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => twr (f₁ A c) (f₂ A c) := by unfold DerivedModel.twr; prove_up

@[defnu] protected theorem UT.homS {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => homS (f₁ A c) (f₂ A c) := by unfold DerivedModel.homS; prove_up

@[defnu] protected theorem UP.isHomK {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => IsHomK (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.IsHomK; prove_up

@[defnu] protected theorem UT.Hom {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => Hom (f₁ A c) (f₂ A c) := by unfold DerivedModel.Hom; prove_up

@[defnu] protected theorem UT.HomLt {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => HomLt (f₁ A c) (f₂ A c) := by unfold DerivedModel.HomLt; prove_up

@[defnu] protected theorem UP.isHomInf {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UP fun A c => IsHomInf (f₁ A c) (f₂ A c) := by unfold DerivedModel.IsHomInf; prove_up

@[defnu] protected theorem UP.isTr {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => IsTr (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.IsTr; prove_up

@[defnu] protected theorem UT.sect {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => sect (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.sect; prove_up

@[defnu] protected theorem UT.sectB {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => sectB (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.sectB; prove_up

@[defnu] protected theorem UP.isHomogFor {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsHomogFor (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  simp only [isHomogFor_iff]; prove_up

@[defnu] protected theorem UP.isHomTree {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => IsHomTree (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold DerivedModel.IsHomTree; prove_up

@[defnu] protected theorem UP.isWHomog {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => IsWHomog (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  simp only [isWHomog_iff]; prove_up

@[defnu] protected theorem UT.subTwr {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => subTwr (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.subTwr; prove_up

@[defnu] protected theorem UT.whomS {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => whomS (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.whomS; prove_up

@[defnu] protected theorem UP.isWHomK {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UP fun A c => IsWHomK (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.IsWHomK; prove_up

@[defnu] protected theorem UP.isWHVia {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsWHVia (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  simp only [isWHVia_iff]; prove_up

@[defnu] protected theorem UP.isWHTree {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => IsWHTree (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold DerivedModel.IsWHTree; prove_up

@[defnu] protected theorem UT.ltU {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => ltU (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.ltU; prove_up

@[defnu] protected theorem UT.uord {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => uord (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.uord; prove_up

@[defnu] protected theorem UP.piMap {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => PiMap (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.PiMap; prove_up

@[defnu] protected theorem UT.msB {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => msB (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.msB; prove_up

@[defnu] protected theorem UT.ms {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => ms (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.ms; prove_up

@[defnu] protected theorem UT.wms {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => wms (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.wms; prove_up

@[defnu] protected theorem UT.ustar {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => ustar (f₁ A c) (f₂ A c) := by unfold DerivedModel.ustar; prove_up

@[defnu] protected theorem UT.sysStar {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) :
    UT fun A c => sysStar (f₁ A c) (f₂ A c) := by unfold DerivedModel.sysStar; prove_up

end Uniform

section Generic

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V] {n : ℕ}

/-- In a countable model the relation "`T` and `U` are `κ`-absolute complements" is definable,
because it is a statement about the forcing relation (`exists_formula_absCompl`). -/
@[defn] protected theorem DP.absCompl {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => AbsCompl (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  obtain ⟨χ, hχ⟩ := exists_formula_absCompl.{u}
  have h := ((DP.of_formula χ).congr (hχ V)).subst (t := ![f₁, f₂, f₃, f₄, f₅, f₆]) fun i => by
    fin_cases i <;> assumption
  exact h.congr fun c => Iff.rfl

@[defn] protected theorem DP.isAbsCompl {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => IsAbsCompl (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.IsAbsCompl; prove_def

@[defn] protected theorem DP.isUBk {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsUBk (f c) (g c) (h c) := by unfold DerivedModel.IsUBk; prove_def

@[defn] protected theorem DT.UBk {f : (Fin n → V) → V} (hf : DT f) : DT fun c => UBk (f c) := by
  unfold DerivedModel.UBk; prove_def

theorem mem_UBk {κ A : V} : A ∈ UBk κ ↔ IsUBk κ omega A := by
  rw [UBk, mem_sep, mem_power]
  exact and_iff_right_of_imp fun ⟨_, _, _, h⟩ => h ▸ fun _ hx => mem_Rl.2 (mem_projM.1 hx).1

end Generic

/-! ### Finite sequences -/

section Sequences

variable {V : Type u} [L.Structure V] [IsZF V] {Y Z s t u x k m n : V}

theorem dom_mem_omega (hs : s ∈ FinSeq Z) : dom s ∈ (omega : V) := (mem_FinSeq_dom hs).1

theorem isFunc_of_mem_FinSeq (hs : s ∈ FinSeq Z) : IsFunc s (dom s) Z := (mem_FinSeq_dom hs).2

/-- Two natural numbers are comparable by inclusion. -/
theorem omega_total (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) : m ⊆ n ∨ n ⊆ m :=
  ((isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn)).imp_left
    ((isOrd_of_mem_omega hn).1 m)

theorem subset_succ (n : V) : n ⊆ succ n := fun _ h => mem_succ.2 (.inl h)

theorem mem_omega_of_mem (hn : n ∈ (omega : V)) (hm : m ∈ n) : m ∈ (omega : V) :=
  mem_omega_subset hn m hm

theorem subset_of_mem_omega (hn : n ∈ (omega : V)) (hm : m ∈ n) : m ⊆ n :=
  (isOrd_of_mem_omega hn).1 m hm

/-- A subset of a natural number `n` that is a natural number is an element of `n` or `n` itself. -/
theorem mem_succ_of_subset (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) (h : m ⊆ n) :
    m ∈ succ n := ((isOrd_of_mem_omega hm).mem_succ_iff (isOrd_of_mem_omega hn)).2 h

theorem mem_pw : u ∈ pw Z n ↔ u ∈ FinSeq Z ∧ dom u = n := mem_sep

theorem pw_subset : pw Z n ⊆ FinSeq Z := fun _ h => (mem_pw.1 h).1

/-- The elements of `Z^n` are the functions from `n` to `Z`. -/
theorem mem_pw_iff (hn : n ∈ (omega : V)) : u ∈ pw Z n ↔ IsFunc u n Z := by
  rw [mem_pw]
  refine ⟨fun h => h.2 ▸ isFunc_of_mem_FinSeq h.1, fun h => ⟨mem_FinSeq.2 ⟨n, hn, h⟩, h.dom_eq⟩⟩

theorem mem_pw_dom (hu : u ∈ FinSeq Z) : u ∈ pw Z (dom u) := mem_pw.2 ⟨hu, rfl⟩

theorem mem_omega_of_mem_pw (hu : u ∈ pw Z n) : n ∈ (omega : V) :=
  (mem_pw.1 hu).2 ▸ dom_mem_omega (mem_pw.1 hu).1

/-- `Z^0 = {∅}`. -/
theorem mem_pw_zero : u ∈ pw Z ∅ ↔ u = ∅ := by
  rw [mem_pw]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← rst_dom_self h.1, h.2, rst_empty]
  · subst h
    exact ⟨empty_mem_FinSeq Z, eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy⟩ := mem_dom.1 hz; exact notMem_empty _ hy⟩

theorem pw_zero : pw Z ∅ = upair ∅ ∅ := SetModel.ext fun u => by
  rw [mem_pw_zero, mem_upair, or_self]

theorem dom_rst (hu : u ∈ FinSeq Z) (h : m ⊆ dom u) : dom (rst u m) = m :=
  ((isFunc_of_mem_FinSeq hu).rst h).dom_eq

/-- `u ↾ m ∈ Z^m` for `u ∈ Z^n` and `m ≤ n`. -/
theorem rst_mem_pw (hu : u ∈ pw Z n) (hm : m ∈ (omega : V)) (h : m ⊆ n) : rst u m ∈ pw Z m := by
  have h1 := mem_pw.1 hu
  exact mem_pw.2 ⟨rst_mem_FinSeq_of_mem_omega h1.1 hm, dom_rst h1.1 (h1.2 ▸ h)⟩

theorem rst_mem_pw_self (hu : u ∈ pw Z n) : rst u n = u := by
  obtain ⟨h1, rfl⟩ := mem_pw.1 hu; exact rst_dom_self h1

/-- `x ↾ n ∈ Z^n` for `x ∈ Z^ω`. -/
theorem rst_branch_mem_pw (hx : IsFunc x omega Z) (hn : n ∈ (omega : V)) : rst x n ∈ pw Z n :=
  (mem_pw_iff hn).2 (hx.rst (mem_omega_subset hn))

theorem dom_rst_branch (hx : IsFunc x omega Z) (hn : n ∈ (omega : V)) : dom (rst x n) = n :=
  (mem_pw.1 (rst_branch_mem_pw hx hn)).2

/-- Iterated restriction, in general. -/
theorem rst_rst_inter (f a b : V) : rst (rst f b) a = rst f (b ∩ a) := SetModel.ext fun p => by
  rw [mem_rst_iff, mem_rst_iff, mem_rst_iff]
  constructor
  · rintro ⟨⟨h1, a', h2, b', h3⟩, c, h4, d, rfl⟩
    obtain ⟨rfl, -⟩ := opair_inj.1 h3
    exact ⟨h1, _, mem_inter.2 ⟨h2, h4⟩, _, rfl⟩
  · rintro ⟨h1, a', h2, b', rfl⟩
    exact ⟨⟨h1, _, (mem_inter.1 h2).1, _, rfl⟩, _, (mem_inter.1 h2).2, _, rfl⟩

/-- `s ⊆ t` says that `s` is the restriction of `t` to its length. -/
theorem subset_iff_eq_rst {D : V} (hs : s ∈ FinSeq Y) (ht : IsFunc t D Z) :
    s ⊆ t ↔ dom s ⊆ D ∧ s = rst t (dom s) := by
  refine ⟨fun h => ?_, fun h => h.2 ▸ rst_subset⟩
  have h1 : dom s ⊆ D := fun i hi => by
    obtain ⟨y, hy⟩ := mem_dom.1 hi
    exact (opair_mem_prod.1 (ht.1 _ (h _ hy))).1
  exact ⟨h1, (isFunc_of_mem_FinSeq hs).isFn.eq_rst ht.isFn h1 h⟩

theorem FinSeq_subset_iff (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq Z) :
    s ⊆ t ↔ dom s ⊆ dom t ∧ s = rst t (dom s) := subset_iff_eq_rst hs (isFunc_of_mem_FinSeq ht)

theorem subset_branch_iff (hs : s ∈ FinSeq Y) (hx : IsFunc x omega Z) :
    s ⊆ x ↔ s = rst x (dom s) := by
  rw [subset_iff_eq_rst hs hx]
  exact and_iff_right (mem_omega_subset (dom_mem_omega hs))

theorem dom_subset_of_subset (h : s ⊆ t) : dom s ⊆ dom t := fun _ hi =>
  let ⟨y, hy⟩ := mem_dom.1 hi; mem_dom.2 ⟨y, h _ hy⟩

/-- A sequence of finite sequences of increasing lengths, each a restriction of the next one, has a
common extension. -/
theorem exists_branch_of_chain {c : V} (hc : ∀ n, n ∈ (omega : V) → app c n ∈ pw Z n ∧
    app c n = rst (app c (succ n)) n) :
    ∃ x, IsFunc x omega Z ∧ ∀ n, n ∈ (omega : V) → rst x n = app c n := by
  have hd : ∀ n, n ∈ (omega : V) → dom (app c n) = n := fun n hn => (mem_pw.1 (hc n hn).1).2
  obtain ⟨x, hx, h1, -⟩ := exists_glue (c := c) (Y := Z) fun i hi => by
    rw [hd i hi, hd _ (succ_mem_omega hi)]
    exact ⟨hi, (mem_pw_iff hi).1 (hc i hi).1, rfl, (hc i hi).2⟩
  exact ⟨x, hx, fun n hn => by rw [h1 n hn, hd n hn]⟩

/-- A function on `ω` whose restrictions to the natural numbers are sequences in `Z` belongs to
`Z^ω`. -/
theorem isFunc_of_rst (hx : IsFn x omega) (h : ∀ n, n ∈ (omega : V) → rst x n ∈ FinSeq Z) :
    IsFunc x omega Z := hx.isFunc fun n hn => by
  have h1 := h _ (succ_mem_omega hn)
  have h2 := hx.rst (mem_omega_subset (succ_mem_omega hn))
  have h3 := isFunc_of_mem_FinSeq h1
  rw [h2.dom_eq] at h3
  rw [← hx.app_rst (mem_omega_subset (succ_mem_omega hn)) (mem_succ.2 (.inr rfl))]
  exact h3.app_mem (mem_succ.2 (.inr rfl))

end Sequences

/-! ### Membership in the sets of Section 2 -/

section Membership

variable {V : Type u} [L.Structure V] [IsZF V] {κ l I Y Z T μ θ A B U x i s t k m n p a b f g β : V}

theorem IsMeas.sub_power (h : IsUltOn I μ) : μ ∈ power (power I) :=
  mem_power.2 fun A hA => mem_power.2 (h.sub A hA)

theorem mem_meas : μ ∈ meas κ Z ↔ IsMeas κ (FinSeq Z) μ := by
  rw [meas, mem_sep]; exact and_iff_right_of_imp fun h => IsMeas.sub_power h.ult

theorem mem_meas₁ : μ ∈ meas₁ Z ↔ IsMeas₁ (FinSeq Z) μ := by
  rw [meas₁, mem_sep]; exact and_iff_right_of_imp fun h => IsMeas.sub_power h.ult

theorem isFn_twr (μ x : V) : IsFn (twr μ x) omega := isFn_lam _

theorem app_twr (hn : n ∈ (omega : V)) : app (twr μ x) n = app μ (rst x n) := app_lam hn

theorem mem_homS : x ∈ homS Y μ ↔ IsFunc x omega Y ∧ CtblComplete (twr μ x) := by
  rw [homS, mem_sep, mem_funcs]

theorem homS_subset : homS Y μ ⊆ funcs omega Y := fun _ h => mem_funcs.2 (mem_homS.1 h).1

theorem mem_Hom : A ∈ Hom κ Y ↔ IsHomK κ Y A := by
  rw [Hom, mem_sep, mem_power]
  exact and_iff_right_of_imp fun ⟨_, _, _, h⟩ => h ▸ homS_subset

theorem mem_HomLt : A ∈ HomLt l Y ↔ A ⊆ funcs omega Y ∧ ∀ κ, κ ∈ l → IsHomK κ Y A := by
  rw [HomLt, mem_sep, mem_power]

theorem mem_sect : t ∈ sect Z T s ↔ t ∈ FinSeq Z ∧ opair s t ∈ T := mem_sep

theorem sect_subset : sect Z T s ⊆ FinSeq Z := fun _ h => (mem_sect.1 h).1

theorem mem_sectB : t ∈ sectB Z T x ↔
    ∃ n, n ∈ (omega : V) ∧ t ∈ FinSeq Z ∧ opair (rst x n) t ∈ T := by
  rw [sectB, mem_bigU]; simp only [mem_sect]

theorem isFn_subTwr (μ x i : V) : IsFn (subTwr μ x i) omega := isFn_lam _

theorem app_subTwr (hk : k ∈ (omega : V)) : app (subTwr μ x i) k = app μ (rst x (app i k)) :=
  app_lam hk

theorem mem_whomS : x ∈ whomS Y Z μ ↔ IsFunc x omega Y ∧ ∃ i, IsFunc i omega omega ∧
    IsTower Z omega (subTwr μ x i) ∧ CtblComplete (subTwr μ x i) := by
  rw [whomS, mem_sep, mem_funcs]; simp only [mem_Rl]

theorem whomS_subset : whomS Y Z μ ⊆ funcs omega Y := fun _ h => mem_funcs.2 (mem_whomS.1 h).1

theorem opair_mem_ltU : opair f g ∈ ltU I μ β ↔ (IsFunc f I β ∧ IsFunc g I β) ∧
    sep I (fun i => app f i ∈ app g i) ∈ μ := by
  rw [ltU, mem_sep, opair_mem_prod, mem_funcs, mem_funcs, pfst_opair, psnd_opair]

theorem mem_msB : a ∈ msB Y Z μ θ ↔ a ∈ θ ∨ ∃ s, s ∈ FinSeq Y ∧
    a ∈ uord (FinSeq Z) (app μ s) (succ θ) (lam (FinSeq Z) fun _ => θ) := by
  rw [msB, mem_union, mem_bigU]

/-- The conditions on the elements of the tree `ms(μ, θ)`. -/
theorem opair_mem_ms : opair s a ∈ ms Y Z μ θ ↔ (s ∈ FinSeq Y ∧ a ∈ FinSeq (msB Y Z μ θ)) ∧
    dom a = dom s ∧ (∅ ∈ dom s → app a ∅ ∈ θ) ∧
    ∀ n, succ n ∈ dom s → ∃ α, app a (succ n) ∈ α ∧
      PiMap Z (app μ (rst s n)) (app μ (rst s (succ n))) (app a n) α := by
  rw [ms, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem mem_ms : p ∈ ms Y Z μ θ ↔ ∃ s a, p = opair s a ∧ (s ∈ FinSeq Y ∧
    a ∈ FinSeq (msB Y Z μ θ)) ∧ dom a = dom s ∧ (∅ ∈ dom s → app a ∅ ∈ θ) ∧
    ∀ n, succ n ∈ dom s → ∃ α, app a (succ n) ∈ α ∧
      PiMap Z (app μ (rst s n)) (app μ (rst s (succ n))) (app a n) α := by
  constructor
  · intro h
    obtain ⟨s, a, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 (show p ∈ sep _ _ from h)).1
    exact ⟨s, a, rfl, opair_mem_ms.1 h⟩
  · rintro ⟨s, a, rfl, h⟩; exact opair_mem_ms.2 h

/-- The conditions on the elements of the tree `ms(μ, θ)` of a weak homogeneity system. -/
theorem opair_mem_wms : opair s a ∈ wms Y Z μ θ ↔ (s ∈ FinSeq Y ∧ a ∈ FinSeq (msB Y Z μ θ)) ∧
    dom a = dom s ∧ (∅ ∈ dom s → app a ∅ ∈ θ) ∧
    ∀ m k, m ∈ k → k ∈ dom s → Projects Z (app μ (rst s k)) (app μ (rst s m)) →
      ∃ α, app a k ∈ α ∧ PiMap Z (app μ (rst s m)) (app μ (rst s k)) (app a m) α := by
  rw [wms, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem mem_wms : p ∈ wms Y Z μ θ ↔ ∃ s a, p = opair s a ∧ (s ∈ FinSeq Y ∧
    a ∈ FinSeq (msB Y Z μ θ)) ∧ dom a = dom s ∧ (∅ ∈ dom s → app a ∅ ∈ θ) ∧
    ∀ m k, m ∈ k → k ∈ dom s → Projects Z (app μ (rst s k)) (app μ (rst s m)) →
      ∃ α, app a k ∈ α ∧ PiMap Z (app μ (rst s m)) (app μ (rst s k)) (app a m) α := by
  constructor
  · intro h
    obtain ⟨s, a, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 (show p ∈ sep _ _ from h)).1
    exact ⟨s, a, rfl, opair_mem_wms.1 h⟩
  · rintro ⟨s, a, rfl, h⟩; exact opair_mem_wms.2 h

theorem mem_ustar : A ∈ ustar I μ ↔ A ⊆ I ∧ ∃ B, B ∈ μ ∧ B ⊆ A := by
  rw [ustar, mem_sep, mem_power]

theorem isFn_sysStar (Z μ : V) : IsFn (sysStar Z μ) (dom μ) := isFn_lam _

theorem dom_sysStar : dom (sysStar Z μ) = dom μ := (isFn_sysStar Z μ).dom_eq

theorem app_sysStar (hs : s ∈ dom μ) : app (sysStar Z μ) s = ustar (FinSeq Z) (app μ s) :=
  app_lam hs

/-- An ultrafilter is `μ*` for itself. -/
theorem ustar_self (h : IsUltOn I μ) : ustar I μ = μ := SetModel.ext fun A => by
  rw [mem_ustar]
  exact ⟨fun ⟨hA, B, hB, hBA⟩ => h.up _ _ hB hBA hA, fun hA => ⟨h.sub A hA, A, hA, Subset.refl A⟩⟩

/-- Elements of `T` are pairs of sequences of the same length. -/
theorem IsTr.of_mem (hT : IsTr Y Z T) (h : opair s t ∈ T) :
    s ∈ FinSeq Y ∧ t ∈ FinSeq Z ∧ dom t = dom s := by
  obtain ⟨n, hn, s', t', hs, ht, e⟩ := hT.1 _ h
  obtain ⟨rfl, rfl⟩ := opair_inj.1 e
  exact ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩, by rw [hs.dom_eq, ht.dom_eq]⟩

theorem IsTr.rst_mem (hT : IsTr Y Z T) (h : opair s t ∈ T) (hk : k ∈ (omega : V)) :
    opair (rst s k) (rst t k) ∈ T := hT.2 s t k h hk

/-- The section `T_s` consists of sequences of length `dom s`. -/
theorem IsTr.sect_subset_pw (hT : IsTr Y Z T) : sect Z T s ⊆ pw Z (dom s) := fun t ht => by
  obtain ⟨h1, h2⟩ := mem_sect.1 ht
  exact mem_pw.2 ⟨h1, (hT.of_mem h2).2.2⟩

/-- `x ∈ p[T]` says that some `f` has `f ↾ n ∈ T_{x ↾ n}` for all `n`. -/
theorem mem_projM_iff_sect : x ∈ projM T Y Z ↔ IsFunc x omega Y ∧
    ∃ f, IsFunc f omega Z ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ sect Z T (rst x n) := by
  rw [mem_projM]
  refine and_congr_right fun _ => exists_congr fun f => and_congr_right fun hf =>
    forall_congr' fun n => imp_congr_right fun hn => ?_
  rw [mem_sect]
  exact (and_iff_right (hf.rst_mem_FinSeq hn)).symm

end Membership

/-! ### Ultrafilters -/

section Ultrafilters

variable {V : Type u} [L.Structure V] [IsZF V] {I J U W A B a N : V} {P Q : V → Prop}

/-- A property that is weaker on `I` than one that holds almost everywhere holds almost
everywhere. -/
theorem ae_mono (h : IsUltOn I U) (h1 : sep I P ∈ U) (h2 : ∀ i, i ∈ I → P i → Q i)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep I Q ∈ U :=
  h.sep_of h1 hQ fun i hi => h2 i ((mem_sep hP).1 hi).1 ((mem_sep hP).1 hi).2

/-- A property that holds at all elements of a set of measure one holds almost everywhere. -/
theorem ae_of_mem (h : IsUltOn I U) (hA : A ∈ U) (h2 : ∀ i, i ∈ A → Q i)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep I Q ∈ U := h.sep_of hA hQ h2

theorem ae_of_forall (h : IsUltOn I U) (h2 : ∀ i, i ∈ I → Q i)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep I Q ∈ U := h.sep_of h.top_mem hQ h2

theorem ae_and (h : IsUltOn I U) (h1 : sep I P ∈ U) (h2 : sep I Q ∈ U)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep I (fun i => P i ∧ Q i) ∈ U :=
  h.sep_of (h.inter _ _ h1 h2) (hP.and hQ) fun _ hi =>
    ⟨((mem_sep hP).1 (mem_inter.1 hi).1).2, ((mem_sep hQ).1 (mem_inter.1 hi).2).2⟩

/-- A property and its negation: exactly one of them holds almost everywhere. -/
theorem ae_not_iff (h : IsUltOn I U) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep I (fun i => ¬ P i) ∈ U ↔ sep I P ∉ U := by
  rw [← h.sdiff_mem_iff fun i hi => ((mem_sep hP).1 hi).1]
  refine iff_of_eq (congrArg (· ∈ U) (SetModel.ext fun i => ?_))
  rw [mem_sep hP.not, mem_sdiff, mem_sep hP]
  exact and_congr_right fun hi => not_congr (and_iff_right hi).symm

/-- A property that holds almost everywhere holds somewhere. -/
theorem ae_exists (h : IsUltOn I U) (h1 : sep I P ∈ U)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : ∃ i, i ∈ I ∧ P i :=
  let ⟨i, hi⟩ := h.nonempty h1; ⟨i, (mem_sep hP).1 hi⟩

/-- A statement that does not depend on `i` holds almost everywhere if and only if it holds. -/
theorem ae_const_iff (h : IsUltOn I U) (p : Prop) : sep I (fun _ => p) ∈ U ↔ p :=
  ⟨fun h1 => (ae_exists h h1 (.const p)).elim fun _ hi => hi.2,
    fun h1 => ae_of_forall h (fun _ _ => h1) (.const p)⟩

/-- Properties that are equivalent on `I` hold almost everywhere together. -/
theorem ae_congr (h : ∀ i, i ∈ I → (P i ↔ Q i))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep I P ∈ U ↔ sep I Q ∈ U := by
  refine iff_of_eq (congrArg (· ∈ U) (SetModel.ext fun i => ?_))
  rw [mem_sep hP, mem_sep hQ]; exact and_congr_right (h i)

/-- For `A ⊆ I`, `A` has measure one if and only if almost all `i` are in `A`. -/
theorem mem_iff_ae (hA : A ⊆ I) : A ∈ U ↔ sep I (fun i => i ∈ A) ∈ U := by
  refine iff_of_eq (congrArg (· ∈ U) (SetModel.ext fun i => ?_))
  rw [mem_sep]; exact ⟨fun hi => ⟨hA i hi, hi⟩, fun hi => hi.2⟩

/-- An ultrafilter that contains another one is equal to it. -/
theorem ult_eq_of_subset (h : IsUltOn I U) (h' : IsUltOn I W) (hs : U ⊆ W) : U = W :=
  Subset.antisymm hs fun A hA => (h.dich A (h'.sub A hA)).resolve_right fun h1 =>
    (h'.sdiff_mem_iff (h'.sub A hA)).1 (hs _ h1) hA

/-- An ultrafilter is closed under finite intersections. -/
theorem ult_fin_inter (h : IsUltOn I U) {F : V} (hF : F ⊆ U) (hN : N ∈ (omega : V))
    (hFN : F ≼ᶜ N) : sep I (fun i => ∀ A, A ∈ F → i ∈ A) ∈ U := by
  obtain ⟨f, hf, hinj⟩ := hFN
  refine ae_mono h (IsUltOn.sep_forall_mem h hN (P := fun m i => ∀ A, A ∈ F → app f A = m → i ∈ A)
    (by prove_def) fun m hm => ?_) fun i hi h1 A hA => h1 _ (hf.app_mem hA) A hA rfl
  by_cases h1 : ∃ A, A ∈ F ∧ app f A = m
  · obtain ⟨A, hA, rfl⟩ := h1
    exact ae_of_mem h (hF A hA) fun i hi B hB hBA => hinj B A hB hA hBA ▸ hi
  · exact ae_of_forall h fun i _ A hA hAm => (h1 ⟨A, hA, hAm⟩).elim

/-- The principal ultrafilter on `I` at `a`. -/
noncomputable def prin (I a : V) : V := sep (power I) fun A => a ∈ A

@[defn] protected theorem DT.prin {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => prin (f c) (g c) := by unfold DerivedModel.prin; prove_def

@[defnu] protected theorem UT.prin {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => prin (f A c) (g A c) := by unfold DerivedModel.prin; prove_up

theorem mem_prin : A ∈ prin I a ↔ A ⊆ I ∧ a ∈ A := by rw [prin, mem_sep, mem_power]

theorem isUltOn_prin (ha : a ∈ I) : IsUltOn I (prin I a) where
  sub _ h := (mem_prin.1 h).1
  up _ _ h h1 h2 := mem_prin.2 ⟨h2, h1 _ (mem_prin.1 h).2⟩
  inter _ _ h h' := mem_prin.2 ⟨fun z hz => (mem_prin.1 h).1 z (mem_inter.1 hz).1,
    mem_inter.2 ⟨(mem_prin.1 h).2, (mem_prin.1 h').2⟩⟩
  dich A hA := by
    by_cases h : a ∈ A
    · exact .inl (mem_prin.2 ⟨hA, h⟩)
    · exact .inr (mem_prin.2 ⟨fun z hz => (mem_sdiff.1 hz).1, mem_sdiff.2 ⟨ha, h⟩⟩)
  ne h := notMem_empty _ (mem_prin.1 h).2

/-- An ultrafilter that contains `{a}` is the principal one at `a`. -/
theorem eq_prin_of_mem (h : IsUltOn I U) (ha : upair a a ∈ U) : U = prin I a := by
  have haI : a ∈ I := h.sub _ ha a (by simp)
  refine (ult_eq_of_subset (isUltOn_prin haI) h fun A hA => ?_).symm
  obtain ⟨h1, h2⟩ := mem_prin.1 hA
  exact h.up _ _ ha (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ h2) h1

theorem singleton_mem_prin (ha : a ∈ I) : upair a a ∈ prin I a :=
  mem_prin.2 ⟨fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ ha, by simp⟩

theorem prin_subset_power : prin I a ⊆ power I := fun _ h => mem_power.2 (mem_prin.1 h).1

end Ultrafilters

/-! ### Measures -/

section Measures

variable {V : Type u} [L.Structure V] [IsZF V] {κ κ' ρ I J U μ ν F Z a A : V} {P : V → V → Prop}

/-- A principal ultrafilter is closed under all intersections. -/
theorem isMeas_prin (ha : a ∈ I) (κ : V) : IsMeas κ I (prin I a) where
  ult := isUltOn_prin ha
  add _ hF _ := mem_prin.2 ⟨fun _ hi => ((mem_sep).1 hi).1,
    (mem_sep).2 ⟨ha, fun A hA => (mem_prin.1 (hF A hA)).2⟩⟩

theorem isMeas₁_prin (ha : a ∈ I) : IsMeas₁ I (prin I a) where
  ult := isUltOn_prin ha
  add _ hF _ := mem_prin.2 ⟨fun _ hi => ((mem_sep).1 hi).1,
    (mem_sep).2 ⟨ha, fun A hA => (mem_prin.1 (hF A hA)).2⟩⟩

/-- A `κ`-additive measure is `κ'`-additive for `κ' ≤ κ`. -/
theorem IsMeas.mono (h : IsMeas κ I μ) (hκ : κ' ⊆ κ) : IsMeas κ' I μ :=
  ⟨h.ult, fun F hF ⟨α, hα, h1⟩ => h.add F hF ⟨α, hκ α hα, h1⟩⟩

theorem meas_mono (hκ : κ' ⊆ κ) : meas κ Z ⊆ meas κ' Z := fun _ h =>
  mem_meas.2 ((mem_meas.1 h).mono hκ)

/-- For `κ > ω` a `κ`-additive measure is countably additive. -/
theorem IsMeas.isMeas₁ (h : IsMeas κ I μ) (hω : omega ∈ κ) : IsMeas₁ I μ :=
  ⟨h.ult, fun F hF h1 => h.add F hF ⟨_, hω, h1⟩⟩

theorem meas_subset_meas₁ (hω : omega ∈ κ) : meas κ Z ⊆ meas₁ Z := fun _ h =>
  mem_meas₁.2 ((mem_meas.1 h).isMeas₁ hω)

/-- For `κ ≤ ω` the `κ`-additive measures are the ultrafilters. -/
theorem isMeas_iff_isUltOn (hκ : κ ⊆ omega) : IsMeas κ I μ ↔ IsUltOn I μ :=
  ⟨fun h => h.ult, fun h => ⟨h, fun _ hF ⟨α, hα, h1⟩ => ult_fin_inter h hF (hκ α hα) h1⟩⟩

/-- For `κ ≤ ω` every countably additive measure is `κ`-additive. -/
theorem meas₁_subset_meas (hκ : κ ⊆ omega) : meas₁ Z ⊆ meas κ Z := fun _ h =>
  mem_meas.2 ((isMeas_iff_isUltOn hκ).2 (mem_meas₁.1 h).ult)

/-- The countably additive measures are the `ω₁`-additive ones. -/
theorem isMeas_omega1_iff (hκ : IsOmega1 κ) : IsMeas κ I μ ↔ IsMeas₁ I μ := by
  rw [isMeas_iff, isMeas₁_iff]; simp only [hκ.sizeLt_iff]

theorem meas_omega1 (hκ : IsOmega1 κ) : meas κ Z = meas₁ Z := SetModel.ext fun μ => by
  rw [mem_meas, mem_meas₁, isMeas_omega1_iff hκ]

/-- Fewer than `κ` properties that hold almost everywhere hold almost everywhere together. -/
theorem IsMeas.ae_ball (h : IsMeas κ I μ) (hκ : IsOrd κ) (hJ : SizeLt J κ)
    (h1 : ∀ j, j ∈ J → sep I (P j) ∈ μ)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep I (fun i => ∀ j, j ∈ J → P j i) ∈ μ := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  have hd : DT fun c : Fin 1 → V => sep I (P (c 0)) := by prove_def
  refine ae_mono h.ult (h.add (repl J fun j => sep I (P j)) (fun A hA => ?_) (hJ.repl hκ hd))
    fun i hi h2 j hj => ?_
  · obtain ⟨j, hj, rfl⟩ := (mem_repl hd).1 hA; exact h1 j hj
  · exact ((mem_sep (hP' (.const j) (.var 0))).1 (h2 _ (mem_repl_of_mem hj hd))).2

/-- Countably many properties that hold almost everywhere hold almost everywhere together. -/
theorem IsMeas₁.ae_ball (h : IsMeas₁ I μ) (hJ : J ≼ᶜ omega) (h1 : ∀ j, j ∈ J → sep I (P j) ∈ μ)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep I (fun i => ∀ j, j ∈ J → P j i) ∈ μ := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  exact ((isMeas_omega1_iff hκ).2 h).ae_ball hκ.1 (hκ.sizeLt_iff.2 hJ) h1 hP

/-- If almost every `i` has one of fewer than `κ` properties, one of them holds almost
everywhere. -/
theorem IsMeas.ae_bex (h : IsMeas κ I μ) (hκ : IsOrd κ) (hJ : SizeLt J κ)
    (h1 : sep I (fun i => ∃ j, j ∈ J ∧ P j i) ∈ μ)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ j, j ∈ J ∧ sep I (P j) ∈ μ := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i, -, ⟨j, hj, h2⟩, h3⟩ := ae_exists h.ult (ae_and h.ult h1
    (h.ae_ball hκ hJ (P := fun j i => ¬ P j i) fun j hj => (ae_not_iff h.ult).2 (hcon j hj)))
  exact h3 j hj h2

theorem IsMeas₁.ae_bex (h : IsMeas₁ I μ) (hJ : J ≼ᶜ omega)
    (h1 : sep I (fun i => ∃ j, j ∈ J ∧ P j i) ∈ μ)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ j, j ∈ J ∧ sep I (P j) ∈ μ := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  exact ((isMeas_omega1_iff hκ).2 h).ae_bex hκ.1 (hκ.sizeLt_iff.2 hJ) h1 hP

/-- The intersection of the sets `F(j)`, `j ∈ J`, of measure one. -/
theorem IsMeas.iInter_mem (h : IsMeas κ I μ) (hκ : IsOrd κ) (hJ : SizeLt J κ)
    (h1 : ∀ j, j ∈ J → app F j ∈ μ) : sep I (fun i => ∀ j, j ∈ J → i ∈ app F j) ∈ μ :=
  h.ae_ball hκ hJ (P := fun j i => i ∈ app F j) fun j hj =>
    (mem_iff_ae (h.ult.sub _ (h1 j hj))).1 (h1 j hj)

theorem IsMeas₁.iInter_mem (h : IsMeas₁ I μ) (hJ : J ≼ᶜ omega) (h1 : ∀ j, j ∈ J → app F j ∈ μ) :
    sep I (fun i => ∀ j, j ∈ J → i ∈ app F j) ∈ μ :=
  h.ae_ball hJ (P := fun j i => i ∈ app F j) fun j hj =>
    (mem_iff_ae (h.ult.sub _ (h1 j hj))).1 (h1 j hj)

/-- A `κ`-additive measure on a set of size less than `κ` is principal. -/
theorem IsMeas.exists_eq_prin (h : IsMeas κ I μ) (hκ : IsOrd κ) (hI : SizeLt I κ) :
    ∃ a, a ∈ I ∧ μ = prin I a := by
  obtain ⟨a, ha, h1⟩ := h.ae_bex hκ hI (P := fun j i => i = j)
    (ae_of_forall h.ult fun i hi => ⟨i, hi, rfl⟩)
  refine ⟨a, ha, eq_prin_of_mem h.ult (h.ult.up _ _ h1 (fun i hi => ?_) fun i hi => ?_)⟩
  · rw [((mem_sep).1 hi).2]; simp
  · rw [mem_upair, or_self] at hi; exact hi ▸ ha

/-- A countably additive measure on a countable set is principal. -/
theorem IsMeas₁.exists_eq_prin (h : IsMeas₁ I μ) (hI : I ≼ᶜ omega) : ∃ a, a ∈ I ∧ μ = prin I a := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  exact ((isMeas_omega1_iff hκ).2 h).exists_eq_prin hκ.1 (hκ.sizeLt_iff.2 hI)

/-! ### The complete ultrafilters of the library -/

/-- If the elements of `V_ρ` have size less than `κ`, a `κ`-additive measure is closed under the
intersections of the families that are indexed by elements of `V_ρ`. -/
theorem IsMeas.isCM (h : IsMeas κ I μ) (hκ : IsOrd κ) (hρ : ∀ x, x ∈ Vs ρ → SizeLt x κ) :
    IsCM ρ I μ where
  sub := h.ult.sub
  up := h.ult.up
  inter J _ hJ h1 := h.iInter_mem hκ (hρ J hJ) h1
  union J F hJ h1 h2 := by
    obtain ⟨j, hj, h3⟩ := h.ae_bex hκ (hρ J hJ) (P := fun j i => i ∈ app F j) h2
    exact ⟨j, hj, (mem_iff_ae (h1 j hj)).2 h3⟩

/-- An ultrafilter that is closed under the intersections of the families that are indexed by
elements of `V_κ` is `κ`-additive. -/
theorem isMeas_of_isCM_of_ult (h : IsCM κ I μ) (hκ : IsOrd κ) (hU : IsUltOn I μ) :
    IsMeas κ I μ := by
  refine ⟨hU, fun F hF ⟨α, hα, g, hg, hinj⟩ => ?_⟩
  have hJ : sep α (fun ξ => ∃ A, A ∈ F ∧ app g A = ξ) ∈ Vs κ := (mem_Vs hκ).2 <|
    (isOrd_rk _).mem_of_subset_of_mem hκ (rk_mono (y := α) fun ξ hξ => ((mem_sep).1 hξ).1)
      (by rwa [rk_ord (hκ.mem hα)])
  have h1 : ∀ {ξ}, ξ ∈ α → app (lam α fun ξ => sUnion (sep F fun A => app g A = ξ)) ξ =
    sUnion (sep F fun A => app g A = ξ) := fun hξ => app_lam hξ
  have h2 : ∀ {A}, A ∈ F → sUnion (sep F fun B => app g B = app g A) = A := fun {A} hA =>
    SetModel.ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨B, hB, hz⟩
        obtain ⟨hB, h3⟩ := (mem_sep).1 hB
        exact hinj B A hB hA h3 ▸ hz
      · exact fun hz => ⟨A, (mem_sep).2 ⟨hA, rfl⟩, hz⟩
  refine ae_mono hU (h.inter _ (lam α fun ξ => sUnion (sep F fun A => app g A = ξ)) hJ
    fun ξ hξ => ?_) fun i hi h3 A hA => ?_
  · obtain ⟨hξ, A, hA, rfl⟩ := (mem_sep).1 hξ
    rw [h1 hξ, h2 hA]; exact hF A hA
  · have h4 := h3 (app g A) ((mem_sep).2 ⟨hg.app_mem hA, A, hA, rfl⟩)
    rwa [h1 (hg.app_mem hA), h2 hA] at h4

end Measures

section MeasuresZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {κ I μ Z : V}

theorem isMeas_of_isCM (h : IsCM κ I μ) (hκ : IsLim κ) (hω : omega ∈ κ) : IsMeas κ I μ :=
  isMeas_of_isCM_of_ult h hκ.1 (h.isUltOn hκ hω)

/-- For an inaccessible cardinal `κ` the `κ`-additive measures are the complete ultrafilters of the
library. -/
theorem isMeas_iff_isCM (hκ : IsInacc κ) : IsMeas κ I μ ↔ IsCM κ I μ :=
  ⟨fun h => h.isCM hκ.1.1.1 fun _ hx => hκ.sizeLt_of_mem hx,
    fun h => isMeas_of_isCM h hκ.1.1 hκ.2.1⟩

theorem meas_eq_cms (hκ : IsInacc κ) : meas κ Z = cms κ (FinSeq Z) := SetModel.ext fun μ => by
  rw [mem_meas, mem_cms, isMeas_iff_isCM hκ]

end MeasuresZFC

/-! ### The dimension of a measure -/

section Dimension

variable {V : Type u} [L.Structure V] [IsZF V] {κ Z μ ν ρ m n k A : V}

theorem IsDim.mem_omega (h : IsDim Z μ n) : n ∈ (omega : V) := h.1

/-- An ultrafilter on `Z^{<ω}` has at most one dimension. -/
theorem IsDim.unique (hμ : IsUltOn (FinSeq Z) μ) (h : IsDim Z μ m) (h' : IsDim Z μ n) : m = n := by
  obtain ⟨u, hu⟩ := hμ.nonempty (hμ.inter _ _ h.2 h'.2)
  exact (mem_pw.1 (mem_inter.1 hu).1).2.symm.trans (mem_pw.1 (mem_inter.1 hu).2).2

/-- A countably additive measure on `Z^{<ω}` has a dimension: one of the countably many sets `Z^n`
has measure one. -/
theorem IsMeas₁.exists_isDim (h : IsMeas₁ (FinSeq Z) μ) : ∃ n, IsDim Z μ n := by
  obtain ⟨n, hn, h1⟩ := h.ae_bex (LeC.refl _) (P := fun n u => dom u = n)
    (ae_of_forall h.ult fun u hu => ⟨dom u, dom_mem_omega hu, rfl⟩)
  exact ⟨n, hn, h1⟩

/-- Almost all `u` have the length `dim(μ)`. -/
theorem IsDim.ae_dom (h : IsDim Z μ n) : sep (FinSeq Z) (fun u => dom u = n) ∈ μ := h.2

/-- A subset of `Z^{<ω}` of measure one can be cut down to `Z^n`. -/
theorem IsDim.inter_mem_iff (hμ : IsUltOn (FinSeq Z) μ) (h : IsDim Z μ n) (hA : A ⊆ FinSeq Z) :
    A ∩ pw Z n ∈ μ ↔ A ∈ μ :=
  ⟨fun h1 => hμ.up _ _ h1 (fun _ hz => (mem_inter.1 hz).1) hA, fun h1 => hμ.inter _ _ h1 h.2⟩

/-- The statement that `P` holds for almost all elements of `Z^n`, where `n = dim(μ)`. -/
theorem IsDim.sep_pw_mem_iff (hμ : IsUltOn (FinSeq Z) μ) (h : IsDim Z μ n) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (pw Z n) P ∈ μ ↔ sep (FinSeq Z) P ∈ μ := by
  rw [← h.inter_mem_iff hμ (A := sep (FinSeq Z) P) fun _ hz => ((mem_sep hP).1 hz).1]
  refine iff_of_eq (congrArg (· ∈ μ) (SetModel.ext fun u => ?_))
  rw [mem_sep hP, mem_inter, mem_sep hP, mem_pw]; tauto

/-- A measure of dimension `0` is the principal one at the empty sequence. -/
theorem isDim_zero_iff (hμ : IsUltOn (FinSeq Z) μ) : IsDim Z μ ∅ ↔ μ = prin (FinSeq Z) ∅ := by
  refine ⟨fun h => eq_prin_of_mem hμ (pw_zero (Z := Z) ▸ h.2), fun h => ⟨empty_mem_omega, ?_⟩⟩
  rw [h, pw_zero]; exact singleton_mem_prin (empty_mem_FinSeq Z)

/-- The dimension of the principal measure at `a` is the length of `a`. -/
theorem isDim_prin {a : V} (ha : a ∈ FinSeq Z) : IsDim Z (prin (FinSeq Z) a) (dom a) :=
  ⟨dom_mem_omega ha, mem_prin.2 ⟨pw_subset, mem_pw_dom ha⟩⟩

/-! ### Projections -/

/-- The projection of `μ` to `Z^m`: `A` has measure one if and only if `u ↾ m ∈ A` for `μ`-almost
all `u`. -/
noncomputable def mprj (Z m μ : V) : V :=
  sep (power (FinSeq Z)) fun A => sep (FinSeq Z) (fun u => rst u m ∈ A) ∈ μ

@[defn] protected theorem DT.mprj {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => mprj (f c) (g c) (h c) := by unfold DerivedModel.mprj; prove_def

@[defnu] protected theorem UT.mprj {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UT fun A c => mprj (f A c) (g A c) (h A c) := by
  unfold DerivedModel.mprj; prove_up

theorem mem_mprj : A ∈ mprj Z m μ ↔ A ⊆ FinSeq Z ∧
    sep (FinSeq Z) (fun u => rst u m ∈ A) ∈ μ := by rw [mprj, mem_sep, mem_power]

theorem isUltOn_mprj (hμ : IsUltOn (FinSeq Z) μ) (hm : m ∈ (omega : V)) :
    IsUltOn (FinSeq Z) (mprj Z m μ) where
  sub _ h := (mem_mprj.1 h).1
  up _ _ h h1 h2 := mem_mprj.2 ⟨h2, ae_mono hμ (mem_mprj.1 h).2 fun _ _ => h1 _⟩
  inter A B h h' := mem_mprj.2 ⟨fun z hz => (mem_mprj.1 h).1 z (mem_inter.1 hz).1,
    ae_mono hμ (ae_and hμ (mem_mprj.1 h).2 (mem_mprj.1 h').2) fun _ _ h1 => mem_inter.2 h1⟩
  dich A hA := by
    refine or_iff_not_imp_left.2 fun h => mem_mprj.2 ⟨fun _ hz => (mem_sdiff.1 hz).1, ?_⟩
    refine ae_mono hμ ((ae_not_iff hμ).2 fun h1 => h (mem_mprj.2 ⟨hA, h1⟩)) fun u hu h1 => ?_
    exact mem_sdiff.2 ⟨rst_mem_FinSeq_of_mem_omega hu hm, h1⟩
  ne h := by
    obtain ⟨u, -, hu⟩ := ae_exists hμ (mem_mprj.1 h).2
    exact notMem_empty _ hu

/-- The common proof that `mprj` keeps the additivity: a family `F` of sets of measure one is
replaced by the family of the sets `{u : u ↾ m ∈ A}`, `A ∈ F`. -/
theorem mprj_add {F : V} (hμ : IsUltOn (FinSeq Z) μ) (hm : m ∈ (omega : V))
    (h : sep (FinSeq Z) (fun u => ∀ A, A ∈ F → rst u m ∈ A) ∈ μ) :
    sep (FinSeq Z) (fun u => ∀ A, A ∈ F → u ∈ A) ∈ mprj Z m μ :=
  mem_mprj.2 ⟨fun _ hz => ((mem_sep).1 hz).1, ae_mono hμ h fun _ hu h1 =>
    (mem_sep).2 ⟨rst_mem_FinSeq_of_mem_omega hu hm, h1⟩⟩

/-- The projection of a `κ`-additive measure is `κ`-additive. -/
theorem IsMeas.mprj (h : IsMeas κ (FinSeq Z) μ) (hκ : IsOrd κ) (hm : m ∈ (omega : V)) :
    IsMeas κ (FinSeq Z) (mprj Z m μ) :=
  ⟨isUltOn_mprj h.ult hm, fun F hF h1 => mprj_add h.ult hm <|
    h.ae_ball hκ h1 (P := fun A u => rst u m ∈ A) fun A hA => (mem_mprj.1 (hF A hA)).2⟩

theorem IsMeas₁.mprj (h : IsMeas₁ (FinSeq Z) μ) (hm : m ∈ (omega : V)) :
    IsMeas₁ (FinSeq Z) (mprj Z m μ) :=
  ⟨isUltOn_mprj h.ult hm, fun F hF h1 => mprj_add h.ult hm <|
    h.ae_ball h1 (P := fun A u => rst u m ∈ A) fun A hA => (mem_mprj.1 (hF A hA)).2⟩

theorem isDim_mprj (hμ : IsUltOn (FinSeq Z) μ) (h : IsDim Z μ n) (hm : m ∈ (omega : V))
    (hmn : m ⊆ n) : IsDim Z (mprj Z m μ) m :=
  ⟨hm, mem_mprj.2 ⟨pw_subset, ae_of_mem hμ h.2 fun _ hu => rst_mem_pw hu hm hmn⟩⟩

/-- For a measure `μ` that projects to `ν`, of dimension `m`, a set `A` has `ν`-measure one if and
only if `u ↾ m ∈ A` for `μ`-almost all `u`. In the definition this is stated for `A ⊆ Z^m`. -/
theorem Projects.mem_iff (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (h : Projects Z μ ν) (hm : IsDim Z ν m) (hA : A ⊆ FinSeq Z) :
    A ∈ ν ↔ sep (FinSeq Z) (fun u => rst u m ∈ A) ∈ μ := by
  obtain ⟨m', n, hmn, hn, hm', h1⟩ := h
  obtain rfl := hm.unique hν hm'
  rw [← hm.inter_mem_iff hν hA, h1 _ fun _ hz => (mem_inter.1 hz).2, hn.sep_pw_mem_iff hμ]
  refine ⟨fun h2 => ae_mono hμ h2 fun _ _ h3 => (mem_inter.1 h3).1, fun h2 => ?_⟩
  refine ae_mono hμ (ae_and hμ h2 (P := fun u => rst u m ∈ A) (Q := fun u => u ∈ pw Z n)
    ((mem_iff_ae pw_subset).1 hn.2)) fun u _ h3 => mem_inter.2 ⟨h3.1, rst_mem_pw h3.2 hm.1 hmn⟩

/-- A property that holds `ν`-almost everywhere holds at `u ↾ m` for `μ`-almost all `u`, and
conversely. -/
theorem Projects.ae_iff (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (h : Projects Z μ ν) (hm : IsDim Z ν m) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (FinSeq Z) P ∈ ν ↔ sep (FinSeq Z) (fun u => P (rst u m)) ∈ μ := by
  have hP' : DP fun c : Fin 1 → V => P (rst (c 0) m) := DP.comp₁ hP (by prove_def)
  rw [h.mem_iff hμ hν hm fun _ hz => ((mem_sep hP).1 hz).1]
  refine ae_congr (fun u hu => ?_) (by prove_def) hP'
  rw [mem_sep hP]; exact and_iff_right (rst_mem_FinSeq_of_mem_omega hu hm.1)

/-- One direction in the definition is enough: `μ` projects to `ν` if `u ↾ m ∈ A` for `μ`-almost all
`u` whenever `ν(A) = 1`. -/
theorem projects_of (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν) (hn : IsDim Z μ n)
    (hm : IsDim Z ν m) (hmn : m ⊆ n)
    (h : ∀ A, A ∈ ν → sep (FinSeq Z) (fun u => rst u m ∈ A) ∈ μ) : Projects Z μ ν := by
  refine ⟨m, n, hmn, hn, hm, fun A hA => ?_⟩
  have hA' := Subset.trans hA (pw_subset (Z := Z))
  rw [hn.sep_pw_mem_iff hμ]
  refine ⟨h A, fun h1 => (hν.dich A hA').resolve_right fun h2 => ?_⟩
  obtain ⟨u, -, h3, h4⟩ := ae_exists hμ (ae_and hμ h1 (h _ h2))
  exact (mem_sdiff.1 h4).2 h3

/-- The dimension of the projection is at most that of the measure. -/
theorem Projects.dim_subset (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (h : Projects Z μ ν) (hn : IsDim Z μ n) (hm : IsDim Z ν m) : m ⊆ n := by
  obtain ⟨m', n', hmn, hn', hm', -⟩ := h
  rwa [hm.unique hν hm', hn.unique hμ hn']

/-- A measure with a dimension projects to itself. -/
theorem Projects.refl (hμ : IsUltOn (FinSeq Z) μ) (hn : IsDim Z μ n) : Projects Z μ μ :=
  projects_of hμ hμ hn hn (Subset.refl n) fun _ hA =>
    ae_of_mem hμ (hμ.inter _ _ hA hn.2) fun _ hu =>
      (rst_mem_pw_self (mem_inter.1 hu).2).symm ▸ (mem_inter.1 hu).1

/-- A measure with a dimension `n` projects to its projection to `Z^m`, for `m ≤ n`. -/
theorem projects_mprj (hμ : IsUltOn (FinSeq Z) μ) (hn : IsDim Z μ n) (hm : m ∈ (omega : V))
    (hmn : m ⊆ n) : Projects Z μ (mprj Z m μ) :=
  projects_of hμ (isUltOn_mprj hμ hm) hn (isDim_mprj hμ hn hm hmn) hmn fun _ hA => (mem_mprj.1 hA).2

/-- A projection of `μ` of dimension `m` is the projection `mprj Z m μ`. -/
theorem Projects.eq_mprj (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (h : Projects Z μ ν) (hm : IsDim Z ν m) : ν = mprj Z m μ :=
  ult_eq_of_subset hν (isUltOn_mprj hμ hm.1) fun A hA =>
    mem_mprj.2 ⟨hν.sub A hA, (h.mem_iff hμ hν hm (hν.sub A hA)).1 hA⟩

/-- The projection to a given dimension is unique. -/
theorem Projects.unique (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (hρ : IsUltOn (FinSeq Z) ρ) (h : Projects Z μ ν) (h' : Projects Z μ ρ) (hm : IsDim Z ν m)
    (hm' : IsDim Z ρ m) : ν = ρ := by rw [h.eq_mprj hμ hν hm, h'.eq_mprj hμ hρ hm']

/-- A projection of the same dimension is the measure itself. -/
theorem Projects.eq_of_dim_eq (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (h : Projects Z μ ν) (hn : IsDim Z μ n) (hn' : IsDim Z ν n) : ν = μ :=
  h.unique hμ hν hμ (.refl hμ hn) hn' hn

theorem Projects.trans (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (hρ : IsUltOn (FinSeq Z) ρ) (h : Projects Z μ ν) (h' : Projects Z ν ρ) : Projects Z μ ρ := by
  obtain ⟨m, n, hmn, hn, hm, -⟩ := id h
  obtain ⟨k, m', hkm, hm', hk, -⟩ := id h'
  obtain rfl := hm.unique hν hm'
  refine projects_of hμ hρ hn hk (Subset.trans hkm hmn) fun A hA => ?_
  have h1 := (h.ae_iff hμ hν hm).1 ((h'.mem_iff hν hρ hk (hρ.sub A hA)).1 hA)
  exact ae_mono hμ h1 fun u _ h2 => by rwa [rst_rst hkm] at h2

/-- Of two projections of one measure, the one with the larger dimension projects to the other. -/
theorem Projects.of_subset (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (hρ : IsUltOn (FinSeq Z) ρ) (h : Projects Z μ ν) (h' : Projects Z μ ρ) (hm : IsDim Z ν m)
    (hk : IsDim Z ρ k) (hkm : k ⊆ m) : Projects Z ν ρ := by
  refine projects_of hν hρ hm hk hkm fun A hA => (h.ae_iff hμ hν hm).2 ?_
  refine ae_mono hμ ((h'.mem_iff hμ hρ hk (hρ.sub A hA)).1 hA) fun u _ h2 => ?_
  rwa [rst_rst hkm]

/-- The projection of a `κ`-additive measure is `κ`-additive. -/
theorem Projects.isMeas (h : IsMeas κ (FinSeq Z) μ) (hκ : IsOrd κ) (hν : IsUltOn (FinSeq Z) ν)
    (hp : Projects Z μ ν) : IsMeas κ (FinSeq Z) ν := by
  obtain ⟨m, -, -, -, hm, -⟩ := id hp
  rw [hp.eq_mprj h.ult hν hm]; exact h.mprj hκ hm.1

theorem Projects.isMeas₁ (h : IsMeas₁ (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (hp : Projects Z μ ν) : IsMeas₁ (FinSeq Z) ν := by
  obtain ⟨m, -, -, -, hm, -⟩ := id hp
  rw [hp.eq_mprj h.ult hν hm]; exact h.mprj hm.1

/-- The projection of the principal measure at `a` to `Z^m` is the principal measure at `a ↾ m`. -/
theorem mprj_prin {a : V} (ha : a ∈ FinSeq Z) :
    mprj Z m (prin (FinSeq Z) a) = prin (FinSeq Z) (rst a m) := SetModel.ext fun A => by
  rw [mem_mprj, mem_prin, mem_prin, mem_sep]
  exact and_congr_right fun _ => ⟨fun h => h.2.2, fun h => ⟨fun _ hz => ((mem_sep).1 hz).1, ha, h⟩⟩

end Dimension

/-! ### Towers and homogeneity systems -/

section Towers

variable {V : Type u} [L.Structure V] [IsZF V] {κ Y Z T μ ν x s t m n k i A : V}

theorem IsTower.isMeas₁ (h : IsTower Z k μ) (hn : n ∈ k) : IsMeas₁ (FinSeq Z) (app μ n) :=
  (h.2 n hn).1

theorem IsTower.isUltOn (h : IsTower Z k μ) (hn : n ∈ k) : IsUltOn (FinSeq Z) (app μ n) :=
  (h.2 n hn).1.ult

theorem IsTower.isDim (h : IsTower Z k μ) (hn : n ∈ k) : IsDim Z (app μ n) n := (h.2 n hn).2.1

theorem IsTower.projects (h : IsTower Z k μ) (hn : n ∈ k) (hm : m ⊆ n) (hm' : m ∈ (omega : V)) :
    Projects Z (app μ n) (app μ m) := (h.2 n hn).2.2 m hm hm'

/-- The first measure of a tower is the principal measure at the empty sequence. -/
theorem IsTower.zero (h : IsTower Z k μ) (h0 : ∅ ∈ k) : app μ ∅ = prin (FinSeq Z) ∅ :=
  (isDim_zero_iff (h.isUltOn h0)).1 (h.isDim h0)

/-- It is enough that each measure of an infinite tower projects to the one before it. -/
theorem isTower_of_succ (h : ∀ n, n ∈ (omega : V) → IsMeas₁ (FinSeq Z) (app μ n) ∧
    IsDim Z (app μ n) n ∧ Projects Z (app μ (succ n)) (app μ n)) : IsTower Z omega μ := by
  refine ⟨Subset.refl _, fun n hn => ⟨(h n hn).1, (h n hn).2.1, fun m hm hm' => ?_⟩⟩
  refine omega_induction (P := fun n => m ⊆ n → Projects Z (app μ n) (app μ m)) (by prove_def)
    (fun h1 => ?_) (fun n hn ih h1 => ?_) hn hm
  · obtain rfl : m = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (h1 z hz)
    exact .refl (h _ empty_mem_omega).1.ult (h _ empty_mem_omega).2.1
  · rcases mem_succ.1 (mem_succ_of_subset hm' (succ_mem_omega hn) h1) with h2 | rfl
    · exact (h n hn).2.2.trans (h _ (succ_mem_omega hn)).1.ult (h n hn).1.ult (h m hm').1.ult
        (ih (by
          rcases mem_succ.1 h2 with h3 | rfl
          · exact subset_of_mem_omega hn h3
          · exact Subset.refl _))
    · exact .refl (h _ (succ_mem_omega hn)).1.ult (h _ (succ_mem_omega hn)).2.1

/-- A tower as a coherent sequence of the library. -/
theorem IsTower.isCohSeq (h : IsTower Z omega μ) : IsCohSeq Z μ where
  ult _ hn := ⟨h.isUltOn hn, (h.isDim hn).2⟩
  coh n hn m hm A hA := by
    have hm' := mem_omega_of_mem hn hm
    exact ((h.projects hn (subset_of_mem_omega hn hm) hm').mem_iff (h.isUltOn hn) (h.isUltOn hm')
      (h.isDim hm') ((h.isUltOn hm').sub A hA)).1 hA

/-- A tower is countably complete if and only if for all sets `A_n` with `μ_n(A_n) = 1` there is
`f ∈ Z^ω` with `f ↾ n ∈ A_n` for all `n`. -/
theorem IsTower.ctblComplete_iff (h : IsTower Z omega μ) : CtblComplete μ ↔
    ∀ A, (∀ n, n ∈ (omega : V) → app A n ∈ app μ n) →
      ∃ f, IsFunc f omega Z ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app A n := by
  refine forall_congr' fun A => imp_congr_right fun hA => exists_congr fun f => ?_
  refine and_congr_left fun h1 => ⟨fun h2 => isFunc_of_rst h2 fun n hn => ?_, fun h2 => h2.isFn⟩
  exact (h.isUltOn hn).sub _ (hA n hn) _ (h1 n hn)

/-- For towers the countable completeness is the condition `CC` of the library. -/
theorem IsTower.ctblComplete_iff_cc (h : IsTower Z omega μ) : CtblComplete μ ↔ CC μ := by
  rw [h.ctblComplete_iff, h.isCohSeq.cc_iff]

/-- Countable completeness depends only on the values of the sequence. -/
theorem CtblComplete.congr (h : CtblComplete μ) (h1 : ∀ n, n ∈ (omega : V) → app μ n = app ν n) :
    CtblComplete ν := fun A hA => h A fun n hn => h1 n hn ▸ hA n hn

theorem IsTower.congr (h : IsTower Z k μ) (h1 : ∀ n, n ∈ (omega : V) → app μ n = app ν n) :
    IsTower Z k ν := ⟨h.1, fun n hn => by
  obtain ⟨h2, h3, h4⟩ := h.2 n hn
  rw [← h1 n (h.1 n hn)]
  exact ⟨h2, h3, fun m hm hm' => h1 m hm' ▸ h4 m hm hm'⟩⟩

theorem IsHomog.app_mem (h : IsHomog κ Y Z μ) (hs : s ∈ FinSeq Y) : IsMeas₁ (FinSeq Z) (app μ s) :=
  mem_meas₁.1 (h.func.app_mem hs)

theorem IsHomog.isMeas (h : IsHomog κ Y Z μ) (hs : s ∈ FinSeq Y) : IsMeas κ (FinSeq Z) (app μ s) :=
  mem_meas.1 (h.compl s hs)

/-- The measure at `s` projects to the measure at `s ↾ m`. -/
theorem IsHomog.proj_rst (h : IsHomog κ Y Z μ) (hs : s ∈ FinSeq Y) (hm : m ∈ (omega : V)) :
    Projects Z (app μ s) (app μ (rst s m)) :=
  h.proj _ _ (rst_mem_FinSeq_of_mem_omega hs hm) hs rst_subset

/-- A `κ`-complete homogeneity system is `κ'`-complete for `κ' ≤ κ`. -/
theorem IsHomog.mono {κ' : V} (h : IsHomog κ Y Z μ) (hκ : κ' ⊆ κ) : IsHomog κ' Y Z μ :=
  { h with compl := fun s hs => meas_mono hκ _ (h.compl s hs) }

theorem IsHomK.mono {κ' : V} (h : IsHomK κ Y A) (hκ : κ' ⊆ κ) : IsHomK κ' Y A :=
  let ⟨Z, μ, h1, h2⟩ := h; ⟨Z, μ, h1.mono hκ, h2⟩

/-- For `x ∈ Y^ω` the sequence `μ_x` is a tower. -/
theorem IsHomog.isTower (h : IsHomog κ Y Z μ) (hx : IsFunc x omega Y) :
    IsTower Z omega (twr μ x) := by
  refine ⟨Subset.refl _, fun n hn => ?_⟩
  have h1 := hx.rst_mem_FinSeq hn
  rw [app_twr hn]
  refine ⟨h.app_mem h1, ?_, fun m hm hm' => ?_⟩
  · have h2 := h.dim _ h1; rwa [dom_rst_branch hx hn] at h2
  · rw [app_twr hm', ← rst_rst hm]; exact h.proj_rst h1 hm'

theorem IsWHomog.app_mem (h : IsWHomog κ Y Z μ) (hs : s ∈ FinSeq Y) :
    IsMeas₁ (FinSeq Z) (app μ s) := mem_meas₁.1 (h.inj.1.app_mem hs)

theorem IsWHomog.isMeas (h : IsWHomog κ Y Z μ) (hs : s ∈ FinSeq Y) :
    IsMeas κ (FinSeq Z) (app μ s) := mem_meas.1 (h.compl s hs)

theorem IsWHomog.mono {κ' : V} (h : IsWHomog κ Y Z μ) (hκ : κ' ⊆ κ) : IsWHomog κ' Y Z μ :=
  { h with compl := fun s hs => meas_mono hκ _ (h.compl s hs) }

theorem IsWHomK.mono {κ' : V} (h : IsWHomK κ Y A) (hκ : κ' ⊆ κ) : IsWHomK κ' Y A :=
  let ⟨Z, μ, h1, h2⟩ := h; ⟨Z, μ, h1.mono hκ, h2⟩

/-- `x ∈ S_μ` in terms of sets of measure one. -/
theorem IsHomog.mem_homS_iff (h : IsHomog κ Y Z μ) (hx : IsFunc x omega Y) : x ∈ homS Y μ ↔
    ∀ A, (∀ n, n ∈ (omega : V) → app A n ∈ app μ (rst x n)) →
      ∃ f, IsFunc f omega Z ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app A n := by
  rw [mem_homS, and_iff_right hx, (h.isTower hx).ctblComplete_iff]
  exact forall_congr' fun A => imp_congr_left (forall_congr' fun n =>
    imp_congr_right fun hn => by rw [app_twr hn])

/-- A tower of measures on a countable set is countably complete: its measures are principal, at the
initial segments of one sequence. -/
theorem IsTower.ctblComplete_of_countable (h : IsTower Z omega μ) (hZ : Z ≼ᶜ omega) :
    CtblComplete μ := by
  have hF : FinSeq Z ≼ᶜ omega := FinSeq_leC_of_leC hZ isOrd_omega (Subset.refl _)
  obtain ⟨c, -, hc⟩ := exists_fn_of_unique (R := fun n a => a ∈ FinSeq Z ∧
      app μ n = prin (FinSeq Z) a) omega (fun n hn => (h.isMeas₁ hn).exists_eq_prin hF)
    fun n hn a b ha hb => by
      have h1 := singleton_mem_prin ha.1
      rw [← ha.2, hb.2] at h1
      have h2 := (mem_prin.1 h1).2
      rw [mem_upair, or_self] at h2; exact h2.symm
  have hd : ∀ n, n ∈ (omega : V) → app c n ∈ pw Z n := fun n hn => by
    have h1 := (h.isDim hn).2
    rw [(hc n hn).2] at h1; exact (mem_prin.1 h1).2
  obtain ⟨x, hx, h1⟩ := exists_branch_of_chain (c := c) (Z := Z) fun n hn => ⟨hd n hn, by
    have hs := succ_mem_omega hn
    have h2 := (h.projects hs (subset_succ n) hn).eq_mprj (h.isUltOn hs) (h.isUltOn hn) (h.isDim hn)
    rw [(hc n hn).2, (hc _ hs).2, mprj_prin (hc _ hs).1] at h2
    have h3 := singleton_mem_prin (hc n hn).1
    rw [h2] at h3
    have h4 := (mem_prin.1 h3).2
    rw [mem_upair, or_self] at h4; exact h4.symm⟩
  refine h.ctblComplete_iff.2 fun A hA => ⟨x, hx, fun n hn => ?_⟩
  have h2 := hA n hn
  rw [(hc n hn).2] at h2
  rw [h1 n hn]; exact (mem_prin.1 h2).2

end Towers

/-! ### Ranks of well-founded relations -/

section Ranks

variable {V : Type u} [L.Structure V] [IsZF V] {R S c c' x y : V}

/-- The set `R` of pairs is a transitive and well-founded relation on `S`. The rank function
`wrk R S` of the library has for such a relation the properties that the library proves for
well-orders, without the linearity. -/
def IsWfOn (R S : V) : Prop :=
  (∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ∈ S → opair x y ∈ R → opair y z ∈ R → opair x z ∈ R) ∧
    ∀ B, B ⊆ S → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → opair y x ∉ R

@[defn] protected theorem DP.isWfOn {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsWfOn (f c) (g c) := by unfold DerivedModel.IsWfOn; prove_def

namespace IsWfOn

variable (h : IsWfOn R S)

include h

/-- Induction along a well-founded relation. -/
theorem induction {P : V → Prop} (hs : ∀ x, x ∈ S → (∀ y, y ∈ S → opair y x ∈ R → P y) → P x)
    (hx : x ∈ S) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P x := by
  by_contra hcon
  have hm : ∀ z, z ∈ sep S (fun z => ¬ P z) ↔ z ∈ S ∧ ¬ P z := fun z => mem_sep hP.not
  obtain ⟨y, hy, h1⟩ := h.2 _ (fun z hz => ((hm z).1 hz).1) ⟨x, (hm x).2 ⟨hx, hcon⟩⟩
  obtain ⟨hyS, hy⟩ := (hm y).1 hy
  exact hy (hs y hyS fun z hz hzy => not_not.1 fun hPz => h1 z ((hm z).2 ⟨hz, hPz⟩) hzy)

theorem exists_isRkOn : ∃ c, IsRkOn R S c := by
  obtain ⟨c, hc⟩ := exists_collapse (S := S) (R := fun x y => opair x y ∈ R) (by prove_def) h.2
  refine ⟨lam S fun x => app c x, isFn_lam S, fun x hx => SetModel.ext fun z => ?_⟩
  rw [app_lam hx, hc x hx, mem_repl]
  refine exists_congr fun y => ?_
  rw [mem_sep, and_assoc]
  exact and_congr_right fun hy => and_congr_right fun _ => by rw [app_lam hy]

theorem isRkOn_unique (hc : IsRkOn R S c) (hc' : IsRkOn R S c') (hx : x ∈ S) :
    app c x = app c' x :=
  h.induction (P := fun x => app c x = app c' x) (fun x hx ih => SetModel.ext fun z => by
    rw [hc.mem_iff hx, hc'.mem_iff hx]
    exact exists_congr fun y =>
      and_congr_right fun hy => and_congr_right fun hyx => by rw [ih y hy hyx]) hx

theorem isOrd_of_isRkOn (hc : IsRkOn R S c) (hx : x ∈ S) : IsOrd (app c x) :=
  h.induction (P := fun x => IsOrd (app c x)) (fun x hx ih => ⟨fun y hy z hz => by
    obtain ⟨y, hyS, hyx, rfl⟩ := (hc.mem_iff hx).1 hy
    obtain ⟨z, hzS, hzy, rfl⟩ := (hc.mem_iff hyS).1 hz
    exact (hc.mem_iff hx).2 ⟨z, hzS, h.1 z hzS y hyS x hx hzy hyx, rfl⟩, fun y hy => by
    obtain ⟨y, hyS, hyx, rfl⟩ := (hc.mem_iff hx).1 hy
    exact (ih y hyS hyx).1⟩) hx

/-- The rank function sends each element to the set of the ranks of the elements before it. -/
theorem isRkOn_wrk : IsRkOn R S (wrk R S) := by
  obtain ⟨c, hc⟩ := h.exists_isRkOn
  have h1 : wrk R S = c := (isFn_lam S).ext hc.1 fun x hx => by
    change app (wrk R S) x = _
    rw [wrk, app_lam hx]
    obtain ⟨-, ⟨c', hc', h2⟩, -⟩ :=
      lst_spec (P := fun α => ∃ c, IsRkOn R S c ∧ α = app c x) (h.isOrd_of_isRkOn hc hx)
        ⟨c, hc, rfl⟩
    rw [h2]; exact h.isRkOn_unique hc' hc hx
  rwa [h1]

theorem isOrd_wrk (hx : x ∈ S) : IsOrd (app (wrk R S) x) := h.isOrd_of_isRkOn h.isRkOn_wrk hx

theorem mem_wrk_iff (hx : x ∈ S) {z : V} : z ∈ app (wrk R S) x ↔
    ∃ y, y ∈ S ∧ opair y x ∈ R ∧ z = app (wrk R S) y := h.isRkOn_wrk.mem_iff hx

theorem wrk_mem (hx : x ∈ S) (hy : y ∈ S) (hyx : opair y x ∈ R) :
    app (wrk R S) y ∈ app (wrk R S) x := (h.mem_wrk_iff hx).2 ⟨y, hy, hyx, rfl⟩

end IsWfOn

end Ranks

section RanksZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {S θ Z : V}

/-- A relation without infinite descending sequences is well-founded. -/
theorem exists_min_of_no_desc {R : V → V → Prop} (h : ¬ ∃ f, IsFunc f omega S ∧
      ∀ n, n ∈ (omega : V) → R (app f (succ n)) (app f n))
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) {B : V} (hB : B ⊆ S)
    (hne : ∃ x, x ∈ B) : ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ R y x := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨f, hf, -, h1⟩ := exists_dc (S := B) (R := fun _ x y => R y x) (hR' (.var 2) (.var 1)) hx₀
    fun _ _ x hx => hcon x hx
  exact h ⟨f, hf.isFn.isFunc fun n hn => hB _ (hf.app_mem hn), h1⟩

/-- **Ranks below `θ`.** A well-founded relation on `S`, not necessarily transitive, has a rank
function with values in an ordinal `θ` that does not inject into `S`. The function is the rank of
the Mostowski collapse; the ranks form an ordinal that is an image of `S`. -/
theorem exists_rank_lt {R : V → V → Prop} (hwf : ∀ B, B ⊆ S → (∃ x, x ∈ B) →
      ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ R y x) (hθ : IsOrd θ) (hS : ¬ θ ≼ᶜ S)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ c, IsFunc c S θ ∧ ∀ x y, x ∈ S → y ∈ S → R y x → app c y ∈ app c x := by
  obtain ⟨c, hc⟩ := exists_collapse hR hwf
  have hm : ∀ {t}, t ∈ repl S (app c) ↔ ∃ x, x ∈ S ∧ t = app c x := mem_repl
  have hT : IsTrans (repl S (app c)) := fun t ht z hz => by
    obtain ⟨x, hx, rfl⟩ := hm.1 ht
    obtain ⟨y, hy, -, rfl⟩ := (hc x hx z).1 hz
    exact hm.2 ⟨y, hy, rfl⟩
  have h1 : rk (repl S (app c)) ∈ θ := ((isOrd_rk _).mem_or_subset hθ).resolve_right fun h2 =>
    hS (leC_of_surj (F := fun x => rk (app c x)) fun α hα => by
      obtain ⟨t, ht, rfl⟩ := hT.exists_rk_eq (h2 α hα)
      obtain ⟨x, hx, rfl⟩ := hm.1 ht
      exact ⟨x, hx, rfl⟩)
  refine ⟨lam S fun x => rk (app c x), (isFn_lam S).isFunc fun x hx => ?_, fun x y hx hy hyx => ?_⟩
  · rw [app_lam hx]; exact hθ.trans (rk_mem (hm.2 ⟨x, hx, rfl⟩)) h1
  · rw [app_lam hx, app_lam hy]; exact rk_mem ((hc x hx _).2 ⟨y, hy, hyx, rfl⟩)

/-- An infinite set has as many finite sequences as elements. -/
theorem FinSeq_leC_self (hω : omega ≼ᶜ Z) : FinSeq Z ≼ᶜ Z := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card Z
  refine (FinSeq_leC_of_leC h1 hκ.1 ?_).trans h2
  exact (hκ.1.mem_or_subset isOrd_omega).resolve_left fun h3 =>
    isReg_omega.isCard.2 _ h3 (hω.trans h1)

theorem FinSeq_countable (hZ : Z ≼ᶜ omega) : FinSeq Z ≼ᶜ omega :=
  FinSeq_leC_of_leC hZ isOrd_omega (Subset.refl _)

/-- An ordinal that does not inject into an infinite set `Z` does not inject into the set of the
pairs of a natural number and a finite sequence of elements of `Z`. -/
theorem not_leC_prod_FinSeq (hZ : ¬ θ ≼ᶜ Z) (hω : omega ≼ᶜ Z) : ¬ θ ≼ᶜ prod omega (FinSeq Z) :=
  fun h => by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card Z
  have h3 : omega ⊆ κ := (hκ.1.mem_or_subset isOrd_omega).resolve_left fun h3 =>
    isReg_omega.isCard.2 _ h3 (hω.trans h1)
  exact hZ ((h.trans (prod_leC (leC_of_subset h3) (FinSeq_leC_of_leC h1 hκ.1 h3))).trans
    ((square_leC_ord hκ.1 h3).trans h2))

theorem not_leC_FinSeq (hZ : ¬ θ ≼ᶜ Z) (hω : omega ≼ᶜ Z) : ¬ θ ≼ᶜ FinSeq Z := fun h =>
  hZ (h.trans (FinSeq_leC_self hω))

end RanksZFC

/-! ### The ordinals of an ultrapower -/

section Uord

variable {V : Type u} [L.Structure V] [IsZF V] {I β γ f g i : V}

theorem isOrd_app_of_isFunc (hβ : IsOrd β) (hf : IsFunc f I β) (hi : i ∈ I) : IsOrd (app f i) :=
  hβ.mem (hf.app_mem hi)

theorem isFunc_mono (hf : IsFunc f I β) (h : β ⊆ γ) : IsFunc f I γ :=
  hf.isFn.isFunc fun _ hi => h _ (hf.app_mem hi)

theorem isFunc_lam {F : V → V} (h : ∀ i, i ∈ I → F i ∈ β)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsFunc (lam I F) I β :=
  (isFn_lam I hF).isFunc fun i hi => by rw [app_lam hi hF]; exact h i hi

theorem isOrd_union (hβ : IsOrd β) (hγ : IsOrd γ) : IsOrd (β ∪ γ) := by
  refine isOrd_sUnion fun α hα => ?_
  rcases mem_upair.1 hα with rfl | rfl <;> assumption

/-- A function whose values are ordinals is a function to an ordinal. -/
theorem exists_ord_bound (hf : IsFn f I) (h : ∀ i, i ∈ I → IsOrd (app f i)) :
    ∃ β, IsOrd β ∧ IsFunc f I β := by
  refine ⟨rk (repl I (app f)), isOrd_rk _, hf.isFunc fun i hi => ?_⟩
  have h1 := rk_mem (mem_repl_of_mem (F := app f) hi)
  rwa [rk_ord (h i hi)] at h1

end Uord

section UordZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {κ I μ α β γ δ f g a : V}

/-- **The ultrapower by a countably additive measure is well-founded.** The relation `f(i) ∈ g(i)`
almost everywhere, on the functions from `I` to an ordinal, is transitive and well-founded. By
dependent choice a set without a minimal element gives a sequence `⟨f_n⟩`, and by countable
additivity some `i` has `f_{n+1}(i) ∈ f_n(i)` for all `n`. -/
theorem IsMeas₁.isWfOn (h : IsMeas₁ I μ) (hβ : IsOrd β) : IsWfOn (ltU I μ β) (funcs I β) := by
  refine ⟨fun f hf g hg k hk h1 h2 => ?_, fun B hB hne => ?_⟩
  · rw [opair_mem_ltU] at h1 h2 ⊢
    refine ⟨⟨h1.1.1, h2.1.2⟩, ae_mono h.ult (ae_and h.ult h1.2 h2.2) fun i hi h3 => ?_⟩
    exact (isOrd_app_of_isFunc hβ (mem_funcs.1 hk) hi).trans h3.1 h3.2
  · refine exists_min_of_no_desc (R := fun f g => opair f g ∈ ltU I μ β) ?_ (by prove_def) hB hne
    rintro ⟨F, -, hF⟩
    obtain ⟨i, -, hi⟩ := ae_exists h.ult (h.ae_ball (LeC.refl _)
      (P := fun n i => app (app F (succ n)) i ∈ app (app F n) i) fun n hn =>
        (opair_mem_ltU.1 (hF n hn)).2)
    exact not_descending_from (F := fun n => app (app F n) i) (by prove_def) empty_mem_omega
      fun n hn _ => hi n hn

theorem isOrd_uord (h : IsMeas₁ I μ) (hβ : IsOrd β) (hf : IsFunc f I β) : IsOrd (uord I μ β f) :=
  (h.isWfOn hβ).isOrd_wrk (mem_funcs.2 hf)

/-- The elements of `[f]_μ` are the ordinals `[g]_μ` for the functions `g` that are below `f` almost
everywhere. -/
theorem mem_uord (h : IsMeas₁ I μ) (hβ : IsOrd β) (hf : IsFunc f I β) : α ∈ uord I μ β f ↔
    ∃ g, IsFunc g I β ∧ sep I (fun i => app g i ∈ app f i) ∈ μ ∧ α = uord I μ β g := by
  rw [uord, (h.isWfOn hβ).mem_wrk_iff (mem_funcs.2 hf)]
  refine exists_congr fun g => ?_
  rw [mem_funcs, opair_mem_ltU]
  exact and_congr_right fun hg => and_congr_left fun _ => and_iff_right ⟨hg, hf⟩

/-- Two functions to ordinals are comparable almost everywhere. -/
theorem ae_trichotomy (h : IsUltOn I μ) (hβ : IsOrd β) (hγ : IsOrd γ) (hf : IsFunc f I β)
    (hg : IsFunc g I γ) : sep I (fun i => app f i ∈ app g i) ∈ μ ∨
      sep I (fun i => app f i = app g i) ∈ μ ∨ sep I (fun i => app g i ∈ app f i) ∈ μ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨i, hi, h4, h5, h6⟩ := ae_exists h (ae_and h ((ae_not_iff h).2 h1)
    (ae_and h ((ae_not_iff h).2 h2) ((ae_not_iff h).2 h3)))
  rcases (isOrd_app_of_isFunc hβ hf hi).trichotomy (isOrd_app_of_isFunc hγ hg hi) with h7 | h7 | h7
  exacts [h4 h7, h5 h7, h6 h7]

private theorem uord_congr₀ (h : IsMeas₁ I μ) (hβ : IsOrd β) (hf : IsFunc f I β)
    (hg : IsFunc g I β) (h1 : sep I (fun i => app f i = app g i) ∈ μ) :
    uord I μ β f = uord I μ β g := SetModel.ext fun α => by
  rw [mem_uord h hβ hf, mem_uord h hβ hg]
  refine exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ => ⟨fun h2 => ?_,
    fun h2 => ?_⟩ <;>
    refine ae_mono h.ult (ae_and h.ult h1 h2) fun i _ h3 => ?_
  · rw [← h3.1]; exact h3.2
  · rw [h3.1]; exact h3.2

private theorem uord_mem₀ (h : IsMeas₁ I μ) (hβ : IsOrd β) (hf : IsFunc f I β)
    (hg : IsFunc g I β) :
    uord I μ β f ∈ uord I μ β g ↔ sep I (fun i => app f i ∈ app g i) ∈ μ := by
  have h0 : ∀ {f g}, IsFunc f I β → IsFunc g I β → sep I (fun i => app f i ∈ app g i) ∈ μ →
      uord I μ β f ∈ uord I μ β g := fun hf hg h1 => (mem_uord h hβ hg).2 ⟨_, hf, h1, rfl⟩
  refine ⟨fun h1 => ?_, h0 hf hg⟩
  rcases ae_trichotomy h.ult hβ hβ hf hg with h2 | h2 | h2
  · exact h2
  · exact (mem_irrefl _ (uord_congr₀ h hβ hf hg h2 ▸ h1)).elim
  · exact (mem_asymm h1 (h0 hg hf h2)).elim

private theorem isFunc_of_below (hβ : IsOrd β) (hf : IsFunc f I β) (hg : IsFn g I)
    (hO : ∀ i, i ∈ I → IsOrd (app g i)) (h : ∀ i, i ∈ I → app g i ⊆ app f i) : IsFunc g I β :=
  hg.isFunc fun i hi => (hO i hi).mem_of_subset_of_mem hβ (h i hi) (hf.app_mem hi)

/-- The ordinals below `[f]_μ` are the `[g]_μ` for functions `g ≤ f` that are below `f` almost
everywhere. -/
theorem exists_of_mem_uord (h : IsMeas₁ I μ) (hβ : IsOrd β) (hf : IsFunc f I β)
    (hα : α ∈ uord I μ β f) : ∃ g, IsFunc g I β ∧ (∀ i, i ∈ I → app g i ⊆ app f i) ∧
      sep I (fun i => app g i ∈ app f i) ∈ μ ∧ α = uord I μ β g := by
  obtain ⟨g, hg, h1, rfl⟩ := (mem_uord h hβ hf).1 hα
  classical
  have h2 : ∀ {i}, i ∈ I → app (lam I fun i => if app g i ∈ app f i then app g i else app f i) i =
    if app g i ∈ app f i then app g i else app f i := fun hi => app_lam hi
  have hg' : IsFunc (lam I fun i => if app g i ∈ app f i then app g i else app f i) I β :=
    isFunc_lam fun i hi => by split_ifs <;> [exact hg.app_mem hi; exact hf.app_mem hi]
  refine ⟨_, hg', fun i hi => ?_, ae_mono h.ult h1 fun i hi h3 => by rwa [h2 hi, ite_eq_left h3],
    uord_congr₀ h hβ hg hg' (ae_mono h.ult h1 fun i hi h3 => by rw [h2 hi, ite_eq_left h3])⟩
  rw [h2 hi]; split_ifs with h3
  · exact (isOrd_app_of_isFunc hβ hf hi).1 _ h3
  · exact Subset.refl _

/-- **Independence of the bound**: `[f]_μ` is the same ordinal for all ordinals `β` that contain the
values of `f`. -/
theorem uord_bound (h : IsMeas₁ I μ) (hβ : IsOrd β) (hγ : IsOrd γ) (hf : IsFunc f I β)
    (hf' : IsFunc f I γ) : uord I μ β f = uord I μ γ f := by
  have key : ∀ α f, IsFunc f I β → IsFunc f I γ → uord I μ β f = α → uord I μ γ f = α := fun α => by
    refine mem_induction (P := fun α => ∀ f, IsFunc f I β → IsFunc f I γ → uord I μ β f = α →
      uord I μ γ f = α) (by prove_def) (fun α ih f hf hf' e => ?_) α
    subst e
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨g, hg, h1, h2, rfl⟩ := exists_of_mem_uord h hγ hf' hz
      have hg' := isFunc_of_below hβ hf hg.isFn (fun i hi => isOrd_app_of_isFunc hγ hg hi) h1
      have h3 := (uord_mem₀ h hβ hg' hf).2 h2
      rw [ih _ h3 g hg' hg rfl]; exact h3
    · obtain ⟨g, hg, h1, h2, rfl⟩ := exists_of_mem_uord h hβ hf hz
      have hg' := isFunc_of_below hγ hf' hg.isFn (fun i hi => isOrd_app_of_isFunc hβ hg hi) h1
      rw [← ih _ hz g hg hg' rfl]; exact (uord_mem₀ h hγ hg' hf').2 h2
  exact (key _ f hf hf' rfl).symm

/-- `[f]_μ ∈ [g]_μ` if and only if `f(i) ∈ g(i)` for almost all `i`. The bounds of the two functions
may be different. -/
theorem uord_mem_iff (h : IsMeas₁ I μ) (hβ : IsOrd β) (hγ : IsOrd γ) (hf : IsFunc f I β)
    (hg : IsFunc g I γ) : uord I μ β f ∈ uord I μ γ g ↔ sep I (fun i => app f i ∈ app g i) ∈ μ := by
  have hO := isOrd_union hβ hγ
  have h1 := isFunc_mono hf (γ := β ∪ γ) fun z hz => mem_union.2 (.inl hz)
  have h2 := isFunc_mono hg (γ := β ∪ γ) fun z hz => mem_union.2 (.inr hz)
  rw [uord_bound h hβ hO hf h1, uord_bound h hγ hO hg h2, uord_mem₀ h hO h1 h2]

/-- `[f]_μ = [g]_μ` if and only if `f(i) = g(i)` for almost all `i`. -/
theorem uord_eq_iff (h : IsMeas₁ I μ) (hβ : IsOrd β) (hγ : IsOrd γ) (hf : IsFunc f I β)
    (hg : IsFunc g I γ) : uord I μ β f = uord I μ γ g ↔ sep I (fun i => app f i = app g i) ∈ μ := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rcases ae_trichotomy h.ult hβ hγ hf hg with h2 | h2 | h2
    · exact (mem_irrefl _ (h1 ▸ (uord_mem_iff h hβ hγ hf hg).2 h2)).elim
    · exact h2
    · exact (mem_irrefl _ (h1 ▸ (uord_mem_iff h hγ hβ hg hf).2 h2)).elim
  · have hO := isOrd_union hβ hγ
    have h2 := isFunc_mono hf (γ := β ∪ γ) fun z hz => mem_union.2 (.inl hz)
    have h3 := isFunc_mono hg (γ := β ∪ γ) fun z hz => mem_union.2 (.inr hz)
    rw [uord_bound h hβ hO hf h2, uord_bound h hγ hO hg h3, uord_congr₀ h hO h2 h3 h1]

/-- `[f]_μ ≤ [g]_μ` if and only if `f(i) ≤ g(i)` for almost all `i`. -/
theorem uord_subset_iff (h : IsMeas₁ I μ) (hβ : IsOrd β) (hγ : IsOrd γ) (hf : IsFunc f I β)
    (hg : IsFunc g I γ) : uord I μ β f ⊆ uord I μ γ g ↔ sep I (fun i => app f i ⊆ app g i) ∈ μ := by
  rw [← (isOrd_uord h hγ hg).not_mem_iff (isOrd_uord h hβ hf), uord_mem_iff h hγ hβ hg hf,
    ← ae_not_iff h.ult]
  exact ae_congr fun i hi =>
    (isOrd_app_of_isFunc hγ hg hi).not_mem_iff (isOrd_app_of_isFunc hβ hf hi)

/-- **Monotonicity.** A function below `g` everywhere represents an ordinal that is at most
`[g]_μ`. -/
theorem uord_mono (h : IsMeas₁ I μ) (hβ : IsOrd β) (hγ : IsOrd γ) (hf : IsFunc f I β)
    (hg : IsFunc g I γ) (h1 : ∀ i, i ∈ I → app f i ⊆ app g i) : uord I μ β f ⊆ uord I μ γ g :=
  (uord_subset_iff h hβ hγ hf hg).2 (ae_of_forall h.ult h1)

theorem isFunc_const (h : α ∈ β) : IsFunc (lam I fun _ => α) I β := isFunc_lam fun _ _ => h

/-- The canonical embedding `α ↦ [c_α]_μ` of the ordinals is strictly increasing. -/
theorem uord_const_mem_iff (h : IsMeas₁ I μ) (hβ : IsOrd β) (hγ : IsOrd γ) (hα : α ∈ β)
    (hδ : δ ∈ γ) : uord I μ β (lam I fun _ => α) ∈ uord I μ γ (lam I fun _ => δ) ↔ α ∈ δ := by
  rw [uord_mem_iff h hβ hγ (isFunc_const hα) (isFunc_const hδ), ← ae_const_iff h.ult (α ∈ δ)]
  exact ae_congr fun j hj => by rw [app_lam hj, app_lam hj]

/-- `[f]_μ` is at least `α` if `f(i) ≥ α` for almost all `i`. In particular `α ≤ [c_α]_μ`. -/
theorem subset_uord (h : IsMeas₁ I μ) (hβ : IsOrd β) (hf : IsFunc f I β) (hα : IsOrd α)
    (h1 : sep I (fun i => α ⊆ app f i) ∈ μ) : α ⊆ uord I μ β f := by
  refine IsOrd.induction (P := fun α => ∀ f, IsFunc f I β → sep I (fun i => α ⊆ app f i) ∈ μ →
    α ⊆ uord I μ β f) (fun α _ ih f hf h1 ξ hξ => ?_) hα (by prove_def) f hf h1
  obtain ⟨i₀, hi₀, h2⟩ := ae_exists h.ult h1
  have h3 := isFunc_const (I := I) (hβ.trans (h2 ξ hξ) (hf.app_mem hi₀))
  have h4 := ih ξ hξ _ h3 (ae_of_forall h.ult fun i hi => by rw [app_lam hi]; exact Subset.refl _)
  have hO := isOrd_uord h hβ h3
  refine IsOrd.mem_of_subset_of_mem (hα := ?_) (hγ := isOrd_uord h hβ hf) h4
    ((uord_mem_iff h hβ hβ h3 hf).2 (ae_mono h.ult h1 fun i hi h5 => by
      rw [app_lam hi]; exact h5 ξ hξ))
  exact hβ.mem (hβ.trans (h2 ξ hξ) (hf.app_mem hi₀))

theorem subset_uord_const (h : IsMeas₁ I μ) (hβ : IsOrd β) (hα : α ∈ β) :
    α ⊆ uord I μ β (lam I fun _ => α) :=
  subset_uord h hβ (isFunc_const hα) (hβ.mem hα) (ae_of_forall h.ult fun i hi => by
    rw [app_lam hi]; exact Subset.refl _)

/-- A `κ`-additive measure does not move the ordinals below `κ`: `[c_α]_μ = α` for `α < κ`. -/
theorem uord_const_eq (h : IsMeas₁ I μ) (hκμ : IsMeas κ I μ) (hκ : IsOrd κ) (hακ : α ∈ κ)
    (hβ : IsOrd β) (hα : α ∈ β) : uord I μ β (lam I fun _ => α) = α := by
  refine IsOrd.induction (P := fun α => α ∈ κ → α ∈ β → uord I μ β (lam I fun _ => α) = α)
    (fun α _ ih hακ hα => ?_) (hκ.mem hακ) (by prove_def) hακ hα
  refine Subset.antisymm (fun z hz => ?_) (subset_uord_const h hβ hα)
  obtain ⟨g, hg, h1, rfl⟩ := (mem_uord h hβ (isFunc_const hα)).1 hz
  obtain ⟨ξ, hξ, h2⟩ := hκμ.ae_bex hκ ⟨α, hακ, LeC.refl α⟩ (P := fun ξ i => app g i = ξ)
    (ae_mono h.ult h1 fun i hi h2 => ⟨_, by rwa [app_lam hi] at h2, rfl⟩)
  have hξβ := hβ.trans hξ hα
  rw [(uord_eq_iff h hβ hβ hg (isFunc_const hξβ)).2 (ae_mono h.ult h2 fun i hi h3 => by
    rw [app_lam hi, h3]), ih ξ hξ (hκ.trans hξ hακ) hξβ]
  exact hξ

/-- Modulo the principal measure at `a` the function `f` represents `f(a)`. -/
theorem uord_prin (ha : a ∈ I) (hβ : IsOrd β) (hf : IsFunc f I β) :
    uord I (prin I a) β f = app f a := by
  have h := isMeas₁_prin ha
  have h1 := hf.app_mem ha
  rw [(uord_eq_iff h hβ hβ hf (isFunc_const h1)).2]
  · exact uord_const_eq h (isMeas_prin ha (succ (app f a))) (hβ.mem h1).succ
      (mem_succ.2 (.inr rfl)) hβ h1
  · exact mem_prin.2 ⟨fun _ hi => ((mem_sep).1 hi).1, (mem_sep).2 ⟨ha, by rw [app_lam ha]⟩⟩

/-- The functions from `I` to an ordinal are prewellordered modulo a countably additive measure,
in the sense of the library. -/
theorem IsMeas₁.isUlp (h : IsMeas₁ I μ) (hβ : IsOrd β) : IsUlp I β μ := by
  have hw := h.isWfOn hβ
  have hf : IsFn (wrk (ltU I μ β) (funcs I β)) (funcs I β) := hw.isRkOn_wrk.1
  have hm : ∀ {α}, α ∈ ran (wrk (ltU I μ β) (funcs I β)) ↔
      ∃ f, f ∈ funcs I β ∧ app (wrk (ltU I μ β) (funcs I β)) f = α := fun {α} => by
    rw [mem_ran]
    constructor
    · rintro ⟨f, h1⟩
      have h2 := (opair_mem_prod.1 (hf.1 _ h1)).1
      exact ⟨f, h2, ((hf.opair_mem_iff h2).1 h1).symm⟩
    · rintro ⟨f, h1, rfl⟩; exact ⟨f, hf.opair_app_mem h1⟩
  refine ⟨h.ult, hβ, _, _, ⟨⟨fun α hα z hz => ?_, fun α hα => ?_⟩, hf, fun α => hm.1⟩,
    fun f g h1 h2 => (uord_subset_iff h hβ hβ (mem_funcs.1 h1) (mem_funcs.1 h2)).symm⟩
  · obtain ⟨f, h1, rfl⟩ := hm.1 hα
    obtain ⟨g, h2, -, rfl⟩ := (hw.mem_wrk_iff h1).1 hz
    exact hm.2 ⟨g, h2, rfl⟩
  · obtain ⟨f, h1, rfl⟩ := hm.1 hα
    exact (hw.isOrd_wrk h1).1

/-- The ordinal `[f]_μ` is the ordinal `ur` of the library. -/
theorem uord_eq_ur (h : IsMeas₁ I μ) (hβ : IsOrd β) (hf : IsFunc f I β) :
    uord I μ β f = ur I β μ f := by
  have hU := h.isUlp hβ
  have key : ∀ α f, f ∈ funcs I β → uord I μ β f = α → ur I β μ f = α := fun α => by
    refine mem_induction (P := fun α => ∀ f, f ∈ funcs I β → uord I μ β f = α → ur I β μ f = α)
      (by prove_def) (fun α ih f hf e => ?_) α
    subst e
    have hf' := mem_funcs.1 hf
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := hU.mem_jO.1 (hU.isOrd_jO.trans hz (hU.ur_mem_jO hf))
      have h1 := (uord_mem_iff h hβ hβ (mem_funcs.1 hg) hf').2 ((hU.ur_mem_iff hg hf).1 hz)
      rw [ih _ h1 g hg rfl]; exact h1
    · obtain ⟨g, hg, h1, rfl⟩ := (mem_uord h hβ hf').1 hz
      rw [← ih _ hz g (mem_funcs.2 hg) rfl]; exact (hU.ur_mem_iff (mem_funcs.2 hg) hf).2 h1
  exact (key _ f (mem_funcs.2 hf) rfl).symm

end UordZFC

/-! ### The embeddings between the ultrapowers -/

section PiMaps

variable {V : Type u} [L.Structure V] [IsZF V] {Z f m β : V}

/-- The function `u ↦ f(u ↾ m)` on `Z^{<ω}` has the same bound as `f`. -/
theorem isFunc_restr (hf : IsFunc f (FinSeq Z) β) (hm : m ∈ (omega : V)) :
    IsFunc (lam (FinSeq Z) fun u => app f (rst u m)) (FinSeq Z) β :=
  isFunc_lam fun _ hu => hf.app_mem (rst_mem_FinSeq_of_mem_omega hu hm)

/-- The sequence `a = ⟨α_n : n < ω⟩` of ordinals descends along the tower `μ`: `α_{n+1}` is below
the image of `α_n` under the embedding from the ultrapower by `μ_n` to the one by `μ_{n+1}`. -/
def IsDescT (Z μ a : V) : Prop := IsFn a omega ∧ ∀ n, n ∈ (omega : V) →
  ∃ α, app a (succ n) ∈ α ∧ PiMap Z (app μ n) (app μ (succ n)) (app a n) α

@[defn] protected theorem DP.isDescT {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsDescT (f c) (g c) (h c) := by
  unfold DerivedModel.IsDescT; prove_def

@[defnu] protected theorem UP.isDescT {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => IsDescT (f A c) (g A c) (h A c) := by
  unfold DerivedModel.IsDescT; prove_up

end PiMaps

section PiMapsZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {Z μ ν ρ m n k f g α α' β β' γ δ θ a : V}

/-- The value of `π_{ν,μ}` at `[f]_ν` is `[f*]_μ`, `f*(u) = f(u ↾ m)`. -/
theorem piMap_uord (hm : IsDim Z ν m) (hβ : IsOrd β) (hf : IsFunc f (FinSeq Z) β) :
    PiMap Z ν μ (uord (FinSeq Z) ν β f)
      (uord (FinSeq Z) μ β (lam (FinSeq Z) fun u => app f (rst u m))) :=
  ⟨m, β, f, hm, hβ, hf, rfl, rfl⟩

theorem PiMap.isOrd_left (hν : IsMeas₁ (FinSeq Z) ν) (h : PiMap Z ν μ α α') : IsOrd α := by
  obtain ⟨m, β, f, -, hβ, hf, rfl, -⟩ := h; exact isOrd_uord hν hβ hf

theorem PiMap.isOrd_right (hμ : IsMeas₁ (FinSeq Z) μ) (h : PiMap Z ν μ α α') : IsOrd α' := by
  obtain ⟨m, β, f, hm, hβ, hf, -, rfl⟩ := h; exact isOrd_uord hμ hβ (isFunc_restr hf hm.1)

section Projections

variable (hμ : IsMeas₁ (FinSeq Z) μ) (hν : IsMeas₁ (FinSeq Z) ν) (hp : Projects Z μ ν)

include hμ hν hp

/-- `π_{ν,μ}` is strictly increasing. -/
theorem PiMap.mem_iff (h : PiMap Z ν μ α α') (h' : PiMap Z ν μ β β') : α' ∈ β' ↔ α ∈ β := by
  obtain ⟨m, γ, f, hm, hγ, hf, rfl, rfl⟩ := h
  obtain ⟨m', δ, g, hm', hδ, hg, rfl, rfl⟩ := h'
  obtain rfl := hm.unique hν.ult hm'
  rw [uord_mem_iff hν hγ hδ hf hg, hp.ae_iff hμ.ult hν.ult hm,
    uord_mem_iff hμ hγ hδ (isFunc_restr hf hm.1) (isFunc_restr hg hm.1)]
  exact ae_congr fun u hu => by rw [app_lam hu, app_lam hu]

/-- `π_{ν,μ}` is well defined and injective. -/
theorem PiMap.eq_iff (h : PiMap Z ν μ α α') (h' : PiMap Z ν μ β β') : α' = β' ↔ α = β := by
  obtain ⟨m, γ, f, hm, hγ, hf, rfl, rfl⟩ := h
  obtain ⟨m', δ, g, hm', hδ, hg, rfl, rfl⟩ := h'
  obtain rfl := hm.unique hν.ult hm'
  rw [uord_eq_iff hν hγ hδ hf hg, hp.ae_iff hμ.ult hν.ult hm,
    uord_eq_iff hμ hγ hδ (isFunc_restr hf hm.1) (isFunc_restr hg hm.1)]
  exact ae_congr fun u hu => by rw [app_lam hu, app_lam hu]

theorem PiMap.subset_iff (h : PiMap Z ν μ α α') (h' : PiMap Z ν μ β β') : α' ⊆ β' ↔ α ⊆ β := by
  rw [← (h'.isOrd_right hμ).not_mem_iff (h.isOrd_right hμ),
    ← (h'.isOrd_left hν).not_mem_iff (h.isOrd_left hν), h'.mem_iff hμ hν hp h]

/-- The value of `π_{ν,μ}` at an ordinal that is given by a function. -/
theorem PiMap.eq_uord (hm : IsDim Z ν m) (hβ : IsOrd β) (hf : IsFunc f (FinSeq Z) β)
    (h : PiMap Z ν μ (uord (FinSeq Z) ν β f) α') :
    α' = uord (FinSeq Z) μ β (lam (FinSeq Z) fun u => app f (rst u m)) :=
  (h.eq_iff hμ hν hp (piMap_uord hm hβ hf)).2 rfl

/-- `[g]_μ < π_{ν,μ}([f]_ν)` if and only if `g(u) ∈ f(u ↾ m)` for almost all `u`. -/
theorem uord_mem_piMap_iff (hm : IsDim Z ν m) (hβ : IsOrd β) (hγ : IsOrd γ)
    (hf : IsFunc f (FinSeq Z) β) (hg : IsFunc g (FinSeq Z) γ) :
    (∃ α, uord (FinSeq Z) μ γ g ∈ α ∧ PiMap Z ν μ (uord (FinSeq Z) ν β f) α) ↔
      sep (FinSeq Z) (fun u => app g u ∈ app f (rst u m)) ∈ μ := by
  have h1 : uord (FinSeq Z) μ γ g ∈ uord (FinSeq Z) μ β (lam (FinSeq Z) fun u => app f (rst u m)) ↔
      sep (FinSeq Z) (fun u => app g u ∈ app f (rst u m)) ∈ μ := by
    rw [uord_mem_iff hμ hγ hβ hg (isFunc_restr hf hm.1)]
    exact ae_congr fun u hu => by rw [app_lam hu]
  rw [← h1]
  exact ⟨fun ⟨α, h2, h3⟩ => h3.eq_uord hμ hν hp hm hβ hf ▸ h2,
    fun h2 => ⟨_, h2, piMap_uord hm hβ hf⟩⟩

/-- `π_{ν,μ}` does not decrease ordinals. -/
theorem PiMap.subset (h : PiMap Z ν μ α α') : α ⊆ α' := by
  have key : ∀ α α', PiMap Z ν μ α α' → α ⊆ α' := fun α => by
    refine mem_induction (P := fun α => ∀ α', PiMap Z ν μ α α' → α ⊆ α') (by prove_def)
      (fun α ih α' h ξ hξ => ?_) α
    obtain ⟨m, γ, f, hm, hγ, hf, rfl, -⟩ := id h
    obtain ⟨g, hg, -, rfl⟩ := (mem_uord hν hγ hf).1 hξ
    have h2 := piMap_uord (μ := μ) hm hγ hg
    exact IsOrd.mem_of_subset_of_mem (hα := isOrd_uord hν hγ hg) (hγ := h.isOrd_right hμ)
      (ih _ hξ _ h2) ((h2.mem_iff hμ hν hp h).2 hξ)
  exact key α α' h

end Projections

/-- `π_{ν,μ}` is defined on all ordinals below an ordinal of its domain. -/
theorem PiMap.exists_of_mem (hν : IsMeas₁ (FinSeq Z) ν) (h : PiMap Z ν μ α α') (hβ : β ∈ α) :
    ∃ β', PiMap Z ν μ β β' := by
  obtain ⟨m, γ, f, hm, hγ, hf, rfl, -⟩ := h
  obtain ⟨g, hg, -, rfl⟩ := (mem_uord hν hγ hf).1 hβ
  exact ⟨_, piMap_uord hm hγ hg⟩

/-- `π_{μ,μ}` is the identity. -/
theorem piMap_self (hμ : IsMeas₁ (FinSeq Z) μ) (hn : IsDim Z μ n) (hβ : IsOrd β)
    (hf : IsFunc f (FinSeq Z) β) : PiMap Z μ μ (uord (FinSeq Z) μ β f) (uord (FinSeq Z) μ β f) := by
  refine ⟨n, β, f, hn, hβ, hf, rfl, (uord_eq_iff hμ hβ hβ hf (isFunc_restr hf hn.1)).2 ?_⟩
  refine ae_mono hμ.ult hn.2 fun u hu h1 => ?_
  rw [app_lam hu, rst_mem_pw_self (mem_pw.2 ⟨hu, h1⟩)]

/-- **The maps `π` commute**: `π_{ν,μ} ∘ π_{ρ,ν} = π_{ρ,μ}`. -/
theorem PiMap.trans (hμ : IsMeas₁ (FinSeq Z) μ) (hν : IsMeas₁ (FinSeq Z) ν)
    (hρ : IsMeas₁ (FinSeq Z) ρ) (h1 : Projects Z μ ν) (h2 : Projects Z ν ρ)
    (h : PiMap Z ρ ν α β) (h' : PiMap Z ν μ β γ) : PiMap Z ρ μ α γ := by
  obtain ⟨k, δ, f, hk, hδ, hf, rfl, rfl⟩ := h
  obtain ⟨m, -, -, -, hm, -⟩ := id h1
  have hkm := h2.dim_subset hν.ult hρ.ult hm hk
  have hf' := isFunc_restr hf hk.1
  rw [h'.eq_uord hμ hν h1 hm hδ hf']
  refine ⟨k, δ, f, hk, hδ, hf, rfl,
    (uord_eq_iff hμ hδ hδ (isFunc_restr hf' hm.1) (isFunc_restr hf hk.1)).2 ?_⟩
  exact ae_of_forall hμ.ult fun u hu => by
    rw [app_lam hu, app_lam hu, app_lam (rst_mem_FinSeq_of_mem_omega hu hm.1), rst_rst hkm]

/-- `π_{ν,μ}` sends the class of a constant function to the class of the same constant function. -/
theorem piMap_const (hm : IsDim Z ν m) (hβ : IsOrd β) (hα : α ∈ β) :
    PiMap Z ν μ (uord (FinSeq Z) ν β (lam (FinSeq Z) fun _ => α))
      (uord (FinSeq Z) μ β (lam (FinSeq Z) fun _ => α)) := by
  have h1 := piMap_uord (μ := μ) hm hβ (isFunc_const (I := FinSeq Z) hα)
  have h2 : (lam (FinSeq Z) fun u => app (lam (FinSeq Z) fun _ => α) (rst u m)) =
      lam (FinSeq Z) fun _ => α :=
    lam_congr fun u hu => app_lam (rst_mem_FinSeq_of_mem_omega hu hm.1)
  rwa [h2] at h1

/-- The image of an ordinal below `[c_θ]_ν` is below `[c_θ]_μ`. -/
theorem PiMap.mem_uord_const (hμ : IsMeas₁ (FinSeq Z) μ) (hν : IsMeas₁ (FinSeq Z) ν)
    (hp : Projects Z μ ν) (hθ : IsOrd θ) (h : PiMap Z ν μ α α')
    (hα : α ∈ uord (FinSeq Z) ν (succ θ) (lam (FinSeq Z) fun _ => θ)) :
    α' ∈ uord (FinSeq Z) μ (succ θ) (lam (FinSeq Z) fun _ => θ) := by
  obtain ⟨m, -, -, -, hm, -⟩ := id hp
  exact (h.mem_iff hμ hν hp (piMap_const hm hθ.succ (mem_succ.2 (.inr rfl)))).2 hα

/-- The ordinals of the Martin-Solovay tree form an ordinal. -/
theorem isOrd_msB {Y : V} (hθ : IsOrd θ) (hμ : ∀ s, s ∈ FinSeq Y → IsMeas₁ (FinSeq Z) (app μ s)) :
    IsOrd (msB Y Z μ θ) := by
  refine isOrd_union hθ (isOrd_sUnion fun α hα => ?_)
  obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hα
  exact isOrd_uord (hμ s hs) hθ.succ (isFunc_const (mem_succ.2 (.inr rfl)))

/-! ### Descending sequences along a tower -/

/-- **A countably complete tower has no descending sequence of ordinals**: the direction from left
to right of (`text:complete-iff-wf`), for ordinals in place of the ultrapower. If `f_n` represents
`α_n`, there is by countable completeness `t ∈ Z^ω` with `f_{n+1}(t ↾ (n+1)) ∈ f_n(t ↾ n)` for all
`n`. -/
theorem IsTower.not_isDescT (h : IsTower Z omega μ) (hc : CtblComplete μ) : ¬ IsDescT Z μ a := by
  rintro ⟨-, ha⟩
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun n p => IsOrd (pfst p) ∧
      IsFunc (psnd p) (FinSeq Z) (pfst p) ∧ app a n = uord (FinSeq Z) (app μ n) (pfst p) (psnd p))
    omega fun n hn => by
      obtain ⟨α, -, m, β, f, -, hβ, hf, h1, -⟩ := ha n hn
      exact ⟨opair β f, by simp only [pfst_opair, psnd_opair]; exact ⟨hβ, hf, h1⟩⟩
  have hB : ∀ n, n ∈ (omega : V) → app (lam omega fun n => sep (FinSeq Z) fun u =>
      ∀ k, n = succ k → app (psnd (app F n)) u ∈ app (psnd (app F k)) (rst u k)) n =
      sep (FinSeq Z) fun u => ∀ k, n = succ k →
        app (psnd (app F n)) u ∈ app (psnd (app F k)) (rst u k) := fun n hn => app_lam hn
  obtain ⟨t, -, ht⟩ := h.ctblComplete_iff.1 hc _ fun n hn => by
    rw [hB n hn]
    rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
    · exact ae_of_forall (h.isUltOn hn) fun u _ k hk => (succ_ne_empty k hk.symm).elim
    · obtain ⟨h1, h2, h3⟩ := hF k hk
      obtain ⟨h4, h5, h6⟩ := hF _ hn
      have h7 := ha k hk
      rw [h3, h6, uord_mem_piMap_iff (h.isMeas₁ hn) (h.isMeas₁ hk)
        (h.projects hn (subset_succ k) hk) (h.isDim hk) h1 h4 h2 h5] at h7
      exact ae_mono (h.isUltOn hn) h7 fun u _ h8 k' hk' => by rwa [← succ_inj hk']
  refine not_descending_from (F := fun n => app (psnd (app F n)) (rst t n)) (by prove_def)
    empty_mem_omega fun n hn _ => ?_
  have h1 := ht _ (succ_mem_omega hn)
  rw [hB _ (succ_mem_omega hn)] at h1
  have h2 := ((mem_sep).1 h1).2 n rfl
  rwa [rst_rst (subset_succ n)] at h2

/-- **A tower that is not countably complete has a descending sequence of functions with values
below `θ`**, for every ordinal `θ` that does not inject into `Z`: one function `f`, the rank
in the tree of the finite sequences whose initial segments are in sets `A_n` that witness the
incompleteness. The set `Z` is uncountable, since towers on a countable set are countably
complete, so that this tree is no larger than `Z`. -/
theorem IsTower.exists_desc_fn (h : IsTower Z omega μ) (hc : ¬ CtblComplete μ) (hθ : IsOrd θ)
    (hZ : ¬ θ ≼ᶜ Z) : ∃ f, IsFunc f (FinSeq Z) θ ∧ ∀ n, n ∈ (omega : V) →
      sep (FinSeq Z) (fun u => app f u ∈ app f (rst u n)) ∈ app μ (succ n) := by
  have hωZ : omega ≼ᶜ Z := (leC_total omega Z).resolve_right fun h1 =>
    hc (h.ctblComplete_of_countable h1)
  have h0 : (∅ : V) ∈ θ := (isOrd_empty.mem_or_subset hθ).resolve_right fun h1 =>
    hZ (leC_of_subset fun z hz => (notMem_empty z (h1 z hz)).elim)
  rw [h.ctblComplete_iff] at hc
  push Not at hc
  obtain ⟨A, hA, hc⟩ := hc
  have hW : ∀ {u}, u ∈ sep (FinSeq Z) (fun u => ∀ k, k ∈ succ (dom u) → rst u k ∈ app A k) ↔
      u ∈ FinSeq Z ∧ ∀ k, k ∈ succ (dom u) → rst u k ∈ app A k := mem_sep
  generalize sep (FinSeq Z) (fun u => ∀ k, k ∈ succ (dom u) → rst u k ∈ app A k) = W at hW
  have hWF : W ⊆ FinSeq Z := fun u hu => (hW.1 hu).1
  obtain ⟨c, hcf, hc1⟩ := exists_rank_lt (S := W)
    (R := fun v u => dom v = succ (dom u) ∧ rst v (dom u) = u) (fun B hB hne =>
      exists_min_of_no_desc (S := W) (R := fun v u => dom v = succ (dom u) ∧ rst v (dom u) = u) (by
        rintro ⟨F, hF, hF1⟩
        obtain ⟨x, hx, h1, h2⟩ := exists_glue (c := F) (Y := Z) fun i hi =>
          ⟨dom_mem_omega (hWF _ (hF.app_mem hi)), isFunc_of_mem_FinSeq (hWF _ (hF.app_mem hi)),
            (hF1 i hi).1, (hF1 i hi).2.symm⟩
        obtain ⟨n, hn, h3⟩ := hc x hx
        have h4 := (hW.1 (hF.app_mem hn)).2 n (mem_succ_of_subset hn
          (dom_mem_omega (hWF _ (hF.app_mem hn))) (h2 n hn))
        have h5 := h2 n hn
        rw [h1 n hn] at h4
        rw [rst_rst h5] at h4
        exact h3 h4) (by prove_def) hB hne) hθ
    (fun h1 => not_leC_FinSeq hZ hωZ (h1.trans (leC_of_subset hWF)))
  have hf : ∀ {u}, u ∈ FinSeq Z → app (lam (FinSeq Z) fun u => app c u) u = app c u :=
    fun hu => app_lam hu
  refine ⟨lam (FinSeq Z) fun u => app c u, isFunc_lam fun u _ => ?_, fun n hn => ?_⟩
  · by_cases hu : u ∈ W
    · exact hcf.app_mem hu
    · rwa [app_eq_empty_of_notMem (by rwa [hcf.dom_eq])]
  · have hs := succ_mem_omega hn
    refine ae_mono (h.isUltOn hs) (h.isCohSeq.sep_mem hA hs) fun u hu h1 => ?_
    have hru := rst_mem_FinSeq_of_mem_omega hu hn
    have hrd : dom (rst u n) = n := dom_rst hu (h1.1 ▸ subset_succ n)
    rw [hf hu, hf hru]
    refine hc1 _ _ (hW.2 ⟨hru, fun k hk => ?_⟩) (hW.2 ⟨hu, by rw [h1.1]; exact h1.2⟩)
      ⟨by rw [hrd, h1.1], by rw [hrd]⟩
    rw [hrd] at hk
    have h2 : k ⊆ n := (mem_succ.1 hk).elim (subset_of_mem_omega hn) fun h2 => h2 ▸ Subset.refl _
    rw [rst_rst h2]; exact h1.2 k (mem_succ.2 (.inl hk))

/-- **A tower that is not countably complete has a descending sequence of ordinals below the image
of `θ`**: the direction from right to left of (`text:complete-iff-wf`), for ordinals in place of the
ultrapower, for every ordinal `θ` that does not inject into `Z`: `α_0 < θ`, and `α_n` is below
the image `[c_θ]` of `θ` in the ultrapower by `μ_n`. -/
theorem IsTower.exists_isDescT (h : IsTower Z omega μ) (hc : ¬ CtblComplete μ) (hθ : IsOrd θ)
    (hZ : ¬ θ ≼ᶜ Z) : ∃ a, IsDescT Z μ a ∧ app a ∅ ∈ θ ∧ ∀ n, n ∈ (omega : V) →
      app a n ∈ uord (FinSeq Z) (app μ n) (succ θ) (lam (FinSeq Z) fun _ => θ) := by
  obtain ⟨f, hf, h1⟩ := h.exists_desc_fn hc hθ hZ
  have ha : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => uord (FinSeq Z) (app μ n) θ f) n =
    uord (FinSeq Z) (app μ n) θ f := fun hn => app_lam hn
  refine ⟨lam omega fun n => uord (FinSeq Z) (app μ n) θ f, ⟨isFn_lam _, fun n hn => ?_⟩, ?_,
    fun n hn => ?_⟩
  · have hs := succ_mem_omega hn
    rw [ha hn, ha hs, uord_mem_piMap_iff (h.isMeas₁ hs) (h.isMeas₁ hn)
      (h.projects hs (subset_succ n) hn) (h.isDim hn) hθ hθ hf hf]
    exact h1 n hn
  · rw [ha empty_mem_omega, h.zero empty_mem_omega, uord_prin (empty_mem_FinSeq Z) hθ hf]
    exact hf.app_mem (empty_mem_FinSeq Z)
  · rw [ha hn, uord_mem_iff (h.isMeas₁ hn) hθ hθ.succ hf (isFunc_const (mem_succ.2 (.inr rfl)))]
    exact ae_of_forall (h.isUltOn hn) fun u hu => by rw [app_lam hu]; exact hf.app_mem hu

/-- **A tower is countably complete if and only if no sequence of ordinals descends along it.** -/
theorem IsTower.ctblComplete_iff_no_desc (h : IsTower Z omega μ) :
    CtblComplete μ ↔ ¬ ∃ a, IsDescT Z μ a := by
  refine ⟨fun hc ⟨a, ha⟩ => h.not_isDescT hc ha, fun h1 => by_contra fun hc => h1 ?_⟩
  obtain ⟨θ, hθ, h2⟩ := exists_hartogs Z
  obtain ⟨a, ha, -⟩ := h.exists_isDescT hc hθ.1 fun h3 => mem_irrefl θ ((h2 θ).2 ⟨hθ.1, h3⟩)
  exact ⟨a, ha⟩

end PiMapsZFC

/-! ### The homogeneity systems of the library -/

section Bridges

variable {V : Type u} [L.Structure V] [IsZFC V] {κ ρ Y Z T μ s t x : V}

/-- A `κ`-complete homogeneity system for a tree, as a homogeneity system of the library for `ρ`, if
the elements of `V_ρ` have size less than `κ`. -/
theorem IsHomogFor.isHomSys_of (h : IsHomogFor κ Y Z T μ) (hκ : IsOrd κ)
    (hρ : ∀ x, x ∈ Vs ρ → SizeLt x κ) : IsHomSys ρ (FinSeq Z) Y Z T μ where
  tree s u hsu := by
    obtain ⟨h1, h2, h3⟩ := h.tree.of_mem hsu
    exact ⟨dom s, dom_mem_omega h1, isFunc_of_mem_FinSeq h1, h3 ▸ isFunc_of_mem_FinSeq h2⟩
  restr s u k hsu hk := h.tree.rst_mem hsu hk
  cm s hs := (h.sys.isMeas hs).isCM hκ hρ
  large s hs := h.large s hs
  coh s hs k hk X hX := by
    have hk' := mem_omega_of_mem (dom_mem_omega hs) hk
    have hs' := rst_mem_FinSeq_of_mem_omega hs hk'
    have h1 := h.sys.dim _ hs'
    rw [dom_rst hs (subset_of_mem_omega (dom_mem_omega hs) hk)] at h1
    have hU := (h.sys.isMeas hs').ult
    exact ((h.sys.proj_rst hs hk').mem_iff (h.sys.isMeas hs).ult hU h1 (hU.sub X hX)).1 hX
  cc x hx hy := by
    have h1 : x ∈ homS Y μ := h.proj_eq ▸ mem_projM.2 ⟨hx, hy⟩
    exact (h.sys.isTower hx).ctblComplete_iff_cc.1 (mem_homS.1 h1).2

/-- For an inaccessible cardinal `κ` a `κ`-complete homogeneity system for a tree is one in the
sense of the library. -/
theorem IsHomogFor.isHomSys (h : IsHomogFor κ Y Z T μ) (hκ : IsInacc κ) :
    IsHomSys κ (FinSeq Z) Y Z T μ :=
  h.isHomSys_of hκ.1.1.1 fun _ hx => hκ.sizeLt_of_mem hx

/-- The measures of a homogeneity system of the library on the set `Z^{<ω}` are a `κ`-complete
homogeneity system. The values of `μ` outside `Y^{<ω}` are removed. -/
theorem isHomog_of_isHomSys (h : IsHomSys κ (FinSeq Z) Y Z T μ) (hκ : IsLim κ) (hω : omega ∈ κ) :
    IsHomog κ Y Z (lam (FinSeq Y) (app μ)) := by
  have hM : ∀ {s}, s ∈ FinSeq Y → IsMeas κ (FinSeq Z) (app μ s) := fun hs =>
    isMeas_of_isCM (h.cm _ hs) hκ hω
  have hD : ∀ {s}, s ∈ FinSeq Y → IsDim Z (app μ s) (dom s) := fun {s} hs => by
    refine ⟨dom_mem_omega hs, ae_mono (hM hs).ult (h.large s hs) fun u _ h1 => ?_⟩
    obtain ⟨k, -, h2, h3⟩ := h.tree s u h1
    rw [h2.dom_eq, h3.dom_eq]
  refine ⟨isFunc_lam fun s hs => mem_meas₁.2 ((hM hs).isMeas₁ hω), fun s hs => ?_, fun s hs => ?_,
    fun s t hs ht hst => ?_⟩
  · rw [app_lam hs]; exact mem_meas.2 (hM hs)
  · rw [app_lam hs]; exact hD hs
  · rw [app_lam hs, app_lam ht]
    have h1 : s = rst t (dom s) := ((FinSeq_subset_iff hs ht).1 hst).2
    have h2 := dom_subset_of_subset hst
    refine projects_of (hM ht).ult (hM hs).ult (hD ht) (hD hs) h2 fun A hA => ?_
    rcases mem_succ.1 (mem_succ_of_subset (dom_mem_omega hs) (dom_mem_omega ht) h2) with h3 | h3
    · exact h.coh t ht _ h3 A (h1 ▸ hA)
    · have h4 : s = t := by rw [h1, h3, rst_dom_self ht]
      subst h4
      have hAF := (hM hs).ult.sub A hA
      refine ae_mono (hM hs).ult (ae_and (hM hs).ult (P := (· ∈ A)) (Q := fun u => dom u = dom s)
        ((mem_iff_ae hAF).1 hA) (hD hs).2) fun u hu h5 => ?_
      rw [rst_mem_pw_self (mem_pw.2 ⟨hu, h5.2⟩)]; exact h5.1

/-- A homogeneity system of the library on the set `Z^{<ω}`, for a set `T` of pairs, is a
`κ`-complete homogeneity system for the tree `T`. -/
theorem isHomogFor_of_isHomSys (h : IsHomSys κ (FinSeq Z) Y Z T μ) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hT : ∀ z, z ∈ T → ∃ s t, z = opair s t) :
    IsHomogFor κ Y Z T (lam (FinSeq Y) (app μ)) := by
  have hS := isHomog_of_isHomSys h hκ hω
  refine ⟨⟨fun z hz => ?_, fun s t k => h.restr s t k⟩, hS,
    SetModel.ext fun x => ?_, fun s hs => ?_⟩
  · obtain ⟨s, t, rfl⟩ := hT z hz
    obtain ⟨k, hk, h1, h2⟩ := h.tree s t hz
    exact ⟨k, hk, s, t, h1, h2, rfl⟩
  · refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨hx, hy⟩ := mem_projM.1 hx
      refine mem_homS.2 ⟨hx, (hS.isTower hx).ctblComplete_iff_cc.2 ?_⟩
      have h1 := h.cc x hx hy
      rwa [lam_congr (F' := fun k => app (lam (FinSeq Y) (app μ)) (rst x k)) fun k hk =>
        (app_lam (hx.rst_mem_FinSeq hk)).symm] at h1
    · have hx' := (mem_homS.1 hx).1
      obtain ⟨f, hf, h1⟩ := (hS.mem_homS_iff hx').1 hx (lam omega fun n => sect Z T (rst x n))
        fun n hn => by
          rw [app_lam hn, app_lam (hx'.rst_mem_FinSeq hn)]
          exact h.large _ (hx'.rst_mem_FinSeq hn)
      exact mem_projM_iff_sect.2 ⟨hx', f, hf, fun n hn => by
        have h2 := h1 n hn; rwa [app_lam hn] at h2⟩
  · rw [app_lam hs]; exact h.large s hs

end Bridges

end DerivedModel
