module

public import DerivedModel.Section7.Theorem7_2Inner
public import DerivedModel.Section8.Lemma8_2Formulas
public import DerivedModel.Section8.Lemma8_2Tree
public import DerivedModel.Section8.Lemma8_3Scale

/-!
# Ordinal definable trees and witnesses for Lemma 8.2

This file supports Lemma 8.2 of J. R. Steel, *The derived model theorem*. For a formula `φ` and a
Suslin and co-Suslin set `C` with `(HC, ∈, A, C) ⊨ φ[x]` the paper takes a homogeneity system `ν`
for `C`, works in a model `L(G, ℝ)` that contains `ν`, and takes the set `Y = meas(κ) ∩ L_α(G, ℝ)`
of measures for an `α < Θ` such that `Y` contains the measures of `ν`. Lemma 8.8 gives a tree that
searches for a real and a homogeneity system in `Y`.

* `exists_level_of_isHomog`: the level `L_α(G, ℝ)` with the measures of `ν`, where `ω ≤ α < Θ`.
* `exists_mem_HSys`: the set `Y`. It is ordinal definable: for `α ≥ ω` the level `L_α(G, ℝ)` depends
  only on `α` and the Wadge rank of `G`, by `Lv_eq_of_wLe`. Its size is less than `Θ`, by the
  ordinal definable wellorder of the measures (Theorem 8.6).
* `IsStgSet A p`: the set `A` of reals can be used in the induction of Lemma 8.8, with the parameter
  `p`.
* `exists_tree_of_scs`: the tree for `φ`, and an ordinal definable witness, if every set is in some
  `L(G, ℝ)`.
* `exists_code_of_isHomog`: under `AD` a homogeneity system with a support below `Θ` belongs to all
  models `L(F, ℝ)` that contain a certain set of reals.
* `exists_innerTree`: the tree and the witness in a model `L(G, ℝ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The tree for a formula -/

section Local

variable {V : Type u} [L.Structure V] [IsZF V] {p κ θ Y A C ν x : V}

/-- The set `A` of reals is given by a stage for all systems, with parameter `p`. -/
def IsStgSet (A p : V) : Prop := A ⊆ Rl V ∧ ∀ θ κ Y, IsTheta θ → κ ∈ θ → SizeLt Y θ →
  (∃ μ, μ ∈ HSys (num 1) κ Y) → StgF p κ Y θ fun _ x => x ∈ A

theorem isStgSet_empty (hAD : AD V) (hdc : DCon (Rl V)) (p : V) : IsStgSet ∅ p :=
  ⟨fun x hx => (notMem_empty x hx).elim, fun _ _ _ hθ hκ hY' _ =>
    ((StgF.full hθ hκ).not hAD hdc hθ hκ hY').congr fun _ x _ _ => by simp⟩

theorem isStgSet_homS (hκ : ∀ θ : V, IsTheta θ → κ ∈ θ) (hν : IsHomog omega omega κ ν) :
    IsStgSet (homS omega ν) ν :=
  ⟨fun _ hx => mem_Rl.2 (mem_homS.1 hx).1, fun θ _ _ hθ hκ' _ _ =>
    .const hθ hκ' (hκ θ hθ) hν (.self ν)⟩

/-- The sequences of elements of an image of the reals form an image of the reals. -/
theorem _root_.SetModel.IsImR.funcs_omega (hY : IsImR Y) (hdc : DCon (Rl V)) :
    IsImR (funcs omega Y) := by
  obtain ⟨g, hg, hg'⟩ := hY
  refine isImR_of (F := fun x => lam omega fun k => app g (sc x k)) (fun x hx => mem_funcs.2
    (isFunc_lam fun k hk => hg.app_mem (sc_mem hx hk))) fun f hf => ?_
  have hf := mem_funcs.1 hf
  obtain ⟨F, hF, h1⟩ := ((isImR_omega.prod isImR_Rl).dcon hdc).exists_omega (S := Rl V)
    (P := fun k x => app g x = app f k) fun k hk => hg' _ (hf.app_mem hk)
  obtain ⟨x, hx, h2⟩ := exists_sc_of (F := app F) fun k hk => hF.app_mem hk
  exact ⟨x, hx, (isFn_lam omega).ext hf.isFn fun k hk => by rw [app_lam hk, h2 k hk, h1 k hk]⟩

@[defn] protected theorem DT.rlS {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c =>
    rlS (f c) := by
  unfold DerivedModel.rlS tupR homS twr CtblComplete; prove_def

@[defnu] protected theorem UT.rlS {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => rlS (f A c) := by unfold DerivedModel.rlS tupR homS twr CtblComplete; prove_up

theorem unTup_spec : ∀ t, t ∈ FinSeq (funcs (num 1) (omega : V)) → unTup t ∈ FinSeq (omega : V) ∧
    dom (unTup t) = dom t ∧ ∀ i, i ∈ succ (dom t) → unTup (rst t i) = rst (unTup t) i :=
      fun t ht => by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom ht
  have h1 := (mem_FinSeq_dom (unTup_mem ht)).2
  have h2 : dom (unTup t) = dom t := (isFn_lam _).dom_eq
  rw [h2] at h1
  refine ⟨unTup_mem ht, h2, fun i hi => ?_⟩
  have h3 : i ⊆ dom t := fun z hz => (isOrd_of_mem_omega (succ_mem_omega hd)).trans hz
    hi |> fun h =>
    (mem_succ.1 hi).elim (fun h4 => (isOrd_of_mem_omega hd).1 i h4 z hz) fun h4 => h4 ▸ hz
  have h4 : dom (rst t i) = i := (hf.rst h3).dom_eq
  have h5 : IsFn (unTup (rst t i)) i := by rw [unTup, h4]; exact isFn_lam _
  refine h5.ext (h1.rst h3).isFn fun j hj => ?_
  rw [h1.app_rst h3 hj, unTup, unTup, app_lam (h4.symm ▸ hj), app_lam (h3 j hj), hf.app_rst h3 hj]

theorem unTup_dcS {s : V} (hs : s ∈ FinSeq (omega : V)) : unTup (dcS s) = s := by
  have h1 : dom (dcS s) = dom s := (isFn_dcS s).dom_eq
  have h2 : IsFn (unTup (dcS s)) (dom s) := h1 ▸ isFn_lam (dom (dcS s))
    (F := fun j => app (app (dcS s) j) ∅)
  refine h2.ext (mem_FinSeq_dom hs).2.isFn fun i hi => ?_
  rw [unTup, app_lam (h1.symm ▸ hi), app_dcS hi, app_lam (mem_succ.2 (.inr rfl))]

theorem rlS_subset {μ : V} : rlS μ ⊆ Rl V := fun x hx => by
  obtain ⟨z, hz, rfl⟩ := (mem_repl (by unfold tupR; prove_def)).1 hx
  have hz := (mem_homS.1 hz).1
  exact mem_Rl.2 (isFunc_lam fun i hi => (mem_funcs.1 (hz.app_mem hi)).app_mem
    (mem_succ.2 (.inr rfl)))

theorem ne_empty_of_isHomog (hν : IsHomog omega omega κ ν) : κ ≠ ∅ := by
  rintro rfl
  have hs : snoc ∅ ∅ ∈ FinSeq (omega : V) := snoc_mem_FinSeq (empty_mem_FinSeq _) empty_mem_omega
  refine (mem_meas₁.1 (hν.func.app_mem hs)).ult.ne ?_
  have h1 := (hν.dim _ hs).2
  rwa [show pw (∅ : V) (dom (snoc ∅ ∅ : V)) = ∅ from eq_empty_iff.2 fun u hu => by
    obtain ⟨hu, hd⟩ := (mem_sep).1 hu
    have h2 : (∅ : V) ∈ dom u := by
      rw [hd, dom_snoc (empty_mem_FinSeq _) empty_mem_omega]; exact mem_succ.2 (.inr dom_empty.symm)
    exact notMem_empty _ ((mem_FinSeq_dom hu).2.app_mem h2)] at h1

/-- If every set is in `L(G, ℝ)`, then a transitive image `T` of the reals that contains `G` and the
reals is a subset of a level `L_α(G, ℝ)` with `ω ≤ α < Θ` that is an image of the reals. -/
theorem exists_level_of_isImR {G T : V} (hG : G ⊆ Rl V) (hL : ∀ z : V, InL (opair G (Rl V)) z)
    (hθ : IsTheta θ) (hT : IsTrans T) (hTI : IsImR T) (hGT : G ⊆ T) (hRT : Rl V ⊆ T) :
    ∃ α, α ∈ θ ∧ omega ⊆ α ∧ T ⊆ Lv (opair G (Rl V)) α ∧ IsImR (Lv (opair G (Rl V)) α) := by
  have hP : D1 fun (A : ZModel.{u}) (c : Fin (3 + 2) → A) => (IsOrd (c 3) ∧ omega ⊆ c 3) ∧
      c 4 = Lv (opair (c 0) (c 1)) (c 3) ∧ c 2 ⊆ c 4 := by
    repeat' first
      | refine S1T.Lv ?_ ?_
      | s1_step
  obtain ⟨α, hα, h1⟩ := hL T
  have h2 : T ⊆ Lv (opair G (Rl V)) (α ∪ omega) := fun z hz =>
    Lv_mono (fun _ h => mem_union.2 (.inl h)) _ (isTrans_Lv _ _ _ h1 z hz)
  obtain ⟨N, hN, hNR, -, w, hw, ⟨h3, h4⟩, h5, h6⟩ := exists_small_witness_over hG hL hT hTI hP.pos
    (c := ![G, Rl V, T]) (fun i => by fin_cases i; exacts [hGT, hRT, Subset.refl _])
    (w := ![α ∪ omega, Lv (opair G (Rl V)) (α ∪ omega)])
    ⟨⟨hα.union isOrd_omega, fun _ h => mem_union.2 (.inr h)⟩, rfl, h2⟩
  change IsOrd (w 0) at h3
  change omega ⊆ w 0 at h4
  change w 1 = Lv (opair G (Rl V)) (w 0) at h5
  change T ⊆ w 1 at h6
  have h0 : cstR ∅ ∈ Rl V := cstR_mem empty_mem_omega
  refine ⟨w 0, hθ.mem_of_isImR h3 (hNR.of_subset (hN _ (hw 0)) ⟨∅, h4 _ empty_mem_omega⟩), h4,
    h5 ▸ h6, h5 ▸ hNR.of_subset (hN _ (hw 1)) ⟨_, h6 _ (hRT _ h0)⟩⟩

/-- Every measure of a homogeneity system `ν` with support `κ < Θ` belongs to one level
`L_α(G, ℝ)` with `ω ≤ α < Θ`, if every set is in `L(G, ℝ)`. -/
theorem exists_level_of_isHomog {G : V} (hAD : AD V) (hG : G ⊆ Rl V)
    (hL : ∀ z : V, InL (opair G (Rl V)) z) (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hν : IsHomog omega omega κ ν) : ∃ α, α ∈ θ ∧ omega ⊆ α ∧ IsImR (Lv (opair G (Rl V)) α) ∧
      ∀ s, s ∈ FinSeq (omega : V) → app ν s ∈ Lv (opair G (Rl V)) α := by
  have hκO := hθ.isOrd.mem hκ
  have h0 : κ ≠ ∅ := ne_empty_of_isHomog hν
  have hκI := hθ.isImR hκ h0
  -- a transitive image of the reals that contains the measures
  obtain ⟨u, hu⟩ : ∃ u : V, u = omega ∪ κ := ⟨_, rfl⟩
  have huI : IsImR u := hu ▸ isImR_omega.union hκI
  obtain ⟨P, hP⟩ : ∃ P : V, P = repl (prod u u) fun p => upair (pfst p) (psnd p) := ⟨_, rfl⟩
  have hPI : IsImR P := hP ▸ (huI.prod huI).image (fun p hp => mem_repl_of_mem hp) fun t ht =>
    let ⟨p, hp, h⟩ := (mem_repl).1 ht; ⟨p, hp, h.symm⟩
  have hPm : ∀ {a b}, a ∈ u → b ∈ u → upair a b ∈ P := fun {a b} ha hb => hP ▸ (mem_repl).2
    ⟨opair a b, opair_mem_prod.2 ⟨ha, hb⟩, by rw [pfst_opair, psnd_opair]⟩
  obtain ⟨m, hm⟩ : ∃ m : V, m = repl (FinSeq omega) (app ν) := ⟨_, rfl⟩
  have hmI : IsImR m := hm ▸ isImR_omega.FinSeq.image (fun s hs => mem_repl_of_mem hs) fun t ht =>
    let ⟨p, hp, h⟩ := (mem_repl).1 ht; ⟨p, hp, h.symm⟩
  obtain ⟨T, hTd⟩ : ∃ T : V, T = (((((Vs omega ∪ Rl V) ∪ u) ∪ P) ∪ prod omega κ) ∪ FinSeq κ) ∪
      power (FinSeq κ) ∪ m := ⟨_, rfl⟩
  have hmT : ∀ z, z ∈ T ↔ ((((((z ∈ Vs omega ∪ Rl V ∨ z ∈ u) ∨ z ∈ P) ∨ z ∈ prod omega κ) ∨
      z ∈ FinSeq κ) ∨ z ∈ power (FinSeq κ)) ∨ z ∈ m) := fun z => by
    rw [hTd]; simp only [mem_union]
  have hT : IsTrans T := by
    intro y hy z hz
    rw [hmT] at hy ⊢
    rcases hy with (((((hy | hy) | hy) | hy) | hy) | hy) | hy
    · exact .inl (.inl (.inl (.inl (.inl (.inl (isTrans_HF_union_Rl y hy z hz))))))
    · refine .inl (.inl (.inl (.inl (.inl (.inr ?_)))))
      rw [hu, mem_union] at hy ⊢
      exact hy.imp (fun h => isOrd_omega.1 y h z hz) fun h => hκO.1 y h z hz
    · rw [hP] at hy
      obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hy
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
      rw [pfst_opair, psnd_opair] at hz
      exact .inl (.inl (.inl (.inl (.inl (.inr ((mem_upair.1 hz).elim (· ▸ ha) (· ▸ hb)))))))
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hy
      have ha' : a ∈ u := hu ▸ mem_union.2 (.inl ha)
      have hb' : b ∈ u := hu ▸ mem_union.2 (.inr hb)
      refine .inl (.inl (.inl (.inl (.inr ?_))))
      rcases mem_upair.1 hz with rfl | rfl
      · exact hPm ha' ha'
      · exact hPm ha' hb'
    · refine .inl (.inl (.inl (.inr ?_)))
      obtain ⟨hd, hf⟩ := mem_FinSeq_dom hy
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hf.1 z hz)
      exact opair_mem_prod.2 ⟨isOrd_omega.trans ha hd, hb⟩
    · exact .inl (.inl (.inr (mem_power.1 hy z hz)))
    · rw [hm] at hy
      obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hy
      exact .inl (.inr (mem_power.2 ((mem_meas₁.1 (hν.func.app_mem hs)).ult.sub _ hz)))
  have hTI : IsImR T := hTd ▸ (((((((isImR_Vs_omega.union isImR_Rl).union huI).union hPI).union
    (isImR_omega.prod hκI)).union hκI.FinSeq).union (hAD.isImR_power_FinSeq hθ hκ)).union hmI)
  have hRT : Rl V ⊆ T := fun z hz =>
    (hmT z).2 (.inl (.inl (.inl (.inl (.inl (.inl (mem_union.2 (.inr hz))))))))
  obtain ⟨α, hα, h1, h2, h3⟩ :=
    exists_level_of_isImR hG hL hθ hT hTI (fun z hz => hRT z (hG z hz)) hRT
  exact ⟨α, hα, h1, h3, fun s hs => h2 _ ((hmT _).2 (.inr (hm ▸ mem_repl_of_mem hs)))⟩

/-- **The set `Y` of measures.** Suppose that every set is in `L(G, ℝ)` for a set `G` of reals. A
homogeneity system on `ω` with support `κ < Θ` is given by an element of `H^1_Y` for the set
`Y = meas(κ) ∩ L_α(G, ℝ)`, for some `α < Θ`. The set `Y` has size less than `Θ`. It is ordinal
definable, because `α ≥ ω`, and so the level `L_α(G, ℝ)` depends only on `α` and the Wadge rank of
`G`. -/
theorem exists_mem_HSys {G : V} (hAD : AD V) (hdc : DCon (Rl V)) (hG : G ⊆ Rl V)
    (hL : ∀ z : V, InL (opair G (Rl V)) z) (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hν : IsHomog omega omega κ ν) : ∃ Y μ, SizeLt Y θ ∧ IsOD ∅ Y ∧ μ ∈ HSys (num 1) κ Y ∧
      rlS μ = homS omega ν := by
  have hm : ∀ {s}, s ∈ FinSeq (omega : V) → app ν s ∈ meas₁ κ := fun hs => hν.func.app_mem hs
  obtain ⟨α, hα, hω, hI, h1⟩ := exists_level_of_isHomog hAD hG hL hθ hκ hν
  have hw := hAD.isWadgeWo hdc
  have he : DT fun c : Fin 1 → V => unTup (c 0) := by prove_def
  have hH := isHomog_pbS he unTup_spec hν
  refine ⟨meas₁ κ ∩ Lv (opair G (Rl V)) α, pbS unTup (FinSeq (funcs (num 1) omega)) ν,
    sizeLt_theta hθ ⟨θ, hθ.isOrd, leC_of (F := measIx κ)
      (fun μ hμ => AD.measIx_mem_theta hAD hdc hθ hκ (mem_inter.1 hμ).1) fun μ μ' hμ hμ' h =>
        AD.measIx_inj hAD hdc hθ hκ (mem_inter.1 hμ).1 (mem_inter.1 hμ').1 h⟩
      (hI.of_subset fun z hz => (mem_inter.1 hz).2), ?_, mem_HSys.2 ⟨hH.func.isFn.isFunc
        fun t ht => ?_, hH⟩, SetModel.ext fun x => ?_⟩
  · have h2 : IsOD ∅ (bigU (sep (power (Rl V)) fun D => wr D = wr G) fun D =>
        meas₁ κ ∩ Lv (opair D (Rl V)) α) :=
      .op₃ (F := fun A κ α η => bigU (sep (power (Rl A)) fun D => wr D = η) fun D =>
        meas₁ κ ∩ Lv (opair D (Rl A)) α) (by prove_up) (.ord (hθ.isOrd.mem hκ))
          (.ord (hθ.isOrd.mem hα)) (.ord (isOrd_wr G))
    convert h2 using 1
    refine SetModel.ext fun z => ⟨fun hz => (mem_bigU).2 ⟨G, (mem_sep).2 ⟨mem_power.2 hG, rfl⟩, hz⟩,
      fun hz => ?_⟩
    obtain ⟨D, hD, h3⟩ := (mem_bigU).1 hz
    obtain ⟨hD, h4⟩ := (mem_sep).1 hD
    have hD := mem_power.1 hD
    obtain ⟨h5, h6⟩ := (hw.wr_eq_iff hD hG).1 h4
    rwa [Lv_eq_of_wLe hD hG h5 h6 (hθ.isOrd.mem hα) hω] at h3
  · rw [app_pbS he ht]
    exact mem_inter.2 ⟨hm (unTup_mem ht), h1 _ (unTup_mem ht)⟩
  · have h3 : pbS dcS (FinSeq omega) (pbS unTup (FinSeq (funcs (num 1) omega)) ν) = ν :=
      IsFn.ext (isFn_lam _ (dt_app_comp (by prove_def))) hν.func.isFn fun s hs => by
        rw [app_pbS (by prove_def) hs, app_pbS he (dcS_spec s hs).1, unTup_dcS hs]
    constructor
    · intro hx
      have := (mem_rlS (rlS_subset x hx)).1 hx
      rwa [h3] at this
    · intro hx
      rw [mem_rlS (mem_Rl.2 (mem_homS.1 hx).1), h3]; exact hx

/-- A Suslin and co-Suslin set of reals is given by a homogeneity system with a support below `Θ`,
by Theorem 8.5. -/
theorem _root_.SetModel.SCS.exists_isHomog (hAD : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ)
    (hC : SCS C) :
    ∃ κ ν, κ ∈ θ ∧ IsHomog omega omega κ ν ∧ C = homS omega ν := by
  obtain ⟨κ, T, hκ, ⟨ν, hν⟩, rfl⟩ := (theorem8_5 hAD hdc hθ hC.subset).2 hC
  refine ⟨κ, ν, hκ, hν.sys, ?_⟩
  rw [← hν.proj_eq]
  exact SetModel.ext fun x => by rw [mem_proj, mem_projM]; rfl

/-- **The tree for a formula.** Assume `AD` and dependent choice for the reals, and suppose that
every set is in `L(G, ℝ)` for a set `G` of reals. Let the set `A` of reals be given by stages with
parameter `p`, for example by a homogeneity system `p`. Suppose that `(HC, ∈, A, C) ⊨ φ[x]` for a
Suslin and co-Suslin set `C`. There are a tree `T` on some `ω × δ` that is ordinal definable from
`p` and an image `F` of the reals, such that `x ∈ p[T]` and every `y ∈ p[T]` has a set `D ∈ F` of
reals with `(HC, ∈, A, D) ⊨ φ[y]`. If `x` is ordinal definable from `p`, then `(HC, ∈, A, D) ⊨ φ[x]`
for a set `D` of reals that is ordinal definable from `p`.

Lemma 8.8 is used for the formula `¬φ`, in the form of the induction `StgF.real`. The tree needs the
local function that the induction gives, and the good function of Lemma 8.8 is made from it. -/
theorem exists_tree_of_scs {G : V} (hAD : AD V) (hdc : DCon (Rl V)) (hG : G ⊆ Rl V)
    (hL : ∀ z : V, InL (opair G (Rl V)) z) (hθ : IsTheta θ) (hA : IsStgSet A p)
    (φ : (LP 2).BoundedFormula Empty 1) (hκ : κ ∈ θ) (hν : IsHomog omega omega κ ν) (hx : x ∈ Rl V)
    (h : HCSatR ![A, homS omega ν] φ ![x]) : ∃ δ T F : V, IsOrd δ ∧ IsTreeOn T δ ∧ IsOD p T ∧
      IsImR F ∧ x ∈ proj T δ ∧
      (∀ y, y ∈ proj T δ → ∃ D, D ∈ F ∧ D ⊆ Rl V ∧ HCSatR ![A, D] φ ![y]) ∧
      (IsOD p x → ∃ D, D ⊆ Rl V ∧ IsOD p D ∧ HCSatR ![A, D] φ ![x]) := by
  obtain ⟨Y, μ₀, hY', hYo, hμ₀, h1⟩ := exists_mem_HSys hAD hdc hG hL hθ hκ hν
  have hne : ∃ μ, μ ∈ HSys (num 1) κ Y := ⟨μ₀, hμ₀⟩
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSatR.{u} φ
  have hsat : ∀ {D y}, D ⊆ Rl V → y ∈ Rl V → (ψ.Real (glB A D) ![y] ↔ HCSatR ![A, D] φ ![y]) :=
    fun hD hy => by
    rw [← hψ ⟨V⟩ _ _ glB_subset fun i => by fin_cases i; exact hy]
    exact iff_of_eq (congrArg (fun E => HCSatR E φ ![_]) (secR_glB hA.1 hD))
  -- the stage for the negation of the formula
  have hB : StgF p κ Y θ fun μ x => x ∈ glB A (rlS μ) :=
    (((hA.2 θ κ Y hθ hκ hY' hne).odd hAD hdc hθ hκ hY' hne).glue hθ hκ
      ((StgF.base hθ hκ).odd hAD hdc hθ hκ hY' hne)).congr fun μ x _ hx => by
        rw [mem_glB, and_iff_right hx]
  have hS : StgF p κ Y θ fun μ x => ¬ ψ.Real (glB A (rlS μ)) ![x] :=
    (StgF.at hAD ((StgF.real hAD hdc hθ hκ hY' hne hB ψ).congr fun μ x _ _ => iff_of_eq
      (congrArg _ (funext fun i => by fin_cases i; rfl)) :
        StgF p κ Y θ fun μ y => (fun μ x => ψ.Real (glB A (rlS μ)) ![x]) μ (sc y (num 0))) hθ
          hκ).not hAD hdc hθ hκ hY'
  obtain ⟨δ, T, hδ, hT, hTo, h2, h3⟩ := hS.exists_tree hAD hdc hθ hκ (.of_empty hYo)
  have hx' : ∃ μ, μ ∈ HSys (num 1) κ Y ∧ ψ.Real (glB A (rlS μ)) ![x] :=
    ⟨μ₀, hμ₀, (hsat rlS_subset hx).2 (by rwa [h1])⟩
  -- the sets `S_μ` form an image of the reals
  have hY0 : ∃ U, U ∈ Y :=
    ⟨_, (mem_HSys.1 hμ₀).1.app_mem (empty_mem_FinSeq (funcs (num 1) (omega : V)))⟩
  have hI : IsImR (HSys (num 1) κ Y) := by
    refine ((hY'.isImR hθ hY0).funcs_omega hdc |>.image
      (T := funcs (FinSeq (funcs (num 1) omega)) Y)
      (F := fun f => lam (FinSeq (funcs (num 1) omega)) fun t => app f (cod (unTup t)))
        (fun f hf => ?_)
      fun g hg => ?_).of_subset (fun μ hμ => mem_funcs.2 (mem_HSys.1 hμ).1) hne
    · exact mem_funcs.2 (isFunc_lam fun t ht => (mem_funcs.1 hf).app_mem (cod_mem (unTup_mem ht)))
    · have hg := mem_funcs.1 hg
      refine ⟨lam omega fun i => app g (dcS (ofCod i)), mem_funcs.2 (isFunc_lam fun i _ =>
        hg.app_mem (dcS_spec _ (ofCod_mem i)).1), (isFn_lam _).ext hg.isFn fun t ht => ?_⟩
      rw [app_lam ht, app_lam (cod_mem (unTup_mem ht)), ofCod_cod (unTup_mem ht), dcS_unTup ht]
  refine ⟨δ, T, repl (HSys (num 1) κ Y) rlS, hδ, hT, hTo, hI.image (fun μ hμ => mem_repl_of_mem hμ)
    fun D hD => ?_, (h2 x hx).2 hx', fun y hy => ?_, fun hxo => ?_⟩
  · obtain ⟨μ, hμ, rfl⟩ := (mem_repl).1 hD
    exact ⟨μ, hμ, rfl⟩
  · have hy' : y ∈ Rl V := mem_Rl.2 (mem_proj.1 hy).1
    obtain ⟨μ, hμ, h4⟩ := (h2 y hy').1 hy
    exact ⟨_, mem_repl_of_mem hμ, rlS_subset, (hsat rlS_subset hy').1 h4⟩
  · obtain ⟨μ, hμ, h4, h5⟩ := h3 x hx hxo hx'
    exact ⟨_, rlS_subset, .op₁ (F := fun _ μ => rlS μ) (by prove_up) h5, (hsat rlS_subset hx).1 h4⟩

end Local

/-! ### Homogeneity systems in transitive submodels with the same reals -/

section Transfer

variable {M W : Type u} [L.Structure M] [L.Structure W] [IsZF M] [IsZF W] (j : EndEmb M W)
  (hR : j (Rl M) = Rl W) (hAD : AD W) {κ ν x X : M}

include hR hAD

/-- The subsets of a well-orderable set of the submodel that is an image of the reals there belong
to the submodel, by the Coding Lemma. -/
theorem exists_eq_of_subset_wo (hX : WellOrderable X) (hI : IsImR X) {S : W} (hS : S ⊆ j X) :
    ∃ S', S' ⊆ X ∧ j S' = S := by
  obtain ⟨θ', hθ'⟩ := exists_isTheta (V := M)
  obtain ⟨α, hα, h1⟩ := sizeLt_theta hθ' hX fun _ => hI
  have h0 : α ≠ ∅ := fun h0 => by
    obtain ⟨g, hg, -⟩ := hI
    obtain ⟨f, hf, -⟩ := h1
    exact notMem_empty _ (h0 ▸ hf.app_mem (hg.app_mem (cstR_mem empty_mem_omega)))
  obtain ⟨S', h2, h3⟩ := exists_eq_of_subset_of_isImR hR hAD (hθ'.isOrd.mem hα)
    (hθ'.isImR hα h0) h1 hS
  exact ⟨S', h2, h3.symm⟩

omit hR hAD in
theorem isSys_of_map (h : IsSys (j κ) (j ν)) : IsSys κ ν := by
  have hm : ∀ {s}, s ∈ dom ν → j s ∈ dom (j ν) := fun hs => by rw [← j.map_dom, j.mem_iff]; exact hs
  refine ⟨⟨dom ν, ?_, ?_⟩, ?_, fun s k hs hk => ?_, fun s hs => ?_, fun s hs k hk X hX => ?_⟩
  · have := h.isFn
    rwa [← j.map_dom, j.isFn_iff] at this
  · refine j.subset_iff.1 ?_
    rw [j.map_dom, j.map_FinSeq, j.map_omega]
    exact fun s hs => h.mem_FinSeq hs
  · have := h.root
    rwa [← j.map_dom, ← j.map_empty, j.mem_iff] at this
  · have := h.restr (j s) (j k) (hm hs) (by rw [← j.map_dom, j.mem_iff]; exact hk)
    rwa [← j.map_rst, ← j.map_dom, j.mem_iff] at this
  · obtain ⟨h1, h2⟩ := h.ult (j s) (hm hs)
    have hs' : ∀ {Z}, j Z ∈ app (j ν) (j s) ↔ Z ∈ app ν s := by
      intro Z; rw [← j.map_app, j.mem_iff]
    have hF : j (FinSeq κ) = FinSeq (j κ) := j.map_FinSeq κ
    refine ⟨⟨fun Z hZ => j.subset_iff.1 (hF ▸ h1.sub _ (hs'.2 hZ)), fun Z Z' hZ h3 h4 => hs'.1
      (h1.up _ _ (hs'.2 hZ) (j.subset_iff.2 h3) (hF ▸ j.subset_iff.2 h4)),
        fun Z Z' hZ hZ' => hs'.1 ?_,
      fun Z hZ => ?_, fun h3 => h1.ne ?_⟩, hs'.1 ?_⟩
    · rw [j.map_inter]; exact h1.inter _ _ (hs'.2 hZ) (hs'.2 hZ')
    · rw [← hs', ← hs', j.map_sdiff, hF]
      exact h1.dich _ (hF ▸ j.subset_iff.2 hZ)
    · rw [← j.map_empty]; exact hs'.2 h3
    · rwa [j.map_sep (P' := fun u => dom u = dom (j s)) fun u _ => by
        rw [← j.map_dom, ← j.map_dom, j.eq_iff], hF]
  · have h1 := h.coh (j s) (hm hs) (j k) (by rw [← j.map_dom, j.mem_iff]; exact hk) (j X)
      (by rw [← j.map_rst, ← j.map_app, j.mem_iff]; exact hX)
    rw [← j.map_FinSeq, ← j.map_sep (P := fun u => rst u k ∈ X) fun u _ => by
      rw [← j.map_rst, j.mem_iff], ← j.map_app, j.mem_iff] at h1
    exact h1

/-- The set of reals of a system is absolute. -/
theorem mem_SS_map_iff (hκ : IsOrd κ) (hI : IsImR κ) (hν : IsSys (j κ) (j ν)) (_ : x ∈ Rl M) :
    j x ∈ SS (j ν) ↔ x ∈ SS ν := by
  have hν' := isSys_of_map j hν
  have hω : j omega = omega := j.map_omega
  have hωm : ∀ {m}, m ∈ (omega : M) → j m ∈ (omega : W) := fun hm => hω ▸ j.mem_iff.2 hm
  have hωo : WellOrderable (omega : M) := ⟨omega, isOrd_omega, .refl _⟩
  have hκo : WellOrderable κ := ⟨κ, hκ, .refl _⟩
  rw [hν.mem_SS_iff, hν'.mem_SS_iff, ← hR, j.mem_iff]
  refine and_congr_right fun _ => and_congr ?_ ⟨fun h B hB => ?_, fun h B hB => ?_⟩
  · rw [← hω, j.forall_mem]
    exact forall₂_congr fun m _ => by rw [← j.map_rst, ← j.map_dom, j.mem_iff]
  · obtain ⟨t, ht, h1⟩ := h (j B) fun m hm => by
      obtain ⟨m, hm', rfl⟩ := j.mem_map.1 (hω.symm ▸ hm : m ∈ j omega)
      rw [← j.map_rst, ← j.map_app, ← j.map_app, j.mem_iff]; exact hB m hm'
    obtain ⟨t', -, rfl⟩ := exists_eq_of_subset_wo j hR hAD (hωo.prod hκo) (isImR_omega.prod hI)
      (S := t) (by
      rw [j.map_prod, hω]; exact ht.1)
    refine ⟨t', j.isFunc_iff.1 (hω.symm ▸ ht), fun m hm => ?_⟩
    have := h1 _ (hωm hm)
    rwa [← j.map_rst, ← j.map_app, j.mem_iff] at this
  · -- the sequence `B` belongs to the submodel
    have hBs : ∀ {m}, m ∈ (omega : W) → app B m ⊆ FinSeq (j κ) := fun {m} hm =>
      (hν.ult _ (by by_contra h1; exact notMem_empty _ (app_eq_empty_of_notMem h1 ▸ hB m hm))).1.sub
        _ (hB m hm)
    obtain ⟨S', -, hS'⟩ := exists_eq_of_subset_wo j hR hAD (hωo.prod hκo.finSeq)
      (isImR_omega.prod hI.FinSeq)
      (S := sep (prod omega (FinSeq (j κ))) fun q => psnd q ∈ app B (pfst q)) (by
        rw [j.map_prod, hω, j.map_FinSeq]; exact fun q hq => ((mem_sep).1 hq).1)
    have hB' : ∀ m, m ∈ (omega : M) →
        j (app (lam omega fun m => sep (FinSeq κ) fun u => opair m u ∈ S') m) = app B (j m) :=
          fun m hm => by
      rw [app_lam hm, j.map_sep (P' := fun u => opair (j m) u ∈ j S') fun u _ => by
        rw [← j.map_opair, j.mem_iff], hS', j.map_FinSeq]
      refine SetModel.ext fun u => ?_
      rw [mem_sep, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
      exact ⟨fun h => h.2.2, fun h => ⟨hBs (hωm hm) u h, ⟨hωm hm, hBs (hωm hm) u h⟩, h⟩⟩
    obtain ⟨t, ht, h1⟩ := h _ fun m hm => by
      rw [← j.mem_iff, hB' m hm, j.map_app, j.map_rst]; exact hB _ (hωm hm)
    refine ⟨j t, hω ▸ j.isFunc_iff.2 ht, fun m hm => ?_⟩
    obtain ⟨m, hm', rfl⟩ := j.mem_map.1 (hω.symm ▸ hm : m ∈ j omega)
    rw [← hB' m hm', ← j.map_rst, j.mem_iff]; exact h1 m hm'

end Transfer

/-! ### Homogeneity systems with a support below `Θ` are coded by sets of reals -/

section Code

variable {W : Type u} [L.Structure W] [IsZF W] {θ κ ν : W}

/-- **The code of a homogeneity system.** Assume `AD`. A homogeneity system `ν` with a support below
`Θ` belongs to every model `L(F, ℝ)` that contains a certain set of reals, and it is a homogeneity
system for the same set there. -/
theorem exists_code_of_isHomog (hAD : AD W) (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hν : IsHomog omega omega κ ν) :
    ∃ B, B ⊆ Rl W ∧ ∀ F, F ⊆ Rl W → InL (opair F (Rl W)) B →
      ∃ κ' ν' : classSub (InL (opair F (Rl W))), InL.emb _ κ' = κ ∧ InL.emb _ ν' = ν ∧ IsImR κ' ∧
        IsHomog omega omega κ' ν' ∧ InL.emb _ (homS omega ν') = homS omega ν := by
  have hκO := hθ.isOrd.mem hκ
  have hκ0 := ne_empty_of_isHomog hν
  have hκI := hθ.isImR hκ hκ0
  obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm hκO).1 hκI
  -- a surjection of the reals onto the power set, in the model of the norm
  have hR₁ := InL.emb_Rl (nmR g)
  have hAD₁ : AD (classSub (InL (opair (nmR g) (Rl W)))) :=
    EndEmb.ad (InL.emb _) (fun _ hx => InL.exists_real _ hx) hAD
  obtain ⟨g₁, κ₁, hg₁, hκ₁, -⟩ := exists_isNm_of_submodel hR₁ hg (R := InL.set (nmR g)) rfl
  obtain ⟨θ₁, hθ₁⟩ := exists_isTheta (V := classSub (InL (opair (nmR g) (Rl W))))
  obtain ⟨h₁, hh₁, hs₁⟩ := hAD₁.isImR_power_FinSeq hθ₁ (hg₁.mem_theta hθ₁)
  obtain ⟨h, hh⟩ : ∃ h, h = InL.emb _ h₁ := ⟨_, rfl⟩
  have hhL : InL (opair (nmR g) (Rl W)) h := hh ▸ h₁.property
  have hsur : ∀ S, S ⊆ FinSeq κ → ∃ y, y ∈ Rl W ∧ app h y = S := fun S hS => by
    obtain ⟨S', hS', rfl⟩ := exists_eq_of_subset_wo (InL.emb _) hR₁ hAD (X := FinSeq κ₁)
      (WellOrderable.finSeq ⟨κ₁, hg₁.1, .refl _⟩) hg₁.isImR.FinSeq (S := S)
        (by rw [EndEmb.map_FinSeq, hκ₁]; exact hS)
    obtain ⟨y, hy, rfl⟩ := hs₁ S' (mem_power.2 hS')
    exact ⟨InL.emb _ y, (EndEmb.mem_Rl_iff _).2 hy, by rw [hh, EndEmb.map_app]⟩
  obtain ⟨N, hN⟩ : ∃ N, N = sep (Rl W) fun w => app h (SetModel.odd w) ∈ app ν
    (ofCod (app (evn w) ∅)) := ⟨_, rfl⟩
  have hNm : ∀ {s y}, s ∈ FinSeq (omega : W) → y ∈ Rl W → (jn (cstR (cod s)) y ∈ N ↔
    app h y ∈ app ν s) :=
    fun {s y} hs hy => by
      have hc := cstR_mem (cod_mem hs)
      rw [hN, mem_sep, and_iff_right (jn_mem hc hy), evn_jn hc hy, odd_jn hc hy,
        app_cstR empty_mem_omega,
        ofCod_cod hs]
  have hνs : ∀ {s S}, s ∈ FinSeq (omega : W) → S ∈ app ν s → S ⊆ FinSeq κ := fun hs hS =>
    (mem_meas₁.1 (hν.func.app_mem hs)).ult.sub _ hS
  obtain ⟨B, hB, hBs⟩ := exists_tsec 2 (fun n => if n = 0 then nmR g else N) fun n => by
    split_ifs; exacts [nmR_subset g, fun w hw => ((mem_sep).1 (hN ▸ hw)).1]
  refine ⟨B, hB, fun F hF hFB => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = InL.emb (opair F (Rl W)) := ⟨_, rfl⟩
  have hR : j (Rl _) = Rl W := hj ▸ InL.emb_Rl F
  obtain ⟨B', hB'⟩ : ∃ B', j B' = B := ⟨⟨B, hFB⟩, hj ▸ rfl⟩
  have hs : ∀ n, n < 2 → j (tsec n B') = if n = 0 then nmR g else N := fun n hn => by
    rw [map_tsec_of_eq hR, hB', hBs n hn]
  obtain ⟨g', κ', hg', hκ', -⟩ := exists_isNm_of_submodel hR hg (hs 0 (by decide))
  obtain ⟨h', hh'⟩ : ∃ h', j h' = h := by
    have h1 : InL (opair F (Rl W)) (nmR g) := by
      have := (tsec 0 B').property
      rwa [show ((tsec 0 B' : classSub (InL (opair F (Rl W)))) : W) = nmR g from by
        have := hs 0 (by decide); rw [hj] at this; exact this] at this
    exact ⟨⟨h, InL.trans (InL.opair_mem h1 (inL_right _ _)) hhL⟩, hj ▸ rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = tsec 1 B' := ⟨_, rfl⟩
  have hjN : j N' = N := by rw [hN', hs 1 (by decide)]; rfl
  obtain ⟨ν', hν'⟩ : ∃ ν', ν' = lam (FinSeq omega) fun s =>
    repl (sep (Rl _) fun y => jn (cstR (cod s)) y ∈ N') (app h') := ⟨_, rfl⟩
  have hjc : ∀ s, j (cstR (cod s)) = cstR (cod (j s)) := fun s => by
    rw [j.map_cstR, cod, j.map_encn, j.map_dom]; rfl
  have hjν : j ν' = ν := by
    have h1 : j ν' = lam (FinSeq omega) fun s => repl (sep (Rl W) fun y => jn (cstR (cod s)) y ∈ N)
      (app h) := by
      rw [hν', j.map_lam (F' := fun s => repl (sep (Rl W) fun y => jn (cstR (cod s)) y ∈ N) (app h))
        fun s hs => by
        rw [j.map_repl (F' := app h) fun y _ => by rw [j.map_app, hh'],
          j.map_sep (P' := fun y => jn (cstR (cod (j s))) y ∈ N) fun y hy => by
            rw [← hjN, ← hjc, ← j.map_jn (cstR_mem (cod_mem hs)) hy, j.mem_iff], hR], j.map_FinSeq,
              j.map_omega]
    rw [h1]
    refine IsFn.ext (isFn_lam _) hν.func.isFn fun s hs => ?_
    rw [app_lam hs]
    refine SetModel.ext fun S => (mem_repl).trans ⟨?_, fun hS => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy, h2⟩ := (mem_sep).1 hy
      exact (hNm hs hy).1 h2
    · obtain ⟨y, hy, rfl⟩ := hsur S (hνs hs hS)
      exact ⟨y, (mem_sep).2 ⟨hy, (hNm hs hy).2 hS⟩, rfl⟩
  have hAD' : AD (classSub (InL (opair F (Rl W)))) :=
    EndEmb.ad (InL.emb _) (fun _ hx => InL.exists_real _ hx) hAD
  obtain ⟨h2, h3⟩ := isSys_of_isHomog hν
  rw [← hjν, ← hκ'] at h2
  have hH : IsHomog omega omega κ' ν' := isHomog_of_isSys hAD' (isSys_of_map j h2)
    (by rw [hν', (isFn_lam _).dom_eq])
  refine ⟨κ', ν', hj ▸ hκ', hj ▸ hjν, hg'.isImR, hH, ?_⟩
  rw [← hj]
  refine (j.eq_of fun x => ?_)
  constructor
  · intro hx
    have hxR : x ∈ Rl W := mem_Rl.2 (mem_homS.1 hx).1
    rw [← hR] at hxR
    obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hxR
    refine ⟨x, (mem_SS_iff_homS hH).1 ((mem_SS_map_iff j hR hAD hg'.1 hg'.isImR h2 hx').1 ?_), rfl⟩
    rw [hjν]; exact (mem_SS_iff_homS hν).2 hx
  · rintro ⟨x, hx, rfl⟩
    have h4 := (mem_SS_map_iff j hR hAD hg'.1 hg'.isImR h2 (mem_Rl.2 (mem_homS.1 hx).1)).2
      ((mem_SS_iff_homS hH).2 hx)
    rw [hjν] at h4
    exact (mem_SS_iff_homS hν).1 h4

end Code

/-! ### The passage to `L(F, ℝ)` -/

section Inner

variable {W : Type u} [L.Structure W] [IsZF W] {A B C p x θ κ ν : W}

/-- The truth of a formula about reals in `(HC, ∈, A, B)` is absolute for a transitive submodel with
the same reals. -/
theorem hCSatR_map_iff {M : Type u} [L.Structure M] [IsZF M] (j : EndEmb M W) (hR : j (Rl M) = Rl W)
    (φ : (LP 2).BoundedFormula Empty 1) {A D y : M} : HCSatR ![j A, j D] φ ![j y] ↔
      HCSatR ![A, D] φ ![y] := by
  have hR' : ∀ r, r ∈ Rl W → ∃ x, j x = r := fun r hr => by
    rw [← hR] at hr; obtain ⟨x, -, h⟩ := j.mem_map.1 hr; exact ⟨x, h.symm⟩
  have hAB : ∀ (i : Fin 2) x, IsHC x → (j x ∈ (![j A, j D] : Fin 2 → W) i ↔
    x ∈ (![A, D] : Fin 2 → M) i) := fun i x _ => by
    fin_cases i <;> exact j.mem_iff
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨z, hzc, hz⟩ := j.exists_of_isHC hR' (c 0).2
    have hz0 : z = y := j.inj (hz.trans (hc 0))
    refine ⟨fun _ => ⟨z, hzc⟩, fun i => by fin_cases i; exact hz0, ?_⟩
    exact (HCSat.iff_of_emb j hR' hAB φ _ c fun i => by fin_cases i; exact hz.symm).2 h
  · rintro ⟨c, hc, h⟩
    refine ⟨fun _ => ⟨j (c 0).1, (j.isHC_iff hR').2 (c 0).2⟩, fun i => by
      fin_cases i; exact congrArg j (hc 0), ?_⟩
    exact (HCSat.iff_of_emb j hR' hAB φ c _ fun i => by fin_cases i; rfl).1 h

/-- The set `B` of reals codes the set `A` of reals and the parameter `p`: every model `L(F, ℝ)`
that contains `B` contains `A` and `p`, and there `A` is given by stages with parameter `p`. -/
def IsStgCode (A p B : W) : Prop := B ⊆ Rl W ∧ ∀ F, F ⊆ Rl W → InL (opair F (Rl W)) B →
  ∃ A' p' : classSub (InL (opair F (Rl W))), InL.emb _ A' = A ∧ InL.emb _ p' = p ∧ IsStgSet A' p'

theorem isStgCode_empty (hAD : AD W) (hdc : DCon (Rl W)) : IsStgCode (∅ : W) ∅ ∅ :=
  ⟨fun _ hx => (notMem_empty _ hx).elim, fun F _ _ => ⟨∅, ∅, EndEmb.map_empty _, EndEmb.map_empty _,
    isStgSet_empty (EndEmb.ad (InL.emb _) (fun _ hx => InL.exists_real _ hx) hAD)
      (EndEmb.dcon_Rl_of_eq (InL.emb _) (InL.emb_Rl F) hdc) _⟩⟩

theorem exists_isStgCode_homS (hAD : AD W) (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hν : IsHomog omega omega κ ν) :
    ∃ B, IsStgCode (homS omega ν) ν B := by
  obtain ⟨B, hB, h⟩ := exists_code_of_isHomog hAD hθ hκ hν
  refine ⟨B, hB, fun F hF hFB => ?_⟩
  obtain ⟨κ', ν', hκ', hν', hI, hH, h1⟩ := h F hF hFB
  refine ⟨_, ν', h1, hν', isStgSet_homS (fun θ' hθ' => hθ'.mem_of_isImR ?_ hI) hH⟩
  rw [← (InL.emb _).isOrd_iff, hκ']; exact hθ.isOrd.mem hκ

/-- **The tree for a formula, in an inner model.** Assume `AD` and dependent choice for the reals,
and let `B` be a code of the set `A` of reals and the parameter `p`. Suppose that
`(HC, ∈, A, C) ⊨ φ[x]` for a Suslin and co-Suslin set `C`. There are a set `G` of reals, a tree `T`
on some `ω × δ` that is ordinal definable from `p` in `L(G, ℝ)`, and an image `F` of the reals, such
that `x ∈ p[T]` and every `y ∈ p[T]` has a set `D ∈ F` of reals with `(HC, ∈, A, D) ⊨ φ[y]`. If
`x = 0`, then `(HC, ∈, A, D) ⊨ φ[x]` for a set `D` of reals that is ordinal definable from `p` in
`L(G, ℝ)`. -/
theorem exists_innerTree (hAD : AD W) (hdc : DCon (Rl W)) (hB : IsStgCode A p B)
    (φ : (LP 2).BoundedFormula Empty 1) (hC : SCS C) (hx : x ∈ Rl W) (h : HCSatR ![A, C] φ ![x]) :
    ∃ G δ T F : W, G ⊆ Rl W ∧ IsOrd δ ∧ IsTreeOn T δ ∧ ODIn G p T ∧ IsImR F ∧ x ∈ proj T δ ∧
      (∀ y, y ∈ proj T δ → ∃ D, D ∈ F ∧ D ⊆ Rl W ∧ HCSatR ![A, D] φ ![y]) ∧
      (x = cstR ∅ → ∃ D, D ⊆ Rl W ∧ ODIn G p D ∧ HCSatR ![A, D] φ ![x]) := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  obtain ⟨κ, ν, hκ, hν, rfl⟩ := hC.exists_isHomog hAD hdc hθ
  obtain ⟨B', hB', h1⟩ := exists_code_of_isHomog hAD hθ hκ hν
  obtain ⟨G, hG, hGs⟩ := exists_tsec 2 (fun n => if n = 0 then B else B') fun n => by
    split_ifs; exacts [hB.1, hB']
  obtain ⟨j, hj⟩ : ∃ j, j = InL.emb (opair G (Rl W)) := ⟨_, rfl⟩
  have hR : j (Rl _) = Rl W := hj ▸ InL.emb_Rl G
  have hs : ∀ n, n < 2 → InL (opair G (Rl W)) (if n = 0 then B else B') := fun n hn => by
    have h2 := (tsec n (InL.set G)).property
    have h3 := map_tsec_of_eq (InL.emb_Rl G) n (InL.set G)
    rw [show InL.emb (opair G (Rl W)) (InL.set G) = G from rfl, hGs n hn] at h3
    rw [← h3]; exact h2
  obtain ⟨A', p', hA', hp', hS⟩ := hB.2 G hG (hs 0 (by decide))
  obtain ⟨κ', ν', hκ', hν', hI, hH, h2⟩ := h1 G hG (hs 1 (by decide))
  rw [← hj] at hA' hp' hκ' h2
  have hADM : AD (classSub (InL (opair G (Rl W)))) :=
    EndEmb.ad (InL.emb _) (fun _ hx => InL.exists_real _ hx) hAD
  have hdcM : DCon (Rl (classSub (InL (opair G (Rl W))))) :=
    EndEmb.dcon_Rl_of_eq (InL.emb _) (InL.emb_Rl G) hdc
  obtain ⟨θ', hθ'⟩ := exists_isTheta (V := classSub (InL (opair G (Rl W))))
  have hκO : IsOrd κ' := by rw [← j.isOrd_iff, hκ']; exact hθ.isOrd.mem hκ
  rw [← hR] at hx
  obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hx
  rw [← hA', ← h2, hCSatR_map_iff j hR] at h
  obtain ⟨δ, T, F, hδ, hT, hTo, hF, hxT, h4, h5⟩ := exists_tree_of_scs hADM hdcM (G := InL.set G)
    ((InL.emb _).subset_iff.1 (Eq.mpr (congrArg (G ⊆ ·) (InL.emb_Rl G)) hG))
      (InL.forall_set G) hθ' hS φ
    (hθ'.mem_of_isImR hκO hI) hH hx' h
  have hod : ∀ {z}, IsOD p' z → ODIn G p (j z) := fun {z} hz =>
    ⟨p', z, by rw [hj] at hp'; exact hp', by rw [hj]; rfl, hz⟩
  have hsub : ∀ {D}, D ⊆ Rl _ → j D ⊆ Rl W := fun {D} hD => by
    have h := j.subset_iff.2 hD
    intro z hz
    have := h z hz
    rwa [hR] at this
  refine ⟨G, j δ, j T, j F, hG, j.isOrd_iff.2 hδ, j.isTreeOn hT, hod hTo, j.isImR hR hF, ?_,
    fun y hy => ?_, fun h0 => ?_⟩
  · rw [← j.map_proj hR hT hδ]; exact j.mem_iff.2 hxT
  · rw [← j.map_proj hR hT hδ] at hy
    obtain ⟨y, hy', rfl⟩ := j.mem_map.1 hy
    obtain ⟨D, hD, hD', h6⟩ := h4 y hy'
    refine ⟨j D, j.mem_iff.2 hD, hsub hD', ?_⟩
    rw [← hA', hCSatR_map_iff j hR]; exact h6
  · obtain ⟨D, hD, hDo, h6⟩ := h5 (by
      rw [← j.map_empty, ← j.map_cstR] at h0
      rw [j.inj h0]; exact .of_empty (.op₁ (F := fun _ x => cstR x) (by prove_up) .empty))
    refine ⟨j D, hsub hD, hod hDo, ?_⟩
    rw [← hA', hCSatR_map_iff j hR]; exact h6

end Inner

end DerivedModel
