module

public import DerivedModel.Section2.WeakHomogeneity
public import DerivedModel.Section2.ClosureMeasures
public import DerivedModel.Section3.Defs
public import DerivedModel.Section3.MartinSteelFamilies

/-!
# Weak homogeneity systems as systems of the construction of Martin and Steel

Let `T` be a tree on `Y × Z` that is weakly homogeneous via `μ`, and let `d : S → Y` be a bijection
from a set `S`. This file gives the system of measures `ν`, the predecessor function `l` and the
relation `Γ` to which the construction of Martin and Steel is applied.

* `prdI Z μ s`: for `s ≠ ∅` the number `i < dom s` such that `μ_{s ↾ i}` is the projection of `μ_s`
  whose dimension is smaller by one. `IsWHomog.prdI_spec`, `IsWHomog.eq_prdI`.
* `sysN S d μ`, `sysL S Z d μ`: the measures `μ_{d ∘ t}` and the predecessors, for `t ∈ S^{<ω}`.
* `sysΓ S Z d T`: the triples `(t, (f, g))` with `f ∈ T_{(d ∘ t) ↾ dom f}` and `g = f ↾ k`,
  `dom f = k + 1`. It depends on `T` and not on `μ`.
* `sysN_cpl`, `sysN_prj`, `sysN_ne`: the hypotheses of `exists_homSys_family` on the measures.
* `exists_ranks_sysΓ`: if `x ∉ p[T]`, the section at `x` has ranks below every ordinal that does not
  inject into `Z^{<ω}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Composition of a function with a finite sequence -/

section Seq

variable [IsZF V] {S Y D f d s t x k i : V}

theorem app_cmpS (hs : IsFunc s D S) (hi : i ∈ D) : app (cmp f s) i = app f (app s i) :=
  app_lam (F := fun i => app f (app s i)) (hs.dom_eq.symm ▸ hi)

theorem isFn_cmpS (hs : IsFunc s D S) : IsFn (cmp f s) D := hs.dom_eq ▸ isFn_lam _

theorem isFunc_cmpS (hs : IsFunc s D S) (hf : IsFunc f S Y) : IsFunc (cmp f s) D Y :=
  (isFn_cmpS hs).isFunc fun i hi => by rw [app_cmpS hs hi]; exact hf.app_mem (hs.app_mem hi)

theorem cmpS_mem (hs : s ∈ FinSeq S) (hf : IsFunc f S Y) : cmp f s ∈ FinSeq Y :=
  mem_FinSeq.2 ⟨_, dom_mem_omega hs, isFunc_cmpS (isFunc_of_mem_FinSeq hs) hf⟩

theorem dom_cmpS (s : V) : dom (cmp f s) = dom s := (isFn_lam _).dom_eq

theorem rst_cmpS (hs : IsFunc s D S) (hk : k ⊆ D) : rst (cmp f s) k = cmp f (rst s k) :=
  ((isFn_cmpS hs).rst hk).ext (isFn_cmpS (hs.rst hk)) fun i hi => by
    rw [(isFn_cmpS hs).app_rst hk hi, app_cmpS hs (hk i hi), app_cmpS (hs.rst hk) hi,
      hs.app_rst hk hi]

theorem cmpS_cmpS (hs : IsFunc s D S) (hf : IsFunc f S Y) (hd : ∀ a, a ∈ S → app d (app f a) = a) :
    cmp d (cmp f s) = s :=
  (isFn_cmpS (isFunc_cmpS hs hf)).ext hs.isFn fun i hi => by
    rw [app_cmpS (isFunc_cmpS hs hf) hi, app_cmpS hs hi, hd _ (hs.app_mem hi)]

theorem cmpS_empty : cmp f ∅ = (∅ : V) := by
  have h := isFn_cmpS (f := f) (mem_FinSeq_dom (empty_mem_FinSeq (∅ : V))).2
  refine eq_empty_iff.2 fun p hp => ?_
  obtain ⟨i, y, hi, -, -⟩ := mem_prod.1 (h.1 p hp)
  rw [dom_empty] at hi; exact notMem_empty _ hi

theorem subset_of_mem_succ_dom (hs : s ∈ FinSeq S) (hk : k ∈ succ (dom s)) : k ⊆ dom s := by
  rcases mem_succ.1 hk with h | rfl
  exacts [subset_of_mem_omega (dom_mem_omega hs) h, Subset.refl _]

/-- For `k ≥ dom s` the restriction `s ↾ k` is `s`. -/
theorem rst_eq_self_of_subset (hs : s ∈ FinSeq S) (hk : dom s ⊆ k) : rst s k = s :=
  rst_of_dom_subset (isFunc_of_mem_FinSeq hs) hk

end Seq

/-! ### The predecessor -/

/-- The index `i < dom s` for which `μ_{s ↾ i}` is the projection of `μ_s` whose dimension is smaller by
one. -/
noncomputable def prdI [IsZF V] (Z μ s : V) : V := sUnion (sep (dom s) fun i =>
  Projects Z (app μ s) (app μ (rst s i)) ∧
    ∃ k, IsDim Z (app μ (rst s i)) k ∧ IsDim Z (app μ s) (succ k))

@[defn] protected theorem DT.prdI [IsZF V] {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => prdI (f c) (g c) (h c) := by unfold DerivedModel.prdI; prove_def

section Weak

variable [IsZF V] {κ δ δ' Y Z T μ μ' s t x i j k m S d f g X : V}

theorem prdI_congr (h0 : app μ s = app μ' s)
    (h : ∀ i, i ∈ dom s → app μ (rst s i) = app μ' (rst s i)) : prdI Z μ s = prdI Z μ' s := by
  rw [prdI, prdI]
  refine congrArg sUnion (SetModel.ext fun i => ?_)
  rw [mem_sep, mem_sep]
  exact and_congr_right fun hi => by rw [h0, h i hi]

/-- The restrictions of `s` are determined by their measures. -/
theorem IsWHomog.rst_inj (h : IsWHomog κ Y Z μ) (hs : s ∈ FinSeq Y) (hi : i ∈ succ (dom s))
    (hj : j ∈ succ (dom s)) (e : app μ (rst s i) = app μ (rst s j)) : i = j := by
  obtain ⟨h1, h2⟩ := rst_mem_FinSeq hs hi
  obtain ⟨h3, h4⟩ := rst_mem_FinSeq hs hj
  rw [← h2, ← h4, h.inj.2 _ _ h1 h3 e]

/-- The measure at the empty sequence has dimension `0`. -/
theorem IsWHomog.isDim_empty (h : IsWHomog κ Y Z μ) : IsDim Z (app μ ∅) ∅ := by
  obtain ⟨n, hn, h1⟩ := h.dim _ (empty_mem_FinSeq Y)
  rw [dom_empty] at hn
  rwa [eq_empty_iff.2 fun z hz => notMem_empty z (hn z hz)] at h1

theorem IsWHomog.app_empty (h : IsWHomog κ Y Z μ) : app μ ∅ = prin (FinSeq Z) ∅ :=
  (isDim_zero_iff (h.app_mem (empty_mem_FinSeq Y)).ult).1 h.isDim_empty

/-- Only the empty sequence has a measure of dimension `0`. -/
theorem IsWHomog.eq_empty_of_dim (h : IsWHomog κ Y Z μ) (hs : s ∈ FinSeq Y)
    (hd : IsDim Z (app μ s) ∅) : s = ∅ :=
  h.inj.2 _ _ hs (empty_mem_FinSeq Y)
    (((isDim_zero_iff (h.app_mem hs).ult).1 hd).trans h.app_empty.symm)

/-- **The predecessor.** For `s ≠ ∅` the number `i = prdI Z μ s` is less than `dom s`, and `μ_s` projects
to `μ_{s ↾ i}`, whose dimension is smaller by one. -/
theorem IsWHomog.prdI_spec (h : IsWHomog κ Y Z μ) (hs : s ∈ FinSeq Y) (hs0 : s ≠ ∅) :
    prdI Z μ s ∈ dom s ∧ Projects Z (app μ s) (app μ (rst s (prdI Z μ s))) ∧
      ∃ k, IsDim Z (app μ (rst s (prdI Z μ s))) k ∧ IsDim Z (app μ s) (succ k) := by
  have hU := (h.app_mem hs).ult
  have hdω := dom_mem_omega hs
  obtain ⟨n, hn, h1⟩ := h.dim s hs
  rcases omega_cases h1.1 with rfl | ⟨k, hk, rfl⟩
  · exact (hs0 (h.eq_empty_of_dim hs h1)).elim
  have hP := projects_mprj hU h1 hk (subset_succ k)
  have hD := isDim_mprj hU h1 hk (subset_succ k)
  obtain ⟨i, hi, e⟩ := h.proj s _ hs (mem_meas₁.2 ((h.app_mem hs).mprj hk)) hP
  have hid : i ∈ dom s := by
    rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hdω) with h2 | h2
    · exact h2
    · rw [rst_eq_self_of_subset hs h2] at e
      rw [← e] at hD
      have h3 : k ∈ succ k := mem_succ.2 (.inr rfl)
      rw [← hD.unique hU h1] at h3
      exact (mem_irrefl k h3).elim
  have hset : sep (dom s) (fun i => Projects Z (app μ s) (app μ (rst s i)) ∧
      ∃ k, IsDim Z (app μ (rst s i)) k ∧ IsDim Z (app μ s) (succ k)) = upair i i := by
    refine SetModel.ext fun j => ?_
    rw [mem_sep, mem_upair, or_self]
    constructor
    · rintro ⟨hj, h2, k', h3, h4⟩
      obtain rfl : k = k' := succ_inj (h1.unique hU h4)
      have hj' := (rst_mem_FinSeq hs (mem_succ.2 (.inl hj))).1
      refine h.rst_inj hs (mem_succ.2 (.inl hj)) (mem_succ.2 (.inl hid)) ?_
      rw [e]; exact h2.eq_mprj hU (h.app_mem hj').ult h3
    · rintro rfl
      exact ⟨hid, e ▸ hP, k, e ▸ hD, h1⟩
  have hp : prdI Z μ s = i := by
    rw [prdI, hset]
    refine SetModel.ext fun z => ?_
    rw [mem_sUnion]
    exact ⟨fun ⟨y, hy, hz⟩ => by simp at hy; exact hy ▸ hz, fun hz => ⟨i, by simp, hz⟩⟩
  rw [hp]
  exact ⟨hid, e ▸ hP, k, e ▸ hD, h1⟩

/-- The predecessor is the only index with its properties. -/
theorem IsWHomog.eq_prdI (h : IsWHomog κ Y Z μ) (hs : s ∈ FinSeq Y) (hi : i ∈ dom s)
    (hp : Projects Z (app μ s) (app μ (rst s i))) (hd : IsDim Z (app μ (rst s i)) k)
    (hd' : IsDim Z (app μ s) (succ k)) : i = prdI Z μ s := by
  have hU := (h.app_mem hs).ult
  have hs0 : s ≠ ∅ := fun e => by rw [e, dom_empty] at hi; exact notMem_empty _ hi
  obtain ⟨h1, h2, k', h3, h4⟩ := h.prdI_spec hs hs0
  obtain rfl : k = k' := succ_inj (hd'.unique hU h4)
  have hi' := mem_succ.2 (Or.inl (b := i = dom s) hi)
  have h1' := mem_succ.2 (Or.inl (b := prdI Z μ s = dom s) h1)
  exact h.rst_inj hs hi' h1' (hp.unique hU (h.app_mem (rst_mem_FinSeq hs hi').1).ult
    (h.app_mem (rst_mem_FinSeq hs h1').1).ult h2 hd h3)

/-- If `T` is weakly homogeneous via `μ`, then `μ_s` concentrates on `T_{s ↾ n}` for the dimension `n`
of `μ_s`. -/
theorem IsWHVia.sect_mem (h : IsWHVia κ Y Z T μ) (hs : s ∈ FinSeq Y) (hn : IsDim Z (app μ s) m) :
    sect Z T (rst s m) ∈ app μ s := by
  have hU := (h.sys.app_mem hs).ult
  obtain ⟨k, hk, h1⟩ := h.large s hs
  obtain ⟨t, ht⟩ := ae_exists hU (P := fun t => t ∈ sect Z T (rst s k) ∧ t ∈ pw Z m)
    (ae_and hU ((mem_iff_ae sect_subset).1 h1) ((mem_iff_ae pw_subset).1 hn.2))
  have h2 := h.tree.sect_subset_pw _ ht.2.1
  have hd : dom (rst s k) = m := (mem_pw.1 h2).2.symm.trans (mem_pw.1 ht.2.2).2
  rcases omega_total hk (dom_mem_omega hs) with h3 | h3
  · rw [dom_rst hs h3] at hd; exact hd ▸ h1
  · rw [rst_eq_self_of_subset hs h3] at hd h1
    rwa [← hd, rst_dom_self hs]

/-! ### The system -/

/-- The measures `μ_{d ∘ t}`, for `t ∈ S^{<ω}`. -/
noncomputable def sysN (S d μ : V) : V := lam (FinSeq S) fun t => app μ (cmp d t)

/-- The predecessors `prdI Z μ (d ∘ t)`, for `t ∈ S^{<ω}`. -/
noncomputable def sysL (S Z d μ : V) : V := lam (FinSeq S) fun t => prdI Z μ (cmp d t)

/-- The triples `(t, (f, g))` such that `f ∈ T_{(d ∘ t) ↾ (k + 1)}` has length `k + 1` and `g = f ↾ k`. -/
noncomputable def sysΓ (S Z d T : V) : V :=
  sep (prod (FinSeq S) (prod (FinSeq Z) (FinSeq Z))) fun p => ∃ k, k ∈ (omega : V) ∧
    dom (pfst (psnd p)) = succ k ∧ psnd (psnd p) = rst (pfst (psnd p)) k ∧
      opair (rst (cmp d (pfst p)) (succ k)) (pfst (psnd p)) ∈ T

@[defn] protected theorem DT.sysN {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => sysN (f c) (g c) (h c) := by unfold DerivedModel.sysN; prove_def

@[defn] protected theorem DT.sysL {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => sysL (f c) (g c) (h c) (k c) := by
  unfold DerivedModel.sysL; prove_def

theorem app_sysN (ht : t ∈ FinSeq S) : app (sysN S d μ) t = app μ (cmp d t) :=
  app_lam (F := fun t => app μ (cmp d t)) ht

theorem app_sysL (ht : t ∈ FinSeq S) : app (sysL S Z d μ) t = prdI Z μ (cmp d t) :=
  app_lam (F := fun t => prdI Z μ (cmp d t)) ht

theorem mem_sysΓ : opair t (opair f g) ∈ sysΓ S Z d T ↔ t ∈ FinSeq S ∧ f ∈ FinSeq Z ∧
    ∃ k, k ∈ (omega : V) ∧ dom f = succ k ∧ g = rst f k ∧
      opair (rst (cmp d t) (succ k)) f ∈ T := by
  rw [sysΓ, mem_sep, opair_mem_prod, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, k, hk, h3, h4, h5⟩
    refine ⟨⟨h1, h2, ?_⟩, k, hk, h3, h4, h5⟩
    rw [h4]; exact (rst_mem_FinSeq h2 (h3 ▸ mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))).1

section Hyp

theorem cmp_rst_sys (ht : t ∈ FinSeq S) (hk : k ∈ succ (dom t)) :
    cmp d (rst t k) = rst (cmp d t) k :=
  (rst_cmpS (isFunc_of_mem_FinSeq ht) (subset_of_mem_succ_dom ht hk)).symm

theorem cmp_ne_empty (hs0 : dom t ≠ ∅) : cmp d t ≠ ∅ := fun e => hs0 (by
  rw [← dom_cmpS (f := d), e, dom_empty])

theorem sysN_empty (h : IsWHVia κ Y Z T μ) : app (sysN S d μ) ∅ = prin (FinSeq Z) ∅ := by
  rw [app_sysN (empty_mem_FinSeq S), cmpS_empty, h.sys.app_empty]

variable (h : IsWHVia κ Y Z T μ) (hd : IsFunc d S Y)

include h hd

theorem sysL_mem (ht : t ∈ FinSeq S) (hs0 : dom t ≠ ∅) : app (sysL S Z d μ) t ∈ dom t := by
  rw [app_sysL ht]
  have h1 := (h.sys.prdI_spec (cmpS_mem ht hd) (cmp_ne_empty hs0)).1
  rwa [dom_cmpS] at h1

theorem sysN_prj (ht : t ∈ FinSeq S) (hs0 : dom t ≠ ∅) :
    PrjM (app (sysN S d μ) t) (app (sysN S d μ) (rst t (app (sysL S Z d μ) t)))
      (sysΓ S Z d T) t := fun X hX => by
  have hl := sysL_mem h hd ht hs0
  have hl' := mem_succ.2 (Or.inl (b := app (sysL S Z d μ) t = dom t) hl)
  rw [app_sysN (rst_mem_FinSeq ht hl').1, cmp_rst_sys ht hl', app_sysL ht] at hX
  have hs := cmpS_mem ht hd
  obtain ⟨h1, h2, k, h3, h4⟩ := h.sys.prdI_spec hs (cmp_ne_empty hs0)
  have hU := (h.sys.app_mem hs).ult
  have hU' := (h.sys.app_mem (rst_mem_FinSeq hs (mem_succ.2 (.inl h1))).1).ult
  have h5 := (h2.mem_iff hU hU' h3 (hU'.sub _ hX)).1 hX
  have h6 := h.sect_mem hs h4
  rw [app_sysN ht]
  refine ⟨_, ae_and hU ((mem_iff_ae sect_subset).1 h6) h5, fun f hf => ?_⟩
  obtain ⟨hf1, hf2, hf3⟩ := (mem_sep).1 hf
  refine ⟨rst f k, hf3, gmW_iff.2 (mem_sysΓ.2 ⟨ht, hf1, k, h3.1, ?_, rfl, (mem_sect.1 hf2).2⟩)⟩
  have h7 := (mem_pw.1 (h.tree.sect_subset_pw _ hf2)).2
  obtain ⟨n, hn, h8⟩ := h.sys.dim _ hs
  obtain rfl := h8.unique hU h4
  rwa [dom_rst hs hn] at h7

theorem sysN_ne (ht : t ∈ FinSeq S) (hX : X ∈ app (sysN S d μ) t) :
    (∃ f, f ∈ X) ∧ X ⊆ FinSeq Z := by
  rw [app_sysN ht] at hX
  have hU := (h.sys.app_mem (cmpS_mem ht hd)).ult
  exact ⟨hU.nonempty hX, hU.sub _ hX⟩

end Hyp

end Weak

section Ranks

variable [IsZFC V] {κ δ δ' Y Z T μ s t x i j k m S d f g X σ : V}

/-- The measures are complete for partitions into `V_δ` pieces. -/
theorem sysN_cpl (h : IsWHVia δ' Y Z T μ) (hd : IsFunc d S Y) (hδ : IsInacc δ) (hδ' : IsPlus δ δ')
    (ht : t ∈ FinSeq S) (hX : X ∈ app (sysN S d μ) t) {F : V} (hF : IsFunc F X (Vs δ)) :
    ∃ a, a ∈ Vs δ ∧ ∃ X', X' ∈ app (sysN S d μ) t ∧ ∀ f, f ∈ X' → f ∈ X ∧ a = app F f := by
  rw [app_sysN ht] at hX ⊢
  have hM := h.sys.isMeasOn (cmpS_mem ht hd)
  have hJ : SizeLt (Vs δ) δ' := ⟨δ, hδ'.2.1, hδ.Vs_leC⟩
  obtain ⟨a, ha, h1⟩ := hM.ae_bex' hJ (P := fun a f => f ∈ X ∧ a = app F f)
    (ae_of_mem hM.ult hX fun f hf => ⟨_, hF.app_mem hf, hf, rfl⟩)
  exact ⟨a, ha, _, h1, fun f hf => ((mem_sep).1 hf).2⟩

/-- **Ranks outside of the projection of `T`.** If `d ∘ x ∉ p[T]`, the sections of the sequence `x`
have ranks below each ordinal that does not inject into `Z^{<ω}`. -/
theorem exists_ranks_sysΓ (hT : IsTr Y Z T) (hd : IsFunc d S Y) (hx : IsFunc x omega S)
    (hxT : cmp d x ∉ projM T Y Z) (hσ : IsOrd σ) (hσ' : ¬ σ ≼ᶜ FinSeq Z) {l : V}
    (hl : ∀ k, k ∈ (omega : V) → app l (rst x (succ k)) ∈ (omega : V)) :
    ∃ ρ, RkB (sysΓ S Z d T) (FinSeq Z) l σ x ρ := by
  have hx' := isFunc_cmpS hx hd
  let R : V → V → Prop := fun f g => opair (rst (cmp d x) (dom f)) f ∈ T ∧
    dom g ∈ dom f ∧ g = rst f (dom g)
  have hwf : ¬ ∃ F, IsFunc F omega (FinSeq Z) ∧
      ∀ n, n ∈ (omega : V) → R (app F (succ n)) (app F n) := by
    rintro ⟨F, hF, h1⟩
    have hsub : ∀ n, n ∈ (omega : V) → n ⊆ dom (app F n) := fun n hn => by
      refine omega_induction (P := fun n => n ⊆ dom (app F n)) (by prove_def)
        (fun z hz => (notMem_empty z hz).elim) (fun n hn ih z hz => ?_) hn
      have h2 := (h1 n hn).2.1
      have h3 := (isOrd_of_mem_omega (dom_mem_omega (hF.app_mem (succ_mem_omega hn))))
      rcases mem_succ.1 hz with hz | rfl
      · exact h3.1 _ h2 _ (ih z hz)
      · exact (isOrd_of_mem_omega hn).mem_of_subset_of_mem h3 ih h2
    obtain ⟨f, hf, h2⟩ := exists_branch_of_chain (Z := Z) (c := lam omega fun n => rst (app F n) n)
      fun n hn => by
        have hs := succ_mem_omega hn
        rw [app_lam (F := fun n => rst (app F n) n) hn, app_lam (F := fun n => rst (app F n) n) hs]
        refine ⟨rst_mem_pw (mem_pw_dom (hF.app_mem hn)) hn (hsub n hn), ?_⟩
        rw [(h1 n hn).2.2, rst_rst (hsub n hn), rst_rst (subset_succ n)]
    refine hxT (mem_projM.2 ⟨hx', f, hf, fun n hn => ?_⟩)
    have hs := succ_mem_omega hn
    have h3 := (h1 n hn)
    have h4 : n ⊆ dom (app F (succ n)) := Subset.trans (subset_succ n) (hsub _ hs)
    have h5 := hT.rst_mem h3.1 hn
    rw [rst_rst h4] at h5
    rw [h2 n hn, app_lam (F := fun n => rst (app F n) n) hn, h3.2.2, rst_rst (hsub n hn)]
    exact h5
  obtain ⟨c, hc, hc'⟩ := exists_rank_lt (S := FinSeq Z) (R := R)
    (fun B hB hne => exists_min_of_no_desc hwf (by prove_def) hB hne) hσ hσ' (by prove_def)
  have hρ : ∀ {k}, k ∈ (omega : V) → app (lam omega fun _ => c) k = c := fun hk => app_lam hk
  refine ⟨lam omega fun _ => c, fun k hk f hf => ?_, fun k hk f g h1 _ => ?_⟩
  · rw [hρ hk]; exact hc.app_mem hf
  · rw [hρ (succ_mem_omega hk), hρ (hl k hk)]
    obtain ⟨h2, h3, j, hj, h4, rfl, h5⟩ := mem_sysΓ.1 h1
    have hg := rst_mem_FinSeq h3 (i := j) (h4 ▸ mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))
    refine hc' _ _ hg.1 h3 ⟨?_, ?_, ?_⟩
    · rw [← rst_cmpS hx (mem_omega_subset (succ_mem_omega hk)), rst_rst_inter] at h5
      have h6 := (hT.of_mem h5).2.2
      have h7 : succ k ∩ succ j ⊆ omega := fun z hz =>
        mem_omega_subset (succ_mem_omega hk) z (mem_inter.1 hz).1
      rw [(hx'.rst h7).dom_eq] at h6
      rwa [← h6] at h5
    · rw [hg.2, h4]; exact mem_succ.2 (.inr rfl)
    · rw [hg.2]

end Ranks

end DerivedModel
