module

public import DerivedModel.Section9.Defs
public import DerivedModel.Section8.Remark8_4SDegreesGame
public import DerivedModel.Section8.Remark8_4SPrikry
public import SetModel.HODWoodin.DegreeModels

/-!
# An ultrafilter on the sequences of degrees

Let `D` be a set with an ultrafilter `U_s` for each finite sequence `s` of elements of `D`. A set `C` of
`ω`-sequences is large if there is a function `Φ` with `Φ(s) ∈ U_s` such that each sequence `x` with
`x(k) ∈ Φ(x ↾ k)` for all `k` belongs to `C`. These sets form a filter.

* `trf D U`: this filter.
* `trf_dich`: under `AD_ℝ`, for the degrees relative to `Y` and the cone measure, every set of sequences is large or
  has a large complement.
* `isUltOn_trf`, `ctblCompl_trf`: so the filter is an ultrafilter, and it is closed under countable intersections,
  like every ultrafilter in a model of AD.
* `mem_trf_iff_section`: a set `C` is large if and only if for almost all `d` the set of the sequences `x` with
  `d ⌢ x ∈ C` is large.

The proof of `trf_dich` is by the game in which the players choose reals `x_0, x_1, …` and the `n`-th degree is the
degree of `x_{2n} ⊕ x_{2n+1}`. For a strategy of one of the players, a function `Φ` such that all sequences with
`x(k) ∈ Φ(x ↾ k)` are the sequences of the degrees of plays that follow the strategy is given by
`exists_degree_function`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {C D U Y : V}

/-- The set of the large sets of `ω`-sequences for the ultrafilters `U(s)`. -/
noncomputable def trf (D U : V) : V := sep (power (funcs omega D)) fun C =>
  ∃ Φ, IsFunc Φ (FinSeq D) (power D) ∧ (∀ s, s ∈ FinSeq D → app Φ s ∈ app U s) ∧
    ∀ x, IsFunc x omega D → (∀ k, k ∈ (omega : V) → app x k ∈ app Φ (rst x k)) → x ∈ C

@[defn] protected theorem DT.trf {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => trf (f c) (g c) := by unfold DerivedModel.trf; prove_def

theorem mem_trf : C ∈ trf D U ↔ C ⊆ funcs omega D ∧
    ∃ Φ, IsFunc Φ (FinSeq D) (power D) ∧ (∀ s, s ∈ FinSeq D → app Φ s ∈ app U s) ∧
      ∀ x, IsFunc x omega D → (∀ k, k ∈ (omega : V) → app x k ∈ app Φ (rst x k)) → x ∈ C := by
  rw [trf, mem_sep, mem_power]

/-- The cone measure on the degrees relative to `Y`, for each finite sequence of degrees. -/
noncomputable def cnU (Y : V) : V := lam (FinSeq (𝔻 Y)) fun _ => μD Y

@[defn] protected theorem DT.cnU {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cnU (f c) := by
  unfold DerivedModel.cnU; prove_def

theorem isNodeUlt_cnU (h : AD V) (Y : V) : IsNodeUlt (𝔻 Y) (cnU Y) := fun s hs => by
  rw [cnU, app_lam (F := fun _ => μD Y) hs]; exact h.isUltOn_μD Y

theorem app_cnU {s : V} (hs : s ∈ FinSeq (𝔻 Y)) : app (cnU Y) s = μD Y := app_lam (F := fun _ => μD Y) hs

/-- **The Ramsey property for the degrees.** Under `AD_ℝ` every set of `ω`-sequences of degrees is large or has a
large complement. -/
theorem trf_dich (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hC : C ⊆ funcs omega (𝔻 Y)) :
    C ∈ trf (𝔻 Y) (cnU Y) ∨ funcs omega (𝔻 Y) \ C ∈ trf (𝔻 Y) (cnU Y) := by
  have hA : ∀ w, w ∈ sep (funcs omega (Rl V)) (fun w => dsq Y w ∈ C) ↔ IsFunc w omega (Rl V) ∧ dsq Y w ∈ C :=
    fun w => by rw [mem_sep, mem_funcs]
  rcases hR (sep (funcs omega (Rl V)) fun w => dsq Y w ∈ C) (fun w hw => mem_funcs.2 ((hA w).1 hw).1) with
    ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · obtain ⟨Φ, hΦ, h2, h3⟩ := exists_degree_function (Y := Y) h hdc (.inl rfl) hσ
    refine .inl (mem_trf.2 ⟨hC, Φ, hΦ, fun s hs => app_cnU hs ▸ h2 s hs, fun x hx h4 => ?_⟩)
    obtain ⟨w, hw, h5, rfl⟩ := h3 x hx h4
    exact ((hA w).1 (h1 w hw h5)).2
  · obtain ⟨Φ, hΦ, h2, h3⟩ := exists_degree_function (Y := Y) h hdc (.inr rfl) hσ
    refine .inr (mem_trf.2 ⟨fun x hx => (mem_sdiff.1 hx).1, Φ, hΦ, fun s hs => app_cnU hs ▸ h2 s hs, fun x hx h4 => ?_⟩)
    obtain ⟨w, hw, h5, rfl⟩ := h3 x hx h4
    exact mem_sdiff.2 ⟨mem_funcs.2 hx, fun h6 => (mem_sdiff.1 (h1 w hw h5)).2 ((hA w).2 ⟨hw, h6⟩)⟩

/-- There is a sequence `x` of degrees with `x(k) ∈ Φ(x ↾ k)` for all `k`, by dependent choice. -/
theorem exists_follow (hdc : DCon (Rl V)) {Φ : V} (hΦ : ∀ s, s ∈ FinSeq (𝔻 Y) → app Φ s ∈ μD Y) :
    ∃ x, IsFunc x omega (𝔻 Y) ∧ ∀ k, k ∈ (omega : V) → app x k ∈ app Φ (rst x k) := by
  obtain ⟨x, hx, h1⟩ := (dcon_finSeq_of_isImR hdc (isImR_𝔻 Y)).exists_run (P := fun _ => True)
    (R := fun s d => d ∈ app Φ s) trivial fun s hs _ => by
      obtain ⟨h2, h3⟩ := mem_μD.1 (hΦ s hs)
      obtain ⟨z, -, hz⟩ := h3.exists (isDegree_DY Y)
      exact ⟨_, h2 _ hz, trivial, hz⟩
  exact ⟨x, hx, fun k hk => (h1 k hk).2⟩

/-- Under `AD_ℝ` the large sets of `ω`-sequences of degrees form an ultrafilter. -/
theorem isUltOn_trf (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (Y : V) :
    IsUltOn (funcs omega (𝔻 Y)) (trf (𝔻 Y) (cnU Y)) where
  sub Z hZ := (mem_trf.1 hZ).1
  up Z Z' hZ hZZ' hZ' :=
    let ⟨_, Φ, h1, h2, h3⟩ := mem_trf.1 hZ
    mem_trf.2 ⟨hZ', Φ, h1, h2, fun x hx h4 => hZZ' x (h3 x hx h4)⟩
  inter Z Z' hZ hZ' := by
    obtain ⟨h0, Φ, h1, h2, h3⟩ := mem_trf.1 hZ
    obtain ⟨-, Φ', h1', h2', h3'⟩ := mem_trf.1 hZ'
    have h4 : ∀ s, s ∈ FinSeq (𝔻 Y) →
        app (lam (FinSeq (𝔻 Y)) fun s => app Φ s ∩ app Φ' s) s = app Φ s ∩ app Φ' s := fun s hs => app_lam hs
    refine mem_trf.2 ⟨fun x hx => h0 x (mem_inter.1 hx).1, lam (FinSeq (𝔻 Y)) fun s => app Φ s ∩ app Φ' s,
      (isFn_lam _).isFunc fun s hs => ?_, fun s hs => ?_, fun x hx h5 => ?_⟩
    · rw [h4 s hs]
      exact mem_power.2 fun d hd => mem_power.1 (h1.app_mem hs) d (mem_inter.1 hd).1
    · rw [h4 s hs]
      exact (isNodeUlt_cnU h Y s hs).inter _ _ (h2 s hs) (h2' s hs)
    · have h6 : ∀ k, k ∈ (omega : V) → app x k ∈ app Φ (rst x k) ∧ app x k ∈ app Φ' (rst x k) := fun k hk => by
        have h7 := h5 k hk
        rw [h4 _ (hx.rst_mem_FinSeq hk)] at h7
        exact mem_inter.1 h7
      exact mem_inter.2 ⟨h3 x hx fun k hk => (h6 k hk).1, h3' x hx fun k hk => (h6 k hk).2⟩
  dich Z hZ := trf_dich h hdc hR hZ
  ne h1 := by
    obtain ⟨-, Φ, -, h2, h3⟩ := mem_trf.1 h1
    obtain ⟨x, hx, h4⟩ := exists_follow hdc fun s hs => app_cnU hs ▸ h2 s hs
    exact notMem_empty x (h3 x hx h4)

/-- The ultrafilter is closed under countable intersections. -/
theorem ctblCompl_trf (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (Y : V) :
    CtblCompl (funcs omega (𝔻 Y)) (trf (𝔻 Y) (cnU Y)) :=
  h.ctblCompl (isUltOn_trf h hdc hR Y)

/-- The sequence without its first term. -/
noncomputable def shf (x : V) : V := lam omega fun k => app x (succ k)

@[defn] protected theorem DT.shf {f : (Fin n → V) → V} (hf : DT f) : DT fun c => shf (f c) := by
  unfold DerivedModel.shf; prove_def

/-- The sequence with the first term `d` and the further terms `s(0), s(1), …`, with the domain `a`. -/
noncomputable def pnd (d s a : V) : V := lam a fun k => natRec d (fun j _ => app s j) k

@[defn] protected theorem DT.pnd {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => pnd (f c) (g c) (h c) := by unfold DerivedModel.pnd; prove_def

section Prepend

variable {d s a k x : V}

theorem app_pnd_empty (ha : ∅ ∈ a) : app (pnd d s a) ∅ = d := by
  rw [pnd, app_lam ha]; exact natRec_empty (by prove_def)

theorem app_pnd_succ (hk : k ∈ (omega : V)) (ha : succ k ∈ a) : app (pnd d s a) (succ k) = app s k := by
  rw [pnd, app_lam ha]; exact natRec_succ (H := fun j _ => app s j) (by prove_def) hk

theorem isFn_pnd : IsFn (pnd d s a) a := isFn_lam _

theorem mem_of_succ_mem_succ (hs : s ∈ (omega : V)) (hk : k ∈ (omega : V)) (h : succ k ∈ succ s) : k ∈ s :=
  ((isOrd_of_mem_omega (succ_mem_omega hk)).mem_succ_iff (isOrd_of_mem_omega hs)).1 h k (mem_succ.2 (.inr rfl))

theorem isFunc_pnd (hd : d ∈ D) (hx : IsFunc x omega D) : IsFunc (pnd d x omega) omega D :=
  isFn_pnd.isFunc fun k hk => by
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · rw [app_pnd_empty hk]; exact hd
    · rw [app_pnd_succ hj hk]; exact hx.app_mem hj

theorem pnd_mem_FinSeq (hd : d ∈ D) (hs : s ∈ FinSeq D) : pnd d s (succ (dom s)) ∈ FinSeq D := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
  refine mem_FinSeq.2 ⟨_, succ_mem_omega h1, isFn_pnd.isFunc fun k hk => ?_⟩
  rcases omega_cases (isOrd_omega.trans hk (succ_mem_omega h1)) with rfl | ⟨j, hj, rfl⟩
  · rw [app_pnd_empty hk]; exact hd
  · rw [app_pnd_succ hj hk]
    exact h2.app_mem (mem_of_succ_mem_succ h1 hj hk)

theorem rst_pnd (hd : d ∈ D) (hx : IsFunc x omega D) (hk : k ∈ (omega : V)) :
    rst (pnd d x omega) (succ k) = pnd d (rst x k) (succ (dom (rst x k))) := by
  have h1 := mem_omega_subset (succ_mem_omega hk)
  have h2 := isFunc_pnd hd hx
  have h3 := (hx.rst (mem_omega_subset hk)).dom_eq
  rw [h3]
  refine (h2.rst h1).isFn.ext isFn_pnd fun m hm => ?_
  rw [h2.app_rst h1 hm]
  rcases omega_cases (h1 m hm) with rfl | ⟨j, hj, rfl⟩
  · rw [app_pnd_empty hm, app_pnd_empty empty_mem_omega]
  · rw [app_pnd_succ hj hm, app_pnd_succ hj (succ_mem_omega hj), hx.app_rst (mem_omega_subset hk)
      (mem_of_succ_mem_succ hk hj hm)]

theorem shf_pnd (hx : IsFunc x omega D) : shf (pnd d x omega) = x :=
  (isFn_lam _).ext hx.isFn fun k hk => (app_lam (F := fun k => app (pnd d x omega) (succ k)) hk).trans
    (app_pnd_succ hk (succ_mem_omega hk))

/-- A sequence is determined by its first term and the sequence of the further terms. -/
theorem eq_of_shf_eq {z z' : V} (hz : IsFunc z omega D) (hz' : IsFunc z' omega D) (h0 : app z ∅ = app z' ∅)
    (h1 : shf z = shf z') : z = z' := hz.ext hz' fun k hk => by
  rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
  · exact h0
  · have h2 := congrArg (app · j) h1
    exact (app_lam (F := fun k => app z (succ k)) hj).symm.trans (h2.trans (app_lam (F := fun k => app z' (succ k)) hj))

end Prepend

/-- The set of the sequences `x` with `d ⌢ x ∈ C`. -/
noncomputable def sctD (Y C d : V) : V := sep (funcs omega (𝔻 Y)) fun x => ∃ z, z ∈ C ∧ app z ∅ = d ∧ shf z = x

@[defn] protected theorem DT.sctD {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => sctD (f c) (g c) (h c) := by unfold DerivedModel.sctD; prove_def

/-- Almost all sections of a large set are large. -/
theorem section_mem_of_mem_trf (h : AD V) (hC : C ∈ trf (𝔻 Y) (cnU Y)) :
    sep (𝔻 Y) (fun d => sctD Y C d ∈ trf (𝔻 Y) (cnU Y)) ∈ μD Y := by
  obtain ⟨-, Φ, h1, h2, h3⟩ := mem_trf.1 hC
  have h0 := empty_mem_FinSeq (𝔻 Y)
  refine (h.isUltOn_μD Y).up _ _ (app_cnU h0 ▸ h2 ∅ h0) (fun d hd => ?_) fun d hd => ((mem_sep).1 hd).1
  have hdD : d ∈ 𝔻 Y := mem_power.1 (h1.app_mem h0) d hd
  let Ψ : V := lam (FinSeq (𝔻 Y)) fun s => app Φ (pnd d s (succ (dom s)))
  have hΨ : ∀ s, s ∈ FinSeq (𝔻 Y) → app Ψ s = app Φ (pnd d s (succ (dom s))) := fun s hs => app_lam hs
  refine (mem_sep).2 ⟨hdD, mem_trf.2 ⟨fun x hx => ((mem_sep).1 hx).1, Ψ, (isFn_lam _).isFunc fun s hs => ?_,
    fun s hs => ?_, fun x hx h4 => ?_⟩⟩
  · rw [hΨ s hs]; exact h1.app_mem (pnd_mem_FinSeq hdD hs)
  · have h5 := pnd_mem_FinSeq hdD hs
    rw [hΨ s hs, app_cnU hs, ← app_cnU h5]; exact h2 _ h5
  · refine (mem_sep).2 ⟨mem_funcs.2 hx, pnd d x omega, h3 _ (isFunc_pnd hdD hx) fun k hk => ?_,
      app_pnd_empty empty_mem_omega, shf_pnd hx⟩
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · rw [app_pnd_empty hk, rst_empty]; exact hd
    · have h5 := h4 j hj
      rwa [hΨ _ (hx.rst_mem_FinSeq hj), ← rst_pnd hdD hx hj, ← app_pnd_succ (d := d) hj hk] at h5

/-- **The first term of a sequence.** A set `C` of sequences of degrees is large if and only if for almost all
degrees `d` the set of the sequences `x` with `d ⌢ x ∈ C` is large. -/
theorem mem_trf_iff_section (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hC : C ⊆ funcs omega (𝔻 Y)) :
    C ∈ trf (𝔻 Y) (cnU Y) ↔ sep (𝔻 Y) (fun d => sep (funcs omega (𝔻 Y)) (fun x =>
      ∃ z, z ∈ C ∧ app z ∅ = d ∧ shf z = x) ∈ trf (𝔻 Y) (cnU Y)) ∈ μD Y := by
  change _ ↔ sep (𝔻 Y) (fun d => sctD Y C d ∈ trf (𝔻 Y) (cnU Y)) ∈ μD Y
  refine ⟨section_mem_of_mem_trf h, fun h1 => (trf_dich h hdc hR hC).resolve_right fun h2 => ?_⟩
  -- otherwise some section of `C` and the same section of its complement are both large
  have hU := h.isUltOn_μD Y
  have h3 := hU.inter _ _ h1 (section_mem_of_mem_trf h h2)
  obtain ⟨z, -, h4⟩ := (mem_μD.1 h3).2.exists (isDegree_DY Y)
  obtain ⟨h5, h6⟩ := mem_inter.1 h4
  have hT := isUltOn_trf h hdc hR Y
  refine hT.ne ?_
  convert hT.inter _ _ ((mem_sep).1 h5).2 ((mem_sep).1 h6).2 using 1
  refine (eq_empty_iff.2 fun x hx => ?_).symm
  obtain ⟨h7, h8⟩ := mem_inter.1 hx
  obtain ⟨-, w, hw, h9, h10⟩ := (mem_sep).1 h7
  obtain ⟨-, w', hw', h11, h12⟩ := (mem_sep).1 h8
  obtain ⟨hw₁, hw₂⟩ := mem_sdiff.1 hw'
  exact hw₂ (eq_of_shf_eq (mem_funcs.1 (hC w hw)) (mem_funcs.1 hw₁) (h9.trans h11.symm) (h10.trans h12.symm) ▸ hw)

end DerivedModel
