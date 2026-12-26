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

The proof of `trf_dich` is by the game in which the players choose reals `x_0, x_1, …` and the `n`-th degree is the
degree of `x_{2n} ⊕ x_{2n+1}`. For a strategy of one of the players, a function `Φ` such that all sequences with
`x(k) ∈ Φ(x ↾ k)` are the sequences of the degrees of plays that follow the strategy is given by
`exists_degree_function`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 15, 19 and 27.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Section 6.2.

The ultrafilter `trf` takes the place of the supercompactness measures of Steel and Trang, for which
Lemmas 15 and 27 give the properties of almost all sets (see `Remark8_4SModel.lean`). They obtain the
measures from `AD_ℝ` as well, by Solovay's measure on the countable sets of reals. The proof of
`trf_dich` is not taken from a source.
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

end DerivedModel
