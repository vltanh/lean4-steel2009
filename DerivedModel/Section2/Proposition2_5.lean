module

public import DerivedModel.Section2.Proposition2_5Games
public import DerivedModel.Section2.Proposition2_5Trees

/-!
# Trees for homogeneous sets, and determinacy

Proposition 2.5, Remark 2.6 and Theorem 2.7 of J. R. Steel, *The derived model theorem*.

* `IsPlusOf Y κ`: `κ` is the cardinal `|Y|⁺`; `IsPlusOf.sizeLt`, and `exists_isPlusOf_subset`:
  `|Y|⁺ ≤ κ` for a cardinal `κ > |Y|`.
* `proposition2_5`, `proposition2_5_countable`: trees for homogeneity systems, from
  `IsHomog.exists_isHomogFor`. The measures are closed under the intersections of families indexed
  by `Y^ω` (`IsMeasOn₁.ae_ball_funcs`), because the additivity of a nonprincipal measure is a
  measurable cardinal.
* `remark2_6`, `remark2_6_homogeneous`: the set of the countably complete towers.
* `theorem2_7`: the determinacy of homogeneous sets, from `IsHomogFor.isDet`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ κ' Y Z μ A : V}

/-- The cardinal `κ` is `|Y|⁺`: the least cardinal that does not inject into `Y`. -/
def IsPlusOf (Y κ : V) : Prop := IsCard κ ∧ ¬ κ ≼ᶜ Y ∧ ∀ α, α ∈ κ → α ≼ᶜ Y

/-- `|Y| < |Y|⁺`. -/
theorem IsPlusOf.sizeLt {κ' : V} (h : IsPlusOf Y κ') : SizeLt Y κ' := by
  obtain ⟨c, hc, h1, h2⟩ := exists_card Y
  rcases hc.1.mem_or_subset h.1.1 with h3 | h3
  · exact ⟨c, h3, h1⟩
  · exact absurd ((leC_of_subset h3).trans h2) h.2.1

/-- For a cardinal `κ > |Y|` the cardinal `|Y|⁺` is at most `κ`. -/
theorem exists_isPlusOf_subset (hκ : IsCard κ) (hY : SizeLt Y κ) :
    ∃ κ', IsPlusOf Y κ' ∧ κ' ⊆ κ := by
  obtain ⟨κ', hκ', h1⟩ := exists_hartogs Y
  refine ⟨κ', ⟨hκ', fun h => mem_irrefl _ ((h1 κ').2 ⟨hκ'.1, h⟩), fun α hα => ((h1 α).1 hα).2⟩, ?_⟩
  exact (hκ.1.mem_or_subset hκ'.1).resolve_left fun h => hκ.sizeLt_iff.1 hY ((h1 κ).1 h).2

/-- **Proposition 2.5** (`prop:2.5`) (Woodin). If `μ` is a `|Y|⁺`-complete homogeneity system over
`Y` with support `Z`, then there is a tree `T` on `Y × Z` with `S_μ = p[T]` and `μ_s(T_s) = 1` for
all `s`. If `μ` is moreover `κ`-complete, then it is a `κ`-complete homogeneity system for `T`.

Departure from the paper: for `x ∉ S_μ` the pairs `(s, u) ∈ T` satisfy `u ↾ m ∈ B^x_m` for all
`m ≤ dom s` with `s ↾ m ⊆ x`, and not only for `m = dom s`, so that `T` is closed under
restrictions. -/
theorem proposition2_5 (hκ' : IsPlusOf Y κ') (h : IsHomog κ' Y Z μ) :
    ∃ T, IsHomogFor κ' Y Z T μ ∧ ∀ κ, IsHomog κ Y Z μ → IsHomogFor κ Y Z T μ := by
  obtain ⟨T, hT⟩ := h.exists_isHomogFor hκ'.1.1 hκ'.sizeLt fun _ hs => h.isMeasOn hs
  exact ⟨T, hT κ' h, hT⟩

/-- The completeness hypothesis of Proposition 2.5 is redundant if `Y` is countable.
(`text:2.5-countable`) -/
theorem proposition2_5_countable (hY : Y ≼ᶜ omega) (h : IsHomog κ Y Z μ) :
    ∃ T, IsHomogFor κ Y Z T μ := by
  obtain ⟨κ₁, hκ₁⟩ := exists_omega1 (V := V)
  obtain ⟨T, hT⟩ := h.exists_isHomogFor hκ₁.1 (hκ₁.sizeLt_iff.2 hY) fun _ hs =>
    (isMeasOn_omega1_iff hκ₁).2 (h.app_mem hs)
  exact ⟨T, hT κ h⟩

/-- **Remark 2.6** (`rem:2.6`). Let `Y ⊆ meas_κ(Z)` and `|Y| < κ`. There is a tree on `Y × Z` that
projects to the set of the countably complete towers in `Y^ω`, with `μ(T_s) = 1` for the last
measure `μ` of each finite tower `s`.

The tree is that of Proposition 2.5, with the condition `u ↾ m ∈ B^t_m` imposed for `m < dom s`,
because `t ↾ (m + 1)` determines the measure `t(m)` of dimension `m`.

Departure from the paper: the paper takes the identity function as a homogeneity system for the set
of the countably complete towers. The last measure of a tower of length `m + 1` has dimension `m`
and not `m + 1`, and a sequence that is not a tower has no measures of the system. So the set is
taken inside the closed set of the towers, as footnote 4 of the paper asks, and its homogeneity is
`remark2_6_homogeneous`, which needs a measurable cardinal that is at least `κ`. -/
theorem remark2_6 (hY : Y ⊆ meas κ Z) (hκ : IsCard κ) (h : SizeLt Y κ) :
    ∃ T, IsTr Y Z T ∧ (∀ t, t ∈ funcs omega Y → IsMeasTower Z omega t →
      (t ∈ projM T Y Z ↔ CtblComplete t)) ∧
        ∀ s n, IsFunc s (succ n) Y → n ∈ (omega : V) → IsMeasTower Z (succ n) s →
          sect Z T (rst s n) ∈ app s n := by
  obtain ⟨B, hB⟩ := exists_bad_sets (Z := Z) (S := sep (funcs omega Y) fun t =>
    IsMeasTower Z omega t ∧ ¬ CtblComplete t) (ν := fun t => t) fun x hx => ((mem_sep).1 hx).2
  have hD : ∀ m, m ∈ (omega : V) → app (lam (omega : V) succ) m ∈ (omega : V) ∧
      m ⊆ app (lam (omega : V) succ) m := fun m hm => by
    rw [app_lam hm]; exact ⟨succ_mem_omega hm, subset_succ_self m⟩
  have hl : ∀ s n, IsFunc s (succ n) Y → n ∈ (omega : V) → IsMeasTower Z (succ n) s →
      sect Z (cutT Y Z (sep (funcs omega Y) fun t => IsMeasTower Z omega t ∧ ¬ CtblComplete t) B
        (lam omega succ)) (rst s n) ∈ app s n := fun s n hs hn hst => by
    have hns := mem_succ.2 (.inr rfl : n ∈ n ∨ n = n)
    obtain ⟨h1, h2, h3⟩ := hst.2 n hns
    have h4 : rst s n ∈ pw Y n := (mem_pw_iff hn).2 (hs.rst (subset_succ_self n))
    have h5 := (mem_pw.1 h4).2
    refine sect_cutT_mem h1 (mem_meas.1 (hY _ (hs.app_mem hns))) hκ.1 h
      (fun x hx => ((mem_sep).1 hx).1) (mem_pw.1 h4).1 (h5.symm ▸ h2.2) fun x hx m hm h6 h7 => ?_
    rw [app_lam hm] at h6 h7
    rw [h5] at h6
    have hmn : m ∈ n := h6 m (mem_succ.2 (.inr rfl))
    have hms : m ∈ succ n := mem_succ.2 (.inl hmn)
    have hx' := mem_funcs.1 ((mem_sep).1 hx).1
    have h8 : app x m = app s m := by
      rw [rst_rst h6] at h7
      rw [← hx'.isFn.app_rst (mem_omega_subset (succ_mem_omega hm)) (mem_succ.2 (.inr rfl)), h7,
        hs.isFn.app_rst (Subset.trans h6 (subset_succ_self n)) (mem_succ.2 (.inr rfl))]
    have h9 := (hB x hx).1 m hm
    rw [h8] at h9
    obtain ⟨h10, h11, -⟩ := hst.2 m hms
    exact ((h3 m ((isOrd_of_mem_omega hn).1 m hmn) hm).mem_iff h1.ult h10.ult h11
      (h10.ult.sub _ h9)).1 h9
  refine ⟨_, isTr_cutT hD, fun t ht ht' => ⟨fun h1 => ?_, fun h1 => ?_⟩, hl⟩
  · by_contra h2
    have h3 := (mem_sep (P := fun t => IsMeasTower Z omega t ∧ ¬ CtblComplete t)).2 ⟨ht, ht', h2⟩
    exact notMem_projM_cutT hD h3 (hB t h3).2 h1
  · have hf := mem_funcs.1 ht
    obtain ⟨f, hf', h2⟩ := (ht'.ctblComplete_iff).1 h1 (lam omega fun n => sect Z
      (cutT Y Z (sep (funcs omega Y) fun t => IsMeasTower Z omega t ∧ ¬ CtblComplete t) B
        (lam omega succ)) (rst t n)) fun n hn => by
          have hsn := succ_mem_omega hn
          have hss := mem_omega_subset hsn
          have h3 := hl (rst t (succ n)) n (hf.rst hss) hn ⟨hss, fun k hk => ?_⟩
          · rw [app_lam hn]
            rwa [rst_rst (subset_succ_self n), hf.isFn.app_rst hss (mem_succ.2 (.inr rfl))] at h3
          · obtain ⟨h4, h5, h6⟩ := ht'.2 k (hss k hk)
            rw [hf.isFn.app_rst hss hk]
            refine ⟨h4, h5, fun m hm hm' => ?_⟩
            rw [hf.isFn.app_rst hss (mem_succ_of_subset hm' hn (Subset.trans hm
              (subset_of_mem_succ hn hk)))]
            exact h6 m hm hm'
    exact mem_projM_iff_sect.2 ⟨hf, f, hf', fun n hn => by
      have h3 := h2 n hn
      rwa [app_lam hn] at h3⟩

set_option linter.unusedVariables false in
/-- The absolute form of Remark 2.6: if some measurable cardinal is at least `κ`, then the set of
the countably complete towers in `Y^ω` is `κ`-homogeneous, and it is the projection of a
`κ`-homogeneous tree if `|Y| < κ`. The measurable cardinal is needed to make the sequences that are
not towers ill-founded. (`rem:2.6-absolute`)

The set is the intersection of the closed set of the towers, which is homogeneous by
`isHomK_closed`, and of the set of `exists_isHomK_towers`. The tree is that of Proposition 2.5. -/
theorem remark2_6_homogeneous (hY : Y ⊆ meas κ Z) (hY₁ : Y ⊆ meas₁ Z) (hκ : IsCard κ)
    (hm : ∃ κ₁, κ ⊆ κ₁ ∧ IsMeasurable κ₁) :
    IsHomK κ Y (sep (funcs omega Y) fun t => IsMeasTower Z omega t ∧ CtblComplete t) ∧
      (SizeLt Y κ → ∃ Z' T, IsHomTree κ Y Z' T ∧
        projM T Y Z' = sep (funcs omega Y) fun t => IsMeasTower Z omega t ∧ CtblComplete t) := by
  have key : IsHomK κ Y (sep (funcs omega Y) fun t => IsMeasTower Z omega t ∧ CtblComplete t) := by
    obtain ⟨κ₁, h1, h2, h3, U, hU, hn⟩ := hm
    obtain ⟨A, hA, h4⟩ := exists_isHomK_towers hY
    have h5 := ((isHomK_closed h2 h3 hU hn Y
      (sep (FinSeq Y) fun s => IsMeasTower Z (dom s) s)).mono h1).inter hA
    convert h5 using 1
    refine SetModel.ext fun x => ?_
    rw [mem_inter, mem_sep, mem_sep, mem_funcs]
    constructor
    · rintro ⟨hx, h6, h7⟩
      refine ⟨⟨hx, fun m hm => (mem_sep).2 ⟨hx.rst_mem_FinSeq hm, ?_⟩⟩, (h4 x hx h6).2 h7⟩
      rw [dom_rst_branch hx hm]
      have hms := mem_omega_subset hm
      exact IsMeasTower.congr_lt ⟨hms, fun k hk => h6.2 k (hms k hk)⟩ (isOrd_of_mem_omega hm)
        fun k hk => hx.isFn.app_rst hms hk
    · rintro ⟨⟨hx, h6⟩, h7⟩
      have h8 : IsMeasTower Z omega x := ⟨Subset.refl _, fun n hn => by
        have hn' := succ_mem_omega hn
        have h9 := ((mem_sep).1 (h6 _ hn')).2
        rw [dom_rst_branch hx hn'] at h9
        have h10 := h9.congr_lt (μ' := x) (isOrd_of_mem_omega hn') fun k hk =>
          (hx.isFn.app_rst (mem_omega_subset hn') hk).symm
        exact h10.2 n (mem_succ.2 (.inr rfl))⟩
      exact ⟨hx, h8, (h4 x hx h8).1 h7⟩
  refine ⟨key, fun h => ?_⟩
  obtain ⟨Z', μ', hμ, h1⟩ := key
  obtain ⟨κ', hκ', hsub⟩ := exists_isPlusOf_subset hκ h
  obtain ⟨T, -, hT⟩ := proposition2_5 hκ' (hμ.mono hsub)
  exact ⟨Z', T, ⟨μ', hT κ hμ⟩, (hT κ hμ).proj_eq.trans h1.symm⟩

/-- **Theorem 2.7** (`thm:2.7`) (Martin). If `A ⊆ Y^ω` is `|Y|⁺`-homogeneous, then the game on `Y`
with the payoff set `A` is determined. The proof is Martin's argument for trees with homogeneity
measures (`IsHomogFor.isDet`), applied to the tree of Proposition 2.5. The set `Y` is nonempty
because a strategy is a function on all finite sequences with values in `Y`. -/
theorem theorem2_7 (hY : Y ≠ ∅) (hκ' : IsPlusOf Y κ') (h : IsHomK κ' Y A) : IsDet Y evs A := by
  obtain ⟨Z, μ, hμ, rfl⟩ := h
  obtain ⟨T, hT, -⟩ := proposition2_5 hκ' hμ
  rw [← hT.proj_eq]
  exact hT.isDet hκ'.sizeLt hY evs

end DerivedModel
