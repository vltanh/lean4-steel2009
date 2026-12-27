module

public import DerivedModel.Section2.Closure

/-!
# Trees for homogeneity systems

The constructions for Proposition 2.5 and Remark 2.6 of J. R. Steel, *The derived model theorem*.

* `cutT Y Z S B D`: the tree of the pairs `(s, u)` with `u ↾ m ∈ B^x_m` for all `x ∈ S` and all `m`
  with `D(m) ≤ dom s` for which `s ↾ D(m)` is an initial segment of `x`. For Proposition 2.5 `D(m)`
  is `m`, and for Remark 2.6 it is `m + 1`, because the measure `t(m)` of a tower `t` is determined
  by `t ↾ (m + 1)`. `isTr_cutT`, `notMem_projM_cutT` (no `x ∈ S` belongs to `p[T]`),
  `sect_cutT_mem` (the sections have measure one). `exists_bad_sets`: the choice of the sets
  `B^x_m`.
* `IsHomog.exists_isHomogFor`: a homogeneity system over `Y` with `κ₀`-additive measures for some
  `κ₀` with `|Y| < κ₀` is a homogeneity system for a tree.
* `exists_isHomK_towers`: the countably complete towers `t ∈ Y^ω`, for `Y ⊆ meas_κ(Z)`, form a
  `κ`-homogeneous set relative to the set of all towers in `Y^ω`. `IsMeasTower.congr_lt`.
* `dom_rst_inter`, `subset_of_mem_succ_omega`: restrictions and natural numbers.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {κ κ₀ Y Z S B D s u x ν μ : V}

section ZF

variable [IsZF V] {n : ℕ}

/-- The tree of the pairs `(s, u) ∈ Y^{<ω} × Z^{<ω}` with `dom u = dom s`, such that `u ↾ m ∈ B^x_m`
for all `x ∈ S` and all `m` with `D(m) ≤ dom s` and `x ↾ D(m) = s ↾ D(m)`. -/
noncomputable def cutT (Y Z S B D : V) : V := sep (prod (FinSeq Y) (FinSeq Z)) fun p =>
  dom (psnd p) = dom (pfst p) ∧ ∀ x, x ∈ S → ∀ m, m ∈ (omega : V) → app D m ⊆ dom (pfst p) →
    rst x (app D m) = rst (pfst p) (app D m) → rst (psnd p) m ∈ app (app B x) m

@[defn] protected theorem DT.cutT {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DT fun c => cutT (f c) (g c) (h c) (k c) (l c) := by unfold cutT; prove_def

theorem opair_mem_cutT : opair s u ∈ cutT Y Z S B D ↔ (s ∈ FinSeq Y ∧ u ∈ FinSeq Z) ∧
    dom u = dom s ∧ ∀ x, x ∈ S → ∀ m, m ∈ (omega : V) → app D m ⊆ dom s →
      rst x (app D m) = rst s (app D m) → rst u m ∈ app (app B x) m := by
  rw [cutT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

/-- A member of `m + 1` is a subset of `m`, for a natural number `m`. -/
theorem subset_of_mem_succ_omega {k m : V} (hm : m ∈ (omega : V)) (h : k ∈ succ m) : k ⊆ m := by
  rcases mem_succ.1 h with h | rfl
  · exact (isOrd_of_mem_omega hm).1 k h
  · exact Subset.refl _

/-- The domain of a restriction. -/
theorem dom_rst_inter (f k : V) : dom (rst f k) = dom f ∩ k := SetModel.ext fun i => by
  rw [mem_inter, mem_dom, mem_dom]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := opair_mem_rst.1 hy
    exact ⟨⟨y, h1⟩, h2⟩
  · rintro ⟨⟨y, hy⟩, h⟩; exact ⟨y, opair_mem_rst.2 ⟨hy, h⟩⟩

/-- `cutT Y Z S B D` is a tree on `Y × Z`, if `m ≤ D(m) < ω` for all `m`. -/
theorem isTr_cutT (hD : ∀ m, m ∈ (omega : V) → app D m ∈ (omega : V) ∧ m ⊆ app D m) :
    IsTr Y Z (cutT Y Z S B D) := by
  refine ⟨fun z hz => ?_, fun s u k h hk => ?_⟩
  · obtain ⟨s, u, hs, hu, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    have h1 := (opair_mem_cutT.1 hz).2.1
    exact ⟨dom s, dom_mem_omega hs, s, u, isFunc_of_mem_FinSeq hs,
      h1 ▸ isFunc_of_mem_FinSeq hu, rfl⟩
  · obtain ⟨⟨hs, hu⟩, h1, h2⟩ := opair_mem_cutT.1 h
    refine opair_mem_cutT.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hk,
      rst_mem_FinSeq_of_mem_omega hu hk⟩, ?_, fun x hx m hm h3 h4 => ?_⟩
    · rw [dom_rst_inter, dom_rst_inter, h1]
    · have h5 : app D m ⊆ dom s := Subset.trans h3 (dom_subset_of_subset rst_subset)
      have h6 : app D m ⊆ k := fun i hi => (mem_inter.1 (dom_rst_inter s k ▸ h3 i hi)).2
      rw [rst_rst (Subset.trans (hD m hm).2 h6)]
      rw [rst_rst h6] at h4
      exact h2 x hx m hm h5 h4

/-- A point `x ∈ S` does not belong to `p[T]`, if there is no `f` with `f ↾ m ∈ B^x_m` for all
`m`. -/
theorem notMem_projM_cutT (hD : ∀ m, m ∈ (omega : V) → app D m ∈ (omega : V) ∧ m ⊆ app D m)
    (hx : x ∈ S) (hB : ¬ ∃ f, IsFunc f omega Z ∧ ∀ m, m ∈ (omega : V) →
      rst f m ∈ app (app B x) m) : x ∉ projM (cutT Y Z S B D) Y Z := fun h => by
  obtain ⟨hx', f, hf, h1⟩ := mem_projM.1 h
  refine hB ⟨f, hf, fun m hm => ?_⟩
  obtain ⟨h2, h3⟩ := hD m hm
  have h4 := (opair_mem_cutT.1 (h1 _ h2)).2.2 x hx m hm
  rw [dom_rst_branch hx' h2, rst_rst (Subset.refl _), rst_rst h3] at h4
  exact h4 (Subset.refl _) rfl

end ZF

variable [IsZFC V]

/-- The sections of the tree have measure one. The measure `ν` has to be `κ₀`-additive for some `κ₀`
with `|Y| < κ₀`. -/
theorem sect_cutT_mem (hν : IsMeasOn₁ (FinSeq Z) ν) (hν' : IsMeasOn κ₀ (FinSeq Z) ν) (hκ : IsOrd κ₀)
    (hY : SizeLt Y κ₀) (hS : S ⊆ funcs omega Y) (hs : s ∈ FinSeq Y) (hd : pw Z (dom s) ∈ ν)
    (h : ∀ x, x ∈ S → ∀ m, m ∈ (omega : V) → app D m ⊆ dom s →
      rst x (app D m) = rst s (app D m) → sep (FinSeq Z) (fun u => rst u m ∈ app (app B x) m) ∈ ν) :
    sect Z (cutT Y Z S B D) s ∈ ν := by
  have h1 : sep (FinSeq Z) (fun u => ∀ x, x ∈ funcs omega Y → x ∈ S → ∀ m, m ∈ (omega : V) →
      app D m ⊆ dom s → rst x (app D m) = rst s (app D m) → rst u m ∈ app (app B x) m) ∈ ν := by
    refine hν.ae_ball_funcs hν' hκ hY (P := fun x u => x ∈ S → ∀ m, m ∈ (omega : V) →
      app D m ⊆ dom s → rst x (app D m) = rst s (app D m) → rst u m ∈ app (app B x) m)
      fun x _ => ?_
    by_cases hx : x ∈ S
    · refine ae_mono hν.ult (hν.ae_ball (LeC.refl _) (P := fun m u => app D m ⊆ dom s →
        rst x (app D m) = rst s (app D m) → rst u m ∈ app (app B x) m) fun m hm => ?_)
        fun u _ h2 _ => h2
      by_cases h2 : app D m ⊆ dom s ∧ rst x (app D m) = rst s (app D m)
      · exact ae_mono hν.ult (h x hx m hm h2.1 h2.2) fun u _ h3 _ _ => h3
      · exact ae_of_forall hν.ult fun u _ h3 h4 => absurd ⟨h3, h4⟩ h2
    · exact ae_of_forall hν.ult fun u _ h2 => absurd h2 hx
  refine ae_mono hν.ult (ae_and hν.ult hd h1) fun u hu ⟨h2, h3⟩ => ?_
  exact opair_mem_cutT.2 ⟨⟨hs, hu⟩, h2, fun x hx => h3 x (hS x hx) hx⟩

/-- Let `ν_x` for `x ∈ S` be towers that are not countably complete. There are sets `B^x_m` with
`ν_{x,m}(B^x_m) = 1`, such that no `f ∈ Z^ω` has `f ↾ m ∈ B^x_m` for all `m`. -/
theorem exists_bad_sets {ν : V → V} (hS : ∀ x, x ∈ S → IsMeasTower Z omega (ν x) ∧
    ¬ CtblComplete (ν x))
    (hν : DT fun c : Fin 1 → V => ν (c 0) := by prove_def) :
    ∃ B : V, ∀ x, x ∈ S → (∀ m, m ∈ (omega : V) → app (app B x) m ∈ app (ν x) m) ∧
      ¬ ∃ f, IsFunc f omega Z ∧ ∀ m, m ∈ (omega : V) → rst f m ∈ app (app B x) m := by
  have hν' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ν (f c) := fun hf =>
    hν.subst (t := fun _ => _) fun _ => hf
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun x b => (∀ m, m ∈ (omega : V) → app b m ∈ app (ν x) m) ∧
    ¬ ∃ f, IsFunc f omega Z ∧ ∀ m, m ∈ (omega : V) → rst f m ∈ app b m) S fun x hx => by
      obtain ⟨h1, h2⟩ := hS x hx
      rw [h1.ctblComplete_iff] at h2
      push Not at h2 ⊢
      exact h2
  exact ⟨B, hB⟩

/-- **The tree of a homogeneity system** (Proposition 2.5). Let `μ` be a homogeneity system over `Y`
whose measures are `κ₀`-additive for some `κ₀` with `|Y| < κ₀`. Then `μ` is a homogeneity system for
a tree `T`. For `x ∉ S_μ` choose sets `B^x_m` with `μ_{x ↾ m}(B^x_m) = 1`, such that there is no `f`
with `f ↾ m ∈ B^x_m` for all `m`. The tree consists of the pairs `(s, u)` with `u ↾ m ∈ B^x_m` for
all `m ≤ dom s` and all `x ∉ S_μ` with `s ↾ m ⊆ x`. -/
theorem IsHomog.exists_isHomogFor (h : IsHomog κ Y Z μ) (hκ : IsOrd κ₀) (hY : SizeLt Y κ₀)
    (h₀ : ∀ s, s ∈ FinSeq Y → IsMeasOn κ₀ (FinSeq Z) (app μ s)) :
    ∃ T, ∀ κ, IsHomog κ Y Z μ → IsHomogFor κ Y Z T μ := by
  have hSm : ∀ {x}, x ∈ funcs omega Y \ homS Y μ → IsFunc x omega Y ∧ ¬ CtblComplete (twr μ x) :=
    fun hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      exact ⟨mem_funcs.1 h1, fun h3 => h2 (mem_homS.2 ⟨mem_funcs.1 h1, h3⟩)⟩
  obtain ⟨B, hB⟩ := exists_bad_sets (Z := Z) (S := funcs omega Y \ homS Y μ) (ν := twr μ)
    fun x hx => ⟨h.isMeasTower (hSm hx).1, (hSm hx).2⟩
  have hD : ∀ m, m ∈ (omega : V) → app (lam (omega : V) fun m => m) m ∈ (omega : V) ∧
      m ⊆ app (lam (omega : V) fun m => m) m := fun m hm => by
    rw [app_lam hm]; exact ⟨hm, Subset.refl m⟩
  have hl : ∀ s, s ∈ FinSeq Y → sect Z (cutT Y Z (funcs omega Y \ homS Y μ) B
      (lam omega fun m => m)) s ∈ app μ s := fun s hs => by
    refine sect_cutT_mem (h.app_mem hs) (h₀ s hs) hκ hY (fun x hx => (mem_sdiff.1 hx).1) hs
      (h.dim s hs).2 fun x hx m hm h1 h2 => ?_
    rw [app_lam hm] at h1 h2
    have h3 := (hB x hx).1 m hm
    rw [app_twr hm, h2] at h3
    have h4 := rst_mem_FinSeq_of_mem_omega hs hm
    have h5 := h.dim _ h4
    rw [dom_rst hs h1] at h5
    exact ((h.proj_rst hs hm).mem_iff (h.app_mem hs).ult (h.app_mem h4).ult h5
      ((h.app_mem h4).ult.sub _ h3)).1 h3
  refine ⟨_, fun κ' h' =>
    ⟨isTr_cutT hD, h', SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩, hl⟩⟩
  · by_contra h1
    have h2 := (mem_projM.1 hx).1
    have h3 := mem_sdiff.2 ⟨mem_funcs.2 h2, h1⟩
    exact notMem_projM_cutT hD h3 (hB x h3).2 hx
  · have hx' := (mem_homS.1 hx).1
    obtain ⟨f, hf, h1⟩ := (h.mem_homS_iff hx').1 hx (lam omega fun n => sect Z
      (cutT Y Z (funcs omega Y \ homS Y μ) B (lam omega fun m => m)) (rst x n)) fun n hn => by
        rw [app_lam hn]; exact hl _ (hx'.rst_mem_FinSeq hn)
    exact mem_projM_iff_sect.2 ⟨hx', f, hf, fun n hn => by
      have h2 := h1 n hn
      rwa [app_lam hn] at h2⟩

/-- The condition on towers of length `k` depends only on the values at the numbers below `k`. -/
theorem IsMeasTower.congr_lt {k μ' : V} (h : IsMeasTower Z k μ) (hk : IsOrd k)
    (he : ∀ n, n ∈ k → app μ' n = app μ n) : IsMeasTower Z k μ' := by
  refine ⟨h.1, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 n hn
  rw [he n hn]
  refine ⟨h1, h2, fun m hm hm' => ?_⟩
  have hmk : m ∈ k := by
    rcases mem_succ.1 (mem_succ_of_subset hm' (h.1 n hn) hm) with h4 | rfl
    · exact hk.1 n hn m h4
    · exact hn
  rw [he m hmk]; exact h3 m hm hm'

/-- Let `Y ⊆ meas_κ(Z)`. There is a `κ`-homogeneous set `A ⊆ Y^ω` to which a tower `t ∈ Y^ω` belongs
if and only if it is countably complete. For `s ∈ Y^{<ω}` let `k` be the greatest number for which
`s ↾ k` is a tower. The measure at `s` is the last measure `s(k - 1)` of this tower, transferred to
the length `dom s`, or the principal measure at `∅` if `k = 0`. -/
theorem exists_isHomK_towers (hY : Y ⊆ meas κ Z) : ∃ A, IsHomK κ Y A ∧
    ∀ t, IsFunc t omega Y → IsMeasTower Z omega t → (t ∈ A ↔ CtblComplete t) := by
  obtain ⟨K, -, hK⟩ := exists_fn (R := fun s k => k ∈ (omega : V) ∧ k ⊆ dom s ∧ IsMeasTower Z k s ∧
    ∀ m, m ∈ (omega : V) → m ⊆ dom s → IsMeasTower Z m s → m ⊆ k) (FinSeq Y) fun s hs =>
      exists_greatest (P := fun k => IsMeasTower Z k s) (dom_mem_omega hs)
        ⟨fun z hz => absurd hz (notMem_empty z), fun z hz => absurd hz (notMem_empty z)⟩
  obtain ⟨P, -, hP⟩ := exists_fn (R := fun s p => (app K s = ∅ ∧ p = opair ∅ (prin (FinSeq Z) ∅)) ∨
    ∃ d, d ∈ (omega : V) ∧ app K s = succ d ∧ p = opair d (app s d)) (FinSeq Y) fun s hs => by
      rcases omega_cases (hK s hs).1 with h | ⟨d, hd, h⟩
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨d, hd, h, rfl⟩⟩
  have hl0 : ∀ {s}, s ∈ FinSeq Y → app (lam (FinSeq Y) fun s => psnd (app P s)) s =
      psnd (app P s) := fun hs => app_lam hs
  have hD0 : ∀ {s}, s ∈ FinSeq Y → app (lam (FinSeq Y) fun s => pfst (app P s)) s =
      pfst (app P s) := fun hs => app_lam hs
  have hp0 : IsMeasOn₁ (FinSeq Z) (prin (FinSeq Z) ∅) := isMeasOn₁_prin (empty_mem_FinSeq Z)
  have hS : IsSlow κ Y Z (lam (FinSeq Y) fun s => psnd (app P s))
      (lam (FinSeq Y) fun s => pfst (app P s)) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s m hs hm => ?_⟩
    · rw [hl0 hs]
      obtain ⟨-, -, h1, -⟩ := hK s hs
      rcases hP s hs with ⟨-, h2⟩ | ⟨d, -, h2, h3⟩
      · rw [h2, psnd_opair]; exact hp0
      · rw [h3, psnd_opair]; exact (h1.2 d (h2 ▸ mem_succ.2 (.inr rfl))).1
    · rw [hl0 hs]
      obtain ⟨-, h0, h1, -⟩ := hK s hs
      rcases hP s hs with ⟨-, h2⟩ | ⟨d, -, h2, h3⟩
      · rw [h2, psnd_opair]; exact isMeasOn_prin (empty_mem_FinSeq Z) κ
      · rw [h3, psnd_opair]
        exact mem_meas.1 (hY _ ((isFunc_of_mem_FinSeq hs).app_mem
          (h0 d (h2 ▸ mem_succ.2 (.inr rfl)))))
    · rw [hl0 hs, hD0 hs]
      obtain ⟨-, -, h1, -⟩ := hK s hs
      rcases hP s hs with ⟨-, h2⟩ | ⟨d, -, h2, h3⟩
      · rw [h2, psnd_opair, pfst_opair]; exact (isDim_zero_iff hp0.ult).2 rfl
      · rw [h3, psnd_opair, pfst_opair]; exact (h1.2 d (h2 ▸ mem_succ.2 (.inr rfl))).2.1
    · have hs' := rst_mem_FinSeq_of_mem_omega hs hm
      rw [hl0 hs, hl0 hs']
      obtain ⟨h1, h2, h3, h4⟩ := hK s hs
      obtain ⟨h1', h2', h3', -⟩ := hK _ hs'
      have h5 : ∀ i, i ∈ app K (rst s m) → app s i = app (rst s m) i := fun i hi => by
        have h6 := mem_inter.1 (dom_rst_inter s m ▸ h2' i hi)
        have h7 : ∀ {i}, i ∈ dom s ∩ m → app (rst s (dom s ∩ m)) i = app s i := fun hi =>
          (isFunc_of_mem_FinSeq hs).isFn.app_rst (fun _ h => (mem_inter.1 h).1) hi
        rw [← h7 (mem_inter.2 h6), ← rst_rst_inter, rst_dom_self hs]
      have h6 : app K (rst s m) ⊆ app K s := h4 _ h1'
        (Subset.trans h2' (dom_subset_of_subset rst_subset))
        (h3'.congr_lt (isOrd_of_mem_omega h1') h5)
      rcases hP _ hs' with ⟨-, h7⟩ | ⟨d', hd', h7, h8⟩
      · rw [h7, psnd_opair]
        rcases hP s hs with ⟨-, h9⟩ | ⟨d, hd, h9, h10⟩
        · rw [h9, psnd_opair]
          exact Projects.refl hp0.ult ((isDim_zero_iff hp0.ult).2 rfl)
        · rw [h10, psnd_opair]
          obtain ⟨h11, h12, h13⟩ := h3.2 d (h9 ▸ mem_succ.2 (.inr rfl))
          have h14 := h13 ∅ (fun z hz => absurd hz (notMem_empty z)) empty_mem_omega
          rwa [h3.zero (h9 ▸ empty_mem_succ hd)] at h14
      · have h9 : d' ∈ app K s := h6 d' (h7 ▸ mem_succ.2 (.inr rfl))
        rw [h8, psnd_opair, ← h5 d' (h7 ▸ mem_succ.2 (.inr rfl))]
        rcases hP s hs with ⟨h10, -⟩ | ⟨d, hd, h10, h11⟩
        · exact absurd (h10 ▸ h9) (notMem_empty _)
        · rw [h11, psnd_opair]
          exact (h3.2 d (h10 ▸ mem_succ.2 (.inr rfl))).2.2 d'
            (subset_of_mem_succ_omega hd (h10 ▸ h9)) hd'
  refine ⟨_, ⟨_, _, hS.isHomog, rfl⟩, fun t ht ht' => ?_⟩
  have hKt : ∀ {n}, n ∈ (omega : V) → app K (rst t n) = n := fun {n} hn => by
    have hns := mem_omega_subset hn
    obtain ⟨-, h1, -, h2⟩ := hK _ (ht.rst_mem_FinSeq hn)
    rw [dom_rst_branch ht hn] at h1 h2
    exact Subset.antisymm h1 (h2 n hn (Subset.refl n) (IsMeasTower.congr_lt
      ⟨hns, fun k hk => ht'.2 k (hns k hk)⟩ (isOrd_of_mem_omega hn) fun k hk =>
        ht.isFn.app_rst hns hk))
  refine hS.mem_homS_iff ht ht' (fun n hn => ?_) fun m hm => ⟨succ m, succ_mem_omega hm, ?_⟩
  · have hs := ht.rst_mem_FinSeq hn
    rw [hl0 hs, hD0 hs]
    rcases hP _ hs with ⟨-, h2⟩ | ⟨d, -, h2, h3⟩
    · rw [h2, psnd_opair, pfst_opair, ht'.zero empty_mem_omega]
    · rw [h3, psnd_opair, pfst_opair]
      exact ht.isFn.app_rst (mem_omega_subset hn) (by
        rw [hKt hn] at h2; rw [h2]; exact mem_succ.2 (.inr rfl))
  · have hs := ht.rst_mem_FinSeq (succ_mem_omega hm)
    rw [hD0 hs]
    rcases hP _ hs with ⟨h2, -⟩ | ⟨d, hd, h2, h3⟩
    · exact absurd ((hKt (succ_mem_omega hm)).symm.trans h2) (succ_ne_empty _)
    · rw [hKt (succ_mem_omega hm)] at h2
      rw [h3, pfst_opair]
      exact subset_of_mem_succ_omega hd (h2 ▸ mem_succ.2 (.inr rfl))

end DerivedModel
