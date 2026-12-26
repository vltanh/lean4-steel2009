module

public import DerivedModel.Section2.MartinSolovaySmall

/-!
# The Martin-Solovay trees in one model and in extensions

The facts about the trees `ms(μ, θ)` of Definitions 2.17 and 2.18 of J. R. Steel, *The derived model
theorem*, on which the results of `Section2/MartinSolovay.lean` rest.

## Trees

* `isTr_ms`, `isTr_wms`: `ms(μ, θ)` is a tree on `Y × msB`.
* `mem_projM_ms`, `mem_projM_wms`: the branches of these trees over `x ∈ Y^ω` are the sequences of
  ordinals `⟨α_n⟩` with `α_0 < θ` that descend along the measures `μ_{x ↾ n}`.
* `MS.rst_entry`, `MS.dom_rst_congr`: restrictions of the elements of a tree.

## Absoluteness of disjointness

* `MS.stepT T U`: the relation "one step longer" on the triples `(s, t, u)` with `(s, t) ∈ T` and
  `(s, u) ∈ U`; `MS.desc_stepT_iff`: it is ill-founded if and only if `p[T] ∩ p[U]` is not empty.
* `MS.exists_mem_projM_iff`: whether `p[T] ∩ p[U]` is empty is absolute between a model of ZFC and
  its end extensions. `MS.isTr_map`: being a tree is absolute.

## Homogeneity systems

* `IsHomog.notMem_projM_ms`, `IsHomog.mem_projM_ms_of_notMem`: the two directions of
  `p[ms(μ, θ)] = Y^ω \ S_μ`. The first one holds for every ordinal `θ`.
* `IsTower.ctblComplete_of_prin`: a tower of principal measures is countably complete.
* `IsHomog.projM_ms_chk`: `p[ms(μ, θ)] = Y^ω \ S_{μ*}` in a small extension, if `θ` does not inject
  into `Z` in `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

open MS

universe u v

/-! ### Trees -/

section Trees

variable {V : Type u} [L.Structure V] [IsZF V] {Y Z B T μ θ s a j n x : V}

/-- The entries of a restriction of a finite sequence. -/
theorem MS.rst_entry (hs : s ∈ FinSeq Y) (hj : j ∈ (omega : V)) (hn : n ∈ dom (rst s j)) :
    n ∈ dom s ∧ n ∈ j ∧ app (rst s j) n = app s n := by
  have h1 := isFunc_of_mem_FinSeq (rst_mem_FinSeq_of_mem_omega hs hj)
  have h2 := opair_mem_rst.1 (h1.opair_app_mem hn)
  have h3 := mem_dom.2 ⟨_, h2.1⟩
  exact ⟨h3, h2.2, ((isFunc_of_mem_FinSeq hs).opair_mem_iff h3).1 h2.1⟩

theorem MS.dom_rst_congr (hs : s ∈ FinSeq Y) (ha : a ∈ FinSeq B) (hd : dom a = dom s)
    (hj : j ∈ (omega : V)) : dom (rst a j) = dom (rst s j) := by
  rcases omega_total (dom_mem_omega hs) hj with h | h
  · rw [rst_eq_self_of_subset hs h, rst_eq_self_of_subset ha (hd ▸ h), hd]
  · rw [dom_rst hs h, dom_rst ha (hd ▸ h)]

theorem isTr_ms : IsTr Y (msB Y Z μ θ) (ms Y Z μ θ) := by
  refine ⟨fun z hz => ?_, fun s a j h hj => ?_⟩
  · obtain ⟨s, a, rfl, ⟨hs, ha⟩, hd, -⟩ := mem_ms.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, a, isFunc_of_mem_FinSeq hs, hd ▸ isFunc_of_mem_FinSeq ha,
      rfl⟩
  · obtain ⟨⟨hs, ha⟩, hd, h0, h1⟩ := opair_mem_ms.1 h
    have hd' := dom_rst_congr hs ha hd hj
    refine opair_mem_ms.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hj, rst_mem_FinSeq_of_mem_omega ha hj⟩,
      hd', fun h2 => ?_, fun n hn => ?_⟩
    · rw [(rst_entry ha hj (hd' ▸ h2)).2.2]; exact h0 (rst_entry hs hj h2).1
    · obtain ⟨h2, h3, -⟩ := rst_entry hs hj hn
      have h4 := subset_of_mem_omega hj h3
      have h5 : n ∈ dom (rst s j) := subset_of_mem_omega
        (dom_mem_omega (rst_mem_FinSeq_of_mem_omega hs hj)) hn _ (mem_succ.2 (.inr rfl))
      rw [(rst_entry ha hj (hd' ▸ hn)).2.2, (rst_entry ha hj (hd' ▸ h5)).2.2, rst_rst h4,
        rst_rst fun z hz => h4 z (subset_succ n z hz)]
      exact h1 n h2

theorem isTr_wms : IsTr Y (msB Y Z μ θ) (wms Y Z μ θ) := by
  refine ⟨fun z hz => ?_, fun s a j h hj => ?_⟩
  · obtain ⟨s, a, rfl, ⟨hs, ha⟩, hd, -⟩ := mem_wms.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, a, isFunc_of_mem_FinSeq hs, hd ▸ isFunc_of_mem_FinSeq ha,
      rfl⟩
  · obtain ⟨⟨hs, ha⟩, hd, h0, h1⟩ := opair_mem_wms.1 h
    have hd' := dom_rst_congr hs ha hd hj
    refine opair_mem_wms.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hj, rst_mem_FinSeq_of_mem_omega ha hj⟩,
      hd', fun h2 => ?_, fun m k hm hk hp => ?_⟩
    · rw [(rst_entry ha hj (hd' ▸ h2)).2.2]; exact h0 (rst_entry hs hj h2).1
    · obtain ⟨h2, h3, -⟩ := rst_entry hs hj hk
      have h4 := subset_of_mem_omega hj h3
      have h5 : m ∈ dom (rst s j) := subset_of_mem_omega
        (dom_mem_omega (rst_mem_FinSeq_of_mem_omega hs hj)) hk _ hm
      have h6 := subset_of_mem_omega hj (h4 m hm)
      rw [rst_rst h4, rst_rst h6] at hp
      rw [(rst_entry ha hj (hd' ▸ hk)).2.2, (rst_entry ha hj (hd' ▸ h5)).2.2, rst_rst h4,
        rst_rst h6]
      exact h1 m k hm h2 hp

/-- The branches of `ms(μ, θ)` over `x`: the sequences of ordinals that descend along the tower
`μ_x`. -/
theorem mem_projM_ms : x ∈ projM (ms Y Z μ θ) Y (msB Y Z μ θ) ↔ IsFunc x omega Y ∧
    ∃ a, IsFunc a omega (msB Y Z μ θ) ∧ app a ∅ ∈ θ ∧ IsDescT Z (twr μ x) a := by
  rw [mem_projM]
  refine and_congr_right fun hx => exists_congr fun a => and_congr_right fun ha => ?_
  have hda : ∀ {k}, k ∈ (omega : V) → dom (rst a k) = k := fun hk => dom_rst_branch ha hk
  have hdx : ∀ {k}, k ∈ (omega : V) → dom (rst x k) = k := fun hk => dom_rst_branch hx hk
  constructor
  · intro h
    refine ⟨?_, ha.isFn, fun n hn => ?_⟩
    · have hk := succ_mem_omega (empty_mem_omega (V := V))
      have h1 := (opair_mem_ms.1 (h _ hk)).2.2.1 (by rw [hdx hk]; exact mem_succ.2 (.inr rfl))
      rwa [ha.app_rst (mem_omega_subset hk) (mem_succ.2 (.inr rfl))] at h1
    · have hn' := succ_mem_omega hn
      have hk := succ_mem_omega hn'
      have hs := mem_succ.2 (.inr rfl : succ n ∈ succ n ∨ succ n = succ n)
      have h1 := (opair_mem_ms.1 (h _ hk)).2.2.2 n (by rw [hdx hk]; exact hs)
      rw [ha.app_rst (mem_omega_subset hk) hs, ha.app_rst (mem_omega_subset hk)
        (subset_succ _ _ (mem_succ.2 (.inr rfl))), rst_rst (subset_succ _),
        rst_rst fun z hz => subset_succ _ z (subset_succ n z hz)] at h1
      rwa [app_twr hn, app_twr hn']
  · rintro ⟨h0, -, h1⟩ k hk
    have hks := mem_omega_subset hk
    refine opair_mem_ms.2 ⟨⟨hx.rst_mem_FinSeq hk, ha.rst_mem_FinSeq hk⟩, by rw [hda hk, hdx hk],
      fun h2 => ?_, fun n hn => ?_⟩
    · rw [hdx hk] at h2; rwa [ha.app_rst hks h2]
    · rw [hdx hk] at hn
      have hn₁ := subset_of_mem_omega hk hn
      have hnk := hn₁ n (mem_succ.2 (.inr rfl))
      have h2 := h1 n (hks _ hnk)
      rw [app_twr (hks _ hnk), app_twr (hks _ hn)] at h2
      rwa [ha.app_rst hks hn, ha.app_rst hks hnk, rst_rst hn₁,
        rst_rst (subset_of_mem_omega hk hnk)]

/-- The branches of the tree `ms(μ, θ)` of Definition 2.18 over `x`. -/
theorem mem_projM_wms : x ∈ projM (wms Y Z μ θ) Y (msB Y Z μ θ) ↔ IsFunc x omega Y ∧
    ∃ a, IsFunc a omega (msB Y Z μ θ) ∧ app a ∅ ∈ θ ∧ ∀ m k, m ∈ k → k ∈ (omega : V) →
      Projects Z (app μ (rst x k)) (app μ (rst x m)) →
        ∃ α, app a k ∈ α ∧ PiMap Z (app μ (rst x m)) (app μ (rst x k)) (app a m) α := by
  rw [mem_projM]
  refine and_congr_right fun hx => exists_congr fun a => and_congr_right fun ha => ?_
  have hda : ∀ {k}, k ∈ (omega : V) → dom (rst a k) = k := fun hk => dom_rst_branch ha hk
  have hdx : ∀ {k}, k ∈ (omega : V) → dom (rst x k) = k := fun hk => dom_rst_branch hx hk
  constructor
  · intro h
    refine ⟨?_, fun m k hm hk hp => ?_⟩
    · have hk := succ_mem_omega (empty_mem_omega (V := V))
      have h1 := (opair_mem_wms.1 (h _ hk)).2.2.1 (by rw [hdx hk]; exact mem_succ.2 (.inr rfl))
      rwa [ha.app_rst (mem_omega_subset hk) (mem_succ.2 (.inr rfl))] at h1
    · have hk' := succ_mem_omega hk
      have hs := mem_succ.2 (.inr rfl : k ∈ k ∨ k = k)
      have hmk := subset_of_mem_omega hk hm
      have h1 := (opair_mem_wms.1 (h _ hk')).2.2.2 m k hm (by rw [hdx hk']; exact hs)
      rw [ha.app_rst (mem_omega_subset hk') hs, ha.app_rst (mem_omega_subset hk')
        (subset_succ _ _ hm), rst_rst (subset_succ _),
        rst_rst fun z hz => subset_succ _ z (hmk z hz)] at h1
      exact h1 hp
  · rintro ⟨h0, h1⟩ k hk
    have hks := mem_omega_subset hk
    refine opair_mem_wms.2 ⟨⟨hx.rst_mem_FinSeq hk, ha.rst_mem_FinSeq hk⟩, by rw [hda hk, hdx hk],
      fun h2 => ?_, fun m l hm hl hp => ?_⟩
    · rw [hdx hk] at h2; rwa [ha.app_rst hks h2]
    · rw [hdx hk] at hl
      have hl' := subset_of_mem_omega hk hl
      have hm' := subset_of_mem_omega hk (hl' _ hm)
      rw [rst_rst hl', rst_rst hm'] at hp
      rw [ha.app_rst hks hl, ha.app_rst hks (hl' _ hm), rst_rst hl', rst_rst hm']
      exact h1 m l hm (hks _ hl) hp

end Trees


/-! ### Homogeneity systems -/

section Homogeneous

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z T μ θ x : V}

/-- The projection of `ms(μ, θ)` is disjoint from `S_μ`, for every ordinal `θ`. -/
theorem IsHomog.notMem_projM_ms (h : IsHomog κ Y Z μ) (hx : x ∈ homS Y μ) :
    x ∉ projM (ms Y Z μ θ) Y (msB Y Z μ θ) := fun h1 => by
  obtain ⟨hxf, a, -, -, ha⟩ := mem_projM_ms.1 h1
  exact (h.isTower hxf).not_isDescT (mem_homS.1 hx).2 ha

/-- A point outside `S_μ` is in the projection of `ms(μ, θ)`, if `θ` does not inject into `Z`. -/
theorem IsHomog.mem_projM_ms_of_notMem (h : IsHomog κ Y Z μ) (hθ : IsOrd θ) (hZ : ¬ θ ≼ᶜ Z)
    (hx : IsFunc x omega Y) (hxS : x ∉ homS Y μ) : x ∈ projM (ms Y Z μ θ) Y (msB Y Z μ θ) := by
  obtain ⟨a, ha, h0, h1⟩ :=
    (h.isTower hx).exists_isDescT (fun hc => hxS (mem_homS.2 ⟨hx, hc⟩)) hθ hZ
  refine mem_projM_ms.2 ⟨hx, a, ha.1.isFunc fun n hn => mem_msB.2 (.inr
    ⟨rst x n, hx.rst_mem_FinSeq hn, ?_⟩), h0, ha⟩
  have h2 := h1 n hn
  rwa [app_twr hn] at h2

/-- A tower of principal measures is countably complete: the points at which the measures
concentrate form a thread. -/
theorem IsTower.ctblComplete_of_prin (h : IsTower Z omega μ)
    (hp : ∀ n, n ∈ (omega : V) → ∃ u, u ∈ FinSeq Z ∧ app μ n = prin (FinSeq Z) u) :
    CtblComplete μ := by
  obtain ⟨c, -, hc⟩ :=
    exists_fn (R := fun n u => u ∈ FinSeq Z ∧ app μ n = prin (FinSeq Z) u) omega hp
  have hc1 : ∀ n, n ∈ (omega : V) → app c n ∈ pw Z n := fun n hn => by
    have h1 := (h.isDim hn).2
    rw [(hc n hn).2, mem_prin] at h1; exact h1.2
  obtain ⟨y, hy, h1⟩ := exists_branch_of_chain (c := c) (Z := Z) fun n hn => by
    have hn' := succ_mem_omega hn
    refine ⟨hc1 n hn, ?_⟩
    have h2 := (h.projects hn' (subset_succ n) hn).mem_iff (h.isUltOn hn') (h.isUltOn hn)
      (h.isDim hn) (A := upair (app c n) (app c n)) fun z hz => by
        rw [mem_upair, or_self] at hz; exact hz ▸ (hc n hn).1
    rw [(hc n hn).2, (hc _ hn').2] at h2
    have h3 := (mem_prin.1 (h2.1 (singleton_mem_prin (hc n hn).1))).2
    have h4 := ((mem_sep).1 h3).2
    rw [mem_upair, or_self] at h4; exact h4.symm
  refine h.ctblComplete_iff.2 fun A hA => ⟨y, hy, fun n hn => ?_⟩
  have h2 := hA n hn
  rw [(hc n hn).2] at h2
  rw [h1 n hn]; exact (mem_prin.1 h2).2

end Homogeneous

/-! ### Absoluteness of disjointness -/

section Disjoint

/-- The triples `(s, t, u)` with `(s, t) ∈ T` and `(s, u) ∈ U`. -/
noncomputable def MS.trip {V : Type u} [L.Structure V] [IsZF V] (T U : V) : V :=
  sep (prod (dom T) (prod (ran T) (ran U))) fun p =>
    opair (pfst p) (pfst (psnd p)) ∈ T ∧ opair (pfst p) (psnd (psnd p)) ∈ U

/-- The relation "one step longer" on these triples. -/
noncomputable def MS.stepT {V : Type u} [L.Structure V] [IsZF V] (T U : V) : V :=
  sep (prod (trip T U) (trip T U)) fun q =>
    dom (pfst (pfst q)) = succ (dom (pfst (psnd q))) ∧
    pfst (psnd q) = rst (pfst (pfst q)) (dom (pfst (psnd q))) ∧
    pfst (psnd (psnd q)) = rst (pfst (psnd (pfst q))) (dom (pfst (psnd q))) ∧
    psnd (psnd (psnd q)) = rst (psnd (psnd (pfst q))) (dom (pfst (psnd q)))

variable {V : Type u} [L.Structure V] [IsZF V] {X Z Z' T U s t u s' t' u' : V}

theorem MS.mem_trip {p : V} : p ∈ trip T U ↔
    ∃ s t u, p = opair s (opair t u) ∧ opair s t ∈ T ∧ opair s u ∈ U := by
  rw [trip, mem_sep, mem_prod]
  constructor
  · rintro ⟨⟨s, q, -, hq, rfl⟩, h⟩
    obtain ⟨t, u, -, -, rfl⟩ := mem_prod.1 hq
    simp only [pfst_opair, psnd_opair] at h
    exact ⟨s, t, u, rfl, h⟩
  · rintro ⟨s, t, u, rfl, h1, h2⟩
    simp only [pfst_opair, psnd_opair]
    exact ⟨⟨s, _, mem_dom.2 ⟨t, h1⟩, opair_mem_prod.2 ⟨mem_ran.2 ⟨s, h1⟩, mem_ran.2 ⟨s, h2⟩⟩, rfl⟩,
      h1, h2⟩

theorem MS.opair_mem_trip : opair s (opair t u) ∈ trip T U ↔ opair s t ∈ T ∧ opair s u ∈ U := by
  rw [mem_trip]
  constructor
  · rintro ⟨s', t', u', h, h1⟩
    obtain ⟨rfl, h2⟩ := opair_inj.1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact h1
  · exact fun h => ⟨s, t, u, rfl, h⟩

theorem MS.opair_mem_stepT {p q : V} : opair p q ∈ stepT T U ↔ (p ∈ trip T U ∧ q ∈ trip T U) ∧
    dom (pfst p) = succ (dom (pfst q)) ∧ pfst q = rst (pfst p) (dom (pfst q)) ∧
    pfst (psnd q) = rst (pfst (psnd p)) (dom (pfst q)) ∧
    psnd (psnd q) = rst (psnd (psnd p)) (dom (pfst q)) := by
  rw [stepT, mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

/-- Two projections have a common element if and only if the relation `stepT` has an infinite
descending sequence. -/
theorem MS.desc_stepT_iff (hT : IsTr X Z T) (hU : IsTr X Z' U) :
    Desc (stepT T U) ↔ ∃ x, x ∈ projM T X Z ∧ x ∈ projM U X Z' := by
  constructor
  · rintro ⟨f, hf, h⟩
    have h1 : ∀ n, n ∈ (omega : V) → app f n ∈ trip T U := fun n hn =>
      (opair_mem_stepT.1 (h n hn)).1.2
    have h2 : ∀ n, n ∈ (omega : V) → opair (pfst (app f n)) (pfst (psnd (app f n))) ∈ T ∧
        opair (pfst (app f n)) (psnd (psnd (app f n))) ∈ U := fun n hn => by
      obtain ⟨s, t, u, h2, h3⟩ := mem_trip.1 (h1 n hn)
      rw [h2]; simp only [pfst_opair, psnd_opair]; exact h3
    obtain ⟨x, hx, hx1, hx2⟩ := exists_glue (c := lam omega fun n => pfst (app f n)) (Y := X)
      fun n hn => by
        have h3 := hT.of_mem (h2 n hn).1
        have h4 := (opair_mem_stepT.1 (h n hn)).2
        rw [app_lam hn, app_lam (succ_mem_omega hn)]
        exact ⟨dom_mem_omega h3.1, isFunc_of_mem_FinSeq h3.1, h4.1, h4.2.1⟩
    obtain ⟨y, hy, hy1, -⟩ := exists_glue (c := lam omega fun n => pfst (psnd (app f n))) (Y := Z)
      fun n hn => by
        have h3 := hT.of_mem (h2 n hn).1
        have h5 := hT.of_mem (h2 _ (succ_mem_omega hn)).1
        have h4 := (opair_mem_stepT.1 (h n hn)).2
        rw [app_lam hn, app_lam (succ_mem_omega hn), h3.2.2, h5.2.2]
        exact ⟨dom_mem_omega h3.1, h3.2.2 ▸ isFunc_of_mem_FinSeq h3.2.1, h4.1, h4.2.2.1⟩
    obtain ⟨z, hz, hz1, -⟩ := exists_glue (c := lam omega fun n => psnd (psnd (app f n))) (Y := Z')
      fun n hn => by
        have h3 := hU.of_mem (h2 n hn).2
        have h5 := hU.of_mem (h2 _ (succ_mem_omega hn)).2
        have h4 := (opair_mem_stepT.1 (h n hn)).2
        rw [app_lam hn, app_lam (succ_mem_omega hn), h3.2.2, h5.2.2]
        exact ⟨dom_mem_omega h3.1, h3.2.2 ▸ isFunc_of_mem_FinSeq h3.2.1, h4.1, h4.2.2.2⟩
    refine ⟨x, mem_projM.2 ⟨hx, y, hy, fun n hn => ?_⟩, mem_projM.2 ⟨hx, z, hz, fun n hn => ?_⟩⟩
    · have h3 := hx1 n hn
      have h4 := hx2 n hn
      have h5 := hy1 n hn
      rw [app_lam hn] at h3 h4 h5
      have h6 := hT.rst_mem (h2 n hn).1 hn
      rw [(hT.of_mem (h2 n hn).1).2.2] at h5
      rwa [h3, h5, rst_rst h4, rst_rst h4] at h6
    · have h3 := hx1 n hn
      have h4 := hx2 n hn
      have h5 := hz1 n hn
      rw [app_lam hn] at h3 h4 h5
      have h6 := hU.rst_mem (h2 n hn).2 hn
      rw [(hU.of_mem (h2 n hn).2).2.2] at h5
      rwa [h3, h5, rst_rst h4, rst_rst h4] at h6
  · rintro ⟨x, hxT, hxU⟩
    obtain ⟨hx, y, hy, h1⟩ := mem_projM.1 hxT
    obtain ⟨-, z, hz, h2⟩ := mem_projM.1 hxU
    refine ⟨lam omega fun n => opair (rst x n) (opair (rst y n) (rst z n)), isFn_lam _,
      fun n hn => ?_⟩
    have hn' := succ_mem_omega hn
    rw [app_lam hn, app_lam hn', opair_mem_stepT]
    simp only [pfst_opair, psnd_opair]
    rw [dom_rst_branch hx hn, dom_rst_branch hx hn', rst_rst (subset_succ n),
      rst_rst (subset_succ n), rst_rst (subset_succ n)]
    exact ⟨⟨opair_mem_trip.2 ⟨h1 _ hn', h2 _ hn'⟩, opair_mem_trip.2 ⟨h1 n hn, h2 n hn⟩⟩, rfl, rfl,
      rfl, rfl⟩

variable {W : Type u} {M : Type v} [L.Structure W] [L.Structure M]

theorem MS.map_stepT [IsZF W] [IsZF M] (e : EndEmb W M) (T U : W) :
    e (stepT T U) = stepT (e T) (e U) := by
  have h1 : e (trip T U) = trip (e T) (e U) := by
    rw [trip, trip, ← e.map_dom, ← e.map_ran, ← e.map_ran, ← e.map_prod, ← e.map_prod]
    exact e.map_sep fun p _ => by
      simp only [← e.map_pfst, ← e.map_psnd, ← e.map_opair, e.mem_iff]
  rw [stepT, stepT, ← h1, ← e.map_prod]
  exact e.map_sep fun p _ => by
    simp only [← e.map_pfst, ← e.map_psnd, ← e.map_dom, ← e.map_rst, ← e.map_succ, e.eq_iff]

theorem MS.isTr_map [IsZF W] [IsZF M] (e : EndEmb W M) {X Z T : W} (hT : IsTr X Z T) :
    IsTr (e X) (e Z) (e T) := by
  refine ⟨fun z hz => ?_, fun s t n h1 hn => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hz
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 w hw
    exact ⟨e n, e.mem_omega_iff.2 hn, e s, e t, e.isFunc_iff.2 hs, e.isFunc_iff.2 ht,
      e.map_opair s t⟩
  · obtain ⟨s, t, h2, rfl, rfl⟩ := e.opair_mem.1 h1
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    rw [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff]
    exact hT.2 s t n h2 hn'

/-- The projections of two trees of a model `W` of ZFC have a common element in an end extension
only if they have one in `W`. -/
theorem MS.exists_mem_projM_iff [IsZFC W] [IsZF M] (e : EndEmb W M) {X Z Z' T U : W}
    (hT : IsTr X Z T) (hU : IsTr X Z' U) :
    (∃ x, x ∈ projM (e T) (e X) (e Z) ∧ x ∈ projM (e U) (e X) (e Z')) ↔
      ∃ x, x ∈ projM T X Z ∧ x ∈ projM U X Z' := by
  rw [← desc_stepT_iff (isTr_map e hT) (isTr_map e hU), ← map_stepT, e.desc_iff,
    desc_stepT_iff hT hU]

end Disjoint

/-! ### Homogeneity systems in small extensions -/

section HomogeneousStar

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z T μ θ x : V} {ℙ : ForcingNotion V}
  (G : Generic ℙ)

/-- The extension of a principal measure is principal. -/
theorem MS.stm_prin {a : V} (ha : a ∈ FinSeq Z) (h : IsMeasFor ℙ.P (FinSeq Z) (prin (FinSeq Z) a)) :
    stm G Z (prin (FinSeq Z) a) = prin (FinSeq (G.chkEmb Z)) (G.chkEmb a) := by
  refine eq_prin_of_mem (h.isMeas₁_stm G).ult ?_
  rw [← G.chkEmb.map_upair, stm_eq, chk_mem_ustar_iff G h.meas.ult]
  exact singleton_mem_prin ha

/-- **The projection of `ms(μ, θ)` in a small extension** is `Y^ω \ S_{μ*}`, for an ordinal `θ` that
does not inject into `Z` in `V`.

If `|P| ≤ |Z|`, then `θ` does not inject into `Z` in `V[G]` either, and the argument in `V` applies.
If `|Z| < |P|`, then `|Z| < κ`, and all the measures `μ_s` are principal. The cardinal `|Z|⁺` of `V`
can be collapsed in this case, but every tower `μ*_x` is countably complete, and both sides are
empty. -/
theorem IsHomog.projM_ms_chk (h : IsHomog κ Y Z μ) (hκ : IsOrd κ) (hℙ : SizeLt ℙ.P κ)
    (hθ : IsOrd θ) (hZ : ¬ θ ≼ᶜ Z) :
    projM (G.chkEmb (ms Y Z μ θ)) (G.chkEmb Y) (G.chkEmb (msB Y Z μ θ)) =
      funcs omega (G.chkEmb Y) \ homS (G.chkEmb Y) (sysS G Z μ) := by
  have h0 := h.isSysFor hκ hℙ
  have hs := isHomog_sysS G hκ hℙ h
  rw [h0.msB_star G hθ, h0.ms_star G hθ fun s n hs hn => by
    have h1 := subset_of_mem_omega (dom_mem_omega hs) hn
    have h2 := mem_omega_of_mem (dom_mem_omega hs) hn
    have h3 := h.proj_rst (rst_mem_FinSeq_of_mem_omega hs h2)
      (mem_omega_of_mem h2 (mem_succ.2 (.inr rfl)))
    rwa [rst_rst (subset_succ n)] at h3]
  refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_funcs.2 (mem_projM.1 hx).1, fun h1 =>
    hs.notMem_projM_ms h1 hx⟩, fun hx => ?_⟩
  obtain ⟨hx, hxS⟩ := mem_sdiff.1 hx
  replace hx := mem_funcs.1 hx
  have hc : ¬ CtblComplete (twr (sysS G Z μ) x) := fun hc => hxS (mem_homS.2 ⟨hx, hc⟩)
  have hω : omega ≼ᶜ Z := (leC_total omega Z).resolve_right fun h1 => by
    have h2 := G.chkEmb.leC h1
    rw [G.chkEmb.map_omega] at h2
    exact hc ((hs.isTower hx).ctblComplete_of_countable h2)
  rcases leC_total ℙ.P Z with h1 | h1
  · exact hs.mem_projM_ms_of_notMem (G.chkEmb.isOrd_iff.2 hθ) (not_leC_chk_of_leC G hZ hω h1) hx hxS
  · refine (hc ((hs.isTower hx).ctblComplete_of_prin fun n hn => ?_)).elim
    have h2 := hx.rst_mem_FinSeq hn
    rw [← G.chkEmb.map_FinSeq] at h2
    obtain ⟨s, hs', h3⟩ := G.chkEmb.mem_map.1 h2
    obtain ⟨a, ha, h4⟩ := (h.isMeas hs').exists_eq_prin hκ
      (SizeLt.mono ((FinSeq_leC_self hω).trans h1) hℙ)
    refine ⟨G.chkEmb a, by rw [← G.chkEmb.map_FinSeq]; exact G.chkEmb.mem_iff.2 ha, ?_⟩
    rw [app_twr hn, h3, h0.app_sysS G hs', h4]
    exact stm_prin G ha (h4 ▸ h0.meas s hs')

end HomogeneousStar

end DerivedModel
