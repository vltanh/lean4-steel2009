module

public import DerivedModel.Section2.ClosureProducts

/-!
# Homogeneity systems from towers

Constructions of homogeneity systems for the closure properties of the homogeneous sets that are
stated after Definition 2.4 of J. R. Steel, *The derived model theorem*, and for Remark 2.6.

* `exists_branch_of_mono`: an increasing sequence of finite sequences of unbounded lengths has a
  common extension. `exists_branch_extending`: a finite sequence is an initial segment of an
  infinite one. `exists_greatest`: a property of natural numbers has a greatest instance below a
  bound.
* `IsSlow κ X Z l D`, `slowSys X Z l D`: for `s ∈ X^{<ω}` let `l_s` be a measure on `Z^{D(s)}`, such
  that `l_s` projects to `l_{s ↾ m}`. The dimension `D(s) ≤ dom s` may grow slower than the length
  of `s`. The measures are transferred to the sequences of length `dom s` by
  `u ↦ ⟨u ↾ D(s ↾ (i + 1)) : i < dom s⟩`. `IsSlow.isHomog`: this gives a homogeneity system.
  `IsSlow.mem_homS_iff`: if the measures `l_{x ↾ n}` run through a tower, `x` belongs to the set of
  the system if and only if the tower is countably complete.
* `IsMeasTower.ctblComplete_of_prin`: towers of principal measures are countably complete.
  `isHomK_funcs`: the set `Y^ω` is `κ`-homogeneous for every `κ`.
* `descM K U n`: the measures `ν_n` on `K^n` with `ν_{n + 1}(A) = 1` if and only if for `U`-almost
  all `α`, `w ⌢ α ∈ A` for `ν_n`-almost all `w`; `isMeasOn_descM`, `isDim_descM`,
  `isMeasTower_descM`. For a nonprincipal measure `U` on a measurable cardinal almost all `w` are
  descending (`ae_descM`), and the tower is not countably complete (`not_ctblComplete_descM`).
* `closedSys`, `isHomK_closed`: if `κ` is a measurable cardinal, the closed subsets of `X^ω` are
  `κ`-homogeneous.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Chains of finite sequences -/

section Chains

variable {V : Type u} [L.Structure V] [IsZF V] {X Z N c s x : V}

/-- An increasing sequence of finite sequences of unbounded lengths has a common extension. -/
theorem exists_branch_of_mono (hc : ∀ i, i ∈ (omega : V) → app c i ∈ FinSeq Z)
    (hm : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j → app c i ⊆ app c j)
    (hu : ∀ m, m ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ m ⊆ dom (app c i)) :
    ∃ x, IsFunc x omega Z ∧ ∀ i, i ∈ (omega : V) → app c i = rst x (dom (app c i)) := by
  have hr : ∀ i j m, i ∈ (omega : V) → j ∈ (omega : V) → m ⊆ dom (app c i) → m ⊆ dom (app c j) →
      rst (app c i) m = rst (app c j) m := by
    have key : ∀ i j m, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j → m ⊆ dom (app c i) →
        rst (app c i) m = rst (app c j) m := fun i j m hi hj hij h1 => by
      rw [((FinSeq_subset_iff (hc i hi) (hc j hj)).1 (hm i j hi hj hij)).2, rst_rst h1]
    intro i j m hi hj h1 h2
    rcases omega_total hi hj with h | h
    · exact key i j m hi hj h h1
    · exact (key j i m hj hi h h2).symm
  obtain ⟨d, -, hd⟩ := exists_fn_of_unique (R := fun m y => ∃ i, i ∈ (omega : V) ∧
      m ⊆ dom (app c i) ∧ y = rst (app c i) m) omega
    (fun m hm' => by obtain ⟨i, hi, h1⟩ := hu m hm'; exact ⟨_, i, hi, h1, rfl⟩)
    fun m _ y z ⟨i, hi, h1, h2⟩ ⟨j, hj, h3, h4⟩ => by rw [h2, h4]; exact hr i j m hi hj h1 h3
  obtain ⟨x, hx, h1⟩ := exists_branch_of_chain (c := d) (Z := Z) fun n hn => by
    obtain ⟨i, hi, h2, h3⟩ := hd n hn
    obtain ⟨j, hj, h4, h5⟩ := hd _ (succ_mem_omega hn)
    have h6 : n ⊆ dom (app c j) := Subset.trans (subset_succ_self n) h4
    refine ⟨h3 ▸ mem_pw.2 ⟨rst_mem_FinSeq_of_mem_omega (hc i hi) hn, dom_rst (hc i hi) h2⟩, ?_⟩
    rw [h3, h5, rst_rst (subset_succ_self n)]; exact hr i j n hi hj h2 h6
  refine ⟨x, hx, fun i hi => ?_⟩
  have hdi := dom_mem_omega (hc i hi)
  obtain ⟨j, hj, h2, h3⟩ := hd _ hdi
  rw [h1 _ hdi, h3, hr j i _ hj hi h2 (Subset.refl _), rst_dom_self (hc i hi)]

/-- A finite sequence of elements of `X` is an initial segment of an element of `X^ω`, if `X^ω` is
nonempty. -/
theorem exists_branch_extending (hs : s ∈ FinSeq X) (hx : IsFunc x omega X) :
    ∃ y, IsFunc y omega X ∧ rst y (dom s) = s := by
  have hsf := isFunc_of_mem_FinSeq hs
  have hd := mem_omega_subset (dom_mem_omega hs)
  obtain ⟨y, hy, h⟩ := exists_fn_of_unique (R := fun j v => (j ∈ dom s ∧ v = app s j) ∨
    (j ∉ dom s ∧ v = app x j)) (omega : V)
      (fun j _ => by
        by_cases hj : j ∈ dom s
        · exact ⟨_, Or.inl ⟨hj, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨hj, rfl⟩⟩)
      fun j _ v w h1 h2 => by
        rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
        · rfl
        · exact absurd h1 h2
        · exact absurd h2 h1
        · rfl
  refine ⟨y, hy.isFunc fun j hj => ?_, IsFn.ext (hy.rst hd) hsf.isFn fun j hj => ?_⟩
  · rcases h j hj with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact hsf.app_mem h1
    · rw [h2]; exact hx.app_mem hj
  · rw [hy.app_rst hd hj]
    rcases h j (hd j hj) with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd hj h1

/-- A property of natural numbers that holds for `0` has a greatest instance below `N`. -/
theorem exists_greatest {P : V → Prop} (hN : N ∈ (omega : V)) (h0 : P ∅)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∃ n, n ∈ (omega : V) ∧ n ⊆ N ∧ P n ∧ ∀ m, m ∈ (omega : V) → m ⊆ N → P m → m ⊆ n := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  refine omega_induction (P := fun N => ∃ n, n ∈ (omega : V) ∧ n ⊆ N ∧ P n ∧
    ∀ m, m ∈ (omega : V) → m ⊆ N → P m → m ⊆ n) (by prove_def) ?_ (fun N hN ih => ?_) hN
  · exact ⟨∅, empty_mem_omega, Subset.refl _, h0, fun m _ h _ => h⟩
  · have hO := isOrd_of_mem_omega hN
    by_cases h : P (succ N)
    · exact ⟨_, succ_mem_omega hN, Subset.refl _, h, fun m _ h _ => h⟩
    · obtain ⟨n, hn, h1, h2, h3⟩ := ih
      refine ⟨n, hn, Subset.trans h1 (subset_succ_self N), h2, fun m hm h4 h5 => h3 m hm ?_ h5⟩
      rcases mem_succ.1 (mem_succ_of_subset hm (succ_mem_omega hN) h4) with h6 | h6
      · rcases mem_succ.1 h6 with h7 | rfl
        · exact hO.1 m h7
        · exact Subset.refl _
      · exact absurd (h6 ▸ h5) h

end Chains

/-! ### Slow systems -/

section Slow

variable {V : Type u} [L.Structure V] {κ X Z l D s x ν u : V}

section ZF

variable [IsZF V] {n : ℕ}

/-- The sequence `⟨u ↾ D(s ↾ (i + 1)) : i < k⟩` for `s` of length `k`. -/
noncomputable def slowS (D s u : V) : V := lam (dom s) fun i => rst u (app D (rst s (succ i)))

@[defn] protected theorem DT.slowS {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => slowS (f c) (g c) (h c) := by unfold DerivedModel.slowS; prove_def

/-- The homogeneity system over `X` that is given by measures `l_s` on `Z^{D(s)}`, for a function
`D` on `X^{<ω}` with `D(s) ≤ dom s` that need not be strictly increasing. The measure `l_s` is
transferred to the sequences of length `dom s` by `slowS`. -/
noncomputable def slowSys (X Z l D : V) : V := lam (FinSeq X) fun s =>
  img (FinSeq Z) (FinSeq (FinSeq Z)) (slowS D s) (app l s)

end ZF

section ZFC

variable [IsZFC V]

theorem slowS_mem_pw (hs : s ∈ FinSeq X) (hD : ∀ s, s ∈ FinSeq X → app D s ∈ (omega : V))
    (hu : u ∈ FinSeq Z) : slowS D s u ∈ pw (FinSeq Z) (dom s) :=
  lam_mem_pw (dom_mem_omega hs) fun i hi => rst_mem_FinSeq_of_mem_omega hu
    (hD _ (rst_mem_FinSeq_of_mem_omega hs
      (succ_mem_omega (mem_omega_of_mem (dom_mem_omega hs) hi))))

/-- The conditions on the measures `l_s` and their dimensions `D(s)`. -/
structure IsSlow (κ X Z l D : V) : Prop where
  meas₁ : ∀ s, s ∈ FinSeq X → IsMeasOn₁ (FinSeq Z) (app l s)
  meas : ∀ s, s ∈ FinSeq X → IsMeasOn κ (FinSeq Z) (app l s)
  dim : ∀ s, s ∈ FinSeq X → IsDim Z (app l s) (app D s)
  proj : ∀ s m, s ∈ FinSeq X → m ∈ (omega : V) → Projects Z (app l s) (app l (rst s m))

namespace IsSlow

variable (h : IsSlow κ X Z l D)

include h

theorem mem_omega (hs : s ∈ FinSeq X) : app D s ∈ (omega : V) := (h.dim s hs).mem_omega

theorem mono (hs : s ∈ FinSeq X) {m : V} (hm : m ∈ (omega : V)) : app D (rst s m) ⊆ app D s := by
  have hs' := rst_mem_FinSeq_of_mem_omega hs hm
  exact (h.proj s m hs hm).dim_subset (h.meas₁ s hs).ult (h.meas₁ _ hs').ult (h.dim s hs)
    (h.dim _ hs')

theorem ae_iff (hs : s ∈ FinSeq X) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (FinSeq (FinSeq Z)) P ∈ app (slowSys X Z l D) s ↔
      sep (FinSeq Z) (fun u => P (slowS D s u)) ∈ app l s := by
  rw [slowSys, app_lam hs]
  exact ae_img_iff (h.meas₁ s hs).ult (ae_of_forall (h.meas₁ s hs).ult fun u hu =>
    (mem_pw.1 (slowS_mem_pw hs (fun _ => h.mem_omega) hu)).1)

theorem rst_slowS (hs : s ∈ FinSeq X) {m : V} (hm : m ∈ (omega : V)) (hms : m ⊆ dom s) :
    rst (slowS D s u) m = slowS D (rst s m) (rst u (app D (rst s m))) := by
  rw [slowS, rst_lam (by prove_def) hms, slowS, dom_rst hs hms]
  refine lam_congr fun i hi => ?_
  have h1 := succ_subset_of_mem hm hi
  have h2 := h.mono (rst_mem_FinSeq_of_mem_omega hs hm) (succ_mem_omega (mem_omega_of_mem hm hi))
  rw [rst_rst h1] at h2 ⊢
  rw [rst_rst h2]

/-- A slow system is a homogeneity system. -/
theorem isHomog : IsHomog κ X (FinSeq Z) (slowSys X Z l D) := by
  have hF : ∀ s, s ∈ FinSeq X → sep (FinSeq Z) (fun u => slowS D s u ∈ FinSeq (FinSeq Z)) ∈
      app l s := fun s hs => ae_of_forall (h.meas₁ s hs).ult fun u hu =>
    (mem_pw.1 (slowS_mem_pw hs (fun _ => h.mem_omega) hu)).1
  have h1 : ∀ s, s ∈ FinSeq X → IsMeasOn₁ (FinSeq (FinSeq Z)) (app (slowSys X Z l D) s) :=
    fun s hs => by rw [slowSys, app_lam hs]; exact (h.meas₁ s hs).image (hF s hs)
  have hd : ∀ s, s ∈ FinSeq X → IsDim (FinSeq Z) (app (slowSys X Z l D) s) (dom s) := fun s hs =>
    ⟨dom_mem_omega hs, by
      rw [pw, h.ae_iff hs]
      exact ae_of_forall (h.meas₁ s hs).ult fun u hu =>
        (mem_pw.1 (slowS_mem_pw hs (fun _ => h.mem_omega) hu)).2⟩
  refine ⟨(isFn_lam _).isFunc fun s hs => mem_meas₁.2 (h1 s hs), fun s hs => mem_meas.2 ?_, hd,
    fun s t hs ht hst => ?_⟩
  · rw [slowSys, app_lam hs]; exact (h.meas s hs).image (hF s hs)
  · obtain ⟨hdst, hst'⟩ := (FinSeq_subset_iff hs ht).1 hst
    have hm := dom_mem_omega hs
    refine projects_of (h1 t ht).ult (h1 s hs).ult (hd t ht) (hd s hs) hdst fun A hA => ?_
    have h2 := (h.ae_iff hs).1 ((mem_iff_ae ((h1 s hs).ult.sub A hA)).1 hA)
    have h3 := h.proj t _ ht hm
    rw [← hst'] at h3
    rw [h.ae_iff ht]
    refine ae_mono (h.meas₁ t ht).ult ((h3.ae_iff (h.meas₁ t ht).ult (h.meas₁ s hs).ult
      (h.dim s hs)).1 h2) fun u _ h4 => ?_
    rw [h.rst_slowS ht hm hdst, ← hst']; exact h4

/-- Let `ν` be a tower on `Z`, let `x ∈ X^ω`, and let `l_{x ↾ n}` be the measure of `ν` with the
index `D(x ↾ n)`. If these indices are unbounded, then `x` belongs to the set of the slow system if
and only if `ν` is countably complete. -/
theorem mem_homS_iff (hx : IsFunc x omega X) (hν : IsMeasTower Z omega ν)
    (he : ∀ n, n ∈ (omega : V) → app l (rst x n) = app ν (app D (rst x n)))
    (hu : ∀ m, m ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ m ⊆ app D (rst x n)) :
    x ∈ homS X (slowSys X Z l D) ↔ CtblComplete ν := by
  have hs : ∀ {n}, n ∈ (omega : V) → rst x n ∈ FinSeq X := fun hn => hx.rst_mem_FinSeq hn
  have hdom : ∀ {n}, n ∈ (omega : V) → dom (rst x n) = n := fun hn => dom_rst_branch hx hn
  have hdm : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j →
      app D (rst x i) ⊆ app D (rst x j) := fun {i j} hi hj hij => by
    have h1 := h.mono (hs hj) hi
    rwa [rst_rst hij] at h1
  rw [h.isHomog.mem_homS_iff hx, hν.ctblComplete_iff]
  constructor
  · intro hc B hB
    have hB' : ∀ m, m ∈ (omega : V) → sep (FinSeq Z) (fun u => dom u = m ∧
        ∀ k, k ∈ succ m → rst u k ∈ app B k) ∈ app ν m := fun m hm => hν.isCohSeq.sep_mem hB hm
    obtain ⟨G, hG, h1⟩ := hc (lam omega fun n => sep (FinSeq (FinSeq Z)) fun v =>
        ∃ u, (u ∈ FinSeq Z ∧ dom u = app D (rst x n) ∧
          ∀ k, k ∈ succ (app D (rst x n)) → rst u k ∈ app B k) ∧ v = slowS D (rst x n) u)
      fun n hn => by
        rw [app_lam hn, h.ae_iff (hs hn)]
        refine ae_mono (h.meas₁ _ (hs hn)).ult (he n hn ▸ hB' _ (h.mem_omega (hs hn)))
          fun u hu h2 => ⟨u, ⟨hu, h2⟩, rfl⟩
    have key : ∀ j, j ∈ (omega : V) → ∃ u, (u ∈ FinSeq Z ∧ dom u = app D (rst x (succ j)) ∧
        ∀ k, k ∈ succ (app D (rst x (succ j))) → rst u k ∈ app B k) ∧
        ∀ i, i ∈ (omega : V) → i ⊆ j → app G i = rst u (app D (rst x (succ i))) := fun j hj => by
      have hj1 := succ_mem_omega hj
      have h2 := h1 _ hj1
      rw [app_lam hj1] at h2
      obtain ⟨-, u, hu, h3⟩ := (mem_sep).1 h2
      refine ⟨u, hu, fun i hi hij => ?_⟩
      have hi' := mem_succ_of_subset hi hj hij
      rw [← hG.app_rst (mem_omega_subset hj1) hi', h3, slowS, hdom hj1, app_lam hi',
        rst_rst (succ_subset_of_mem hj1 hi')]
    have key' : ∀ j, j ∈ (omega : V) → app G j ∈ FinSeq Z ∧ dom (app G j) = app D (rst x (succ j)) ∧
        (∀ k, k ∈ succ (app D (rst x (succ j))) → rst (app G j) k ∈ app B k) ∧
        ∀ i, i ∈ (omega : V) → i ⊆ j → app G i ⊆ app G j := fun j hj => by
      obtain ⟨u, hu, h2⟩ := key j hj
      have h3 : app G j = u := by
        rw [h2 j hj (Subset.refl j)]; exact rst_mem_pw_self (mem_pw.2 ⟨hu.1, hu.2.1⟩)
      rw [h3]
      exact ⟨hu.1, hu.2.1, hu.2.2, fun i hi hij => by rw [h2 i hi hij]; exact rst_subset⟩
    have hub : ∀ m, m ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ m ⊆ app D (rst x (succ i)) :=
      fun m hm => by
        obtain ⟨n, hn, h2⟩ := hu m hm
        exact ⟨n, hn, Subset.trans h2 (hdm hn (succ_mem_omega hn) (subset_succ_self n))⟩
    obtain ⟨g, hg, h2⟩ := exists_branch_of_mono (c := G) (Z := Z) (fun i hi => (key' i hi).1)
      (fun i j hi hj hij => (key' j hj).2.2.2 i hi hij) fun m hm => by
        obtain ⟨i, hi, h2⟩ := hub m hm
        exact ⟨i, hi, by rwa [(key' i hi).2.1]⟩
    refine ⟨g, hg, fun m hm => ?_⟩
    obtain ⟨i, hi, h3⟩ := hub m hm
    obtain ⟨-, h5, h6, -⟩ := key' i hi
    have h7 := h6 m (mem_succ_of_subset hm (h.mem_omega (hs (succ_mem_omega hi))) h3)
    rwa [h2 i hi, h5, rst_rst h3] at h7
  · intro hc A hA
    obtain ⟨g, hg, h1⟩ := hc (lam omega fun m => sep (FinSeq Z) fun u => ∀ n, n ∈ (omega : V) →
      app D (rst x n) = m → slowS D (rst x n) u ∈ app A n) fun m hm => by
        rw [app_lam hm]
        refine (hν.isMeasOn₁ hm).ae_ball (LeC.refl _)
          (P := fun n u => app D (rst x n) = m → slowS D (rst x n) u ∈ app A n) fun n hn => ?_
        by_cases h2 : app D (rst x n) = m
        · have h3 := (h.ae_iff (hs hn)).1 ((mem_iff_ae
            ((h.isHomog.app_mem (hs hn)).ult.sub _ (hA n hn))).1 (hA n hn))
          rw [he n hn, h2] at h3
          exact ae_mono (hν.isUltOn hm) h3 fun _ _ h4 _ => h4
        · exact ae_of_forall (hν.isUltOn hm) fun _ _ h4 => (h2 h4).elim
    refine ⟨lam omega fun i => rst g (app D (rst x (succ i))), (isFn_lam _).isFunc fun i hi => ?_,
      fun n hn => ?_⟩
    · rw [app_lam hi]; exact hg.rst_mem_FinSeq (h.mem_omega (hs (succ_mem_omega hi)))
    · have h2 := h1 _ (h.mem_omega (hs hn))
      rw [app_lam (h.mem_omega (hs hn))] at h2
      have h3 := ((mem_sep).1 h2).2 n hn rfl
      rw [rst_lam (by prove_def) (mem_omega_subset hn)]
      convert h3 using 1
      rw [slowS, hdom hn]
      refine lam_congr fun i hi => ?_
      have h4 := succ_subset_of_mem hn hi
      rw [rst_rst h4, rst_rst (hdm (succ_mem_omega (mem_omega_of_mem hn hi)) hn h4)]

end IsSlow

end ZFC

end Slow

/-! ### Principal measures -/

section Principal

variable {V : Type u} [L.Structure V] [IsZF V] {κ Y Z μ : V}

/-- A tower of principal measures is countably complete. -/
theorem IsMeasTower.ctblComplete_of_prin (h : IsMeasTower Z omega μ)
    (hp : ∀ n, n ∈ (omega : V) → ∃ a, a ∈ FinSeq Z ∧ app μ n = prin (FinSeq Z) a) :
    CtblComplete μ := by
  have hinj : ∀ a b, a ∈ FinSeq Z → prin (FinSeq Z) a = prin (FinSeq Z) b → b = a :=
    fun a b ha hab => by
      have h1 := (mem_prin.1 (hab ▸ singleton_mem_prin ha)).2
      rwa [mem_upair, or_self] at h1
  obtain ⟨c, -, hc⟩ := exists_fn_of_unique (R := fun n a => a ∈ FinSeq Z ∧
    app μ n = prin (FinSeq Z) a) omega hp fun n _ a b ha hb =>
      (hinj a b ha.1 (ha.2.symm.trans hb.2)).symm
  obtain ⟨x, hx, h1⟩ := exists_branch_of_chain (c := c) (Z := Z) fun n hn => by
    have hs := succ_mem_omega hn
    refine ⟨?_, ?_⟩
    · have h1 := (h.isDim hn).2
      rw [(hc n hn).2] at h1; exact (mem_prin.1 h1).2
    · have h2 := (h.projects hs (subset_succ_self n) hn).eq_mprj (h.isUltOn hs) (h.isUltOn hn)
        (h.isDim hn)
      rw [(hc n hn).2, (hc _ hs).2, mprj_prin (hc _ hs).1] at h2
      exact (hinj _ _ (hc n hn).1 h2).symm
  refine h.ctblComplete_iff.2 fun A hA => ⟨x, hx, fun n hn => ?_⟩
  have h2 := hA n hn
  rw [(hc n hn).2] at h2
  rw [h1 n hn]; exact (mem_prin.1 h2).2

/-- The set `Y^ω` is `κ`-homogeneous for every `κ`, by a system of principal measures. -/
theorem isHomK_funcs (κ Y : V) : IsHomK κ Y (funcs omega Y) := by
  have hz : ∀ {s}, s ∈ FinSeq Y → lam (dom s) (fun _ => ∅) ∈ pw (omega : V) (dom s) := fun hs =>
    (mem_pw_iff (dom_mem_omega hs)).2 ((isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact empty_mem_omega)
  have hap : ∀ {s}, s ∈ FinSeq Y → app (lam (FinSeq Y) fun s =>
      prin (FinSeq omega) (lam (dom s) fun _ => ∅)) s =
        prin (FinSeq omega) (lam (dom s) fun _ => ∅) := fun hs => app_lam hs
  have hsys : IsHomog κ Y omega (lam (FinSeq Y) fun s =>
      prin (FinSeq omega) (lam (dom s) fun _ => ∅)) := by
    refine ⟨(isFn_lam _).isFunc fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
      fun s t hs ht hst => ?_⟩
    · rw [hap hs]; exact mem_meas₁.2 (isMeasOn₁_prin (mem_pw.1 (hz hs)).1)
    · rw [hap hs]; exact mem_meas.2 (isMeasOn_prin (mem_pw.1 (hz hs)).1 κ)
    · rw [hap hs]
      have h1 := isDim_prin (mem_pw.1 (hz hs)).1
      rwa [(mem_pw.1 (hz hs)).2] at h1
    · rw [hap hs, hap ht]
      have h1 := isDim_prin (mem_pw.1 (hz ht)).1
      rw [(mem_pw.1 (hz ht)).2] at h1
      have h2 := projects_mprj (isUltOn_prin (mem_pw.1 (hz ht)).1) h1 (dom_mem_omega hs)
        (dom_subset hst)
      rwa [mprj_prin (mem_pw.1 (hz ht)).1, IsFn.ext ((isFn_lam _).rst (dom_subset hst))
        (isFn_lam (dom s) (F := fun _ => (∅ : V))) fun i hi => by
          rw [(isFn_lam _).app_rst (dom_subset hst) hi,
            app_lam (dom_subset hst i hi), app_lam hi] ] at h2
  refine ⟨omega, _, hsys, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => homS_subset x hx⟩⟩
  have hx' := mem_funcs.1 hx
  exact mem_homS.2 ⟨hx', (hsys.isMeasTower hx').ctblComplete_of_countable (LeC.refl _)⟩

end Principal

/-! ### An ill-founded tower -/

section Descending

variable {V : Type u} [L.Structure V] {κ K U ν A X T x : V}

section ZF

variable [IsZF V] {n : ℕ}

/-- The product of the measures `U` on `K` and `ν` on `K^{<ω}`: a set `A` has measure one if and
only if for `U`-almost all `α`, `w ⌢ α ∈ A` for `ν`-almost all `w`. -/
noncomputable def stepM (K U ν : V) : V := sep (power (FinSeq K)) fun A =>
  sep K (fun α => sep (FinSeq K) (fun w => snoc w α ∈ A) ∈ ν) ∈ U

@[defn] protected theorem DT.stepM {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => stepM (f c) (g c) (h c) := by unfold DerivedModel.stepM; prove_def

theorem mem_stepM : A ∈ stepM K U ν ↔ A ⊆ FinSeq K ∧
    sep K (fun α => sep (FinSeq K) (fun w => snoc w α ∈ A) ∈ ν) ∈ U := by
  rw [stepM, mem_sep, mem_power]

/-- The measures `ν_n` on `K^n` with `ν_{n + 1}(A) = 1` if and only if for `U`-almost all `α`,
`w ⌢ α ∈ A` for `ν_n`-almost all `w`. For a nonprincipal measure `U` on a measurable cardinal `K`
almost all `w` are descending. -/
noncomputable def descM (K U n : V) : V := natRec (prin (FinSeq K) ∅) (fun _ ν => stepM K U ν) n

@[defn] protected theorem DT.descM {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => descM (f c) (g c) (h c) := by unfold DerivedModel.descM; prove_def

theorem descM_empty : descM K U ∅ = prin (FinSeq K) ∅ := natRec_empty (by prove_def)

theorem descM_succ {m : V} (hm : m ∈ (omega : V)) : descM K U (succ m) = stepM K U (descM K U m) :=
  natRec_succ (H := fun _ ν => stepM K U ν) (by prove_def) hm

theorem ae_stepM_iff {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (FinSeq K) P ∈ stepM K U ν ↔
      sep K (fun α => sep (FinSeq K) (fun w => P (snoc w α)) ∈ ν) ∈ U := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    DP.comp₁ hP hf
  rw [mem_stepM, and_iff_right (show sep (FinSeq K) P ⊆ FinSeq K from
    fun z hz => ((mem_sep hP).1 hz).1)]
  refine ae_congr fun α hα => ae_congr fun w hw => ?_
  rw [mem_sep hP]; exact and_iff_right (snoc_mem_FinSeq hw hα)

theorem isUltOn_stepM (hU : IsUltOn K U) (hν : IsUltOn (FinSeq K) ν) :
    IsUltOn (FinSeq K) (stepM K U ν) := by
  refine ⟨fun A hA => (mem_stepM.1 hA).1, fun A B hA hAB hB => mem_stepM.2 ⟨hB, ?_⟩,
    fun A B hA hB => mem_stepM.2 ⟨fun z hz => (mem_stepM.1 hA).1 z (mem_inter.1 hz).1, ?_⟩,
    fun A hA => or_iff_not_imp_left.2 fun h1 => mem_stepM.2 ⟨fun _ hz => (mem_sdiff.1 hz).1, ?_⟩,
    fun h1 => ?_⟩
  · exact ae_mono hU (mem_stepM.1 hA).2 fun α _ h1 => ae_mono hν h1 fun w _ => hAB _
  · exact ae_mono hU (ae_and hU (mem_stepM.1 hA).2 (mem_stepM.1 hB).2) fun α _ h1 =>
      ae_mono hν (ae_and hν h1.1 h1.2) fun w _ h2 => mem_inter.2 h2
  · refine ae_mono hU ((ae_not_iff hU).2 fun h2 => h1 (mem_stepM.2 ⟨hA, h2⟩)) fun α hα h2 => ?_
    exact ae_mono hν ((ae_not_iff hν).2 h2) fun w hw h3 =>
      mem_sdiff.2 ⟨snoc_mem_FinSeq hw hα, h3⟩
  · obtain ⟨α, -, h2⟩ := ae_exists hU (mem_stepM.1 h1).2
    obtain ⟨w, -, h3⟩ := ae_exists hν h2
    exact notMem_empty _ h3

end ZF

section ZFC

variable [IsZFC V]

theorem isMeasOn_stepM (hU : IsMeasOn κ K U) (hν : IsMeasOn κ (FinSeq K) ν) :
    IsMeasOn κ (FinSeq K) (stepM K U ν) := by
  refine ⟨isUltOn_stepM hU.ult hν.ult, fun F hF hs => (ae_stepM_iff).2 ?_⟩
  refine ae_mono hU.ult (hU.ae_ball' hs
    (P := fun A α => sep (FinSeq K) (fun w => snoc w α ∈ A) ∈ ν)
    fun A hA => (mem_stepM.1 (hF A hA)).2) fun α _ h1 => ?_
  exact hν.ae_ball' hs (P := fun A w => snoc w α ∈ A) h1

theorem isMeasOn_descM (hU : IsMeasOn κ K U) {m : V} (hm : m ∈ (omega : V)) :
    IsMeasOn κ (FinSeq K) (descM K U m) := by
  refine omega_induction (P := fun m => IsMeasOn κ (FinSeq K) (descM K U m)) (by prove_def) ?_
    (fun m hm ih => ?_) hm
  · rw [descM_empty]; exact isMeasOn_prin (empty_mem_FinSeq K) κ
  · rw [descM_succ hm]; exact isMeasOn_stepM hU ih

theorem isDim_descM (hU : IsMeasOn κ K U) {m : V} (hm : m ∈ (omega : V)) :
    IsDim K (descM K U m) m := by
  refine ⟨hm, ?_⟩
  refine omega_induction (P := fun m => pw K m ∈ descM K U m) (by prove_def) ?_
    (fun m hm ih => ?_) hm
  · rw [descM_empty, pw_zero]; exact singleton_mem_prin (empty_mem_FinSeq K)
  · rw [descM_succ hm, pw, ae_stepM_iff]
    refine ae_of_forall hU.ult fun α hα => ae_mono (isMeasOn_descM hU hm).ult ih fun w hw h1 => ?_
    rw [dom_snoc hw hα, h1]

/-- The measures `ν_n` form a tower. -/
theorem isMeasTower_descM (hU : IsMeasOn κ K U) (hω : omega ∈ κ) :
    IsMeasTower K omega (lam omega (descM K U)) := isMeasTower_of_succ fun m hm => by
  have hm1 := succ_mem_omega hm
  have hM := isMeasOn_descM hU hm
  have hM1 := isMeasOn_descM hU hm1
  rw [app_lam hm, app_lam hm1]
  refine ⟨hM.isMeasOn₁ hω, isDim_descM hU hm, projects_of hM1.ult hM.ult (isDim_descM hU hm1)
    (isDim_descM hU hm) (subset_succ_self m) fun A hA => ?_⟩
  rw [descM_succ hm, ae_stepM_iff]
  refine ae_of_forall hU.ult fun α hα => ae_mono hM.ult (ae_and hM.ult
    ((mem_iff_ae (hM.ult.sub A hA)).1 hA) (isDim_descM hU hm).2) fun w hw h1 => ?_
  rw [rst_snoc_of_subset hw hα (h1.2 ▸ Subset.refl _), rst_mem_pw_self (mem_pw.2 ⟨hw, h1.2⟩)]
  exact h1.1

/-- Almost all sequences are descending, for a nonprincipal measure on a measurable cardinal. -/
theorem ae_descM (hκ : IsCard κ) (hω : omega ∈ κ) (hU : IsMeasOn κ κ U) (hn : ∀ α, upair α α ∉ U)
    {m : V} (hm : m ∈ (omega : V)) :
    sep (FinSeq κ) (fun w => dom w = m ∧ ∀ i j, j ∈ dom w → i ∈ j → app w j ∈ app w i) ∈
      descM κ U m := by
  have hI := hU.isInacc hκ hω hn
  have key : ∀ γ, γ ∈ κ → sep (FinSeq κ) (fun w => (∀ i, i ∈ dom w → γ ∈ app w i) ∧
      ∀ i j, j ∈ dom w → i ∈ j → app w j ∈ app w i) ∈ descM κ U m := by
    refine omega_induction (P := fun m => ∀ γ, γ ∈ κ → sep (FinSeq κ) (fun w =>
      (∀ i, i ∈ dom w → γ ∈ app w i) ∧ ∀ i j, j ∈ dom w → i ∈ j → app w j ∈ app w i) ∈
        descM κ U m) (by prove_def) (fun γ _ => ?_) (fun m hm ih γ hγ => ?_) hm
    · rw [descM_empty]
      refine mem_prin.2 ⟨fun _ hz => ((mem_sep).1 hz).1, (mem_sep).2 ⟨empty_mem_FinSeq κ, ?_⟩⟩
      rw [dom_empty]
      exact ⟨fun i hi => (notMem_empty i hi).elim, fun _ j hj => (notMem_empty j hj).elim⟩
    · have hM := (isMeasOn_descM hU hm).ult
      rw [descM_succ hm, ae_stepM_iff]
      have h1 : sep κ (fun α => γ ∈ α) ∈ U := by
        have h2 := hU.notMem_of_sizeLt hn (A := succ γ) ⟨_, hI.1.1.2.2 γ hγ, .refl _⟩
        refine ae_mono hU.ult ((ae_not_iff hU.ult (P := fun α => α ∈ succ γ)).2 fun h3 => h2
          (hU.ult.up _ _ h3 (fun z hz => ((mem_sep).1 hz).2) (hκ.1.1 _ (hI.1.1.2.2 γ hγ))))
          fun α hα h3 => ?_
        exact ((hκ.1.mem hγ).mem_or_subset (hκ.1.mem hα)).resolve_right fun h4 =>
          h3 (((hκ.1.mem hα).mem_succ_iff (hκ.1.mem hγ)).2 h4)
      refine ae_mono hU.ult h1 fun α hα h2 => ae_mono hM (ih α hα) fun w hw ⟨h3, h4⟩ => ?_
      have hwf := isFunc_of_mem_FinSeq hw
      rw [dom_snoc hw hα]
      refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
      · rcases mem_succ.1 hi with hi | rfl
        · rw [app_snoc_of_mem hwf hα hi]
          exact (hκ.1.mem (hwf.app_mem hi)).trans h2 (h3 i hi)
        · rw [app_snoc_last hwf hα]; exact h2
      · rcases mem_succ.1 hj with hj | rfl
        · rw [app_snoc_of_mem hwf hα hj, app_snoc_of_mem hwf hα
            (subset_of_mem_omega (dom_mem_omega hw) hj i hij)]
          exact h4 i j hj hij
        · rw [app_snoc_last hwf hα, app_snoc_of_mem hwf hα hij]; exact h3 i hij
  exact ae_mono (isMeasOn_descM hU hm).ult (ae_and (isMeasOn_descM hU hm).ult
    (key ∅ (hI.1.1.1.trans empty_mem_omega hω)) (isDim_descM hU hm).2) fun w _ h1 =>
      ⟨h1.2, h1.1.2⟩

/-- **An ill-founded tower.** If `U` is a nonprincipal `κ`-additive measure on `κ > ω`, there is a
tower of `κ`-additive measures that is not countably complete. -/
theorem not_ctblComplete_descM (hκ : IsCard κ) (hω : omega ∈ κ) (hU : IsMeasOn κ κ U)
    (hn : ∀ α, upair α α ∉ U) : ¬ CtblComplete (lam omega (descM κ U)) := fun h => by
  obtain ⟨f, hf, h1⟩ := h (lam omega fun m => sep (FinSeq κ) fun w => dom w = m ∧
    ∀ i j, j ∈ dom w → i ∈ j → app w j ∈ app w i) fun m hm => by
      rw [app_lam hm, app_lam hm]; exact ae_descM hκ hω hU hn hm
  refine not_descending_from (F := app f) (by prove_def) empty_mem_omega fun m hm _ => ?_
  have hm1 := succ_mem_omega hm
  have hm2 := succ_mem_omega hm1
  have h2 := h1 _ hm2
  rw [app_lam hm2] at h2
  obtain ⟨-, h3, h4⟩ := (mem_sep).1 h2
  have h5 := h4 m (succ m) (by rw [h3]; simp) (mem_succ.2 (.inr rfl))
  rwa [hf.app_rst (mem_omega_subset hm2) (mem_succ.2 (.inr rfl)),
    hf.app_rst (mem_omega_subset hm2) (mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))] at h5

/-! ### Closed sets -/

/-- The sequence `w` with the entries `w_i` replaced by `0` as long as the restrictions of `s` to
the numbers up to `i + 1` belong to `T`. -/
noncomputable def maskS (T s w : V) : V := lam (dom s) fun i =>
  sep (app w i) fun _ => ¬ ∀ j, j ∈ succ (succ i) → rst s j ∈ T

@[defn] protected theorem DT.maskS {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => maskS (f c) (g c) (h c) := by unfold DerivedModel.maskS; prove_def

/-- The homogeneity system for the closed set `{x : ∀ n, x ↾ n ∈ T}`. Along `x` it is the tower of
principal measures at the zero sequences if `x` is in the closed set, and otherwise it is from some
coordinate on the tower of the measures `descM`. -/
noncomputable def closedSys (X K U T : V) : V := lam (FinSeq X) fun s =>
  img (FinSeq K) (FinSeq K) (maskS T s) (descM K U (dom s))

theorem app_maskS {s w i : V} (hi : i ∈ dom s) :
    ((∀ j, j ∈ succ (succ i) → rst s j ∈ T) → app (maskS T s w) i = ∅) ∧
      ((¬ ∀ j, j ∈ succ (succ i) → rst s j ∈ T) → app (maskS T s w) i = app w i) := by
  rw [maskS, app_lam hi]
  exact ⟨fun h => eq_empty_iff.2 fun z hz => ((mem_sep).1 hz).2 h, fun h =>
    SetModel.ext fun z => by rw [mem_sep]; exact and_iff_left h⟩

theorem maskS_mem_pw (hκ : IsInacc κ) {s w : V} (hs : s ∈ FinSeq X) (hw : w ∈ pw κ (dom s)) :
    maskS T s w ∈ pw κ (dom s) := by
  refine lam_mem_pw (dom_mem_omega hs) fun i hi => ?_
  have h1 := app_maskS (T := T) (w := w) hi
  rw [maskS, app_lam hi] at h1
  by_cases h : ∀ j, j ∈ succ (succ i) → rst s j ∈ T
  · rw [h1.1 h]; exact hκ.1.1.1.trans empty_mem_omega hκ.2.1
  · rw [h1.2 h]
    exact ((mem_pw_iff (dom_mem_omega hs)).1 hw).app_mem hi

/-- If there is a measurable cardinal `κ`, the closed subsets of `X^ω` are `κ`-homogeneous. -/
theorem isHomK_closed (hκ : IsCard κ) (hω : omega ∈ κ) (hU : IsMeasOn κ κ U)
    (hn : ∀ α, upair α α ∉ U) (X T : V) :
    IsHomK κ X (sep (funcs omega X) fun x => ∀ m, m ∈ (omega : V) → rst x m ∈ T) := by
  have hI := hU.isInacc hκ hω hn
  have hM : ∀ {s}, s ∈ FinSeq X → IsMeasOn κ (FinSeq κ) (descM κ U (dom s)) := fun hs =>
    isMeasOn_descM hU (dom_mem_omega hs)
  have hF : ∀ {s}, s ∈ FinSeq X → sep (FinSeq κ) (fun w => maskS T s w ∈ pw κ (dom s)) ∈
      descM κ U (dom s) := fun {s} hs => ae_of_mem (hM hs).ult
    (isDim_descM hU (dom_mem_omega hs)).2 fun w hw => maskS_mem_pw hI hs hw
  have hF' : ∀ {s}, s ∈ FinSeq X → sep (FinSeq κ) (fun w => maskS T s w ∈ FinSeq κ) ∈
      descM κ U (dom s) := fun hs => ae_mono (hM hs).ult (hF hs) fun _ _ h => (mem_pw.1 h).1
  have hap : ∀ {s}, s ∈ FinSeq X → app (closedSys X κ U T) s =
      img (FinSeq κ) (FinSeq κ) (maskS T s) (descM κ U (dom s)) := fun hs => app_lam hs
  have hM' : ∀ {s}, s ∈ FinSeq X → IsMeasOn κ (FinSeq κ) (app (closedSys X κ U T) s) :=
    fun hs => by rw [hap hs]; exact (hM hs).image (hF' hs)
  have hd : ∀ s, s ∈ FinSeq X → IsDim κ (app (closedSys X κ U T) s) (dom s) := fun s hs =>
    ⟨dom_mem_omega hs, by
      rw [hap hs, pw, ae_img_iff (hM hs).ult (hF' hs)]
      exact ae_mono (hM hs).ult (hF hs) fun _ _ h => (mem_pw.1 h).2⟩
  have hsys : IsHomog κ X κ (closedSys X κ U T) := by
    refine ⟨(isFn_lam _).isFunc fun s hs => mem_meas₁.2 ((hM' hs).isMeasOn₁ hω),
      fun s hs => mem_meas.2 (hM' hs), hd, fun s t hs ht hst => ?_⟩
    obtain ⟨hdst, hst'⟩ := (FinSeq_subset_iff hs ht).1 hst
    have hm := dom_mem_omega hs
    have hk := dom_mem_omega ht
    refine projects_of (hM' ht).ult (hM' hs).ult (hd t ht) (hd s hs) hdst fun A hA => ?_
    rw [hap hs] at hA
    rw [hap ht, ae_img_iff (hM ht).ult (hF' ht)]
    have hp := (isMeasTower_descM hU hω).projects hk hdst hm
    rw [app_lam hk, app_lam hm] at hp
    refine ae_mono (hM ht).ult ((hp.ae_iff (hM ht).ult (hM hs).ult (isDim_descM hU hm)).1
      ((mem_img).1 hA).2) fun w hw h1 => ?_
    convert h1 using 1
    rw [maskS, rst_lam (by prove_def) hdst, maskS]
    refine lam_congr fun i hi => ?_
    have h2 := succ_subset_of_mem hm hi
    have h3 : app (rst w (dom s)) i = app w i := by
      refine SetModel.ext fun z => ?_
      simp only [SetModel.app, mem_sUnion]
      constructor
      · rintro ⟨y, hy, hz⟩
        have h4 := ((mem_sep).1 hy).2
        exact ⟨y, (mem_sep).2 ⟨mem_ran.2 ⟨i, rst_subset _ h4⟩, rst_subset _ h4⟩, hz⟩
      · rintro ⟨y, hy, hz⟩
        have h4 : opair i y ∈ rst w (dom s) := mem_rst_iff.2 ⟨((mem_sep).1 hy).2, i, hi, y, rfl⟩
        exact ⟨y, (mem_sep).2 ⟨mem_ran.2 ⟨i, h4⟩, h4⟩, hz⟩
    have h4 : ∀ j, j ∈ succ (succ i) → rst t j = rst s j := fun j hj => by
      have h5 : j ⊆ dom s := Subset.trans (by
        rcases mem_succ.1 hj with h6 | rfl
        · exact subset_of_mem_omega (succ_mem_omega (mem_omega_of_mem hm hi)) h6
        · exact Subset.refl _) h2
      conv_rhs => rw [hst', rst_rst h5]
    rw [h3]
    refine SetModel.ext fun z => ?_
    rw [mem_sep, mem_sep]
    exact and_congr_right fun _ => not_congr (forall_congr' fun j => imp_congr_right fun hj => by
      rw [h4 j hj])
  refine ⟨κ, _, hsys, SetModel.ext fun x => ?_⟩
  rw [mem_sep, mem_funcs]
  constructor
  · rintro ⟨hx, hxT⟩
    refine (hsys.mem_homS_iff hx).2 fun A hA => ⟨lam omega fun _ => ∅, (isFn_lam _).isFunc
      fun i hi => ?_, fun m hm => ?_⟩
    · rw [app_lam hi]; exact hI.1.1.1.trans empty_mem_omega hω
    · have hs := hx.rst_mem_FinSeq hm
      have h1 := hA m hm
      rw [hap hs] at h1
      obtain ⟨w, hw, h2⟩ := ae_exists (hM hs).ult ((mem_img).1 h1).2
      convert h2 using 1
      rw [rst_lam (by prove_def) (mem_omega_subset hm), maskS, dom_rst_branch hx hm]
      refine lam_congr fun i hi => (eq_empty_iff.2 fun z hz => ?_).symm
      refine ((mem_sep).1 hz).2 fun j hj => ?_
      have hi' := mem_omega_of_mem hm hi
      have h3 : j ⊆ m := Subset.trans (by
        rcases mem_succ.1 hj with h6 | rfl
        · exact subset_of_mem_omega (succ_mem_omega hi') h6
        · exact Subset.refl _) (succ_subset_of_mem hm hi)
      rw [rst_rst h3]; exact hxT j (mem_omega_of_mem (succ_mem_omega (succ_mem_omega hi')) hj)
  · intro hx
    have hxf := (mem_homS.1 hx).1
    refine ⟨hxf, fun j hj => ?_⟩
    by_contra hcon
    obtain ⟨f, hf, h1⟩ := (hsys.mem_homS_iff hxf).1 hx (lam omega fun m => sep (FinSeq κ) fun v =>
      ∃ w, (dom w = m ∧ ∀ i j, j ∈ dom w → i ∈ j → app w j ∈ app w i) ∧ v = maskS T (rst x m) w)
      fun m hm => by
        have hs := hxf.rst_mem_FinSeq hm
        rw [app_lam hm, hap hs, ae_img_iff (hM hs).ult (hF' hs), dom_rst_branch hxf hm]
        exact ae_mono (isMeasOn_descM hU hm).ult (ae_descM hκ hω hU hn hm) fun w _ h1 =>
          ⟨w, h1, rfl⟩
    refine not_descending_from (F := app f) (by prove_def) hj fun m hm hjm => ?_
    have hm1 := succ_mem_omega hm
    have hm2 := succ_mem_omega hm1
    have h2 := h1 _ hm2
    rw [app_lam hm2] at h2
    obtain ⟨-, w, ⟨h3, h4⟩, h5⟩ := (mem_sep).1 h2
    have hd2 := dom_rst_branch hxf hm2
    have hjm1 : j ∈ succ m := mem_succ_of_subset hj hm hjm
    have h6 : ∀ i, i ∈ succ (succ m) → m ⊆ i → app f i = app w i := fun i hi hmi => by
      rw [← hf.app_rst (mem_omega_subset hm2) hi, h5]
      refine (app_maskS (hd2.symm ▸ hi)).2 fun h7 => hcon ?_
      have hi' := mem_omega_of_mem hm2 hi
      have h8 := h7 j (mem_succ.2 (.inl (mem_succ_of_subset hj hi' (Subset.trans hjm hmi))))
      rwa [rst_rst (Subset.trans hjm (Subset.trans (subset_succ_self m) (subset_succ_self _)))]
        at h8
    rw [h6 m (mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))) (Subset.refl m),
      h6 (succ m) (mem_succ.2 (.inr rfl)) (subset_succ_self m)]
    exact h4 m (succ m) (h3 ▸ mem_succ.2 (.inr rfl)) (mem_succ.2 (.inr rfl))

end ZFC

end Descending

end DerivedModel
