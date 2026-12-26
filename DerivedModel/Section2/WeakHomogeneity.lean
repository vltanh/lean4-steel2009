module

public import DerivedModel.Section2.Closure
public import DerivedModel.Section2.Proposition2_5
public import DerivedModel.Section2.WeakHomogeneityScheme
public import DerivedModel.Section2.WeakHomogeneityTree

/-!
# Weak homogeneity

Propositions 2.10, 2.12 and 2.13 of J. R. Steel, *The derived model theorem*, with the remarks on
weak homogeneity systems.

* A sequence `z ∈ (Y × ω)^ω` stands for a pair in `Y^ω × ω^ω`. `fstS z` and `sndS z` are its
  components, and `zp x y` is the sequence of the pairs `(x(n), y(n))`: `isFunc_zp_prod`, `fstS_zp`,
  `sndS_zp`, `zp_fstS_sndS`, `rst_zp_prod`.
* `IsWHomog.exists_homogeneous`, `IsHomog.isWHomK_proj`: the two directions of Proposition 2.10.
* `mem_projM_of_tower`: a countably complete tower that concentrates on the sections `T_{x ↾ k}`
  gives `x ∈ p[T]`.
* `exists_isPlusOf_subset`: `|Y|⁺ ≤ κ` for a cardinal `κ > |Y|`.

The construction of injective systems is in `WeakHomogeneityScheme`, and the tree of
Proposition 2.12 in `WeakHomogeneityTree`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ κ' Y Z μ A T : V}

/-- The first component of a sequence of pairs. -/
noncomputable def fstS (z : V) : V := lam omega fun n => pfst (app z n)

/-- The second component of a sequence of pairs. -/
noncomputable def sndS (z : V) : V := lam omega fun n => psnd (app z n)

/-- A function from `Y^{<ω}` to the `κ`-additive measures, not necessarily injective or closed under
projections (footnote 2). -/
def IsWFun (κ Y Z μ : V) : Prop := IsFunc μ (FinSeq Y) (meas₁ Z) ∧
  ∀ s, s ∈ FinSeq Y → app μ s ∈ meas κ Z

/-! ### Sequences of pairs -/

section Pairs

variable {x y z n : V} {m : ℕ}

@[defn] protected theorem DT.fstS {f : (Fin m → V) → V} (h : DT f) : DT fun c => fstS (f c) := by
  unfold DerivedModel.fstS; prove_def

@[defn] protected theorem DT.sndS {f : (Fin m → V) → V} (h : DT f) : DT fun c => sndS (f c) := by
  unfold DerivedModel.sndS; prove_def

theorem isFn_fstS (z : V) : IsFn (fstS z) omega := isFn_lam _

theorem isFn_sndS (z : V) : IsFn (sndS z) omega := isFn_lam _

theorem app_fstS (hn : n ∈ (omega : V)) : app (fstS z) n = pfst (app z n) := app_lam hn

theorem app_sndS (hn : n ∈ (omega : V)) : app (sndS z) n = psnd (app z n) := app_lam hn

theorem isFunc_fstS (hz : IsFunc z omega (prod Y Z)) : IsFunc (fstS z) omega Y :=
  (isFn_fstS z).isFunc fun n hn => by
    obtain ⟨a, b, ha, -, h⟩ := mem_prod.1 (hz.app_mem hn)
    rw [app_fstS hn, h, pfst_opair]; exact ha

theorem isFunc_sndS (hz : IsFunc z omega (prod Y Z)) : IsFunc (sndS z) omega Z :=
  (isFn_sndS z).isFunc fun n hn => by
    obtain ⟨a, b, -, hb, h⟩ := mem_prod.1 (hz.app_mem hn)
    rw [app_sndS hn, h, psnd_opair]; exact hb

theorem isFunc_zp_prod (hx : IsFunc x n Y) (hy : IsFunc y n Z) : IsFunc (zp x y) n (prod Y Z) := by
  have h : IsFn (zp x y) (dom x) := isFn_lam _
  rw [hx.dom_eq] at h
  refine h.isFunc fun k hk => ?_
  rw [app_zp (by rwa [hx.dom_eq])]
  exact opair_mem_prod.2 ⟨hx.app_mem hk, hy.app_mem hk⟩

theorem fstS_zp (hx : IsFunc x omega Y) : fstS (zp x y) = x :=
  (isFn_fstS _).ext hx.isFn fun n hn => by
    rw [app_fstS hn, app_zp (by rwa [hx.dom_eq]), pfst_opair]

theorem sndS_zp (hx : IsFunc x omega Y) (hy : IsFunc y omega Z) : sndS (zp x y) = y :=
  (isFn_sndS _).ext hy.isFn fun n hn => by
    rw [app_sndS hn, app_zp (by rwa [hx.dom_eq]), psnd_opair]

theorem zp_fstS_sndS (hz : IsFunc z omega (prod Y Z)) : zp (fstS z) (sndS z) = z :=
  (isFunc_zp_prod (isFunc_fstS hz) (isFunc_sndS hz)).isFn.ext hz.isFn fun n hn => by
    obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (hz.app_mem hn)
    rw [app_zp (by rwa [(isFunc_fstS hz).dom_eq]), app_fstS hn, app_sndS hn, h, pfst_opair,
      psnd_opair]

/-- The initial segments of a sequence of pairs. -/
theorem rst_zp_prod {D k : V} (hx : IsFunc x D Y) (hy : IsFunc y D Z) (hk : k ⊆ D) :
    rst (zp x y) k = zp (rst x k) (rst y k) :=
  ((isFunc_zp_prod hx hy).rst hk).isFn.ext
    (isFunc_zp_prod (hx.rst hk) (hy.rst hk)).isFn fun j hj => by
    rw [(isFunc_zp_prod hx hy).app_rst hk hj, app_zp (by rw [hx.dom_eq]; exact hk j hj),
      app_zp (by rwa [(hx.rst hk).dom_eq]), hx.app_rst hk hj, hy.app_rst hk hj]

end Pairs

/-! ### Functions from the finite sequences to the measures -/

/-- **Footnote 2** (`fn:2`). If a weak homogeneity system were any function from `Y^{<ω}` to
`meas(Z)`, the same class of sets `W_μ` would result. The injective system has the support
`(Z ∪ {Z}) × Y^{<ω}`: its measures are the images of the `μ_s` under maps that add initial segments
of `s` as second coordinates (`isWHomK_of_towers`). -/
theorem footnote2 (h : IsWFun κ Y Z μ) : IsWHomK κ Y (whomS Y Z μ) := by
  have h1 := isWHomK_of_towers (κ := κ) (Y := Y) (Z := Z) (μ := μ) (prod (FinSeq Y) (FinSeq Y))
    fun s hs => ⟨mem_meas.1 (h.2 s hs), mem_meas₁.1 (h.1.app_mem hs)⟩
  convert h1 using 1
  refine SetModel.ext fun x => ?_
  rw [mem_whomS, mem_sep, mem_funcs]
  exact and_congr_right fun hx => ⟨fun ⟨i, hi, hT, hC⟩ => ⟨i, mem_Rl.2 hi, hT, hC, fun k hk =>
    opair_mem_prod.2 ⟨hx.rst_mem_FinSeq hk, hx.rst_mem_FinSeq (hi.app_mem hk)⟩⟩,
    fun ⟨i, hi, hT, hC, _⟩ => ⟨i, mem_Rl.1 hi, hT, hC⟩⟩

/-- The consequences of Definition 2.8 in footnote 2: `μ_∅` is principal, of dimension `0`, and the
sequences `⟨i_k⟩` that witness `x ∈ W_μ` start with `0` and are strictly increasing.
(`fn:2-increasing`) -/
theorem footnote2_increasing (h : IsWHomog κ Y Z μ) {x i : V} (hx : x ∈ funcs omega Y)
    (hi : i ∈ Rl V) (ht : IsTower Z omega (subTwr μ x i)) :
    IsDim Z (app μ ∅) ∅ ∧ app i ∅ = ∅ ∧
      ∀ k l, l ∈ (omega : V) → k ∈ l → app i k ∈ app i l := by
  rw [mem_funcs] at hx
  rw [mem_Rl] at hi
  have h0 : IsDim Z (app μ ∅) ∅ := by
    obtain ⟨n, hn, h1⟩ := h.dim ∅ (empty_mem_FinSeq Y)
    rw [dom_empty] at hn
    rwa [eq_empty_iff.2 fun z hz => notMem_empty z (hn z hz)] at h1
  have hs : ∀ {n}, n ∈ (omega : V) → rst x (app i n) ∈ FinSeq Y := fun hn =>
    hx.rst_mem_FinSeq (hi.app_mem hn)
  have hd : ∀ {n}, n ∈ (omega : V) → dom (rst x (app i n)) = app i n := fun hn =>
    dom_rst_branch hx (hi.app_mem hn)
  have hdim : ∀ {n}, n ∈ (omega : V) → IsDim Z (app μ (rst x (app i n))) n := fun hn => by
    have h1 := ht.isDim hn
    rwa [app_subTwr hn] at h1
  refine ⟨h0, ?_, fun k l hl hkl => ?_⟩
  · have hz := empty_mem_omega (V := V)
    have h1 := h.inj.2 _ _ (hs hz) (empty_mem_FinSeq Y) <| by
      rw [(isDim_zero_iff (h.app_mem (hs hz)).ult).1 (hdim hz),
        (isDim_zero_iff (h.app_mem (empty_mem_FinSeq Y)).ult).1 h0]
    rw [← hd hz, h1, dom_empty]
  · have hk := mem_omega_of_mem hl hkl
    have h1 := ht.projects hl (subset_of_mem_omega hl hkl) hk
    rw [app_subTwr hl, app_subTwr hk] at h1
    obtain ⟨j, hj, h2⟩ := h.proj _ _ (hs hl) (h.inj.1.app_mem (hs hk)) h1
    have h3 := h.inj.2 _ _ (rst_mem_FinSeq_of_mem_omega (hs hl) hj) (hs hk) h2
    have h4 : app i k ⊆ app i l := by
      have h5 : dom (rst (rst x (app i l)) j) ⊆ dom (rst x (app i l)) :=
        dom_subset_of_subset rst_subset
      rwa [h3, hd hk, hd hl] at h5
    refine ((isOrd_of_mem_omega (hi.app_mem hk)).mem_or_subset
      (isOrd_of_mem_omega (hi.app_mem hl))).resolve_right fun h5 => ?_
    have h6 := hdim hk
    rw [Subset.antisymm h4 h5] at h6
    rw [h6.unique (h.app_mem (hs hl)).ult (hdim hl)] at hkl
    exact mem_irrefl _ hkl

/-! ### Projections of homogeneous sets -/

/-- The direction from left to right of Proposition 2.10. A sequence of pairs, with the components
`x` and `i`, belongs to the homogeneous set if `⟨μ_{x ↾ i_k}⟩` is a countably complete tower. This
set is a continuous preimage of the set of the countably complete towers of the measures `μ_s`,
which is homogeneous by Remark 2.6. -/
theorem IsWHomog.exists_homogeneous (h : IsWHomog κ Y Z μ) (hκ : IsCard κ)
    (hm : ∃ κ₁, κ ⊆ κ₁ ∧ IsMeasurable κ₁) : ∃ B, IsHomK κ (prod Y omega) B ∧
      ∀ x, x ∈ whomS Y Z μ ↔ ∃ z, z ∈ B ∧ x = fstS z := by
  obtain ⟨X, hX⟩ : ∃ X, ∀ ν, ν ∈ X ↔ ∃ s, s ∈ FinSeq Y ∧ ν = app μ s :=
    ⟨repl (FinSeq Y) fun s => app μ s, fun ν => mem_repl⟩
  have hX1 : X ⊆ meas κ Z := fun ν hν => by
    obtain ⟨s, hs, rfl⟩ := (hX ν).1 hν; exact h.compl s hs
  have hX2 : X ⊆ meas₁ Z := fun ν hν => by
    obtain ⟨s, hs, rfl⟩ := (hX ν).1 hν; exact h.inj.1.app_mem hs
  have hS := (remark2_6_homogeneous hX1 hX2 hκ hm).1
  obtain ⟨f, hfF, hf⟩ : ∃ f, IsFn f (funcs omega (prod Y omega)) ∧
      ∀ z, z ∈ funcs omega (prod Y omega) → app f z = subTwr μ (fstS z) (sndS z) :=
    ⟨lam (funcs omega (prod Y omega)) _, isFn_lam _, fun z hz => app_lam hz⟩
  have hfm : ∀ {z}, IsFunc z omega (prod Y omega) →
      IsFunc (subTwr μ (fstS z) (sndS z)) omega X := fun hz =>
    (isFn_subTwr _ _ _).isFunc fun n hn => by
      rw [app_subTwr hn]
      exact (hX _).2 ⟨_, (isFunc_fstS hz).rst_mem_FinSeq ((isFunc_sndS hz).app_mem hn), rfl⟩
  have hcts : IsCtsYX (prod Y omega) X f := by
    refine ⟨hfF.isFunc fun z hz => ?_, fun z k hz hk => ?_⟩
    · rw [hf z hz]; exact mem_funcs.2 (hfm (mem_funcs.1 hz))
    · have hz' := mem_funcs.1 hz
      have hkω := mem_omega_subset hk
      -- a bound for `k` and for the numbers `i_j` with `j < k`
      obtain ⟨b, hb, hb'⟩ := isReg_omega.2 k hk _ ((isFunc_sndS hz').rst hkω)
      obtain ⟨N, hN, hbN, hkN⟩ := exists_omega_max hb hk
      refine ⟨N, hN, fun z' hz1 he => ?_⟩
      have hz1' := mem_funcs.1 hz1
      have hNω := mem_omega_subset hN
      have hval : ∀ {j}, j ∈ N → app z' j = app z j := fun {j} hj => by
        rw [← hz1'.app_rst hNω hj, he, hz'.app_rst hNω hj]
      rw [hf z hz, hf z' hz1]
      refine ((hfm hz1').rst hkω).isFn.ext ((hfm hz').rst hkω).isFn fun j hj => ?_
      have hjω := hkω j hj
      have hjN := subset_of_mem_omega hN hkN j hj
      rw [(hfm hz1').app_rst hkω hj, (hfm hz').app_rst hkω hj, app_subTwr hjω, app_subTwr hjω,
        app_sndS hjω, app_sndS hjω, hval hjN]
      have h1 := hb' j hj
      rw [(isFunc_sndS hz').app_rst hkω hj, app_sndS hjω] at h1
      have h2 : psnd (app z j) ⊆ N := subset_of_mem_omega hN (hbN _ h1)
      have h3 : psnd (app z j) ⊆ omega := Subset.trans h2 hNω
      congr 1
      refine ((isFunc_fstS hz1').rst h3).isFn.ext ((isFunc_fstS hz').rst h3).isFn fun a ha => ?_
      rw [(isFunc_fstS hz1').app_rst h3 ha, (isFunc_fstS hz').app_rst h3 ha, app_fstS (h3 a ha),
        app_fstS (h3 a ha), hval (h2 a ha)]
  refine ⟨_, hS.preimage hcts, fun x => ?_⟩
  have hB : ∀ {z}, z ∈ pre (funcs omega (prod Y omega)) f (sep (funcs omega X) fun t =>
      IsTower Z omega t ∧ CtblComplete t) ↔ IsFunc z omega (prod Y omega) ∧
        IsTower Z omega (subTwr μ (fstS z) (sndS z)) ∧
          CtblComplete (subTwr μ (fstS z) (sndS z)) := fun {z} => by
    rw [mem_pre, mem_sep, mem_funcs, mem_funcs]
    refine and_congr_right fun hz => ?_
    rw [hf z (mem_funcs.2 hz)]
    exact and_iff_right (hfm hz)
  rw [mem_whomS]
  constructor
  · rintro ⟨hx, i, hi, hT, hC⟩
    have hz := isFunc_zp_prod hx hi
    refine ⟨zp x i, hB.2 ⟨hz, ?_⟩, (fstS_zp hx).symm⟩
    rw [fstS_zp hx, sndS_zp hx hi]; exact ⟨hT, hC⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hB.1 hz
    exact ⟨isFunc_fstS h1, sndS z, isFunc_sndS h1, h2, h3⟩

/-- The direction from right to left of Proposition 2.10: the projection to `Y^ω` of a
`κ`-homogeneous subset of `Y^ω × ω^ω` is `κ`-weakly homogeneous. The measure at a pair `(s, t)` with
`s` longer than `t` is the measure of the homogeneity system at `(s ↾ dom t, t)`. -/
theorem IsHomog.isWHomK_proj {ν : V} (hν : IsHomog κ (prod Y omega) Z ν) :
    IsWHomK κ Y (sep (funcs omega Y) fun x => ∃ z, z ∈ homS (prod Y omega) ν ∧ x = fstS z) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ∀ s t, s ∈ FinSeq Y → t ∈ FinSeq (omega : V) →
      app ρ (opair s t) = app ν (zp (rst s (dom t)) t) :=
    ⟨lam (prod (FinSeq Y) (FinSeq omega)) fun p =>
      app ν (zp (rst (pfst p) (dom (psnd p))) (psnd p)), fun s t hs ht => by
        rw [app_lam (opair_mem_prod.2 ⟨hs, ht⟩), pfst_opair, psnd_opair]⟩
  have hz : ∀ {s t}, s ∈ FinSeq Y → t ∈ FinSeq (omega : V) → dom t ⊆ dom s →
      zp (rst s (dom t)) t ∈ pw (prod Y omega) (dom t) := fun hs ht hd =>
    (mem_pw_iff (dom_mem_omega ht)).2
      (isFunc_zp_prod ((isFunc_of_mem_FinSeq hs).rst hd) (isFunc_of_mem_FinSeq ht))
  have h : IsWSch κ Y Z ρ (prod (FinSeq Y) (FinSeq omega)) := by
    refine ⟨fun s t hs ht hd _ => ?_, fun s t k hs ht hd _ hk => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_pw.1 (hz hs ht (hd ▸ dom_subset_cod ht))
      have h3 := hν.dim _ h1
      rw [h2] at h3
      rw [hρ s t hs ht]
      exact ⟨hν.isMeas h1, hν.app_mem h1, h3⟩
    · have hkω := mem_omega_of_mem (dom_mem_omega ht) hk
      have hkd := subset_of_mem_omega (dom_mem_omega ht) hk
      have ht' := rst_mem_FinSeq_of_mem_omega ht hkω
      have hs' := rst_mem_FinSeq' hs ht'
      have hdc := dom_subset_cod ht
      have h1 := (mem_pw.1 (hz hs ht (hd ▸ hdc))).1
      have h2 := dom_subset_cod ht'
      rw [dom_rst ht hkd] at h2
      refine ⟨opair_mem_prod.2 ⟨hs', ht'⟩, ?_⟩
      rw [hρ _ _ hs ht, hρ _ _ hs' ht', dom_rst ht hkd, rst_rst h2]
      have h3 := hν.proj_rst h1 hkω
      rwa [rst_zp_prod ((isFunc_of_mem_FinSeq hs).rst (hd ▸ hdc)) (isFunc_of_mem_FinSeq ht) hkd,
        rst_rst hkd] at h3
  -- the tower along `x` and `y` is the tower of `ν` at the sequence of the pairs
  have hbr : ∀ {x y n}, IsFunc x omega Y → IsFunc y omega (omega : V) → n ∈ (omega : V) →
      app (twr ν (zp x y)) n = app (brT ρ x y) n := fun {x y n} hx hy hn => by
    have h1 := hy.rst_mem_FinSeq hn
    have h2 := dom_subset_cod h1
    rw [dom_rst_branch hy hn] at h2
    rw [app_twr hn, app_brT hn, hρ _ _ (hx.rst_mem_FinSeq (cod_mem h1)) h1, dom_rst_branch hy hn,
      rst_rst h2, rst_zp_prod hx hy (mem_omega_subset hn)]
  convert h.isWHomK using 1
  refine SetModel.ext fun x => ?_
  rw [mem_sep, mem_sep, mem_funcs]
  refine and_congr_right fun hx => ?_
  constructor
  · rintro ⟨z, hzB, rfl⟩
    obtain ⟨hz1, hz2⟩ := mem_homS.1 hzB
    have hy := isFunc_sndS hz1
    rw [← zp_fstS_sndS hz1] at hz2
    exact ⟨sndS z, mem_Rl.2 hy, fun n hn => opair_mem_prod.2
      ⟨hx.rst_mem_FinSeq (cod_mem (hy.rst_mem_FinSeq hn)), hy.rst_mem_FinSeq hn⟩,
      hz2.congr fun n hn => hbr hx hy hn⟩
  · rintro ⟨y, hy, -, hC⟩
    rw [mem_Rl] at hy
    exact ⟨zp x y, mem_homS.2 ⟨isFunc_zp_prod hx hy, hC.congr fun n hn => (hbr hx hy hn).symm⟩,
      (fstS_zp hx).symm⟩

/-- **Proposition 2.10** (`prop:2.10`). Let there be a measurable cardinal that is at least `κ`. The
set `A ⊆ Y^ω` is `κ`-weakly homogeneous if and only if there is a `κ`-homogeneous set
`B ⊆ Y^ω × ω^ω` with `x ∈ A ↔ ∃ y, (x, y) ∈ B` for all `x`.

Departure from the paper: the paper assumes a measurable cardinal, and does not ask that it be at
least `κ`. If all `κ`-additive measures are principal, then `Y^ω` is the only `κ`-homogeneous subset of `Y^ω`, while the
projections of the closed subsets of `Y^ω × ω^ω` are `κ`-weakly homogeneous (`isWHomK_projM`), so
the direction from left to right needs the hypothesis. The paper leaves the proof to the reader. -/
theorem proposition2_10 (hκ : IsCard κ) (hm : ∃ κ₁, κ ⊆ κ₁ ∧ IsMeasurable κ₁)
    (hA : A ⊆ funcs omega Y) : IsWHomK κ Y A ↔ ∃ B, IsHomK κ (prod Y omega) B ∧
      ∀ x, x ∈ A ↔ ∃ z, z ∈ B ∧ x = fstS z := by
  constructor
  · rintro ⟨Z, μ, h, rfl⟩
    exact h.exists_homogeneous hκ hm
  · rintro ⟨B, ⟨Z, ν, hν, rfl⟩, hB⟩
    convert hν.isWHomK_proj using 1
    refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => (hB x).2 ((mem_sep).1 hx).2⟩
    exact (mem_sep).2 ⟨hA x hx, (hB x).1 hx⟩

/-- The projection of a `κ`-weakly homogeneous tree is a `κ`-weakly homogeneous set.
(`text:tree-projection`) -/
theorem IsWHTree.isWHomK (h : IsWHTree κ Y Z T) : IsWHomK κ Y (projM T Y Z) := by
  obtain ⟨-, μ, hμ, hκ, h1⟩ := h
  have h2 := isWHomK_of_towers (κ := κ) (Y := Y) (Z := Z) (μ := μ)
    (sep (prod (FinSeq Y) (FinSeq Y)) fun p => sect Z T (pfst p) ∈ app μ (psnd p))
    fun s hs => ⟨mem_meas.1 (hκ s hs), mem_meas₁.1 (hμ.app_mem hs)⟩
  convert h2 using 1
  refine SetModel.ext fun x => ?_
  rw [mem_sep, mem_funcs]
  refine ⟨fun hx => ?_, fun ⟨hx, i, hi, hT, hC, hE⟩ => (h1 x hx).2 ⟨i, hi, hT, hC, fun k hk => ?_⟩⟩
  · have hx' := (mem_projM.1 hx).1
    obtain ⟨i, hi, hT, hC, hE⟩ := (h1 x hx').1 hx
    refine ⟨hx', i, hi, hT, hC, fun k hk => (mem_sep).2 ⟨opair_mem_prod.2 ⟨hx'.rst_mem_FinSeq hk,
      hx'.rst_mem_FinSeq ((mem_Rl.1 hi).app_mem hk)⟩, ?_⟩⟩
    rw [pfst_opair, psnd_opair]; exact hE k hk
  · have h3 := ((mem_sep).1 (hE k hk)).2
    rwa [pfst_opair, psnd_opair] at h3

/-- The remark after Proposition 2.10: the projection of a closed subset of `Y^ω × Z^ω`, for
countable `Z`, is weakly homogeneous (`text:closed-projection`). The measures are the principal
measures at the elements of `Z^{<ω}`.

Departure from the paper: the paper does not restrict `Z`. Every subset of `Y^ω` is the projection
of a closed set for some `Z`, so without a restriction the remark would say that every set is weakly
homogeneous. -/
theorem isWHomK_projM (hT : IsTr Y Z T) (hZ : Z ≼ᶜ omega) :
    IsWHomK κ Y (projM T Y Z) := by
  obtain ⟨e, he, he1, he2⟩ := exists_enum_omega ∅ (FinSeq_countable hZ)
  have he' : ∀ {n}, n ∈ (omega : V) → app e n ∈ FinSeq Z := fun {n} hn => by
    rcases he1 n hn with h | h
    · exact h
    · rw [h]; exact empty_mem_FinSeq Z
  obtain ⟨μ, hμF, hμ⟩ : ∃ μ, IsFn μ (FinSeq Y) ∧ ∀ s, s ∈ FinSeq Y →
      app μ s = prin (FinSeq Z) (app e (dom s)) :=
    ⟨lam (FinSeq Y) _, isFn_lam _, fun s hs => app_lam hs⟩
  refine IsWHTree.isWHomK (κ := κ) ⟨hT, μ, hμF.isFunc fun s hs => ?_, fun s hs => ?_,
    fun x hx => ?_⟩
  · rw [hμ s hs]; exact mem_meas₁.2 (isMeas₁_prin (he' (dom_mem_omega hs)))
  · rw [hμ s hs]; exact mem_meas.2 (isMeas_prin (he' (dom_mem_omega hs)) κ)
  have hs : ∀ {i n}, IsFunc i omega (omega : V) → n ∈ (omega : V) →
      app μ (rst x (app i n)) = prin (FinSeq Z) (app e (app i n)) := fun hi hn => by
    rw [hμ _ (hx.rst_mem_FinSeq (hi.app_mem hn)), dom_rst_branch hx (hi.app_mem hn)]
  rw [mem_projM_iff_sect]
  constructor
  · rintro ⟨-, f, hf, hfT⟩
    -- `i_k` is an index of `f ↾ k`
    obtain ⟨i, hiF, hi⟩ := exists_fn (R := fun k j => j ∈ (omega : V) ∧ app e j = rst f k)
      (omega : V) fun k hk => he2 _ (hf.rst_mem_FinSeq hk)
    have hi' : IsFunc i omega (omega : V) := hiF.isFunc fun k hk => (hi k hk).1
    have hv : ∀ {n}, n ∈ (omega : V) → app μ (rst x (app i n)) = prin (FinSeq Z) (rst f n) :=
      fun hn => by rw [hs hi' hn, (hi _ hn).2]
    refine ⟨i, mem_Rl.2 hi', isTower_of_succ fun n hn => ?_,
      fun A hA => ⟨f, hf.isFn, fun n hn => ?_⟩, fun k hk => ?_⟩
    · have hn' := succ_mem_omega hn
      have hm := hf.rst_mem_FinSeq hn'
      have hm' := hf.rst_mem_FinSeq hn
      rw [app_subTwr hn, app_subTwr hn', hv hn, hv hn']
      have hd := isDim_prin hm'
      have hd' := isDim_prin hm
      rw [dom_rst_branch hf hn] at hd
      rw [dom_rst_branch hf hn'] at hd'
      refine ⟨isMeas₁_prin hm', hd, ?_⟩
      have h1 := projects_mprj (isUltOn_prin hm) hd' hn (subset_succ n)
      rwa [mprj_prin hm, rst_rst (subset_succ n)] at h1
    · have h1 := hA n hn
      rw [app_subTwr hn, hv hn] at h1
      exact (mem_prin.1 h1).2
    · rw [hv hk]; exact mem_prin.2 ⟨sect_subset, hfT k hk⟩
  · rintro ⟨i, hi, hTw, hC, hE⟩
    obtain ⟨f, hf, h1⟩ := hTw.ctblComplete_iff.1 hC (lam omega fun k => sect Z T (rst x k))
      fun n hn => by rw [app_lam hn, app_subTwr hn]; exact hE n hn
    exact ⟨hx, f, hf, fun n hn => by have h2 := h1 n hn; rwa [app_lam hn] at h2⟩

/-- **Proposition 2.12** (`prop:2.12`). A `|Y|⁺`-complete weak homogeneity system `μ` over `Y` with
support `Z` has a tree `T` on `Y × Z` that is weakly homogeneous via `μ`. The proof is parallel to
the one of Proposition 2.5, with pairwise disjoint sets of measure one that determine `s` from a
sequence in the set for `μ_s` (`IsWHomog.exists_tree`). -/
theorem proposition2_12 (hκ' : IsPlusOf Y κ') (h : IsWHomog κ' Y Z μ) :
    ∃ T, IsWHVia κ' Y Z T μ ∧ ∀ κ, IsWHomog κ Y Z μ → IsWHVia κ Y Z T μ := by
  obtain ⟨T, hT⟩ := h.exists_tree hκ'.1.1 (hκ'.1.sizeLt_iff.2 hκ'.2.1)
  exact ⟨T, hT, fun κ h' => ⟨hT.tree, h', hT.proj_eq, hT.large⟩⟩

/-- For a cardinal `κ > |Y|` the cardinal `|Y|⁺` is at most `κ`. -/
theorem exists_isPlusOf_subset (hκ : IsCard κ) (hY : SizeLt Y κ) :
    ∃ κ', IsPlusOf Y κ' ∧ κ' ⊆ κ := by
  obtain ⟨κ', hκ', h1⟩ := exists_hartogs Y
  refine ⟨κ', ⟨hκ', fun h => mem_irrefl _ ((h1 κ').2 ⟨hκ'.1, h⟩), fun α hα => ((h1 α).1 hα).2⟩, ?_⟩
  exact (hκ.1.mem_or_subset hκ'.1).resolve_left fun h => hκ.sizeLt_iff.1 hY ((h1 κ).1 h).2

/-- For `κ > |Y|`, a set is `κ`-homogeneous if and only if it is `κ`-homogeneously Suslin.
(`text:homogeneous-iff-tree`) -/
theorem isHomK_iff_exists_tree (hκ : IsCard κ) (hY : SizeLt Y κ) :
    IsHomK κ Y A ↔ ∃ Z T, IsHomTree κ Y Z T ∧ A = projM T Y Z := by
  constructor
  · rintro ⟨Z, μ, h, rfl⟩
    obtain ⟨κ', hκ', hsub⟩ := exists_isPlusOf_subset hκ hY
    obtain ⟨T, -, hT⟩ := proposition2_5 hκ' (h.mono hsub)
    exact ⟨Z, T, ⟨μ, hT κ h⟩, (hT κ h).proj_eq.symm⟩
  · rintro ⟨Z, T, ⟨μ, h⟩, rfl⟩
    exact ⟨Z, μ, h.sys, h.proj_eq⟩

/-- For `κ > |Y|`, a set is `κ`-weakly homogeneous if and only if it is `κ`-weakly homogeneously
Suslin. (`text:weakly-homogeneous-iff-tree`) -/
theorem isWHomK_iff_exists_tree (hκ : IsCard κ) (hY : SizeLt Y κ) :
    IsWHomK κ Y A ↔ ∃ Z T μ, IsWHVia κ Y Z T μ ∧ A = projM T Y Z := by
  constructor
  · rintro ⟨Z, μ, h, rfl⟩
    obtain ⟨κ', hκ', hsub⟩ := exists_isPlusOf_subset hκ hY
    obtain ⟨T, -, hT⟩ := proposition2_12 hκ' (h.mono hsub)
    exact ⟨Z, T, μ, hT κ h, (hT κ h).proj_eq.symm⟩
  · rintro ⟨Z, T, μ, h, rfl⟩
    exact ⟨Z, μ, h.sys, h.proj_eq⟩

/-- If the sections `T_{x ↾ k}` have measure one for the measures of a countably complete tower,
then `x ∈ p[T]`. -/
theorem mem_projM_of_tower {x t : V} (hx : IsFunc x omega Y) (ht : IsTower Z omega t)
    (hC : CtblComplete t) (h : ∀ k, k ∈ (omega : V) → sect Z T (rst x k) ∈ app t k) :
    x ∈ projM T Y Z := by
  obtain ⟨f, hf, h1⟩ := ht.ctblComplete_iff.1 hC (lam omega fun k => sect Z T (rst x k))
    fun n hn => by rw [app_lam hn]; exact h n hn
  exact mem_projM_iff_sect.2 ⟨hx, f, hf, fun n hn => by
    have h2 := h1 n hn; rwa [app_lam hn] at h2⟩

/-- A tree that is `κ`-weakly homogeneous via a system is `κ`-weakly homogeneous.
(`text:via-implies-tree`) -/
theorem IsWHVia.isWHTree (h : IsWHVia κ Y Z T μ) : IsWHTree κ Y Z T := by
  refine ⟨h.tree, μ, h.sys.inj.1, h.sys.compl, fun x hx => ⟨fun hxT => ?_, ?_⟩⟩
  · rw [h.proj_eq, mem_whomS] at hxT
    obtain ⟨-, i, hi, hT, hC⟩ := hxT
    refine ⟨i, mem_Rl.2 hi, hT, hC, fun k hk => ?_⟩
    have hs := hx.rst_mem_FinSeq (hi.app_mem hk)
    have hU := (h.sys.app_mem hs).ult
    obtain ⟨m, hm, h1⟩ := h.large _ hs
    have hr := rst_mem_FinSeq_of_mem_omega hs hm
    have h2 := hT.isDim hk
    rw [app_subTwr hk] at h2
    -- the dimension of `μ_{x ↾ i_k}` is the length of the sequence
    have h3 : dom (rst (rst x (app i k)) m) = k :=
      IsDim.unique hU ⟨dom_mem_omega hr, hU.up _ _ h1 h.tree.sect_subset_pw pw_subset⟩ h2
    have h4 := (subset_branch_iff hr hx).1 (Subset.trans rst_subset rst_subset)
    rw [h3] at h4
    rwa [h4] at h1
  · rintro ⟨i, hi, hT, hC, hE⟩
    exact mem_projM_of_tower hx hT hC fun k hk => by rw [app_subTwr hk]; exact hE k hk

/-- **Proposition 2.13** (`prop:2.13`). A tree `T` on `ω × Z` is `κ`-weakly homogeneous if and only
if there is a countable set `σ` of `κ`-additive measures such that `x ∈ p[T]` if and only if there
is a countably complete tower of measures `μ_n ∈ σ` with `μ_n(T_{x ↾ n}) = 1` for all `n`.

Departure from the paper: the paper reads "`κ`-weakly homogeneous" as Definition 2.11, for which the
direction from right to left fails, because a tree with small sections has too few measures for an
injective system. The function `μ_s = ν_{dom s}` of the paper's proof, for an enumeration `ν` of
`σ`, is not injective, and so it is not a system in the sense of Definition 2.8. With `IsWHTree`
every enumeration of `σ` gives the function `μ`, and the enumeration need not be injective or list
the projections first. -/
theorem isWHTree_omega_iff (hT : IsTr omega Z T) :
    IsWHTree κ omega Z T ↔ ∃ σ, σ ⊆ meas κ Z ∧ σ ⊆ meas₁ Z ∧ σ ≼ᶜ omega ∧ ∀ x, x ∈ Rl V →
      (x ∈ projM T omega Z ↔ ∃ t, IsFunc t omega σ ∧ IsTower Z omega t ∧ CtblComplete t ∧
        ∀ n, n ∈ (omega : V) → sect Z T (rst x n) ∈ app t n) := by
  constructor
  · rintro ⟨-, μ, hμ, hκ, h⟩
    obtain ⟨σ, hσc, hσ⟩ : ∃ σ, σ ≼ᶜ omega ∧ ∀ ν, ν ∈ σ ↔ ∃ s, s ∈ FinSeq (omega : V) ∧
        ν = app μ s :=
      ⟨repl (FinSeq omega) fun s => app μ s,
        (repl_leC _).trans (FinSeq_countable (LeC.refl _)), fun ν => mem_repl⟩
    refine ⟨σ, fun ν hν => ?_, fun ν hν => ?_, hσc, fun x hx => ⟨fun hxT => ?_, ?_⟩⟩
    · obtain ⟨s, hs, rfl⟩ := (hσ ν).1 hν; exact hκ s hs
    · obtain ⟨s, hs, rfl⟩ := (hσ ν).1 hν; exact hμ.app_mem hs
    · rw [mem_Rl] at hx
      obtain ⟨i, hi, hTw, hC, hE⟩ := (h x hx).1 hxT
      refine ⟨subTwr μ x i, (isFn_subTwr _ _ _).isFunc fun n hn => ?_, hTw, hC, fun n hn => ?_⟩
      · rw [app_subTwr hn]
        exact (hσ _).2 ⟨_, hx.rst_mem_FinSeq ((mem_Rl.1 hi).app_mem hn), rfl⟩
      · rw [app_subTwr hn]; exact hE n hn
    · rintro ⟨t, -, hTw, hC, hE⟩
      exact mem_projM_of_tower (mem_Rl.1 hx) hTw hC hE
  · rintro ⟨σ, hσ, hσ₁, hσc, h⟩
    obtain ⟨e, he, he1, he2⟩ := exists_enum_omega (prin (FinSeq Z) ∅) hσc
    have hp := empty_mem_FinSeq Z
    have he3 : ∀ {n}, n ∈ (omega : V) → app e n ∈ meas κ Z ∧ app e n ∈ meas₁ Z := fun {n} hn => by
      rcases he1 n hn with h1 | h1
      · exact ⟨hσ _ h1, hσ₁ _ h1⟩
      · rw [h1]; exact ⟨mem_meas.2 (isMeas_prin hp κ), mem_meas₁.2 (isMeas₁_prin hp)⟩
    obtain ⟨μ, hμF, hμ⟩ : ∃ μ, IsFn μ (FinSeq omega) ∧ ∀ s, s ∈ FinSeq (omega : V) →
        app μ s = app e (dom s) := ⟨lam (FinSeq omega) _, isFn_lam _, fun s hs => app_lam hs⟩
    refine ⟨hT, μ, hμF.isFunc fun s hs => ?_, fun s hs => ?_, fun x hx => ⟨fun hxT => ?_, ?_⟩⟩
    · rw [hμ s hs]; exact (he3 (dom_mem_omega hs)).2
    · rw [hμ s hs]; exact (he3 (dom_mem_omega hs)).1
    · obtain ⟨t, ht, hTw, hC, hE⟩ := (h x (mem_Rl.2 hx)).1 hxT
      obtain ⟨i, hiF, hi⟩ := exists_fn (R := fun k j => j ∈ (omega : V) ∧ app e j = app t k)
        (omega : V) fun k hk => he2 _ (ht.app_mem hk)
      have hi' : IsFunc i omega (omega : V) := hiF.isFunc fun k hk => (hi k hk).1
      have hv : ∀ {n}, n ∈ (omega : V) → app μ (rst x (app i n)) = app t n := fun {n} hn => by
        rw [hμ _ (hx.rst_mem_FinSeq (hi n hn).1), dom_rst_branch hx (hi n hn).1, (hi n hn).2]
      have hv' : ∀ n, n ∈ (omega : V) → app t n = app (subTwr μ x i) n := fun n hn => by
        rw [app_subTwr hn, hv hn]
      exact ⟨i, mem_Rl.2 hi', hTw.congr hv', hC.congr hv', fun k hk => by
        rw [hv hk]; exact hE k hk⟩
    · rintro ⟨i, hi, hTw, hC, hE⟩
      exact mem_projM_of_tower hx hTw hC fun k hk => by rw [app_subTwr hk]; exact hE k hk

end DerivedModel
