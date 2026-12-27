module

public import DerivedModel.Section2.ClosureMeasures

/-!
# Finite products of measures, and countable intersections of homogeneous sets

The set `Hom^Y_κ` is closed under countable intersections (J. R. Steel, *The derived model
theorem*, after Definition 2.4; the paper leaves the proof to the reader). Let `A_j = S_{μ^j}` for
`j < ω`. The measure at `s ∈ Y^k` of a system for the intersection is the product of the measures
`μ^0_s`, ..., `μ^{k-1}_s`. If the towers `μ^j_x` are countably complete, a thread through given sets
of measure one for the product tower is found by choosing threads through the towers `μ^0_x`,
`μ^1_x`, ... one after the other.

* `exists_seq_of_step`: dependent choices along finite sequences, in a model of ZFC.
* `prdM X I l k`: the product of the measures `l_j` on `I_j`, `j < k`, on the finite sequences of
  elements of `X`. A set has measure one if it contains the sequences of length `k` of a tree that
  splits (`Splits`); `mem_prdM`, `ae_prdM_iff`, `isUltOn_prdM`, `ae_prdM_dom`, `isMeasOn_prdM`.
* `interSys Y Zf M`: the system of the products of the measures of the systems `M_j` with supports
  `Zf_j`; `ae_interSys_iff`, `isHomog_interSys`, `homS_interSys`. `isHomK_iInter`: closure under
  countable intersections.
* `lam_mem_pw`, `rst_lam`, `succ_subset_of_mem`, `app_mem_of_FinSeq`: finite sequences that are
  given by operations.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Dependent choices -/

section Choices

variable {V : Type u} [L.Structure V] [IsZFC V] {S : V}

/-- Dependent choices: if every finite sequence with the property `P` can be extended by an element
of `S`, there is an infinite sequence whose initial segments have the property. -/
theorem exists_seq_of_step {P : V → Prop} (h0 : P ∅)
    (step : ∀ q, q ∈ FinSeq S → P q → ∃ a, a ∈ S ∧ P (snoc q a))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∃ x, IsFunc x omega S ∧ ∀ n, n ∈ (omega : V) → P (rst x n) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    DP.comp₁ hP hf
  obtain ⟨a₀, ha₀, -⟩ := step ∅ (empty_mem_FinSeq S) h0
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun q a => a ∈ S ∧ (P q → P (snoc q a))) (FinSeq S)
    fun q hq => by
      by_cases h : P q
      · obtain ⟨a, ha, h1⟩ := step q hq h; exact ⟨a, ha, fun _ => h1⟩
      · exact ⟨a₀, ha₀, fun h1 => (h h1).elim⟩
  obtain ⟨x, hx, h1⟩ := exists_play (M := S) (app g) (by prove_def) fun s hs => (hg s hs).1
  refine ⟨x, hx, fun n hn => ?_⟩
  refine omega_induction (P := fun n => P (rst x n)) (by prove_def) ?_ (fun n hn ih => ?_) hn
  · rw [rst_empty]; exact h0
  · rw [← hx.snoc_rst hn, h1 n hn]; exact (hg _ (hx.rst_mem_FinSeq hn)).2 ih

end Choices

/-! ### Finite products of measures -/

section Products

variable {V : Type u} [L.Structure V] {κ X I l k S S' A w : V}

section ZF

variable [IsZF V] {n : ℕ}

/-- The set `S` of finite sequences splits: for `w ∈ S` of length `j < k`, almost all `u` have
`w ⌢ u ∈ S`, with respect to the measure `l_j` on `I_j`. -/
def Splits (I l k S : V) : Prop := ∀ w, w ∈ S → dom w ∈ k →
  sep (app I (dom w)) (fun u => snoc w u ∈ S) ∈ app l (dom w)

@[defn] protected theorem DP.splits {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => Splits (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.Splits; prove_def

/-- The product of the measures `l_j` on `I_j`, `j < k`, as a measure on the finite sequences of
elements of `X ⊇ I_j`: the set `A` has measure one if and only if for almost all `u_0`, for almost
all `u_1`, ..., `⟨u_0, ..., u_{k - 1}⟩ ∈ A`. This is expressed by a tree `S` that splits. -/
noncomputable def prdM (X I l k : V) : V := sep (power (FinSeq X)) fun A =>
  ∃ S, S ⊆ FinSeq X ∧ ∅ ∈ S ∧ Splits I l k S ∧ ∀ w, w ∈ S → dom w = k → w ∈ A

@[defn] protected theorem DT.prdM {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => prdM (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.prdM; prove_def

theorem mem_prdM : A ∈ prdM X I l k ↔ A ⊆ FinSeq X ∧
    ∃ S, S ⊆ FinSeq X ∧ ∅ ∈ S ∧ Splits I l k S ∧ ∀ w, w ∈ S → dom w = k → w ∈ A := by
  rw [prdM, mem_sep, mem_power]

theorem ae_prdM_iff {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (FinSeq X) P ∈ prdM X I l k ↔
      ∃ S, S ⊆ FinSeq X ∧ ∅ ∈ S ∧ Splits I l k S ∧ ∀ w, w ∈ S → dom w = k → P w := by
  rw [mem_prdM, and_iff_right (show sep (FinSeq X) P ⊆ FinSeq X from
    fun z hz => ((mem_sep hP).1 hz).1)]
  refine exists_congr fun S => and_congr_right fun hS => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun hw => imp_congr_right
      fun _ => ?_
  rw [mem_sep hP]; exact and_iff_right (hS w hw)

variable (hl : ∀ j, j ∈ k → IsUltOn (app I j) (app l j)) (hX : ∀ j, j ∈ k → app I j ⊆ X)

include hl hX

/-- A set that splits has elements of all lengths up to `k`. -/
theorem Splits.exists_dom_eq (h : Splits I l k S) (hS : S ⊆ FinSeq X) (h0 : ∅ ∈ S) {m : V}
    (hm : m ∈ (omega : V)) (hmk : m ⊆ k) : ∃ w, w ∈ S ∧ dom w = m := by
  refine omega_induction (P := fun m => m ⊆ k → ∃ w, w ∈ S ∧ dom w = m) (by prove_def)
    (fun _ => ⟨∅, h0, dom_empty⟩) (fun m _ ih hmk => ?_) hm hmk
  have hmk' : m ∈ k := hmk m (by simp)
  obtain ⟨w, hw, rfl⟩ := ih fun z hz => hmk z (mem_succ.2 (.inl hz))
  obtain ⟨u, hu, h1⟩ := ae_exists (hl _ hmk') (h w hw hmk')
  exact ⟨_, h1, dom_snoc (hS w hw) (hX _ hmk' u hu)⟩

theorem isUltOn_prdM (hk : k ∈ (omega : V)) : IsUltOn (FinSeq X) (prdM X I l k) := by
  refine ⟨fun A hA => (mem_prdM.1 hA).1, fun A B hA hAB hB => ?_, fun A B hA hB => ?_,
    fun A hA => ?_, fun h1 => ?_⟩
  · obtain ⟨-, S, h1, h2, h3, h4⟩ := mem_prdM.1 hA
    exact mem_prdM.2 ⟨hB, S, h1, h2, h3, fun w hw hd => hAB _ (h4 w hw hd)⟩
  · obtain ⟨hA, S, h1, h2, h3, h4⟩ := mem_prdM.1 hA
    obtain ⟨-, S', h1', h2', h3', h4'⟩ := mem_prdM.1 hB
    refine mem_prdM.2 ⟨fun z hz => hA z (mem_inter.1 hz).1, S ∩ S',
      fun z hz => h1 z (mem_inter.1 hz).1, mem_inter.2 ⟨h2, h2'⟩, fun w hw hd => ?_, fun w hw hd =>
        mem_inter.2 ⟨h4 w (mem_inter.1 hw).1 hd, h4' w (mem_inter.1 hw).2 hd⟩⟩
    obtain ⟨hw, hw'⟩ := mem_inter.1 hw
    exact ae_mono (hl _ hd) (ae_and (hl _ hd) (h3 w hw hd) (h3' w hw' hd)) fun u _ h5 =>
      mem_inter.2 h5
  · -- `G B w`: some tree above `w` splits and has its elements of length `k` in `B`
    let G : V → V → Prop := fun B w => ∃ S, S ⊆ FinSeq X ∧ w ∈ S ∧ Splits I l k S ∧
      ∀ w, w ∈ S → dom w = k → w ∈ B
    have hstep : ∀ B w, w ∈ FinSeq X → dom w ∈ k →
        sep (app I (dom w)) (fun u => G B (snoc w u)) ∈ app l (dom w) → G B w := by
      intro B w hw hd h1
      refine ⟨sep (FinSeq X) fun v => v = w ∨ G B v, fun v hv => ((mem_sep).1 hv).1,
        (mem_sep).2 ⟨hw, .inl rfl⟩, fun v hv hdv => ?_, fun v hv hdv => ?_⟩
      · obtain ⟨-, rfl | ⟨S, h2, h3, h4, h5⟩⟩ := (mem_sep).1 hv
        · exact ae_mono (hl _ hdv) h1 fun u hu h2 => (mem_sep).2
            ⟨snoc_mem_FinSeq hw (hX _ hdv u hu), .inr h2⟩
        · exact ae_mono (hl _ hdv) (h4 v h3 hdv) fun u _ h6 => (mem_sep).2
            ⟨h2 _ h6, .inr ⟨S, h2, h6, h4, h5⟩⟩
      · obtain ⟨-, rfl | ⟨S, -, h3, -, h5⟩⟩ := (mem_sep).1 hv
        · exact (mem_irrefl k (hdv ▸ hd)).elim
        · exact h5 v h3 hdv
    have hlast : ∀ B w, w ∈ FinSeq X → dom w = k → w ∈ B → G B w := fun B w hw hd h1 =>
      ⟨upair w w, fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hw, by simp,
        fun v hv hdv => by
          rw [mem_upair, or_self] at hv; exact (mem_irrefl k (by rwa [hv, hd] at hdv)).elim,
        fun v hv _ => by rw [mem_upair, or_self] at hv; exact hv ▸ h1⟩
    by_contra hcon
    push Not at hcon
    have hroot : ∀ B, B ⊆ FinSeq X → B ∉ prdM X I l k → ¬ G B ∅ := fun B hB h1 h2 => by
      obtain ⟨S, h2, h3, h4, h5⟩ := h2
      exact h1 (mem_prdM.2 ⟨hB, S, h2, h3, h4, h5⟩)
    let S := sep (FinSeq X) fun w => ¬ G A w ∧ ¬ G (FinSeq X \ A) w
    obtain ⟨w, hw, hd⟩ := Splits.exists_dom_eq (S := S) hl hX (fun w hw hd => by
        obtain ⟨hw, h1, h2⟩ := (mem_sep).1 hw
        have h3 := (ae_not_iff (hl _ hd) (P := fun u => G A (snoc w u))).2
          fun h => h1 (hstep _ w hw hd h)
        have h4 := (ae_not_iff (hl _ hd) (P := fun u => G (FinSeq X \ A) (snoc w u))).2
          fun h => h2 (hstep _ w hw hd h)
        exact ae_mono (hl _ hd) (ae_and (hl _ hd) h3 h4) fun u hu h5 =>
          (mem_sep).2 ⟨snoc_mem_FinSeq hw (hX _ hd u hu), h5⟩)
      (fun w hw => ((mem_sep).1 hw).1) ((mem_sep).2 ⟨empty_mem_FinSeq X, hroot A hA hcon.1,
        hroot _ (fun _ hz => (mem_sdiff.1 hz).1) hcon.2⟩) hk (Subset.refl k)
    obtain ⟨hw, h1, h2⟩ := (mem_sep).1 hw
    by_cases h3 : w ∈ A
    · exact h1 (hlast A w hw hd h3)
    · exact h2 (hlast _ w hw hd (mem_sdiff.2 ⟨hw, h3⟩))
  · obtain ⟨-, S, h2, h3, h4, h5⟩ := mem_prdM.1 h1
    obtain ⟨w, hw, hd⟩ := h4.exists_dom_eq hl hX h2 h3 hk (Subset.refl k)
    exact notMem_empty _ (h5 w hw hd)

/-- Almost all sequences have length `k`. -/
theorem ae_prdM_dom : sep (FinSeq X) (fun w => dom w = k) ∈ prdM X I l k :=
  (ae_prdM_iff).2 ⟨FinSeq X, Subset.refl _, empty_mem_FinSeq X, fun w hw hd =>
    ae_of_forall (hl _ hd) fun u hu => snoc_mem_FinSeq hw (hX _ hd u hu), fun _ _ h => h⟩

end ZF

section ZFC

variable [IsZFC V]

/-- A finite product of `κ`-additive measures is `κ`-additive. -/
theorem isMeasOn_prdM (hl : ∀ j, j ∈ k → IsMeasOn κ (app I j) (app l j))
    (hX : ∀ j, j ∈ k → app I j ⊆ X) (hk : k ∈ (omega : V)) :
    IsMeasOn κ (FinSeq X) (prdM X I l k) := by
  refine ⟨isUltOn_prdM (fun j hj => (hl j hj).ult) hX hk, fun F hF hs => ?_⟩
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun A S => S ⊆ FinSeq X ∧ ∅ ∈ S ∧ Splits I l k S ∧
    ∀ w, w ∈ S → dom w = k → w ∈ A) F fun A hA => (mem_prdM.1 (hF A hA)).2
  refine (ae_prdM_iff).2 ⟨sep (FinSeq X) fun w => ∀ A, A ∈ F → w ∈ app g A,
    fun w hw => ((mem_sep).1 hw).1, (mem_sep).2 ⟨empty_mem_FinSeq X, fun A hA => (hg A hA).2.1⟩,
    fun w hw hd => ?_, fun w hw hd A hA => (hg A hA).2.2.2 w (((mem_sep).1 hw).2 A hA) hd⟩
  obtain ⟨hw, h1⟩ := (mem_sep).1 hw
  exact ae_mono (hl _ hd).ult ((hl _ hd).ae_ball' hs (P := fun A u => snoc w u ∈ app g A)
    fun A hA => (hg A hA).2.2.1 w (h1 A hA) hd) fun u hu h2 =>
      (mem_sep).2 ⟨snoc_mem_FinSeq hw (hX _ hd u hu), h2⟩

end ZFC

end Products

/-! ### The system for a countable intersection -/

section Intersection

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {n : ℕ} {Y Zf M W s k w u i m : V}

/-- For `w = ⟨u_j : j < k⟩` with `u_j ∈ Z^k` the sequence with the entries
`⟨u_j ↾ (i + 1) : j ≤ i⟩`, `i < k`. Its restriction to `m ≤ k` depends only on
`⟨u_j ↾ m : j < m⟩`. -/
noncomputable def diag (k w : V) : V :=
  lam k fun i => lam (succ i) fun j => rst (app w j) (succ i)

@[defn] protected theorem DT.diag {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => diag (f c) (g c) := by unfold DerivedModel.diag; prove_def

/-- The sequence `⟨u_j ↾ m : j < m⟩` for `w = ⟨u_j : j < k⟩`, and `⟨u_j ↾ m : j < k⟩` if `k < m`. -/
noncomputable def cutS (m w : V) : V := lam (dom w ∩ m) fun j => rst (app w j) m

@[defn] protected theorem DT.cutS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cutS (f c) (g c) := by unfold DerivedModel.cutS; prove_def

/-- The homogeneity system for the intersection of the sets of the systems `M_j`, `j < ω`, with
supports `Z_j`: the measure at `s ∈ Y^k` is the image of the product of the measures `M_j(s)`,
`j < k`. -/
noncomputable def interSys (Y Zf M : V) : V := lam (FinSeq Y) fun s =>
  img (FinSeq (FinSeq (bigU omega (app Zf)))) (FinSeq (FinSeq (FinSeq (bigU omega (app Zf)))))
    (diag (dom s)) (prdM (FinSeq (bigU omega (app Zf))) (lam omega fun j => FinSeq (app Zf j))
      (lam omega fun j => app (app M j) s) (dom s))

theorem isFn_FinSeq_app {Z : V} (hw : w ∈ FinSeq Z) : IsFn w (dom w) :=
  (isFunc_of_mem_FinSeq hw).isFn

theorem app_mem_of_FinSeq {Z : V} (hw : w ∈ FinSeq Z) (hi : i ∈ dom w) : app w i ∈ Z :=
  (isFunc_of_mem_FinSeq hw).app_mem hi

/-- A function on a natural number with values in `Z` is a finite sequence. -/
theorem lam_mem_pw {Z : V} (hk : k ∈ (omega : V)) {F : V → V} (h : ∀ i, i ∈ k → F i ∈ Z)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : lam k F ∈ pw Z k :=
  (mem_pw_iff hk).2 ((isFn_lam k hF).isFunc fun i hi => by rw [app_lam hi hF]; exact h i hi)

theorem app_diag (hi : i ∈ k) : app (diag k w) i = lam (succ i) fun j => rst (app w j) (succ i) :=
  app_lam hi

theorem succ_subset_of_mem (hk : k ∈ (omega : V)) (hi : i ∈ k) : succ i ⊆ k := fun z hz => by
  rcases mem_succ.1 hz with h | rfl
  · exact subset_of_mem_omega hk hi z h
  · exact hi

theorem diag_mem_pw {Z : V} (hw : w ∈ pw (FinSeq Z) k) : diag k w ∈ pw (FinSeq (FinSeq Z)) k := by
  have hk := mem_omega_of_mem_pw hw
  obtain ⟨hw', rfl⟩ := mem_pw.1 hw
  refine lam_mem_pw hk fun i hi => (mem_pw.1 (lam_mem_pw (succ_mem_omega (mem_omega_of_mem hk hi))
    fun j hj => ?_)).1
  exact rst_mem_FinSeq_of_mem_omega (app_mem_of_FinSeq hw' (succ_subset_of_mem hk hi j hj))
    (succ_mem_omega (mem_omega_of_mem hk hi))

theorem rst_lam {a b : V} {F : V → V} (h : a ⊆ b)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : rst (lam b F) a = lam a F :=
  IsFn.ext ((isFn_lam b hF).rst h) (isFn_lam a hF) fun i hi => by
    rw [(isFn_lam b hF).app_rst h hi, app_lam (h i hi) hF, app_lam hi hF]

theorem rst_diag {Z : V} (hw : w ∈ pw (FinSeq Z) k) (hm : m ∈ (omega : V)) (hmk : m ⊆ k) :
    rst (diag k w) m = diag m (cutS m w) := by
  obtain ⟨-, rfl⟩ := mem_pw.1 hw
  have h1 : dom w ∩ m = m := SetModel.ext fun z => by
    rw [mem_inter]; exact ⟨fun h => h.2, fun h => ⟨hmk z h, h⟩⟩
  rw [diag, rst_lam hmk, diag]
  refine lam_congr fun i hi => lam_congr fun j hj => ?_
  have h2 := succ_subset_of_mem hm hi
  rw [cutS, h1, app_lam (h2 j hj), rst_rst h2]

theorem cutS_mem {Z : V} (hw : w ∈ FinSeq (FinSeq Z)) (hm : m ∈ (omega : V)) :
    cutS m w ∈ FinSeq (FinSeq Z) ∧ dom (cutS m w) = dom w ∩ m := by
  have h1 : dom w ∩ m ∈ (omega : V) := by
    rcases omega_total (dom_mem_omega hw) hm with h | h
    · rw [show dom w ∩ m = dom w from SetModel.ext fun z => by
        rw [mem_inter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h z h1⟩⟩]
      exact dom_mem_omega hw
    · rw [show dom w ∩ m = m from SetModel.ext fun z => by
        rw [mem_inter]; exact ⟨fun h1 => h1.2, fun h1 => ⟨h z h1, h1⟩⟩]
      exact hm
  exact mem_pw.1 (lam_mem_pw h1 fun j hj => rst_mem_FinSeq_of_mem_omega
    (app_mem_of_FinSeq hw (mem_inter.1 hj).1) hm)

/-- The sequence `⟨u_j ↾ m⟩` for `w ⌢ u`. -/
theorem cutS_snoc {Z : V} (hw : w ∈ FinSeq Z) (hu : u ∈ Z) (hm : m ∈ (omega : V)) :
    (dom w ∈ m → cutS m (snoc w u) = snoc (cutS m w) (rst u m)) ∧
      (dom w ∉ m → cutS m (snoc w u) = cutS m w) := by
  have hk := dom_mem_omega hw
  have hwf := isFunc_of_mem_FinSeq hw
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : dom w ∩ m = dom w := SetModel.ext fun z => by
      rw [mem_inter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, subset_of_mem_omega hm h z h1⟩⟩
    have h2 : succ (dom w) ∩ m = succ (dom w) := SetModel.ext fun z => by
      rw [mem_inter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, succ_subset_of_mem hm h z h1⟩⟩
    have h3 : IsFunc (cutS m w) (dom w) (ran (cutS m w) ∪ upair (rst u m) (rst u m)) := by
      rw [cutS, h1]
      exact (isFn_lam _).isFunc fun j hj => mem_union.2 (.inl (IsFunc.app_mem (isFn_lam _) hj))
    have h4 : rst u m ∈ ran (cutS m w) ∪ upair (rst u m) (rst u m) := mem_union.2 (.inr (by simp))
    refine IsFn.ext (x := succ (dom w)) ?_ (isFunc_snoc h3 h4).isFn fun j hj => ?_
    · rw [cutS, dom_snoc hw hu, h2]; exact isFn_lam _
    rw [cutS, dom_snoc hw hu, h2, app_lam hj]
    rcases mem_succ.1 hj with hj' | rfl
    · rw [app_snoc_of_mem h3 h4 hj', app_snoc_of_mem hwf hu hj', cutS, h1, app_lam hj']
    · rw [app_snoc_last h3 h4, app_snoc_last hwf hu]
  · have h1 : m ⊆ dom w := (isOrd_of_mem_omega hk).not_mem_iff (isOrd_of_mem_omega hm) |>.1 h
    have h2 : succ (dom w) ∩ m = dom w ∩ m := SetModel.ext fun z => by
      rw [mem_inter, mem_inter]
      exact ⟨fun h2 => ⟨h1 z h2.2, h2.2⟩, fun h2 => ⟨mem_succ.2 (.inl h2.1), h2.2⟩⟩
    rw [cutS, dom_snoc hw hu, h2, cutS]
    exact lam_congr fun j hj => by rw [app_snoc_of_mem hwf hu (mem_inter.1 hj).1]

end ZF

section ZFC

variable [IsZFC V] {κ Y Zf M x s : V}

theorem app_subset_bigU {j : V} (hj : j ∈ (omega : V)) : app Zf j ⊆ bigU omega (app Zf) :=
  fun _ hz => (mem_bigU).2 ⟨j, hj, hz⟩

/-- The data of the products of the system `interSys`. -/
theorem interSys_data (h : ∀ j, j ∈ (omega : V) → IsHomog κ Y (app Zf j) (app M j))
    (hs : s ∈ FinSeq Y) {j : V} (hj : j ∈ dom s) :
    app (lam omega fun j => FinSeq (app Zf j)) j = FinSeq (app Zf j) ∧
      app (lam omega fun j => app (app M j) s) j = app (app M j) s ∧
      IsMeasOn₁ (FinSeq (app Zf j)) (app (app M j) s) ∧
      IsMeasOn κ (FinSeq (app Zf j)) (app (app M j) s) ∧
      FinSeq (app Zf j) ⊆ FinSeq (bigU omega (app Zf)) := by
  have hj' := mem_omega_of_mem (dom_mem_omega hs) hj
  exact ⟨app_lam hj', app_lam hj', (h j hj').app_mem hs, (h j hj').isMeasOn hs,
    FinSeq_mono (app_subset_bigU hj')⟩

/-- A set has measure one for `interSys` if and only if some tree splits and has the sequences
`w` of maximal length with `diag k w` in the set. -/
theorem ae_interSys_iff (h : ∀ j, j ∈ (omega : V) → IsHomog κ Y (app Zf j) (app M j))
    (hs : s ∈ FinSeq Y) {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (FinSeq (FinSeq (FinSeq (bigU omega (app Zf))))) P ∈ app (interSys Y Zf M) s ↔
      ∃ S, S ⊆ FinSeq (FinSeq (bigU omega (app Zf))) ∧ ∅ ∈ S ∧
        (∀ w, w ∈ S → dom w ∈ dom s →
          sep (FinSeq (app Zf (dom w))) (fun u => snoc w u ∈ S) ∈ app (app M (dom w)) s) ∧
        ∀ w, w ∈ S → dom w = dom s → P (diag (dom s) w) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    DP.comp₁ hP hf
  have hk := dom_mem_omega hs
  have hd := fun j hj => interSys_data h hs (j := j) hj
  have hl : ∀ j, j ∈ dom s → IsUltOn (app (lam omega fun j => FinSeq (app Zf j)) j)
      (app (lam omega fun j => app (app M j) s) j) := fun j hj => by
    obtain ⟨h1, h2, h3, -⟩ := hd j hj; rw [h1, h2]; exact h3.ult
  have hX : ∀ j, j ∈ dom s → app (lam omega fun j => FinSeq (app Zf j)) j ⊆
      FinSeq (bigU omega (app Zf)) := fun j hj => by
    obtain ⟨h1, -, -, -, h5⟩ := hd j hj; rwa [h1]
  have hU := isUltOn_prdM hl hX hk
  rw [interSys, app_lam hs, ae_img_iff hU (ae_mono hU (ae_prdM_dom hl hX) fun w hw h1 =>
    (mem_pw.1 (diag_mem_pw (mem_pw.2 ⟨hw, h1⟩))).1), ae_prdM_iff]
  refine exists_congr fun S => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall_congr' fun w => imp_congr_right fun _ => imp_congr_right
      fun hw => ?_
  obtain ⟨h1, h2, -⟩ := hd _ hw
  rw [h1, h2]

theorem isMeasOn_interSys {κ' : V} (h : ∀ j, j ∈ (omega : V) → IsHomog κ Y (app Zf j) (app M j))
    (hs : s ∈ FinSeq Y) (h' : ∀ j, j ∈ dom s → IsMeasOn κ' (FinSeq (app Zf j)) (app (app M j) s)) :
    IsMeasOn κ' (FinSeq (FinSeq (FinSeq (bigU omega (app Zf))))) (app (interSys Y Zf M) s) := by
  have hk := dom_mem_omega hs
  have hd := fun j hj => interSys_data h hs (j := j) hj
  have hl : ∀ j, j ∈ dom s → IsMeasOn κ' (app (lam omega fun j => FinSeq (app Zf j)) j)
      (app (lam omega fun j => app (app M j) s) j) := fun j hj => by
    obtain ⟨h1, h2, -⟩ := hd j hj; rw [h1, h2]; exact h' j hj
  have hX : ∀ j, j ∈ dom s → app (lam omega fun j => FinSeq (app Zf j)) j ⊆
      FinSeq (bigU omega (app Zf)) := fun j hj => by
    obtain ⟨h1, -, -, -, h5⟩ := hd j hj; rwa [h1]
  have hU := isMeasOn_prdM hl hX hk
  rw [interSys, app_lam hs]
  exact hU.image (ae_mono hU.ult (ae_prdM_dom (fun j hj => (hl j hj).ult) hX) fun w hw h1 =>
    (mem_pw.1 (diag_mem_pw (mem_pw.2 ⟨hw, h1⟩))).1)

/-- The products of the measures of countably many homogeneity systems form a homogeneity
system. -/
theorem isHomog_interSys (h : ∀ j, j ∈ (omega : V) → IsHomog κ Y (app Zf j) (app M j)) :
    IsHomog κ Y (FinSeq (FinSeq (bigU omega (app Zf)))) (interSys Y Zf M) := by
  obtain ⟨κ₁, hκ₁⟩ := exists_omega1 (V := V)
  have h1 : ∀ s, s ∈ FinSeq Y → IsMeasOn₁ (FinSeq (FinSeq (FinSeq (bigU omega (app Zf)))))
      (app (interSys Y Zf M) s) := fun s hs => (isMeasOn_omega1_iff hκ₁).1 <|
    isMeasOn_interSys h hs fun j hj => (isMeasOn_omega1_iff hκ₁).2 (interSys_data h hs hj).2.2.1
  have hdim : ∀ s, s ∈ FinSeq Y → IsDim (FinSeq (FinSeq (bigU omega (app Zf))))
      (app (interSys Y Zf M) s) (dom s) := fun s hs => ⟨dom_mem_omega hs, by
    rw [pw, ae_interSys_iff h hs]
    refine ⟨_, Subset.refl _, empty_mem_FinSeq _, fun w hw hd => ?_, fun w hw hd =>
      (mem_pw.1 (diag_mem_pw (mem_pw.2 ⟨hw, hd⟩))).2⟩
    obtain ⟨-, -, h3, -, h5⟩ := interSys_data h hs hd
    exact ae_of_forall h3.ult fun u hu => snoc_mem_FinSeq hw (h5 u hu)⟩
  refine ⟨(isFn_lam _).isFunc fun s hs => mem_meas₁.2 (h1 s hs), fun s hs => mem_meas.2 <|
    isMeasOn_interSys h hs fun j hj => (interSys_data h hs hj).2.2.2.1, hdim,
    fun s t hs ht hst => ?_⟩
  obtain ⟨hdst, hst'⟩ := (FinSeq_subset_iff hs ht).1 hst
  have hm := dom_mem_omega hs
  have hk := dom_mem_omega ht
  refine projects_of (h1 t ht).ult (h1 s hs).ult (hdim t ht) (hdim s hs) hdst fun A hA => ?_
  obtain ⟨S, hS, h0, hS1, hS2⟩ := (ae_interSys_iff h hs).1
    ((mem_iff_ae ((h1 s hs).ult.sub A hA)).1 hA)
  refine (ae_interSys_iff h ht).2 ⟨sep (FinSeq (FinSeq (bigU omega (app Zf)))) fun w =>
    cutS (dom s) w ∈ S, fun w hw => ((mem_sep).1 hw).1, (mem_sep).2 ⟨empty_mem_FinSeq _, ?_⟩,
    fun w hw hd => ?_, fun w hw hd => ?_⟩
  · have h2 : cutS (dom s) (∅ : V) = ∅ := by
      have h3 := cutS_mem (Z := bigU omega (app Zf)) (empty_mem_FinSeq _) hm
      refine mem_pw_zero.1 (mem_pw.2 ⟨h3.1, ?_⟩)
      rw [h3.2, dom_empty]
      exact eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).1
    rwa [h2]
  · obtain ⟨hw, h2⟩ := (mem_sep).1 hw
    obtain ⟨-, -, h3, -, h5⟩ := interSys_data h ht hd
    have hd' := mem_omega_of_mem hk hd
    have hcut := fun u (hu : u ∈ FinSeq (app Zf (dom w))) => cutS_snoc hw (h5 u hu) hm
    by_cases h6 : dom w ∈ dom s
    · have h7 : dom (cutS (dom s) w) = dom w := by
        rw [(cutS_mem hw hm).2]
        exact SetModel.ext fun z => by
          rw [mem_inter]
          exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, subset_of_mem_omega hm h6 z h1⟩⟩
      have h8 := hS1 _ h2 (h7 ▸ h6)
      rw [h7] at h8
      have hH := h _ hd'
      have h9 := ((hH.proj s t hs ht hst).ae_iff h3.ult (hH.app_mem hs).ult (hH.dim s hs)).1 h8
      exact ae_mono h3.ult h9 fun u hu h10 =>
        (mem_sep).2 ⟨snoc_mem_FinSeq hw (h5 u hu), by rw [(hcut u hu).1 h6]; exact h10⟩
    · exact ae_of_forall h3.ult fun u hu =>
        (mem_sep).2 ⟨snoc_mem_FinSeq hw (h5 u hu), by rw [(hcut u hu).2 h6]; exact h2⟩
  · obtain ⟨hw, h2⟩ := (mem_sep).1 hw
    rw [rst_diag (mem_pw.2 ⟨hw, hd⟩) hm hdst]
    refine hS2 _ h2 ?_
    rw [(cutS_mem hw hm).2, hd]
    exact SetModel.ext fun z => by
      rw [mem_inter]; exact ⟨fun h1 => h1.2, fun h1 => ⟨hdst z h1, h1⟩⟩

theorem homS_interSys_subset (h : ∀ j, j ∈ (omega : V) → IsHomog κ Y (app Zf j) (app M j))
    (hx : x ∈ homS Y (interSys Y Zf M)) {j : V} (hj : j ∈ (omega : V)) : x ∈ homS Y (app M j) := by
  have hI := isHomog_interSys h
  have hxf := (mem_homS.1 hx).1
  have hH := h j hj
  refine (hH.mem_homS_iff hxf).2 fun B hB => ?_
  let B' : V → V := fun n => sep (FinSeq (app Zf j)) fun u => dom u = n ∧
    ∀ m, m ∈ succ n → rst u m ∈ app B m
  have hB' : ∀ n, n ∈ (omega : V) → B' n ∈ app (app M j) (rst x n) := fun n hn => by
    have h1 := (hH.isMeasTower hxf).isCohSeq.sep_mem (B := B) (fun m hm => by
      rw [app_twr hm]; exact hB m hm) hn
    rwa [app_twr hn] at h1
  -- the values at `n` are the sequences `diag n w` for which the entry `j` of `w` is in `B' n`
  have hdom : ∀ {n}, n ∈ (omega : V) → dom (rst x n) = n := fun hn => dom_rst_branch hxf hn
  obtain ⟨g, hg, h1⟩ := (hI.mem_homS_iff hxf).1 hx (lam omega fun n =>
    sep (FinSeq (FinSeq (FinSeq (bigU omega (app Zf))))) fun v =>
      ∃ w, w ∈ pw (FinSeq (bigU omega (app Zf))) n ∧ v = diag n w ∧ (j ∈ n → app w j ∈ B' n))
    fun n hn => by
      have hs := hxf.rst_mem_FinSeq hn
      rw [app_lam hn, ae_interSys_iff h hs, hdom hn]
      refine ⟨sep (FinSeq (FinSeq (bigU omega (app Zf)))) fun w => j ∈ dom w → app w j ∈ B' n,
        fun w hw => ((mem_sep).1 hw).1, (mem_sep).2 ⟨empty_mem_FinSeq _, fun h1 => ?_⟩,
        fun w hw hd => ?_, fun w hw hd => ?_⟩
      · rw [dom_empty] at h1; exact (notMem_empty _ h1).elim
      · obtain ⟨hw, h1⟩ := (mem_sep).1 hw
        obtain ⟨-, -, h3, -, h5⟩ := interSys_data h hs (hdom hn ▸ hd)
        have hwf := isFunc_of_mem_FinSeq hw
        by_cases hij : dom w = j
        · refine ae_of_mem h3.ult (A := B' n) (by rw [hij]; exact hB' n hn) fun u hu => ?_
          have hu' := h5 u (h3.ult.sub _ (by rw [hij]; exact hB' n hn) u hu)
          refine (mem_sep).2 ⟨snoc_mem_FinSeq hw hu', fun _ => ?_⟩
          rw [← hij, app_snoc_last hwf hu']; exact hu
        · refine ae_of_forall h3.ult fun u hu => (mem_sep).2 ⟨snoc_mem_FinSeq hw (h5 u hu),
            fun h6 => ?_⟩
          rw [dom_snoc hw (h5 u hu)] at h6
          have h7 := (mem_succ.1 h6).resolve_right fun h8 => hij h8.symm
          rw [app_snoc_of_mem hwf (h5 u hu) h7]; exact h1 h7
      · obtain ⟨hw, h1⟩ := (mem_sep).1 hw
        exact ⟨w, mem_pw.2 ⟨hw, hd⟩, rfl, fun h2 => h1 (hd ▸ h2)⟩
  -- the thread for `B` is read off from the entries `j`
  have key : ∀ i, i ∈ (omega : V) → j ⊆ i → app (app g i) j ∈ B' (succ i) ∧
      ∀ i', i' ∈ i → j ⊆ i' → app (app g i') j = rst (app (app g i) j) (succ i') :=
      fun i hi hji => by
    have hi1 := succ_mem_omega hi
    have h2 := h1 _ hi1
    rw [app_lam hi1] at h2
    obtain ⟨-, w, hw, h3, h4⟩ := (mem_sep).1 h2
    have hj1 : j ∈ succ i := mem_succ_of_subset hj hi hji
    have h5 := h4 hj1
    have h6 : ∀ i', i' ∈ succ i → j ⊆ i' → app (app g i') j = rst (app w j) (succ i') :=
        fun i' hi' hji' => by
      have hi'ω := mem_omega_of_mem hi1 hi'
      rw [← hg.app_rst (mem_omega_subset hi1) hi', h3, app_diag hi',
        app_lam (mem_succ_of_subset hj hi'ω hji')]
    have h7 : app (app g i) j = app w j := by
      rw [h6 i (by simp) hji]
      have h8 := (mem_sep).1 h5
      exact rst_mem_pw_self (mem_pw.2 ⟨h8.1, h8.2.1⟩)
    rw [h7]
    exact ⟨h5, fun i' hi' hji' => h6 i' (mem_succ.2 (.inl hi')) hji'⟩
  have hun : ∀ n, n ∈ (omega : V) → n ∪ j ∈ (omega : V) := fun n hn => by
    rcases omega_total hn hj with h2 | h2
    · rwa [show n ∪ j = j from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h3 => h3.elim (h2 z) fun h4 => h4, .inr⟩]
    · rwa [show n ∪ j = n from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h3 => h3.elim (fun h4 => h4) (h2 z), .inl⟩]
  have hsub : ∀ {n : V}, n ⊆ n ∪ j := fun z hz => mem_union.2 (.inl hz)
  have hsub' : ∀ {n : V}, j ⊆ n ∪ j := fun z hz => mem_union.2 (.inr hz)
  obtain ⟨f, hf, h2⟩ := exists_branch_of_chain (Z := app Zf j)
    (c := lam omega fun n => rst (app (app g (n ∪ j)) j) n) fun n hn => by
      have hn1 := succ_mem_omega hn
      obtain ⟨h3, -⟩ := key _ (hun n hn) hsub'
      obtain ⟨h4, h5⟩ := key _ (hun _ hn1) hsub'
      have h6 := (mem_sep).1 h3
      have h7 : n ∪ j ⊆ succ n ∪ j := fun z hz =>
        mem_union.2 ((mem_union.1 hz).imp_left fun h8 => mem_succ.2 (.inl h8))
      rw [app_lam hn, app_lam hn1]
      refine ⟨rst_mem_pw (mem_pw.2 ⟨h6.1, h6.2.1⟩) hn (Subset.trans hsub (subset_succ _)), ?_⟩
      rw [rst_rst (subset_succ n)]
      rcases mem_succ.1 (mem_succ_of_subset (hun n hn) (hun _ hn1) h7) with h8 | h8
      · rw [h5 _ h8 hsub', rst_rst (Subset.trans hsub (subset_succ _))]
      · rw [h8]
  refine ⟨f, hf, fun n hn => ?_⟩
  rw [h2 n hn, app_lam hn]
  exact ((mem_sep).1 (key _ (hun n hn) hsub').1).2.2 n (mem_succ.2 (.inl
    (mem_succ_of_subset hn (hun n hn) hsub)))

theorem mem_homS_interSys (h : ∀ j, j ∈ (omega : V) → IsHomog κ Y (app Zf j) (app M j))
    (hxf : IsFunc x omega Y) (hx : ∀ j, j ∈ (omega : V) → x ∈ homS Y (app M j)) :
    x ∈ homS Y (interSys Y Zf M) := by
  have hI := isHomog_interSys h
  have hdom : ∀ {n}, n ∈ (omega : V) → dom (rst x n) = n := fun hn => dom_rst_branch hxf hn
  refine (hI.mem_homS_iff hxf).2 fun A hA => ?_
  obtain ⟨S, -, hS⟩ := exists_fn (R := fun n S =>
    S ⊆ FinSeq (FinSeq (bigU omega (app Zf))) ∧ ∅ ∈ S ∧
      (∀ w, w ∈ S → dom w ∈ n → sep (FinSeq (app Zf (dom w))) (fun u => snoc w u ∈ S) ∈
        app (app M (dom w)) (rst x n)) ∧ ∀ w, w ∈ S → dom w = n → diag n w ∈ app A n) omega
    fun n hn => by
      have hs := hxf.rst_mem_FinSeq hn
      have h1 := (ae_interSys_iff h hs).1
        ((mem_iff_ae ((hI.app_mem hs).ult.sub _ (hA n hn))).1 (hA n hn))
      rwa [hdom hn] at h1
  -- the threads `u_i` through the towers of the systems `M_i` are chosen one after the other
  obtain ⟨X, hX, h1⟩ := exists_seq_of_step (S := funcs omega (bigU omega (app Zf)))
    (P := fun q => ∀ n, n ∈ (omega : V) → dom q ⊆ n →
      lam (dom q) (fun i => rst (app q i) n) ∈ app S n)
    (fun n hn _ => by
      have h2 := isFn_lam (dom (∅ : V)) (F := fun i => rst (app ∅ i) n)
      rw [show lam (dom (∅ : V)) (fun i => rst (app ∅ i) n) = ∅ from eq_empty_iff.2 fun z hz => by
        obtain ⟨i, hi, -⟩ := (mem_lam).1 hz
        rw [dom_empty] at hi; exact notMem_empty _ hi]
      exact (hS n hn).2.1) fun q hq hP => by
      have hi := dom_mem_omega hq
      have hqf := isFunc_of_mem_FinSeq hq
      have hH := h _ hi
      obtain ⟨u, hu, h2⟩ := (hH.mem_homS_iff hxf).1 (hx _ hi) (lam omega fun n =>
        sep (FinSeq (app Zf (dom q))) fun u => dom q ∈ n →
          snoc (lam (dom q) fun i => rst (app q i) n) u ∈ app S n) fun n hn => by
        have hU := (hH.app_mem (hxf.rst_mem_FinSeq hn)).ult
        rw [app_lam hn]
        by_cases h3 : dom q ∈ n
        · have h4 := (hS n hn).2.2.1 _ (hP n hn (subset_of_mem_omega hn h3)) (by
            rwa [(isFn_lam (dom q) (F := fun i => rst (app q i) n)).dom_eq])
          rw [(isFn_lam (dom q) (F := fun i => rst (app q i) n)).dom_eq] at h4
          exact ae_mono hU h4 fun _ _ h5 _ => h5
        · exact ae_of_forall hU fun _ _ h4 => (h3 h4).elim
      have hu' : IsFunc u omega (bigU omega (app Zf)) := hu.isFn.isFunc fun n hn =>
        app_subset_bigU hi _ (hu.app_mem hn)
      have hu'' := mem_funcs.2 hu'
      refine ⟨u, hu'', fun n hn h3 => ?_⟩
      rw [dom_snoc hq hu''] at h3 ⊢
      have h4 := h2 n hn
      rw [app_lam hn] at h4
      have h5 := ((mem_sep).1 h4).2 (h3 _ (by simp))
      have h6 : IsFunc (lam (dom q) fun i => rst (app q i) n) (dom q)
          (FinSeq (bigU omega (app Zf))) := (isFn_lam _).isFunc fun i hi' => by
        rw [app_lam hi']; exact (mem_funcs.1 (hqf.app_mem hi')).rst_mem_FinSeq hn
      have h7 := hu'.rst_mem_FinSeq hn
      rwa [IsFn.ext (x := succ (dom q)) (isFn_lam _) (isFunc_snoc h6 h7).isFn fun i hi' => by
        rw [app_lam hi']
        rcases mem_succ.1 hi' with hi' | rfl
        · rw [app_snoc_of_mem h6 h7 hi', app_lam hi', app_snoc_of_mem hqf hu'' hi']
        · rw [app_snoc_last h6 h7, app_snoc_last hqf hu''] ]
  refine ⟨lam omega fun m => lam (succ m) fun j => rst (app X j) (succ m), ?_, fun n hn => ?_⟩
  · refine (isFn_lam _).isFunc fun m hm => ?_
    rw [app_lam hm]
    exact (mem_pw.1 (lam_mem_pw (succ_mem_omega hm) fun j hj => (mem_funcs.1 (hX.app_mem
      (mem_omega_of_mem (succ_mem_omega hm) hj))).rst_mem_FinSeq (succ_mem_omega hm))).1
  · have hd : dom (rst X n) = n := dom_rst_branch hX hn
    have h2 := h1 n hn n hn (by rw [hd]; exact Subset.refl _)
    rw [hd] at h2
    have h3 := (hS n hn).2.2.2 _ h2 (isFn_lam _).dom_eq
    rw [rst_lam (mem_omega_subset hn)]
    convert h3 using 1
    refine lam_congr fun m hm => lam_congr fun j hj => ?_
    have hm' := succ_subset_of_mem hn hm
    rw [app_lam (hm' j hj), hX.app_rst (mem_omega_subset hn) (hm' j hj), rst_rst hm']

/-- The set of the system `interSys` is the intersection of the sets of the systems. -/
theorem homS_interSys (h : ∀ j, j ∈ (omega : V) → IsHomog κ Y (app Zf j) (app M j)) :
    homS Y (interSys Y Zf M) =
      sep (funcs omega Y) fun x => ∀ j, j ∈ (omega : V) → x ∈ homS Y (app M j) :=
  SetModel.ext fun x => by
    rw [mem_sep]
    exact ⟨fun hx => ⟨homS_subset x hx, fun j hj => homS_interSys_subset h hx hj⟩,
      fun hx => mem_homS_interSys h (mem_funcs.1 hx.1) hx.2⟩

/-- `Hom^Y_κ` is closed under countable intersections. -/
theorem isHomK_iInter {F : V} (h : ∀ n, n ∈ (omega : V) → IsHomK κ Y (app F n)) :
    IsHomK κ Y (sep (funcs omega Y) fun x => ∀ n, n ∈ (omega : V) → x ∈ app F n) := by
  obtain ⟨Zf, -, h1⟩ := exists_fn (R := fun n Z => ∃ μ, IsHomog κ Y Z μ ∧ app F n = homS Y μ)
    omega h
  obtain ⟨M, -, h2⟩ := exists_fn (R := fun n μ => IsHomog κ Y (app Zf n) μ ∧ app F n = homS Y μ)
    omega h1
  refine ⟨_, _, isHomog_interSys fun j hj => (h2 j hj).1, ?_⟩
  rw [homS_interSys fun j hj => (h2 j hj).1]
  refine SetModel.ext fun x => ?_
  rw [mem_sep, mem_sep]
  exact and_congr_right fun _ => forall_congr' fun n => imp_congr_right fun hn => by
    rw [(h2 n hn).2]

end ZFC

end Intersection

end DerivedModel
