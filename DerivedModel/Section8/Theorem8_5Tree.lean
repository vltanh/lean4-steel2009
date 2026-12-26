module

public import DerivedModel.Section2.ClosureSystems
public import DerivedModel.Section8.Theorem8_5Compatibility
public import DerivedModel.Section8.Theorem8_5Norms
public import DerivedModel.Section8.Theorem8_5Towers
public import DerivedModel.Section8.Theorem8_5Ultrafilter

/-!
# Homogeneous trees for Suslin and co-Suslin sets

The direction from right to left of Theorem 8.5 of J. R. Steel, *The derived model theorem*, by the
argument of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is homogeneous*, Theorem
1.1.

* `GmHyp.proj_thT`: the tree of the Moschovakis scale projects to `A*`.
* `GmHyp.isHomogFor`: the tree of the Moschovakis scale on `A*` is homogeneous.
* `IsHomogFor.exists_pre`: the preimage of the projection of a homogeneous tree under a Lipschitz
  function is the projection of a homogeneous tree.
* `dnS A`: the set `{x : evn x ∈ A or odd x is not constantly 0}`. The set `A` reduces to it, and
  every finite code has an extension in `(dnS A)*`.
* `exists_isHomogFor_of_scs`: a Suslin and co-Suslin set is the projection of a homogeneous tree.

Departure from the source: the authors' preprint of December 2, 2002 treats `A*` for every nonempty
`A` and says on p. 4 that `∅` is not in the measure `μ_ρ`. This fails if no element of `A*` extends
`ρ`, because then the second player wins by copying. The set `dnS A` in place of `A` excludes this
case.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A φ Θ l S κ T g θ μ N k n' s t x σ ρ : V}

/-! ### The tree of the scale -/

theorem subset_of_mem_succ_nat (hk : k ∈ (omega : V)) (h : n' ∈ succ k) : n' ⊆ k :=
  (mem_succ.1 h).elim (subset_of_mem_nat hk) fun h => h ▸ Subset.refl _

theorem opair_mem_thT : opair s t ∈ thT A Θ l ↔ (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq l) ∧
    ∃ σ n, σ ∈ stA A ∧ n ∈ (omega : V) ∧ s = rst σ n ∧ t = thS Θ n σ := by
  rw [thT, mem_sep, opair_mem_prod]
  simp only [opair_inj]

theorem dom_thS : dom (thS Θ N σ) = N := (isFn_lam (F := fun m => app (app Θ m) σ) _).dom_eq

theorem app_thS (hk : k ∈ N) : app (thS Θ N σ) k = app (app Θ k) σ :=
  app_lam (F := fun m => app (app Θ m) σ) hk

theorem rst_thS (h : k ⊆ N) : rst (thS Θ N σ) k = thS Θ k σ :=
  rst_lam (F := fun m => app (app Θ m) σ) h

theorem isTr_thT : IsTr omega l (thT A Θ l) := by
  refine ⟨fun z hz => ?_, fun s t k h hk => ?_⟩
  · obtain ⟨h1, σ, n, hσ, hn, rfl⟩ := (mem_sep).1 hz
    obtain ⟨h1, h2⟩ := opair_mem_prod.1 h1
    have h3 := isFunc_of_mem_FinSeq h2
    rw [dom_thS] at h3
    exact ⟨n, hn, _, _, (mem_Rl.1 (mem_stA.1 hσ).1).rst (mem_omega_subset hn), h3, rfl⟩
  · obtain ⟨⟨h1, h2⟩, σ, n, hσ, hn, rfl, rfl⟩ := opair_mem_thT.1 h
    refine opair_mem_thT.2 ⟨⟨rst_mem_FinSeq_of_mem_omega h1 hk, rst_mem_FinSeq_of_mem_omega h2 hk⟩, ?_⟩
    rcases omega_total hk hn with h3 | h3
    · exact ⟨σ, k, hσ, hk, rst_rst h3, rst_thS h3⟩
    · refine ⟨σ, n, hσ, hn, ?_, ?_⟩
      · exact rst_of_dom_subset ((mem_Rl.1 (mem_stA.1 hσ).1).rst (mem_omega_subset hn)) h3
      · exact rst_of_dom_subset (isFn_lam (F := fun m => app (app Θ m) σ) n) h3

/-- The tree of the scale projects to `A*`, by the limit property of the scale. -/
theorem GmHyp.proj_thT (H : GmHyp A φ Θ l S κ) : proj (thT A Θ l) l = stA A := by
  refine SetModel.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hx, f, hf, h1⟩ := mem_proj.1 h
    obtain ⟨s, hs, h2⟩ := H.dc.ccRl.exists_seq (P := fun n y => y ∈ stA A ∧ rst y n = rst x n ∧
        rst f n = thS Θ n y) fun n hn => by
      obtain ⟨-, σ, m, hσ, hm, h2, h3⟩ := opair_mem_thT.1 (h1 n hn)
      have h4 := congrArg dom h2
      rw [dom_rst_branch hx hn, dom_rst_branch (mem_Rl.1 (mem_stA.1 hσ).1) hm] at h4
      subst h4
      exact ⟨σ, (mem_stA.1 hσ).1, hσ, h2.symm, h3⟩
    have hlt : ∀ {k i : V}, k ∈ (omega : V) → i ∈ (omega : V) → succ k ⊆ i → k ∈ i :=
      fun _ _ h => h _ (mem_succ.2 (.inr rfl))
    refine H.norm.lim s x (hs.isFn.isFunc fun k hk => (h2 k hk).1) (mem_Rl.2 hx)
      (fun k hk => ⟨succ k, succ_mem_omega hk, fun i hi hki => ?_⟩)
      fun m hm => ⟨succ m, succ_mem_omega hm, fun i hi hmi => ?_⟩
    · rw [← (mem_Rl.1 (hs.app_mem hi)).app_rst (mem_omega_subset hi) (hlt hk hi hki), (h2 i hi).2.1,
        hx.app_rst (mem_omega_subset hi) (hlt hk hi hki)]
    · have h3 : ∀ i, i ∈ (omega : V) → succ m ⊆ i → app (app Θ m) (app s i) = app f m :=
          fun i hi hmi => by
        rw [← app_thS (hlt hm hi hmi), ← (h2 i hi).2.2, hf.app_rst (mem_omega_subset hi) (hlt hm hi hmi)]
      rw [h3 i hi hmi, h3 _ (succ_mem_omega hm) (Subset.refl _)]
  · have hx := mem_Rl.1 (mem_stA.1 h).1
    have hf : IsFunc (thS Θ omega x) omega l :=
      (isFn_lam (F := fun m => app (app Θ m) x) _).isFunc fun m hm => by
        rw [app_lam hm]; exact H.mem m x hm h
    refine mem_proj.2 ⟨hx, _, hf, fun n hn => opair_mem_thT.2 ⟨⟨hx.rst_mem_FinSeq hn,
      hf.rst_mem_FinSeq hn⟩, x, n, h, hn, rfl, rst_thS (mem_omega_subset hn)⟩⟩

theorem GmHyp.isDim_gmM (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) :
    IsDim l (gmM A Θ l S κ ρ) (dom ρ) :=
  ⟨dom_mem_omega hρ, gmM_up (H.sect_mem_gmM hρ) isTr_thT.sect_subset_pw pw_subset⟩

/-- The measures of the game form a homogeneity system. They are countably additive, as all
ultrafilters are under `AD`. -/
theorem GmHyp.isHomog_gmS (H : GmHyp A φ Θ l S κ) : IsHomog omega omega l (gmS A Θ l S κ) := by
  have h1 : ∀ ρ, ρ ∈ FinSeq (omega : V) → IsMeas₁ (FinSeq l) (app (gmS A Θ l S κ) ρ) := fun ρ hρ => by
    rw [app_gmS hρ]
    have hU := H.isUltOn_gmM hρ
    refine ⟨hU, fun G hG hGc => ?_⟩
    obtain ⟨f, -, h2, h3⟩ := exists_enum_omega (FinSeq l) hGc
    refine ae_mono hU (H.ad.ult_countable hU fun k hk => (h2 k hk).elim (hG _) fun h4 =>
      h4 ▸ hU.top_mem) fun u _ hu B hB => ?_
    obtain ⟨k, hk, rfl⟩ := h3 B hB
    exact hu k hk
  refine ⟨(isFn_lam _).isFunc fun ρ hρ => mem_meas₁.2 (h1 ρ hρ), fun ρ hρ =>
    meas₁_subset_meas (Subset.refl _) _ (mem_meas₁.2 (h1 ρ hρ)), fun ρ hρ => ?_, fun s t hs ht hst => ?_⟩
  · rw [app_gmS hρ]; exact H.isDim_gmM hρ
  · obtain ⟨h3, h4⟩ := (FinSeq_subset_iff hs ht).1 hst
    have h5 := mem_succ_of_subset (dom_mem_omega hs) (dom_mem_omega ht) h3
    rw [app_gmS hs, app_gmS ht]
    refine projects_of (H.isUltOn_gmM ht) (H.isUltOn_gmM hs) (H.isDim_gmM ht) (H.isDim_gmM hs) h3
      fun X hX => H.gmM_coh ht h5 (h4 ▸ hX)

/-- **The tree of the Moschovakis scale is homogeneous.** -/
theorem GmHyp.isHomogFor (H : GmHyp A φ Θ l S κ) :
    IsHomogFor omega omega l (thT A Θ l) (gmS A Θ l S κ) := by
  have hl : ∀ s, s ∈ FinSeq (omega : V) → sect l (thT A Θ l) s ∈ app (gmS A Θ l S κ) s := fun s hs => by
    rw [app_gmS hs]; exact H.sect_mem_gmM hs
  refine ⟨isTr_thT, H.isHomog_gmS, SetModel.ext fun x => ⟨fun h => ?_, fun h => ?_⟩, hl⟩
  · have hσ : x ∈ stA A := by rw [← H.proj_thT]; exact h
    have hx := mem_Rl.1 (mem_stA.1 hσ).1
    refine mem_homS.2 ⟨hx, fun B hB => ?_⟩
    have hB' : ∀ n, n ∈ (omega : V) → app B n ∈ gmM A Θ l S κ (rst x n) := fun n hn => by
      have h1 := hB n hn
      rwa [app_twr hn, app_gmS (hx.rst_mem_FinSeq hn)] at h1
    let X := lam omega fun n => sep (FinSeq l) fun u => ∀ m, m ∈ succ n → rst u m ∈ app B m
    have hX : ∀ n u, n ∈ (omega : V) → (u ∈ app X n ↔ u ∈ FinSeq l ∧
        ∀ m, m ∈ succ n → rst u m ∈ app B m) := fun n u hn => by
      simp only [X]; rw [app_lam hn, mem_sep]
    have hX1 : ∀ n, n ∈ (omega : V) → app X n ∈ gmM A Θ l S κ (rst x n) := fun n hn => by
      have hρ := hx.rst_mem_FinSeq hn
      have hm := H.isHomog_gmS.app_mem hρ
      rw [app_gmS hρ] at hm
      simp only [X]; rw [app_lam hn]
      refine hm.ae_ball (J := succ n)
        (P := fun m u => rst u m ∈ app B m) ?_ fun m hm => H.gmM_coh hρ ?_ ?_
      · exact leC_of_subset (mem_omega_subset (succ_mem_omega hn))
      · rwa [dom_rst_branch hx hn]
      · rw [rst_rst (subset_of_mem_succ_nat hn hm)]
        exact hB' m (mem_omega_of_mem (succ_mem_omega hn) hm)
    have hX2 : ∀ n m u, n ∈ (omega : V) → m ∈ n → u ∈ app X n → rst u m ∈ app X m :=
        fun n m u hn hm hu => by
      have hm' := mem_omega_of_mem hn hm
      obtain ⟨h1, h2⟩ := (hX n u hn).1 hu
      refine (hX m _ hm').2 ⟨rst_mem_FinSeq_of_mem_omega h1 hm', fun j hj => ?_⟩
      have h3 := subset_of_mem_succ_nat hm' hj
      rw [rst_rst h3]
      exact h2 j (mem_succ.2 (.inl (nat_mem_of_subset_of_mem
        (mem_omega_of_mem (succ_mem_omega hm') hj) hn h3 hm)))
    obtain ⟨f, hf, h1⟩ := H.exists_thread hσ hX1 hX2
    refine ⟨f, hf.isFn, fun n hn => ?_⟩
    have h2 := ((hX n _ hn).1 (h1 n hn)).2 n (mem_succ.2 (.inr rfl))
    rwa [rst_rst (Subset.refl _)] at h2
  · obtain ⟨hx, h⟩ := mem_homS.1 h
    obtain ⟨f, hf, h1⟩ := h (lam omega fun n => sect l (thT A Θ l) (rst x n)) fun n hn => by
      rw [app_lam hn, app_twr hn]; exact hl _ (hx.rst_mem_FinSeq hn)
    have h2 : ∀ n, n ∈ (omega : V) → rst f n ∈ sect l (thT A Θ l) (rst x n) := fun n hn => by
      have h3 := h1 n hn; rwa [app_lam hn] at h3
    exact mem_projM_iff_sect.2 ⟨hx, f, isFunc_of_rst hf fun n hn => (mem_sect.1 (h2 n hn)).1, h2⟩

/-! ### Preimages under Lipschitz functions -/

/-- A finite sequence of numbers is an initial segment of a real. -/
theorem exists_real_rst (hs : s ∈ FinSeq (omega : V)) : ∃ x, x ∈ Rl V ∧ s = rst x (dom s) := by
  obtain ⟨x, hx, h⟩ := exists_branch_extending hs (mem_Rl.1 (cstR_mem empty_mem_omega))
  exact ⟨x, mem_Rl.2 hx, h.symm⟩

/-- A Lipschitz function acts on the finite sequences: `G(x ↾ n) = g(x) ↾ n`. The action preserves
the length and commutes with restrictions. -/
theorem exists_act_FinSeq (hg : IsLip g) : ∃ G : V, (∀ s, s ∈ FinSeq (omega : V) →
      app G s ∈ FinSeq (omega : V) ∧ dom (app G s) = dom s ∧
        ∀ i, i ∈ succ (dom s) → app G (rst s i) = rst (app G s) i) ∧
    ∀ x n, x ∈ Rl V → n ∈ (omega : V) → app G (rst x n) = rst (app g x) n := by
  obtain ⟨G, -, h⟩ := exists_fn_of_unique
    (R := fun s v => ∃ x, x ∈ Rl V ∧ s = rst x (dom s) ∧ v = rst (app g x) (dom s)) (FinSeq (omega : V))
    (fun s hs => by
      obtain ⟨x, hx, h⟩ := exists_real_rst hs
      exact ⟨_, x, hx, h, rfl⟩)
    (fun s hs v w ⟨x, hx, h1, h2⟩ ⟨y, hy, h3, h4⟩ => by
      rw [h2, h4]; exact hg.2 x y _ hx hy (dom_mem_omega hs) (h1.symm.trans h3))
  have h' : ∀ x n, x ∈ Rl V → n ∈ (omega : V) → app G (rst x n) = rst (app g x) n := fun x n hx hn => by
    obtain ⟨y, hy, h1, h2⟩ := h _ ((mem_Rl.1 hx).rst_mem_FinSeq hn)
    rw [dom_rst_branch (mem_Rl.1 hx) hn] at h1 h2
    rw [h2]; exact hg.2 y x n hy hx hn h1.symm
  refine ⟨G, fun s hs => ?_, h'⟩
  obtain ⟨x, hx, h1⟩ := exists_real_rst hs
  have hd := dom_mem_omega hs
  have h2 := rst_branch_mem_pw (mem_Rl.1 (hg.1.app_mem hx)) hd
  rw [← h' x _ hx hd, ← h1] at h2
  refine ⟨(mem_pw.1 h2).1, (mem_pw.1 h2).2, fun i hi => ?_⟩
  have h3 := subset_of_mem_succ_nat hd hi
  rw [h1, rst_rst h3, h' x i hx (mem_omega_of_mem (succ_mem_omega hd) hi), h' x _ hx hd, rst_rst h3]

/-- The preimage of the projection of a homogeneous tree under a Lipschitz function is the
projection of a homogeneous tree: the measure at `s` is the measure at the image of `s`. -/
theorem IsHomogFor.exists_pre (hμ : IsHomogFor omega omega κ T μ) (hg : IsLip g) :
    ∃ T' μ', IsHomogFor omega omega κ T' μ' ∧ proj T' κ = pre (Rl V) g (proj T κ) := by
  obtain ⟨G, hG, hGx⟩ := exists_act_FinSeq hg
  let T' := sep (prod (FinSeq omega) (FinSeq κ)) fun z => opair (app G (pfst z)) (psnd z) ∈ T
  let μ' := lam (FinSeq (omega : V)) fun s => app μ (app G s)
  have hμ' : ∀ s, s ∈ FinSeq (omega : V) → app μ' s = app μ (app G s) := fun s hs => app_lam hs
  have hT' : ∀ s t, opair s t ∈ T' ↔ s ∈ FinSeq (omega : V) ∧ opair (app G s) t ∈ T := fun s t => by
    simp only [T']
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hμ.tree.of_mem h.2).2.1⟩, h.2⟩⟩
  have hsec : ∀ s, s ∈ FinSeq (omega : V) → sect κ T' s = sect κ T (app G s) := fun s hs =>
    SetModel.ext fun t => by rw [mem_sect, mem_sect, hT', and_iff_right hs]
  have h1 : projM T' omega κ = pre (Rl V) g (projM T omega κ) := SetModel.ext fun x => by
    rw [mem_pre, mem_projM_iff_sect, mem_projM_iff_sect, ← mem_Rl, ← mem_Rl]
    refine and_congr_right fun hx => ?_
    rw [and_iff_right (hg.1.app_mem hx)]
    refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun n => imp_congr_right fun hn => ?_
    rw [hsec _ ((mem_Rl.1 hx).rst_mem_FinSeq hn), hGx x n hx hn]
  refine ⟨T', μ', ⟨⟨fun z hz => ?_, fun s t k h hk => ?_⟩, ⟨(isFn_lam _).isFunc fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s t hs ht hst => ?_⟩, ?_, fun s hs => ?_⟩, h1⟩
  · obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨hs, h⟩ := (hT' s t).1 hz
    obtain ⟨-, h3, h4⟩ := hμ.tree.of_mem h
    rw [(hG s hs).2.1] at h4
    exact ⟨dom s, dom_mem_omega hs, s, t, isFunc_of_mem_FinSeq hs, h4 ▸ isFunc_of_mem_FinSeq h3, rfl⟩
  · obtain ⟨hs, h'⟩ := (hT' s t).1 h
    rcases omega_total hk (dom_mem_omega hs) with h2 | h2
    · refine (hT' _ _).2 ⟨rst_mem_FinSeq_of_mem_omega hs hk, ?_⟩
      rw [(hG s hs).2.2 k (mem_succ_of_subset hk (dom_mem_omega hs) h2)]
      exact hμ.tree.rst_mem h' hk
    · obtain ⟨-, h3, h4⟩ := hμ.tree.of_mem h'
      rwa [rst_of_dom_subset (isFunc_of_mem_FinSeq hs) h2, rst_of_dom_subset (isFunc_of_mem_FinSeq h3)
        (by rwa [h4, (hG s hs).2.1])]
  · rw [app_lam hs]; exact hμ.sys.func.app_mem (hG s hs).1
  · rw [hμ' s hs]; exact hμ.sys.compl _ (hG s hs).1
  · rw [hμ' s hs, ← (hG s hs).2.1]; exact hμ.sys.dim _ (hG s hs).1
  · obtain ⟨h3, h4⟩ := (FinSeq_subset_iff hs ht).1 hst
    rw [hμ' s hs, hμ' t ht]
    refine hμ.sys.proj _ _ (hG s hs).1 (hG t ht).1 ?_
    rw [h4, (hG t ht).2.2 _ (mem_succ_of_subset (dom_mem_omega hs) (dom_mem_omega ht) h3)]
    exact rst_subset
  · refine h1.trans (SetModel.ext fun x => ?_)
    rw [mem_pre, hμ.proj_eq, mem_homS, mem_homS, ← mem_Rl, ← mem_Rl]
    refine and_congr_right fun hx => ?_
    rw [and_iff_right (hg.1.app_mem hx)]
    have h3 : twr μ' x = twr μ (app g x) := (isFn_twr _ _).ext (isFn_twr _ _) fun n hn => by
      rw [app_twr hn, app_twr hn, hμ' _ ((mem_Rl.1 hx).rst_mem_FinSeq hn), hGx x n hx hn]
    rw [h3]
  · rw [hsec s hs, hμ' s hs]; exact hμ.large _ (hG s hs).1

/-! ### The reduction -/

/-- The reals `x` such that `evn x ∈ A` or `odd x` is not constantly `0`. -/
noncomputable def dnS (A : V) : V := sep (Rl V) fun x => evn x ∈ A ∨ odd x ≠ cstR ∅

@[defn] protected theorem DT.dnS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dnS (f c) := by
  unfold DerivedModel.dnS; prove_def

theorem mem_dnS : x ∈ dnS A ↔ x ∈ Rl V ∧ (evn x ∈ A ∨ odd x ≠ cstR ∅) := mem_sep

theorem scs_dnS (hA : SCS A) : SCS (dnS A) := by
  have h0 := cstR_mem (empty_mem_omega (V := V))
  have hO : IsOpenR (sep (Rl V) fun x => x ≠ cstR ∅) := isOpenR_sep fun v hv h => by
    obtain ⟨k, hk, h1⟩ : ∃ k, k ∈ (omega : V) ∧ app v k ≠ app (cstR ∅) k := by
      by_contra h1
      exact h (Rl_ext hv h0 fun k hk => by_contra fun h2 => h1 ⟨k, hk, h2⟩)
    refine ⟨succ k, succ_mem_omega hk, fun w hw h2 h3 => h1 ?_⟩
    rw [← h3, (rst_real_iff hw hv (succ_mem_omega hk)).1 h2 k (mem_succ.2 (.inr rfl))]
  convert (hA.pre isCts_evn).union (hO.scs.pre isCts_odd) using 1
  refine SetModel.ext fun x => ?_
  rw [mem_dnS, mem_union, mem_pre, mem_pre, mem_sep, ← and_or_left]
  refine and_congr_right fun hx => ?_
  rw [app_lam hx, app_lam hx, and_iff_right (odd_mem hx)]

theorem exists_mem_stA_dnS (A : V) : ∀ z k, z ∈ Rl V → k ∈ (omega : V) →
    ∃ σ, σ ∈ stA (dnS A) ∧ rst σ k = rst z k := by
  intro z k hz hk
  classical
  let σ : V := lam omega fun i => if i ∈ k then app z i else succ ∅
  have h1 : ∀ i, i ∈ (omega : V) → app σ i = if i ∈ k then app z i else succ ∅ := fun i hi => app_lam hi
  have hσ : σ ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]
    split_ifs
    · exact (mem_Rl.1 hz).app_mem hi
    · exact succ_mem_omega empty_mem_omega)
  refine ⟨σ, mem_stA.2 ⟨hσ, fun x hx => mem_dnS.2 ⟨lpa_mem hσ hx, .inr fun h => ?_⟩⟩, ?_⟩
  · have hj := succ_mem_omega (dbl_mem hk)
    have h2 : app (odd (lpa σ x)) k = app (cstR ∅) k := by rw [h]
    rw [app_cstR hk, app_odd hk, app_lpa _ _ hj, h1 _ (encn_mem hx (succ_mem_omega hj)), ite_eq_right] at h2
    · exact succ_ne_empty _ h2
    · intro h3
      have h4 : k ⊆ encn x (succ (succ (dbl k))) :=
        Subset.trans (subset_dbl hk) (Subset.trans (subset_succ _)
          (Subset.trans (subset_succ _) (subset_encn hx (succ_mem_omega hj))))
      exact mem_irrefl _ (h4 _ h3)
  · refine (rst_real_iff hσ hz hk).2 fun i hi => ?_
    rw [h1 i (mem_omega_of_mem hk hi), ite_eq_left hi]

/-- The set `A` reduces to `(dnS A)*`: a real `y` is sent to the code of the constant function with
the value `⟨y, 0⟩`. -/
theorem exists_isLip_stA_dnS (hA : A ⊆ Rl V) : ∃ g, IsLip g ∧ pre (Rl V) g (stA (dnS A)) = A := by
  have h0 := cstR_mem (empty_mem_omega (V := V))
  -- the length of the coded sequence, diminished by one
  obtain ⟨D, hD, h1⟩ := exists_fn_of_unique (R := fun m i =>
      (∃ x, x ∈ Rl V ∧ i ∈ (omega : V) ∧ m = encn x (succ i)) ∨
      (¬ ∃ x j, x ∈ Rl V ∧ j ∈ (omega : V) ∧ m = encn x (succ j)) ∧ i = ∅) (omega : V)
    (fun m _ => by
      by_cases h : ∃ x j, x ∈ Rl V ∧ j ∈ (omega : V) ∧ m = encn x (succ j)
      · obtain ⟨x, j, h⟩ := h; exact ⟨j, .inl ⟨x, h⟩⟩
      · exact ⟨∅, .inr ⟨h, rfl⟩⟩)
    (fun m _ i j h h' => by
      rcases h with ⟨x, hx, hi, h⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨y, hy, hj, h'⟩ | ⟨h', rfl⟩
      · exact succ_inj (encn_inj hx hy (succ_mem_omega hi) (succ_mem_omega hj) (h.symm.trans h')).1
      · exact (h' ⟨x, i, hx, hi, h⟩).elim
      · exact (h ⟨y, j, hy, hj, h'⟩).elim
      · rfl)
  have hDm : ∀ m, m ∈ (omega : V) → app D m ∈ (omega : V) ∧ app D m ⊆ m := fun m hm => by
    rcases h1 m hm with ⟨x, hx, hi, h⟩ | ⟨-, h⟩
    · have h2 := subset_encn hx (succ_mem_omega hi)
      rw [← h] at h2
      exact ⟨hi, Subset.trans (subset_succ _) h2⟩
    · rw [h]; exact ⟨empty_mem_omega, fun z hz => (notMem_empty z hz).elim⟩
  have hDe : ∀ x i, x ∈ Rl V → i ∈ (omega : V) → app D (encn x (succ i)) = i := fun x i hx hi => by
    rcases h1 _ (encn_mem hx (succ_mem_omega hi)) with ⟨y, hy, hj, h⟩ | ⟨h, -⟩
    · exact (succ_inj (encn_inj hx hy (succ_mem_omega hi) (succ_mem_omega hj) h).1).symm
    · exact (h ⟨x, i, hx, hi, rfl⟩).elim
  let g := lam (Rl V) fun y => lam (omega : V) fun m => app (jn y (cstR ∅)) (app D m)
  have hg : ∀ y m, y ∈ Rl V → m ∈ (omega : V) → app (app g y) m = app (jn y (cstR ∅)) (app D m) :=
    fun y m hy hm => by simp only [g]; rw [app_lam hy, app_lam hm]
  have hgf : IsFunc g (Rl V) (Rl V) := (isFn_lam _).isFunc fun y hy => by
    rw [app_lam hy]
    exact mem_Rl.2 ((isFn_lam _).isFunc fun m hm => by
      rw [app_lam hm]; exact (mem_Rl.1 (jn_mem hy h0)).app_mem (hDm m hm).1)
  have hgl : IsLip g := isLip_of_digits hgf fun x y k hx hy hk h => by
    rw [hg x k hx hk, hg y k hy hk]
    obtain ⟨h2, h3⟩ := hDm k hk
    obtain ⟨j, hj, h4 | h4⟩ := dbl_cases h2
    · rw [h4, app_jn_dbl hx h0 hj, app_jn_dbl hy h0 hj]
      refine (rst_real_iff hx hy (succ_mem_omega hk)).1 h j (mem_succ_of_subset hj hk ?_)
      exact Subset.trans (subset_dbl hj) (h4 ▸ h3)
    · rw [h4, app_jn_succ_dbl hx h0 hj, app_jn_succ_dbl hy h0 hj]
  have h2 : ∀ y x, y ∈ Rl V → x ∈ Rl V → lpa (app g y) x = jn y (cstR ∅) := fun y x hy hx =>
    Rl_ext (lpa_mem (hgf.app_mem hy) hx) (jn_mem hy h0) fun i hi => by
      rw [app_lpa _ _ hi, hg y _ hy (encn_mem hx (succ_mem_omega hi)), hDe x i hx hi]
  refine ⟨g, hgl, SetModel.ext fun y => ?_⟩
  rw [mem_pre, mem_stA]
  have h3 : ∀ y, y ∈ Rl V → (jn y (cstR ∅) ∈ dnS A ↔ y ∈ A) := fun y hy => by
    rw [mem_dnS, evn_jn hy h0, odd_jn hy h0, and_iff_right (jn_mem hy h0)]
    exact or_iff_left fun h => h rfl
  constructor
  · rintro ⟨hy, -, h⟩
    have h4 := h _ h0
    rw [h2 y _ hy h0] at h4
    exact (h3 y hy).1 h4
  · intro hy
    have hy' := hA y hy
    exact ⟨hy', hgf.app_mem hy', fun x hx => by rw [h2 y x hy' hx]; exact (h3 y hy').2 hy⟩

/-- **Theorem 8.5, from right to left** (Martin). Under `AD` and dependent choice for the reals, a
Suslin and co-Suslin set of reals is the projection of a homogeneous tree on `ω × κ` for some
`κ < Θ`. -/
theorem exists_isHomogFor_of_scs (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hA : SCS A) :
    ∃ κ T μ, κ ∈ θ ∧ IsHomogFor omega omega κ T μ ∧ A = proj T κ := by
  obtain ⟨φ, Θ, l, S, κ, hl, H⟩ := exists_gmHyp h hdc hθ (scs_dnS hA) (exists_mem_stA_dnS A)
  obtain ⟨g, hg, h1⟩ := exists_isLip_stA_dnS hA.subset
  obtain ⟨T, μ, hμ, h2⟩ := H.isHomogFor.exists_pre hg
  exact ⟨l, T, μ, hl, hμ, by rw [h2, H.proj_thT, h1]⟩

end DerivedModel
