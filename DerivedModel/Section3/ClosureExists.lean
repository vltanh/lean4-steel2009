module

public import DerivedModel.Section3.ClosureComb
public import DerivedModel.Section2.WeakHomogeneity

/-!
# The projection of a homogeneous tree along a real coordinate

For a `κ`-homogeneous tree `T` on `ω × Z` the tree `exT Z T`, which projects to `∃^ℝ p[T]`, is
`κ`-weakly homogeneous (`isWHTree_exT`). The measures are the images `pshT Z s μ_s` of the measures
of a homogeneity system for `T` under `u ↦ ⟨(s_i, u_i) : i < dom s⟩`. This is used in the proof of
Theorem 3.6 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {κ Z T μ ν s m w x X : V}

/-- The image of the measure `μ` on `Z^{<ω}` under `u ↦ zp s u`. -/
noncomputable def pshT (Z s μ : V) : V := sep (power (FinSeq (prod omega Z))) fun X =>
  sep (FinSeq Z) (fun u => dom u = dom s ∧ zp s u ∈ X) ∈ μ

@[defn] protected theorem DT.pshT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => pshT (f c) (g c) (h c) := by unfold DerivedModel.pshT; prove_def

theorem mem_pshT : X ∈ pshT Z s μ ↔ X ⊆ FinSeq (prod omega Z) ∧
    sep (FinSeq Z) (fun u => dom u = dom s ∧ zp s u ∈ X) ∈ μ := by rw [pshT, mem_sep, mem_power]

theorem zp_mem_pw {u : V} (hs : s ∈ FinSeq (omega : V)) (hu : u ∈ FinSeq Z)
    (h : dom u = dom s) : zp s u ∈ pw (prod omega Z) (dom s) := by
  have h1 := isFunc_zp_prod (isFunc_of_mem_FinSeq hs) (h ▸ isFunc_of_mem_FinSeq hu)
  exact mem_pw.2 ⟨mem_FinSeq.2 ⟨_, dom_mem_omega hs, h1⟩, h1.dom_eq⟩

variable (hs : s ∈ FinSeq (omega : V))
include hs

theorem isUltOn_pshT (hμ : IsUltOn (FinSeq Z) μ) (hd : IsDim Z μ (dom s)) :
    IsUltOn (FinSeq (prod omega Z)) (pshT Z s μ) where
  sub _ h := (mem_pshT.1 h).1
  up _ _ h h1 h2 := mem_pshT.2 ⟨h2, ae_mono hμ (mem_pshT.1 h).2 fun _ _ h3 => ⟨h3.1, h1 _ h3.2⟩⟩
  inter A B h h' := mem_pshT.2 ⟨fun z hz => (mem_pshT.1 h).1 z (mem_inter.1 hz).1,
    ae_mono hμ (ae_and hμ (mem_pshT.1 h).2 (mem_pshT.1 h').2) fun _ _ h1 =>
      ⟨h1.1.1, mem_inter.2 ⟨h1.1.2, h1.2.2⟩⟩⟩
  dich A hA := by
    by_cases h : sep (FinSeq Z) (fun u => dom u = dom s ∧ zp s u ∈ A) ∈ μ
    · exact .inl (mem_pshT.2 ⟨hA, h⟩)
    · refine .inr (mem_pshT.2 ⟨fun z hz => (mem_sdiff.1 hz).1, ?_⟩)
      refine ae_mono hμ (ae_and hμ hd.ae_dom ((ae_not_iff hμ).2 h)) fun u hu h1 =>
        ⟨h1.1, mem_sdiff.2 ⟨(mem_pw.1 (zp_mem_pw hs hu h1.1)).1, fun h2 => h1.2 ⟨h1.1, h2⟩⟩⟩
  ne h := by
    obtain ⟨u, -, -, h1⟩ := ae_exists hμ (mem_pshT.1 h).2
    exact notMem_empty _ h1

theorem pshT_add {F : V} (hμ : IsUltOn (FinSeq Z) μ) (hd : IsDim Z μ (dom s))
    (h : sep (FinSeq Z) (fun u => ∀ A, A ∈ F → dom u = dom s ∧ zp s u ∈ A) ∈ μ) :
    sep (FinSeq (prod omega Z)) (fun u => ∀ A, A ∈ F → u ∈ A) ∈ pshT Z s μ :=
  mem_pshT.2 ⟨fun _ hz => ((mem_sep).1 hz).1, ae_mono hμ (ae_and hμ hd.ae_dom h) fun _ hu h1 =>
    ⟨h1.1, (mem_sep).2 ⟨(mem_pw.1 (zp_mem_pw hs hu h1.1)).1, fun A hA => (h1.2 A hA).2⟩⟩⟩

theorem isMeasOn_pshT (h : IsMeasOn κ (FinSeq Z) μ) (hκ : IsOrd κ) (hd : IsDim Z μ (dom s)) :
    IsMeasOn κ (FinSeq (prod omega Z)) (pshT Z s μ) :=
  ⟨isUltOn_pshT hs h.ult hd, fun F hF h1 => pshT_add hs h.ult hd <|
    h.ae_ball hκ h1 (P := fun A u => dom u = dom s ∧ zp s u ∈ A) fun A hA =>
      (mem_pshT.1 (hF A hA)).2⟩

theorem isMeasOn₁_pshT (h : IsMeasOn₁ (FinSeq Z) μ) (hd : IsDim Z μ (dom s)) :
    IsMeasOn₁ (FinSeq (prod omega Z)) (pshT Z s μ) :=
  ⟨isUltOn_pshT hs h.ult hd, fun F hF h1 => pshT_add hs h.ult hd <|
    h.ae_ball h1 (P := fun A u => dom u = dom s ∧ zp s u ∈ A) fun A hA =>
      (mem_pshT.1 (hF A hA)).2⟩

theorem isDim_pshT (hμ : IsUltOn (FinSeq Z) μ) (hd : IsDim Z μ (dom s)) :
    IsDim (prod omega Z) (pshT Z s μ) (dom s) :=
  ⟨dom_mem_omega hs, mem_pshT.2 ⟨pw_subset, ae_mono hμ hd.ae_dom fun _ hu h =>
    ⟨h, zp_mem_pw hs hu h⟩⟩⟩

theorem projects_pshT (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (hd : IsDim Z μ (dom s)) (hm : m ⊆ dom s) (hm' : m ∈ (omega : V)) (hd' : IsDim Z ν m)
    (h : Projects Z μ ν) : Projects (prod omega Z) (pshT Z s μ) (pshT Z (rst s m) ν) := by
  have hs' := rst_mem_FinSeq_of_mem_omega hs hm'
  have h1 := dom_rst hs hm
  have hd₁ : IsDim Z ν (dom (rst s m)) := by rwa [h1]
  have h2 := isDim_pshT hs' hν hd₁
  rw [h1] at h2
  refine projects_of (isUltOn_pshT hs hμ hd) (isUltOn_pshT hs' hν hd₁) (isDim_pshT hs hμ hd) h2 hm
    fun A hA => mem_pshT.2 ⟨fun _ hz => ((mem_sep).1 hz).1, ?_⟩
  have h3 := (h.ae_iff hμ hν hd' (P := fun u => dom u = dom (rst s m) ∧ zp (rst s m) u ∈ A)).1
    (mem_pshT.1 hA).2
  refine ae_mono hμ (ae_and hμ hd.ae_dom h3) fun u hu h4 => ⟨h4.1, (mem_sep).2
    ⟨(mem_pw.1 (zp_mem_pw hs hu h4.1)).1, ?_⟩⟩
  rw [rst_zp_prod (isFunc_of_mem_FinSeq hs) (h4.1 ▸ isFunc_of_mem_FinSeq hu) hm]
  exact h4.2.2

omit hs in
/-- **The projection of a homogeneous tree along a real coordinate is weakly homogeneous.** -/
theorem isWHTree_exT (hκ : IsOrd κ) (h : IsHomogFor κ omega Z T μ) :
    IsWHTree κ omega (prod omega Z) (exT Z T) := by
  have hμ : ∀ {s}, s ∈ FinSeq (omega : V) → IsMeasOn₁ (FinSeq Z) (app μ s) :=
    fun hs => h.sys.app_mem hs
  have hμ' : ∀ {s}, s ∈ FinSeq (omega : V) → IsMeasOn κ (FinSeq Z) (app μ s) :=
    fun hs => mem_meas.1 (h.sys.compl _ hs)
  refine (isWHTree_omega_iff (isTr_exT h.tree)).2
    ⟨repl (FinSeq omega) fun s => pshT Z s (app μ s), fun ν hν => ?_, fun ν hν => ?_, ?_,
      fun x hx => ⟨fun h1 => ?_, ?_⟩⟩
  · obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hν
    exact mem_meas.2 (isMeasOn_pshT hs (hμ' hs) hκ (h.sys.dim s hs))
  · obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hν
    exact mem_meas₁.2 (isMeasOn₁_pshT hs (hμ hs) (h.sys.dim s hs))
  · exact (leC_of_surj (x := FinSeq (omega : V)) (F := fun s => pshT Z s (app μ s)) fun ν hν => by
      obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hν
      exact ⟨s, hs, rfl⟩).trans FinSeq_omega_leC
  · obtain ⟨w, hw, rfl⟩ := mem_projM_exT.1 h1
    obtain ⟨hwf, -⟩ := mem_projM.1 hw
    rw [h.proj_eq, mem_homS] at hw
    have hs : ∀ {n}, n ∈ (omega : V) → rst w n ∈ FinSeq (omega : V) := fun hn =>
      hwf.rst_mem_FinSeq hn
    have hdom : ∀ {n}, n ∈ (omega : V) → dom (rst w n) = n := fun hn => dom_rst_branch hwf hn
    have hdim : ∀ {n}, n ∈ (omega : V) → IsDim Z (app μ (rst w n)) n := fun {n} hn => by
      have := h.sys.dim _ (hs hn); rwa [hdom hn] at this
    have happ : ∀ {n}, n ∈ (omega : V) →
        app (lam (omega : V) fun n => pshT Z (rst w n) (app μ (rst w n))) n =
          pshT Z (rst w n) (app μ (rst w n)) := fun hn => app_lam hn
    refine ⟨lam omega fun n => pshT Z (rst w n) (app μ (rst w n)),
      (isFn_lam _).isFunc fun n hn => ?_, ⟨fun _ h => h, fun n hn => ?_⟩, fun A hA => ?_,
      fun n hn => ?_⟩
    · rw [happ hn]; exact (mem_repl).2 ⟨_, hs hn, rfl⟩
    · rw [happ hn]
      have hd := h.sys.dim _ (hs hn)
      refine ⟨isMeasOn₁_pshT (hs hn) (hμ (hs hn)) hd, ?_, fun m hm hm' => ?_⟩
      · have := isDim_pshT (hs hn) (hμ (hs hn)).ult hd
        rwa [hdom hn] at this
      · rw [happ hm']
        have h2 := projects_pshT (hs hn) (hμ (hs hn)).ult (hμ (hs hm')).ult hd
          (by rwa [hdom hn]) hm' (hdim hm') ((h.sys.isMeasTower hwf).projects hn hm hm' |>
            fun h3 => by
            rwa [app_twr hn, app_twr hm'] at h3)
        rwa [rst_rst hm] at h2
    · obtain ⟨f, hf, h2⟩ := ((h.sys.isMeasTower hwf).ctblComplete_iff.1 hw.2)
        (lam omega fun n => sep (FinSeq Z) fun u =>
          dom u = dom (rst w n) ∧ zp (rst w n) u ∈ app A n)
        fun n hn => by
          rw [app_lam hn, app_twr hn]
          have := hA n hn
          rw [happ hn] at this
          exact (mem_pshT.1 this).2
      refine ⟨zp w f, (isFunc_zp_prod hwf hf).isFn, fun n hn => ?_⟩
      have h3 := h2 n hn
      rw [app_lam hn, mem_sep] at h3
      rw [rst_zp_prod hwf hf (mem_omega_subset hn)]
      exact h3.2.2
    · rw [happ hn]
      refine mem_pshT.2 ⟨sect_subset, ae_mono (hμ (hs hn)).ult (ae_and (hμ (hs hn)).ult
        (hdim hn).ae_dom (ae_of_mem (hμ (hs hn)).ult (h.large _ (hs hn)) fun u hu =>
          (mem_sect.1 hu).2)) fun u hu h2 => ?_⟩
      have h4 : dom u = dom (rst w n) := by rw [h2.1, hdom hn]
      have h5 := zp_mem_pw (hs hn) hu h4
      have h6 := hwf.rst (mem_omega_subset hn)
      have h7 : IsFunc u n Z := h2.1 ▸ isFunc_of_mem_FinSeq hu
      have h8 := isFunc_evn hwf
      refine ⟨h4, mem_sect.2 ⟨(mem_pw.1 h5).1, opair_mem_exT.2 ⟨⟨h8.rst_mem_FinSeq hn,
        (mem_pw.1 h5).1⟩, ?_, ?_, fun i hi hi' => ?_⟩⟩⟩
      · rw [(mem_pw.1 h5).2, hdom hn, dom_rst_branch h8 hn]
      · rw [fsq_zp h6 h7, snq_zp h6 h7]; exact h2.2
      · rw [dom_rst_branch h8 hn] at hi hi'
        have h9 := mem_omega_subset hn
        rw [fsq_zp h6 h7, h8.app_rst h9 hi, hwf.app_rst h9 hi', evn, app_lam (h9 i hi)]
  · rintro ⟨t, -, h1, h2, h3⟩
    have hx' := mem_Rl.1 hx
    obtain ⟨f, hf, h4⟩ := h1.ctblComplete_iff.1 h2
      (lam omega fun n => sect (prod omega Z) (exT Z T) (rst x n)) fun n hn => by
        rw [app_lam hn]; exact h3 n hn
    refine mem_projM.2 ⟨hx', f, hf, fun n hn => ?_⟩
    have h5 := h4 n hn
    rw [app_lam hn] at h5
    exact (mem_sect.1 h5).2

end DerivedModel
