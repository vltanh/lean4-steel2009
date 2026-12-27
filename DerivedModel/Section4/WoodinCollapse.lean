module

public import DerivedModel.Section4.StrongCol
public import DerivedModel.Section4.WoodinReflecting
public import DerivedModel.Section4.WoodinSubmodel

/-!
# Averages of measures and weak homogeneity after a collapse

The auxiliary facts for Theorem 4.4 of J. R. Steel, *The derived model theorem*: below a Woodin
cardinal `δ` every tree on `ω × Z` is `α`-weakly homogeneous for all `α < δ` after the collapse of
one cardinal less than `δ`.

* `avgS κ Z E μ`: the average, with respect to a measure `μ` on `κ^{<ω}`, of the measures `E_u` on
  `Z^{<ω}`, for `u ∈ κ^{<ω}`. It has the additivity of the measures `E_u` (`IsMeasOn.avgS`), it
  respects dimensions and projections (`pw_mem_avgS`, `rst_mem_avgS`), averages along a countably
  complete tower are countably complete (`exists_of_avgS`), and it concentrates on the sections of
  the tree (`sect_mem_avgS`).
* `AvgIn`: these properties as a bounded formula, `D0.avgIn`, `avgIn_of`.
* `strongEmb_split`: an embedding that is strong for `T ∪ S` is strong for `T` and for `S`.
* `exists_sigSys_avgS`: the measures `ν(μ)` in the proof of Theorem 4.4. For an embedding `j` with
  critical point `κ` the measure `ν(μ)` is the average, with respect to `j(μ)`, of a system of
  measures in the target of `j`, and the measures `ν(Σ_{l,j}(u))` satisfy `SigSys`.
* `mem_avgS_sig`: for the system `Σ_{κ,k}` of an embedding `k` the average is the measure `ν(μ)` as
  it is printed, `X ∈ ν(μ)` if and only if `k(X) ∩ κ^{<ω} ∈ μ`.
* `exists_avgS_systems`: the systems for a tree `T` on `ω × δ`, from the set `S` of the
  `T`-reflecting cardinals. Their measures are `ξ`-additive, for arbitrarily large `ξ < δ`, and they
  belong to sets of one bounded size.
* `SigSys.isWHTree_chk`: a system with the properties `SigSys` gives weak homogeneity in the small
  generic extensions in which the set of its measures is countable.
* `SmallT.exists_bound`: a uniform bound for the branches in a small extension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Averages of measures -/

section Average

variable {V : Type u} [L.Structure V] [IsZFC V] {κ ξ Z T T' E μ ν m n s t X M : V}

/-- The average of the measures `E_u`, for `u ∈ κ^{<ω}`, with respect to the measure `μ` on
`κ^{<ω}`: a set `X ⊆ Z^{<ω}` has measure one if `E_u(X) = 1` for `μ`-almost all `u`. -/
noncomputable def avgS (κ Z E μ : V) : V :=
  sep (power (FinSeq Z)) fun X => sep (FinSeq κ) (fun u => X ∈ app E u) ∈ μ

@[defn] protected theorem DT.avgS {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => avgS (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.avgS; prove_def

theorem mem_avgS : X ∈ avgS κ Z E μ ↔
    X ⊆ FinSeq Z ∧ sep (FinSeq κ) (fun u => X ∈ app E u) ∈ μ := by
  rw [avgS, mem_sep, mem_power]

theorem IsMeasOn.avgS (hκ : IsOrd κ) (hξκ : ξ ⊆ κ)
    (hE : ∀ u, u ∈ FinSeq κ → IsMeasOn ξ (FinSeq Z) (app E u)) (hμ : IsMeasOn κ (FinSeq κ) μ) :
    IsMeasOn ξ (FinSeq Z) (avgS κ Z E μ) := by
  have hu := hμ.ult
  refine ⟨⟨fun X hX => (mem_avgS.1 hX).1, fun X Y hX hXY hY => ?_, fun X Y hX hY => ?_,
    fun X hX => ?_, fun h => ?_⟩, fun F hF hFξ => ?_⟩
  · exact mem_avgS.2 ⟨hY, ae_mono hu (mem_avgS.1 hX).2 fun u hu h => (hE u hu).ult.up _ _ h hXY hY⟩
  · refine mem_avgS.2 ⟨fun z hz => (mem_avgS.1 hX).1 z (mem_inter.1 hz).1, ?_⟩
    exact ae_mono hu (ae_and hu (mem_avgS.1 hX).2 (mem_avgS.1 hY).2) fun u hu h =>
      (hE u hu).ult.inter _ _ h.1 h.2
  · by_cases h : sep (FinSeq κ) (fun u => X ∈ app E u) ∈ μ
    · exact .inl (mem_avgS.2 ⟨hX, h⟩)
    · refine .inr (mem_avgS.2 ⟨fun z hz => (mem_sdiff.1 hz).1, ?_⟩)
      exact ae_mono hu ((ae_not_iff hu).2 h) fun u hu h => ((hE u hu).ult.dich X hX).resolve_left h
  · obtain ⟨u, hu', h1⟩ := ae_exists hu (mem_avgS.1 h).2
    exact (hE u hu').ult.ne h1
  · refine mem_avgS.2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩
    have hFκ : SizeLt F κ := let ⟨α, hα, h⟩ := hFξ; ⟨α, hξκ α hα, h⟩
    refine ae_mono hu (hμ.ae_ball (P := fun X u => X ∈ app E u) hκ hFκ fun X hX =>
      (mem_avgS.1 (hF X hX)).2) fun u hu' h => (hE u hu').add F h hFξ

/-- The average concentrates on `Z^n` if `μ` concentrates on `κ^n`. -/
theorem pw_mem_avgS (hE : IsHomog ξ κ Z E) (hμ : IsUltOn (FinSeq κ) μ) (hn : pw κ n ∈ μ) :
    pw Z n ∈ avgS κ Z E μ :=
  mem_avgS.2 ⟨pw_subset, ae_of_mem hμ hn fun u hu => by
    obtain ⟨h1, h2⟩ := mem_pw.1 hu
    have := (hE.dim u h1).2; rwa [h2] at this⟩

/-- Averages respect projections. -/
theorem rst_mem_avgS (hE : IsHomog ξ κ Z E) (hμ : IsUltOn (FinSeq κ) μ)
    (h : ∀ a, a ∈ ν → ∃ b, b ∈ μ ∧ ∀ u, u ∈ b → ∃ v, v ∈ a ∧ IsFn v m ∧ v ⊆ u)
    (hX : X ∈ avgS κ Z E ν) :
    sep (FinSeq Z) (fun w => rst w m ∈ X ∧ IsFn (rst w m) m) ∈ avgS κ Z E μ := by
  obtain ⟨h1, h2⟩ := mem_avgS.1 hX
  obtain ⟨b, hb, h3⟩ := h _ h2
  refine mem_avgS.2 ⟨fun z hz => ((mem_sep).1 hz).1, ae_of_mem hμ hb fun u hu => ?_⟩
  obtain ⟨v, hv, hvm, hvu⟩ := h3 u hu
  obtain ⟨hv, hXv⟩ := (mem_sep).1 hv
  have hu' := hμ.sub b hb u hu
  have h4 := (hE.app_mem hu').ult
  have h5 := (hE.app_mem hv).ult
  have h6 := hE.dim v hv
  rw [hvm.dom_eq] at h6
  have h7 : m ⊆ dom u := by rw [← hvm.dom_eq]; exact dom_subset_of_subset hvu
  have h8 := ((hE.proj v u hv hu' hvu).mem_iff h4 h5 h6 h1).1 hXv
  exact ae_mono h4 (ae_and h4 h8 (ae_of_mem h4 (hE.dim u hu').2 fun w hw => hw)) fun w _ hw =>
    ⟨hw.1, ((isFunc_of_mem_FinSeq (mem_pw.1 hw.2).1).rst (by rwa [(mem_pw.1 hw.2).2])).isFn⟩

/-- The averages of the measures of a countably complete tower have the property of countable
completeness. -/
theorem exists_of_avgS (hE : ∀ f, IsFunc f omega κ → CtblComplete (twr E f))
    (ht : IsMeasTower κ omega t) (hc : CtblComplete t) {B : V}
    (hB : ∀ n, n ∈ (omega : V) → app B n ∈ avgS κ Z E (app t n)) :
    ∃ g, IsFn g omega ∧ ∀ n, n ∈ (omega : V) → rst g n ∈ app B n := by
  obtain ⟨f, hf, h1⟩ := ht.ctblComplete_iff.1 hc
    (lam omega fun n => sep (FinSeq κ) fun u => app B n ∈ app E u) fun n hn => by
      rw [app_lam hn]; exact (mem_avgS.1 (hB n hn)).2
  refine hE f hf B fun n hn => ?_
  have h2 := h1 n hn
  rw [app_lam hn] at h2
  rw [app_twr hn]
  exact ((mem_sep).1 h2).2

/-- The average concentrates on `T_s` if `μ` concentrates on `T'_s`. -/
theorem sect_mem_avgS (hE : SigSys ξ κ Z T' T E) (hμ : IsUltOn (FinSeq κ) μ) {a : V} (ha : a ∈ μ)
    (h : ∀ u, u ∈ a → opair s u ∈ T') : sect Z T s ∈ avgS κ Z E μ :=
  mem_avgS.2 ⟨sect_subset, ae_of_mem hμ ha fun u hu => hE.2.2 s u (h u hu) (hμ.sub a ha u hu)⟩

/-- **The printed measure `ν(μ)`.** For the system `Σ_{κ,k}` of an embedding `k` with critical point
`ξ` a set `X ⊆ ξ^{<ω}` has measure one in the average if and only if `k(X) ∩ κ^{<ω}` has measure one
for `μ`. -/
theorem mem_avgS_sig {k : V} : X ∈ avgS κ ξ (sig k ξ κ) μ ↔
    X ⊆ FinSeq ξ ∧ app k X ∩ FinSeq κ ∈ μ := by
  rw [mem_avgS]
  refine and_congr_right fun hX => ?_
  rw [show sep (FinSeq κ) (fun u => X ∈ app (sig k ξ κ) u) = app k X ∩ FinSeq κ from
    SetModel.ext fun u => by
      rw [mem_sep, mem_inter, and_comm]
      refine and_congr_left fun hu => ?_
      rw [sig, app_lam hu, mem_der]
      exact and_iff_right hX]

end Average

/-! ### The averages as a bounded formula -/

/-- The function `p` on `M` has the properties of the averages `μ ↦ avgS κ ξ E μ`, with quantifiers
that are bounded by sets. Here `M` is `meas_κ(κ)`, `K` is a set of countably complete towers of
elements of `M`, and `o` is `ω`. -/
def AvgIn {A : Type u} [L.Structure A] [IsZF A] (M W T o K ξ p : A) : Prop :=
  (∃ F, F ∈ W ∧ (∀ z, z ∈ W → (z ∈ F ↔ ∃ n, n ∈ o ∧ IsFunc z n ξ)) ∧
    ∀ μ, μ ∈ M → ∃ ν, ν ∈ W ∧ ν = app p μ ∧ MeasIn ξ F W ν) ∧
  (∀ μ, μ ∈ M → ∀ n, n ∈ o → (∃ a, a ∈ μ ∧ ∀ u, u ∈ a → IsFn u n) →
    ∃ b, b ∈ W ∧ b ∈ app p μ ∧ ∀ u, u ∈ b → IsFn u n) ∧
  (∀ μ, μ ∈ M → ∀ ν, ν ∈ M → ∀ m, m ∈ o →
    (∀ a, a ∈ ν → ∃ b, b ∈ μ ∧ ∀ u, u ∈ b → ∃ v, v ∈ a ∧ IsFn v m ∧ ∀ q, q ∈ v → q ∈ u) →
      ∀ a, a ∈ W → a ∈ app p ν → ∃ b, b ∈ W ∧ b ∈ app p μ ∧
        ∀ u, u ∈ b → ∃ v, v ∈ a ∧ IsFn v m ∧ ∀ q, q ∈ v → q ∈ u) ∧
  (∀ t, t ∈ K → ∀ B, B ∈ W → IsFn B o → (∀ n, n ∈ o → ∃ μ, μ ∈ M ∧ μ = app t n ∧
      app B n ∈ app p μ) → ∃ g, g ∈ W ∧ IsFn g o ∧ ∀ n, n ∈ o → ∃ v, v ∈ W ∧ v ∈ app B n ∧
        IsFn v n ∧ ∀ q, q ∈ v → q ∈ g) ∧
  ∀ μ, μ ∈ M → ∀ s, s ∈ W → (∃ a, a ∈ μ ∧ ∀ u, u ∈ a → opair s u ∈ T) →
    ∃ b, b ∈ W ∧ b ∈ app p μ ∧ ∀ u, u ∈ b → opair s u ∈ T

theorem D0.avgIn : D0 fun A (v : Fin 7 → A) => ∀ ξ, ξ ∈ v 0 → ∃ p, p ∈ v 1 ∧
    AvgIn (v 2) (v 3) (v 4) (v 5) (v 6) ξ p := by
  unfold AvgIn MeasIn; prove_d0'

/-- The set of the countably complete towers of elements of `meas_κ(κ)`. -/
noncomputable def ccTow {V : Type u} [L.Structure V] [IsZF V] (κ : V) : V :=
  sep (funcs omega (meas κ κ)) fun t => IsMeasTower κ omega t ∧ CtblComplete t

section AvgIn

variable {V : Type u} [L.Structure V] [IsZFC V] {κ ξ T E : V}

/-- The averages of the measures of a system have the properties `AvgIn`. -/
theorem avgIn_of (hκ : IsLim κ) (hω : omega ∈ κ) (hξ : ξ ∈ κ)
    (hE : SigSys ξ κ ξ T T E) :
    lam (meas κ κ) (avgS κ ξ E) ∈ funcs (meas κ κ) (Vs κ) ∧
      AvgIn (meas κ κ) (Vs κ) (T ∩ Vs κ) omega (ccTow κ) ξ (lam (meas κ κ) (avgS κ ξ E)) := by
  have hF : FinSeq ξ ∈ Vs κ := FinSeq_mem_Vs hκ hω (ord_mem_Vs hκ hξ)
  have hξκ := hκ.1.1 _ hξ
  have hsub : ∀ {a}, a ⊆ FinSeq ξ → a ∈ Vs κ := fun ha => isTrans_mem_Vs hκ ha hF
  have hp : ∀ μ, μ ∈ meas κ κ → app (lam (meas κ κ) (avgS κ ξ E)) μ = avgS κ ξ E μ :=
    fun μ hμ => app_lam hμ
  have hav : ∀ μ, avgS κ ξ E μ ∈ Vs κ := fun μ =>
    isTrans_mem_Vs hκ (fun X hX => mem_power.2 (mem_avgS.1 hX).1) (power_mem_Vs hκ hF)
  have hu : ∀ {μ}, μ ∈ meas κ κ → IsUltOn (FinSeq κ) μ := fun hμ => (mem_meas.1 hμ).ult
  refine ⟨mem_funcs.2 ((isFn_lam _).isFunc fun μ hμ => by rw [hp μ hμ]; exact hav μ),
    ⟨FinSeq ξ, hF, fun z _ => mem_FinSeq, fun μ hμ => ⟨_, hav μ, (hp μ hμ).symm,
      ((mem_meas.1 hμ).avgS hκ.1 hξκ fun u hu => hE.1.isMeasOn hu).measIn⟩⟩,
    fun μ hμ n hn ⟨a, ha, h1⟩ => ?_, fun μ hμ ν hν m _ h1 a _ ha => ?_,
    fun t ht B _ _ hB => ?_, fun μ hμ s _ ⟨a, ha, h1⟩ => ?_⟩
  · refine ⟨pw ξ n, hsub pw_subset, ?_, fun u hu => ((mem_pw_iff hn).1 hu).isFn⟩
    rw [hp μ hμ]
    exact pw_mem_avgS hE.1 (hu hμ) ((hu hμ).up a _ ha (fun u hu' =>
      mem_pw.2 ⟨(hu hμ).sub a ha u hu', (h1 u hu').dom_eq⟩) pw_subset)
  · rw [hp ν hν] at ha
    rw [hp μ hμ]
    refine ⟨_, hsub fun z hz => ((mem_sep).1 hz).1, rst_mem_avgS hE.1 (hu hμ) h1 ha,
      fun w hw => ?_⟩
    obtain ⟨-, h2, h3⟩ := (mem_sep).1 hw
    exact ⟨_, h2, h3, fun q hq => rst_subset q hq⟩
  · unfold ccTow at ht
    obtain ⟨-, h1, h2⟩ := (mem_sep).1 ht
    have hB' : ∀ n, n ∈ (omega : V) → app B n ∈ avgS κ ξ E (app t n) := fun n hn => by
      obtain ⟨μ, hμ, rfl, h3⟩ := hB n hn
      rwa [hp _ hμ] at h3
    obtain ⟨g, hg, h3⟩ := exists_of_avgS hE.2.1 h1 h2 hB'
    have hg' : IsFunc g omega ξ := hg.isFunc fun n hn => by
      have hn' := succ_mem_omega hn
      have hns : n ∈ succ n := mem_succ.2 (.inr rfl)
      have h4 := (mem_avgS.1 (hB' _ hn')).1 _ (h3 _ hn')
      have h5 := hg.rst (mem_omega_subset hn')
      rw [← hg.app_rst (mem_omega_subset hn') hns]
      refine (isFunc_of_mem_FinSeq h4).app_mem ?_
      rwa [h5.dom_eq]
    exact ⟨g, isTrans_mem_Vs hκ hg'.1 (prod_mem_Vs hκ (ord_mem_Vs hκ hω) (ord_mem_Vs hκ hξ)), hg,
      fun n hn => ⟨_, isTrans_Vs hκ.1 _ hF _ (hg'.rst_mem_FinSeq hn), h3 n hn,
        hg.rst (mem_omega_subset hn), fun q hq => rst_subset q hq⟩⟩
  · refine ⟨sect ξ T s, hsub sect_subset, ?_, fun u hu' => mem_inter.2 ⟨(mem_sect.1 hu').2, ?_⟩⟩
    · rw [hp μ hμ]
      exact sect_mem_avgS hE (hu hμ) ha fun u hu => (mem_inter.1 (h1 u hu)).1
    · obtain ⟨u₀, hu₀⟩ := (hu hμ).nonempty ha
      have h2 := (mem_inter.1 (h1 u₀ hu₀)).2
      exact opair_mem_Vs hκ ((isTrans_Vs hκ.1).of_opair_mem h2).1
        (isTrans_Vs hκ.1 _ hF _ (mem_sect.1 hu').1)

end AvgIn

/-! ### The images of the averages under a strong embedding -/

section Image

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l l' μ₀ N j δ ξ T S₀ : V}

/-- **The measures `ν(μ)`.** Let `j` be strong for `T` up to `l'`, and let `ξ < l'` belong to
`j(S₀)`, where for all `ξ' ∈ S₀` there is a function on `meas_κ(κ)` with the properties `AvgIn`. By
elementarity there is such a function `p` on `j(meas_κ(κ))` for `ξ`, and `ν(μ) = p(j(μ))`. Then the
measures `ν(Σ_{l,j}(u))`, for `u ∈ l^{<ω}`, form a system with the properties `SigSys`. -/
theorem exists_sigSys_avgS (h : StrongEmb T κ l' μ₀ N j) (hl' : IsLim l') (hω : omega ∈ l')
    (hl : l ∈ l') (hκl : κ ⊆ l') (hT : IsTr omega δ T) (hS₀ : S₀ ⊆ Vs κ)
    (h1 : ∀ ξ, ξ ∈ S₀ → ∃ p, p ∈ funcs (meas κ κ) (Vs κ) ∧
      AvgIn (meas κ κ) (Vs κ) (T ∩ Vs κ) omega (ccTow κ) ξ p)
    (hξ : ξ ∈ app j S₀) (hξl : ξ ∈ l') (hωξ : omega ∈ ξ) :
    ∃ p, SigSys ξ l ξ T T (lam (FinSeq l) fun u => app p (app j (app (sig j κ l) u))) := by
  have := h.isZT
  have hμl := h.card.1.1
  have hE := sigSys_sig h hl' hω hl hκl hT h.omega_sub
  set E := sig j κ l
  have hωμ : (omega : V) ∈ Vs μ₀ := h.mem_of_mem (ord_mem_Vs h.lim h.omega_mem)
  have hM : meas κ κ ∈ Vs μ₀ := isTrans_mem_Vs hμl (fun z hz => by
    unfold meas at hz; exact ((mem_sep).1 hz).1) (power_mem_Vs hμl (power_mem_Vs hμl
      (WM.mem_of_subset_FinSeq h (Subset.refl _))))
  have hQ : ∀ {A B : V}, A ∈ Vs μ₀ → B ∈ Vs μ₀ → funcs A B ∈ Vs μ₀ := fun hA hB =>
    isTrans_mem_Vs hμl (fun f hf => mem_power.2 (mem_funcs.1 hf).1)
      (power_mem_Vs hμl (prod_mem_Vs hμl hA hB))
  have hK : ccTow κ ∈ Vs μ₀ := isTrans_mem_Vs hμl (fun z hz => by
    unfold ccTow at hz; exact ((mem_sep).1 hz).1) (hQ hωμ hM)
  have hTκ : T ∩ Vs κ ∈ Vs μ₀ := h.mem_of_subset fun z hz => (mem_inter.1 hz).2
  have h2 := h.d0 D0.avgIn ![S₀, funcs (meas κ κ) (Vs κ), meas κ κ, Vs κ, T ∩ Vs κ, omega, ccTow κ]
    (forall_vecCons (h.mem_of_subset hS₀) (forall_vecCons (hQ hM h.Vsκ_mem) (forall_vecCons hM
      (forall_vecCons h.Vsκ_mem (forall_vecCons hTκ (forall_vecCons hωμ (forall_vecCons hK
        forall_vecEmpty))))))) h1 ξ hξ
  obtain ⟨p, -, h2⟩ := h2
  change AvgIn (app j (meas κ κ)) (app j (Vs κ)) (app j (T ∩ Vs κ)) (app j omega)
    (app j (ccTow κ)) ξ p at h2
  rw [WM.map_omega h] at h2
  obtain ⟨⟨F, hF, hF', hm⟩, hdim, hproj, hcc, hconc⟩ := h2
  set W := app j (Vs κ)
  have hWt : IsTrans W := h.emb.isTrans_app h.isTrans_Vs h.trans h.Vsκ_mem (isTrans_Vs h.lim.1)
  have hlW : Vs l' ⊆ W := h.Vs_sub
  have hξV := ord_mem_Vs hl' hξl
  have hωV := ord_mem_Vs hl' hω
  have hFV : FinSeq ξ ∈ Vs l' := FinSeq_mem_Vs hl' hω hξV
  have hPV := power_mem_Vs hl' hFV
  have hsub : ∀ {a}, a ⊆ FinSeq ξ → a ∈ Vs l' := fun ha => isTrans_mem_Vs hl' ha hFV
  have hFe : F = FinSeq ξ := SetModel.ext fun z =>
    ⟨fun hz => mem_FinSeq.2 ((hF' z (hWt _ hF z hz)).1 hz), fun hz =>
      (hF' z (hlW _ (isTrans_Vs hl'.1 _ hFV z hz))).2 (mem_FinSeq.1 hz)⟩
  subst hFe
  have hEM : ∀ {u}, u ∈ FinSeq l → app E u ∈ meas κ κ := fun hu => hE.1.compl _ hu
  have hEV : ∀ {u}, u ∈ FinSeq l → app E u ∈ Vs μ₀ := fun hu => h.isTrans_Vs _ hM _ (hEM hu)
  have hjM : ∀ {u}, u ∈ FinSeq l → app j (app E u) ∈ app j (meas κ κ) := fun hu =>
    (h.emb.mem_iff (hEV hu) hM).2 (hEM hu)
  -- the values are `ξ`-additive measures
  have hν : ∀ {u}, u ∈ FinSeq l → IsMeasOn ξ (FinSeq ξ) (app p (app j (app E u))) := fun hu => by
    obtain ⟨ν, -, rfl, h3⟩ := hm _ (hjM hu)
    exact h3.isMeasOn hωξ (fun a ha => hlW _ (hsub ha))
      (fun G hG => hlW _ (isTrans_mem_Vs hl' hG hPV)) fun G α g hG hα hg =>
        hlW _ (isTrans_mem_Vs hl' hg (prod_mem_Vs hl' (isTrans_mem_Vs hl' hG hPV)
          (ord_mem_Vs hl' (hl'.1.1 _ hξl _ hα))))
  have hνd : ∀ {u}, u ∈ FinSeq l → IsDim ξ (app p (app j (app E u))) (dom u) := fun {u} hu => by
    have hn := dom_mem_omega hu
    have h3 := h.d0 (P := fun _ c => ∃ a, a ∈ c 0 ∧ ∀ u, u ∈ a → IsFn u (c 1)) (by prove_d0')
      ![app E u, dom u] (forall_vecCons (hEV hu) (forall_vecCons (h.nat_mem hn) forall_vecEmpty))
      ⟨_, (hE.1.dim u hu).2, fun w hw => ((mem_pw_iff hn).1 hw).isFn⟩
    change ∃ a, a ∈ app j (app E u) ∧ ∀ w, w ∈ a → IsFn w (app j (dom u)) at h3
    rw [h.map_nat hn] at h3
    obtain ⟨b, -, hb, h4⟩ := hdim _ (hjM hu) _ hn h3
    exact ⟨hn, (hν hu).ult.up b _ hb (fun w hw =>
      mem_pw.2 ⟨(hν hu).ult.sub b hb w hw, (h4 w hw).dom_eq⟩) pw_subset⟩
  have hap : ∀ u, u ∈ FinSeq l → app (lam (FinSeq l) fun u => app p (app j (app E u))) u =
      app p (app j (app E u)) := fun u hu => app_lam hu
  refine ⟨p, ⟨(isFn_lam _).isFunc fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun s t hs ht hst => ?_⟩, fun f hf B hB => ?_, fun s u hsu hu => ?_⟩
  · rw [hap u hu]; exact mem_meas₁.2 ((hν hu).isMeasOn₁ hωξ)
  · rw [hap u hu]; exact mem_meas.2 (hν hu)
  · rw [hap u hu]; exact hνd hu
  · -- projections
    rw [hap s hs, hap t ht]
    have hn := dom_mem_omega hs
    refine projects_of (hν ht).ult (hν hs).ult (hνd ht) (hνd hs) (dom_subset_of_subset hst)
      fun A hA => ?_
    have h3 := h.d0 (P := fun _ c => ∀ a, a ∈ c 1 → ∃ b, b ∈ c 0 ∧ ∀ u, u ∈ b → ∃ v, v ∈ a ∧
        IsFn v (c 2) ∧ ∀ q, q ∈ v → q ∈ u) (by prove_d0') ![app E t, app E s, dom s]
      (forall_vecCons (hEV ht) (forall_vecCons (hEV hs)
        (forall_vecCons (h.nat_mem hn) forall_vecEmpty))) fun a ha => by
      have hut := (hE.1.app_mem ht).ult
      have h4 := ((hE.1.proj s t hs ht hst).mem_iff hut (hE.1.app_mem hs).ult (hE.1.dim s hs)
        ((hE.1.app_mem hs).ult.sub a ha)).1 ha
      refine ⟨_, ae_and hut h4 (ae_of_mem hut (hE.1.dim t ht).2 fun w hw => hw), fun u hu => ?_⟩
      obtain ⟨hu, h5, h6⟩ := (mem_sep).1 hu
      exact ⟨_, h5, ((isFunc_of_mem_FinSeq hu).rst (by
        rw [(mem_pw.1 h6).2]; exact dom_subset_of_subset hst)).isFn, fun q hq => rst_subset q hq⟩
    change ∀ a, a ∈ app j (app E s) → ∃ b, b ∈ app j (app E t) ∧ ∀ u, u ∈ b → ∃ v, v ∈ a ∧
      IsFn v (app j (dom s)) ∧ ∀ q, q ∈ v → q ∈ u at h3
    rw [h.map_nat hn] at h3
    obtain ⟨b, -, hb, h4⟩ := hproj _ (hjM ht) _ (hjM hs) _ hn h3 A
      (hlW _ (hsub ((hν hs).ult.sub A hA))) hA
    refine ae_of_mem (hν ht).ult hb fun u hu => ?_
    obtain ⟨v, hv, h5, h6⟩ := h4 u hu
    have hu' := isFunc_of_mem_FinSeq ((hν ht).ult.sub b hb u hu)
    rwa [← h5.eq_rst hu'.isFn (by rw [← h5.dom_eq]; exact dom_subset_of_subset h6) h6]
  · -- countable completeness
    have hr : ∀ {n}, n ∈ (omega : V) → rst f n ∈ FinSeq l := fun hn => hf.rst_mem_FinSeq hn
    let t : V := twr E f
    have ht : t ∈ ccTow κ := by
      unfold ccTow
      exact (mem_sep).2 ⟨mem_funcs.2 ((isFn_twr E f).isFunc fun n hn => by
        rw [app_twr hn]; exact hEM (hr hn)), hE.1.isMeasTower hf, hE.2.1 f hf⟩
    have htV := h.isTrans_Vs _ hK _ ht
    have hB' : ∀ {n}, n ∈ (omega : V) → app B n ∈ app p (app j (app E (rst f n))) := fun hn => by
      have := hB _ hn; rwa [app_twr hn, hap _ (hr hn)] at this
    let B' : V := lam omega (app B)
    have hB'V : B' ∈ Vs l' := isTrans_mem_Vs hl' (((isFn_lam _).isFunc fun n hn => by
        rw [app_lam hn]; exact mem_power.2 ((hν (hr hn)).ult.sub _ (hB' hn))) :
          IsFunc B' omega (power (FinSeq ξ))).1 (prod_mem_Vs hl' hωV hPV)
    obtain ⟨g, -, hg, h3⟩ := hcc _ ((h.emb.mem_iff htV hK).2 ht) B' (hlW _ hB'V) (isFn_lam _)
      fun n hn => ⟨_, hjM (hr hn), by
        have h4 := (h.emb.map_app h.isTrans_Vs h.trans htV (h.nat_mem hn)).2
        rw [h.map_nat hn, app_twr hn] at h4; exact h4, by
        rw [app_lam (F := app B) hn]; exact hB' hn⟩
    refine ⟨g, hg, fun n hn => ?_⟩
    obtain ⟨v, -, hv, h4, h5⟩ := h3 n hn
    rw [app_lam (F := app B) hn] at hv
    rwa [← h4.eq_rst hg (mem_omega_subset hn) h5]
  · -- concentration
    rw [hap u hu]
    have hs : s ∈ Vs κ := by
      obtain ⟨h3, -, -⟩ := hT.of_mem hsu
      have h4 := isFunc_of_mem_FinSeq h3
      exact WM.FinSeq_subset h _ (mem_FinSeq.2 ⟨dom s, dom_mem_omega h3,
        h4.isFn.isFunc fun i hi => h.omega_sub _ (h4.app_mem hi)⟩)
    have h3 := h.d0 (P := fun _ c => ∃ a, a ∈ c 0 ∧ ∀ u, u ∈ a → opair (c 1) u ∈ c 2)
      (by prove_d0') ![app E u, s, T ∩ Vs κ] (forall_vecCons (hEV hu)
        (forall_vecCons (h.mem_of_mem hs) (forall_vecCons hTκ forall_vecEmpty)))
      ⟨_, hE.2.2 s u hsu hu, fun w hw => mem_inter.2 ⟨(mem_sect.1 hw).2,
        opair_mem_Vs h.lim hs (WM.FinSeq_subset h _ (mem_sect.1 hw).1)⟩⟩
    change ∃ a, a ∈ app j (app E u) ∧ ∀ w, w ∈ a → opair (app j s) w ∈ app j (T ∩ Vs κ) at h3
    rw [h.app_eq_self hs] at h3
    have hs' : s ∈ Vs l' := Vs_mono h.lim.1 hl'.1 hκl s hs
    obtain ⟨b, -, hb, h4⟩ := hconc _ (hjM hu) s (hlW _ hs') h3
    refine (hν hu).ult.up b _ hb (fun w hw => ?_) sect_subset
    have hw' := (hν hu).ult.sub b hb w hw
    have h5 : opair s w ∈ app j (T ∩ Vs κ) ∩ Vs l' := mem_inter.2 ⟨h4 w hw,
      opair_mem_Vs hl' hs' (isTrans_Vs hl'.1 _ hFV _ hw')⟩
    rw [h.agree] at h5
    exact mem_sect.2 ⟨hw', (mem_inter.1 h5).1⟩

/-- An embedding that is strong for `T ∪ S`, where the elements of `T` are pairs and the elements of
`S` contain `∅`, is strong for `T` and for `S`. -/
theorem strongEmb_split {S : V} (h : StrongEmb (T ∪ S) κ l' μ₀ N j)
    (hT : ∀ z, z ∈ T → ∃ s t, z = opair s t) (hS : ∀ z, z ∈ S → ∅ ∈ z) :
    StrongEmb T κ l' μ₀ N j ∧ ∀ ξ, ξ ∈ S → ξ ∈ Vs l' → ξ ∈ app j (S ∩ Vs κ) := by
  have hT' : ∀ z, z ∈ T → ∅ ∉ z := fun z hz h1 => by
    obtain ⟨s, t, rfl⟩ := hT z hz
    rcases mem_upair.1 h1 with h2 | h2
    · exact notMem_empty s (h2 ▸ mem_upair.2 (.inl rfl))
    · exact notMem_empty s (h2 ▸ mem_upair.2 (.inl rfl))
  have hV : ∀ {A : V}, A ∩ Vs κ ∈ Vs μ₀ := h.mem_of_subset fun z hz => (mem_inter.1 hz).2
  have h1 := h.d0 (P := fun _ c => (∀ z, z ∈ c 0 → z ∈ c 1 ∨ z ∈ c 2) ∧
      (∀ z, z ∈ c 1 → z ∈ c 0 ∧ c 3 ∉ z) ∧ ∀ z, z ∈ c 2 → c 3 ∈ z) (by prove_d0)
    ![(T ∪ S) ∩ Vs κ, T ∩ Vs κ, S ∩ Vs κ, ∅] (forall_vecCons hV (forall_vecCons hV
      (forall_vecCons hV (forall_vecCons (h.nat_mem empty_mem_omega) forall_vecEmpty))))
    ⟨fun z hz => by
      obtain ⟨h1, h2⟩ := mem_inter.1 hz
      exact (mem_union.1 h1).imp (fun h => mem_inter.2 ⟨h, h2⟩) fun h => mem_inter.2 ⟨h, h2⟩,
    fun z hz => by
      obtain ⟨h1, h2⟩ := mem_inter.1 hz
      exact ⟨mem_inter.2 ⟨mem_union.2 (.inl h1), h2⟩, hT' z h1⟩,
    fun z hz => hS z (mem_inter.1 hz).1⟩
  change (∀ z, z ∈ app j ((T ∪ S) ∩ Vs κ) → z ∈ app j (T ∩ Vs κ) ∨ z ∈ app j (S ∩ Vs κ)) ∧
    (∀ z, z ∈ app j (T ∩ Vs κ) → z ∈ app j ((T ∪ S) ∩ Vs κ) ∧ app j ∅ ∉ z) ∧
      ∀ z, z ∈ app j (S ∩ Vs κ) → app j ∅ ∈ z at h1
  rw [h.map_nat empty_mem_omega] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have h4 : ∀ {z}, z ∈ T ∪ S → z ∈ Vs l' → z ∈ app j ((T ∪ S) ∩ Vs κ) := fun {z} hz hz' => by
    have : z ∈ (T ∪ S) ∩ Vs l' := mem_inter.2 ⟨hz, hz'⟩
    rw [← h.agree] at this
    exact (mem_inter.1 this).1
  refine ⟨⟨h.card, h.κ_mem, h.lim, h.omega_sub, h.trans, h.emb, h.crit, h.l_mem, h.Vs_sub,
    SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩, fun ξ hξ hξ' => ?_⟩
  · obtain ⟨hz, hz'⟩ := mem_inter.1 hz
    obtain ⟨h5, h6⟩ := h2 z hz
    have h7 : z ∈ app j ((T ∪ S) ∩ Vs κ) ∩ Vs l' := mem_inter.2 ⟨h5, hz'⟩
    rw [h.agree] at h7
    exact mem_inter.2 ⟨(mem_union.1 (mem_inter.1 h7).1).resolve_right fun h8 => h6 (hS z h8), hz'⟩
  · obtain ⟨hz, hz'⟩ := mem_inter.1 hz
    exact mem_inter.2 ⟨(h1 z (h4 (mem_union.2 (.inl hz)) hz')).resolve_right fun h8 =>
      hT' z hz (h3 z h8), hz'⟩
  · exact (h1 ξ (h4 (mem_union.2 (.inr hξ)) hξ')).resolve_left fun h8 => (h2 ξ h8).2 (hS ξ hξ)

end Image

/-! ### Systems of measures in a generic extension -/

section Chk

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} {ξ l Z T T' E 𝓜 : V}

/-- **Weak homogeneity in a generic extension.** Let `E` be a system with the properties `SigSys`,
with values in a set `𝓜` that is countable in `V[G]`. If each `x ∈ p[T]` in `V[G]` has a branch
`(x, f)` of `T'` with `f : ω → l`, then the measures `ν*`, for `ν ∈ 𝓜`, witness that `T` is
`ξ`-weakly homogeneous in `V[G]`. -/
theorem SigSys.isWHTree_chk (G : Generic ℙ) (hξ : IsOrd ξ) (hℙ : SizeLt ℙ.P ξ) (hωξ : omega ∈ ξ)
    (h : SigSys ξ l Z T' T E) (hT : IsTr omega Z T) (hE𝓜 : ∀ u, u ∈ FinSeq l → app E u ∈ 𝓜)
    (h𝓜 : G.chkEmb 𝓜 ≼ᶜ omega)
    (hbr : ∀ x, x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) → ∃ f, IsFunc f omega (G.chkEmb l) ∧
      ∀ n, n ∈ (omega : G.Ext) → opair (rst x n) (rst f n) ∈ G.chkEmb T') :
    IsWHTree (G.chkEmb ξ) omega (G.chkEmb Z) (G.chkEmb T) := by
  let i := G.chkEmb
  have hs := MS.isHomog_sysS G hξ hℙ h.1
  have hsf := h.1.isSysFor hξ hℙ
  -- all towers of the system `E*` are countably complete
  have hcc : ∀ f, IsFunc f omega (i l) → CtblComplete (twr (MS.sysS G Z E) f) := fun f hf => by
    by_contra hc
    obtain ⟨θ, hθ, hθZ⟩ : ∃ θ, IsOrd θ ∧ ¬ θ ≼ᶜ Z := by
      obtain ⟨θ, hθ, h1⟩ := exists_hartogs Z
      exact ⟨θ, hθ.1, fun h2 => mem_irrefl θ ((h1 θ).2 ⟨hθ.1, h2⟩)⟩
    have h1 : f ∈ projM (i (msTree l Z E θ)) (i l) (i (msB l Z E θ)) := by
      rw [h.1.projM_msTree_chk G hξ hℙ hθ hθZ]
      exact mem_sdiff.2 ⟨mem_funcs.2 hf, fun h2 => hc (mem_homS.1 h2).2⟩
    obtain ⟨g, h2, -⟩ := (MS.exists_mem_projM_iff i isTr_msTree isTr_msTree).1 ⟨f, h1, h1⟩
    exact h.1.notMem_projM_msTree (mem_homS.2 ⟨(mem_projM.1 h2).1, h.2.1 _ (mem_projM.1 h2).1⟩) h2
  have happ : ∀ {u}, u ∈ FinSeq l →
      app (MS.sysS G Z E) (i u) = ustar (FinSeq (i Z)) (i (app E u)) := fun hu => by
    rw [hsf.app_sysS G hu, MS.stm_eq, i.map_FinSeq]
  let 𝓝 : V := 𝓜 ∩ meas ξ Z
  have h𝓝 : i 𝓝 ≼ᶜ omega := (leC_of_subset (i.subset_iff.2 fun z hz => (mem_inter.1 hz).1)).trans h𝓜
  refine isWHTree_of_countable (σ := repl (i 𝓝) (ustar (FinSeq (i Z)))) ?_ (fun μ hμ => ?_)
    ((repl_leC _).trans h𝓝) fun x hx => ?_
  · have := MS.isTr_map i hT; rwa [i.map_omega] at this
  · obtain ⟨ν, hν, rfl⟩ := (mem_repl).1 hμ
    obtain ⟨ν, hν, rfl⟩ := i.mem_map.1 hν
    have hν' : ν ∈ 𝓝 := i.mem_iff.1 hν
    have h1 := isMeasOn_star_small G hξ (mem_meas.1 (mem_inter.1 hν').2) hℙ
    rw [i.map_FinSeq] at h1
    exact ⟨h1, h1.isMeasOn₁ (by rw [← i.map_omega]; exact i.mem_iff.2 hωξ)⟩
  · obtain ⟨f, hf, h1⟩ := hbr x hx
    have hxf := (mem_projM.1 hx).1
    refine ⟨twr (MS.sysS G Z E) f, (isFn_twr _ f).isFunc fun n hn => ?_,
      hs.isMeasTower hf, hcc f hf,
      fun n hn => ?_⟩ <;> rw [app_twr hn]
    all_goals
      have hu : rst f n ∈ i (FinSeq l) := by rw [i.map_FinSeq]; exact hf.rst_mem_FinSeq hn
      obtain ⟨u, hu, h2⟩ := i.mem_map.1 hu
      rw [h2, happ hu]
    · exact (mem_repl).2 ⟨_, i.mem_iff.2 (mem_inter.2 ⟨hE𝓜 u hu, h.1.compl u hu⟩), rfl⟩
    · have hs' : rst x n ∈ i (FinSeq omega) := by
        rw [i.map_FinSeq, i.map_omega]; exact hxf.rst_mem_FinSeq hn
      obtain ⟨s, hs', h3⟩ := i.mem_map.1 hs'
      have h4 := h1 n hn
      rw [h2, h3, ← i.map_opair, i.mem_iff] at h4
      rw [h3]
      refine mem_ustar.2 ⟨sect_subset, _, i.mem_iff.2 (h.2.2 s u h4 hu), ?_⟩
      exact i.forall_mem.2 fun w hw => mem_sect.2 ⟨by
        rw [← i.map_FinSeq]; exact i.mem_iff.2 (mem_sect.1 hw).1, by
        rw [← i.map_opair]; exact i.mem_iff.2 (mem_sect.1 hw).2⟩

end Chk

/-! ### The systems for Theorem 4.4 -/

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] {δ T : V}

/-- **The systems in the proof of Theorem 4.4.** Let `T` be a tree on `ω × δ`. There are `κ' < δ`
and arbitrarily large `ξ < δ` such that for all `l < δ` there is a system over `l` with the
properties `SigSys` whose measures are `ξ`-additive and belong to a set of size at most `κ'`.

Let `S` be the set of the `ξ < δ` that are `T`-reflecting in `δ`, let `κ` be reflecting for `T` and
`S` together, and let `κ'` be the size of `meas_κ(κ)`. For `ξ ∈ S` the measures are the averages
`ν(μ)`, for `μ ∈ meas_κ(κ)`.

The paper takes an embedding `k` with critical point `ξ` in the target of `j`. Here `j` is a set
whose domain does not contain `δ`. So the statement that is transferred by `j` is that for each
`ξ' ∈ S ∩ κ` the function `μ ↦ {X : k(X) ∩ κ^{<ω} ∈ μ}`, for an embedding `k` with critical point
`ξ'`, has the properties `AvgIn` (`avgIn_of`, `mem_avgS_sig`). -/
theorem exists_avgS_systems (hW : IsWoodin δ) (hT : IsTr omega δ T) :
    ∃ κ', κ' ∈ δ ∧ ∀ α, α ∈ δ → ∃ ξ, ξ ∈ δ ∧ α ∈ ξ ∧ omega ∈ ξ ∧ ∀ l, l ∈ δ →
      ∃ E 𝓜, SigSys ξ l ξ T T E ∧ (∀ u, u ∈ FinSeq l → app E u ∈ 𝓜) ∧ 𝓜 ≼ᶜ κ' := by
  have hS := hW.hasStrongEmb
  have hδ := hS.1
  have hl : IsLim δ := hδ.1.1
  -- the set of the `T`-reflecting cardinals, as printed
  let S : V := sep δ fun ξ => omega ∈ ξ ∧ Refl δ T ξ
  have hS' : ∀ {ξ}, ξ ∈ S ↔ ξ ∈ δ ∧ omega ∈ ξ ∧ Refl δ T ξ := (mem_sep)
  -- the system `Σ_{l,k}` of an embedding `k` with critical point `ξ`
  have hsysS : ∀ {ξ}, ξ ∈ S → ∀ l, l ∈ δ → ∃ k, SigSys ξ l ξ T T (sig k ξ l) :=
      fun {ξ} h l hl0 => by
    obtain ⟨hξ, -, hrξ⟩ := hS'.1 h
    obtain ⟨l', hl', hlim, hll', hξl', hωl'⟩ := WT.exists_lim hδ.smallCard hδ.2.1 hl0 hξ
    obtain ⟨_, _, k, hk⟩ := hrξ.strong hl.1 hξ l' hl'
    exact ⟨_, sigSys_sig hk hlim hωl' hll' (hlim.1.1 _ hξl') hT hk.omega_sub⟩
  obtain ⟨κ, hκ, hωκ, hr⟩ := hS.2 (T ∪ S) omega hδ.2.1
  have hκl : IsLim κ := let ⟨_, _, _, hj⟩ := hr κ hκ; hj.lim
  have hM : meas κ κ ∈ Vs δ := isTrans_mem_Vs hl (fun z hz => by
    unfold meas at hz; exact ((mem_sep).1 hz).1) (power_mem_Vs hl (power_mem_Vs hl
      (FinSeq_mem_Vs hl hδ.2.1 (ord_mem_Vs hl hκ))))
  obtain ⟨κ', hκ', hMκ⟩ := hδ.sizeLt_of_mem hM
  refine ⟨κ', hκ', fun α hα => ?_⟩
  obtain ⟨m, hm, hm1, hm2⟩ := WT.exists_sup hl.1 hα hδ.2.1
  obtain ⟨ξ, hξ, hmξ, hrξ⟩ := exists_refl (A := T) hW (hl.2.2 m hm)
  have hξO := hl.1.mem hξ
  have hmξ' : m ∈ ξ := hξO.1 _ hmξ m (mem_succ.2 (.inr rfl))
  have key : ∀ {β}, β ∈ δ → β ⊆ m → β ∈ ξ := fun hβ h =>
    ((hl.1.mem hβ).mem_or_subset hξO).resolve_right fun h' => mem_irrefl m (h _ (h' _ hmξ'))
  have hωξ := key hδ.2.1 hm2
  have hξS : ξ ∈ S := hS'.2 ⟨hξ, hωξ, hrξ⟩
  refine ⟨ξ, hξ, key hα hm1, hωξ, fun l hlδ => ?_⟩
  -- the embedding that is strong for `T` and for `S`
  obtain ⟨m, hm, h1, h2⟩ := WT.exists_sup hl.1 hlδ hξ
  obtain ⟨l', hl', hlim, hml, hκl', hωl⟩ := WT.exists_lim hδ.smallCard hδ.2.1 hm hκ
  have key' : ∀ {β}, β ∈ δ → β ⊆ m → β ∈ l' := fun hβ h =>
    ((hl.1.mem hβ).mem_or_subset hlim.1).resolve_right fun h' => mem_irrefl m (h _ (h' _ hml))
  obtain ⟨μ₀, N, j, hj⟩ := hr l' hl'
  obtain ⟨hj, hjS⟩ := strongEmb_split hj (fun z hz => by
    obtain ⟨n, _, s, t, _, _, rfl⟩ := hT.1 z hz; exact ⟨s, t, rfl⟩) fun z hz => by
      obtain ⟨h3, h4, -⟩ := hS'.1 hz
      exact (hl.1.mem h3).1 _ h4 _ empty_mem_omega
  have hξl := key' hξ h2
  obtain ⟨p, hp⟩ := exists_sigSys_avgS hj hlim hωl (key' hlδ h1) (hlim.1.1 _ hκl') hT
    (fun z hz => (mem_inter.1 hz).2) (fun ξ' hξ' => by
      obtain ⟨h3, h4⟩ := mem_inter.1 hξ'
      have h5 := (hS'.1 h3).1
      have hξκ : ξ' ∈ κ := by
        have := (mem_Vs hκl.1).1 h4; rwa [rk_ord (hl.1.mem h5)] at this
      obtain ⟨k, hk⟩ := hsysS h3 κ hκ
      exact ⟨_, avgIn_of hκl hωκ hξκ hk⟩)
    (hjS ξ hξS (ord_mem_Vs hlim hξl)) hξl hωξ
  refine ⟨_, repl (meas κ κ) fun μ => app p (app j μ), hp, fun u hu => ?_,
    (repl_leC _).trans hMκ⟩
  rw [app_lam hu]
  have := (sigSys_sig hj hlim hωl (key' hlδ h1) (hlim.1.1 _ hκl') hT hj.omega_sub).1.compl u hu
  exact (mem_repl).2 ⟨_, this, rfl⟩

/-- In an extension by a small poset, the functions `f` of `SmallT` may be taken with values in one
`l < δ`, for all `x ∈ p[T]`. -/
theorem SmallT.exists_bound {ℙ : ForcingNotion V} {Z e : V} (G : Generic ℙ) (hδ : IsInacc δ)
    (hP : ℙ.P ∈ Vs δ)
    (h : SmallT (G.chkEmb omega) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb δ) (G.chkEmb e)) :
    ∃ l, l ∈ δ ∧ ∀ x, x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) →
      ∃ f, IsFunc f omega (G.chkEmb l) ∧ ∀ n, n ∈ (omega : G.Ext) →
        opair (rst x n) (rst f n) ∈ G.chkEmb (preT omega δ (lam omega fun n => n) e T) := by
  let i := G.chkEmb
  have h1 : IsInacc (i δ) := G.isInacc_chk hδ hP
  have hl : IsLim (i δ) := h1.1.1
  rw [i.map_omega] at h
  let R : G.Ext := projM (i T) omega (i Z)
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun x f => IsFunc f omega (i δ) ∧
    ∀ n, n ∈ (omega : G.Ext) → opair (rst x n) (cmp (i e) (rst f n)) ∈ i T) R h
  have hR : SizeLt R (i δ) := h1.sizeLt_of_mem (isTrans_mem_Vs hl (fun x hx =>
    mem_power.2 (mem_projM.1 hx).1.1) (power_mem_Vs hl (prod_mem_Vs hl
      (ord_mem_Vs hl h1.2.1) (ord_mem_Vs hl h1.2.1))))
  obtain ⟨β, hβ, h2⟩ := h1.smallCard.bounded
    (h1.smallCard.2.2 _ _ hR h1.smallCard.omega_lt)
    (F := fun z => app (app H (pfst z)) (psnd z)) (by prove_def) fun z hz => by
      obtain ⟨x, n, hx, hn, rfl⟩ := mem_prod.1 hz
      rw [pfst_opair, psnd_opair]; exact (hH x hx).1.app_mem hn
  obtain ⟨l, hlδ, rfl⟩ := i.mem_map.1 hβ
  refine ⟨l, hlδ, fun x hx => ⟨app H x, (hH x hx).1.isFn.isFunc fun n hn => ?_, fun n hn => ?_⟩⟩
  · have := h2 _ (opair_mem_prod.2 ⟨hx, hn⟩)
    rwa [pfst_opair, psnd_opair] at this
  · have hxf := (mem_projM.1 hx).1
    have hf := (hH x hx).1
    have hns := mem_omega_subset hn
    have hx' : IsFunc x omega (i omega) := by rwa [i.map_omega]
    change _ ∈ i _
    rw [map_preT]
    refine (opair_rst_mem_preT hx' hf hn).2 ?_
    rw [show cmp (i (lam omega fun n => n)) x = x from
      (isFn_cmpS hx').ext hxf.isFn fun k hk => by
        rw [app_cmpS hx' hk]
        obtain ⟨z, hz, h4⟩ := i.mem_map.1 (hx'.app_mem hk)
        rw [h4, ← i.map_app, app_lam hz], rst_cmpS hf hns]
    exact (hH x hx).2 n hn

end Main

end DerivedModel
