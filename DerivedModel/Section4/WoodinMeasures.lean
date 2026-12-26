module

public import DerivedModel.Section4.WoodinTowers

/-!
# The measures `Σ_{λ,j}(s, u)`

The systems of measures in the proofs of Theorems 4.1 and 4.4 of J. R. Steel, *The derived model
theorem*.

* `SigSys κ l Z T' T E`: `E` is a `κ`-complete homogeneity system over `l` with support `Z`, all its
  towers are countably complete, and `E_u(T_s) = 1` whenever `(s, u) ∈ T'`. `SigSys.cTw`: a branch
  `(x, f)` of `T'` gives the countably complete tower `⟨E_{f ↾ n}⟩`, which concentrates on `T_x`.
  `SigSys.cimg`: the images of the measures of a system.
* `sig j κ l`: the system `Σ_{l,j}(u) = {A ⊆ κ^{<ω} : u ∈ j(A)}`, for `u ∈ l^{<ω}`, of an elementary
  embedding `j` with critical point `κ`. `StrongEmb.sigSys_sig`: it satisfies `SigSys` if `j` is
  strong for the tree `T`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- One step of `prove_d0'`: the rules for functions and for the connectives are tried first, up to
reducible unfolding. -/
macro "d0_step'" : tactic => `(tactic| first
  | with_reducible refine D0.isFunc ?_ ?_ ?_
  | with_reducible refine D0.isFn ?_ ?_
  | with_reducible refine D0.and ?_ ?_
  | with_reducible refine D0.or ?_ ?_
  | with_reducible refine D0.iff ?_ ?_
  | with_reducible refine D0.not ?_
  | with_reducible refine D0.ball ?_ ?_
  | with_reducible refine D0.bex ?_ ?_
  | with_reducible refine D0.imp ?_ ?_
  | d0_step)

/-- The tactic `prove_d0` for predicates that contain `IsFunc` and `IsFn`. -/
macro "prove_d0'" : tactic => `(tactic| repeat' d0_step')

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- `E` is a `κ`-complete homogeneity system over `l` with support `Z` for which all towers are
countably complete, and the measure `E_u` concentrates on `T_s` if `(s, u)` belongs to `T'`. -/
def SigSys (κ l Z T' T E : V) : Prop := IsHomog κ l Z E ∧
  (∀ f, IsFunc f omega l → CtblComplete (twr E f)) ∧
    ∀ s u, opair s u ∈ T' → u ∈ FinSeq l → sect Z T s ∈ app E u

/-- The system `Σ_{l,j}`: the measure at `u ∈ l^{<ω}` consists of the sets `A ⊆ κ^{<ω}` with
`u ∈ j(A)`. -/
noncomputable def sig (j κ l : V) : V := lam (FinSeq l) fun u => der j (FinSeq κ) u

variable {n : ℕ}

@[defn] protected theorem DP.sigSys {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => SigSys (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold DerivedModel.SigSys; prove_def

@[defn] protected theorem DT.sig {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => sig (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.sig; prove_def

end Defs

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UP.sigSys {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => SigSys (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.SigSys; prove_up

end Uniform

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {κ l Z T T' E S x f : V}

/-- A branch `(x, f)` of `T'` gives a countably complete tower that concentrates on `T_x`. -/
theorem SigSys.cTw (h : SigSys κ l Z T' T E) (hf : IsFunc f omega l)
    (hT : ∀ n, n ∈ (omega : V) → opair (rst x n) (rst f n) ∈ T')
    (hS : ∀ u, u ∈ FinSeq l → app E u ∈ S) : CTw Z T S x (twr E f) := by
  refine ⟨(isFn_twr E f).isFunc fun n hn => ?_, h.1.isTower hf, h.2.1 f hf, fun n hn => ?_⟩
  · rw [app_twr hn]; exact hS _ (hf.rst_mem_FinSeq hn)
  · rw [app_twr hn]; exact h.2.2 _ _ (hT n hn) (hf.rst_mem_FinSeq hn)

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l Z T T' E : V}

/-- The images of the measures of a system under a map `e` that sends the sections of `T` into
sections of `T₂`. -/
theorem SigSys.cimg {Z₂ T₂ e : V} (h : SigSys κ l Z T' T E) (he : ∀ y, y ∈ Z → app e y ∈ Z₂)
    (hT : ∀ s u, u ∈ FinSeq Z → opair s u ∈ T → opair s (cmp e u) ∈ T₂) :
    SigSys κ l Z₂ T' T₂ (lam (FinSeq l) fun u => DerivedModel.cimg Z Z₂ e (app E u)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hE : ∀ u, u ∈ FinSeq l → app (lam (FinSeq l) fun u => DerivedModel.cimg Z Z₂ e (app E u)) u =
      DerivedModel.cimg Z Z₂ e (app E u) := fun u hu => app_lam hu
  refine ⟨⟨(isFn_lam _).isFunc fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun s t hs ht hst => ?_⟩, fun f hf => ?_, fun s u hsu hu => ?_⟩
  · rw [hE u hu]; exact mem_meas₁.2 ((h1.app_mem hu).cimg he)
  · rw [hE u hu]; exact mem_meas.2 ((h1.isMeas hu).cimg he)
  · rw [hE u hu]; exact isDim_cimg he (h1.app_mem hu).ult (h1.dim u hu)
  · rw [hE s hs, hE t ht]
    exact projects_cimg he (h1.app_mem ht).ult (h1.app_mem hs).ult (h1.proj s t hs ht hst)
  · refine (ctblComplete_cimg he (h1.isTower hf) (h2 f hf)).congr fun n hn => ?_
    rw [app_lam hn, app_twr hn, app_twr hn, hE _ (hf.rst_mem_FinSeq hn)]
  · rw [hE u hu]
    refine mem_cimg.2 ⟨sect_subset, ae_of_mem (h1.app_mem hu).ult (h3 s u hsu hu) fun v hv => ?_⟩
    obtain ⟨h4, h5⟩ := mem_sect.1 hv
    exact mem_sect.2 ⟨WT.cmp_mem_FinSeq he h4, hT s v h4 h5⟩

/-! ### The system of a strong embedding -/

namespace WM

variable {A α δ μ N j l' u v n m X s t : V} (h : StrongEmb A κ l' μ N j)
include h

theorem FinSeq_subset : FinSeq κ ⊆ Vs κ := fun u hu => by
  obtain ⟨n, hn, hu⟩ := mem_FinSeq.1 hu
  exact seq_mem_Vs h.lim h.omega_mem hn (hu.isFn.isFunc fun i hi =>
    ord_mem_Vs h.lim (hu.app_mem hi))

theorem nat_mem_Vs (hn : n ∈ (omega : V)) : n ∈ Vs κ := ord_mem_Vs h.lim (h.omega_sub _ hn)

theorem crit_mem_Vs : κ ∈ Vs μ := ord_mem_Vs h.card.1.1 h.κ_mem

theorem map_omega : app j omega = omega := h.app_eq_self (ord_mem_Vs h.lim h.omega_mem)

theorem mem_of_subset_FinSeq (hX : X ⊆ FinSeq κ) : X ∈ Vs μ :=
  h.mem_of_subset (Subset.trans hX (FinSeq_subset h))

/-- An ordinal `l ≤ l'` is a subset of `j(κ)`. -/
theorem subset_app (hl : l ⊆ l') : l ⊆ app j κ := by
  have h1 := h.emb.isTrans_app h.isTrans_Vs h.trans (crit_mem_Vs h) h.lim.1.1
  exact fun z hz => h1 _ h.l_mem z (hl z hz)

/-- Finite sequences in `j(V_κ)` with values in `j(κ)` belong to `j(κ^n)`. -/
theorem mem_app_pw (hu : u ∈ app j (Vs κ)) (hn : n ∈ (omega : V))
    (h1 : IsFunc u n (app j κ)) : u ∈ app j (pw κ n) := by
  have h2 := h.d0 (P := fun _ c => ∀ v, v ∈ c 0 → IsFunc v (c 1) (c 2) → v ∈ c 3) (by prove_d0')
    ![Vs κ, n, κ, pw κ n]
    (forall_vecCons h.Vsκ_mem (forall_vecCons (h.nat_mem hn) (forall_vecCons (crit_mem_Vs h)
      (forall_vecCons (mem_of_subset_FinSeq h pw_subset) forall_vecEmpty))))
    (fun v _ hv => (mem_pw_iff hn).2 hv) u hu
  refine h2 ?_
  change IsFunc u (app j n) (app j κ)
  rwa [h.map_nat hn]

theorem app_subset (hX : X ⊆ Vs κ) (hXY : X ⊆ A) (hA : A ⊆ Vs κ) : app j X ⊆ app j A := by
  have := h.isZT
  exact (h.emb.subset_iff h.isTrans_Vs h.trans (h.mem_of_subset hX) (h.mem_of_subset hA)).2 hXY

theorem mem_app_FinSeq (hu : u ∈ app j (Vs κ)) (hn : n ∈ (omega : V))
    (h1 : IsFunc u n (app j κ)) : u ∈ app j (FinSeq κ) := by
  have := h.isZT
  exact (h.emb.subset_iff h.isTrans_Vs h.trans (mem_of_subset_FinSeq h pw_subset)
    (mem_of_subset_FinSeq h (Subset.refl _))).2 pw_subset u (mem_app_pw h hu hn h1)

/-- A point `u ∈ j(κ^{<ω})` generates a `κ`-additive measure on `κ^{<ω}`. -/
theorem isMeas_der (hu : u ∈ app j (Vs κ)) (hu' : u ∈ app j (FinSeq κ)) :
    IsMeas κ (FinSeq κ) (der j (FinSeq κ) u) := by
  have h1 := isMeas_of_isCM (h.isCM_der hu) h.lim h.omega_mem
  have h2 : ∀ X, X ⊆ FinSeq κ → sep (Vs κ) (fun u => u ∈ X) = X := fun X hX =>
    SetModel.ext fun z => by
      rw [mem_sep, and_iff_right_of_imp fun hz => FinSeq_subset h z (hX z hz)]
  have h3 := h1.image (F := fun x => x) (J := FinSeq κ) (by
    rw [h2 _ (Subset.refl _)]; exact mem_der.2 ⟨FinSeq_subset h, hu'⟩)
  have h4 : img (Vs κ) (FinSeq κ) (fun x => x) (der j (Vs κ) u) = der j (FinSeq κ) u :=
    SetModel.ext fun X => by
      rw [mem_img, mem_der (Y := FinSeq κ)]
      refine and_congr_right fun hX => ?_
      rw [h2 X hX, mem_der, and_iff_right (Subset.trans hX (FinSeq_subset h))]
  rwa [h4] at h3

theorem isDim_der (hu : u ∈ app j (Vs κ)) (hn : n ∈ (omega : V)) (h1 : IsFunc u n (app j κ)) :
    IsDim κ (der j (FinSeq κ) u) n := ⟨hn, mem_der.2 ⟨pw_subset, mem_app_pw h hu hn h1⟩⟩

/-- The measure of `u` projects to the measures of the restrictions of `u`. -/
theorem projects_der (hu : u ∈ app j (Vs κ)) (hv : v ∈ app j (Vs κ)) (hn : n ∈ (omega : V))
    (hm : m ∈ (omega : V)) (h1 : IsFunc u n (app j κ)) (h2 : IsFunc v m (app j κ))
    (hmn : m ⊆ n) (hvu : v ⊆ u) :
    Projects κ (der j (FinSeq κ) u) (der j (FinSeq κ) v) := by
  have hu' := mem_app_FinSeq h hu hn h1
  have hv' := mem_app_FinSeq h hv hm h2
  refine projects_of (isMeas_der h hu hu').ult (isMeas_der h hv hv').ult (isDim_der h hu hn h1)
    (isDim_der h hv hm h2) hmn fun X hX => ?_
  obtain ⟨hX1, hX2⟩ := mem_der.1 hX
  let B : V := sep (FinSeq κ) fun w => rst w m ∈ X
  have hB : B ⊆ FinSeq κ := fun w hw => ((mem_sep).1 hw).1
  refine mem_der.2 ⟨hB, ?_⟩
  have h3 := h.d0 (P := fun _ c => ∀ w, w ∈ c 0 → ∀ w', w' ∈ c 1 → IsFn w' (c 2) →
      (∀ p, p ∈ w' → p ∈ w) → w ∈ c 3) (by prove_d0') ![FinSeq κ, X, m, B]
    (forall_vecCons (mem_of_subset_FinSeq h (Subset.refl _))
      (forall_vecCons (mem_of_subset_FinSeq h hX1)
        (forall_vecCons (h.nat_mem hm)
          (forall_vecCons (mem_of_subset_FinSeq h hB) forall_vecEmpty))))
    (fun w hw w' hw' h4 h5 => ?_) u hu' v hX2 ?_ hvu
  · exact h3
  · change IsFn w' m at h4
    change w ∈ B
    refine (mem_sep).2 ⟨hw, ?_⟩
    have h6 := isFunc_of_mem_FinSeq hw
    have h7 : m ⊆ dom w := by rw [← h4.dom_eq]; exact dom_subset_of_subset h5
    rw [← h4.eq_rst h6.isFn h7 h5]; exact hw'
  · change IsFn v (app j m)
    rw [h.map_nat hm]; exact h2.isFn

/-- **The towers of the system are countably complete.** If `f ↾ n ∈ j(A_n)` for all `n`, then the
target of `j` has a function `f : ω → j(κ)` with this property, and therefore `V` has a function
`g : ω → κ` with `g ↾ n ∈ A_n` for all `n`. -/
theorem exists_of_app {B f : V} (hf : f ∈ app j (Vs κ)) (hf' : IsFunc f omega (app j κ))
    (hf'' : ∀ n, n ∈ (omega : V) → rst f n ∈ app j (Vs κ))
    (hB : ∀ n, n ∈ (omega : V) → app B n ⊆ FinSeq κ ∧ rst f n ∈ app j (app B n)) :
    ∃ g, IsFunc g omega κ ∧ ∀ n, n ∈ (omega : V) → rst g n ∈ app B n := by
  have := h.isZT
  have hμl := h.card.1.1
  let B' : V := lam omega (app B)
  have hB' : ∀ n, n ∈ (omega : V) → app B' n = app B n := fun n hn => app_lam hn
  have hωμ : (omega : V) ∈ Vs μ := h.mem_of_mem (ord_mem_Vs h.lim h.omega_mem)
  have hB'V : B' ∈ Vs μ := isTrans_mem_Vs hμl
    (((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact mem_power.2 (hB n hn).1) :
      IsFunc B' omega (power (FinSeq κ))).1
    (prod_mem_Vs hμl hωμ (power_mem_Vs hμl (mem_of_subset_FinSeq h (Subset.refl _))))
  have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∃ g, g ∈ c 0 ∧
      IsFunc g (c 1) (c 2) ∧ ∀ n, n ∈ c 1 → ∃ w, w ∈ c 0 ∧ IsFn w n ∧ (∀ p, p ∈ w → p ∈ g) ∧
        w ∈ app (c 3) n) (by prove_d0') ![Vs κ, omega, κ, B']
    (forall_vecCons h.Vsκ_mem (forall_vecCons hωμ (forall_vecCons (crit_mem_Vs h)
      (forall_vecCons hB'V forall_vecEmpty))))).1 (by
    refine ⟨f, hf, ?_, fun n hn => ?_⟩
    · change IsFunc f (app j omega) (app j κ)
      rwa [map_omega h]
    · change n ∈ app j omega at hn
      rw [map_omega h] at hn
      refine ⟨rst f n, hf'' n hn, (hf'.rst (mem_omega_subset hn)).isFn, fun p hp => rst_subset p hp,
        ?_⟩
      have h2 := (h.emb.map_app h.isTrans_Vs h.trans hB'V (h.nat_mem hn)).2
      rw [h.map_nat hn, hB' n hn] at h2
      change rst f n ∈ app (app j B') n
      rw [← h2]
      exact (hB n hn).2)
  obtain ⟨g, -, hg, h2⟩ := h1
  refine ⟨g, hg, fun n hn => ?_⟩
  obtain ⟨w, -, hw, hwg, h3⟩ := h2 n hn
  change w ∈ app B' n at h3
  rw [hB' n hn] at h3
  rwa [← hw.eq_rst hg.isFn (mem_omega_subset hn) hwg]

omit h in
theorem app_sig (hu : u ∈ FinSeq l) : app (sig j κ l) u = der j (FinSeq κ) u := app_lam hu

omit h in
/-- **The system `Σ_{l,j}`.** If `j` is `l'`-strong for the tree `T`, `l < l'` and `κ ≤ l'`, then
the measures `Σ_{l,j}(u)` form a system with the properties `SigSys`. -/
theorem _root_.DerivedModel.sigSys_sig {T : V} (h : StrongEmb T κ l' μ N j) (hl' : IsLim l')
    (hω : omega ∈ l') (hl : l ∈ l') (hκl : κ ⊆ l') (hT : IsTr α δ T) (hα : α ⊆ κ) :
    SigSys κ l κ T T (sig j κ l) := by
  have hll : l ⊆ l' := hl'.1.1 l hl
  have hV : ∀ u n, n ∈ (omega : V) → IsFunc u n l → u ∈ Vs l' := fun u n hn hu =>
    seq_mem_Vs hl' hω hn (hu.isFn.isFunc fun i hi => ord_mem_Vs hl' (hll _ (hu.app_mem hi)))
  have hj : ∀ u n, IsFunc u n l → IsFunc u n (app j κ) := fun u n hu =>
    hu.isFn.isFunc fun i hi => subset_app h hll _ (hu.app_mem hi)
  have h0 : ∀ u, u ∈ FinSeq l → u ∈ app j (Vs κ) ∧ dom u ∈ (omega : V) ∧
      IsFunc u (dom u) (app j κ) := fun u hu =>
    ⟨h.Vs_sub _ (hV u _ (dom_mem_omega hu) (isFunc_of_mem_FinSeq hu)), dom_mem_omega hu,
      hj _ _ (isFunc_of_mem_FinSeq hu)⟩
  have h0' : ∀ u, u ∈ FinSeq l → u ∈ app j (FinSeq κ) := fun u hu =>
    mem_app_FinSeq h (h0 u hu).1 (h0 u hu).2.1 (h0 u hu).2.2
  have hM : ∀ u, u ∈ FinSeq l → IsMeas κ (FinSeq κ) (der j (FinSeq κ) u) := fun u hu =>
    isMeas_der h (h0 u hu).1 (h0' u hu)
  refine ⟨⟨(isFn_lam _).isFunc fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun s t hs ht hst => ?_⟩, fun f hf => ?_, fun s u hsu hu => ?_⟩
  · rw [app_lam hu]; exact mem_meas₁.2 ((hM u hu).isMeas₁ h.omega_mem)
  · rw [app_sig hu]; exact mem_meas.2 (hM u hu)
  · rw [app_sig hu]; exact isDim_der h (h0 u hu).1 (h0 u hu).2.1 (h0 u hu).2.2
  · rw [app_sig hs, app_sig ht]
    exact projects_der h (h0 t ht).1 (h0 s hs).1 (h0 t ht).2.1 (h0 s hs).2.1 (h0 t ht).2.2
      (h0 s hs).2.2 (dom_subset_of_subset hst) hst
  · intro B hB
    have hr : ∀ n, n ∈ (omega : V) → rst f n ∈ FinSeq l := fun n hn => hf.rst_mem_FinSeq hn
    have hfV : f ∈ Vs l' := isTrans_mem_Vs hl' hf.1
      (prod_mem_Vs hl' (ord_mem_Vs hl' hω) (ord_mem_Vs hl' hl))
    obtain ⟨g, hg, h1⟩ := exists_of_app h (h.Vs_sub _ hfV) (hj f _ hf)
      (fun n hn => (h0 _ (hr n hn)).1) fun n hn => by
        have h2 := hB n hn
        rw [app_twr hn, app_sig (hr n hn)] at h2
        exact mem_der.1 h2
    exact ⟨g, hg.isFn, h1⟩
  · rw [app_sig hu]
    refine mem_der.2 ⟨sect_subset, ?_⟩
    have hs : s ∈ Vs κ := by
      obtain ⟨h1, -, -⟩ := hT.of_mem hsu
      have h2 := isFunc_of_mem_FinSeq h1
      exact FinSeq_subset h _ (mem_FinSeq.2 ⟨dom s, dom_mem_omega h1,
        h2.isFn.isFunc fun i hi => hα _ (h2.app_mem hi)⟩)
    have hTκ : T ∩ Vs κ ⊆ Vs κ := fun z hz => (mem_inter.1 hz).2
    have h1 := h.d0 (P := fun _ c => ∀ v, v ∈ c 0 → opair (c 1) v ∈ c 2 → v ∈ c 3)
      (by prove_d0') ![FinSeq κ, s, T ∩ Vs κ, sect κ T s]
      (forall_vecCons (mem_of_subset_FinSeq h (Subset.refl _)) (forall_vecCons (h.mem_of_mem hs)
        (forall_vecCons (h.mem_of_subset hTκ)
          (forall_vecCons (mem_of_subset_FinSeq h sect_subset) forall_vecEmpty))))
      (fun v hv h2 => mem_sect.2 ⟨hv, (mem_inter.1 h2).1⟩) u (h0' u hu)
    refine h1 ?_
    change opair (app j s) u ∈ app j (T ∩ Vs κ)
    rw [h.app_eq_self hs]
    have h2 : opair s u ∈ T ∩ Vs l' := mem_inter.2 ⟨hsu, opair_mem_Vs hl' (by
      obtain ⟨h1, -, -⟩ := hT.of_mem hsu
      have h2 := isFunc_of_mem_FinSeq h1
      exact seq_mem_Vs hl' hω (dom_mem_omega h1) (h2.isFn.isFunc fun i hi =>
        ord_mem_Vs hl' (hκl _ (hα _ (h2.app_mem hi)))))
      (hV u _ (dom_mem_omega hu) (isFunc_of_mem_FinSeq hu))⟩
    rw [← h.agree] at h2
    exact (mem_inter.1 h2).1

end WM

end ZFC

end DerivedModel
