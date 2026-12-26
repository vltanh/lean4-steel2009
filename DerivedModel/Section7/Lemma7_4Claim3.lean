module

public import DerivedModel.Section7.Lemma7_4Rank

/-!
# Lemma 7.4, Case 2: Claim 3

Claim 3 in the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem* (p. 313 to 314): for
the generic embeddings `i_G : N[g] → Ult(N[g], G)` of Lemma 7.6 with `γ₀` in the well-founded part,
`i_G(Hom_{<λ}^{N[g]}) = Hom*`. Here the model `V` stands for `N[g]`.

* `InPart`: the hypotheses on the ultrapower `Ult(V, G)`, its well-founded part up to `α` and the
  collapse `e` of this part.
* `InPart.wLe_iff`: the ultrapower and the derived model agree on the Wadge order of `Hom*`.
* `InPart.rank_eq`: they agree on the Wadge ranks of the sets in `Hom*`, if these ranks are below
  `α`.
* `InPart.exists_segW`: if `i_G(Hom_{<l}) ≠ Hom*`, then `Hom* = {A : A <_w C}` for some
  `C ∈ i_G(Hom_{<l})`.
* `InPart.exists_witness`: if a family `P` of the ultrapower is `Hom*`, then the ultrapower has a
  `φ`-witness in `L(ℝ, P)`.
* `exists_inPart`: Lemma 7.6 gives such an ultrapower for every level of `L(ℝ*, Hom*)`.
* `claim7_4_3`: Claim 3.
* `Case2.exists_witness_inL`: the model `V` has a `φ`-witness for `A` in `L(ℝ, Hom_{<l})`, by Lemma
  7.6. This is the first step of the proof of Claim 4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {H : Generic (levyCol l)}
  {ℍ : ForcingNotion H.Ext} {K : Generic ℍ} {g : K.Ext} {G : TowerUF V} {F : V → G.Ult}
  {e : EndEmb (setSub (Vs (F α))) K.Ext} {φ : (LP 2).BoundedFormula Empty 0}

/-- **The hypotheses of Claim 3 on the ultrapower.** The reals of `Ult(V, G)` are those of `ℝ*`, the
ordinals up to the limit ordinal `α` are in the well-founded part, and `e` is the collapse of the
elements of rank below `α`. -/
structure InPart (l α : V) (K : Generic ℍ) (g : K.Ext) (G : TowerUF V) (F : V → G.Ult)
    (e : EndEmb (setSub (Vs (F α))) K.Ext) : Prop where
  tower : TowerReals G l (K.chkEmb.comp H.chkEmb) g (K.chkEmb (Rstar H))
  init : HasInitial G (K.chkEmb.comp H.chkEmb) α F
  lim : IsLim α
  omega_mem : omega ∈ α
  col : ∀ β, β ∈ α → ∀ d : setSub (Vs (F α)), (d : G.Ult) = F β → e d = K.chkEmb (H.chkEmb β)

/-- The set `D` of reals of the ultrapower is the set `A` of the derived model. -/
def RepD (K : Generic ℍ) (G : TowerUF V) (D : G.Ult) (A : DerivedM H) : Prop :=
  SetOf G (K.chkEmb.comp H.chkEmb) D (K.chkEmb (A : H.Ext))

/-- The embedding of the derived model in the outer model. -/
noncomputable def dEmb (K : Generic ℍ) : EndEmb (DerivedM H) K.Ext :=
  K.chkEmb.comp (InL.emb (opair (Rstar H) (Homstar H)))

namespace InPart

variable (h : InPart l α K g G F e) (hl : IsLimWoodin l)

include h

omit [Countable V] in
theorem isLim_F : IsLim (F α) := h.init.isLim_F h.lim (mem_succ.2 (.inr rfl)) h.lim

omit [Countable V] in
theorem Rl_mem : Rl G.Ult ∈ Vs (F α) := h.init.Rl_mem_Vs h.lim h.omega_mem

omit [Countable V] in
/-- The sets of reals of the ultrapower are in the well-founded part. -/
theorem mem_of_subset {D : G.Ult} (hD : D ⊆ Rl G.Ult) : D ∈ Vs (F α) := isTrans_mem_Vs h.isLim_F hD h.Rl_mem

omit [Countable V] in
/-- The collapse of a set of reals. -/
theorem col_set {d : setSub (Vs (F α))} {A : DerivedM H} (hd : RepD K G (d : G.Ult) A) : e d = dEmb K A :=
  h.init.collapse_set h.col h.lim h.omega_mem hd

include hl

omit [Countable V] in
/-- The collapse of the set of the reals. -/
theorem col_Rl {d : setSub (Vs (F α))} (hd : (d : G.Ult) = Rl G.Ult) : e d = K.chkEmb (Rstar H) := by
  refine h.init.collapse_set h.col h.lim h.omega_mem (hd ▸ ⟨fun _ h => h, fun x hx => ?_, fun d x hx =>
    ⟨fun _ => (h.tower.realOf_iff x hx.2.1).1 ⟨d, hx⟩, fun _ => hx.1⟩⟩)
  obtain ⟨y, hy, rfl⟩ := K.chkEmb.mem_map.1 hx
  exact (h.tower.realOf_iff _ (K.chkEmb.mem_Rl_iff.2 ((mem_Rstar hl.1.1 H).1 hy).1)).2 hx

omit h in
theorem dEmb_Rl : dEmb K (Rl (DerivedM H)) = K.chkEmb (Rstar H) := congrArg K.chkEmb (coe_Rl_derivedM hl H)

/-- **The Wadge order.** The ultrapower and the derived model agree on the Wadge order of the sets
of reals that they have in common. -/
theorem wLe_iff {D D' : G.Ult} {A A' : DerivedM H} (hD : RepD K G D A) (hD' : RepD K G D' A')
    (hA : A ⊆ Rl (DerivedM H)) (hA' : A' ⊆ Rl (DerivedM H)) : WLe D D' ↔ WLe A A' := by
  let e₁ := setEmb (isTrans_Vs h.isLim_F.1)
  let o : setSub (Vs (F α)) := ⟨F omega, ord_mem_Vs h.isLim_F (h.init.mem_F (mem_succ.2 (.inr rfl)) h.omega_mem)⟩
  let R : setSub (Vs (F α)) := ⟨_, h.Rl_mem⟩
  let d : setSub (Vs (F α)) := ⟨D, h.mem_of_subset hD.1⟩
  let d' : setSub (Vs (F α)) := ⟨D', h.mem_of_subset hD'.1⟩
  have hR : e R = dEmb K (Rl (DerivedM H)) := (h.col_Rl hl rfl).trans (dEmb_Rl hl).symm
  have h1 := wLeV_span (e₁ := e₁) (e₂ := e) (o := o) (R := R) (A := d) (B := d')
    (h.init.F_omega h.lim h.omega_mem) rfl (fun x hx => by
      rw [hR] at hx
      obtain ⟨y, hy, rfl⟩ := (dEmb K).mem_map.1 hx
      exact (dEmb K).mem_Rl_iff.2 hy) fun u hu => ⟨⟨u, h.mem_of_subset hu⟩, rfl⟩
  rw [hR, h.col_set (d := d) hD, h.col_set (d := d') hD'] at h1
  refine (wLeV_iff hD.1 hD'.1).symm.trans (h1.trans ?_)
  exact ((D1.wLeV (n := 3) (.var 0) (.var 1) (.var 2)).endEmb_iff (dEmb K) ![Rl _, A, A']).trans (wLeV_iff hA hA')

/-- The sets in `Hom*` are sets of the ultrapower in `i_G(Hom_{<l})`. -/
theorem exists_repD {A : DerivedM H} (hA : A ∈ homD H) : ∃ D, D ∈ G.j (HomLt l omega) ∧ RepD K G D A :=
  h.tower.homstar_subset hl (mem_homD.1 hA)

theorem mem_of_repD {A : DerivedM H} (hA : A ∈ homD H) {D : G.Ult} (hD : RepD K G D A) : D ∈ G.j (HomLt l omega) := by
  obtain ⟨D', h1, h2⟩ := h.exists_repD hl hA
  exact h.tower.setOf_unique h2 hD ▸ h1

/-- The family `Hom*` is an initial segment of `i_G(Hom_{<l})`. -/
theorem exists_of_wLe {A : DerivedM H} (hA : A ∈ homD H) {D D' : G.Ult} (hD : RepD K G D A)
    (hD' : D' ∈ G.j (HomLt l omega)) (h1 : WLe D' D) : ∃ A' : DerivedM H, A' ∈ homD H ∧ RepD K G D' A' := by
  obtain ⟨A', hA', h2⟩ := h.tower.homstar_initial hl (mem_homD.1 hA) hD hD' h1
  exact ⟨⟨A', (inL_right _ _).mem hA'⟩, mem_homD.2 hA', h2⟩

/-- **The Wadge ranks.** Let `ρ` be the rank function of `Hom_{<l}` in `V`, and `τ` the one of
`Hom*` in the derived model, with the height `θ₀ ∈ α`. The rank of a set in `Hom*` is the same for
`i_G(ρ)` and for `τ`. -/
theorem rank_eq {ρ θ₀ : V} {τ θ : DerivedM H} (hρ : WFam (G.j (HomLt l omega)) (G.j ρ)) (hτ : WFam (homD H) τ)
    (hθ : ∀ A, A ∈ homD H → app τ A ∈ θ) (hθ₀ : dEmb K θ = K.chkEmb (H.chkEmb θ₀)) (hθα : θ₀ ∈ α)
    {A : DerivedM H} (hA : A ∈ homD H) {D : G.Ult} (hD : RepD K G D A) {γ : V}
    (hγ : dEmb K (app τ A) = K.chkEmb (H.chkEmb γ)) : app (G.j ρ) D = F γ := by
  have hFl := h.isLim_F
  have hαα : α ∈ succ α := mem_succ.2 (.inr rfl)
  have hV : ∀ {n}, n ∈ α → F n ∈ Vs (F α) := fun hn => ord_mem_Vs hFl (h.init.mem_F hαα hn)
  have hθV : ∀ {n}, n ∈ θ₀ → n ∈ α := fun hn => h.lim.1.trans hn hθα
  -- the graph of the rank function below `θ₀`
  obtain ⟨r₀, hr₀, hr₀V⟩ : ∃ r₀ : G.Ult, (∀ D x, opair D x ∈ r₀ ↔ (D ∈ G.j (HomLt l omega) ∧ x ∈ F θ₀) ∧
      x = app (G.j ρ) D) ∧ r₀ ∈ Vs (F α) := by
    refine ⟨sep (prod (G.j (HomLt l omega)) (F θ₀)) fun p => psnd p = app (G.j ρ) (pfst p), fun D x => ?_, ?_⟩
    · rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    · refine isTrans_mem_Vs hFl (fun p hp => ((mem_sep).1 hp).1) (prod_mem_Vs hFl ?_ (hV hθα))
      exact isTrans_mem_Vs hFl (fun D hD => mem_power.2 (hρ.sub D hD)) (power_mem_Vs hFl h.Rl_mem)
  let r : setSub (Vs (F α)) := ⟨r₀, hr₀V⟩
  have key : ∀ {A : DerivedM H} {D : G.Ult} {γ : V}, RepD K G D A → γ ∈ α →
      (opair (dEmb K A) (K.chkEmb (H.chkEmb γ)) ∈ e r ↔ opair D (F γ) ∈ r₀) := fun {A D γ} hD hγ => by
    let d : setSub (Vs (F α)) := ⟨D, h.mem_of_subset hD.1⟩
    let c : setSub (Vs (F α)) := ⟨F γ, hV hγ⟩
    obtain ⟨z, h1, h2⟩ := h.init.collapse_opair (e := e) h.lim (x := d) (y := c)
    rw [h.col_set (d := d) hD, h.col γ hγ c rfl] at h2
    rw [← h2, e.mem_iff, ← SetModel.coe_mem_coe, h1]
  -- the induction on the rank
  have hind : ∀ x : K.Ext, ∀ a, a ∈ dEmb K (homD H) → app (dEmb K τ) a = x → opair a x ∈ e r := by
    refine fun x => mem_induction (P := fun x => ∀ a, a ∈ dEmb K (homD H) → app (dEmb K τ) a = x → opair a x ∈ e r)
      (by prove_def) (fun x ih a ha hx => ?_) x
    obtain ⟨A, hA, rfl⟩ := (dEmb K).mem_map.1 ha
    rw [← (dEmb K).map_app] at hx
    have h1 : x ∈ K.chkEmb (H.chkEmb θ₀) := by rw [← hx, ← hθ₀]; exact (dEmb K).mem_iff.2 (hθ A hA)
    obtain ⟨y, hy, rfl⟩ := K.chkEmb.mem_map.1 h1
    obtain ⟨γ, hγ, rfl⟩ := H.chkEmb.mem_map.1 hy
    have hγα := hθV hγ
    obtain ⟨D, hD, hDA⟩ := h.exists_repD hl hA
    have hAR := hτ.sub A hA
    have ih' : ∀ {A' : DerivedM H} {D' : G.Ult} {γ' : V}, A' ∈ homD H → RepD K G D' A' → γ' ∈ γ →
        dEmb K (app τ A') = K.chkEmb (H.chkEmb γ') → F γ' = app (G.j ρ) D' := fun {A' D' γ'} hA' hD' hγ' h2 => by
      have h3 := ih _ (K.chkEmb.mem_iff.2 (H.chkEmb.mem_iff.2 hγ')) (dEmb K A') ((dEmb K).mem_iff.2 hA')
        (by rw [← (dEmb K).map_app, h2])
      exact ((hr₀ _ _).1 ((key hD' (h.lim.1.trans hγ' hγα)).1 h3)).2
    refine (key hDA hγα).2 ((hr₀ _ _).2 ⟨⟨hD, h.init.mem_F (mem_succ.2 (.inl hθα)) hγ⟩, ?_⟩)
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨γ', hγ', rfl⟩ := (h.init.mem_iff γ (mem_succ.2 (.inl hγα)) z).1 hz
      have h2 : K.chkEmb (H.chkEmb γ') ∈ dEmb K (app τ A) := by
        rw [hx]; exact K.chkEmb.mem_iff.2 (H.chkEmb.mem_iff.2 hγ')
      obtain ⟨w, hw, h3⟩ := (dEmb K).mem_map.1 h2
      obtain ⟨A', hA', h4, rfl⟩ := (hτ.rk A hA w).1 hw
      obtain ⟨D', hD', hDA'⟩ := h.exists_repD hl hA'
      rw [ih' hA' hDA' hγ' h3.symm]
      exact (hρ.rk D hD _).2 ⟨D', hD', fun h5 => h4 ((h.wLe_iff hl hDA hDA' hAR (hτ.sub _ hA')).1 h5), rfl⟩
    · obtain ⟨D', hD', h4, rfl⟩ := (hρ.rk D hD z).1 hz
      obtain ⟨A', hA', hDA'⟩ := h.exists_of_wLe hl hA hDA hD' ((hρ.total _ hD _ hD').resolve_left h4)
      have h5 : app τ A' ∈ app τ A := (hτ.rk A hA _).2
        ⟨A', hA', fun h6 => h4 ((h.wLe_iff hl hDA hDA' hAR (hτ.sub _ hA')).2 h6), rfl⟩
      have h6 := (dEmb K).mem_iff.2 h5
      rw [hx] at h6
      obtain ⟨y', hy', h7⟩ := K.chkEmb.mem_map.1 h6
      obtain ⟨γ', hγ', rfl⟩ := H.chkEmb.mem_map.1 hy'
      rw [← ih' hA' hDA' hγ' h7]
      exact h.init.mem_F (mem_succ.2 (.inl hγα)) hγ'
  have h1 := hind _ (dEmb K A) ((dEmb K).mem_iff.2 hA) ((dEmb K).map_app _ _).symm
  rw [hγ] at h1
  have hγθ : γ ∈ θ₀ := by
    have h2 := (dEmb K).mem_iff.2 (hθ A hA)
    rw [hγ, hθ₀] at h2
    exact H.chkEmb.mem_iff.1 (K.chkEmb.mem_iff.1 h2)
  exact ((hr₀ _ _).1 ((key hD (hθV hγθ)).1 h1)).2.symm

/-- **The least set outside `Hom*`.** Suppose that the Wadge ranks of the sets in `Hom*` are below
`α`. If `i_G(Hom_{<l})` has a set that is not in `Hom*`, then it has a least one, `C`, and
`Hom* = {A : A <_w C}` in the ultrapower. This is the point where the paper uses the clause
`|A|_w < γ₀`, `A ∈ Hom*`, of the definition of `γ₀`. -/
theorem exists_segW {ρ θ₀ : V} {τ θ : DerivedM H} (hρ : WFam (G.j (HomLt l omega)) (G.j ρ)) (hτ : WFam (homD H) τ)
    (hθ : ∀ z, z ∈ θ ↔ ∃ A, A ∈ homD H ∧ z = app τ A) (hθ₀ : dEmb K θ = K.chkEmb (H.chkEmb θ₀)) (hθα : θ₀ ∈ α)
    {D : G.Ult} (hD : D ∈ G.j (HomLt l omega)) (hD' : ∀ A : DerivedM H, A ∈ homD H → ¬ RepD K G D A) :
    ∃ C, C ∈ G.j (HomLt l omega) ∧ ∀ D, D ∈ segW C ↔ ∃ A : DerivedM H, A ∈ homD H ∧ RepD K G D A := by
  have hθ' : ∀ A, A ∈ homD H → app τ A ∈ θ := fun A hA => (hθ _).2 ⟨A, hA, rfl⟩
  have hrank : ∀ A : DerivedM H, A ∈ homD H → ∃ γ, γ ∈ θ₀ ∧ dEmb K (app τ A) = K.chkEmb (H.chkEmb γ) := fun A hA => by
    have h1 := (dEmb K).mem_iff.2 (hθ' A hA)
    rw [hθ₀] at h1
    obtain ⟨y, hy, h2⟩ := K.chkEmb.mem_map.1 h1
    obtain ⟨γ, hγ, rfl⟩ := H.chkEmb.mem_map.1 hy
    exact ⟨γ, hγ, h2⟩
  -- the ranks of the sets outside `Hom*` are at least `θ₀`
  have hout : ∀ D, D ∈ G.j (HomLt l omega) → (∀ A : DerivedM H, A ∈ homD H → ¬ RepD K G D A) →
      F θ₀ ⊆ app (G.j ρ) D := fun D hD hD' z hz => by
    obtain ⟨γ, hγ, rfl⟩ := (h.init.mem_iff θ₀ (mem_succ.2 (.inl hθα)) z).1 hz
    have h1 : K.chkEmb (H.chkEmb γ) ∈ dEmb K θ := hθ₀ ▸ K.chkEmb.mem_iff.2 (H.chkEmb.mem_iff.2 hγ)
    obtain ⟨w, hw, h2⟩ := (dEmb K).mem_map.1 h1
    obtain ⟨A, hA, rfl⟩ := (hθ w).1 hw
    obtain ⟨E, hE, hEA⟩ := h.exists_repD hl hA
    rw [← h.rank_eq hl hρ hτ hθ' hθ₀ hθα hA hEA h2.symm]
    refine (hρ.rk D hD _).2 ⟨E, hE, fun h3 => ?_, rfl⟩
    obtain ⟨A', hA', h4⟩ := h.exists_of_wLe hl hA hEA hD h3
    exact hD' A' hA' h4
  obtain ⟨S, hS⟩ : ∃ S : G.Ult, ∀ D, D ∈ S ↔ D ∈ G.j (HomLt l omega) ∧ F θ₀ ⊆ app (G.j ρ) D :=
    ⟨sep (G.j (HomLt l omega)) fun D => F θ₀ ⊆ app (G.j ρ) D, fun D => mem_sep⟩
  obtain ⟨C, hC, hmin⟩ := hρ.exists_min (S := S) (fun D hD => ((hS D).1 hD).1) ⟨D, (hS D).2 ⟨hD, hout D hD hD'⟩⟩
  obtain ⟨hCH, hCθ⟩ := (hS C).1 hC
  -- the set `C` is not in `Hom*`
  have hCout : ∀ A : DerivedM H, A ∈ homD H → ¬ RepD K G C A := fun A hA hCA => by
    obtain ⟨γ, hγ, h1⟩ := hrank A hA
    have h2 := h.rank_eq hl hρ hτ hθ' hθ₀ hθα hA hCA h1
    have h3 := h.init.mem_F (mem_succ.2 (.inl hθα)) hγ
    exact mem_irrefl _ (h2 ▸ hCθ _ h3)
  refine ⟨C, hCH, fun D => mem_segW.trans ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨A, hA, hDA⟩ => ?_⟩⟩
  · have hDH := hρ.down C hCH D h1
    by_contra h3
    exact h2 (hmin D ((hS D).2 ⟨hDH, hout D hDH fun A hA h4 => h3 ⟨A, hA, h4⟩⟩))
  · have h1 : ¬ WLe C D := fun h1 => let ⟨A', hA', h2⟩ := h.exists_of_wLe hl hA hDA hCH h1; hCout A' hA' h2
    exact ⟨(hρ.total C hCH D (h.mem_of_repD hl hA hDA)).resolve_left h1, h1⟩

/-- The collapse of the family `Hom*` of the ultrapower. -/
theorem col_family {P : setSub (Vs (F α))} (hP : ∀ D, D ∈ (P : G.Ult) ↔ ∃ A : DerivedM H, A ∈ homD H ∧ RepD K G D A) :
    e P = dEmb K (homD H) := by
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := e.mem_map.1 hx
    obtain ⟨A, hA, h1⟩ := (hP d).1 (SetModel.coe_mem_coe.2 hd)
    rw [h.col_set h1]; exact (dEmb K).mem_iff.2 hA
  · obtain ⟨A, hA, rfl⟩ := (dEmb K).mem_map.1 hx
    obtain ⟨D, hD, hDA⟩ := h.exists_repD hl hA
    let d : setSub (Vs (F α)) := ⟨D, h.mem_of_subset hDA.1⟩
    rw [← h.col_set (d := d) hDA]
    exact e.mem_iff.2 (SetModel.coe_mem_coe.1 ((hP D).2 ⟨A, hA, hDA⟩))

omit [Countable V] hl in
/-- Families of sets of reals of the ultrapower are in the well-founded part. -/
theorem mem_of_family {P : G.Ult} (hP : ∀ D, D ∈ P → D ⊆ Rl G.Ult) : P ∈ Vs (F α) :=
  isTrans_mem_Vs h.isLim_F (fun D hD => mem_power.2 (hP D hD)) (power_mem_Vs h.isLim_F h.Rl_mem)

/-- **The `φ`-witness in the ultrapower.** Let the family `P` of the ultrapower be `Hom*`, and let
the level `γ₀` of `L(ℝ*, Hom*)` have a `φ`-witness for `A'`, where the ordinals up to the rank of
this level are in the well-founded part. Since the levels up to `γ₀` are computed correctly in the
ultrapower, it has a `φ`-witness in `L(ℝ, P)`. -/
theorem exists_witness {P E : G.Ult} (hP : ∀ D, D ∈ P ↔ ∃ A : DerivedM H, A ∈ homD H ∧ RepD K G D A) {γ₀ : V}
    (hγ₀ : γ₀ ∈ α) {β B A' : DerivedM H} (hβ : dEmb K β = K.chkEmb (H.chkEmb γ₀))
    (hα : dEmb K (rk (Lv (opair (Rl (DerivedM H)) (homD H)) β)) ∈ K.chkEmb (H.chkEmb α))
    (hB : B ∈ Lv (opair (Rl (DerivedM H)) (homD H)) β) (hBR : B ⊆ Rl (DerivedM H)) (hA' : A' ⊆ Rl (DerivedM H))
    (hφ : HCSat ![A', B] φ ![]) (hE : RepD K G E A') :
    ∃ b, b ⊆ Rl G.Ult ∧ InL (opair (Rl G.Ult) P) b ∧ HCSat ![E, b] φ ![] := by
  have hFl := h.isLim_F
  let e₁ := setEmb (isTrans_Vs hFl.1)
  let o : setSub (Vs (F α)) := ⟨F omega, ord_mem_Vs hFl (h.init.mem_F (mem_succ.2 (.inr rfl)) h.omega_mem)⟩
  let R : setSub (Vs (F α)) := ⟨_, h.Rl_mem⟩
  let E₀ : setSub (Vs (F α)) := ⟨E, h.mem_of_subset hE.1⟩
  have hR : e R = dEmb K (Rl (DerivedM H)) := (h.col_Rl hl rfl).trans (dEmb_Rl hl).symm
  -- the collapse of `P` is `Hom*`
  let P₀ : setSub (Vs (F α)) := ⟨P, h.mem_of_family fun D hD => let ⟨_, _, h1⟩ := (hP D).1 hD; h1.1⟩
  have hP₀ : e P₀ = dEmb K (homD H) := h.col_family hl hP
  obtain ⟨X, hX, hX'⟩ := h.init.collapse_opair (e := e) h.lim (x := R) (y := P₀)
  rw [hR, hP₀, ← (dEmb K).map_opair] at hX'
  have hrk : rk (Lv (e X) (K.chkEmb.comp H.chkEmb γ₀)) ∈ K.chkEmb.comp H.chkEmb α := by
    have hβ' : dEmb K β = K.chkEmb.comp H.chkEmb γ₀ := hβ
    rw [hX', ← hβ', ← (dEmb K).map_Lv, ← (dEmb K).map_rk]; exact hα
  have hγγ : γ₀ ∈ succ γ₀ := mem_succ.2 (.inr rfl)
  let Q : setSub (Vs (F α)) := ⟨_, h.init.lv_mem h.tower.mem_iff h.col h.lim h.omega_mem hγ₀ hrk hγγ⟩
  have hQ : e Q = dEmb K (Lv (opair (Rl (DerivedM H)) (homD H)) β) := by
    rw [h.init.collapse_lv h.tower.mem_iff h.col h.lim h.omega_mem hγ₀ hrk hγγ (Q := Q) rfl, hX', (dEmb K).map_Lv, hβ]
    rfl
  have h1 := (dEmb K).mem_iff.2 hB
  rw [← hQ] at h1
  obtain ⟨b, hb, hbB⟩ := e.mem_map.1 h1
  have hbR : (b : G.Ult) ⊆ Rl G.Ult := by
    have h2 := (dEmb K).subset_iff.2 hBR
    rw [← hR, hbB] at h2
    exact e₁.subset_iff.2 (e.subset_iff.1 h2)
  refine ⟨b, hbR, ⟨F γ₀, h.init.isOrd_F h.lim.1 (mem_succ.2 (.inl hγ₀)), ?_⟩, ?_⟩
  · have h2 : (b : G.Ult) ∈ Lv (X : G.Ult) (F γ₀) := SetModel.coe_mem_coe.2 hb
    rwa [hX] at h2
  · refine (witV_iff hE.1 hbR).1 ?_
    refine (witV_span (e₁ := e₁) (e₂ := e) (o := o) (R := R) (A := E₀) (B := b)
      (h.init.F_omega h.lim h.omega_mem) rfl (fun x hx => ?_) fun u hu => ⟨⟨u, h.mem_of_subset hu⟩, rfl⟩).2 ?_
    · rw [hR] at hx
      obtain ⟨y, hy, rfl⟩ := (dEmb K).mem_map.1 hx
      exact (dEmb K).mem_Rl_iff.2 hy
    · rw [hR, h.col_set (d := E₀) hE, ← hbB]
      exact ((D1.witV φ (n := 3) (.var 0) (.var 1) (.var 2)).endEmb_iff (dEmb K) ![Rl _, A', B]).2
        ((witV_iff hA' hBR).2 hφ)

end InPart

/-- One formula defines, in all models, that `B` is a `φ`-witness for `A`. -/
theorem up_witV_Rl (φ : (LP 2).BoundedFormula Empty 0) {n : ℕ} {f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁)
    (h₂ : UT f₂) : UP fun M c => WitV φ (Rl M) (f₁ M c) (f₂ M c) :=
  (D1.witV φ (n := 3) (.var 0) (.var 1) (.var 2)).pos.up.subst (t := ![fun M _ => Rl M, f₁, f₂]) fun i => by
    fin_cases i
    exacts [(by prove_up : UT fun M (_ : Fin n → M) => Rl M), h₁, h₂]

/-- **The elementarity of the generic embedding** at the end of the proofs of Claims 3 and 4. Under
the hypothesis of Case 2 for `A*`, there are no `C ∈ i_G(Hom_{<l})` and `φ`-witness for `i_G(A)` in
`L(ℝ, {B : B <_w C})` in the ultrapower. -/
theorem Case2.no_witness_ult (hl : IsLimWoodin l) {A' : DerivedM H} (h : Case2 φ A') {A : V} (hA : IsBStar H A A')
    (G : TowerUF V) {C b : G.Ult} (hC : C ∈ G.j (HomLt l omega)) (hi : InL (opair (Rl G.Ult) (segW C)) b)
    (hb : b ⊆ Rl G.Ult) : ¬ HCSat ![G.j A, b] φ ![] := by
  intro h1
  have hAR : A ⊆ Rl V := (mem_HomLt.1 (mem_HomLt_of_isBStar hl hA)).1
  have hAR' : G.j A ⊆ Rl G.Ult := (up_j_iff (P := fun _ c => c 0 ⊆ Rl _) (by prove_up) G ![A]).2 hAR
  have hU : UP.{u} fun M (c : Fin 2 → M) => ∃ C, C ∈ c 0 ∧ ∃ b, InL (opair (Rl M) (segW C)) b ∧ b ⊆ Rl M ∧
      WitV φ (Rl M) (c 1) b := by
    have h2 : UT.{u} fun M (c : Fin 4 → M) => segW (c 2) := by unfold segW; prove_up
    have h3 : UP.{u} fun M (c : Fin 4 → M) => InL (opair (Rl M) (segW (c 2))) (c 3) := by prove_up
    exact .ex (.and (.mem (.var _) (.var _)) (.ex (.and h3 (.and (by prove_up) (up_witV_Rl φ (.var _) (.var _))))))
  obtain ⟨C, hC, b, h2, h3, h4⟩ := (up_j_iff hU G ![HomLt l omega, A]).1
    ⟨C, hC, b, hi, hb, (witV_iff hAR' hb).2 h1⟩
  exact h.no_witness hl hA hC h2 h3 ((witV_iff hAR h3).1 h4)

/-! ### Claim 3 -/

/-- The properties of the ordinal `γ₀` of the paper (p. 313): the level `L_β(ℝ*, Hom*)` has a
`φ`-witness for `A'`, and the Wadge ranks of the sets in `Hom*` are below `β`. The paper takes the
least such ordinal; this is not used. -/
structure IsGam0 (φ : (LP 2).BoundedFormula Empty 0) (A' β : DerivedM H) : Prop where
  isOrd : IsOrd β
  wit : ∃ B : DerivedM H, B ∈ Lv (opair (Rl (DerivedM H)) (homD H)) β ∧ B ⊆ Rl (DerivedM H) ∧ HCSat ![A', B] φ ![]
  rk : ∃ τ, WFam (homD H) τ ∧ ∀ A, A ∈ homD H → app τ A ∈ β

theorem Case2.exists_isGam0 (hl : IsLimWoodin l) {A' : DerivedM H} (h : Case2 φ A') : ∃ β, IsGam0 φ A' β := by
  obtain ⟨B, hB, h1⟩ := h.wit
  obtain ⟨β, hβ, h2⟩ := inL_homD hl B
  obtain ⟨τ, hτ⟩ := exists_wFam_Homstar hl H
  obtain ⟨θ, hθ, h3⟩ := hτ.exists_height
  exact ⟨β ∪ θ, hβ.union hθ, ⟨B, Lv_mono (fun z hz => mem_union.2 (.inl hz)) _ h2, hB, h1⟩, τ, hτ, fun A hA =>
    mem_union.2 (.inr ((h3 _).2 ⟨A, hA, rfl⟩))⟩

/-- **The least set outside `Hom*`, for `γ₀`.** Let `γ₀` be in the well-founded part. If
`i_G(Hom_{<l})` has a set that is not in `Hom*`, then `Hom* = {A : A <_w C}` in the ultrapower for
some `C ∈ i_G(Hom_{<l})`, because the Wadge ranks of the sets in `Hom*` are below `γ₀`. -/
theorem IsGam0.exists_segW (hl : IsLimWoodin l) {A' β : DerivedM H} (hβ : IsGam0 φ A' β) (h : InPart l α K g G F e)
    {γ₀ : V} (hγ₀ : γ₀ ∈ α) (hβγ : dEmb K β = K.chkEmb (H.chkEmb γ₀)) {D : G.Ult} (hD : D ∈ G.j (HomLt l omega))
    (hD' : ∀ A : DerivedM H, A ∈ homD H → ¬ RepD K G D A) :
    ∃ C, C ∈ G.j (HomLt l omega) ∧ ∀ D, D ∈ segW C ↔ ∃ A : DerivedM H, A ∈ homD H ∧ RepD K G D A := by
  obtain ⟨ρ, hρ⟩ := exists_wFam_HomLt hl
  have hρ' : WFam (G.j (HomLt l omega)) (G.j ρ) := (up_j_iff up_wFam G ![HomLt l omega, ρ]).2 hρ
  obtain ⟨τ, hτ, hτβ⟩ := hβ.rk
  obtain ⟨θ, hθ, h1⟩ := hτ.exists_height
  -- the ordinal `θ` is in the well-founded part
  obtain ⟨y, hy⟩ := K.exists_eq_chk_of_isOrd ((dEmb K).isOrd_iff.2 hθ)
  obtain ⟨θ₀, rfl⟩ := H.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 (hy ▸ (dEmb K).isOrd_iff.2 hθ))
  have hθγ : θ₀ ⊆ γ₀ := by
    have h2 : dEmb K θ ⊆ dEmb K β := (dEmb K).subset_iff.2 fun z hz => by
      obtain ⟨B, hB, rfl⟩ := (h1 z).1 hz
      exact hτβ B hB
    rw [hβγ, ← hy] at h2
    exact H.chkEmb.subset_iff.1 (K.chkEmb.subset_iff.1 h2)
  have hθO : IsOrd θ₀ := H.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 (hy ▸ (dEmb K).isOrd_iff.2 hθ))
  exact h.exists_segW hl hρ' hτ h1 hy.symm (hθO.mem_of_subset_of_mem h.lim.1 hθγ hγ₀) hD hD'

/-- **The ultrapower of Lemma 7.6 for a level of `L(ℝ*, Hom*)`.** For an ordinal `β` of the derived
model there is an ultrapower as in `InPart` whose well-founded part contains `β` and the rank of the
level `L_β(ℝ*, Hom*)`. -/
theorem exists_inPart (hl : IsLimWoodin l) (H : Generic (levyCol l)) {β : DerivedM H} (hβ : IsOrd β) :
    ∃ (ℍ : ForcingNotion H.Ext) (K : Generic ℍ) (g : K.Ext) (G : TowerUF V) (α γ₀ : V) (F : V → G.Ult)
      (e : EndEmb (setSub (Vs (F α))) K.Ext), InPart l α K g G F e ∧ γ₀ ∈ α ∧ dEmb K β = K.chkEmb (H.chkEmb γ₀) ∧
        dEmb K (rk (Lv (opair (Rl (DerivedM H)) (homD H)) β)) ∈ K.chkEmb (H.chkEmb α) := by
  let i : EndEmb (DerivedM H) H.Ext := InL.emb (opair (Rstar H) (Homstar H))
  let X : DerivedM H := opair (Rl (DerivedM H)) (homD H)
  obtain ⟨ℍ, K, g, G, α, γ₀, F, ht, hin, hα, hω, hγ₀, h1, hrk⟩ := exists_towerReals hl H (i X) (i.isOrd_iff.2 hβ)
  obtain ⟨e, he⟩ := hin.exists_emb ht.mem_iff hα
  refine ⟨ℍ, K, g, G, α, γ₀, F, e, ⟨ht, hin, hα, hω, he⟩, hγ₀, congrArg K.chkEmb h1.symm, K.chkEmb.mem_iff.2 ?_⟩
  change i (rk (Lv X β)) ∈ _
  rwa [i.map_rk, i.map_Lv]

/-- The equality `i_G(A) = A*`. -/
theorem IsBStar.repD (hl : IsLimWoodin l) {A : V} {A' : DerivedM H} (hA : IsBStar H A A') {R : K.Ext}
    (h : TowerReals G l (K.chkEmb.comp H.chkEmb) g R) (hR : R = K.chkEmb (Rstar H)) : RepD K G (G.j A) A' := by
  subst hR
  obtain ⟨Y, T, hT, rfl, h1⟩ := hA
  have h2 : IsTr omega (H.chkEmb Y) (H.chkEmb T) := by
    obtain ⟨_, _, h3⟩ := hT
    have h4 := H.chkEmb.isTr h3.left
    rwa [H.chkEmb.map_omega] at h4
  rw [RepD, h1, map_projM_inter K.chkEmb h2]
  exact h.setOf_j hl hT

/-- **Claim 3** in the proof of Lemma 7.4 (p. 313): if `ℝ* = ℝ ∩ Ult(N[g], G)` and `γ₀` is in the
well-founded part of `Ult(N[g], G)`, then `i_G(Hom_{<λ}^{N[g]}) = Hom*`. (The paper prints
`Ult(N, G)` in the condition on `γ₀`, with `N` for `N[g]`.) The model `V` stands for `N[g]`. A set
`D` of the ultrapower belongs to `i_G(Hom_{<l})` if and only if it is a set in `Hom*`.

The hypothesis `hα` says that the rank of the level `L_β(ℝ*, Hom*)` is below `α`, while the paper
asks this for `γ₀` only. The well-founded part is closed under sums of ordinals, so this is no
restriction.

If the claim fails, then `Hom* = {A : A <_w C}` in the ultrapower for a Wadge minimal
`C ∈ i_G(Hom_{<l}) \ Hom*`, and the level `γ₀` of `L(ℝ*, Hom*)` gives a `φ`-witness for
`i_G(A) = A*` in `L(C, ℝ)^{Ult(V, G)}`. By Claim 2 for the ultrapower this witness is in
`i_G(Hom_{<l})`, so that there is a `φ`-witness for `A` in `Hom_{<l}`, against the hypothesis of
Case 2 (`Case2.no_witness`). -/
theorem claim7_4_3 (hl : IsLimWoodin l) {A : V} {A' β : DerivedM H} (hc : Case2 φ A') (hA : IsBStar H A A')
    (h : InPart l α K g G F e) (hβ : IsGam0 φ A' β) {γ₀ : V} (hγ₀ : γ₀ ∈ α)
    (hβγ : dEmb K β = K.chkEmb (H.chkEmb γ₀))
    (hα : dEmb K (rk (Lv (opair (Rl (DerivedM H)) (homD H)) β)) ∈ K.chkEmb (H.chkEmb α)) (D : G.Ult) :
    D ∈ G.j (HomLt l omega) ↔ ∃ A : DerivedM H, A ∈ homD H ∧ RepD K G D A := by
  refine ⟨fun hD => ?_, fun ⟨B, hB, hDB⟩ => h.mem_of_repD hl hB hDB⟩
  by_contra hcon
  obtain ⟨C, hC, hseg⟩ := hβ.exists_segW hl h hγ₀ hβγ hD fun B hB hDB => hcon ⟨B, hB, hDB⟩
  obtain ⟨B, hB, hBR, hφ⟩ := hβ.wit
  have hA' : A' ⊆ Rl (DerivedM H) := subset_Rl_of_mem_Homstar hl (hA.mem_Homstar hl)
  obtain ⟨b, hb, hi, h2⟩ := h.exists_witness hl hseg hγ₀ hβγ hα hB hBR hA' hφ (hA.repD hl h.tower rfl)
  exact hc.no_witness_ult hl hA G hC hi hb h2

/-! ### The first step of Claim 4 -/

/-- **The witness in `L(ℝ, Hom_{<l})`.** This is the first sentence of the proof of Claim 4
(p. 314): "There is a `φ`-witness for `A^{N[K]}` in `L(ℝ, Hom_{<λ})^{N[K]}` by Lemma 7.6". Here the
model `V` stands for `N[K]`.

Let `i_G` be the embedding of Lemma 7.6 with `γ₀` in the well-founded part. Then `Hom*` is an
initial segment of `i_G(Hom_{<l})`: it is `i_G(Hom_{<l})`, or it is `{A : A <_w C}` for a Wadge
minimal `C ∈ i_G(Hom_{<l}) \ Hom*`. In both cases the level `γ₀` of `L(ℝ*, Hom*)` is contained in
`L(ℝ, i_G(Hom_{<l}))` of the ultrapower, so this model has a `φ`-witness for `i_G(A) = A*`. Since
`i_G` is elementary, `L(ℝ, Hom_{<l})` has a `φ`-witness for `A`. -/
theorem Case2.exists_witness_inL (hl : IsLimWoodin l) {A : V} {A' : DerivedM H} (hc : Case2 φ A')
    (hA : IsBStar H A A') :
    ∃ B, InL (opair (Rl V) (HomLt l omega)) B ∧ B ⊆ Rl V ∧ HCSat ![A, B] φ ![] := by
  obtain ⟨β, hβ⟩ := hc.exists_isGam0 hl
  obtain ⟨ℍ, K, g, G, α, γ₀, F, e, h, hγ₀, hβγ, hα⟩ := exists_inPart hl H hβ.isOrd
  -- the family `Hom*` belongs to `L(ℝ, i_G(Hom_{<l}))`
  obtain ⟨P, hP, hP'⟩ : ∃ P : G.Ult, (∀ D, D ∈ P ↔ ∃ A : DerivedM H, A ∈ homD H ∧ RepD K G D A) ∧
      InL (opair (Rl G.Ult) (G.j (HomLt l omega))) (opair (Rl G.Ult) P) := by
    by_cases h1 : ∀ D, D ∈ G.j (HomLt l omega) → ∃ A : DerivedM H, A ∈ homD H ∧ RepD K G D A
    · exact ⟨_, fun D => ⟨h1 D, fun ⟨B, hB, hDB⟩ => h.mem_of_repD hl hB hDB⟩, inL_self _⟩
    · push Not at h1
      obtain ⟨D, hD, hD'⟩ := h1
      obtain ⟨C, hC, hseg⟩ := hβ.exists_segW hl h hγ₀ hβγ hD hD'
      have h2 : InL (opair (Rl G.Ult) (G.j (HomLt l omega))) (opair C (Rl G.Ult)) :=
        InL.opair_mem ((inL_right _ _).mem hC) (inL_left _ _)
      exact ⟨segW C, hseg, InL.opair_mem (inL_left _ _) (InL.trans h2 (inL_segW C))⟩
  obtain ⟨B, hB, hBR, hφ⟩ := hβ.wit
  have hA' : A' ⊆ Rl (DerivedM H) := subset_Rl_of_mem_Homstar hl (hA.mem_Homstar hl)
  obtain ⟨b, hb, hi, h2⟩ := h.exists_witness hl hP hγ₀ hβγ hα hB hBR hA' hφ (hA.repD hl h.tower rfl)
  have hAR : A ⊆ Rl V := (mem_HomLt.1 (mem_HomLt_of_isBStar hl hA)).1
  have hAR' : G.j A ⊆ Rl G.Ult := (up_j_iff (P := fun _ c => c 0 ⊆ Rl _) (by prove_up) G ![A]).2 hAR
  have hU : UP.{u} fun M (c : Fin 2 → M) => ∃ b, InL (opair (Rl M) (c 0)) b ∧ b ⊆ Rl M ∧ WitV φ (Rl M) (c 1) b :=
    .ex (.and (by prove_up) (.and (by prove_up) (up_witV_Rl φ (.var _) (.var _))))
  obtain ⟨b, h3, h4, h5⟩ := (up_j_iff hU G ![HomLt l omega, A]).1 ⟨b, hP'.trans hi, hb, (witV_iff hAR' hb).2 h2⟩
  exact ⟨b, h3, h4, (witV_iff hAR h4).1 h5⟩

end DerivedModel
