module

public import DerivedModel.Section7.Lemma7_6Matching

/-!
# The filters of the hull satisfy the clauses

Let `M` be the hull of the proof of Lemma 7.6 of J. R. Steel, *The derived model theorem*, for the parameters
`l, b, α`, and let `H` be the generic filter on `Col(ω, <l)` over the collapse of `M` that Lemma 7.5 gives.

* `TowerHull.ords`: the values `f(m ∩ ⋃dom f) ≤ α`, for `f ∈ M` with domain in the filter `G` of the hull.
  `TowerHull.exists_ords_col`: the order type of this set is at least the image of `α + 1` under the
  collapse of `M`. So the image of `α` is in the well-founded part of the ultrapower of the collapse.
* `TowerHull.isPair`: the filters `H` and `G` have the properties of `IsPair` over `M`.
* `TowerHull.exists_solution`: the image of the set of clauses under the collapse has a solution.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace TowerHull

variable {W : Type u} [L.Structure W] [IsZFC W] {l b α : W} (h : TowerHull l b α)

/-! ### The ordinals up to `α` -/

/-- The values `f(m ∩ ⋃dom f) ≤ α`, for the functions `f ∈ M` with domain in the filter. -/
noncomputable def ords : W :=
  repl (sep (h.m ∩ Fords l α) fun f => h.m ∩ sUnion (dom f) ∈ dom f) (kk h.m)

theorem mem_ords {o : W} : o ∈ h.ords ↔ ∃ f, f ∈ h.M ∧ f ∈ Fords l α ∧ h.InG (dom f) ∧ o = kk h.m f := by
  rw [ords, mem_repl]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_sep).1 hf
    obtain ⟨h3, h4⟩ := mem_inter.1 h1
    have h5 := (h.mem_m _).1 h3
    exact ⟨f, h5, h4, inG_of_condQ (UT.mem_sub (f := fun _ c => dom (c 0)) (by prove_up) h.M ![f]
      (by simpa using h5)) (dom_mem_of_fnS h4) h2, rfl⟩
  · rintro ⟨f, h1, h2, h3, rfl⟩
    exact ⟨f, (mem_sep).2 ⟨mem_inter.2 ⟨(h.mem_m _).2 h1, h2⟩, h3.2.2⟩, rfl⟩

theorem ords_subset {o : W} (ho : o ∈ h.ords) : o ∈ succ α := by
  obtain ⟨f, -, h2, h3, rfl⟩ := h.mem_ords.1 ho
  exact (mem_fnS.1 h2).2.2 _ h3.2.2

/-- The elements `β ≤ α` of `M` are values of constant functions. -/
theorem mem_ords_of (hb : b ∈ condQ l) {β : W} (hβ : β ∈ succ α) (hβM : β ∈ h.M) : β ∈ h.ords := by
  have hd : dom (lam b fun _ => β) = b := (isFn_lam b).dom_eq
  have hG : h.InG b := inG_of_condQ h.b_mem hb h.tr_b
  refine h.mem_ords.2 ⟨lam b fun _ => β, UT.mem_sub (f := fun _ c => lam (c 0) fun _ => c 1) (by prove_up)
    h.M ![b, β] fun i => by fin_cases i; exacts [h.b_mem, hβM], mem_fnS.2 ⟨by rwa [hd], ?_, ?_⟩,
      by rwa [hd], ?_⟩
  · rw [hd]; exact isFn_lam b
  · intro x hx; rw [hd] at hx; rw [app_lam hx]; exact hβ
  · rw [kk, hd, app_lam h.tr_b]

variable {h}

/-- Every element of the image of `α + 1` under the collapse of `M` is the order type of the set of the
values below some value `f(m ∩ ⋃dom f)`. -/
theorem exists_ords_col (hα : IsOrd α) (hb : b ∈ condQ l) {β : h.M} (hβ : (β : W) ∈ succ α) :
    ∃ o, o ∈ h.ords ∧ col h.ords o = h.emb β := by
  have hO : ∀ o, o ∈ h.ords → IsOrd o := fun o ho => hα.succ.mem (h.ords_subset ho)
  have hcol : ∀ γ, IsOrd γ → γ ∈ succ α → col h.m γ ⊆ col h.ords γ := fun γ => by
    refine mem_induction (P := fun γ => IsOrd γ → γ ∈ succ α → col h.m γ ⊆ col h.ords γ) (by prove_def)
      (fun γ ih hγO hγ z hz => ?_) γ
    obtain ⟨η, hη, hηm, rfl⟩ := mem_col.1 hz
    have hηα := hα.succ.trans hη hγ
    have h1 := h.mem_ords_of hb hηα ((h.mem_m _).1 hηm)
    exact ((hγO.mem hη).col (A := h.m)).1.mem_of_subset_of_mem (hγO.col (A := h.ords)).1
      (ih η hη (hγO.mem hη) hηα) (col_mem_col hη h1)
  have h1 := h.mem_ords_of hb hβ β.property
  have hβO := hα.succ.mem hβ
  have h2 : col h.m (β : W) ∈ col h.ords h.ords :=
    (hβO.col (A := h.m)).1.mem_of_subset_of_mem (isOrd_otp hO) (hcol _ hβO hβ) (col_mem_col h1 h1)
  obtain ⟨o, ho, -, h3⟩ := mem_col.1 h2
  exact ⟨o, ho, h3.symm⟩

/-! ### The properties of the filters -/

variable (h)

theorem coe_dom (f : h.M) : ((dom f : h.M) : W) = dom (f : W) :=
  UT.map_eq (f := fun _ c => dom (c 0)) (by prove_up) (Sub.inc h.M) ![f]

theorem mem_Fords_iff {f : h.M} : f ∈ Fords h.lM h.αM ↔ (f : W) ∈ Fords l α :=
  (UP.map_iff (P := fun _ c => c 0 ∈ Fords (c 1) (c 2)) (by unfold Fords; prove_up) (Sub.inc h.M)
    ![f, h.lM, h.αM]).symm

theorem mem_Freals_iff {f : h.M} : f ∈ Freals h.lM ↔ (f : W) ∈ Freals l :=
  (UP.map_iff (P := fun _ c => c 0 ∈ Freals (c 1)) (by unfold Freals; prove_up) (Sub.inc h.M)
    ![f, h.lM]).symm

theorem mem_succ_iff {β : h.M} : β ∈ succ h.αM ↔ (β : W) ∈ succ α :=
  (UP.map_iff (P := fun _ c => c 0 ∈ succ (c 1)) (by prove_up) (Sub.inc h.M) ![β, h.αM]).symm

theorem kEq_iff {c f g : h.M} : KEq c f g ↔ KEq (c : W) f g :=
  (UP.map_iff (P := fun _ c => KEq (c 0) (c 1) (c 2)) (by unfold KEq; prove_up) (Sub.inc h.M)
    ![c, f, g]).symm

theorem kMem_iff {c f g : h.M} : KMem c f g ↔ KMem (c : W) f g :=
  (UP.map_iff (P := fun _ c => KMem (c 0) (c 1) (c 2)) (by unfold KMem; prove_up) (Sub.inc h.M)
    ![c, f, g]).symm

theorem kNot_iff {c f g : h.M} : KNot c f g ↔ KNot (c : W) f g :=
  (UP.map_iff (P := fun _ c => KNot (c 0) (c 1) (c 2)) (by unfold KNot; prove_up) (Sub.inc h.M)
    ![c, f, g]).symm

/-- The function `f` represents the ordinal that the collapse of `M` maps `β` to. -/
def RepOrd (β f : h.M) : Prop :=
  (f : W) ∈ Fords l α ∧ h.InG (dom (f : W)) ∧ col h.ords (kk h.m f) = h.emb β

/-- The function `f` represents the real with the name `t`, for the filter `S`. -/
def RepReal (S : W) (f t : h.M) : Prop :=
  (f : W) ∈ Freals l ∧ h.InG (dom (f : W)) ∧ kk h.m f = ev S (selN (h.emb t))

variable {h}

/-- The relation between two values `f(m ∩ ⋃dom f)`, `g(m ∩ ⋃dom g)` holds on a set in the filter. -/
theorem exists_inG_two {Q : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hQ : UP.{u} Q) (hl : IsLim l) {f g : h.M}
    {X Y : W} (hf : (f : W) ∈ fnS (condQ l) X) (hg : (g : W) ∈ fnS (condQ l) Y)
    (hfG : h.InG (dom (f : W))) (hgG : h.InG (dom (g : W))) (h1 : Q ⟨W⟩ ![kk h.m f, kk h.m g, ∅]) :
    ∃ c : h.M, c ∈ condQ h.lM ∧ h.InG c ∧ Pr (c : W) (dom (f : W)) ∧ Pr (c : W) (dom (g : W)) ∧
      ∀ x, x ∈ (c : W) → Q ⟨W⟩ ![kk x f, kk x g, ∅] := by
  obtain ⟨c, h2, h3, h4, h5, h6⟩ := exists_inG (h := h) hQ hl f.property g.property Sub.empty_mem hfG hgG
    (mem_condQ.1 (dom_mem_of_fnS hf)).1 (mem_condQ.1 (dom_mem_of_fnS hg)).1 h1
  exact ⟨⟨c, h2.1⟩, h.mem_condQ_iff.2 h3, h2, h4, h5, h6⟩

/-- **The filters of the hull.** The filter `H` on `Col(ω, <l)` given by Lemma 7.5, the filter
`G = {a : m ∩ ⋃a ∈ a}`, and the representations of ordinals and reals by the values `f(m ∩ ⋃dom f)` have
the properties of `IsPair`, over `M`. -/
theorem isPair [Countable W] (hl : IsLimWoodin l) (hb : b ∈ condQ l) (hα : IsOrd α) {H : Generic (levyCol h.lM)} {S : W}
    (hS : IsImg h.emb H S) (hR : ∀ x, x ∈ Rl W →
      ((∃ β, β ∈ h.lM ∧ InExt h.emb (S ∩ h.emb (colP β)) x) ↔
        ∃ δ : h.M, GoodWd l b (δ : W) ∧ InExt h.emb (h.img δ) x)) :
    IsPair h.lM h.αM h.bM (fun p => p ∈ H) (fun a => h.InG a) h.RepOrd (h.RepReal S) := by
  have hlM := h.isLimWoodin_lM hl
  have hO : ∀ o, o ∈ h.ords → IsOrd o := fun o ho => hα.succ.mem (h.ords_subset ho)
  have hE := isExt_of_isOrd hO
  have hords : ∀ {f : h.M}, (f : W) ∈ Fords l α → h.InG (dom (f : W)) → kk h.m f ∈ h.ords :=
    fun {f} hf hfG => h.mem_ords.2 ⟨f, f.property, hf, hfG, rfl⟩
  -- a function with reals as values and domain in the filter represents a real of some `N[G_δ]`
  have hreal : ∀ {f : h.M}, (f : W) ∈ Freals l → h.InG (dom (f : W)) → kk h.m f ∈ Rl W ∧
      ∃ δ : h.M, GoodWd l b (δ : W) ∧ InExt h.emb (h.img δ) (kk h.m f) := fun {f} hf hfG => by
    have h1 : kk h.m (f : W) ∈ Rl W := (mem_fnS.1 hf).2.2 _ hfG.2.2
    have h2 : dom f ∈ condQ h.lM := h.mem_condQ_iff.2 (by rw [coe_dom]; exact dom_mem_of_fnS hf)
    have h3 := mem_condQ.1 h2
    obtain ⟨δ, h4, -, hδ, hg⟩ := h.exists_good hl hb ((mem_Vs hlM.1.1).1 h3.1)
    have h5 : dom f ∈ condQ δ := mem_condQ.2 ⟨(mem_Vs hδ.1).2 h4, h3.2⟩
    exact ⟨h1, δ, hg, inExt_kk hδ hg f.property hfG (by rw [← coe_dom]; exact h.mem_condQ_iff.1 h5) h1⟩
  -- the values of a represented real
  have hval : ∀ {f t n k : h.M}, h.RepReal S f t → n ∈ (omega : h.M) → k ∈ (omega : h.M) →
      ((∃ p, p ∈ H ∧ opair (opair n k) p ∈ t) ↔ app (kk h.m f) (n : W) = k) := fun {f t n k} hft hn hk => by
    have hn' := h.mem_omega_iff.1 hn
    have hk' := h.mem_omega_iff.1 hk
    have h1 := (mem_Rl.1 (hreal hft.1 hft.2.1).1)
    have h2 : opair (n : W) k ∈ kk h.m (f : W) ↔ app (kk h.m f) (n : W) = k :=
      (h1.opair_mem_iff hn').trans eq_comm
    rw [← h2, hft.2.2, mem_ev_selN]
    constructor
    · rintro ⟨p, hp, h3⟩
      refine ⟨h.emb p, hS.mem_iff.2 hp, ?_⟩
      have h4 := h.emb.mem_iff.2 h3
      rwa [h.emb.map_opair, h.emb.map_opair, h.emb_nat hn', h.emb_nat hk'] at h4
    · rintro ⟨p, hp, h3⟩
      obtain ⟨q, hq, rfl⟩ := (hS _).1 hp
      refine ⟨q, hq, h.emb.mem_iff.1 ?_⟩
      rwa [h.emb.map_opair, h.emb.map_opair, h.emb_nat hn', h.emb_nat hk']
  have hvalG : ∀ {f n k : h.M}, (f : W) ∈ Freals l → h.InG (dom (f : W)) → n ∈ (omega : h.M) →
      k ∈ (omega : h.M) → app (kk h.m f) (n : W) = k → ∃ c, c ∈ condQ h.lM ∧ KVal c f n k ∧ h.InG c :=
    fun {f n k} hf hfG hn hk h1 => by
      obtain ⟨c, h2, h3, h4⟩ := (app_kk_iff hl.1 f.property hfG (mem_condQ.1 (dom_mem_of_fnS hf)).1
        (h.mem_omega_iff.1 hn) (h.mem_omega_iff.1 hk)).1 h1
      exact ⟨⟨c, h2.1⟩, h.mem_condQ_iff.2 h3, h.kVal_iff.2 h4, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p _ q _ hpq hp => H.up hp hpq
  · intro p _ q _ hp hq
    obtain ⟨r, hr, h1, h2⟩ := H.dir hp hq
    exact ⟨r, H.mem_P hr, ⟨h1, h2⟩, hr⟩
  · exact fun D _ hd => H.meets D hd
  · exact inG_of_condQ h.b_mem hb h.tr_b
  · exact fun a _ c hc hac ha => ha.up c.property (mem_condQ.1 (h.mem_condQ_iff.1 hc)).2.2 (h.pr_iff.1 hac)
  · intro δ _ hg a ha c hc haG hcG
    obtain ⟨d, h1, h2, h3, h4⟩ := haG.dir (h.isLim_iff.1 hg.isLim) hcG
      (mem_condQ.1 (h.mem_condQ_iff.1 ha)).1 (mem_condQ.1 (h.mem_condQ_iff.1 hc)).1
    exact ⟨⟨d, h1.1⟩, h.mem_condQ_iff.2 h2, ⟨h.pr_iff.2 h3, h.pr_iff.2 h4⟩, h1⟩
  · intro δ _ hg D hD hd
    obtain ⟨d, h1, h2⟩ := (h.gen hg.isLim (h.goodWd_iff.1 hg)).meets D fun a ha => by
      obtain ⟨d, h1, h2⟩ := hd a ha
      exact ⟨d, h1, le_towerRel.2 ⟨hD d h1, ha, h2⟩⟩
    exact ⟨d, h1, ((h.mem_gen _ _).1 h2).2⟩
  · intro β hβ
    obtain ⟨o, ho, h1⟩ := exists_ords_col hα hb (h.mem_succ_iff.1 hβ)
    obtain ⟨f, h2, h3, h4, rfl⟩ := h.mem_ords.1 ho
    exact ⟨⟨f, h2⟩, h.mem_Fords_iff.2 h3, h3, h4, h1⟩
  · intro β _ f _ h1
    rw [coe_dom]; exact h1.2.1
  · rintro β _ γ hγ f _ g _ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    have h7 : kk h.m g ∈ kk h.m (f : W) := (hE.col_mem_iff (hords h4 h5)).1 (by
      rw [h3, h6]; exact h.emb.mem_iff.2 hγ)
    obtain ⟨c, h8, h9, h10, h11, h12⟩ :=
      exists_inG_two (Q := fun _ c => c 0 ∈ c 1) (by prove_up) hl.1 h4 h1 h5 h2 h7
    exact ⟨c, h8, h.kMem_iff.2 ⟨h10, h11, h12⟩, h9⟩
  · rintro β _ f _ g _ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    have h7 : kk h.m f = kk h.m (g : W) := hE.col_inj (hords h1 h2) (hords h4 h5) (h3.trans h6.symm)
    obtain ⟨c, h8, h9, h10, h11, h12⟩ :=
      exists_inG_two (Q := fun _ c => c 0 = c 1) (by prove_up) hl.1 h1 h4 h2 h5 h7
    exact ⟨c, h8, h.kEq_iff.2 ⟨h10, h11, h12⟩, h9⟩
  · rintro β _ f _ g hg ⟨h1, h2, h3⟩ h5
    have h4 := h.mem_Fords_iff.1 hg
    replace h5 : h.InG (dom (g : W)) := by rw [← coe_dom]; exact h5
    by_cases h7 : kk h.m g ∈ kk h.m (f : W)
    · have h8 := col_mem_col h7 (hords h4 h5)
      rw [h3] at h8
      obtain ⟨γ, hγ, h9⟩ := h.emb.mem_map.1 h8
      exact .inl ⟨γ, hγ, h4, h5, h9⟩
    · obtain ⟨c, h8, h9, h10, h11, h12⟩ :=
        exists_inG_two (Q := fun _ c => c 0 ∉ c 1) (by prove_up) hl.1 h4 h1 h5 h2 h7
      exact .inr ⟨c, h8, h.kNot_iff.2 ⟨h10, h11, h12⟩, h9⟩
  · intro f hf h1
    replace h1 : h.InG (dom (f : W)) := by rw [← coe_dom]; exact h1
    have h2 := h.mem_Freals_iff.1 hf
    obtain ⟨h3, h4⟩ := hreal h2 h1
    obtain ⟨β, hβ, h5⟩ := (hR _ h3).2 h4
    obtain ⟨k, hk⟩ := isImg_restrict hlM.1.1 hβ hS
    obtain ⟨t, ht, h6⟩ := hk.exists_selN (A := prod omega omega) h5
      (by rw [h.emb.map_prod, h.emb.map_omega]; exact (mem_Rl.1 h3).1)
    have ht' := mem_power.1 ht
    refine ⟨t, mem_Nreals.2 ⟨β, hβ, ht'⟩, h2, h1, h6.trans ?_⟩
    refine SetModel.ext fun u => ?_
    rw [mem_ev_selN, mem_ev_selN]
    refine exists_congr fun p => and_congr_left fun h7 => ?_
    rw [mem_inter, and_iff_left_iff_imp]
    intro _
    have h8 := h.emb.subset_iff.2 ht' _ h7
    rw [h.emb.map_prod] at h8
    exact (opair_mem_prod.1 h8).2
  · intro f hf t ht n hn h1
    have h2 := mem_Rl.1 (hreal h1.1 h1.2.1).1
    have h3 := h2.app_mem (h.mem_omega_iff.1 hn)
    let k : h.M := ⟨_, h.omega_sub h3⟩
    have hk : k ∈ (omega : h.M) := h.mem_omega_iff.2 h3
    obtain ⟨p, hp, h4⟩ := (hval h1 hn hk).2 rfl
    obtain ⟨c, hc, h5, h6⟩ := hvalG h1.1 h1.2.1 hn hk rfl
    exact ⟨k, hk, c, hc, p, H.mem_P hp, ⟨h5, h4⟩, h6, hp⟩
  · intro f hf t ht n hn k hk p _ h1 h2 hp
    exact hvalG h2.1 h2.2.1 hn hk ((hval h2 hn hk).1 ⟨p, hp, h1⟩)
  · intro t ht
    obtain ⟨β, hβ, ht'⟩ := mem_Nreals.1 ht
    have h1 : ev S (selN (h.emb t)) = hS.emb (H.val (selN t)) := by rw [hS.emb_val, h.emb.map_selN]
    by_cases h2 : ev S (selN (h.emb t)) ∈ Rl W
    · left
      have h3 : InExt h.emb (S ∩ h.emb (colP β)) (ev S (selN (h.emb t))) := by
        refine ⟨selN t, SetModel.ext fun u => ?_⟩
        rw [h.emb.map_selN, mem_ev_selN, mem_ev_selN]
        refine exists_congr fun p => and_congr_left fun h7 => ?_
        have h8 := h.emb.subset_iff.2 ht' _ h7
        rw [h.emb.map_prod] at h8
        rw [mem_inter]
        exact (and_iff_left (opair_mem_prod.1 h8).2).symm
      obtain ⟨δ, hg, h4⟩ := (hR _ h2).1 ⟨β, hβ, h3⟩
      have hg' := h.goodWd_iff.2 hg
      obtain ⟨f, h5, h6, h7, h8⟩ := exists_kk_eq hg'.isLim hg h2 h4
      have h9 : f ∈ Freals l := by
        obtain ⟨h9, h10⟩ := mem_fnS.1 h6
        exact mem_fnS.2 ⟨condQ_sub hl.1.1 hg.1 h9, h10⟩
      refine ⟨⟨f, h5⟩, h.mem_Freals_iff.2 h9, ⟨h9, h7, h8.symm⟩, ?_⟩
      rw [coe_dom]; exact h7
    · right
      rw [h1] at h2
      have h3 : notRealF.{u}.Realize Empty.elim fun i => H.val ((![selN t] : Fin 1 → h.M) i) := by
        have h4 := (realize_notRealF (H.val (selN t))).2 fun h5 =>
          h2 (mem_Rl.2 (hS.emb.isReal_iff.2 (mem_Rl.1 h5)))
        convert h4 using 1
        funext i; fin_cases i; rfl
      obtain ⟨p, hp, h4⟩ := (H.realize_iff _ _).1 h3
      exact ⟨p, H.mem_P hp, h4, hp⟩

/-! ### The solution of the clauses -/

section Tags

variable {A : Type u} [L.Structure A] [IsZF A] {x y z w : A}

theorem aH_inj : aH x = aH y ↔ x = y := ⟨fun h => (opair_inj.1 h).2, fun h => h ▸ rfl⟩

theorem aG_inj : aG x = aG y ↔ x = y := ⟨fun h => (opair_inj.1 h).2, fun h => h ▸ rfl⟩

theorem aF_inj : aF x y = aF z w ↔ x = z ∧ y = w :=
  ⟨fun h => opair_inj.1 (opair_inj.1 h).2, fun h => by rw [h.1, h.2]⟩

theorem aE_inj : aE x y = aE z w ↔ x = z ∧ y = w :=
  ⟨fun h => opair_inj.1 (opair_inj.1 h).2, fun h => by rw [h.1, h.2]⟩

theorem aH_ne_aG : aH x ≠ aG y := fun h => succ_ne_empty _ (opair_inj.1 h).1.symm

theorem aH_ne_aF : aH x ≠ aF y z := fun h => succ_ne_empty _ (opair_inj.1 h).1.symm

theorem aH_ne_aE : aH x ≠ aE y z := fun h => succ_ne_empty _ (opair_inj.1 h).1.symm

theorem aG_ne_aF : aG x ≠ aF y z := fun h => succ_ne_empty _ (succ_inj (opair_inj.1 h).1).symm

theorem aG_ne_aE : aG x ≠ aE y z := fun h => succ_ne_empty _ (succ_inj (opair_inj.1 h).1).symm

theorem aF_ne_aE : aF x w ≠ aE y z := fun h =>
  succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1)).symm

end Tags

variable (h) in
/-- The atom `x ∈ M` belongs to the solution given by the filter `S`. -/
def SolAt (S x : W) : Prop :=
  (∃ p, p ∈ h.m ∧ x = aH p ∧ col h.m p ∈ S) ∨
  (∃ a, a ∈ h.m ∧ x = aG a ∧ (∀ y, y ∈ a → y ≼ᶜ omega) ∧ h.m ∩ sUnion a ∈ a) ∨
  (∃ β, β ∈ h.m ∧ ∃ f, f ∈ h.m ∧ x = aF β f ∧ f ∈ Fords l α ∧
    ((∀ y, y ∈ dom f → y ≼ᶜ omega) ∧ h.m ∩ sUnion (dom f) ∈ dom f) ∧
      col h.ords (kk h.m f) = col h.m β) ∨
  ∃ f, f ∈ h.m ∧ ∃ t, t ∈ h.m ∧ x = aE f t ∧ f ∈ Freals l ∧
    ((∀ y, y ∈ dom f → y ≼ᶜ omega) ∧ h.m ∩ sUnion (dom f) ∈ dom f) ∧
      kk h.m f = ev S (selN (col h.m t))

theorem dp_solAt (S : W) : DP fun c : Fin 1 → W => h.SolAt S (c 0) := by
  unfold SolAt aH aG aF aE Fords Freals; prove_def

theorem coe_aH (p : h.M) : ((aH p : h.M) : W) = aH (p : W) :=
  UT.map_eq (f := fun _ c => aH (c 0)) (by unfold aH; prove_up) (Sub.inc h.M) ![p]

theorem coe_aG (p : h.M) : ((aG p : h.M) : W) = aG (p : W) :=
  UT.map_eq (f := fun _ c => aG (c 0)) (by unfold aG; prove_up) (Sub.inc h.M) ![p]

theorem coe_aF (β f : h.M) : ((aF β f : h.M) : W) = aF (β : W) f :=
  UT.map_eq (f := fun _ c => aF (c 0) (c 1)) (by unfold aF; prove_up) (Sub.inc h.M) ![β, f]

theorem coe_aE (f t : h.M) : ((aE f t : h.M) : W) = aE (f : W) t :=
  UT.map_eq (f := fun _ c => aE (c 0) (c 1)) (by unfold aE; prove_up) (Sub.inc h.M) ![f, t]

theorem inG_dom_iff {f : h.M} :
    h.InG (dom (f : W)) ↔ (∀ y, y ∈ dom (f : W) → y ≼ᶜ omega) ∧ h.m ∩ sUnion (dom (f : W)) ∈ dom (f : W) :=
  ⟨fun h1 => h1.2, fun h1 => ⟨h.coe_dom f ▸ (dom f : h.M).property, h1⟩⟩

theorem solAt_aH {S : W} {p : h.M} : h.SolAt S ((aH p : h.M) : W) ↔ h.emb p ∈ S := by
  rw [coe_aH]
  constructor
  · rintro (⟨q, -, h1, h2⟩ | ⟨a, -, h1, -⟩ | ⟨β, -, f, -, h1, -⟩ | ⟨f, -, t, -, h1, -⟩)
    · rw [aH_inj] at h1; rw [← h1] at h2; exact h2
    · exact (aH_ne_aG h1).elim
    · exact (aH_ne_aF h1).elim
    · exact (aH_ne_aE h1).elim
  · exact fun h1 => .inl ⟨p, (h.mem_m _).2 p.property, rfl, h1⟩

theorem solAt_aG {S : W} {a : h.M} : h.SolAt S ((aG a : h.M) : W) ↔ h.InG a := by
  rw [coe_aG]
  constructor
  · rintro (⟨q, -, h1, h2⟩ | ⟨a', -, h1, h2⟩ | ⟨β, -, f, -, h1, -⟩ | ⟨f, -, t, -, h1, -⟩)
    · exact (aH_ne_aG h1.symm).elim
    · rw [aG_inj] at h1; rw [← h1] at h2; exact ⟨a.property, h2⟩
    · exact (aG_ne_aF h1).elim
    · exact (aG_ne_aE h1).elim
  · exact fun h1 => .inr (.inl ⟨a, (h.mem_m _).2 a.property, rfl, h1.2⟩)

theorem solAt_aF {S : W} {β f : h.M} : h.SolAt S ((aF β f : h.M) : W) ↔ h.RepOrd β f := by
  rw [coe_aF]
  constructor
  · rintro (⟨q, -, h1, h2⟩ | ⟨a', -, h1, h2⟩ | ⟨β', -, f', -, h1, h2, h3, h4⟩ | ⟨f, -, t, -, h1, -⟩)
    · exact (aH_ne_aF h1.symm).elim
    · exact (aG_ne_aF h1.symm).elim
    · obtain ⟨h5, h6⟩ := aF_inj.1 h1
      rw [← h6] at h2 h3 h4; rw [← h5] at h4
      exact ⟨h2, inG_dom_iff.2 h3, h4⟩
    · exact (aF_ne_aE h1).elim
  · rintro ⟨h1, h2, h3⟩
    exact .inr (.inr (.inl ⟨β, (h.mem_m _).2 β.property, f, (h.mem_m _).2 f.property, rfl, h1,
      inG_dom_iff.1 h2, h3⟩))

theorem solAt_aE {S : W} {f t : h.M} : h.SolAt S ((aE f t : h.M) : W) ↔ h.RepReal S f t := by
  rw [coe_aE]
  constructor
  · rintro (⟨q, -, h1, h2⟩ | ⟨a', -, h1, h2⟩ | ⟨β', -, f', -, h1, -⟩ | ⟨f', -, t', -, h1, h2, h3, h4⟩)
    · exact (aH_ne_aE h1.symm).elim
    · exact (aG_ne_aE h1.symm).elim
    · exact (aF_ne_aE h1.symm).elim
    · obtain ⟨h5, h6⟩ := aE_inj.1 h1
      rw [← h5] at h2 h3 h4; rw [← h6] at h4
      exact ⟨h2, inG_dom_iff.2 h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact .inr (.inr (.inr ⟨f, (h.mem_m _).2 f.property, t, (h.mem_m _).2 t.property, rfl, h1,
      inG_dom_iff.1 h2, h3⟩))

variable (h) in
/-- **The image of the set of clauses under the collapse of the hull has a solution.** This is the paper's
"there is such a `G`" for the collapse `N` of the hull. -/
theorem exists_solution [Countable W] (hl : IsLimWoodin l) (hb : b ∈ condQ l) (hα : IsOrd α) :
    ∃ R : W, SatCl (h.emb (cl76 h.lM h.αM h.bM)) R := by
  obtain ⟨H, S, hS, hR⟩ := h.exists_collapse hl hb
  have hP := isPair hl hb hα hS hR
  have hR' : ∀ x : h.M, h.emb x ∈ repl (sep h.m (h.SolAt S)) (col h.m) ↔ h.SolAt S x := fun x => by
    rw [mem_repl]
    constructor
    · rintro ⟨y, hy, h1⟩
      obtain ⟨h2, h3⟩ := (mem_sep (dp_solAt S)).1 hy
      have h4 : x = ⟨y, (h.mem_m _).1 h2⟩ := h.emb.inj h1
      rw [h4]; exact h3
    · exact fun h1 => ⟨x, (mem_sep (dp_solAt S)).2 ⟨(h.mem_m _).2 x.property, h1⟩, rfl⟩
  refine ⟨repl (sep h.m (h.SolAt S)) (col h.m), (satCl_iff_satX h.emb).2 ?_⟩
  have hαM : IsOrd h.αM := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc h.M)
    ![h.αM]).1 hα
  refine (satX_cl76 (h.isLimWoodin_lM hl).1.1 hαM (h.mem_condQ_iff.2 hb)).2 ?_
  convert hP using 1
  · funext p; rw [hR', solAt_aH, hS.mem_iff]
  · funext a; rw [hR', solAt_aG]
  · funext β f; rw [hR', solAt_aF]
  · funext f t; rw [hR', solAt_aE]

end TowerHull

end DerivedModel
