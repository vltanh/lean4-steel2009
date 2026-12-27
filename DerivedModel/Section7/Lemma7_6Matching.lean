module

public import DerivedModel.Section7.Lemma7_6Hull

/-!
# The symmetric collapse over the hull of Lemma 7.6

Let `M` be the hull of the proof of Lemma 7.6 of J. R. Steel, *The derived model theorem*, `N` its
collapse, and `N[G_δ]` the extension of `N` by the generic filter of the hull at a successor Woodin
cardinal `δ` of `M`. Lemma 7.5 is applied to the set `X` of the hereditarily countable sets of the
models `N[G_δ]`.

* `exists_goodWd`: the successor Woodin cardinals `δ < l` with `⋃b ∈ V_δ` are cofinal in `l`.
  `IsLimWoodin.isBeth`: every set in `V_l` has size less than `l`.
* `TowerHull.hcs`: the set `X`. `TowerHull.mem_hcs_of_inExt`: the sets of `V_l` that belong to some
  `N[G_δ]` belong to `X`.
* `TowerHull.exists_collapse`: there is an `N`-generic filter `H` on `Col(ω, <l)` such that the
  reals of the models `N[H ↾ β]`, `β < l`, are the reals of the models `N[G_δ]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Cardinals

variable {V : Type u} [L.Structure V] [IsZFC V] {l b β : V}

/-- The least Woodin cardinal above `β` and above the rank of `⋃b` is not a limit of Woodin
cardinals. -/
theorem exists_goodWd (hl : IsLimWoodin l) (hb : b ∈ Vs l) (hβ : β ∈ l) :
    ∃ δ, β ∈ δ ∧ GoodWd l b δ := by
  have hlO := hl.1.1
  let ρ : V := β ∪ rk (sUnion b)
  have hρ : ρ ∈ l := hlO.union_mem hβ ((mem_Vs hlO).1 (sUnion_mem_Vs hl.1 hb))
  obtain ⟨δ₀, h1, h2, h3⟩ := hl.2 ρ hρ
  obtain ⟨δ, hδO, ⟨h4, h5⟩, h6⟩ := h3.1.isLim.1.exists_least (P := fun δ => ρ ∈ δ ∧ IsWoodin δ) ⟨h2, h3⟩
  have hδl : δ ∈ l := by
    rcases hδO.mem_or_subset hlO with h | h
    · exact h
    · exact (h6 δ₀ (h _ h1) ⟨h2, h3⟩).elim
  have hsub : ∀ {γ}, γ ⊆ ρ → IsOrd γ → γ ∈ δ := fun h hγ => hγ.mem_of_subset_of_mem hδO h h4
  refine ⟨δ, hsub (fun z hz => mem_union.2 (.inl hz)) (hlO.mem hβ), hδl, ⟨h5, fun h7 => ?_⟩, ?_⟩
  · obtain ⟨γ, h8, h9, h10⟩ := h7.2 ρ h4
    exact h6 γ h8 ⟨h9, h10⟩
  · exact (mem_Vs hδO).2 (hsub (fun z hz => mem_union.2 (.inr hz)) (isOrd_rk _))

/-- A limit of Woodin cardinals is a beth fixed point. -/
theorem IsLimWoodin.isBeth (hl : IsLimWoodin l) : IsBeth l := by
  have hlO := hl.1.1
  obtain ⟨δ₀, h1, h2, h3⟩ := hl.2 ∅ (empty_mem_lim hl.1)
  refine ⟨hl.1, hlO.trans h3.1.2.1 h1, fun a ha hla => ?_⟩
  obtain ⟨δ, h4, h5, h6⟩ := hl.2 _ ((mem_Vs hlO).1 ha)
  obtain ⟨γ, h7, h8⟩ := h6.1.sizeLt_of_mem ((mem_Vs h6.1.isLim.1).2 h5)
  exact h6.1.1.isCard.2 γ h7 (((leC_of_subset (hlO.1 _ h4)).trans hla).trans h8)

/-- For a limit `l` of Woodin cardinals, the elements of `V_l` have size less than `l`. -/
theorem IsLimWoodin.sizeLt_of_mem_Vs {X : V} (hl : IsLimWoodin l) (hX : X ∈ Vs l) : SizeLt X l := by
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hX
  obtain ⟨α, hα, h2⟩ := IsBeth.sizeLt_Vs hl.isBeth hξ
  exact ⟨α, hα, (leC_of_subset h1).trans h2⟩

end Cardinals

namespace TowerHull

variable {W : Type u} [L.Structure W] [IsZFC W] {l b α : W} (h : TowerHull l b α)

theorem isLimWoodin_lM (hl : IsLimWoodin l) : IsLimWoodin h.lM :=
  (UP.isLimWoodin.map_iff (Sub.inc h.M) ![h.lM]).1 hl

theorem bM_mem (hb : b ∈ condQ l) : h.bM ∈ condQ h.lM := h.mem_condQ_iff.2 hb

/-- The good Woodin cardinals of `M` are cofinal in `l ∩ M`. -/
theorem exists_good (hl : IsLimWoodin l) (hb : b ∈ condQ l) {β : h.M} (hβ : β ∈ h.lM) :
    ∃ δ : h.M, β ∈ δ ∧ δ ∈ h.lM ∧ IsLim δ ∧ GoodWd l b (δ : W) := by
  obtain ⟨δ, h1, h2⟩ := exists_goodWd (h.isLimWoodin_lM hl) (mem_condQ.1 (h.bM_mem hb)).1 hβ
  exact ⟨δ, h1, h2.1, h2.isLim, h.goodWd_iff.1 h2⟩

/-- The generic filter at `δ` is the restriction of the one at `δ'`, for `δ < δ'`. -/
theorem img_eq {δ δ' : h.M} (hδ : IsLim δ) (hδ' : IsLim δ') (hg : GoodWd l b (δ : W))
    (hg' : GoodWd l b (δ' : W)) (hδδ : δ ∈ δ') : h.img δ = h.img δ' ∩ h.emb (condQ δ) := by
  refine SetModel.ext fun u => ?_
  rw [mem_inter, h.isImg_gen hδ hg, h.isImg_gen hδ' hg']
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h1 := (h.mem_gen hδ hg).1 ha
    have h2 := h.mem_condQ_iff.2 h1.1
    exact ⟨⟨a, (h.mem_gen hδ' hg').2 ⟨h.mem_condQ_iff.1 (condQ_sub hδ'.1 hδδ h2), h1.2⟩, rfl⟩,
      h.emb.mem_iff.2 h2⟩
  · rintro ⟨⟨a, ha, rfl⟩, h3⟩
    exact ⟨a, (h.mem_gen hδ hg).2 ⟨h.mem_condQ_iff.1 (h.emb.mem_iff.1 h3), ((h.mem_gen hδ' hg').1 ha).2⟩,
      rfl⟩

theorem inExt_img {δ δ' : h.M} (hδ : IsLim δ) (hδ' : IsLim δ') (hg : GoodWd l b (δ : W))
    (hg' : GoodWd l b (δ' : W)) (hδδ : δ ∈ δ') : InExt h.emb (h.img δ') (h.img δ) :=
  h.img_eq hδ hδ' hg hg' hδδ ▸ (h.isImg_gen hδ' hg').inExt_inter _

/-- The range of the collapse: the model `N` of the paper. -/
theorem mem_range {x : W} : x ∈ repl h.m (col h.m) ↔ ∃ w, x = h.emb w := by
  rw [mem_repl]
  exact ⟨fun ⟨y, hy, h1⟩ => ⟨⟨y, (h.mem_m y).1 hy⟩, h1⟩, fun ⟨w, h1⟩ => ⟨w, (h.mem_m _).2 w.property, h1⟩⟩

/-- The set `X` of the hereditarily countable sets of the models `N[G_δ]`. -/
noncomputable def hcs : W := bigU (sep h.m (GoodWd l b)) fun δ =>
  sep (repl (repl h.m (col h.m)) (ev (h.img δ))) fun y =>
    ∃ f, f ∈ repl (repl h.m (col h.m)) (ev (h.img δ)) ∧ IsInj f (tc y) omega

theorem dt_img {n : ℕ} {f : (Fin n → W) → W} (hf : DT f) : DT fun c => h.img (f c) := by
  unfold img; prove_def

theorem dp_goodWd {n : ℕ} {f : (Fin n → W) → W} (hf : DT f) : DP fun c => GoodWd l b (f c) := by
  unfold GoodWd IsSuccWoodin IsLimWoodin; prove_def

theorem mem_hcs {y : W} : y ∈ h.hcs ↔ ∃ δ : h.M, GoodWd l b (δ : W) ∧ HCExt h.emb (h.img δ) y := by
  have h1 : ∀ {n : ℕ} {f : (Fin n → W) → W}, DT f → DT fun c => h.img (f c) := h.dt_img
  have h2 : ∀ δ, DP fun c : Fin 1 → W =>
      ∃ f, f ∈ repl (repl h.m (col h.m)) (ev (h.img δ)) ∧ IsInj f (tc (c 0)) omega := fun δ => by prove_def
  have h3 : ∀ δ x, x ∈ repl (repl h.m (col h.m)) (ev (h.img δ)) ↔ InExt h.emb (h.img δ) x := fun δ x =>
    mem_repl_ev fun _ => h.mem_range
  have h4 : DT fun c : Fin 1 → W => sep (repl (repl h.m (col h.m)) (ev (h.img (c 0)))) fun y =>
      ∃ f, f ∈ repl (repl h.m (col h.m)) (ev (h.img (c 0))) ∧ IsInj f (tc y) omega := by prove_def
  rw [hcs, mem_bigU h4]
  constructor
  · rintro ⟨δ, hδ, hy⟩
    obtain ⟨hδm, hg⟩ := (mem_sep (dp_goodWd (.var 0))).1 hδ
    obtain ⟨hy1, f, hf, hy2⟩ := (mem_sep (h2 δ)).1 hy
    exact ⟨⟨δ, (h.mem_m _).1 hδm⟩, hg, (h3 _ _).1 hy1, f, (h3 _ _).1 hf, hy2⟩
  · rintro ⟨δ, hg, hy1, f, hf, hy2⟩
    exact ⟨δ, (mem_sep (dp_goodWd (.var 0))).2 ⟨(h.mem_m _).2 δ.property, hg⟩,
      (mem_sep (h2 δ)).2 ⟨(h3 _ _).2 hy1, f, (h3 _ _).2 hf, hy2⟩⟩

theorem ctbl_range : repl h.m (col h.m) ≼ᶜ omega := (repl_leC _).trans h.ctbl

theorem ctbl_hcs : h.hcs ≼ᶜ omega := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := W)
  have h1 : ∀ {n : ℕ} {f : (Fin n → W) → W}, DT f → DT fun c => h.img (f c) := h.dt_img
  have h2 : prod h.m h.m ≼ᶜ omega := hω₁.sizeLt_iff.1
    (hω₁.smallCard.prod (hω₁.sizeLt_iff.2 h.ctbl) (hω₁.sizeLt_iff.2 h.ctbl))
  refine LeC.trans (leC_of_surj (x := prod h.m h.m) (F := fun z => ev (h.img (pfst z)) (col h.m (psnd z)))
    (fun y hy => ?_) (by prove_def)) h2
  obtain ⟨δ, -, ⟨t, rfl⟩, -⟩ := h.mem_hcs.1 hy
  exact ⟨opair δ t, opair_mem_prod.2 ⟨(h.mem_m _).2 δ.property, (h.mem_m _).2 t.property⟩, by
    rw [pfst_opair, psnd_opair]; rfl⟩

/-- A set in `V_l` that belongs to some `N[G_δ]` is hereditarily countable in `N[G_δ']` for some
`δ'`. -/
theorem mem_hcs_of_inExt (hl : IsLimWoodin l) (hb : b ∈ condQ l) {δ : h.M} (hg : GoodWd l b (δ : W)) {y : W}
    (hy : InExt h.emb (h.img δ) y) (hyl : y ∈ Vs (h.emb h.lM)) : y ∈ h.hcs := by
  have hlM := (h.isLimWoodin_lM hl).isBeth
  have hlO := hlM.1.1
  have hg₀ := h.goodWd_iff.2 hg
  have hδ := hg₀.isLim
  have hI := h.isImg_gen hδ hg
  obtain ⟨a, rfl⟩ := hI.inExt_iff.1 hy
  let J := h.gen hδ hg
  rw [← hI.emb_chk, mem_Vs (hI.emb.isOrd_iff.2 (J.chkEmb.isOrd_iff.2 hlO)), ← hI.emb.map_rk,
    hI.emb.mem_iff, J.chkEmb.mem_map] at hyl
  obtain ⟨η, hη, hbη⟩ := hyl
  have hηO := hlO.mem hη
  have hP : condQ δ ∈ Vs h.lM := isTrans_mem_Vs hlM.1 (fun a ha => (mem_condQ.1 ha).1)
    (Vs_mem_Vs hlM.1 hg₀.1)
  have hT := IsBeth.nmL_mem hlM hP hη
  -- the elements of the transitive closure have names in a set that is countable in `N[G_δ']`
  obtain ⟨δ', h1, -, hδ', hg'⟩ := h.exists_good hl hb (hlO.union_mem hg₀.1 ((mem_Vs hlO).1 hT))
  have hδδ : δ ∈ δ' := (hlO.mem hg₀.1).mem_of_subset_of_mem hδ'.1 (fun z hz => mem_union.2 (.inl hz)) h1
  have hTδ : nmL (condQ δ) η ∈ Vs δ' := (mem_Vs hδ'.1).2
    ((isOrd_rk _).mem_of_subset_of_mem hδ'.1 (fun z hz => mem_union.2 (.inr hz)) h1)
  have hI' := h.isImg_gen hδ' hg'
  let J' := h.gen hδ' hg'
  have hx := h.inExt_img hδ hδ' hg hg' hδδ
  obtain ⟨a', ha'⟩ := hI'.inExt_iff.1 (hI'.trans hx hy)
  obtain ⟨x', hx'⟩ := hI'.inExt_iff.1 hx
  have hc := J'.chk_leC_omega (h.goodWd_iff.2 hg').isWoodin.hasStrongEmb hTδ
  refine h.mem_hcs.2 ⟨δ', hg', (hcExt_iff hI').2 ⟨a', ha', LeC.trans ?_ hc⟩⟩
  refine leC_of_surj (F := ev x') fun z hz => ?_
  have h2 : hI'.emb z ∈ hI.emb (SetModel.tc a) := by
    rw [hI.emb.map_tc, ha', ← hI'.emb.map_tc]; exact hI'.emb.mem_iff.2 hz
  obtain ⟨z₀, hz₀, h3⟩ := hI.emb.mem_map.1 h2
  obtain ⟨c, hc, rfl⟩ := J.exists_mem_nmL hηO (x := z₀) ((mem_Vs (J.chkEmb.isOrd_iff.2 hηO)).2
    (hbη ▸ rk_mem_of_mem_tc hz₀))
  refine ⟨J'.chkEmb c, J'.chkEmb.mem_iff.2 hc, hI'.emb.eq_iff.1 ?_⟩
  rw [h3, hI.emb_val, hI'.emb.map_ev, hI'.emb_chk, hx']

variable [Countable W]

/-- The hereditarily countable sets of `N[G_δ]` have rank less than `l`, because `l` is an
uncountable limit cardinal of `N[G_δ]`. -/
theorem hcs_subset (hl : IsLimWoodin l) : h.hcs ⊆ Vs (h.emb h.lM) := fun y hy => by
  obtain ⟨δ, hg, h1⟩ := h.mem_hcs.1 hy
  have hlM := (h.isLimWoodin_lM hl).isBeth
  have hg₀ := h.goodWd_iff.2 hg
  exact h1.mem_Vs hlM (isTrans_mem_Vs hlM.1 (fun a ha => (mem_condQ.1 ha).1) (Vs_mem_Vs hlM.1 hg₀.1))
    (h.isImg_gen hg₀.isLim hg)

/-- Finitely many of the models `N[G_δ]` are contained in one of them. -/
theorem upair_mem_hcs (hl : IsLimWoodin l) (hb : b ∈ condQ l) {x y : W} (hx : x ∈ h.hcs) (hy : y ∈ h.hcs) :
    upair x y ∈ h.hcs := by
  have hlM := (h.isLimWoodin_lM hl).isBeth
  have hel := h.emb.isLim_iff.2 hlM.1
  have h0 := upair_mem_Vs hel (h.hcs_subset hl x hx) (h.hcs_subset hl y hy)
  obtain ⟨δ₁, hg₁, h1, -⟩ := h.mem_hcs.1 hx
  obtain ⟨δ₂, hg₂, h2, -⟩ := h.mem_hcs.1 hy
  have hg₁' := h.goodWd_iff.2 hg₁
  have hg₂' := h.goodWd_iff.2 hg₂
  obtain ⟨δ, h3, -, hδ, hg⟩ := h.exists_good hl hb (hlM.1.1.union_mem hg₁'.1 hg₂'.1)
  have h4 := h.inExt_img hg₁'.isLim hδ hg₁ hg (hg₁'.isOrd.mem_of_subset_of_mem hδ.1
    (fun z hz => mem_union.2 (.inl hz)) h3)
  have h5 := h.inExt_img hg₂'.isLim hδ hg₂ hg (hg₂'.isOrd.mem_of_subset_of_mem hδ.1
    (fun z hz => mem_union.2 (.inr hz)) h3)
  have hI := h.isImg_gen hδ hg
  obtain ⟨a, rfl⟩ := hI.inExt_iff.1 (hI.trans h4 h1)
  obtain ⟨c, rfl⟩ := hI.inExt_iff.1 (hI.trans h5 h2)
  exact h.mem_hcs_of_inExt hl hb hg (hI.inExt_iff.2 ⟨upair a c, (hI.emb.map_upair a c).symm⟩) h0

omit [Countable W] in
theorem empty_mem_hcs (hl : IsLimWoodin l) (hb : b ∈ condQ l) : ∅ ∈ h.hcs := by
  have hlM := (h.isLimWoodin_lM hl).isBeth
  obtain ⟨δ, -, -, hδ, hg⟩ := h.exists_good hl hb (empty_mem_lim hlM.1)
  exact h.mem_hcs_of_inExt hl hb hg ((h.isImg_gen hδ hg).inExt_iff.2 ⟨∅, (EndEmb.map_empty _).symm⟩)
    (ord_mem_Vs (h.emb.isLim_iff.2 hlM.1) (empty_mem_lim (h.emb.isLim_iff.2 hlM.1)))

omit [Countable W] in
/-- The first condition of Lemma 7.5 (2): the generic filter at `δ` belongs to `X`, and `X` contains
the sets of `V_l` in the extension by it. -/
theorem genClosed_hcs (hl : IsLimWoodin l) (hb : b ∈ condQ l) :
    GenClosed (repl h.m (col h.m)) (h.emb h.lM) h.hcs := fun y hy => by
  have hN : ∀ x, x ∈ repl h.m (col h.m) ↔ ∃ w, x = h.emb w := fun x => h.mem_range
  have hlM := (h.isLimWoodin_lM hl).isBeth
  have hel := h.emb.isLim_iff.2 hlM.1
  have hVs : ∀ {a}, a ∈ Vs h.lM → h.emb a ∈ Vs (h.emb h.lM) := fun ha =>
    (h.emb.mem_Vs_iff hlM.1.1).2 ha
  obtain ⟨δ, hg, h1⟩ := h.mem_hcs.1 hy
  have hg₀ := h.goodWd_iff.2 hg
  have hδ := hg₀.isLim
  have hI := h.isImg_gen hδ hg
  have hP : condQ δ ∈ Vs h.lM := isTrans_mem_Vs hlM.1 (fun a ha => (mem_condQ.1 ha).1)
    (Vs_mem_Vs hlM.1 hg₀.1)
  have hR : towerRel (condQ δ) ∈ Vs h.lM := (mem_Vs hlM.1.1).2 ((isOrd_rk _).mem_of_subset_of_mem hlM.1.1
    (rk_mono fun z hz => ((mem_sep).1 hz).1) ((mem_Vs hlM.1.1).1 (prod_mem_Vs hlM.1 hP hP)))
  refine ⟨h.emb (condQ δ), h.emb (towerRel (condQ δ)), h.img δ,
    h.mem_hcs_of_inExt hl hb hg ⟨_, hI.ev_genN.symm⟩ ?_, mem_inter.2 ⟨(hN _).2 ⟨_, rfl⟩, hVs hP⟩,
    mem_inter.2 ⟨(hN _).2 ⟨_, rfl⟩, hVs hR⟩, h.emb.isPoset_iff.2 (towerQ δ hδ).isPoset,
    (isGenOver_iff (ℚ := towerQ δ hδ) hN).2 ⟨_, hI⟩, (mem_repl_ev hN).2 h1.1, fun z hz => ?_⟩
  · refine (mem_Vs hel.1).2 ((isOrd_rk _).mem_of_subset_of_mem hel.1 (rk_mono fun z hz => ?_)
      ((mem_Vs hel.1).1 (hVs hP)))
    obtain ⟨a, ha, rfl⟩ := (hI z).1 hz
    exact h.emb.mem_iff.2 ((h.gen hδ hg).mem_P ha)
  · obtain ⟨h2, h3⟩ := mem_inter.1 hz
    exact h.mem_hcs_of_inExt hl hb hg ((mem_repl_ev hN).1 h2) h3

/-- The second condition of Lemma 7.5 (2): the nonempty elements of `X` are countable in `X`. -/
theorem ctblClosed_hcs (hl : IsLimWoodin l) (hb : b ∈ condQ l) : CtblClosed h.hcs := fun y hy hy0 => by
  have hlM := (h.isLimWoodin_lM hl).isBeth
  have hel := h.emb.isLim_iff.2 hlM.1
  obtain ⟨δ, hg, h1⟩ := h.mem_hcs.1 hy
  have hI := h.isImg_gen (h.goodWd_iff.2 hg).isLim hg
  obtain ⟨a, rfl, ha⟩ := (hcExt_iff hI).1 h1
  have ha0 : a ≠ ∅ := fun h2 => hy0 (by rw [h2, hI.emb.map_empty])
  obtain ⟨z₀, hz₀⟩ := nonempty_iff.1 ha0
  obtain ⟨f, hf, h2, h3⟩ := exists_enum_omega z₀ ((leC_of_subset (subset_tc a)).trans ha)
  have hf' : IsFunc f omega a := hf.isFunc fun n hn => (h2 n hn).elim id fun h => h ▸ hz₀
  refine ⟨hI.emb f, h.mem_hcs_of_inExt hl hb hg (hI.inExt_iff.2 ⟨f, rfl⟩) ?_, ?_, fun z hz => ?_⟩
  · have hωl : omega ∈ h.emb h.lM := by rw [← h.emb.map_omega]; exact h.emb.mem_iff.2 hlM.2.1
    refine (mem_Vs hel.1).2 ((isOrd_rk _).mem_of_subset_of_mem hel.1 (rk_mono fun z hz => ?_)
      ((mem_Vs hel.1).1 (prod_mem_Vs hel (ord_mem_Vs hel hωl) (h.hcs_subset hl _ hy))))
    have h4 : hI.emb f ⊆ hI.emb (prod omega a) := hI.emb.subset_iff.2 hf'.1
    rw [hI.emb.map_prod, hI.emb.map_omega] at h4
    exact h4 z hz
  · rw [← hI.emb.map_omega]; exact hI.emb.isFunc_iff.2 hf'
  · obtain ⟨w, hw, rfl⟩ := hI.emb.mem_map.1 hz
    obtain ⟨n, hn, rfl⟩ := h3 w hw
    exact ⟨hI.emb n, by rw [← hI.emb.map_omega]; exact hI.emb.mem_iff.2 hn, (hI.emb.map_app _ _).symm⟩

/-- **The application of Lemma 7.5.** There is a filter `H` on `Col(ω, <l)`, generic over the
collapse `N` of the hull, such that the reals of the models `N[H ↾ β]`, `β < l`, are the reals of
the models `N[G_δ]`. -/
theorem exists_collapse (hl : IsLimWoodin l) (hb : b ∈ condQ l) :
    ∃ (H : Generic (levyCol h.lM)) (S : W), IsImg h.emb H S ∧ ∀ x, x ∈ Rl W →
      ((∃ β, β ∈ h.lM ∧ InExt h.emb (S ∩ h.emb (colP β)) x) ↔
        ∃ δ : h.M, GoodWd l b (δ : W) ∧ InExt h.emb (h.img δ) x) := by
  have hlM := (h.isLimWoodin_lM hl).isBeth
  have hel := h.emb.isLim_iff.2 hlM.1
  have hωl : omega ∈ h.emb h.lM := by rw [← h.emb.map_omega]; exact h.emb.mem_iff.2 hlM.2.1
  obtain ⟨H, S, hS, h1⟩ := exists_hcStar (fun x => h.mem_range) hlM h.ctbl_range h.ctbl_hcs
    (h.hcs_subset hl) (h.empty_mem_hcs hl hb) (fun x y => h.upair_mem_hcs hl hb) (h.genClosed_hcs hl hb)
    (h.ctblClosed_hcs hl hb)
  refine ⟨H, S, hS, fun x hx => ?_⟩
  have hxl : x ∈ Vs (h.emb h.lM) := isTrans_mem_Vs hel (mem_Rl.1 hx).1
    (prod_mem_Vs hel (ord_mem_Vs hel hωl) (ord_mem_Vs hel hωl))
  constructor
  · rintro ⟨β, hβ, h2⟩
    obtain ⟨δ, hg, h3⟩ := h.mem_hcs.1 ((h1 x).2 (exists_hcExt hlM hS hβ h2 hxl))
    exact ⟨δ, hg, h3.1⟩
  · rintro ⟨δ, hg, h2⟩
    obtain ⟨β, hβ, h3⟩ := (h1 x).1 (h.mem_hcs_of_inExt hl hb hg h2 hxl)
    exact ⟨β, hβ, h3.1⟩

end TowerHull

end DerivedModel
