module

public import DerivedModel.Section6.HomWadge
public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section7.Theorem7_2Tower

/-!
# `Hom*` and the complete set

Let `l` be a limit of Woodin cardinals, `H` a generic filter on `Col(ω, <l)`, and `T` a tree on
`ω × κ` whose projection codes the relations of a norm on a set of reals, for the elements of `ℝ*`
(`NormTree`). Let `X*` be the subset of `ℝ*` that is given by `T`. If `X*` is not in `Hom*`, then
every set in `Hom*` is Wadge reducible in `ℝ*` to a proper initial segment of the norm, or to `X*`
(`homstar_form`). Here a set is Wadge reducible to `B` if it is a continuous preimage of `B` or of
the complement of `B`.

* `gsc_mem_HomLt_of_nRel`: the initial segments of the norm at the elements of `V` are in
  `Hom_{<l}`.
* `Cor`: a real of an ultrapower as in Lemma 7.6 is equal to an element of `ℝ*`.
  `TowerReals.cor_transfer`, `TowerReals.cor_fun`: absolute relations and functions of reals agree.
  `TowerReals.cor_proj`: the projections of the tree and of its image.
* `exists_minimal_of_homstar`: a relation in `Hom*` without descending sequences in `ℝ*` is
  well-founded.
* `homstar_form`: the statement.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Sections of a tree in `Hom_{<l}` -/

section Sections

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l T U κ : V}

/-- The levels `V_ξ`, `ξ < l`, of `V` are countable sets of the derived model. -/
theorem ctblLevels_ground (hl : IsLimWoodin l) (H : Generic (levyCol l)) :
    CtblLevels H.chkEmb (InL.emb (opair (Rstar H) (Homstar H))) l := by
  refine ⟨hl.1, hl.omega_mem, fun ξ hξ => ?_⟩
  obtain ⟨β, hβ, h1⟩ := exists_isHC_levy hl (Vs_mem_Vs hl.1 hξ)
  have hγ := hl.1.2.2 _ hβ
  obtain ⟨K, hK⟩ := exists_isRestr H (hl.1.1.mem hγ) (hl.1.1.1 _ hγ)
  obtain ⟨y, hy⟩ := exists_hc_derivedM hl hγ hK
    ⟨_, h1 _ (hl.1.1.mem hγ) (mem_succ.2 (.inr rfl)) K⟩
  exact ⟨y.1, y.2.leC, hy.trans (hK.emb_chk _)⟩

/-- **Trees whose projections are complements in `ℝ*`.** If the trees `T` and `U` of `V` have
disjoint projections in `V`, and every element of `ℝ*` is in the projection of one of them, then the
projection of `T` in `V` is in `Hom_{<l}`. -/
theorem proj_mem_HomLt (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hκ : IsOrd κ) (hT : IsTreeOn T κ)
    (hU : IsTreeOn U κ) (hd : ∀ x, x ∈ proj T κ → x ∉ proj U κ)
    (hc : ∀ x, x ∈ Rstar H → x ∈ proj (H.chkEmb T) (H.chkEmb κ) ∨ x ∈ proj (H.chkEmb U) (H.chkEmb κ)) :
    proj T κ ∈ HomLt l omega := by
  rw [homLt_eq_uBk hl]
  refine mem_UBk.2 ⟨κ, T, ⟨κ, U, hT, hU, fun ℙ ⟨γ, hγ, hℙ⟩ J => ?_⟩, rfl⟩
  obtain ⟨ℙ', J', e, h1, -, h2⟩ := exists_small_copy hℙ J
  have h3 : ℙ'.P ∈ Vs l := isTrans_mem_Vs hl.1 h1 (ord_mem_Vs hl.1 hγ)
  have h4 := (ctblLevels_ground hl H).isCompl hκ hT hU hd
    (fun z hz => hc _ ((mem_Rl_derivedM_iff hl.1 H z).1 hz)) h3
  have h5 := h4.generic J'
  let i := equivEmb e
  have h6 : ∀ x, i (J'.chkEmb x) = J.chkEmb x := h2
  have h7 : proj (J.chkEmb T) (J.chkEmb κ) = Rl J.Ext \ proj (J.chkEmb U) (J.chkEmb κ) := by
    refine SetModel.ext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, i y = x := e.surjective x
    rw [mem_sdiff, ← h6, ← h6, ← h6, i.mem_proj_iff (J'.chkEmb.isTreeOn hT),
      i.mem_proj_iff (J'.chkEmb.isTreeOn hU), i.mem_Rl_iff, h5, mem_sdiff]
  rw [J.chkEmb.map_omega]
  exact h7

/-- Sections of the projection of a tree that are complements in `ℝ*` are in `Hom_{<l}`. -/
theorem gsc_mem_HomLt (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hκ : IsOrd κ) (hT : IsTreeOn T κ)
    {a b y : V} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) (hy : y ∈ Rl V)
    (hd : ∀ w, w ∈ Rl V → mk a (jn y w) ∈ proj T κ → mk b (jn y w) ∉ proj T κ)
    (hc : ∀ w, w ∈ Rstar H → mk (H.chkEmb a) (jn (H.chkEmb y) w) ∈ proj (H.chkEmb T) (H.chkEmb κ) ∨
      mk (H.chkEmb b) (jn (H.chkEmb y) w) ∈ proj (H.chkEmb T) (H.chkEmb κ)) :
    gsc a (proj T κ) y ∈ HomLt l omega := by
  rw [← proj_sctT ha hy]
  refine proj_mem_HomLt hl H hκ (isTreeOn_sctT ha hy hT) (isTreeOn_sctT hb hy hT) (fun x hx => ?_) fun x hx => ?_
  · rw [proj_sctT ha hy, mem_gsc] at hx
    rw [proj_sctT hb hy, mem_gsc]
    exact fun h => hd x hx.1 hx.2 h.2
  · have hx' := ((mem_Rstar hl.1.1 H).1 hx).1
    rw [H.chkEmb.mem_proj_sctT ha hy hx', H.chkEmb.mem_proj_sctT hb hy hx']
    exact hc x hx

omit [Countable V] in
theorem chk_mem_Rstar (hl : IsLimWoodin l) (H : Generic (levyCol l)) {x : V} (hx : x ∈ Rl V) :
    H.chkEmb x ∈ Rstar H := by
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, hK⟩ := exists_isRestr H (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  rw [← hK.emb_chk]
  exact (hK.emb_mem_Rstar hl.1.1 h0).2 (K.chkEmb.mem_Rl_iff.2 hx)

/-- **The initial segments of the norm are in `Hom_{<l}`.** Let the relations of the norm hold for
the reals in `ℝ*`. For `y ∈ X` in `V` the set of the codes of the pairs `u <* v` with `v ≤* y`, and
the set of the `u <* y`, belong to `Hom_{<l}`. -/
theorem gsc_mem_HomLt_of_nRel (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hκ : IsOrd κ) (hT : IsTreeOn T κ)
    (hN : NRel (Rstar H) (proj (H.chkEmb T) (H.chkEmb κ))) {y : V} (hy : y ∈ Rl V) (hyP : PtA (proj T κ) y) :
    gsc (num 3) (proj T κ) y ∈ HomLt l omega ∧ gsc (num 1) (proj T κ) y ∈ HomLt l omega := by
  have hA : ∀ x, x ∈ Rl V → (H.chkEmb x ∈ proj (H.chkEmb T) (H.chkEmb κ) ↔ x ∈ proj T κ) :=
    fun _ _ => H.chkEmb.mem_proj_iff hT
  have hR : H.chkEmb (Rl V) ⊆ Rstar H := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := H.chkEmb.mem_map.1 hx
    exact chk_mem_Rstar hl H hy
  have hN' : NRel (Rl V) (proj T κ) := (nRel_map_iff H.chkEmb hA (Subset.refl _)).1 (hN.mono hR)
  have hy' := hR _ (H.chkEmb.mem_iff.2 hy)
  have hyP' : PtA (proj (H.chkEmb T) (H.chkEmb κ)) (H.chkEmb y) := (ptA_map_iff H.chkEmb hA hy).2 hyP
  refine ⟨gsc_mem_HomLt hl H hκ hT (num_mem_omega 3) (num_mem_omega 4) hy (hN'.rel_not y · hy) fun w hw => ?_,
    gsc_mem_HomLt hl H hκ hT (num_mem_omega 1) (num_mem_omega 2) hy (fun w hw => hN'.not_both w y hw hy)
      fun w hw => ?_⟩
  · rw [H.chkEmb.map_num, H.chkEmb.map_num]
    exact hN.rel_or _ w hy' hw hyP'
  · rw [H.chkEmb.map_num, H.chkEmb.map_num]
    exact hN.lt_or w _ hw hy' hyP'

end Sections

/-! ### The reals of the ultrapower and `ℝ*` -/

section Correspondence

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {G : TowerUF V} {l T κ : V}
  {H : Generic (levyCol l)} {ℍ : ForcingNotion H.Ext} {K : Generic ℍ} {g : K.Ext}

/-- The real `d` of `Ult(V, G)` is the element `y` of `ℝ*`. -/
def Cor (K : Generic ℍ) (d : G.Ult) (y : H.Ext) : Prop :=
  y ∈ Rstar H ∧ RealOf G (K.chkEmb.comp H.chkEmb) d (K.chkEmb y)

omit [Countable V] in
theorem Cor.unique {d : G.Ult} {y y' : H.Ext} (h : Cor K d y) (h' : Cor K d y') : y = y' :=
  K.chkEmb.inj (h.2.unique h'.2)

namespace TowerReals

variable (h : TowerReals G l (K.chkEmb.comp H.chkEmb) g (K.chkEmb (Rstar H))) (hl : IsLimWoodin l)

include h hl

omit [Countable V]

omit hl in
theorem exists_cor {d : G.Ult} (hd : d ∈ Rl G.Ult) : ∃ y, Cor K d y := by
  obtain ⟨x, hx⟩ := h.exists_realOf d hd
  obtain ⟨y, hy, rfl⟩ := K.chkEmb.mem_map.1 ((h.realOf_iff x hx.2.1).1 ⟨d, hx⟩)
  exact ⟨y, hy, hx⟩

theorem exists_cor' {y : H.Ext} (hy : y ∈ Rstar H) : ∃ d : G.Ult, Cor K d y := by
  have hy' := ((mem_Rstar hl.1.1 H).1 hy).1
  obtain ⟨d, hd⟩ := (h.realOf_iff _ (K.chkEmb.mem_Rl_iff.2 hy')).2 (K.chkEmb.mem_iff.2 hy)
  exact ⟨d, hy, hd⟩

/-- An element of `ℝ*` is equal to at most one real of the ultrapower. -/
theorem cor_unique {d d' : G.Ult} {y : H.Ext} (hd : Cor K d y) (hd' : Cor K d' y) : d = d' := by
  obtain ⟨γ, hγ, -, s, d₁, rfl⟩ := h.exists_stage_incl hl (empty_mem_lim hl.1) d
  obtain ⟨δ, hδ, hγδ, t, d₂, rfl⟩ := h.exists_stage_incl hl hγ d'
  rw [← s.incl_incl₂ t hγδ] at hd ⊢
  have h1 := t.realOf hl.1.1 hδ h.mem_iff (t.incl_mem_Rl.1 hd.2.1)
  have h2 := t.realOf hl.1.1 hδ h.mem_iff (t.incl_mem_Rl.1 hd'.2.1)
  have h3 := (hd.2.unique h1).symm.trans (hd'.2.unique h2)
  have h4 := (t.E hl.1.1 hδ h.mem_iff).inj h3
  rw [show s.incl₂ t hγδ d₁ = d₂ from t.col.emb.inj h4]

/-- Finitely many reals that correspond to each other occur at one stage. -/
theorem exists_common_cor {n : ℕ} {d : Fin n → G.Ult} {y : Fin n → H.Ext} (hd : ∀ j, Cor K (d j) (y j)) :
    ∃ δ, ∃ hδ : δ ∈ l, ∃ (t : TowerStage G δ) (z : Fin n → t.M), ∀ j, z j ∈ Rl t.M ∧ d j = t.incl (z j) ∧
      K.chkEmb (y j) = t.E hl.1.1 hδ h.mem_iff (t.π (z j)) := by
  obtain ⟨δ, hδ, -, t, w, hw⟩ := h.exists_common hl (empty_mem_lim hl.1) (fun j => K.chkEmb (y j)) fun j =>
    ⟨(hd j).2.2.1, K.chkEmb.mem_iff.2 (hd j).1⟩
  have h1 : ∀ j, ∃ z, z ∈ Rl t.M ∧ w j = t.π z := fun j =>
    t.exists_real_eq ((t.E hl.1.1 hδ h.mem_iff).mem_Rl_iff.1 (hw j ▸ (hd j).2.2.1))
  choose z hz hz' using h1
  refine ⟨δ, hδ, t, z, fun j => ⟨hz j, ?_, by rw [← hz' j]; exact hw j⟩⟩
  have h2 := t.realOf hl.1.1 hδ h.mem_iff (hz j)
  rw [← hz' j, ← show K.chkEmb (y j) = _ from hw j] at h2
  exact h.cor_unique hl (hd j) ⟨(hd j).1, h2⟩

/-- **Transfer of absolute relations between reals.** -/
theorem cor_transfer {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P)
    (hab : ∀ {A B : ZModel.{u}} (e : EndEmb A B) (c : Fin n → A), (∀ j, c j ∈ Rl A) →
      (P B (fun j => e (c j)) ↔ P A c)) {d : Fin n → G.Ult} {y : Fin n → H.Ext}
    (hd : ∀ j, Cor K (d j) (y j)) : P ⟨G.Ult⟩ d ↔ P ⟨H.Ext⟩ y := by
  obtain ⟨δ, hδ, t, z, hz⟩ := h.exists_common_cor hl hd
  have h1 : d = fun j => t.incl (z j) := funext fun j => (hz j).2.1
  have h2 : (fun j => K.chkEmb (y j)) = fun j => t.E hl.1.1 hδ h.mem_iff (t.π (z j)) := funext fun j => (hz j).2.2
  have h3 : ∀ j, y j ∈ Rl H.Ext := fun j => ((mem_Rstar hl.1.1 H).1 (hd j).1).1
  have h4 := hab (A := ⟨H.Ext⟩) (B := ⟨K.Ext⟩) K.chkEmb y h3
  have h5 := hab (A := ⟨t.J.Ext⟩) (B := ⟨K.Ext⟩) (t.E hl.1.1 hδ h.mem_iff) (fun j => t.π (z j)) fun j =>
    t.col.emb.mem_Rl_iff.2 (hz j).1
  have h6 := hab (A := ⟨t.M⟩) (B := ⟨t.J.Ext⟩) t.col.emb z fun j => (hz j).1
  have h7 := TowerUF.up_incl_iff hP t.uf_sub z
  rw [h1]
  refine h7.trans (h6.symm.trans (h5.symm.trans (Iff.trans (iff_of_eq ?_) h4)))
  exact congrArg (P ⟨K.Ext⟩) h2.symm

/-- **Transfer of absolute functions of reals.** -/
theorem cor_fun {n : ℕ} {F : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hF : UP.{u} fun A (c : Fin (n + 1) → A) => c 0 = F A fun j => c j.succ)
    (hab : ∀ {A B : ZModel.{u}} (e : EndEmb A B) (c : Fin n → A), (∀ j, c j ∈ Rl A) →
      F A c ∈ Rl A ∧ e (F A c) = F B fun j => e (c j)) {d : Fin n → G.Ult} {y : Fin n → H.Ext}
    (hd : ∀ j, Cor K (d j) (y j)) : Cor K (F ⟨G.Ult⟩ d) (F ⟨H.Ext⟩ y) := by
  have h1 := (hab (A := ⟨G.Ult⟩) (B := ⟨G.Ult⟩) (EndEmb.id _) d fun j => (hd j).2.1).1
  obtain ⟨x, hx⟩ := h.exists_cor h1
  have h2 := (h.cor_transfer hl hF (fun {A B} e c hc => by
    rw [← (hab e _ fun j => hc j.succ).2]; exact e.eq_iff) (d := Fin.cons (F ⟨G.Ult⟩ d) d) (y := Fin.cons x y)
      fun j => by
        refine Fin.cases ?_ (fun j => ?_) j
        · exact hx
        · exact hd j).1 rfl
  have h3 : x = F ⟨H.Ext⟩ y := h2
  exact h3 ▸ hx

theorem cor_jn {d d' : G.Ult} {y y' : H.Ext} (hd : Cor K d y) (hd' : Cor K d' y') : Cor K (jn d d') (jn y y') :=
  h.cor_fun hl (F := fun _ c => jn (c 0) (c 1)) (by prove_up) (fun e c hc =>
    ⟨jn_mem (hc 0) (hc 1), e.map_jn (hc 0) (hc 1)⟩) (d := ![d, d']) (y := ![y, y']) fun j => by
      fin_cases j
      exacts [hd, hd']

theorem cor_mk {d : G.Ult} {y : H.Ext} (k : ℕ) (hd : Cor K d y) :
    Cor K (SetModel.mk (num k) d) (SetModel.mk (num k) y) :=
  h.cor_fun hl (F := fun _ c => SetModel.mk (num k) (c 0)) (by prove_up) (fun e c hc =>
    ⟨mk_mem (num_mem_omega k) (hc 0), by rw [e.map_mk (num_mem_omega k) (hc 0), e.map_num]⟩)
      (d := ![d]) (y := ![y]) fun j => by
      fin_cases j
      exact hd

theorem cor_odd {d : G.Ult} {y : H.Ext} (hd : Cor K d y) : Cor K (odd d) (odd y) :=
  h.cor_fun hl (F := fun _ c => odd (c 0)) (by prove_up) (fun e c hc =>
    ⟨odd_mem (hc 0), e.map_odd _⟩) (d := ![d]) (y := ![y]) fun j => by
      fin_cases j
      exact hd

theorem cor_cf {d d' : G.Ult} {y y' : H.Ext} (hd : Cor K d y) (hd' : Cor K d' y') : Cor K (cf d d') (cf y y') :=
  h.cor_fun hl (F := fun _ c => cf (c 0) (c 1)) (by prove_up) (fun e c hc =>
    ⟨cf_mem (hc 0) (hc 1), e.map_cf _ _⟩) (d := ![d, d']) (y := ![y, y']) fun j => by
      fin_cases j
      exacts [hd, hd']

theorem cor_tg {d : G.Ult} {y : H.Ext} (hd : Cor K d y) : tg d = ∅ ↔ tg y = ∅ :=
  h.cor_transfer hl (P := fun _ c => tg (c 0) = ∅) (by prove_up) (fun e c _ => by
    rw [← e.map_tg, ← e.map_empty]; exact e.eq_iff) (d := ![d]) (y := ![y]) fun j => by
      fin_cases j
      exact hd

/-- The rows of corresponding reals. The number of the row is given by a constant real. -/
theorem cor_rows {d : G.Ult} {y : H.Ext} (hd : Cor K d y) {n : G.Ult} (hn : n ∈ (omega : G.Ult)) :
    ∃ m, m ∈ (omega : H.Ext) ∧ Cor K (row n d) (row m y) ∧ Cor K (row (succ n) d) (row (succ m) y) := by
  obtain ⟨c, hc⟩ := h.exists_cor (cstR_mem hn)
  have h1 : app (cstR n) ∅ = n := app_cstR empty_mem_omega
  have h2 : app c ∅ ∈ (omega : H.Ext) :=
    (mem_Rl.1 ((mem_Rstar hl.1.1 H).1 hc.1).1).app_mem empty_mem_omega
  have h3 := h.cor_fun hl (F := fun _ c => row (app (c 0) ∅) (c 1)) (by prove_up) (fun e c hc =>
    ⟨row_mem (hc 1) ((mem_Rl.1 (hc 0)).app_mem empty_mem_omega), by
      rw [e.map_row, e.map_app, e.map_empty]⟩) (d := ![cstR n, d]) (y := ![c, y]) fun j => by
        fin_cases j
        exacts [hc, hd]
  have h4 := h.cor_fun hl (F := fun _ c => row (succ (app (c 0) ∅)) (c 1)) (by prove_up) (fun e c hc =>
    ⟨row_mem (hc 1) (succ_mem_omega ((mem_Rl.1 (hc 0)).app_mem empty_mem_omega)), by
      rw [e.map_row, e.map_succ, e.map_app, e.map_empty]⟩) (d := ![cstR n, d]) (y := ![c, y]) fun j => by
        fin_cases j
        exacts [hc, hd]
  refine ⟨app c ∅, h2, ?_, ?_⟩
  · have h5 : Cor K (row (app (cstR n) ∅) d) (row (app c ∅) y) := h3
    rwa [h1] at h5
  · have h5 : Cor K (row (succ (app (cstR n) ∅)) d) (row (succ (app c ∅)) y) := h4
    rwa [h1] at h5

/-- **The tree.** An element of `ℝ*` in the projection of `T` is in the projection of the image of
`T`. -/
theorem cor_proj (hT : IsTreeOn T κ) {d : G.Ult} {y : H.Ext} (hd : Cor K d y)
    (hy : y ∈ proj (H.chkEmb T) (H.chkEmb κ)) : d ∈ proj (G.j T) (G.j κ) := by
  obtain ⟨δ, hδ, t, z, hz⟩ := h.exists_common_cor hl (d := ![d]) (y := ![y]) fun j => by
    fin_cases j
    exact hd
  obtain ⟨-, h1, h2⟩ := hz 0
  have h1' : d = t.incl (z 0) := h1
  have h2' : K.chkEmb y = t.E hl.1.1 hδ h.mem_iff (t.π (z 0)) := h2
  have h3 : K.chkEmb y ∈ proj (K.chkEmb (H.chkEmb T)) (K.chkEmb (H.chkEmb κ)) :=
    (K.chkEmb.mem_proj_iff (H.chkEmb.isTreeOn hT)).2 hy
  have h4 : t.π (z 0) ∈ proj (t.J.chkEmb T) (t.J.chkEmb κ) := by
    refine ((t.E hl.1.1 hδ h.mem_iff).mem_proj_iff (t.J.chkEmb.isTreeOn hT)).1 ?_
    rw [t.E_chk, t.E_chk, ← h2']
    exact h3
  have h5 : IsTreeOn (t.uf.j T) (t.uf.j κ) :=
    (up_j_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) t.uf ![T, κ]).2 hT
  have h6 : z 0 ∈ proj (t.uf.j T) (t.uf.j κ) :=
    (t.col.emb.mem_proj_iff h5).1 (t.col.proj_subset T κ _ h4)
  rw [h1', ← t.incl_j, ← t.incl_j]
  exact (TowerUF.up_incl_iff (P := fun _ c => c 0 ∈ proj (c 1) (c 2)) (by prove_up) t.uf_sub
    ![z 0, t.uf.j T, t.uf.j κ]).2 h6

end TowerReals

end Correspondence

/-! ### Well-founded relations on `ℝ*` in `Hom*` -/

section Minimal

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {H : Generic (levyCol l)}

/-- **Minimal elements.** Let `A ∈ Hom*` be a relation on `ℝ*` without descending sequences in `ℝ*`.
Every nonempty set `Y ⊆ ℝ*` of `V[H]` has a minimal element: by `DC` for the reals in the derived
model, the relation is well-founded there, so it has a collapsing function. -/
theorem exists_minimal_of_homstar (hl : IsLimWoodin l) {A Y : H.Ext} (hA : A ∈ Homstar H)
    (hwf : ∀ r, r ∈ Rstar H → ∃ n, n ∈ (omega : H.Ext) ∧ jn (row (succ n) r) (row n r) ∉ A)
    (hY : Y ⊆ Rstar H) (hne : ∃ y, y ∈ Y) : ∃ x, x ∈ Y ∧ ∀ u, u ∈ Y → jn u x ∉ A := by
  let i := InL.emb (opair (Rstar H) (Homstar H))
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : DerivedM H, i A₀ = A := ⟨⟨A, (inL_right _ _).mem hA⟩, rfl⟩
  have hR : ∀ {x}, x ∈ Rstar H → ∃ y, y ∈ Rl (DerivedM H) ∧ i y = x := fun {x} hx =>
    ⟨⟨x, (inL_left _ _).mem hx⟩, (mem_Rl_derivedM_iff hl.1 H _).2 hx, rfl⟩
  have hdc := (theorem7_1 hl H).1.dc
  -- the relation is well-founded in the derived model
  have h1 : ∀ B, B ⊆ Rl (DerivedM H) → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ jn y x ∈ A₀ := by
    intro B hB ⟨x₀, hx₀⟩
    by_contra hcon
    push Not at hcon
    have hm : ∀ x y, opair x y ∈ sep (prod (Rl (DerivedM H)) (Rl (DerivedM H)))
        (fun p => pfst p ∈ B → psnd p ∈ B ∧ jn (psnd p) (pfst p) ∈ A₀) ↔
        (x ∈ Rl (DerivedM H) ∧ y ∈ Rl (DerivedM H)) ∧ (x ∈ B → y ∈ B ∧ jn y x ∈ A₀) := fun x y => by
      rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    obtain ⟨f, hf, hf0, hf1⟩ := hdc _ x₀ (hB _ hx₀) fun x hx => by
      by_cases hxB : x ∈ B
      · obtain ⟨y, hy, hyx⟩ := hcon x hxB
        exact ⟨y, hB y hy, (hm x y).2 ⟨⟨hx, hB y hy⟩, fun _ => ⟨hy, hyx⟩⟩⟩
      · exact ⟨x, hx, (hm x x).2 ⟨⟨hx, hx⟩, fun h => (hxB h).elim⟩⟩
    have h2 : ∀ n, n ∈ (omega : DerivedM H) → app f n ∈ B := fun n hn => by
      refine omega_induction (P := fun n => app f n ∈ B) (by prove_def) (hf0 ▸ hx₀) (fun n hn ih => ?_) hn
      exact (((hm _ _).1 (hf1 n hn)).2 ih).1
    obtain ⟨r, hr, hr1⟩ := exists_row hf
    obtain ⟨n', hn', h3⟩ := hwf (i r) ((mem_Rl_derivedM_iff hl.1 H r).1 hr)
    obtain ⟨n, hn, rfl⟩ := i.exists_omega hn'
    refine h3 ?_
    rw [← i.map_succ, ← i.map_row, ← i.map_row, hr1 _ (succ_mem_omega hn), hr1 _ hn,
      ← i.map_jn (hf.app_mem (succ_mem_omega hn)) (hf.app_mem hn), ← hA₀, i.mem_iff]
    exact (((hm _ _).1 (hf1 n hn)).2 (h2 n hn)).2
  obtain ⟨c, hc⟩ := exists_collapse (S := Rl (DerivedM H)) (R := fun y x => jn y x ∈ A₀) (by prove_def) h1
  have h2 : ∀ u x, u ∈ Rstar H → x ∈ Rstar H → jn u x ∈ A → app (i c) u ∈ app (i c) x := fun u x hu hx hux => by
    obtain ⟨u, hu', rfl⟩ := hR hu
    obtain ⟨x, hx', rfl⟩ := hR hx
    rw [← i.map_jn hu' hx', ← hA₀, i.mem_iff] at hux
    rw [← i.map_app, ← i.map_app, i.mem_iff]
    exact (hc x hx' _).2 ⟨u, hu', hux, rfl⟩
  -- an element of `Y` with an `∈`-minimal value
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, -, hz1⟩ := exists_minimal (x := repl Y (app (i c))) (P := fun _ => True)
    ⟨_, (mem_repl).2 ⟨y, hy, rfl⟩, trivial⟩
  obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
  exact ⟨x, hx, fun u hu hux =>
    hz1 _ (h2 u x (hY u hu) (hY x hx) hux) ((mem_repl).2 ⟨u, hu, rfl⟩) trivial⟩

end Minimal

/-! ### The sets in `Hom*` in terms of the complete set -/

section Main

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l T κ : V} {H : Generic (levyCol l)}

theorem mem_ptStar {y : H.Ext} :
    y ∈ ptStar H T κ ↔ y ∈ Rstar H ∧ PtA (proj (H.chkEmb T) (H.chkEmb κ)) y := mem_sep

/-- The hypotheses on the tree `T` on `ω × κ`: its projection codes the relations of a norm on a set
of reals, for the elements of `ℝ*`, and every nonempty set of reals of `V` has an element of least
norm. -/
structure NormTree (H : Generic (levyCol l)) (T κ : V) : Prop where
  ord : IsOrd κ
  tree : IsTreeOn T κ
  rel : NRel (Rstar H) (proj (H.chkEmb T) (H.chkEmb κ))
  wf : WfA (proj T κ)

variable {G : TowerUF V} {ℍ : ForcingNotion H.Ext} {K : Generic ℍ} {g : K.Ext}
  (h : TowerReals G l (K.chkEmb.comp H.chkEmb) g (K.chkEmb (Rstar H))) (hl : IsLimWoodin l)
  (hN : NormTree H T κ)

/-- The properties of the image of `V` in the ultrapower. -/
structure UltFacts (G : TowerUF V) (T κ l : V) : Prop where
  rel : NRel (Rl G.Ult) (proj (G.j T) (G.j κ))
  wf : WfA (proj (G.j T) (G.j κ))
  sec₃ : ∀ y, y ∈ Rl G.Ult → PtA (proj (G.j T) (G.j κ)) y →
    gsc (num 3) (proj (G.j T) (G.j κ)) y ∈ G.j (HomLt l omega)
  sec₁ : ∀ y, y ∈ Rl G.Ult → PtA (proj (G.j T) (G.j κ)) y →
    gsc (num 1) (proj (G.j T) (G.j κ)) y ∈ G.j (HomLt l omega)
  total : ∀ B C, B ∈ G.j (HomLt l omega) → C ∈ G.j (HomLt l omega) → WLe B C ∨ WLe C B
  down : ∀ B C, B ∈ G.j (HomLt l omega) → WLe C B → C ∈ G.j (HomLt l omega)

include hl hN in
theorem NormTree.ultFacts (G : TowerUF V) : UltFacts G T κ l := by
  have hR : H.chkEmb (Rl V) ⊆ Rstar H := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := H.chkEmb.mem_map.1 hx
    exact chk_mem_Rstar hl H hy
  have hN' : NRel (Rl V) (proj T κ) := (nRel_map_iff H.chkEmb (fun _ _ => H.chkEmb.mem_proj_iff hN.tree)
    (Subset.refl _)).1 (hN.rel.mono hR)
  have h1 := fun y hy hyP => gsc_mem_HomLt_of_nRel hl H hN.ord hN.tree hN.rel (y := y) hy hyP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (up_j_iff (P := fun M (c : Fin 2 → M) => NRel (Rl M) (proj (c 0) (c 1))) (by prove_up) G ![T, κ]).2 hN'
  · exact (up_j_iff (P := fun M (c : Fin 2 → M) => WfA (proj (c 0) (c 1))) (by prove_up) G ![T, κ]).2 hN.wf
  · exact (up_j_iff (P := fun M (c : Fin 3 → M) => ∀ y, y ∈ Rl M → PtA (proj (c 0) (c 1)) y →
      gsc (num 3) (proj (c 0) (c 1)) y ∈ c 2) (by simp only [num]; prove_up) G ![T, κ, HomLt l omega]).2
        fun y hy hyP => (h1 y hy hyP).1
  · exact (up_j_iff (P := fun M (c : Fin 3 → M) => ∀ y, y ∈ Rl M → PtA (proj (c 0) (c 1)) y →
      gsc (num 1) (proj (c 0) (c 1)) y ∈ c 2) (by simp only [num]; prove_up) G ![T, κ, HomLt l omega]).2
        fun y hy hyP => (h1 y hy hyP).2
  · exact (up_j_iff (P := fun M (c : Fin 1 → M) => ∀ B C, B ∈ c 0 → C ∈ c 0 → WLe B C ∨ WLe C B)
      (by prove_up) G ![HomLt l omega]).2 fun B C hB hC => HomLt.wLe_total hl hB hC
  · exact (up_j_iff (P := fun M (c : Fin 1 → M) => ∀ B C, B ∈ c 0 → WLe C B → C ∈ c 0)
      (by prove_up) G ![HomLt l omega]).2 fun B C hB hC => HomLt.of_wLe hl hB hC

include h hl hN

omit [Countable V] in
/-- The relations of the norm in `ℝ*` hold in the ultrapower. -/
theorem TowerReals.cor_norm {d e : G.Ult} {y w : H.Ext} (hd : Cor K d y) (he : Cor K e w) :
    (PtA (proj (H.chkEmb T) (H.chkEmb κ)) y → PtA (proj (G.j T) (G.j κ)) d) ∧
    (LtA (proj (H.chkEmb T) (H.chkEmb κ)) y w → LtA (proj (G.j T) (G.j κ)) d e) ∧
    (RiA (proj (H.chkEmb T) (H.chkEmb κ)) y w → RiA (proj (G.j T) (G.j κ)) d e) ∧
    (RoA (proj (H.chkEmb T) (H.chkEmb κ)) y w → RoA (proj (G.j T) (G.j κ)) d e) :=
  ⟨h.cor_proj hl hN.tree (h.cor_mk hl 0 hd), h.cor_proj hl hN.tree (h.cor_mk hl 1 (h.cor_jn hl he hd)),
    h.cor_proj hl hN.tree (h.cor_mk hl 3 (h.cor_jn hl hd he)),
    h.cor_proj hl hN.tree (h.cor_mk hl 4 (h.cor_jn hl hd he))⟩

/-- For `y ∈ X*` the initial segment of the norm at `y` is the same in `ℝ*` and in the ultrapower.
-/
theorem TowerReals.cor_riA_iff {d e : G.Ult} {y w : H.Ext} (hd : Cor K d y) (he : Cor K e w)
    (hy : PtA (proj (H.chkEmb T) (H.chkEmb κ)) y) :
    RiA (proj (G.j T) (G.j κ)) d e ↔ RiA (proj (H.chkEmb T) (H.chkEmb κ)) y w := by
  refine ⟨fun h1 => ?_, (h.cor_norm hl hN hd he).2.2.1⟩
  refine (hN.rel.rel_or y w hd.1 he.1 hy).resolve_right fun h2 => ?_
  exact (hN.ultFacts hl G).rel.rel_not d e hd.2.1 he.2.1 h1 ((h.cor_norm hl hN hd he).2.2.2 h2)

omit [Countable V] h hl hN in
/-- A set of the outer model is determined by the set of the ultrapower that is equal to it. -/
theorem setOf_unique_right {D : G.Ult} {B B' : H.Ext} (hD : SetOf G (K.chkEmb.comp H.chkEmb) D (K.chkEmb B))
    (hD' : SetOf G (K.chkEmb.comp H.chkEmb) D (K.chkEmb B')) : B = B' := by
  have key : ∀ {B B' : H.Ext}, SetOf G (K.chkEmb.comp H.chkEmb) D (K.chkEmb B) →
      SetOf G (K.chkEmb.comp H.chkEmb) D (K.chkEmb B') → ∀ x, x ∈ B → x ∈ B' := fun {B B'} h1 h2 x hx => by
    obtain ⟨d, hd⟩ := h1.2.1 _ (K.chkEmb.mem_iff.2 hx)
    exact K.chkEmb.mem_iff.1 ((h2.2.2 d _ hd).1 ((h1.2.2 d _ hd).2 (K.chkEmb.mem_iff.2 hx)))
  exact SetModel.ext fun x => ⟨key hD hD' x, key hD' hD x⟩

omit [Countable V] hN in
/-- A set of reals of the ultrapower and a subset of `ℝ*` with the same elements. -/
theorem TowerReals.setOf_of_cor {C : G.Ult} {B : H.Ext} (hC : C ⊆ Rl G.Ult) (hB : B ⊆ Rstar H)
    (h1 : ∀ d y, Cor K d y → (d ∈ C ↔ y ∈ B)) : SetOf G (K.chkEmb.comp H.chkEmb) C (K.chkEmb B) := by
  refine ⟨hC, fun x hx => ?_, fun d x hd => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := K.chkEmb.mem_map.1 hx
    obtain ⟨d, hd⟩ := h.exists_cor' hl (hB y hy)
    exact ⟨d, hd.2⟩
  · obtain ⟨y, hy⟩ := h.exists_cor hd.1
    obtain rfl := hy.2.unique hd
    rw [h1 d y hy, K.chkEmb.mem_iff]

omit hN in
/-- **A set below `X*`.** If a set in the image of `Hom_{<l}` is Wadge reducible to the image of a
set in `Hom*` and has the elements of `X*`, then `X* ∈ Hom*`. -/
theorem TowerReals.ptStar_mem_of_wLe {A : H.Ext} {C D : G.Ult} (hA : A ∈ Homstar H)
    (hD : SetOf G (K.chkEmb.comp H.chkEmb) D (K.chkEmb A)) (hC : C ∈ G.j (HomLt l omega)) (hCD : WLe C D)
    (h1 : ∀ d y, Cor K d y → (d ∈ C ↔ y ∈ ptStar H T κ)) : ptStar H T κ ∈ Homstar H := by
  obtain ⟨A', hA', h2⟩ := h.homstar_initial hl hA hD hC hCD
  have h3 := h.setOf_of_cor hl hCD.subset (fun y hy => (mem_ptStar.1 hy).1) h1
  rwa [setOf_unique_right h3 h2]

omit h hl hN

/-- **The sets in `Hom*`.** Let `T` be a tree whose projection codes the relations of a norm on a
set of reals, with `X*` nonempty and not in `Hom*`. Every set in `Hom*` is Wadge reducible in `ℝ*`
to a proper initial segment of the norm, or to `X*`. The code `c` of the reduction is a real of
`ℝ*`: the function is given by `odd c`, and `tg c` says whether the set is the preimage of the
initial segment or of `X*`, or the preimage of the complement.

The ultrapower `Ult(V, G)` has a new element `d₀` in the image of `X*`. The image of `Hom_{<l}`
contains the initial segments of the norm of the ultrapower, it is linearly ordered by Wadge
reducibility, and it has `Hom*` as an initial segment. Suppose that `A ∈ Hom*` is not reducible to
an initial segment given by an element of `X*`. If the initial segment at a new element `v` is
reducible to `A`, then it is in `Hom*`; the derived model satisfies dependent choice for reals, so
there is a new element of least norm, and the elements below it are those of `X*`, which puts `X*`
in `Hom*`. Otherwise let `v` be the element of least norm in the ultrapower whose initial segment is
not reducible to `A`. The set of the elements of smaller norm has the elements of `X*`, and it is
comparable with `A`. Since `X*` is not in `Hom*`, the set `A` is reducible to it.

This gives the inclusion of `Hom*` in the set of the Suslin and co-Suslin sets in the proof of
Theorem 7.2. The inclusion is stated by J. Steel and N. Trang, *AD⁺, derived models, and
Σ₁-reflection* (Theorem 3 and Remark 4, for the models with a largest Suslin cardinal with reference
to unpublished notes of Steel), and it follows from Theorem 8.13 of P. Koellner and W. H. Woodin,
*Large cardinals from determinacy*. The proofs in the literature use sharps. The argument here is a
different one. -/
theorem homstar_form (hl : IsLimWoodin l) (hN : NormTree H T κ) (hne : ∃ z, z ∈ ptStar H T κ)
    (hX : ptStar H T κ ∉ Homstar H) {A : H.Ext} (hA : A ∈ Homstar H) :
    ∃ c, c ∈ Rstar H ∧ ((∃ y, y ∈ ptStar H T κ ∧ ∀ w, w ∈ Rstar H →
      (w ∈ A ↔ (tg c = ∅ ↔ RiA (proj (H.chkEmb T) (H.chkEmb κ)) y (cf (odd c) w)))) ∨
      ∀ w, w ∈ Rstar H → (w ∈ A ↔ (tg c = ∅ ↔ PtA (proj (H.chkEmb T) (H.chkEmb κ)) (cf (odd c) w)))) := by
  obtain ⟨ℍ, K, g, G, h, d₀, y₀, hy₀, hd₀, hd₀', hy₀'⟩ := exists_new_point hl H hN.tree hX
  have Q := hN.ultFacts hl G
  obtain ⟨D, hD, hDA⟩ := h.homstar_subset hl hA
  by_contra hcon
  -- the initial segments at the elements of `X*` are below `A`
  have a1 : ∀ d y, Cor K d y → PtA (proj (H.chkEmb T) (H.chkEmb κ)) y →
      WLe (gsc (num 3) (proj (G.j T) (G.j κ)) d) D := fun d y hd hy => by
    refine (Q.total _ _ (Q.sec₃ d hd.2.1 ((h.cor_norm hl hN hd hd).1 hy)) hD).resolve_right fun hW => ?_
    obtain ⟨c, hc, -, h0⟩ := hW.exists_rd
    obtain ⟨c', hc'⟩ := h.exists_cor hc
    refine hcon ⟨c', hc'.1, .inl ⟨y, mem_ptStar.2 ⟨hd.1, hy⟩, fun w hw => ?_⟩⟩
    obtain ⟨e, he⟩ := h.exists_cor' hl hw
    have h1 := hDA.2.2 e _ he.2
    rw [K.chkEmb.mem_iff, h0, mem_rd, and_iff_right he.2.1, h.cor_tg hl hc'] at h1
    have h2 := h.cor_cf hl (h.cor_odd hl hc') he
    rw [← h1, mem_gsc, and_iff_right h2.2.1]
    exact iff_congr Iff.rfl (h.cor_riA_iff hl hN hd h2 hy)
  -- the initial segments at the new elements are not below `A`
  have a2 : ∀ v y₁, Cor K v y₁ → PtA (proj (G.j T) (G.j κ)) v → ¬ PtA (proj (H.chkEmb T) (H.chkEmb κ)) y₁ →
      ¬ WLe (gsc (num 3) (proj (G.j T) (G.j κ)) v) D := by
    intro v y₁ hv hvP hy₁ hW
    refine hX ?_
    obtain ⟨A', hA', hAv⟩ := h.homstar_initial hl hA hDA (Q.sec₃ v hv.2.1 hvP) hW
    obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨hz₀R, hz₀P⟩ := mem_ptStar.1 hz₀
    obtain ⟨e₀, he₀⟩ := h.exists_cor' hl hz₀R
    have m1 : ∀ d e, d ∈ Rl G.Ult → e ∈ Rl G.Ult → (jn d e ∈ gsc (num 3) (proj (G.j T) (G.j κ)) v ↔
        LtA (proj (G.j T) (G.j κ)) d e ∧ LeA (proj (G.j T) (G.j κ)) e v) := fun d e hd he => by
      rw [mem_gsc, and_iff_right (jn_mem hd he)]
      have h2 := Q.rel.rel v (jn d e) hv.2.1 (jn_mem hd he)
      rwa [evn_jn hd he, odd_jn hd he] at h2
    have m2 : ∀ d e y w, Cor K d y → Cor K e w → (jn y w ∈ A' ↔
        LtA (proj (G.j T) (G.j κ)) d e ∧ LeA (proj (G.j T) (G.j κ)) e v) := fun d e y w hd he => by
      rw [← m1 d e hd.2.1 he.2.1, hAv.2.2 _ _ (h.cor_jn hl hd he).2, K.chkEmb.mem_iff]
    -- every element outside `X*` is above `z₀`
    have m3 : ∀ u u', Cor K u u' → ¬ PtA (proj (H.chkEmb T) (H.chkEmb κ)) u' →
        LtA (proj (G.j T) (G.j κ)) e₀ u := fun u u' hu hu' =>
      (h.cor_norm hl hN he₀ hu).2.1 (hN.rel.out _ _ hz₀R hu.1 hz₀P hu')
    have hvv : LeA (proj (G.j T) (G.j κ)) v v := by
      obtain ⟨z, hz, h1⟩ := Q.wf (upair v v) (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hv.2.1)
        ⟨v, mem_upair.2 (.inl rfl)⟩ fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hvP
      have h2 := h1 v (mem_upair.2 (.inl rfl))
      rw [mem_upair, or_self] at hz
      rwa [hz] at h2
    -- there are no descending sequences in `ℝ*`
    have hwf : ∀ r, r ∈ Rstar H → ∃ n, n ∈ (omega : H.Ext) ∧ jn (row (succ n) r) (row n r) ∉ A' := by
      intro r hr
      by_contra hr'
      push Not at hr'
      obtain ⟨d, hd⟩ := h.exists_cor' hl hr
      have h1 : ∀ n, n ∈ (omega : G.Ult) → LtA (proj (G.j T) (G.j κ)) (row (succ n) d) (row n d) :=
        fun n hn => by
          obtain ⟨m, hm, h2, h3⟩ := h.cor_rows hl hd hn
          exact ((m2 _ _ _ _ h3 h2).1 (hr' m hm)).1
      have hro : ∀ n, n ∈ (omega : G.Ult) → row n d ∈ Rl G.Ult := fun n hn => row_mem hd.2.1 hn
      have h2 : ∀ z, z ∈ repl omega (fun n => row (succ n) d) ↔ ∃ n, n ∈ (omega : G.Ult) ∧ z = row (succ n) d :=
        fun z => mem_repl
      obtain ⟨z, hz, h3⟩ := Q.wf (repl omega fun n => row (succ n) d)
        (fun z hz => by
          obtain ⟨n, hn, rfl⟩ := (h2 z).1 hz
          exact hro _ (succ_mem_omega hn))
        ⟨_, (h2 _).2 ⟨∅, empty_mem_omega, rfl⟩⟩ fun z hz => by
          obtain ⟨n, hn, rfl⟩ := (h2 z).1 hz
          exact Q.rel.lt_left _ _ (hro _ (succ_mem_omega hn)) (hro _ hn) (h1 n hn)
      obtain ⟨n, hn, rfl⟩ := (h2 z).1 hz
      have hn' := succ_mem_omega hn
      exact Q.rel.not_both _ _ (hro _ (succ_mem_omega hn')) (hro _ hn') (h1 _ hn') (h3 _ ((h2 _).2 ⟨_, hn', rfl⟩))
    -- a new element of least norm
    obtain ⟨x', hx', hmin⟩ := exists_minimal_of_homstar hl hA' hwf
      (Y := sep (Rstar H) fun u => ¬ PtA (proj (H.chkEmb T) (H.chkEmb κ)) u ∧ jn z₀ u ∈ A')
      (fun u hu => ((mem_sep).1 hu).1)
      ⟨y₁, (mem_sep).2 ⟨hv.1, hy₁, (m2 _ _ _ _ he₀ hv).2 ⟨m3 _ _ hv hy₁, hvv⟩⟩⟩
    obtain ⟨hx'R, hx'P, hx'A⟩ := (mem_sep).1 hx'
    obtain ⟨x, hx⟩ := h.exists_cor' hl hx'R
    have hxv := ((m2 _ _ _ _ he₀ hx).1 hx'A).2
    have hCm : ∀ u, u ∈ sep (Rl G.Ult) (fun u => jn u x ∈ gsc (num 3) (proj (G.j T) (G.j κ)) v) ↔
        u ∈ Rl G.Ult ∧ jn u x ∈ gsc (num 3) (proj (G.j T) (G.j κ)) v := fun u => mem_sep
    have hC : WLe (sep (Rl G.Ult) fun u => jn u x ∈ gsc (num 3) (proj (G.j T) (G.j κ)) v)
        (gsc (num 3) (proj (G.j T) (G.j κ)) v) :=
      wLe_iff.2 ⟨fun u hu => ((hCm u).1 hu).1, _, isCts_jn_left hx.2.1, .inl fun u hu => by
        rw [app_lam hu, hCm, and_iff_right hu]⟩
    refine h.ptStar_mem_of_wLe hl hA hDA (Q.down _ _ (Q.sec₃ v hv.2.1 hvP) hC) (hC.trans hW) fun u u' hu => ?_
    rw [hCm, and_iff_right hu.2.1, m1 u x hu.2.1 hx.2.1, mem_ptStar, and_iff_right hu.1]
    constructor
    · rintro ⟨h2, -⟩
      by_contra h3
      exact hmin u' ((mem_sep).2 ⟨hu.1, h3, (m2 _ _ _ _ he₀ hu).2 ⟨m3 _ _ hu h3,
        Q.rel.trans _ _ _ hu.2.1 hx.2.1 hv.2.1 h2 hxv⟩⟩) ((m2 _ _ _ _ hu hx).2 ⟨h2, hxv⟩)
    · exact fun h2 => ⟨(h.cor_norm hl hN hu hx).2.1 (hN.rel.out _ _ hu.1 hx'R h2 hx'P), hxv⟩
  -- the element of least norm whose initial segment is not below `A`
  have hZ : ∀ v, v ∈ sep (Rl G.Ult) (fun v => PtA (proj (G.j T) (G.j κ)) v ∧
      ¬ WLe (gsc (num 3) (proj (G.j T) (G.j κ)) v) D) ↔ v ∈ Rl G.Ult ∧ PtA (proj (G.j T) (G.j κ)) v ∧
      ¬ WLe (gsc (num 3) (proj (G.j T) (G.j κ)) v) D := fun v => mem_sep
  obtain ⟨v, hv, hvm⟩ := Q.wf _ (fun v hv => ((hZ v).1 hv).1)
    ⟨d₀, (hZ d₀).2 ⟨hd₀.1, hd₀', a2 d₀ y₀ ⟨hy₀, hd₀⟩ hd₀' hy₀'⟩⟩ fun v hv => ((hZ v).1 hv).2.1
  obtain ⟨hvR, hvP, hvD⟩ := (hZ v).1 hv
  obtain ⟨y, hy⟩ := h.exists_cor hvR
  have hyP : ¬ PtA (proj (H.chkEmb T) (H.chkEmb κ)) y := fun h1 => hvD (a1 v y hy h1)
  have hC : ∀ u u', Cor K u u' → (u ∈ gsc (num 1) (proj (G.j T) (G.j κ)) v ↔ u' ∈ ptStar H T κ) := by
    intro u u' hu
    rw [mem_gsc, and_iff_right hu.2.1, mem_ptStar, and_iff_right hu.1]
    constructor
    · intro (h1 : LtA (proj (G.j T) (G.j κ)) u v)
      by_contra h2
      have h3 := Q.rel.lt_left _ _ hu.2.1 hvR h1
      exact Q.rel.not_both _ _ hu.2.1 hvR h1 (hvm u ((hZ u).2 ⟨hu.2.1, h3, a2 u u' hu h3 h2⟩))
    · exact fun h1 => (h.cor_norm hl hN hu hy).2.1 (hN.rel.out _ _ hu.1 hy.1 h1 hyP)
  have hCh := Q.sec₁ v hvR hvP
  rcases Q.total _ _ hCh hD with h1 | h1
  · exact hX (h.ptStar_mem_of_wLe hl hA hDA hCh h1 hC)
  · obtain ⟨c, hc, -, h0⟩ := h1.exists_rd
    obtain ⟨c', hc'⟩ := h.exists_cor hc
    refine hcon ⟨c', hc'.1, .inr fun w hw => ?_⟩
    obtain ⟨e, he⟩ := h.exists_cor' hl hw
    have h1 := hDA.2.2 e _ he.2
    rw [K.chkEmb.mem_iff, h0, mem_rd, and_iff_right he.2.1, h.cor_tg hl hc'] at h1
    have h2 := h.cor_cf hl (h.cor_odd hl hc') he
    rw [← h1, hC _ _ h2, mem_ptStar, and_iff_right h2.1]

end Main

end DerivedModel
