module

public import DerivedModel.Section7.Lemma7_6Systems
public import DerivedModel.Section7.ReflectionCodes
public import DerivedModel.Section7.ReflectionStages
public import DerivedModel.Section7.SymmetricExtensions

/-!
# `Hom*` and the image of `Hom_{<l}`

The end of the proof of Lemma 7.6 of J. R. Steel, *The derived model theorem*. Let `G` be an ultrafilter on
the tower `ℚ_{<l}` that is generic at cofinally many Woodin cardinals below `l`, such that the reals of
`Ult(V, G)` are the elements of `ℝ*` for a generic filter `H` on `Col(ω, <l)`.

* `TowerReals`: the hypotheses on `G`. `TowerReals.exists_common`: finitely many reals of `Ult(V, G)` belong to
  `V[G ∩ ℚ_{<δ}]` for some `δ < l`.
* `TowerReals.setOf_stage_of_subset`, `TowerReals.setOf_stage`: if `A = p[T]` in `V[G ∩ ℚ_{<γ}]`, then
  `σ(A) = p[T] ∩ ℝ*`.
* `TowerReals.exists_stage_gRestr`: every `H ↾ α`, `α < l`, belongs to some `V[G ∩ ℚ_{<δ}]`, `δ < l`.
  `TowerReals.exists_gRestr_stage`: every `G ∩ ℚ_{<δ}` belongs to some `V[H ↾ α]`, `α < l`.
* `TowerReals.exists_stage_tree`, `TowerReals.exists_restr_tree`: for `l ≤ l'`, the `l'`-absolutely
  complemented trees of the models `V[G ∩ ℚ_{<δ}]`, `δ < l`, are those of the models `V[H ↾ α]`, `α < l`.
* `TowerReals.exists_stage_homstar`, `TowerReals.exists_homstar_stage`: the sets in `Hom*` are the sets
  `p[T] ∩ ℝ*` for the `l`-absolutely complemented trees `T` of the models `V[G ∩ ℚ_{<δ}]`.
* `TowerReals.homstar_subset`: `Hom* ⊆ i_G(Hom_{<l})`. `TowerReals.homstar_initial`: it is an initial segment
  in the Wadge order.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Filters in two extensions -/

section Push

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] {ℙ ℚ : ForcingNotion V}

omit [IsZF U] in
/-- The image of a filter in a larger outer model. -/
theorem isImg_comp {W : Type u} [L.Structure W] [IsZF W] {i : EndEmb V W} {k : Generic ℙ} {x : W}
    (h : IsImg i k x) (e : EndEmb W U) : IsImg (e.comp i) k (e x) := fun u => by
  rw [e.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (h w).1 hw
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, (h _).2 ⟨q, hq, rfl⟩, rfl⟩

theorem emb_isImg_comp {W : Type u} [L.Structure W] [IsZF W] {i : EndEmb V W} {k : Generic ℙ} {x : W}
    (h : IsImg i k x) (e : EndEmb W U) (w : k.Ext) :
    IsImg.emb (isImg_comp h e) w = e (IsImg.emb h w) := by
  obtain ⟨a, rfl⟩ := k.val_surjective w
  rw [IsImg.emb_val, IsImg.emb_val, e.map_ev]; rfl

/-- The projection of a tree, restricted to a set of reals, in a larger model. -/
theorem map_projM_inter (e : EndEmb V U) {T Y : V} (hT : IsTr omega Y T) (R : V) :
    e (projM T omega Y ∩ R) = projM (e T) omega (e Y) ∩ e R := by
  refine e.eq_of fun u => ?_
  rw [mem_inter, e.mem_map]
  constructor
  · rintro ⟨h1, w, hw, rfl⟩
    rw [← e.map_omega, e.mem_projM_iff hT] at h1
    exact ⟨w, mem_inter.2 ⟨h1, hw⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← e.map_omega, e.mem_projM_iff hT]
    exact ⟨(mem_inter.1 hw).1, w, (mem_inter.1 hw).2, rfl⟩

/-- The image of the set `p[T] ∩ ℝ*` of `HomSym l H` in an outer model, for a tree `T` of `V[H ↾ β]`. -/
theorem map_homSym [Countable V] {κ β l : V}
    {H : Generic (levyCol κ)} (e : EndEmb H.Ext U) {K : Generic (levyCol β)} (hK : IsRestr H K) {Y T : K.Ext}
    (hT : IsAbsCompl (K.chkEmb l) omega Y T) : e (proj (hK.emb T) (hK.emb Y) ∩ Rstar H) =
      projM (e (hK.emb T)) omega (e (hK.emb Y)) ∩ e (Rstar H) := by
  obtain ⟨_, _, h1⟩ := hT
  have h2 := hK.emb.isTr h1.left
  rw [hK.emb.map_omega] at h2
  rw [← projM_omega]
  exact map_projM_inter e h2 _

end Push

section Small

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ ℚ : ForcingNotion V} {l : V}

/-- **Absolute complements in a larger extension.** Let `V[k] ⊆ V[k']` be extensions by posets of size less
than `l`. A tree that is `l`-absolutely complemented in `V[k]` is `l`-absolutely complemented in
`V[k']`. -/
theorem IsAbsCompl.push (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (hℚ : SizeLt ℚ.P l) {k : Generic ℙ}
    {k' : Generic ℚ} {s : k'.Ext} (hs : IsImg k'.chkEmb k s) {Y T : k.Ext}
    (hT : IsAbsCompl (k.chkEmb l) omega Y T) :
    IsAbsCompl (k'.chkEmb l) omega (IsImg.emb hs Y) (IsImg.emb hs T) := by
  obtain ⟨𝕋, h𝕋, J, e, he, -⟩ := exists_quotient_equiv hs
  obtain ⟨γ, hγ, h2⟩ := hℚ
  obtain ⟨Z, S, h1⟩ := hT
  have h3 := (h1.ext (hl.ext hℙ k) (.of_subset h𝕋 ⟨_, k.chkEmb.mem_iff.2 hγ, k.chkEmb.leC h2⟩) J).equiv e
  simp only [he, IsImg.emb_chk, (IsImg.emb hs).map_omega] at h3
  exact ⟨_, _, h3⟩

omit [Countable V] in
/-- For a set `a ∈ V_l` the model `V[K]` thinks that `a` is hereditarily countable, for every generic filter
`K` on `Col(ω, <γ)` with `γ < l` large enough. -/
theorem exists_isHC_levy (hl : IsLimWoodin l) {a : V} (ha : a ∈ Vs l) :
    ∃ β, β ∈ l ∧ ∀ γ, IsOrd γ → β ∈ γ → ∀ K : Generic (levyCol γ), IsHC (K.chkEmb a) := by
  obtain ⟨η, hη, h1⟩ := (mem_Vs' (V := V)).1 ha
  obtain ⟨β, hβ, h2⟩ := IsBeth.sizeLt_Vs hl.isBeth hη
  refine ⟨β, hβ, fun γ hγ hβγ K => ?_⟩
  have h3 : tc a ≼ᶜ β := (leC_of_subset (tc_subset (isTrans_Vs (hl.1.1.mem hη)) h1)).trans h2
  have h4 := (K.chkEmb.leC h3).trans (chkEmb_leC_omega hγ hβγ K)
  rwa [K.chkEmb.map_tc] at h4

end Small

/-! ### The reals of `Ult(V, G)` in the models `V[G ∩ ℚ_{<δ}]` -/

/-- The hypotheses on the ultrafilter `G`, which is given by a set `g` of the outer model `U`: it is generic at
cofinally many Woodin cardinals `δ < l`, and the set of the reals of `Ult(V, G)` is `R ∈ U`. -/
structure TowerReals {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] (G : TowerUF V)
    (l : V) (i : EndEmb V U) (g R : U) : Prop where
  mem_iff : ∀ a, a ∈ G.J ↔ a ∈ condQ l ∧ i a ∈ g
  exists_stage : ∀ β, β ∈ l → ∃ δ, δ ∈ l ∧ β ∈ δ ∧ Nonempty (TowerStage G δ)
  exists_realOf : ∀ d, d ∈ Rl G.Ult → ∃ x, RealOf G i d x
  realOf_iff : ∀ x, x ∈ Rl U → ((∃ d, RealOf G i d x) ↔ x ∈ R)

namespace TowerReals

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] {G : TowerUF V}
  {l γ δ : V} {i : EndEmb V U} {g R : U} (h : TowerReals G l i g R) (hl : IsLimWoodin l)

include h hl

/-- Every element of `Ult(V, G)` belongs to the range of `σ : Ult(V, G ∩ ℚ_{<δ}) → Ult(V, G)`, for a `δ < l`
above a given ordinal. -/
theorem exists_stage_incl (hγ : γ ∈ l) (d : G.Ult) :
    ∃ δ, δ ∈ l ∧ γ ⊆ δ ∧ ∃ (t : TowerStage G δ) (d' : t.M), d = t.incl d' := by
  obtain ⟨f, rfl⟩ := G.cls_surjective d
  have h1 := mem_condQ.1 ((h.mem_iff _).1 f.dm_mem).1
  have hβ := (mem_Vs hl.1.1).1 h1.1
  have hO := hl.1.1
  obtain ⟨δ, hδ, h3, ⟨t⟩⟩ := h.exists_stage _ (hO.union_mem hγ hβ)
  have hδO := hO.mem hδ
  have h4 : ∀ {ξ}, ξ ∈ l → ξ ⊆ γ ∪ rk f.dm → ξ ∈ δ := fun hξ h5 =>
    (((hO.mem hξ).subset_iff (hO.mem (hO.union_mem hγ hβ))).1 h5).elim (fun h5 => hδO.trans h5 h3)
      fun h5 => h5 ▸ h3
  refine ⟨δ, hδ, hδO.1 _ (h4 hγ fun x hx => mem_union.2 (.inl hx)), t, t.exists_incl ?_⟩
  exact mem_condQ.2 ⟨(mem_Vs hδO).2 (h4 hβ fun x hx => mem_union.2 (.inr hx)), h1.2⟩

/-- Every element of `R` is a real of some `V[G ∩ ℚ_{<δ}]`, `δ < l`. -/
theorem exists_stage_real (hγ : γ ∈ l) {x : U} (hx : x ∈ Rl U) (hxR : x ∈ R) :
    ∃ δ, ∃ hδ : δ ∈ l, γ ⊆ δ ∧ ∃ (t : TowerStage G δ) (y : t.J.Ext), y ∈ Rl t.J.Ext ∧
      x = t.E hl.1.1 hδ h.mem_iff y := by
  obtain ⟨d, hd⟩ := (h.realOf_iff x hx).2 hxR
  obtain ⟨δ, hδ, h1, t, d, rfl⟩ := h.exists_stage_incl hl hγ d
  have h2 := t.incl_mem_Rl.1 hd.1
  exact ⟨δ, hδ, h1, t, t.π d, t.col.emb.mem_Rl_iff.2 h2, hd.unique (t.realOf hl.1.1 hδ h.mem_iff h2)⟩

/-- The reals of `V[G ∩ ℚ_{<δ}]` belong to `R`. -/
theorem E_mem {t : TowerStage G δ} (hδ : δ ∈ l) {y : t.J.Ext} (hy : y ∈ Rl t.J.Ext) :
    t.E hl.1.1 hδ h.mem_iff y ∈ R := by
  obtain ⟨d, hd, rfl⟩ := t.exists_real_eq hy
  have h1 := t.realOf hl.1.1 hδ h.mem_iff hd
  exact (h.realOf_iff _ h1.2.1).1 ⟨_, h1⟩

/-- Finitely many elements of `R` are reals of some `V[G ∩ ℚ_{<δ}]`, for a `δ < l` above a given
ordinal. -/
theorem exists_common (hγ : γ ∈ l) : ∀ {n : ℕ} (x : Fin n → U), (∀ j, x j ∈ Rl U ∧ x j ∈ R) →
    ∃ δ, ∃ hδ : δ ∈ l, γ ⊆ δ ∧ ∃ (t : TowerStage G δ) (y : Fin n → t.J.Ext),
      ∀ j, x j = t.E hl.1.1 hδ h.mem_iff (y j)
  | 0, _, _ => by
      obtain ⟨δ, hδ, h1, ⟨t⟩⟩ := h.exists_stage _ hγ
      exact ⟨δ, hδ, (hl.1.1.mem hδ).1 _ h1, t, Fin.elim0, fun j => j.elim0⟩
  | n + 1, x, hx => by
      obtain ⟨β, hβ, hγβ, s, y, h1⟩ := exists_common hγ (fun j => x j.castSucc) fun j => hx _
      obtain ⟨δ, hδ, hβδ, t, w, -, h2⟩ := h.exists_stage_real hl hβ (hx (Fin.last n)).1 (hx (Fin.last n)).2
      refine ⟨δ, hδ, Subset.trans hγβ hβδ, t, Fin.snoc (fun j => s.step t hβδ (y j)) w, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using h2
      · simpa [s.E_step t hl.1.1 hβ hδ h.mem_iff hβδ] using h1 j

/-- **The image `σ(A)`.** Let `A = p[T]` in `V[G ∩ ℚ_{<γ}]`, for an `l'`-absolutely complemented tree `T` with
`l ≤ l'`. The embedding `σ : Ult(V, G ∩ ℚ_{<γ}) → Ult(V, G)` maps `A` to the set `p[T] ∩ R`. -/
theorem setOf_stage_of_subset [Countable V] {l' : V} (hl' : IsLimWoodin l') (hll : l ⊆ l') (s : TowerStage G γ)
    (hγ : γ ∈ l) {D : s.M} {Y T : s.J.Ext} (hT : IsAbsCompl (s.J.chkEmb l') omega Y T) (hD : s.π D = projM T omega Y) :
    SetOf G i (s.incl D) (projM (s.E hl.1.1 hγ h.mem_iff T) omega (s.E hl.1.1 hγ h.mem_iff Y) ∩ R) := by
  have hT' : IsTr omega Y T := let ⟨_, _, h1⟩ := hT; h1.left
  refine ⟨?_, fun x hx => ?_, fun d x hx => ?_⟩
  · refine (TowerUF.up_incl_iff (P := fun _ c => c 0 ⊆ Rl _) (by prove_up) s.uf_sub ![D]).2 ?_
    intro d hd
    refine s.col.emb.mem_Rl_iff.1 (?_ : s.π d ∈ _)
    have h1 : s.π d ∈ s.π D := (s.col.mem_iff _ _).2 hd
    rw [hD] at h1
    exact mem_Rl.2 (mem_projM.1 h1).1
  · obtain ⟨h1, h2⟩ := mem_inter.1 hx
    exact (h.realOf_iff x (mem_Rl.2 (mem_projM.1 h1).1)).2 h2
  · obtain ⟨δ, hδ, hγδ, t, d, rfl⟩ := h.exists_stage_incl hl hγ d
    have h1 := t.incl_mem_Rl.1 hx.1
    obtain rfl := hx.unique (t.realOf hl.1.1 hδ h.mem_iff h1)
    have h2 : t.E hl.1.1 hδ h.mem_iff (t.π d) ∈ R := h.E_mem hl hδ (t.col.emb.mem_Rl_iff.2 h1)
    rw [← s.incl_incl₂ t hγδ, t.incl_mem_iff, ← t.col.mem_iff, s.π_incl₂ t hγδ hl' (hll _ hγ) (hll _ hδ) hT hD,
      mem_inter, and_iff_left h2, ← s.E_step t hl.1.1 hγ hδ h.mem_iff hγδ, ← s.E_step t hl.1.1 hγ hδ h.mem_iff hγδ,
      ← (t.E hl.1.1 hδ h.mem_iff).map_omega]
    refine ((t.E hl.1.1 hδ h.mem_iff).mem_projM_iff ?_).symm
    rw [← (s.step t hγδ).map_omega]
    exact (s.step t hγδ).isTr hT'

/-- The image `σ(p[T])` for an `l`-absolutely complemented tree `T`. -/
theorem setOf_stage [Countable V] (s : TowerStage G γ) (hγ : γ ∈ l) {D : s.M} {Y T : s.J.Ext}
    (hT : IsAbsCompl (s.J.chkEmb l) omega Y T) (hD : s.π D = projM T omega Y) :
    SetOf G i (s.incl D) (projM (s.E hl.1.1 hγ h.mem_iff T) omega (s.E hl.1.1 hγ h.mem_iff Y) ∩ R) :=
  h.setOf_stage_of_subset hl hl (Subset.refl _) s hγ hT hD

/-- A set of reals of `V[G ∩ ℚ_{<γ}]` that is the projection of an `l`-absolutely complemented tree `T` is
the collapse of an element `D` of `i_γ(Hom_{<l})`, and `σ(D) = p[T] ∩ R` belongs to `i_G(Hom_{<l})`. This is
Corollary 5.6(2) at `γ`. -/
theorem exists_setOf_stage [Countable V] (s : TowerStage G γ) (hγ : γ ∈ l) {Y T : s.J.Ext}
    (hT : IsAbsCompl (s.J.chkEmb l) omega Y T) : ∃ D : s.M, s.π D = projM T omega Y ∧
      s.incl D ∈ G.j (HomLt l omega) ∧
      SetOf G i (s.incl D) (projM (s.E hl.1.1 hγ h.mem_iff T) omega (s.E hl.1.1 hγ h.mem_iff Y) ∩ R) := by
  have h1 := (corollary5_6_2 s.woodin s.col hl hγ).1 _ (s.mem_HomLt_of_isAbsCompl hl hγ hT)
  obtain ⟨D, hD⟩ := s.col.trans _ _ h1
  rw [hD] at h1
  refine ⟨D, hD.symm, ?_, h.setOf_stage hl s hγ hT hD.symm⟩
  rw [← s.incl_j]
  exact (s.incl_mem_iff).2 ((s.col.mem_iff _ _).1 h1)

end TowerReals

/-! ### The symmetric collapse -/

namespace TowerReals

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {G : TowerUF V} {l α γ δ : V}
  {H : Generic (levyCol l)} {U : Type u} [L.Structure U] [IsZF U] {f : EndEmb H.Ext U} {g : U}
  (h : TowerReals G l (f.comp H.chkEmb) g (f (Rstar H))) (hl : IsLimWoodin l)

include h hl

omit [Countable V] in
/-- **The filters `H ↾ α` in the models `V[G ∩ ℚ_{<δ}]`.** For every `α < l` the filter `H ↾ α` belongs to
`V[G ∩ ℚ_{<δ}]`, for some `δ < l`: it is hereditarily countable in some `V[H ↾ β]`, where it has a code
by reals of `ℝ*`, and these are reals of `Ult(V, G)`. -/
theorem exists_stage_gRestr (hα : α ∈ l) : ∃ δ, ∃ hδ : δ ∈ l, ∃ (t : TowerStage G δ) (y : t.J.Ext),
    t.E hl.1.1 hδ h.mem_iff y = f (gRestr H α) := by
  obtain ⟨β₀, hβ₀, h1⟩ := exists_isHC_levy hl (colP_mem_Vs hl.1 hl.omega_mem hα)
  obtain ⟨β, hβ, hβ₀β, hαβ, K₁, h2⟩ := exists_later H hl.1.1 (hl.1.2.2 _ hβ₀) hα
  have h3 := (h1 β (hl.1.1.mem hβ) (hβ₀β _ (mem_succ.2 (.inr rfl))) K₁).subset
    (y := K₁.gen ∩ K₁.chkEmb (colP α)) fun x hx => (mem_inter.1 hx).2
  obtain ⟨z, p, q, h4⟩ := exists_hCode h3
  have h5 := (h4.map h2.emb).map f
  have h6 : h2.emb (K₁.gen ∩ K₁.chkEmb (colP α)) = gRestr H α := by
    refine SetModel.ext fun u => ?_
    rw [h2.emb.map_inter, h2.emb_gen, h2.emb_chk, gRestr, gRestr, mem_inter, mem_inter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, H.chkEmb.subset_iff.2 (colP_mono hαβ) _ h.2⟩, h.2⟩⟩
  rw [h6] at h5
  have h7 : ∀ x, x ∈ Rl K₁.Ext → f (h2.emb x) ∈ Rl U ∧ f (h2.emb x) ∈ f (Rstar H) :=
    fun x hx => ⟨f.mem_Rl_iff.2 (h2.emb.mem_Rl_iff.2 hx),
      f.mem_iff.2 ((h2.emb_mem_Rstar hl.1.1 hβ).2 hx)⟩
  obtain ⟨δ, hδ, -, t, y, h8⟩ := h.exists_common hl hα
    ![f (h2.emb z), f (h2.emb p), f (h2.emb q)] fun j => by
      fin_cases j
      exacts [h7 _ h4.1.1, h7 _ h4.1.2.1, h7 _ h4.1.2.2]
  have h9 := h8 0
  have h10 := h8 1
  have h11 := h8 2
  change f (h2.emb z) = _ at h9
  change f (h2.emb p) = _ at h10
  change f (h2.emb q) = _ at h11
  rw [h9, h10, h11] at h5
  obtain ⟨w, hw, -⟩ := h5.exists_eq
  exact ⟨δ, hδ, t, w, hw⟩

omit [Countable V] in
/-- **The filters `G ∩ ℚ_{<γ}` in the models `V[H ↾ α]`.** Every `G ∩ ℚ_{<γ}` belongs to `V[H ↾ α]`, for
some `α < l`: it is hereditarily countable in `V[G ∩ ℚ_{<δ}]` for `δ > γ`, where it has a code by reals
of `Ult(V, G)`, and these are elements of `ℝ*`. -/
theorem exists_gRestr_stage (s : TowerStage G γ) (hγ : γ ∈ l) : ∃ α, α ∈ l ∧
    ∃ (K₁ : Generic (levyCol α)) (h₁ : IsRestr H K₁) (y : K₁.Ext),
      f (h₁.emb y) = g ∩ (f.comp H.chkEmb) (condQ γ) := by
  obtain ⟨δ, hδ, hγδ, ⟨t⟩⟩ := h.exists_stage _ hγ
  have h1 : IsHC (t.J.chkEmb (condQ γ)) := by
    have h2 : tc (condQ γ) ∈ Vs δ := isTrans_mem_Vs t.lim (tc_subset (isTrans_Vs s.lim.1)
      fun x hx => (mem_condQ.1 hx).1) (Vs_mem_Vs t.lim hγδ)
    have h3 := Generic.chk_leC_omega t.hasStrongEmb t.J h2
    rwa [t.J.chkEmb.map_tc] at h3
  have hγδ' : γ ⊆ δ := t.lim.1.1 _ hγδ
  obtain ⟨z, p, q, h4⟩ := exists_hCode (h1.subset (y := t.J.gen ∩ t.J.chkEmb (condQ γ))
    fun x hx => (mem_inter.1 hx).2)
  have h5 := h4.map (t.E hl.1.1 hδ h.mem_iff)
  have h6 : t.E hl.1.1 hδ h.mem_iff (t.J.gen ∩ t.J.chkEmb (condQ γ)) =
      g ∩ (f.comp H.chkEmb) (condQ γ) := by
    refine SetModel.ext fun u => ?_
    rw [(t.E hl.1.1 hδ h.mem_iff).map_inter, t.E_chk, TowerStage.E, IsImg.emb_gen, mem_inter, mem_inter,
      mem_inter]
    exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1,
      (f.comp H.chkEmb).subset_iff.2 (condQ_mono s.lim.1 t.lim.1 hγδ') _ h1.2⟩, h1.2⟩⟩
  rw [h6] at h5
  -- the code consists of elements of `ℝ*`
  have h7 : ∀ x, x ∈ Rl t.J.Ext → ∃ y, y ∈ Rstar H ∧ t.E hl.1.1 hδ h.mem_iff x = f y := fun x hx =>
    f.mem_map.1 (h.E_mem hl hδ hx)
  obtain ⟨z', hz, hz'⟩ := h7 _ h4.1.1
  obtain ⟨p', hp, hp'⟩ := h7 _ h4.1.2.1
  obtain ⟨q', hq, hq'⟩ := h7 _ h4.1.2.2
  obtain ⟨α, hα, -, K₁, h₁, y, -, h8⟩ := exists_common_isRestr H hl.1.1 hγ ![z', p', q'] fun j => by
    fin_cases j
    exacts [hz, hp, hq]
  have h9 := h8 0
  have h10 := h8 1
  have h11 := h8 2
  change z' = _ at h9
  change p' = _ at h10
  change q' = _ at h11
  rw [hz', hp', hq', h9, h10, h11] at h5
  obtain ⟨w, hw, -⟩ := HCode.exists_eq (f.comp h₁.emb) h5
  exact ⟨α, hα, K₁, h₁, w, hw⟩

/-- **Trees of the models `V[H ↾ α]`.** Let `l ≤ l'`. Every tree that is `l'`-absolutely complemented in some
`V[H ↾ α]`, `α < l`, is a tree that is `l'`-absolutely complemented in some `V[G ∩ ℚ_{<δ}]`, `δ < l`. -/
theorem exists_stage_tree {l' : V} (hl' : IsLimWoodin l') (hll : l ⊆ l') (hα : α ∈ l) {K₁ : Generic (levyCol α)}
    (h₁ : IsRestr H K₁) {Y T : K₁.Ext} (hT : IsAbsCompl (K₁.chkEmb l') omega Y T) :
    ∃ δ, ∃ hδ : δ ∈ l, ∃ (t : TowerStage G δ) (Y' T' : t.J.Ext), IsAbsCompl (t.J.chkEmb l') omega Y' T' ∧
      t.E hl.1.1 hδ h.mem_iff T' = f (h₁.emb T) ∧ t.E hl.1.1 hδ h.mem_iff Y' = f (h₁.emb Y) := by
  obtain ⟨δ, hδ, t, y, hy⟩ := h.exists_stage_gRestr hl hα
  have h1 : IsImg (f.comp H.chkEmb) K₁ (f (gRestr H α)) := isImg_comp h₁ f
  have h2 : IsImg t.J.chkEmb K₁ y :=
    IsImg.pull (t.isImg hl.1.1 hδ h.mem_iff) (by
      rw [show IsImg.emb (t.isImg hl.1.1 hδ h.mem_iff) y = _ from hy]; exact h1)
  have h3 : ∀ w, t.E hl.1.1 hδ h.mem_iff (IsImg.emb h2 w) = f (h₁.emb w) := fun w =>
    (emb_emb_isImg h1 (t.isImg hl.1.1 hδ h.mem_iff) h2 hy w).trans (emb_isImg_comp h₁ f w)
  exact ⟨δ, hδ, t, _, _, hT.push hl' (sizeLt_levyCol hl' (hll _ hα)) (t.sizeLt_P (hll _ hδ)) h2, h3 _, h3 _⟩

/-- **Trees of the models `V[G ∩ ℚ_{<γ}]`.** Let `l ≤ l'`. Every tree that is `l'`-absolutely complemented in some
`V[G ∩ ℚ_{<γ}]`, `γ < l`, is a tree that is `l'`-absolutely complemented in some `V[H ↾ α]`, `α < l`. -/
theorem exists_restr_tree {l' : V} (hl' : IsLimWoodin l') (hll : l ⊆ l') (s : TowerStage G γ) (hγ : γ ∈ l)
    {Y T : s.J.Ext} (hT : IsAbsCompl (s.J.chkEmb l') omega Y T) :
    ∃ α, α ∈ l ∧ ∃ (K₁ : Generic (levyCol α)) (h₁ : IsRestr H K₁) (Y' T' : K₁.Ext),
      IsAbsCompl (K₁.chkEmb l') omega Y' T' ∧ f (h₁.emb T') = s.E hl.1.1 hγ h.mem_iff T ∧
        f (h₁.emb Y') = s.E hl.1.1 hγ h.mem_iff Y := by
  obtain ⟨α, hα, K₁, h₁, y, hy⟩ := h.exists_gRestr_stage hl s hγ
  have h1 : IsImg (f.comp H.chkEmb) K₁ (f (gRestr H α)) := isImg_comp h₁ f
  have h2 : ∀ w, IsImg.emb h1 w = f (h₁.emb w) := emb_isImg_comp h₁ f
  have h3 : IsImg K₁.chkEmb s.J y :=
    IsImg.pull h1 (by rw [h2, hy]; exact s.isImg hl.1.1 hγ h.mem_iff)
  have h4 : ∀ w, f (h₁.emb (IsImg.emb h3 w)) = s.E hl.1.1 hγ h.mem_iff w := fun w =>
    (h2 _).symm.trans (emb_emb_isImg (s.isImg hl.1.1 hγ h.mem_iff) h1 h3 ((h2 _).trans hy) w)
  exact ⟨α, hα, K₁, h₁, _, _, hT.push hl' (s.sizeLt_P (hll _ hγ)) (sizeLt_levyCol hl' (hll _ hα)) h3, h4 _, h4 _⟩

/-- **The sets in `Hom*` are projections of trees of the models `V[G ∩ ℚ_{<δ}]`.** -/
theorem exists_stage_homstar {A : H.Ext} (hA : A ∈ Homstar H) : ∃ δ, ∃ hδ : δ ∈ l, ∃ (t : TowerStage G δ)
    (Y T : t.J.Ext), IsAbsCompl (t.J.chkEmb l) omega Y T ∧
      f A = projM (t.E hl.1.1 hδ h.mem_iff T) omega (t.E hl.1.1 hδ h.mem_iff Y) ∩ f (Rstar H) := by
  obtain ⟨α, hα, K₁, h₁, Y, T, hT, rfl⟩ := (mem_Homstar hl.1.1 H).1 hA
  obtain ⟨δ, hδ, t, Y', T', hT', h2, h3⟩ := h.exists_stage_tree hl hl (Subset.refl _) hα h₁ hT
  exact ⟨δ, hδ, t, Y', T', hT', by rw [h2, h3]; exact map_homSym f h₁ hT⟩

/-- **The projections of the trees of the models `V[G ∩ ℚ_{<γ}]` are in `Hom*`.** -/
theorem exists_homstar_stage (s : TowerStage G γ) (hγ : γ ∈ l) {Y T : s.J.Ext}
    (hT : IsAbsCompl (s.J.chkEmb l) omega Y T) : ∃ A, A ∈ Homstar H ∧
      f A = projM (s.E hl.1.1 hγ h.mem_iff T) omega (s.E hl.1.1 hγ h.mem_iff Y) ∩ f (Rstar H) := by
  obtain ⟨α, hα, K₁, h₁, Y', T', hT', h2, h3⟩ := h.exists_restr_tree hl hl (Subset.refl _) s hγ hT
  exact ⟨_, (mem_Homstar hl.1.1 H).2 ⟨α, hα, K₁, h₁, _, _, hT', rfl⟩, by
    rw [← h2, ← h3]; exact map_homSym f h₁ hT'⟩

/-- **`Hom* ⊆ i_G(Hom_{<l})`.** -/
theorem homstar_subset {A : H.Ext} (hA : A ∈ Homstar H) :
    ∃ D, D ∈ G.j (HomLt l omega) ∧ SetOf G (f.comp H.chkEmb) D (f A) := by
  obtain ⟨δ, hδ, t, Y, T, hT, h1⟩ := h.exists_stage_homstar hl hA
  obtain ⟨D, -, h2, h3⟩ := h.exists_setOf_stage hl t hδ hT
  exact ⟨_, h2, h1 ▸ h3⟩

omit [Countable V] hl in
/-- A set of reals of `Ult(V, G)` is determined by the set of the outer model that is equal to it. -/
theorem setOf_unique {D D' : G.Ult} {B : U} (hD : SetOf G (f.comp H.chkEmb) D B)
    (hD' : SetOf G (f.comp H.chkEmb) D' B) : D = D' := by
  refine SetModel.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨x, hx⟩ := h.exists_realOf d (hD.1 d hd)
    exact (hD'.2.2 d x hx).2 ((hD.2.2 d x hx).1 hd)
  · obtain ⟨x, hx⟩ := h.exists_realOf d (hD'.1 d hd)
    exact (hD.2.2 d x hx).2 ((hD'.2.2 d x hx).1 hd)

/-- **`Hom*` is an initial segment of `i_G(Hom_{<l})`** in the Wadge order. Let `A ∈ Hom*` be the set `D` of
reals of `Ult(V, G)`, and let `D' ∈ i_G(Hom_{<l})` be Wadge reducible to `D`. For some `δ < l` both sets belong
to the range of `σ : Ult(V, G ∩ ℚ_{<δ}) → Ult(V, G)`. By Corollary 5.6(2) at `δ`, the preimage of `D'` is in
`Hom_{<l}` of `V[G ∩ ℚ_{<δ}]`, and its image under `σ` is in `Hom*`. -/
theorem homstar_initial {A : H.Ext} {D D' : G.Ult} (hA : A ∈ Homstar H)
    (hD : SetOf G (f.comp H.chkEmb) D (f A)) (hD' : D' ∈ G.j (HomLt l omega))
    (hDD : WLe D' D) :
    ∃ A', A' ∈ Homstar H ∧ SetOf G (f.comp H.chkEmb) D' (f A') := by
  obtain ⟨γ, hγ, s, Y, T, hT, h1⟩ := h.exists_stage_homstar hl hA
  obtain ⟨D₁, h2, -, h3⟩ := h.exists_setOf_stage hl s hγ hT
  obtain rfl := h.setOf_unique hD (h1 ▸ h3)
  obtain ⟨δ, hδ, hγδ, t, D₂, rfl⟩ := h.exists_stage_incl hl hγ D'
  rw [← s.incl_incl₂ t hγδ] at hDD
  have h4 : WLe D₂ (s.incl₂ t hγδ D₁) :=
    (TowerUF.up_incl_iff (P := fun _ c => WLe (c 0) (c 1)) (by prove_up) t.uf_sub ![D₂, s.incl₂ t hγδ D₁]).1 hDD
  have hR : t.col.emb (Rl t.M) = Rl t.J.Ext := by
    rw [← t.col.j_Rl t.hasStrongEmb]
    exact congrArg t.π ((up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) t.uf ![Rl V]).2 rfl).symm
  have h5 : WLe (t.π D₂) (t.π (s.incl₂ t hγδ D₁)) := (t.col.emb.wLe_iff hR).2 h4
  have h6 : t.π (s.incl₂ t hγδ D₁) ∈ HomLt (t.J.chkEmb l) omega := by
    rw [s.π_incl₂ t hγδ hl hγ hδ hT h2]
    exact t.mem_HomLt_of_isAbsCompl hl hδ (hT.push hl (s.sizeLt_P hγ) (t.sizeLt_P hδ) (TowerStage.isImg₂ hγδ))
  have h7 : t.π D₂ ∈ towJ t.J t.π (HomLt l omega) := by
    rw [← t.incl_j, t.incl_mem_iff] at hD'
    exact (t.col.mem_iff _ _).2 hD'
  have h8 := (corollary5_6_2 t.woodin t.col hl hδ).2 _ _ h6 h7 h5
  rw [homLt_eq_uBk (hl.ext (t.sizeLt_P hδ) t.J)] at h8
  obtain ⟨Y', T', hT', h9⟩ := mem_UBk.1 h8
  obtain ⟨A', hA', h10⟩ := h.exists_homstar_stage hl t hδ hT'
  exact ⟨A', hA', h10 ▸ h.setOf_stage hl t hδ hT' h9⟩

end TowerReals

end DerivedModel
