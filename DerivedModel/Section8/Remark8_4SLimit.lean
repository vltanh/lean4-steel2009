module

public import DerivedModel.Section8.Remark8_4SLimitImage
public import DerivedModel.Section8.Remark8_4SLimitSymmetric

/-!
# Small forcing does not change `L(Hom_{<l})`

Let `N` be a countable model of ZFC, let `l` be a limit of limits of Woodin cardinals, and let
`Hom_{<l}` be sealed. `SealedLt.relP_iff`: a property of `Hom_{<l}`, of `p[T]` and of a real holds
in `L(Hom_{<l})` of `N` if and only if it holds in `L(Hom_{<l})` of `N[G]`, where `G` is generic for
a forcing notion in `V_l` and `T` is an `l`-absolutely complemented tree.

The proof. Let `M` be `N` or `N[G]`, and let `κ < l` be a limit of Woodin cardinals above the
forcing notion.

1. Let `θ` be a Woodin cardinal between `κ` and `l`. By Sublemma 7.7 at `κ`, there is a generic
  filter `K` on the countable tower at `θ` such that `K ∩ ℚ_{<δ}` is generic for every successor
  Woodin cardinal `δ < κ` (`towerAt`).
2. The direct limit of the ultrapowers by these filters embeds in the ultrapower by `K`. Hence it
  has a collapse in `M[K]`, with the ordinals of `M[K]` (`exists_limitTower`).
3. In an extension of `M[K]` there is a generic filter `H` on `Col(ω, <κ)` over `M` such that `ℝ*_H`
  is the set of the reals of the limit. This follows from the levels of the limit
  (`LimitColl.realLevels`).
4. The limit map sends `p[T]` at a stage to `p[T] ∩ ℝ*_H`, by the correctness of the towers
  (`LimitColl.map_stage`). By sealing at the stages, with `l` as the bound, it sends `Hom_{<l}` to
  the set `HomSym l H` of the sets `p[T] ∩ ℝ*_H`, for the trees `T` that are `l`-absolutely
  complemented in some `M[H ↾ α]`, `α < κ` (`LimitColl.map_homSym_eq`). So the truth in
  `L(Hom_{<l})` of `M` is the truth in `L(HomSym l H)` of `M[H]`
  (`SealedTow.exists_relP_homSym_iff`).
5. The filters over `N` and over `N[G]` can be different, but the truth in `L(HomSym l H)` is the
  same for all filters over `N` and over `N[G]` (`relP_homSym_ext`): each filter over `N[G]` can be
  replaced by one over `N` with the same models `N[H ↾ α]`, and `Col(ω, <κ)` is homogeneous.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, statement (16.1) in the proof of
  Lemma 32. The differences are listed at `SealedLt.relP_iff`.
* J. R. Steel, *The derived model theorem*, Sublemma 7.7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### A larger outer model -/

section Larger

variable {V U W : Type u} [L.Structure V] [L.Structure U] [L.Structure W] [IsZFC V] [IsZF U] [IsZF W] {G : TowerUF V}
  {κ : V} {i : EndEmb V U} {i' : EndEmb V W} {g R : U} {ρ : EndEmb G.Ult U}

/-- A real of `Ult(V, G)` in a larger outer model. -/
theorem RealOf.map {d : G.Ult} {x : U} (h : RealOf G i d x) (e : EndEmb U W) (he : ∀ x, e (i x) = i' x) :
    RealOf G i' d (e x) := by
  refine ⟨h.1, e.mem_Rl_iff.2 h.2.1, fun n m hn hm => ?_⟩
  rw [← he, ← he, ← e.map_app, e.eq_iff]
  exact h.2.2 n m hn hm

/-- The hypotheses on the limit hold in a larger outer model with the same ordinals. -/
theorem LimitColl.map (h : LimitColl G κ i g R ρ) (e : EndEmb U W) (he : ∀ x, e (i x) = i' x)
    (hO : ∀ α : W, IsOrd α → ∃ β, e β = α) : LimitColl G κ i' (e g) (e R) (e.comp ρ) where
  reals := {
    mem_iff := fun a => (h.reals.mem_iff a).trans (and_congr_right fun _ => by rw [← he, e.mem_iff])
    exists_stage := h.reals.exists_stage
    exists_realOf := fun d hd => ⟨_, (h.realOf d hd).map e he⟩
    realOf_iff := fun x hx => by
      rw [e.mem_map]
      constructor
      · rintro ⟨d, hd⟩
        have h1 := h.realOf d hd.1
        exact ⟨_, (h.reals.realOf_iff _ h1.2.1).1 ⟨d, h1⟩, hd.unique (h1.map e he)⟩
      · rintro ⟨x, hxR, rfl⟩
        obtain ⟨d, hd⟩ := (h.reals.realOf_iff x (e.mem_Rl_iff.1 hx)).2 hxR
        exact ⟨d, hd.map e he⟩ }
  ord α hα := by
    obtain ⟨β, rfl⟩ := hO α hα
    obtain ⟨d, rfl⟩ := h.ord β (e.isOrd_iff.1 hα)
    exact ⟨d, rfl⟩
  realOf d hd := (h.realOf d hd).map e he

end Larger

/-! ### The image of `Hom_{<l}` and the symmetric collapse -/

section Collapse

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {κ l : V}

/-- **The image of `Hom_{<l}` in the symmetric collapse.** Let `H` be a generic filter on
`Col(ω, <κ)` such that `ℝ*` is the set of the reals of the limit. If `Hom_{<l}` is sealed, then the
limit map sends `Hom_{<l}` to `HomSym l H`: the models `V[H ↾ α]`, `α < κ`, and the stages of the
limit have the same `l`-absolutely complemented trees. -/
theorem LimitColl.map_homSym_eq {U : Type u} [L.Structure U] [IsZF U] {G : TowerUF V} {H : Generic (levyCol κ)}
    {f : EndEmb H.Ext U} {g : U} {ρ : EndEmb G.Ult U} (h : LimitColl G κ (f.comp H.chkEmb) g (f (Rstar H)) ρ)
    (hκ : IsLimWoodin κ) (hl : IsLimWoodin l) (hκl : κ ∈ l) (hs : SealedTow l) :
    ρ (G.j (HomLt l omega)) = f (HomSym l H) := by
  have hll := hl.1.1.1 _ hκl
  refine SetModel.ext fun A => ?_
  rw [h.mem_map_homLt hκ hl hκl hs, f.mem_map]
  constructor
  · rintro ⟨δ, hδ, t, Y, T, hT, rfl⟩
    obtain ⟨α, hα, K₁, h₁, Y', T', hT', h2, h3⟩ := h.reals.exists_restr_tree hκ hl hll t hδ hT
    refine ⟨_, (mem_homSym hκ.1.1 l H).2 ⟨α, hα, K₁, h₁, Y', T', hT', rfl⟩, ?_⟩
    rw [← h2, ← h3]
    exact (map_homSym f h₁ hT').symm
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨α, hα, K₁, h₁, Y, T, hT, rfl⟩ := (mem_homSym hκ.1.1 l H).1 hA
    obtain ⟨δ, hδ, t, Y', T', hT', h2, h3⟩ := h.reals.exists_stage_tree hκ hl hll hα h₁ hT
    refine ⟨δ, hδ, t, Y', T', hT', ?_⟩
    rw [h2, h3]
    exact map_homSym f h₁ hT

/-- **The truth in `L(Hom_{<l})` is the truth in `L(HomSym l H)`.** Let `κ < l` be limits of Woodin
cardinals, and let `Hom_{<l}` be sealed. For some generic filter `H` on `Col(ω, <κ)`, a property of
`Hom_{<l}`, of the projection of an `l`-absolutely complemented tree and of a real holds in
`L(Hom_{<l})` if and only if it holds of `HomSym l H`, `p[T] ∩ ℝ*` and the real in `L(HomSym l H)`
of `V[H]`. -/
theorem SealedTow.exists_relP_homSym_iff (hκ : IsLimWoodin κ) (hl : IsLimWoodin l) (hκl : κ ∈ l) (hs : SealedTow l) :
    ∃ H : Generic (levyCol κ), ∀ {Φ : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop}, UP Φ → ∀ {Y T r : V},
      IsAbsCompl l omega Y T → r ∈ Rl V → (relP (InL (HomLt l omega)) Φ ![HomLt l omega, proj T Y, r] ↔
        relP (InL (HomSym l H)) Φ
          ![HomSym l H, proj (H.chkEmb T) (H.chkEmb Y) ∩ Rstar H, H.chkEmb r]) := by
  obtain ⟨θ, -, hκθ, hθ⟩ := hl.2 κ hκl
  obtain ⟨ℍ, K, G, ρ, g, h1, h2, h3⟩ := exists_limitTower hκ hθ hκθ
  have h : LimitColl G κ K.chkEmb g (ρ (Rl G.Ult)) ρ := ⟨h1, h2, h3⟩
  obtain ⟨κ', hκ'⟩ := h2 (K.chkEmb κ) (K.chkEmb.isOrd_iff.2 hκ.1.1)
  obtain ⟨ℍ', K', H, f, -, hf, hfR⟩ := (h.realLevels hκ).exists_symmetric hκ' (empty_mem_colP κ)
  -- the reals of the limit are the elements of `ℝ*`
  have hev : ∀ α a, f (ev (gRestr H α) (H.chkEmb a)) =
      ev (f H.gen ∩ K'.chkEmb (K.chkEmb (colP α))) (K'.chkEmb (K.chkEmb a)) := fun α a => by
    rw [f.map_ev, gRestr, f.map_inter, hf, hf]
  have hR : K'.chkEmb (ρ (Rl G.Ult)) = f (Rstar H) := by
    refine SetModel.ext fun y => ?_
    rw [K'.chkEmb.mem_map, f.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := ρ.mem_map.1 hx
      obtain ⟨h4, α, hα, a, h5⟩ := (hfR _).1 ⟨z, hz, rfl⟩
      rw [← hev] at h5
      refine ⟨_, (mem_Rstar hκ.1.1 H).2 ⟨?_, α, hα, a, rfl⟩, h5⟩
      rwa [h5, f.mem_Rl_iff] at h4
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h4, α, hα, a, rfl⟩ := (mem_Rstar hκ.1.1 H).1 hx
      obtain ⟨z, hz, h5⟩ := (hfR _).2 ⟨f.mem_Rl_iff.2 h4, α, hα, a, hev α a⟩
      exact ⟨_, ρ.mem_iff.2 hz, h5⟩
  -- the limit in the larger outer model
  have hO : ∀ α : K'.Ext, IsOrd α → ∃ β, K'.chkEmb β = α := fun α hα => K'.exists_eq_chk_of_isOrd hα
  have h' := h.map (i' := f.comp H.chkEmb) K'.chkEmb (fun x => (hf x).symm) hO
  rw [hR] at h'
  have hO' : ∀ α : K'.Ext, IsOrd α → ∃ β, f β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := hO α hα
    obtain ⟨γ, rfl⟩ := K.exists_eq_chk_of_isOrd (K'.chkEmb.isOrd_iff.1 hα)
    exact ⟨_, hf γ⟩
  refine ⟨H, fun {Φ} hΦ {Y T r} hT hr => ?_⟩
  -- the images of the parameters
  have hH := h'.map_homSym_eq hκ hl hκl hs
  have hP : (K'.chkEmb.comp ρ) (G.j (proj T Y)) = f (proj (H.chkEmb T) (H.chkEmb Y) ∩ Rstar H) := by
    obtain ⟨_, _, h4⟩ := hT
    have h5 := H.chkEmb.isTr h4.left
    rw [H.chkEmb.map_omega] at h5
    rw [h'.map_j_proj hκ hl hκl ⟨_, _, h4⟩, ← projM_omega]
    exact (map_projM_inter f h5 _).symm
  have hr' : (K'.chkEmb.comp ρ) (G.j r) = f (H.chkEmb r) := h'.map_j_real hr
  have hU : UP.{u} fun _ (c : Fin 3 → _) => relP (InL (c 0)) Φ ![c 0, c 1, c 2] :=
    UP.relP_InL hΦ (.var 0) fun i => by fin_cases i <;> exact .var _
  have h4 := up_j_iff hU G ![HomLt l omega, proj T Y, r]
  have h5 := relP_inL_iff (K'.chkEmb.comp ρ) h'.ord hΦ (G.j (HomLt l omega))
    ![G.j (HomLt l omega), G.j (proj T Y), G.j r]
  have h6 := relP_inL_iff f hO' hΦ (HomSym l H)
    ![HomSym l H, proj (H.chkEmb T) (H.chkEmb Y) ∩ Rstar H, H.chkEmb r]
  have h7 : (fun j => (K'.chkEmb.comp ρ) ((![G.j (HomLt l omega), G.j (proj T Y), G.j r] : Fin 3 → _) j)) =
      fun j => f ((![HomSym l H, proj (H.chkEmb T) (H.chkEmb Y) ∩ Rstar H, H.chkEmb r] : Fin 3 → _) j) := by
    funext j
    fin_cases j
    exacts [hH, hP, hr']
  rw [h7, hH] at h5
  exact h4.symm.trans (h5.symm.trans h6)

end Collapse

/-! ### The theorem -/

/-- **Generic absoluteness of `L(Hom_{<l})`** (Steel, Trang, (16.1)). Let `l` be a limit of limits
of Woodin cardinals, and let `Hom_{<l}` be sealed. Then a property of `Hom_{<l}`, the projection of
an `l`-absolutely complemented tree and a real holds in `L(Hom_{<l})` of `N` if and only if it holds
there for the extension by a forcing notion in `V_l`.

Let `κ < l` be a limit of Woodin cardinals above the forcing notion. For `M = N` and for `M = N[G]`,
the direct limit of the ultrapowers of `M` by countable towers at Woodin cardinals below `κ` embeds
in the ultrapower by the tower at a Woodin cardinal between `κ` and `l`, so that it is well-founded,
and its reals are the set `ℝ*_κ` of a symmetric collapse. The limit map sends the set `p[T]` of a
stage to `p[T] ∩ ℝ*_κ`, by the correctness of the towers at the later stages. Every element of the
image of `Hom_{<l}` comes from a stage, where it is in `Hom_{<l}` by sealing. So the image of
`Hom_{<l}` is the set `HomSym l H` of the sets `p[T] ∩ ℝ*_κ`, where `T` is `l`-absolutely
complemented in some `M[H ↾ α]`, `α < κ`. The truth in `L(HomSym l H)` does not depend on the filter
`H`, and it is the same for `N` and `N[G]` (`relP_homSym_ext`).

Steel and Trang argue in this way, with one filter for the tower at a Woodin cardinal above `κ`
whose restrictions to the towers at Woodin cardinals `δ_i` with supremum `κ` are generic. The proof
here differs in the following points.

* The filter is given by Sublemma 7.7 of Steel's paper, for the successor Woodin cardinals below `κ`
  (`exists_limitTower`). Steel and Trang do not discuss its existence.
* They use one symmetric set of reals for `N` and for `N[G]`. Here the two filters are compared by
  homogeneity (`relP_homSym_ext`).
* They state that there is an elementary embedding of `L(Hom_{<l})` of `N` in `L(Hom_{<l})` of
  `N[G]` that sends `Hom_{<l}` to `Hom_{<l}`. The statement here is an equivalence with the
  parameters `p[T]` and a real, since the definition in the proof of Lemma 32 has such parameters.
* They write `Hom_{<l}` for a set of the symmetric extension, which is a model without choice. Here
  this set is `HomSym l H`. -/
theorem SealedLt.relP_iff {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l : N} (hl : IsLimLimWoodin l)
    (hs : SealedLt l) {Φ : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hΦ : UP Φ) {Y T r : N}
    (hT : IsAbsCompl l omega Y T) (hr : r ∈ Rl N) {ℙ : ForcingNotion N} (hℙ : ℙ.P ∈ Vs l) (G : Generic ℙ) :
    relP (InL (HomLt l omega)) Φ ![HomLt l omega, proj T Y, r] ↔ relP (InL (HomLt (G.chkEmb l) omega)) Φ
      ![HomLt (G.chkEmb l) omega, proj (G.chkEmb T) (G.chkEmb Y), G.chkEmb r] := by
  have hlW := hl.lim
  obtain ⟨β, hβ, h1⟩ := IsLimWoodin.sizeLt_of_mem_Vs hlW hℙ
  obtain ⟨κ, hκl, hβκ, hκ⟩ := hl.2 β hβ
  have hℙκ : SizeLt ℙ.P κ := ⟨β, hβκ, h1⟩
  have hℙl : SizeLt ℙ.P l := ⟨β, hβ, h1⟩
  have hT' := hT.ext hlW hℙl G
  rw [G.chkEmb.map_omega] at hT'
  obtain ⟨H, h2⟩ := (hs.tow hl.1).exists_relP_homSym_iff hκ hlW hκl
  obtain ⟨J, h3⟩ := (hs.tow_ext hl.1 hℙl G).exists_relP_homSym_iff (hκ.ext hℙκ G) (hlW.ext hℙl G)
    (G.chkEmb.mem_iff.2 hκl)
  exact ((h2 hΦ hT hr).trans (relP_homSym_ext hκ hlW hκl hℙκ hT r hΦ H J)).trans
    (h3 hΦ hT' (G.chkEmb.mem_Rl_iff.2 hr)).symm

end DerivedModel
