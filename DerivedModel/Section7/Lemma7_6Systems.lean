module

public import DerivedModel.Section6.Continuation
public import DerivedModel.Section7.Lemma7_6Stages

/-!
# Homogeneity systems at two Woodin cardinals

Let `γ ⊆ δ` be Woodin cardinals at which the ultrafilter `G` on `ℚ_{<l}` is generic, and let
`A ∈ V[G ∩ ℚ_{<γ}]` be a set of reals in `Hom_{<l}`. In the proof of Lemma 7.6 of J. R. Steel, *The
derived model theorem*, the image `i_{γ,δ}(A)` is the continuation of `A` in `V[G ∩ ℚ_{<δ}]`.

* `sysStar_sysStar`: `μ** = μ*`, for a system `μ` of measures of `V` and two generic extensions.
* `homS_sysStar_ext`: if `A = S_{μ*}`, then `S_{μ**}` is the continuation of `A` in a small
  extension.
* `SmallColl.exists_sysMatch_of_isHomK`: a `κ`-homogeneous set of `V[J]` is `S_{μ*}` for a system of
  measures of `V`.
* `TowerStage.sysMatch_incl₂`: the system `⟨i_γ(μ_s)⟩` is mapped to `⟨i_δ(μ_s)⟩` by `i_{γ,δ}`.
* `TowerStage.π_incl₂`: `i_{γ,δ}(A) = A^{V[G ∩ ℚ_{<δ}]}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Star

variable {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V}

/-- `(μ*)* = μ*`. -/
theorem ustar_ustar (G : Generic ℙ) (I μ : V) :
    ustar (G.chkEmb I) (G.chkEmb (ustar I μ)) = ustar (G.chkEmb I) (G.chkEmb μ) := by
  refine SetModel.ext fun A => ?_
  rw [mem_ustar, mem_ustar]
  refine and_congr_right fun hA => ⟨?_, ?_⟩
  · rintro ⟨C, hC, hCA⟩
    obtain ⟨C, hC', rfl⟩ := G.chkEmb.mem_map.1 hC
    obtain ⟨-, B, hB, hBC⟩ := mem_ustar.1 hC'
    exact ⟨_, G.chkEmb.mem_iff.2 hB, Subset.trans (G.chkEmb.subset_iff.2 hBC) hCA⟩
  · rintro ⟨B, hB, hBA⟩
    obtain ⟨B, hB', rfl⟩ := G.chkEmb.mem_map.1 hB
    exact ⟨_, G.chkEmb.mem_iff.2 (mem_ustar.2 ⟨G.chkEmb.subset_iff.1 (Subset.trans hBA hA), B, hB',
      Subset.refl _⟩), hBA⟩

/-- `μ** = μ*` for systems of measures. -/
theorem sysStar_sysStar (G : Generic ℙ) (Z m : V) :
    sysStar (G.chkEmb Z) (G.chkEmb (sysStar Z m)) = sysStar (G.chkEmb Z) (G.chkEmb m) := by
  have h1 : dom (G.chkEmb (sysStar Z m)) = dom (G.chkEmb m) := by
    rw [← G.chkEmb.map_dom, ← G.chkEmb.map_dom, dom_sysStar]
  have h2 := isFn_sysStar (G.chkEmb Z) (G.chkEmb (sysStar Z m))
  rw [h1] at h2
  refine h2.ext (isFn_sysStar _ _) fun s hs => ?_
  rw [app_sysStar (h1 ▸ hs), app_sysStar hs]
  rw [← G.chkEmb.map_dom] at hs
  obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
  rw [← G.chkEmb.map_app, ← G.chkEmb.map_app, app_sysStar hs', ← G.chkEmb.map_FinSeq, ustar_ustar]

end Star

section Continue

variable {W : Type u} [L.Structure W] [IsZFC W] {κ Z m Y T : W} {𝕋 : ForcingNotion W}

/-- **The continuation of a homogeneous set.** Let `A = S_{μ*}` be `κ`-homogeneous, and let `T` be a
`κ`-absolutely complemented tree with `A = p[T]`. In a `<κ`-generic extension the system `μ**` is a
homogeneity system and `S_{μ**} = p[T]`. -/
theorem homS_sysStar_ext (hκ : IsCard κ) (h : IsHomog κ omega Z (sysStar Z m)) (hT : IsAbsCompl κ omega Y T)
    (hA : projM T omega Y = homS omega (sysStar Z m)) (h𝕋 : SizeLt 𝕋.P κ) (J : Generic 𝕋) :
    IsHomog (J.chkEmb κ) omega (J.chkEmb Z) (sysStar (J.chkEmb Z) (J.chkEmb m)) ∧
      homS omega (sysStar (J.chkEmb Z) (J.chkEmb m)) = projM (J.chkEmb T) omega (J.chkEmb Y) := by
  obtain ⟨T', hT'⟩ := proposition2_5_countable (LeC.refl _) h
  have h1 := footnote3 (G := J) hκ h𝕋 hT'
  rw [sysStar_sysStar, J.chkEmb.map_omega] at h1
  obtain ⟨_, _, h2⟩ := hT'.isAbsCompl hκ
  obtain ⟨_, _, h3⟩ := hT
  have h4 := lemma3_5 h3 h2 (hA.trans hT'.proj_eq.symm) h𝕋 J
  rw [J.chkEmb.map_omega] at h4
  exact ⟨h1.sys, h1.proj_eq.symm.trans h4.symm⟩

end Continue

section Tower

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {ℙ : ForcingNotion V} {hℙ : SetModel.IsTower δ ℙ}
  {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext} {κ : V}

/-- A `κ`-homogeneous set of `V[J]` is `S_{μ*}`, for a system `μ` of `κ`-complete measures of `V`,
and `S_{j(μ)}` in the ultrapower. -/
theorem SmallColl.exists_sysMatch_of_isHomK (H : SmallColl J hℙ π κ) (hκ : IsCard κ) {A : J.Ext}
    (hA : IsHomK (J.chkEmb κ) omega A) : ∃ Z m d, SysMatch J hℙ π κ Z m d ∧
      IsHomog (J.chkEmb κ) omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) ∧
      A = homS omega (sysStar (J.chkEmb Z) m) := by
  let i := J.chkEmb
  obtain ⟨Z₁, μ₁, h₁, rfl⟩ := hA
  obtain ⟨α, μ', hα, h, h2⟩ := h₁.exists_ordinal_support
  rw [← h2]
  obtain ⟨Z, rfl⟩ := J.exists_eq_chk_of_isOrd hα
  obtain ⟨m, hm, hmv⟩ := exists_fn (R := fun s x => x ∈ i (meas κ Z) ∧
      app μ' s = ustar (FinSeq (i Z)) x) (FinSeq (omega : J.Ext)) fun s hs => by
    have h3 := h.isMeasOn hs
    rw [← i.map_FinSeq] at h3
    obtain ⟨μ, hμ, h4⟩ := h3.exists_ustar_eq hκ H.size
    exact ⟨i μ, i.mem_iff.2 (mem_meas.2 hμ), by rw [h4, i.map_FinSeq]⟩
  have hs : sysStar (i Z) m = μ' := by
    have h3 := isFn_sysStar (i Z) m
    rw [hm.dom_eq] at h3
    exact h3.ext h.func.isFn fun s hs => by
      rw [app_sysStar (hm.dom_eq.symm ▸ hs), ← (hmv s hs).2]
  obtain ⟨d, S⟩ := H.exists_sysMatch hm fun s hs => i.mem_map.1 (hmv s hs).1
  exact ⟨Z, m, d, S, by rw [show sysStar (J.chkEmb Z) m = μ' from hs]; exact h,
    by rw [show sysStar (J.chkEmb Z) m = μ' from hs]⟩

end Tower

namespace TowerStage

variable {V : Type u} [L.Structure V] [IsZFC V] {G : TowerUF V} {l γ δ κ : V}

/-- The tower `ℚ_{<δ}` has the size of `δ`. -/
theorem sizeLt_P (s : TowerStage G γ) (h : γ ∈ κ) : SizeLt (towerQ γ s.lim).P κ :=
  ⟨γ, h, (leC_of_subset fun _ ha => (mem_condQ.1 ha).1).trans s.woodin.1.Vs_leC⟩

/-- The hypotheses of Corollary 5.6 hold for the measures that are `κ`-complete for a Woodin
cardinal `κ > δ`. -/
theorem smallColl (s : TowerStage G γ) (hκ : IsWoodin κ) (hγ : γ ∈ κ) :
    SmallColl s.J (.countable s.lim) s.π κ :=
  ⟨s.col, hκ.1.1.1, hκ.1.2.1, s.sizeLt_P hγ, isTrans_mem_Vs hκ.1.1.1 (fun _ ha => (mem_condQ.1 ha).1)
      (Vs_mem_Vs hκ.1.1.1 hγ), fun _ hg h => s.col.exists_eq_of_isFn s.lim s.hasStrongEmb hg h,
    fun _ hx h => s.col.exists_eq_of_countable s.lim s.hasStrongEmb hx h⟩

theorem FinSeq_omega_sub_Vs {x : V} (hx : x ∈ FinSeq (omega : V)) : x ∈ Vs (omega : V) :=
  FinSeq_subset_Vs_omega (FinSeq_mono (fun _ hz => ord_mem_Vs isLim_omega hz) _ hx)

/-- The finite sequences of natural numbers of `Ult(V, J)` are the images of those of `V`. -/
theorem exists_FinSeq_omega (s : TowerStage G γ) (H : SmallColl s.J (.countable s.lim) s.π κ) {x : s.M}
    (hx : x ∈ FinSeq (omega : s.M)) : ∃ y, y ∈ FinSeq (omega : V) ∧ x = s.uf.j y ∧ s.π x = s.J.chkEmb y := by
  have h1 : s.π x ∈ FinSeq (omega : s.J.Ext) := by
    rw [← H.map_FinSeq_omega]; exact (s.col.mem_iff _ _).2 hx
  rw [← s.J.chkEmb.map_omega, ← s.J.chkEmb.map_FinSeq] at h1
  obtain ⟨y, hy, h2⟩ := s.J.chkEmb.mem_map.1 h1
  exact ⟨y, hy, s.col.emb.inj (h2.trans (s.col.j_Vs_omega (FinSeq_omega_sub_Vs hy)).symm), h2⟩

theorem j_mem_FinSeq (s : TowerStage G γ) {y : V} (hy : y ∈ FinSeq (omega : V)) :
    s.uf.j y ∈ FinSeq (omega : s.M) ∧ s.π (s.uf.j y) = s.J.chkEmb y :=
  ⟨(up_j_iff (P := fun _ c => c 0 ∈ FinSeq omega) (by prove_up) s.uf ![y]).2 hy,
    s.col.j_Vs_omega (FinSeq_omega_sub_Vs hy)⟩

/-- **The images of a system of measures.** Let `m = ⟨μ_s⟩` be a system of measures of `V` in
`V[G ∩ ℚ_{<γ}]`. The embedding `i_{γ,δ}` maps the system `⟨i_γ(μ_s)⟩` to `⟨i_δ(μ_s)⟩`. -/
theorem sysMatch_incl₂ (s : TowerStage G γ) (t : TowerStage G δ) (h : γ ⊆ δ)
    (Ht : SmallColl t.J (.countable t.lim) t.π κ) {Z : V}
    {m : s.J.Ext} {d : s.M} (S : SysMatch s.J (.countable s.lim) s.π κ Z m d) :
    SysMatch t.J (.countable t.lim) t.π κ Z (s.step t h m) (s.incl₂ t h d) := by
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [← (s.step t h).map_omega, ← (s.step t h).map_FinSeq]
    exact (s.step t h).isFn_iff.2 S.isFn
  · exact (TowerUF.up_incl_iff (P := fun _ c => IsFn (c 0) (FinSeq omega)) (by prove_up) (uf_sub₂ h)
      ![d]).2 S.isFn'
  · obtain ⟨y, hy, rfl, h1⟩ := t.exists_FinSeq_omega Ht hx
    obtain ⟨h2, h3⟩ := s.j_mem_FinSeq hy
    obtain ⟨μ, hμ, h4, h5⟩ := S.val _ h2
    refine ⟨μ, hμ, ?_, ?_⟩
    · rw [h1, ← s.step_chk t h, ← (s.step t h).map_app, ← h3, h4, s.step_chk]
    · rw [← s.incl₂_j t h, ← s.incl₂_j t h]
      exact (TowerUF.up_incl_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) (uf_sub₂ h)
        ![d, s.uf.j y, s.uf.j μ]).2 h5

/-- A set of the form `p[T]`, for an `l`-absolutely complemented tree `T` of `V[J]`, belongs to
`Hom_{<l}` of `V[J]`. -/
theorem mem_HomLt_of_isAbsCompl [Countable V] (s : TowerStage G γ) (hl : IsLimWoodin l) (hγ : γ ∈ l)
    {Y T : s.J.Ext} (hT : IsAbsCompl (s.J.chkEmb l) omega Y T) :
    projM T omega Y ∈ HomLt (s.J.chkEmb l) omega := by
  rw [homLt_eq_uBk (hl.ext (s.sizeLt_P hγ) s.J)]
  exact mem_UBk.2 ⟨_, _, hT, rfl⟩

/-- **The embedding `i_{γ,δ}` maps `A` to its continuation** (`lem:7.6`): the main step of the proof
of Lemma 7.6(c), to which the proof of Lemma 7.4 refers. Let `A ∈ V[G ∩ ℚ_{<γ}]` be the projection
of the `l`-absolutely complemented tree `T`. Then `i_{γ,δ}(A) = p[T]` in `V[G ∩ ℚ_{<δ}]`.

As in the paper, `A = S_{μ*}` for a system of `κ`-complete measures of `V`, where `κ > δ` is a
Woodin cardinal. In the ultrapower at `γ` this is `S_{i_γ(μ)}`, which `i_{γ,δ}` maps to
`S_{i_δ(μ)}`. The continuation of `A` is `S_{μ**}`, and `μ** = μ*`, so that Corollary 5.6(1) at `δ`
gives the equality. -/
theorem π_incl₂ [Countable V] (s : TowerStage G γ) (t : TowerStage G δ) (h : γ ⊆ δ) (hl : IsLimWoodin l)
    (hγ : γ ∈ l) (hδ : δ ∈ l) {D : s.M} {Y T : s.J.Ext} (hT : IsAbsCompl (s.J.chkEmb l) omega Y T)
    (hD : s.π D = projM T omega Y) : t.π (s.incl₂ t h D) = projM (s.step t h T) omega (s.step t h Y) := by
  obtain ⟨κ, hκl, hδκ, hκ⟩ := hl.2 δ hδ
  have hκO : IsOrd κ := hκ.1.1.1.1
  have hγκ : γ ∈ κ := ((s.lim.1.subset_iff t.lim.1).1 h).elim (fun h1 => hκO.trans h1 hδκ) fun h1 => h1 ▸ hδκ
  have Hs := s.smallColl hκ hγκ
  have Ht := t.smallColl hκ hδκ
  have hA : IsHomK (s.J.chkEmb κ) omega (s.π D) := by
    rw [hD]
    exact (mem_HomLt.1 (s.mem_HomLt_of_isAbsCompl hl hγ hT)).2 _ (s.J.chkEmb.mem_iff.2 hκl)
  obtain ⟨Z, m, d, S, h1, h2⟩ := Hs.exists_sysMatch_of_isHomK hκ.1.1.isCard hA
  obtain rfl : D = homS omega d := s.col.emb.inj (h2.trans (S.homS_eq Hs h1))
  -- the model `V[G ∩ ℚ_{<δ}]` is a small extension of `V[G ∩ ℚ_{<γ}]`
  obtain ⟨𝕋, h𝕋, J', e, he, he'⟩ := exists_quotient_equiv (isImg₂ (s := s) (t := t) h)
  have h3 : SizeLt 𝕋.P (s.J.chkEmb κ) := by
    obtain ⟨β, hβ, h4⟩ := Ht.size
    exact .of_subset h𝕋 ⟨_, s.J.chkEmb.mem_iff.2 hβ, s.J.chkEmb.leC h4⟩
  obtain ⟨Z', T', hT'⟩ := hT
  obtain ⟨h4, h5⟩ := homS_sysStar_ext (hκ.chkEmb Hs.size s.J).1.1.isCard h1
    ⟨Z', T', hT'.mono (s.J.chkEmb.subset_iff.2 (hl.1.1.1 _ hκl))⟩ (hD.symm.trans h2) h3 J'
  have h6 := (UP.iff_equiv (P := fun _ c => IsHomog (c 0) omega (c 1) (sysStar (c 1) (c 2))) (by prove_up) e
    ![J'.chkEmb (s.J.chkEmb κ), J'.chkEmb (s.J.chkEmb Z), J'.chkEmb m]).2 h4
  have h7 := (UP.iff_equiv (P := fun _ c => homS omega (sysStar (c 0) (c 1)) = projM (c 2) omega (c 3))
    (by prove_up) e ![J'.chkEmb (s.J.chkEmb Z), J'.chkEmb m, J'.chkEmb T, J'.chkEmb Y]).2 h5
  change IsHomog (e (J'.chkEmb (s.J.chkEmb κ))) omega (e (J'.chkEmb (s.J.chkEmb Z)))
    (sysStar (e (J'.chkEmb (s.J.chkEmb Z))) (e (J'.chkEmb m))) at h6
  change homS omega (sysStar (e (J'.chkEmb (s.J.chkEmb Z))) (e (J'.chkEmb m))) =
    projM (e (J'.chkEmb T)) omega (e (J'.chkEmb Y)) at h7
  rw [he', he', he] at h6
  rw [he', he, he, he] at h7
  have h8 : s.incl₂ t h (homS omega d) = homS omega (s.incl₂ t h d) :=
    (TowerUF.up_incl_iff (P := fun _ c => c 0 = homS omega (c 1)) (by prove_up) (uf_sub₂ h)
      ![homS omega d, d]).2 rfl
  rw [h8, ← (sysMatch_incl₂ s t h Ht S).homS_eq Ht h6]
  exact h7

end TowerStage

end DerivedModel
