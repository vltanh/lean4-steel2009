module

public import DerivedModel.Section5.HomogeneityOrdinals

/-!
# Towers of measures and Martin-Solovay trees in `V[J]` and in `M`

Let `J` be generic for a stationary tower of size less than `κ`, let `j : V → M ⊆ V[J]` be the generic
embedding, and let `⟨μ_s : s ∈ ω^{<ω}⟩ ∈ V[J]` be a system of `κ`-additive measures of `V` on `Z^{<ω}`.
The file compares the system `⟨μ_s*⟩`, in `V[J]`, with the system `⟨j(μ_s)⟩`, in `M`.

* `starM G Z μ`: the measure `μ*` on `Z^{<ω}`. `isDim_starM_iff`, `projects_starM_iff`: dimensions and
  projections are the same for `μ` and `μ*`; `isDim_j_iff`, `projects_j_iff`: and for `j(μ)`.
* `SmallColl J hℙ π κ`: the hypotheses on the tower and on the collapse `π` of its generic ultrapower.
  `IsPlus.smallColl`: they hold for the countable tower at a Woodin cardinal `δ` and `κ = δ⁺`.
* `SmallColl.uord_eq`: `[h]_{j(μ)} = [f]_{μ*}` if `f(u) = h(j(u))` almost everywhere.
  `SmallColl.piMap_iff`: the maps `π_{ν*,μ*}` and `π_{j(ν),j(μ)}` agree on the ordinals.
* `SysMatch J hℙ π κ Z m d`: `m = ⟨μ_s⟩` and `d = ⟨j(μ_s)⟩`. `SmallColl.exists_sysMatch`: the system
  `⟨j(μ_s)⟩` belongs to `M`.
* `SysMatch.msTree_eq`, `SysMatch.wmsTree_eq`: the Martin-Solovay trees of the two systems are equal.
* `SmallColl.isMeasTower_iff`, `SmallColl.ctblComplete_iff`: `⟨μ_n*⟩` is a tower in `V[J]` if and only if
  `⟨j(μ_n)⟩` is one in `M`, and then the one is countably complete if and only if the other is.
* `SysMatch.homS_eq`, `SysMatch.whomS_eq`: the sets `S_{μ*}` and `S_{j(μ)}`, and `W_{μ*}` and
  `W_{j(μ)}`, are equal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

/-! ### Dimensions and projections of the measures `μ*` -/

theorem map_pw {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (Z n : W) : e (pw Z n) = pw (e Z) (e n) := by
  rw [pw, pw, ← e.map_FinSeq]
  exact e.map_sep fun u _ => by rw [← e.map_dom, e.eq_iff]

section Extension

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} {Z μ ν : V}

/-- The measure `μ*` on `Z^{<ω}`, for a measure `μ ∈ V`. -/
noncomputable def starM (G : Generic ℙ) (Z μ : V) : G.Ext :=
  ustar (FinSeq (G.chkEmb Z)) (G.chkEmb μ)

theorem starM_eq (G : Generic ℙ) (Z μ : V) :
    starM G Z μ = ustar (G.chkEmb (FinSeq Z)) (G.chkEmb μ) := by
  rw [G.chkEmb.map_FinSeq]; rfl

theorem IsMeasOn.starM {κ : V} (h : IsMeasOn κ (FinSeq Z) μ) (hκ : IsOrd κ) (hP : SizeLt ℙ.P κ)
    (G : Generic ℙ) : IsMeasOn (G.chkEmb κ) (FinSeq (G.chkEmb Z)) (starM G Z μ) := by
  have := h.ustar_chk hκ hP G
  rwa [← starM_eq, G.chkEmb.map_FinSeq] at this

/-- A property holds `μ*`-almost everywhere if and only if it holds at almost all `u ∈ Z^{<ω}`. -/
theorem sep_mem_starM_iff (G : Generic ℙ) (hμ : IsUltOn (FinSeq Z) μ) {P : G.Ext → Prop}
    (hPd : DP fun c : Fin 1 → G.Ext => P (c 0) := by prove_def) :
    sep (FinSeq (G.chkEmb Z)) P ∈ starM G Z μ ↔ ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → P (G.chkEmb u) := by
  rw [starM_eq, ← G.chkEmb.map_FinSeq]; exact sep_mem_ustar_iff G hμ hPd

theorem chk_mem_starM (G : Generic ℙ) (hμ : IsUltOn (FinSeq Z) μ) {A : V} :
    G.chkEmb A ∈ starM G Z μ ↔ A ∈ μ := by
  rw [starM_eq]; exact chk_mem_ustar hμ

theorem isDim_starM_iff (G : Generic ℙ) (hμ : IsUltOn (FinSeq Z) μ) {n : V} :
    IsDim (G.chkEmb Z) (starM G Z μ) (G.chkEmb n) ↔ IsDim Z μ n := by
  rw [IsDim, IsDim, ← map_pw, chk_mem_starM G hμ, G.chkEmb.mem_omega_iff]

/-- The measure `μ*` projects to `ν*` if and only if `μ` projects to `ν`. -/
theorem projects_starM_iff (G : Generic ℙ) (hμ : IsUltOn (FinSeq Z) μ) (hν : IsUltOn (FinSeq Z) ν)
    (hμ' : IsUltOn (FinSeq (G.chkEmb Z)) (starM G Z μ))
    (hν' : IsUltOn (FinSeq (G.chkEmb Z)) (starM G Z ν)) :
    Projects (G.chkEmb Z) (starM G Z μ) (starM G Z ν) ↔ Projects Z μ ν := by
  let i := G.chkEmb
  constructor
  · intro h
    obtain ⟨m', n', hmn, hn, hm, -⟩ := id h
    obtain ⟨m, hmω, rfl⟩ := i.exists_omega hm.1
    obtain ⟨n, hnω, rfl⟩ := i.exists_omega hn.1
    refine projects_of hμ hν ((isDim_starM_iff G hμ).1 hn) ((isDim_starM_iff G hν).1 hm)
      (i.subset_iff.1 hmn) fun A hA => ?_
    have h1 := (h.mem_iff hμ' hν' hm (by rw [← i.map_FinSeq]; exact i.subset_iff.2 (hν.sub A hA))).1
      ((chk_mem_starM G hν).2 hA)
    obtain ⟨B, hB, h2⟩ := (sep_mem_starM_iff G hμ).1 h1
    exact ae_of_mem hμ hB fun u hu => by
      have := h2 u hu; rwa [← i.map_rst, i.mem_iff] at this
  · intro h
    obtain ⟨m, n, hmn, hn, hm, -⟩ := id h
    refine projects_of hμ' hν' ((isDim_starM_iff G hμ).2 hn) ((isDim_starM_iff G hν).2 hm)
      (i.subset_iff.2 hmn) fun A hA => ?_
    rw [starM_eq, mem_ustar_chk] at hA
    obtain ⟨-, B, hB, h1⟩ := hA
    refine (sep_mem_starM_iff G hμ).2 ⟨_, (h.mem_iff hμ hν hm (hν.sub B hB)).1 hB, fun u hu => ?_⟩
    rw [← i.map_rst]
    exact h1 _ (i.mem_iff.2 ((mem_sep).1 hu).2)

end Extension

/-! ### Comparison with the generic ultrapower -/

section Tower

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {ℙ : ForcingNotion V}
  {hℙ : SetModel.IsTower δ ℙ} {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext} {κ I μ ν Z : V}

/-- The generic ultrapower by a stationary tower of size less than `κ` has the collapse `π`, and its
transitive collapse `M` contains the `ω`-sequences and the countable sets of `V[J]` whose members it
contains. -/
structure SmallColl (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) (π : (J.uf hℙ).Ult → J.Ext)
    (κ : V) : Prop where
  col : J.IsCollapse hℙ π
  lim : IsLim κ
  omega_mem : omega ∈ κ
  size : SizeLt ℙ.P κ
  mem : ℙ.P ∈ Vs κ
  closed : ∀ g : J.Ext, IsFn g omega → (∀ n, n ∈ (omega : J.Ext) → ∃ a, π a = app g n) →
    ∃ a, π a = g
  countable : ∀ x : J.Ext, x ≼ᶜ omega → (∀ z, z ∈ x → ∃ a, π a = z) → ∃ a, π a = x

theorem IsPlus.smallColl {δ' : V} {hl : IsLim δ} {J : Generic (towerQ δ hl)}
    {π : (J.uf (.countable hl)).Ult → J.Ext} (hδ' : IsPlus δ δ') (hδ : IsWoodin δ)
    (hπ : J.IsCollapse (.countable hl) π) : SmallColl J (.countable hl) π δ' :=
  ⟨hπ, hδ'.isLim hl, hδ'.omega_mem hl, hδ'.towerQ_sizeLt hl hδ.1, hδ'.towerQ_mem hl,
    fun _ hg h => hπ.exists_eq_of_isFn hl hδ.hasStrongEmb hg h,
    fun _ hx h => hπ.exists_eq_of_countable hl hδ.hasStrongEmb hx h⟩

theorem j_FinSeq (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) (Z : V) :
    (J.uf hℙ).j (FinSeq Z) = FinSeq ((J.uf hℙ).j Z) :=
  (up_j_iff (P := fun _ c => c 0 = FinSeq (c 1)) (by prove_up) (J.uf hℙ) ![FinSeq Z, Z]).2 rfl

theorem j_rst (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) (u m : V) :
    (J.uf hℙ).j (rst u m) = rst ((J.uf hℙ).j u) ((J.uf hℙ).j m) :=
  (up_j_iff (P := fun _ c => c 0 = rst (c 1) (c 2)) (by prove_up) (J.uf hℙ) ![rst u m, u, m]).2 rfl

theorem isDim_j_iff (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) {n : V} :
    IsDim ((J.uf hℙ).j Z) ((J.uf hℙ).j μ) ((J.uf hℙ).j n) ↔ IsDim Z μ n :=
  up_j_iff (P := fun _ c => IsDim (c 0) (c 1) (c 2)) (by prove_up) (J.uf hℙ) ![Z, μ, n]

theorem projects_j_iff (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) :
    Projects ((J.uf hℙ).j Z) ((J.uf hℙ).j μ) ((J.uf hℙ).j ν) ↔ Projects Z μ ν :=
  up_j_iff (P := fun _ c => Projects (c 0) (c 1) (c 2)) (by prove_up) (J.uf hℙ) ![Z, μ, ν]

theorem isMeasOn₁_j_iff (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) :
    IsMeasOn₁ (FinSeq ((J.uf hℙ).j Z)) ((J.uf hℙ).j μ) ↔ IsMeasOn₁ (FinSeq Z) μ :=
  up_j_iff (P := fun _ c => IsMeasOn₁ (FinSeq (c 0)) (c 1)) (by prove_up) (J.uf hℙ) ![Z, μ]

namespace SmallColl

variable (H : SmallColl J hℙ π κ)

include H

theorem isMeasOn₁ (hμ : IsMeasOn κ (FinSeq Z) μ) : IsMeasOn₁ (FinSeq Z) μ := hμ.isMeasOn₁ H.omega_mem

theorem isMeasOn₁_star (hμ : IsMeasOn κ (FinSeq Z) μ) :
    IsMeasOn₁ (FinSeq (J.chkEmb Z)) (starM J Z μ) :=
  (hμ.starM H.lim.1 H.size J).isMeasOn₁ (by
    rw [← J.chkEmb.map_omega]; exact J.chkEmb.mem_iff.2 H.omega_mem)

theorem isMeasOn₁_j (hμ : IsMeasOn κ (FinSeq Z) μ) :
    IsMeasOn₁ (FinSeq ((J.uf hℙ).j Z)) ((J.uf hℙ).j μ) := (isMeasOn₁_j_iff J hℙ).2 (H.isMeasOn₁ hμ)

/-- The natural numbers of `M` are the images of the natural numbers of `V`. -/
theorem exists_omega {n : (J.uf hℙ).Ult} (hn : n ∈ (omega : (J.uf hℙ).Ult)) :
    ∃ k, k ∈ (omega : V) ∧ n = (J.uf hℙ).j k := by
  have h1 : π n ∈ (omega : J.Ext) := H.col.emb.mem_omega_iff.2 hn
  obtain ⟨k, hk, h2⟩ := J.chkEmb.exists_omega h1
  exact ⟨k, hk, H.col.emb.inj (h2.trans (H.col.j_omega hk).symm)⟩

theorem map_FinSeq_omega : π (FinSeq omega) = FinSeq omega :=
  (H.col.emb.map_FinSeq omega).trans (congrArg _ H.col.emb.map_omega)

/-- Lemma 5.5(2) on the ordinals (`j_uord`) for measures on `Z^{<ω}`: if `f(u) = h(j(u))` for almost
all `u`, then `[h]_{j(μ)}` is `[f]_{μ*}`. -/
theorem uord_eq (hμ : IsMeasOn κ (FinSeq Z) μ) {β h : (J.uf hℙ).Ult} (hβ : IsOrd β) {f : J.Ext}
    (hh : IsFunc h (FinSeq ((J.uf hℙ).j Z)) β) (hf : IsFunc f (FinSeq (J.chkEmb Z)) (π β))
    (hhf : ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (J.chkEmb u) = π (app h ((J.uf hℙ).j u))) :
    π (uord (FinSeq ((J.uf hℙ).j Z)) ((J.uf hℙ).j μ) β h) =
      uord (FinSeq (J.chkEmb Z)) (starM J Z μ) (π β) f := by
  have h1 := j_uord H.col H.lim H.omega_mem H.size H.mem hμ hβ (f := f) (h := h)
    (by rwa [j_FinSeq]) (by rwa [J.chkEmb.map_FinSeq]) hhf
  rwa [j_FinSeq, ← starM_eq, J.chkEmb.map_FinSeq] at h1

/-- Each function of `V[J]` on `Z^{<ω}` with values in an ordinal is `u ↦ h(j(u))` almost everywhere, for
a function `h ∈ M` with values in this ordinal. -/
theorem exists_rep (hμ : IsMeasOn κ (FinSeq Z) μ) {β : (J.uf hℙ).Ult} (hβ : IsOrd β) {f : J.Ext}
    (hf : IsFunc f (FinSeq (J.chkEmb Z)) (π β)) :
    ∃ h, IsFunc h (FinSeq ((J.uf hℙ).j Z)) β ∧
      ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (J.chkEmb u) = π (app h ((J.uf hℙ).j u)) := by
  let e := H.col.emb
  have hfu : ∀ u, u ∈ FinSeq Z → app f (J.chkEmb u) ∈ π β := fun u hu =>
    hf.app_mem (by rw [← J.chkEmb.map_FinSeq]; exact J.chkEmb.mem_iff.2 hu)
  obtain ⟨h, B, hB, -, h1⟩ := exists_eq_app_j H.col H.mem H.lim (hμ.isCM_self H.lim.1) hμ.ult
    (f := f) fun u hu => by
      obtain ⟨w, -, h1⟩ := e.mem_map.1 (hfu u hu)
      exact ⟨w, h1.symm⟩
  have hBv : ∀ u, u ∈ B → app h ((J.uf hℙ).j u) ∈ β := fun u hu => by
    have h2 := hfu u (hμ.ult.sub B hB u hu)
    rwa [h1 u hu, H.col.mem_iff] at h2
  have h0 : ∅ ∈ β := by
    obtain ⟨u, hu⟩ := hμ.ult.nonempty hB
    have h2 := hBv u hu
    rcases isOrd_empty.trichotomy hβ with h3 | h3 | h3
    · exact h3
    · exact (notMem_empty _ (h3 ▸ h2)).elim
    · exact (notMem_empty _ h3).elim
  let h' := lam (FinSeq ((J.uf hℙ).j Z)) fun u => sUnion (upair (app h u) (app h u) ∩ β)
  have hv : ∀ u, u ∈ FinSeq ((J.uf hℙ).j Z) →
      app h' u = sUnion (upair (app h u) (app h u) ∩ β) := fun u hu => app_lam hu
  refine ⟨h', (isFn_lam _).isFunc fun u hu => ?_, B, hB, fun u hu => ?_⟩
  · rw [hv u hu]
    by_cases h2 : app h u ∈ β
    · rwa [sUnion_upair_inter h2]
    · rw [sUnion_upair_inter_of_notMem h2]; exact h0
  · rw [hv _ (by rw [← j_FinSeq]; exact (j_mem_iff J hℙ).2 (hμ.ult.sub B hB u hu)),
      sUnion_upair_inter (hBv u hu), h1 u hu]

/-- **The maps `π_{ν,μ}` of `V[J]` and of `M` agree**: Lemma 5.5(3) (`lem:5.5-3`) for the map
`u ↦ u ↾ m`. If `μ` projects to `ν`, then the map between the ultrapowers by `ν*` and `μ*` agrees
with the map between the ultrapowers of `M` by `j(ν)` and `j(μ)` on the ordinals. -/
theorem piMap_iff (hμ : IsMeasOn κ (FinSeq Z) μ) (hν : IsMeasOn κ (FinSeq Z) ν) (hp : Projects Z μ ν)
    {α α' : J.Ext} : PiMap (J.chkEmb Z) (starM J Z ν) (starM J Z μ) α α' ↔
      ∃ b b', α = π b ∧ α' = π b' ∧
        PiMap ((J.uf hℙ).j Z) ((J.uf hℙ).j ν) ((J.uf hℙ).j μ) b b' := by
  let i := J.chkEmb
  let e := H.col.emb
  let K := J.uf hℙ
  have hiF : ∀ {u}, u ∈ FinSeq Z → i u ∈ FinSeq (i Z) := fun hu => by
    rw [← i.map_FinSeq]; exact i.mem_iff.2 hu
  have hjF : ∀ {u}, u ∈ FinSeq Z → K.j u ∈ FinSeq (K.j Z) := fun hu => by
    rw [← j_FinSeq]; exact (j_mem_iff J hℙ).2 hu
  -- the functions `u ↦ f(u ↾ m)`
  have key : ∀ {m : V} {F : J.Ext} {h : K.Ult} {u : V}, m ∈ (omega : V) → u ∈ FinSeq Z →
      app F (i (rst u m)) = π (app h (K.j (rst u m))) →
      app (lam (FinSeq (i Z)) fun u => app F (rst u (i m))) (i u) =
        π (app (lam (FinSeq (K.j Z)) fun u => app h (rst u (K.j m))) (K.j u)) :=
    fun {m F h u} hm hu h1 => by
      rw [show app (lam (FinSeq (i Z)) fun u => app F (rst u (i m))) (i u) = _ from app_lam (hiF hu),
        show app (lam (FinSeq (K.j Z)) fun u => app h (rst u (K.j m))) (K.j u) = _ from
          app_lam (hjF hu), ← i.map_rst, ← j_rst, h1]
  constructor
  · rintro ⟨m', β', F, hm, hβ, hF, rfl, rfl⟩
    obtain ⟨m, hmω, rfl⟩ := i.exists_omega hm.1
    obtain ⟨β, rfl⟩ := H.col.exists_eq_of_isOrd β' hβ
    have hβ₀ : IsOrd β := e.isOrd_iff.1 hβ
    have hm₀ := (isDim_starM_iff J hν.ult).1 hm
    obtain ⟨h, hh, B, hB, h1⟩ := H.exists_rep hν hβ₀ hF
    refine ⟨_, _, (H.uord_eq hν hβ₀ hh hF ⟨B, hB, h1⟩).symm, ?_,
      piMap_uord ((isDim_j_iff J hℙ).2 hm₀) hβ₀ hh⟩
    refine (H.uord_eq hμ hβ₀ (isFunc_restr hh ((isDim_j_iff J hℙ).2 hm₀).1)
      (isFunc_restr hF hm.1) ⟨_, (hp.mem_iff hμ.ult hν.ult hm₀ (hν.ult.sub B hB)).1 hB,
        fun u hu => ?_⟩).symm
    obtain ⟨hu1, hu2⟩ := (mem_sep).1 hu
    exact key hmω hu1 (h1 _ hu2)
  · rintro ⟨b, b', rfl, rfl, m', β, h, hm, hβ, hh, rfl, rfl⟩
    obtain ⟨m, hmω, rfl⟩ := H.exists_omega hm.1
    obtain ⟨F, hF, h1⟩ := exists_app_j H.col (FinSeq Z) h
    rw [i.map_FinSeq] at hF
    have hF' : IsFunc F (FinSeq (i Z)) (π β) := hF.isFunc fun x hx => by
      rw [← i.map_FinSeq] at hx
      obtain ⟨u, hu, rfl⟩ := i.mem_map.1 hx
      rw [h1 u hu, H.col.mem_iff]; exact hh.app_mem (hjF hu)
    have hm₀ := (isDim_j_iff J hℙ).1 hm
    have hm₁ := (isDim_starM_iff J hν.ult).2 hm₀
    rw [H.uord_eq hν hβ hh hF' ⟨_, ult_univ_mem hν.ult, h1⟩,
      H.uord_eq hμ hβ (isFunc_restr hh hm.1) (isFunc_restr hF' hm₁.1) ⟨_, ult_univ_mem hμ.ult,
        fun u hu => key hmω hu (h1 _ (rst_mem_FinSeq_of_mem_omega hu hmω))⟩]
    exact piMap_uord hm₁ (e.isOrd_iff.2 hβ) hF'

end SmallColl

/-! ### Systems of measures -/

/-- The system `m ∈ V[J]` of `κ`-additive measures of `V` on `Z^{<ω}`, and the system `d ∈ M` of
their images under `j`. -/
structure SysMatch (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) (π : (J.uf hℙ).Ult → J.Ext)
    (κ Z : V) (m : J.Ext) (d : (J.uf hℙ).Ult) : Prop where
  isFn : IsFn m (FinSeq omega)
  isFn' : IsFn d (FinSeq omega)
  val : ∀ s, s ∈ FinSeq (omega : (J.uf hℙ).Ult) → ∃ μ, IsMeasOn κ (FinSeq Z) μ ∧
    app m (π s) = J.chkEmb μ ∧ app d s = (J.uf hℙ).j μ

theorem SmallColl.exists_sysMatch (H : SmallColl J hℙ π κ) {m : J.Ext}
    (hm : IsFn m (FinSeq omega))
    (hm' : ∀ s, s ∈ FinSeq (omega : J.Ext) → ∃ μ, μ ∈ meas κ Z ∧ app m s = J.chkEmb μ) :
    ∃ d, SysMatch J hℙ π κ Z m d := by
  let e := H.col.emb
  obtain ⟨c, -, hc⟩ := H.col.exists_jmap (meas κ Z)
  let D : J.Ext := lam (FinSeq omega) fun s => app c (app m s)
  have hD : IsFn D (FinSeq omega) := isFn_lam _
  have hDv : ∀ s, s ∈ FinSeq (omega : J.Ext) → app D s = app c (app m s) := fun s hs => app_lam hs
  have heF : e (FinSeq omega) = FinSeq omega := by rw [e.map_FinSeq, e.map_omega]
  obtain ⟨d, hd⟩ := H.countable D
    ((repl_leC (F := fun s => opair s (app c (app m s))) (FinSeq omega)).trans
      (FinSeq_leC_of_leC (LeC.refl _) isOrd_omega (Subset.refl _))) fun z hz => by
      obtain ⟨s, hs, rfl⟩ := hD.mem_iff.1 hz
      obtain ⟨μ, hμ, h1⟩ := hm' s hs
      rw [← heF] at hs
      obtain ⟨s₀, -, rfl⟩ := e.mem_map.1 hs
      exact ⟨opair s₀ ((J.uf hℙ).j μ), by
        rw [hDv _ (heF ▸ hs), h1, hc μ hμ]; exact e.map_opair _ _⟩
  have hd' : e d = D := hd
  refine ⟨d, hm, by rw [← e.isFn_iff, hd', heF]; exact hD, fun s hs => ?_⟩
  have hs' : π s ∈ FinSeq (omega : J.Ext) := by rw [← heF]; exact e.mem_iff.2 hs
  obtain ⟨μ, hμ, h1⟩ := hm' _ hs'
  refine ⟨μ, mem_meas.1 hμ, h1, e.inj ?_⟩
  rw [e.map_app, hd', show app D (e s) = _ from hDv _ hs', show app m (e s) = _ from h1, hc μ hμ]
  rfl

namespace SysMatch

variable {m : J.Ext} {d : (J.uf hℙ).Ult} (S : SysMatch J hℙ π κ Z m d) (H : SmallColl J hℙ π κ)

include S H

/-- The values of the systems `⟨μ_s⟩`, `⟨μ_s*⟩` and `⟨j(μ_s)⟩`. -/
theorem vals {s : (J.uf hℙ).Ult} (hs : s ∈ FinSeq (omega : (J.uf hℙ).Ult)) :
    ∃ μ, IsMeasOn κ (FinSeq Z) μ ∧ app m (π s) = J.chkEmb μ ∧
      app (sysStar (J.chkEmb Z) m) (π s) = starM J Z μ ∧ app d s = (J.uf hℙ).j μ := by
  obtain ⟨μ, hμ, h1, h2⟩ := S.val s hs
  refine ⟨μ, hμ, h1, ?_, h2⟩
  rw [app_sysStar, h1]; · rfl
  rw [S.isFn.dom_eq, ← H.map_FinSeq_omega, H.col.mem_iff]; exact hs

theorem val' {s : (J.uf hℙ).Ult} (hs : s ∈ FinSeq (omega : (J.uf hℙ).Ult)) :
    ∃ μ, IsMeasOn κ (FinSeq Z) μ ∧ app (sysStar (J.chkEmb Z) m) (π s) = starM J Z μ ∧
      app d s = (J.uf hℙ).j μ :=
  let ⟨μ, hμ, _, h1, h2⟩ := S.vals H hs; ⟨μ, hμ, h1, h2⟩

/-- The ordinals that bound the values in the Martin-Solovay trees agree. -/
theorem msB_eq {θ : (J.uf hℙ).Ult} (hθ : IsOrd θ) :
    π (msB omega ((J.uf hℙ).j Z) d θ) = msB omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (π θ) := by
  let e := H.col.emb
  have key : ∀ s, s ∈ FinSeq (omega : (J.uf hℙ).Ult) →
      π (uord (FinSeq ((J.uf hℙ).j Z)) (app d s) (succ θ) (lam (FinSeq ((J.uf hℙ).j Z)) fun _ => θ)) =
        uord (FinSeq (J.chkEmb Z)) (app (sysStar (J.chkEmb Z) m) (π s)) (succ (π θ))
          (lam (FinSeq (J.chkEmb Z)) fun _ => π θ) := fun s hs => by
    obtain ⟨μ, hμ, h1, h2⟩ := S.val' H hs
    have h3 : π (succ θ) = succ (π θ) := e.map_succ θ
    rw [h1, h2, ← h3]
    refine H.uord_eq hμ hθ.succ (isFunc_lam fun _ _ => mem_succ.2 (.inr rfl))
      (isFunc_lam fun _ _ => by rw [h3]; exact mem_succ.2 (.inr rfl))
      ⟨_, ult_univ_mem hμ.ult, fun u hu => ?_⟩
    rw [app_lam (by rw [← J.chkEmb.map_FinSeq]; exact J.chkEmb.mem_iff.2 hu),
      app_lam (by rw [← j_FinSeq]; exact (j_mem_iff J hℙ).2 hu)]
  refine SetModel.ext fun z => ?_
  rw [mem_msB]
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hz
    refine (mem_msB.1 hw).imp e.mem_iff.2 fun ⟨s, hs, h1⟩ => ⟨π s, ?_, ?_⟩
    · rw [← H.map_FinSeq_omega, H.col.mem_iff]; exact hs
    · rw [← key s hs]; exact e.mem_iff.2 h1
  · rintro (hz | ⟨s', hs, hz⟩)
    · obtain ⟨w, hw, rfl⟩ := e.mem_map.1 (show z ∈ e θ from hz)
      exact e.mem_iff.2 (mem_msB.2 (.inl hw))
    · rw [← H.map_FinSeq_omega] at hs
      obtain ⟨s, hs₁, rfl⟩ := e.mem_map.1 (show s' ∈ e _ from hs)
      rw [show e s = π s from rfl, ← key s hs₁] at hz
      obtain ⟨w, hw, rfl⟩ := e.mem_map.1 (show z ∈ e _ from hz)
      exact e.mem_iff.2 (mem_msB.2 (.inr ⟨s, hs₁, hw⟩))

/-- The projections of the measures agree. -/
theorem projects_iff {s t : (J.uf hℙ).Ult} (hs : s ∈ FinSeq (omega : (J.uf hℙ).Ult))
    (ht : t ∈ FinSeq (omega : (J.uf hℙ).Ult)) :
    Projects (J.chkEmb Z) (app (sysStar (J.chkEmb Z) m) (π t)) (app (sysStar (J.chkEmb Z) m) (π s)) ↔
      Projects ((J.uf hℙ).j Z) (app d t) (app d s) := by
  obtain ⟨μ, hμ, h1, h2⟩ := S.val' H hs
  obtain ⟨ν, hν, h3, h4⟩ := S.val' H ht
  rw [h1, h2, h3, h4, projects_starM_iff J hν.ult hμ.ult (H.isMeasOn₁_star hν).ult
    (H.isMeasOn₁_star hμ).ult, projects_j_iff]

/-- One step in a branch of a Martin-Solovay tree. -/
theorem step_iff {s t a x : (J.uf hℙ).Ult} (hs : s ∈ FinSeq (omega : (J.uf hℙ).Ult))
    (ht : t ∈ FinSeq (omega : (J.uf hℙ).Ult))
    (hp : Projects ((J.uf hℙ).j Z) (app d t) (app d s)) :
    (∃ α, π x ∈ α ∧ PiMap (J.chkEmb Z) (app (sysStar (J.chkEmb Z) m) (π s))
      (app (sysStar (J.chkEmb Z) m) (π t)) (π a) α) ↔
      ∃ α, x ∈ α ∧ PiMap ((J.uf hℙ).j Z) (app d s) (app d t) a α := by
  obtain ⟨μ, hμ, h1, h2⟩ := S.val' H hs
  obtain ⟨ν, hν, h3, h4⟩ := S.val' H ht
  rw [h2, h4] at hp ⊢
  rw [h1, h3]
  have hp' := (projects_j_iff J hℙ).1 hp
  constructor
  · rintro ⟨α, h5, h6⟩
    obtain ⟨b, b', h7, rfl, h8⟩ := (H.piMap_iff hν hμ hp').1 h6
    obtain rfl := H.col.emb.inj h7
    exact ⟨b', (H.col.mem_iff _ _).1 h5, h8⟩
  · rintro ⟨α, h5, h6⟩
    exact ⟨π α, (H.col.mem_iff _ _).2 h5, (H.piMap_iff hν hμ hp').2 ⟨a, α, rfl, rfl, h6⟩⟩

/-- The first conditions on the elements of the Martin-Solovay trees. -/
theorem base_iff {θ : (J.uf hℙ).Ult} (hθ : IsOrd θ) {s a : (J.uf hℙ).Ult} :
    ((π s ∈ FinSeq (omega : J.Ext) ∧ π a ∈ FinSeq (msB omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (π θ))) ∧
      dom (π a) = dom (π s) ∧ (∅ ∈ dom (π s) → app (π a) ∅ ∈ π θ)) ↔
    ((s ∈ FinSeq (omega : (J.uf hℙ).Ult) ∧ a ∈ FinSeq (msB omega ((J.uf hℙ).j Z) d θ)) ∧
      dom a = dom s ∧ (∅ ∈ dom s → app a ∅ ∈ θ)) := by
  let e := H.col.emb
  rw [← S.msB_eq H hθ, ← H.map_FinSeq_omega]
  change ((e s ∈ e (FinSeq omega) ∧ e a ∈ FinSeq (e (msB omega ((J.uf hℙ).j Z) d θ))) ∧ dom (e a) = dom (e s) ∧
    (∅ ∈ dom (e s) → app (e a) ∅ ∈ e θ)) ↔ _
  rw [← e.map_FinSeq, ← e.map_empty, ← e.map_dom, ← e.map_dom, ← e.map_app, e.mem_iff, e.mem_iff,
    e.mem_iff, e.mem_iff, e.eq_iff]

/-- An element of a Martin-Solovay tree of `V[J]` belongs to `M`. -/
theorem exists_pair {θ : (J.uf hℙ).Ult} (hθ : IsOrd θ) {s a : J.Ext} (hs : s ∈ FinSeq (omega : J.Ext))
    (ha : a ∈ FinSeq (msB omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (π θ))) :
    ∃ s₀ a₀, s = π s₀ ∧ a = π a₀ := by
  let e := H.col.emb
  rw [← H.map_FinSeq_omega] at hs
  rw [← S.msB_eq H hθ, show FinSeq (π (msB omega ((J.uf hℙ).j Z) d θ)) =
    e (FinSeq (msB omega ((J.uf hℙ).j Z) d θ)) from (e.map_FinSeq _).symm] at ha
  obtain ⟨s₀, -, h1⟩ := e.mem_map.1 (show s ∈ e (FinSeq omega) from hs)
  obtain ⟨a₀, -, h2⟩ := e.mem_map.1 ha
  exact ⟨s₀, a₀, h1, h2⟩

/-- **The Martin-Solovay trees of the systems `⟨μ_s*⟩`, in `V[J]`, and `⟨j(μ_s)⟩`, in `M`, are
equal**: the first clause of Corollary 5.6(1) (`cor:5.6-1`). -/
theorem msTree_eq (hp : ∀ s t, s ∈ FinSeq (omega : J.Ext) → t ∈ FinSeq (omega : J.Ext) → s ⊆ t →
      Projects (J.chkEmb Z) (app (sysStar (J.chkEmb Z) m) t) (app (sysStar (J.chkEmb Z) m) s))
    {θ : (J.uf hℙ).Ult} (hθ : IsOrd θ) :
    π (msTree omega ((J.uf hℙ).j Z) d θ) = msTree omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (π θ) := by
  let e := H.col.emb
  have hmF : ∀ {s}, s ∈ FinSeq (omega : (J.uf hℙ).Ult) → π s ∈ FinSeq (omega : J.Ext) :=
    fun hs => by rw [← H.map_FinSeq_omega, H.col.mem_iff]; exact hs
  have key : ∀ s a, opair (π s) (π a) ∈ msTree omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (π θ) ↔
      opair s a ∈ msTree omega ((J.uf hℙ).j Z) d θ := fun s a => by
    rw [opair_mem_msTree, opair_mem_msTree, ← and_assoc, ← and_assoc, ← and_assoc, ← and_assoc,
      and_assoc (b := dom (π a) = _), and_assoc (b := dom a = _), S.base_iff H hθ]
    refine and_congr_right fun ⟨⟨hs, _⟩, _, _⟩ => ?_
    have hdω : dom s ∈ omega := dom_mem_omega hs
    have hstep : ∀ n, succ n ∈ dom s →
        ((∃ α, app (π a) (succ (π n)) ∈ α ∧ PiMap (J.chkEmb Z)
          (app (sysStar (J.chkEmb Z) m) (rst (π s) (π n)))
          (app (sysStar (J.chkEmb Z) m) (rst (π s) (succ (π n)))) (app (π a) (π n)) α) ↔
        ∃ α, app a (succ n) ∈ α ∧ PiMap ((J.uf hℙ).j Z) (app d (rst s n))
          (app d (rst s (succ n))) (app a n) α) := fun n hn => by
      have hn1 := mem_omega_of_mem hdω hn
      have hn0 := mem_omega_of_mem hn1 (mem_succ.2 (.inr rfl))
      have h1 := rst_mem_FinSeq_of_mem_omega hs hn0
      have h2 := rst_mem_FinSeq_of_mem_omega hs hn1
      have h3 := S.step_iff H (a := app a n) (x := app a (succ n)) h1 h2
        ((S.projects_iff H h1 h2).1 (hp _ _ (hmF h1) (hmF h2)
          (H.col.emb.subset_iff.2 (rst_mono fun z hz => mem_succ.2 (.inl hz)))))
      rwa [show π (app a (succ n)) = app (π a) (succ (π n)) from
          (e.map_app _ _).trans (congrArg _ (e.map_succ n)),
        show π (app a n) = app (π a) (π n) from e.map_app _ _,
        show π (rst s n) = rst (π s) (π n) from e.map_rst _ _,
        show π (rst s (succ n)) = rst (π s) (succ (π n)) from
          (e.map_rst _ _).trans (congrArg _ (e.map_succ n))] at h3
    constructor
    · intro h n hn
      exact (hstep n hn).1 (h (π n) (by
        rw [← show π (succ n) = succ (π n) from e.map_succ n, ← show π (dom s) = dom (π s) from
          e.map_dom s, H.col.mem_iff]; exact hn))
    · intro h n' hn'
      rw [← show π (dom s) = dom (π s) from e.map_dom s] at hn'
      obtain ⟨k, hk, h1⟩ := e.mem_map.1 (show succ n' ∈ e (dom s) from hn')
      obtain ⟨n, -, rfl⟩ := e.mem_map.1 (show n' ∈ e k from h1 ▸ mem_succ.2 (.inr rfl))
      rw [← e.map_succ, e.eq_iff] at h1
      exact (hstep n (h1 ▸ hk)).2 (h n (h1 ▸ hk))
  refine SetModel.ext fun p => ?_
  constructor
  · intro hw
    obtain ⟨w, hw₁, rfl⟩ := e.mem_map.1 (show p ∈ e _ from hw)
    obtain ⟨s, a, rfl, -⟩ := mem_msTree.1 hw₁
    rw [e.map_opair]; exact (key s a).2 hw₁
  · intro hw
    obtain ⟨s', a', rfl, ⟨hs, ha⟩, -⟩ := mem_msTree.1 hw
    obtain ⟨s, a, rfl, rfl⟩ := S.exists_pair H hθ hs ha
    rw [← show π (opair s a) = opair (π s) (π a) from e.map_opair _ _, H.col.mem_iff]
    exact (key s a).1 hw

/-- The trees of the weak homogeneity systems are equal. -/
theorem wmsTree_eq {θ : (J.uf hℙ).Ult} (hθ : IsOrd θ) :
    π (wmsTree omega ((J.uf hℙ).j Z) d θ) = wmsTree omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (π θ) := by
  let e := H.col.emb
  have hmF : ∀ {s}, s ∈ FinSeq (omega : (J.uf hℙ).Ult) → π s ∈ FinSeq (omega : J.Ext) :=
    fun hs => by rw [← H.map_FinSeq_omega, H.col.mem_iff]; exact hs
  have key : ∀ s a, opair (π s) (π a) ∈ wmsTree omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (π θ) ↔
      opair s a ∈ wmsTree omega ((J.uf hℙ).j Z) d θ := fun s a => by
    rw [opair_mem_wmsTree, opair_mem_wmsTree, ← and_assoc, ← and_assoc, ← and_assoc, ← and_assoc,
      and_assoc (b := dom (π a) = _), and_assoc (b := dom a = _), S.base_iff H hθ]
    refine and_congr_right fun ⟨⟨hs, _⟩, _, _⟩ => ?_
    have hdω : dom s ∈ omega := dom_mem_omega hs
    have hstep : ∀ n k, n ∈ k → k ∈ dom s →
        ((Projects (J.chkEmb Z) (app (sysStar (J.chkEmb Z) m) (rst (π s) (π k)))
          (app (sysStar (J.chkEmb Z) m) (rst (π s) (π n))) →
        ∃ α, app (π a) (π k) ∈ α ∧ PiMap (J.chkEmb Z)
          (app (sysStar (J.chkEmb Z) m) (rst (π s) (π n)))
          (app (sysStar (J.chkEmb Z) m) (rst (π s) (π k))) (app (π a) (π n)) α) ↔
        (Projects ((J.uf hℙ).j Z) (app d (rst s k)) (app d (rst s n)) →
        ∃ α, app a k ∈ α ∧ PiMap ((J.uf hℙ).j Z) (app d (rst s n))
          (app d (rst s k)) (app a n) α)) := fun n k hnk hk => by
      have hk1 := mem_omega_of_mem hdω hk
      have h1 := rst_mem_FinSeq_of_mem_omega hs (mem_omega_of_mem hk1 hnk)
      have h2 := rst_mem_FinSeq_of_mem_omega hs hk1
      rw [← show π (app a k) = app (π a) (π k) from e.map_app _ _,
        ← show π (app a n) = app (π a) (π n) from e.map_app _ _,
        ← show π (rst s n) = rst (π s) (π n) from e.map_rst _ _,
        ← show π (rst s k) = rst (π s) (π k) from e.map_rst _ _, S.projects_iff H h1 h2]
      exact imp_congr_right fun h3 => S.step_iff H h1 h2 h3
    constructor
    · intro h n k hnk hk
      exact (hstep n k hnk hk).1 (h (π n) (π k) ((H.col.mem_iff _ _).2 hnk) (by
        rw [← show π (dom s) = dom (π s) from e.map_dom s, H.col.mem_iff]; exact hk))
    · intro h n' k' hnk hk'
      rw [← show π (dom s) = dom (π s) from e.map_dom s] at hk'
      obtain ⟨k, hk, rfl⟩ := e.mem_map.1 (show k' ∈ e (dom s) from hk')
      obtain ⟨n, hn, rfl⟩ := e.mem_map.1 hnk
      exact (hstep n k hn hk).2 (h n k hn hk)
  refine SetModel.ext fun p => ?_
  constructor
  · intro hw
    obtain ⟨w, hw₁, rfl⟩ := e.mem_map.1 (show p ∈ e _ from hw)
    obtain ⟨s, a, rfl, -⟩ := mem_wmsTree.1 hw₁
    rw [e.map_opair]; exact (key s a).2 hw₁
  · intro hw
    obtain ⟨s', a', rfl, ⟨hs, ha⟩, -⟩ := mem_wmsTree.1 hw
    obtain ⟨s, a, rfl, rfl⟩ := S.exists_pair H hθ hs ha
    rw [← show π (opair s a) = opair (π s) (π a) from e.map_opair _ _, H.col.mem_iff]
    exact (key s a).1 hw

end SysMatch

/-! ### Towers of measures -/

namespace SmallColl

variable (H : SmallColl J hℙ π κ) {h t : J.Ext} {T : (J.uf hℙ).Ult}

include H

/-- The numbers of `V[J]` are the images of the numbers of `M`. -/
theorem exists_omega' {n : J.Ext} (hn : n ∈ (omega : J.Ext)) :
    ∃ k, k ∈ (omega : (J.uf hℙ).Ult) ∧ n = π k := H.col.emb.exists_omega hn

/-- The reals of `V[J]` belong to `M`. -/
theorem exists_real {x : J.Ext} (hx : IsFunc x omega omega) :
    ∃ x₀, IsFunc x₀ omega omega ∧ x = π x₀ := by
  obtain ⟨x₀, rfl⟩ := H.closed x hx.isFn fun n hn => by
    obtain ⟨k, -, h1⟩ := H.exists_omega' (hx.app_mem hn); exact ⟨k, h1.symm⟩
  exact ⟨x₀, H.col.emb.isReal_iff.1 hx, rfl⟩

/-- The sequence `⟨μ_n*⟩` is a tower in `V[J]` if and only if `⟨j(μ_n)⟩` is a tower in `M`. -/
theorem isMeasTower_iff (hT : ∀ n, n ∈ (omega : (J.uf hℙ).Ult) → ∃ μ, IsMeasOn κ (FinSeq Z) μ ∧
      app h (π n) = J.chkEmb μ ∧ app t (π n) = starM J Z μ ∧ app T n = (J.uf hℙ).j μ) :
    IsMeasTower (J.chkEmb Z) omega t ↔ IsMeasTower ((J.uf hℙ).j Z) omega T := by
  let e := H.col.emb
  have hω : ∀ {n}, n ∈ (omega : (J.uf hℙ).Ult) → π n ∈ (omega : J.Ext) := e.mem_omega_iff.2
  have h1 : ∀ n k, n ∈ (omega : (J.uf hℙ).Ult) → k ∈ (omega : (J.uf hℙ).Ult) →
      (Projects (J.chkEmb Z) (app t (π n)) (app t (π k)) ↔
        Projects ((J.uf hℙ).j Z) (app T n) (app T k)) := fun n k hn hk => by
    obtain ⟨μ, hμ, -, h1, h2⟩ := hT n hn
    obtain ⟨ν, hν, -, h3, h4⟩ := hT k hk
    rw [h1, h2, h3, h4, projects_starM_iff J hμ.ult hν.ult (H.isMeasOn₁_star hμ).ult
      (H.isMeasOn₁_star hν).ult, projects_j_iff]
  have h2 : ∀ n, n ∈ (omega : (J.uf hℙ).Ult) →
      (IsDim (J.chkEmb Z) (app t (π n)) (π n) ↔ IsDim ((J.uf hℙ).j Z) (app T n) n) := fun n hn => by
    obtain ⟨μ, hμ, -, h1, h2⟩ := hT n hn
    obtain ⟨k, hk, rfl⟩ := H.exists_omega hn
    rw [h1, h2, H.col.j_omega hk, isDim_starM_iff J hμ.ult, isDim_j_iff]
  constructor
  · intro h3
    refine ⟨Subset.refl _, fun n hn => ⟨?_, (h2 n hn).1 (h3.isDim (hω hn)), fun k hk hk' =>
      (h1 n k hn hk').1 (h3.projects (hω hn) (e.subset_iff.2 hk) (hω hk'))⟩⟩
    obtain ⟨μ, hμ, -, -, h4⟩ := hT n hn
    rw [h4]; exact H.isMeasOn₁_j hμ
  · intro h3
    refine ⟨Subset.refl _, fun n' hn' => ?_⟩
    obtain ⟨n, hn, rfl⟩ := H.exists_omega' hn'
    refine ⟨?_, (h2 n hn).2 (h3.isDim hn), fun k' hk hk' => ?_⟩
    · obtain ⟨μ, hμ, -, h4, -⟩ := hT n hn
      rw [h4]; exact H.isMeasOn₁_star hμ
    · obtain ⟨k, hk₁, rfl⟩ := H.exists_omega' hk'
      exact (h1 n k hn hk₁).2 (h3.projects hn (e.subset_iff.1 hk) hk₁)

/-- The tower `⟨μ_n*⟩` is countably complete in `V[J]` if and only if the tower `⟨j(μ_n)⟩` is countably
complete in `M`. -/
theorem ctblComplete_iff (hT : ∀ n, n ∈ (omega : (J.uf hℙ).Ult) → ∃ μ, IsMeasOn κ (FinSeq Z) μ ∧
      app h (π n) = J.chkEmb μ ∧ app t (π n) = starM J Z μ ∧ app T n = (J.uf hℙ).j μ)
    (ht : IsMeasTower (J.chkEmb Z) omega t) : CtblComplete t ↔ CtblComplete T := by
  let e := H.col.emb
  have hcongr : ∀ {g g' : J.Ext}, (∀ n, n ∈ (omega : J.Ext) → app g n = app g' n) →
      (CC g ↔ CC g') := fun {g g'} h1 =>
    ⟨fun h2 B hB => h2 B fun n hn => (h1 n hn).symm ▸ hB n hn,
      fun h2 B hB => h2 B fun n hn => h1 n hn ▸ hB n hn⟩
  -- the measures of `V` generate their extensions
  have h1 : CC t ↔ CC h := by
    constructor
    · intro h2 B hB
      refine h2 B fun n' hn' => ?_
      obtain ⟨n, hn, rfl⟩ := H.exists_omega' hn'
      obtain ⟨μ, hμ, h3, h4, -⟩ := hT n hn
      have h5 := hB _ hn'
      rw [h3] at h5
      obtain ⟨A, hA, h6⟩ := J.chkEmb.mem_map.1 h5
      rw [h4, h6]; exact (chk_mem_starM J hμ.ult).2 hA
    · intro h2 B hB
      obtain ⟨C, -, hC⟩ := exists_fn (R := fun n A => A ∈ app h n ∧ A ⊆ app B n) omega
        fun n' hn' => by
          obtain ⟨n, hn, rfl⟩ := H.exists_omega' hn'
          obtain ⟨μ, hμ, h3, h4, -⟩ := hT n hn
          have h5 := hB _ hn'
          rw [h4, starM, mem_ustar] at h5
          rw [h3]; exact h5.2
      exact (h2 C fun n hn => (hC n hn).1).congr fun n hn => (hC n hn).2
  obtain ⟨c, -, hc⟩ := H.col.exists_jmap (cms κ (FinSeq Z))
  have h2 : ∀ n, n ∈ (omega : J.Ext) → app h n ∈ J.chkEmb (cms κ (FinSeq Z)) := fun n' hn' => by
    obtain ⟨n, hn, rfl⟩ := H.exists_omega' hn'
    obtain ⟨μ, hμ, h3, -, -⟩ := hT n hn
    rw [h3]; exact J.chkEmb.mem_iff.2 (mem_cms.2 (hμ.isCM_self H.lim.1))
  have h3 : CC h ↔ CC (e T) := by
    refine (Iff.intro (H.col.cc_jmap H.mem H.lim.1 h2 hc) (H.col.cc_of_jmap H.mem H.lim h2 hc)).trans
      (hcongr fun n' hn' => ?_)
    obtain ⟨n, hn, rfl⟩ := H.exists_omega' hn'
    obtain ⟨μ, hμ, h3, -, h4⟩ := hT n hn
    rw [app_lam hn', h3, hc μ (mem_cms.2 (hμ.isCM_self H.lim.1)), ← h4]
    exact e.map_app _ _
  rw [ht.ctblComplete_iff_cc, ((H.isMeasTower_iff hT).1 ht).ctblComplete_iff_cc, h1, h3]
  exact e.cc_iff H.closed

end SmallColl

namespace SysMatch

variable {m : J.Ext} {d : (J.uf hℙ).Ult} (S : SysMatch J hℙ π κ Z m d) (H : SmallColl J hℙ π κ)

include S H

/-- The measures of the tower at `x ∈ ω^ω`. -/
theorem twr_val {x : (J.uf hℙ).Ult} (hx : IsFunc x omega omega) :
    ∀ n, n ∈ (omega : (J.uf hℙ).Ult) → ∃ μ, IsMeasOn κ (FinSeq Z) μ ∧
      app (lam omega fun n => app m (rst (π x) n)) (π n) = J.chkEmb μ ∧
      app (twr (sysStar (J.chkEmb Z) m) (π x)) (π n) = starM J Z μ ∧
        app (twr d x) n = (J.uf hℙ).j μ := fun n hn => by
  have hn' : π n ∈ (omega : J.Ext) := H.col.emb.mem_omega_iff.2 hn
  obtain ⟨μ, hμ, h1, h2, h3⟩ := S.vals H (hx.rst_mem_FinSeq hn)
  rw [show π (rst x n) = rst (π x) (π n) from H.col.emb.map_rst _ _] at h1 h2
  exact ⟨μ, hμ, by rw [app_lam hn', h1], by rw [app_twr hn', h2], by rw [app_twr hn, h3]⟩

/-- The measures of the sequence `⟨μ_{x ↾ i_n} : n < ω⟩`. -/
theorem subTwr_val {x i : (J.uf hℙ).Ult} (hx : IsFunc x omega omega) (hi : IsFunc i omega omega) :
    ∀ n, n ∈ (omega : (J.uf hℙ).Ult) → ∃ μ, IsMeasOn κ (FinSeq Z) μ ∧
      app (lam omega fun n => app m (rst (π x) (app (π i) n))) (π n) = J.chkEmb μ ∧
      app (subTwr (sysStar (J.chkEmb Z) m) (π x) (π i)) (π n) = starM J Z μ ∧
        app (subTwr d x i) n = (J.uf hℙ).j μ := fun n hn => by
  have hn' : π n ∈ (omega : J.Ext) := H.col.emb.mem_omega_iff.2 hn
  obtain ⟨μ, hμ, h1, h2, h3⟩ := S.vals H (hx.rst_mem_FinSeq (hi.app_mem hn))
  rw [show π (rst x (app i n)) = rst (π x) (app (π i) (π n)) from
    (H.col.emb.map_rst _ _).trans (congrArg _ (H.col.emb.map_app _ _))] at h1 h2
  exact ⟨μ, hμ, by rw [app_lam hn', h1], by rw [app_subTwr hn', h2], by rw [app_subTwr hn, h3]⟩

/-- **The sets `S_{μ*}`, in `V[J]`, and `S_{j(μ)}`, in `M`, are equal**: the second clause of
Corollary 5.6(1) (`cor:5.6-1`). -/
theorem homS_eq {κ' : J.Ext} (hs : IsHomog κ' omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m)) :
    homS omega (sysStar (J.chkEmb Z) m) = π (homS omega d) := by
  have key : ∀ x, IsFunc x omega omega →
      (π x ∈ homS omega (sysStar (J.chkEmb Z) m) ↔ x ∈ homS omega d) := fun x hx => by
    have hx' : IsFunc (π x) omega omega := H.col.emb.isReal_iff.2 hx
    rw [mem_homS, mem_homS, and_iff_right hx, and_iff_right hx']
    exact H.ctblComplete_iff (S.twr_val H hx) (hs.isMeasTower hx')
  refine SetModel.ext fun x' => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨x, hx₀, rfl⟩ := H.exists_real (mem_homS.1 hx).1
    exact (H.col.mem_iff _ _).2 ((key x hx₀).1 hx)
  · obtain ⟨x, rfl⟩ := H.col.trans _ _ hx
    have hx₀ := (H.col.mem_iff _ _).1 hx
    exact (key x (mem_homS.1 hx₀).1).2 hx₀

/-- The sets `W_{μ*}`, in `V[J]`, and `W_{j(μ)}`, in `M`, are equal. -/
theorem whomS_eq : whomS omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) =
    π (whomS omega ((J.uf hℙ).j Z) d) := by
  have key : ∀ x, IsFunc x omega omega → (π x ∈ whomS omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) ↔
      x ∈ whomS omega ((J.uf hℙ).j Z) d) := fun x hx => by
    have hx' : IsFunc (π x) omega omega := H.col.emb.isReal_iff.2 hx
    have h1 : ∀ i, IsFunc i omega omega →
        ((IsMeasTower (J.chkEmb Z) omega (subTwr (sysStar (J.chkEmb Z) m) (π x) (π i)) ∧
          CtblComplete (subTwr (sysStar (J.chkEmb Z) m) (π x) (π i))) ↔
        (IsMeasTower ((J.uf hℙ).j Z) omega (subTwr d x i) ∧ CtblComplete (subTwr d x i))) := fun i hi =>
      ⟨fun ⟨h2, h3⟩ => ⟨(H.isMeasTower_iff (S.subTwr_val H hx hi)).1 h2,
        (H.ctblComplete_iff (S.subTwr_val H hx hi) h2).1 h3⟩, fun ⟨h2, h3⟩ =>
          have h4 := (H.isMeasTower_iff (S.subTwr_val H hx hi)).2 h2
          ⟨h4, (H.ctblComplete_iff (S.subTwr_val H hx hi) h4).2 h3⟩⟩
    rw [mem_whomS, mem_whomS, and_iff_right hx, and_iff_right hx']
    constructor
    · rintro ⟨i', hi', h2⟩
      obtain ⟨i, hi, rfl⟩ := H.exists_real hi'
      exact ⟨i, hi, (h1 i hi).1 h2⟩
    · rintro ⟨i, hi, h2⟩
      exact ⟨π i, H.col.emb.isReal_iff.2 hi, (h1 i hi).2 h2⟩
  refine SetModel.ext fun x' => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨x, hx₀, rfl⟩ := H.exists_real (mem_whomS.1 hx).1
    exact (H.col.mem_iff _ _).2 ((key x hx₀).1 hx)
  · obtain ⟨x, rfl⟩ := H.col.trans _ _ hx
    have hx₀ := (H.col.mem_iff _ _).1 hx
    exact (key x (mem_whomS.1 hx₀).1).2 hx₀

end SysMatch

end Tower

end DerivedModel
