module

public import DerivedModel.Section7.Lemma7_6Homstar
public import DerivedModel.Section9.Theorem9_3Extender
public import DerivedModel.Section9.Theorem9_3Trees

/-!
# Trees of `Σ²₁(A)` sets of the derived model in the models `V[G ↾ α]`

The parts of the proof of Theorem 9.3 of J. R. Steel, *The derived model theorem*, that compare the
derived model with the models `V[G ↾ α]`.

* `exists_generic_stage`: a forcing notion of `V[G ↾ α]` in `V_l` has generic filters in the models
  `V[G ↾ β]`.
* `IsRestr.exists_quotient`: the model `V[G ↾ β]` is a small extension of `V[G ↾ α][H]`.
* `collapseEq_of_derivedM`: the tree of a `Σ²₁(A)` set of the derived model satisfies the statement
  about the collapse in `V[G ↾ α]`.
* `mem_Homstar_of_collapseEq`: the projection of such a tree is in `Hom*`, if `l` is a limit of
  `<l`-strong cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Stages

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α β : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)} {K' : Generic (levyCol β)}

/-- **Generic filters in the derived model.** For a forcing notion of `V[G ↾ α]` in `V_l` there is
below any condition a filter that is generic over `V[G ↾ α]` and belongs to some `V[G ↾ β]`, `α ≤ β
< l`. -/
theorem exists_generic_stage (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {ℙ : ForcingNotion K.Ext}
    (hP : ℙ.P ∈ Vs (K.chkEmb l)) {p : K.Ext} (hp : p ∈ ℙ.P) : ∃ H : Generic ℙ, p ∈ H ∧
      ∃ β, β ∈ l ∧ ∃ (hαβ : α ⊆ β) (K' : Generic (levyCol β)) (h' : IsRestr G K') (s : K'.Ext),
        IsImg (h.step h' hαβ) H s := by
  let i := InL.emb (opair (Rstar G) (Homstar G))
  have hlev := ctblLevels_derivedM hl hα h
  obtain ⟨H, s, hpH, hs⟩ := hlev.exists_generic hP hp
  -- the filter is a hereditarily countable set of the derived model
  have hsc : IsHC s := by
    obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hP
    obtain ⟨R, hR, h2⟩ := hlev.level ξ hξ
    refine isHC_of_subset (t := R) ?_ ?_ hR
    · refine i.isTrans_iff.1 ?_
      rw [show i R = h.emb (Vs ξ) from h2]
      exact h.emb.isTrans_iff.2 (isTrans_Vs (hlev.isLim.1.mem hξ))
    · refine i.subset_iff.1 fun u hu => ?_
      obtain ⟨q, hq, rfl⟩ := (hs u).1 hu
      rw [show i R = h.emb (Vs ξ) from h2]
      exact h.emb.mem_iff.2 (h1 _ (H.mem_P hq))
  obtain ⟨β₀, hβ₀, K₀, h₀, s₀, hs₀⟩ := exists_hc_ext hl ⟨s, hsc⟩
  obtain ⟨β, hβ, hαβ, hββ, K', h'⟩ := exists_later G hl.1.1 hα hβ₀
  refine ⟨H, hpH, β, hβ, hαβ, K', h', h₀.step h' hββ s₀.1, fun u => ?_⟩
  rw [← h'.emb.mem_iff, h₀.emb_step h' hββ, ← hs₀]
  refine (hs _).trans (exists_congr fun q => and_congr_right fun _ => ?_)
  rw [← h.emb_step h' hαβ, h'.emb.eq_iff]

/-- **The quotient.** If a filter `H` that is generic over `V[G ↾ α]` belongs to `V[G ↾ β]`, then
`V[G ↾ β]` is an extension of `V[G ↾ α][H]` by a poset of size less than `l`. -/
theorem IsRestr.exists_quotient (hl : IsLimWoodin l) (hβ : β ∈ l) (h : IsRestr G K) (h' : IsRestr G K')
    (hαβ : α ⊆ β) {ℙ : ForcingNotion K.Ext} {H : Generic ℙ} {s : K'.Ext} (hs : IsImg (h.step h' hαβ) H s) :
    ∃ 𝕋 : ForcingNotion H.Ext, SizeLt 𝕋.P (H.chkEmb (K.chkEmb l)) ∧
      ∃ (J : Generic 𝕋) (e : J.Ext ≃[L] K'.Ext), ∀ x, e (J.chkEmb x) = IsImg.emb hs x := by
  obtain ⟨𝕋₁, ⟨γ, hγ, h1⟩, J₁, e₁, he₁⟩ := h.exists_small hl hβ h' hαβ
  have hs₁ : IsImg J₁.chkEmb H (e₁.symm s) := fun u => by
    rw [← mem_equiv e₁, e₁.apply_symm_apply, hs]
    refine exists_congr fun q => and_congr_right fun _ => ?_
    rw [← he₁, e₁.injective.eq_iff]
  obtain ⟨𝕋, h𝕋, J, e₂, he₂, -⟩ := exists_quotient_equiv hs₁
  refine ⟨𝕋, .of_subset h𝕋 ⟨_, H.chkEmb.mem_iff.2 hγ, H.chkEmb.leC h1⟩, J, e₁.comp e₂, fun x => ?_⟩
  change e₁ (e₂ (J.chkEmb x)) = _
  obtain ⟨a, rfl⟩ := H.val_surjective x
  rw [he₂, IsImg.emb_val, IsImg.emb_val, ← he₁]
  have h2 := (equivEmb e₁).map_ev (e₁.symm s) (J₁.chkEmb a)
  rwa [equivEmb_apply, equivEmb_apply, equivEmb_apply, e₁.apply_symm_apply] at h2

/-- Absolute complements of `V[G ↾ α][H]` in `V[G ↾ β]`. -/
theorem IsRestr.isAbsCompl_quotient (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) (h : IsRestr G K)
    (h' : IsRestr G K') (hαβ : α ⊆ β) {ℙ : ForcingNotion K.Ext} (hP : SizeLt ℙ.P (K.chkEmb l)) {H : Generic ℙ}
    {s : K'.Ext} (hs : IsImg (h.step h' hαβ) H s) {Y T : H.Ext}
    (hT : IsAbsCompl (H.chkEmb (K.chkEmb l)) omega Y T) :
    IsAbsCompl (K'.chkEmb l) omega (IsImg.emb hs Y) (IsImg.emb hs T) := by
  obtain ⟨𝕋, h𝕋, J, e, he⟩ := h.exists_quotient hl hβ h' hαβ hs
  obtain ⟨Z, S, h1⟩ := hT
  have h2 := (h1.ext ((hl.ext (sizeLt_levyCol hl hα) K).ext hP H) h𝕋 J).equiv e
  simp only [he, IsImg.emb_chk, h.step_chk h' hαβ, (IsImg.emb hs).map_omega] at h2
  exact ⟨_, _, h2⟩

/-- **The statement about the collapse for the tree of a `Σ²₁(A)` set.** Let `A ∈ Hom*` be the set
`p[S] ∩ ℝ*` for a tree `S` of `V[G ↾ α]`, and let the tree `T` of `V[G ↾ α]` project to the set `U`
that is defined in the derived model by `U(x) ↔ ∃ B ⊆ ℝ* (HC*, ∈, A, B) ⊨ φ[x]`. Then `V[G ↾ α]`
satisfies the statement about the collapse up to `l` for `T` and `S`. -/
theorem collapseEq_of_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K)
    {φ : (LP 2).BoundedFormula Empty 1} {A U : DerivedM G} {Y S γ T : K.Ext} (hS : IsTreeOn S Y)
    (hA : (A : G.Ext) = proj (h.emb S) (h.emb Y) ∩ Rstar G)
    (hU : ∀ x, x ∈ U ↔ x ∈ Rl (DerivedM G) ∧ ∃ B, B ⊆ Rl (DerivedM G) ∧ HCSatR ![A, B] φ ![x])
    (hT : IsTreeOn T γ) (hTU : (U : G.Ext) = proj (h.emb T) (h.emb γ) ∩ Rstar G) :
    CollapseEq φ (K.chkEmb l) Y S γ T := by
  refine h.collapseEq hl hα hS hT fun x hx => ?_
  let z : DerivedM G := ⟨x, (inL_left _ _).mem hx⟩
  have hz : z ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G z).2 hx
  have h1 : x ∈ proj (h.emb T) (h.emb γ) ↔ z ∈ U := by
    change _ ↔ (z : G.Ext) ∈ (U : G.Ext)
    rw [hTU, mem_inter]; exact (and_iff_left hx).symm
  rw [h1, hU, and_iff_right hz, ← hA]
  exact (relP_iff (N := InL (opair (Rstar G) (Homstar G))) (Φ := HasWitness φ) (c := ![(A : G.Ext), x]) ![A, z]
    fun i => by fin_cases i <;> rfl).symm

end Stages

section Final

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- **The main step of Theorem 9.3 in the derived model.** Let `l` be a limit of Woodin cardinals
and of `<l`-strong cardinals, and let the trees `T` and `S` of `V[G ↾ α]` satisfy the statement
about the collapse up to `l`, where `S` is `l`-absolutely complemented. Then `p[T] ∩ ℝ*` is in
`Hom*`.

The model `V[G ↾ α]` is the ground model. A cardinal `κ > α` that is `<l`-strong in `V` is
`<l`-strong in `V[G ↾ α]` (`IsLtStrong.ext`). By `CollapseEq.isAbsCompl`, which applies Theorem 4.5
in `V[G ↾ α]`, the tree `T` is `l`-absolutely complemented in `V[G ↾ α][g]` for a filter `g` on
`Col(ω, 2^(2^κ))` in the derived model, and so in some `V[G ↾ β]`. -/
theorem mem_Homstar_of_collapseEq (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    {G : Generic (levyCol l)} {α : V} {K : Generic (levyCol α)} (hα : α ∈ l) (h : IsRestr G K)
    {φ : (LP 2).BoundedFormula Empty 1} {Y S γ T : K.Ext} (hS : IsAbsCompl (K.chkEmb l) omega Y S)
    (hT : IsTreeOn T γ) (hφ : CollapseEq φ (K.chkEmb l) Y S γ T) :
    proj (h.emb T) (h.emb γ) ∩ Rstar G ∈ Homstar G := by
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  obtain ⟨κ, hακ, hκ⟩ := hs α hα
  obtain ⟨M, J, hJ⟩ := hκ.2.2 κ hκ.1
  have : IsZFC (classSub M) := isZFC_of_emb hJ.emb
  have hin := hJ.strongAt.isInacc
  have hP : colP α ∈ Vs κ := colP_mem_Vs hin.isLim hin.2.1 hακ
  have hκK : IsLtStrong (K.chkEmb l) (K.chkEmb κ) := hκ.ext hl hP
    (isTrans_mem_Vs hin.isLim (fun z hz => by
      change z ∈ colR α at hz
      rw [colR, mem_sep] at hz; exact hz.1) (prod_mem_Vs hin.isLim hP hP)) K
  obtain ⟨μ, hμ, h1, h2⟩ := exists_card (power (power (K.chkEmb κ)))
  have hμl : μ ∈ K.chkEmb l := by
    obtain ⟨δ, hδl, hκδ, -, hδ⟩ := hlK.exists_above hκK.1 hκK.1
    exact hlK.1.1.trans (mem_of_leC_Vs hδ.1.1.1 hδ.1.Vs_leC (power_mem_Vs hδ.1.1.1
      (power_mem_Vs hδ.1.1.1 (ord_mem_Vs hδ.1.1.1 hκδ))) hμ h2) hδl
  have hgl : (colOm μ).P ∈ Vs (K.chkEmb l) := omP_mem_Vs hlK.1 hlK.omega_mem hμl
  -- a filter on `Col(ω, 2^(2^κ))` in the derived model
  obtain ⟨g, -, β, hβ, hαβ, K', h', s, hs⟩ :=
    exists_generic_stage hl hα h hgl (colOm μ).isPoset.1.choose_spec
  have h3 := h.isAbsCompl_quotient hl hα hβ h' hαβ (hlK.sizeLt_of_mem_Vs hgl) hs
    (hφ.isAbsCompl hlK hκK ⟨hμ, h1, h2⟩ hS hT g)
  rw [IsImg.emb_chk, IsImg.emb_chk] at h3
  exact (mem_Homstar hl.1.1 G).2 ⟨β, hβ, K', h', _, _, h3, by rw [h.emb_step h' hαβ, h.emb_step h' hαβ]⟩

end Final

end DerivedModel
