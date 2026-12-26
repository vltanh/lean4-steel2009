module

public import DerivedModel.Section7.Lemma7_6Homstar
public import DerivedModel.Section8.Lemma8_2
public import DerivedModel.Section9.Theorem9_3Extender
public import DerivedModel.Section9.Theorem9_3Trees

/-!
# Trees of `Σ²₁(A)` sets of the derived model in the models `V[G ↾ α]`

The parts of the proof of Theorem 9.3 of J. R. Steel, *The derived model theorem*, that compare the
derived model with the models `V[G ↾ α]`.

* `exists_generic_stage`: a forcing notion of `V[G ↾ α]` in `V_l` has generic filters in the models
  `V[G ↾ β]`.
* `IsRestr.exists_quotient`: the model `V[G ↾ β]` is a small extension of `V[G ↾ α][H]`.
* `sigTree_of_derivedM`: the tree of a `Σ²₁(A)` set of the derived model satisfies the condition
  `SigTree` in `V[G ↾ α]`.
* `mem_Homstar_of_sigTree`: the projection of such a tree is in `Hom*`, if `l` is a limit of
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

section Steps

variable {γ : V} {L' : Generic (levyCol γ)}

omit [Countable V] in
/-- The embeddings of the models `V[G ↾ α]` commute. -/
theorem IsRestr.step_step (h : IsRestr G K) (h' : IsRestr G K') (h'' : IsRestr G L') (hαβ : α ⊆ β) (hβγ : β ⊆ γ)
    (hαγ : α ⊆ γ) (x : K.Ext) : h'.step h'' hβγ (h.step h' hαβ x) = h.step h'' hαγ x :=
  h''.emb.inj (((h'.emb_step h'' hβγ _).trans (h.emb_step h' hαβ x)).trans (h.emb_step h'' hαγ x).symm)

variable (h : IsRestr G K) (h' : IsRestr G K') (h'' : IsRestr G L') (hαβ : α ⊆ β) (hβγ : β ⊆ γ) (hαγ : α ⊆ γ)
  {ℙ : ForcingNotion K.Ext} {H : Generic ℙ} {s : K'.Ext} (hs : IsImg (h.step h' hαβ) H s)

include hs

omit [Countable V] in
/-- The image of the filter in a later model. -/
theorem IsRestr.isImg_step : IsImg (h.step h'' hαγ) H (h'.step h'' hβγ s) := fun u => by
  refine (isImg_comp hs (h'.step h'' hβγ) u).trans (exists_congr fun q => and_congr_right fun _ => ?_)
  rw [EndEmb.comp_apply, h.step_step h' h'' hαβ hβγ hαγ]

omit [Countable V] in
theorem IsRestr.emb_isImg_step (x : H.Ext) :
    IsImg.emb (h.isImg_step h' h'' hαβ hβγ hαγ hs) x = h'.step h'' hβγ (IsImg.emb hs x) := by
  obtain ⟨a, rfl⟩ := H.val_surjective x
  rw [IsImg.emb_val, IsImg.emb_val, (h'.step h'' hβγ).map_ev, h.step_step h' h'' hαβ hβγ hαγ]

end Steps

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

/-- Theorem 6.1 with a real parameter for the extension from `V[G ↾ α][H]` to `V[G ↾ β]`. -/
theorem IsRestr.sigHom_iff (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) (h : IsRestr G K)
    (h' : IsRestr G K') (hαβ : α ⊆ β) {ℙ : ForcingNotion K.Ext} (hP : SizeLt ℙ.P (K.chkEmb l)) {H : Generic ℙ}
    {s : K'.Ext} (hs : IsImg (h.step h' hαβ) H s) {Y S : K.Ext} (hS : IsAbsCompl (K.chkEmb l) omega Y S)
    (φ : (LP 2).BoundedFormula Empty 1) {x : H.Ext} (hx : x ∈ Rl H.Ext) :
    (∃ B, B ∈ HomLt (H.chkEmb (K.chkEmb l)) omega ∧
        HCSatR ![proj (H.chkEmb S) (H.chkEmb Y), B] φ ![x]) ↔
      ∃ B, B ∈ HomLt (K'.chkEmb l) omega ∧
        HCSatR ![proj (h.step h' hαβ S) (h.step h' hαβ Y), B] φ ![IsImg.emb hs x] := by
  obtain ⟨𝕋, h𝕋, J, e, he⟩ := h.exists_quotient hl hβ h' hαβ hs
  have hlH := (hl.ext (sizeLt_levyCol hl hα) K).ext hP H
  have hSH : IsAbsCompl (H.chkEmb (K.chkEmb l)) omega (H.chkEmb Y) (H.chkEmb S) := by
    have h1 := hS.ext (hl.ext (sizeLt_levyCol hl hα) K) hP H
    rwa [H.chkEmb.map_omega] at h1
  have hStr : IsTreeOn (H.chkEmb S) (H.chkEmb Y) := let ⟨_, _, h1⟩ := hSH; h1.left
  have hA : proj (H.chkEmb S) (H.chkEmb Y) ∈ HomLt (H.chkEmb (K.chkEmb l)) omega := by
    rw [homLt_eq_uBk hlH]; exact mem_UBk.2 ⟨_, _, hSH, rfl⟩
  refine (sigHom_iff_ext_real hlH hA h𝕋 J (A' := proj (J.chkEmb (H.chkEmb S)) (J.chkEmb (H.chkEmb Y)))
    ⟨_, _, hSH, rfl, rfl⟩ φ hx).trans ?_
  have hlJ : e (J.chkEmb (H.chkEmb (K.chkEmb l))) = K'.chkEmb l := by
    rw [he, IsImg.emb_chk, h.step_chk h' hαβ]
  have key : ∀ B : J.Ext, B ∈ HomLt (J.chkEmb (H.chkEmb (K.chkEmb l))) omega ∧
      HCSatR ![proj (J.chkEmb (H.chkEmb S)) (J.chkEmb (H.chkEmb Y)), B] φ ![J.chkEmb x] ↔
      e B ∈ HomLt (K'.chkEmb l) omega ∧
        HCSatR ![proj (h.step h' hαβ S) (h.step h' hαβ Y), e B] φ ![IsImg.emb hs x] := fun B => by
    rw [← hlJ, mem_HomLt_equiv, ← he x]
    refine and_congr_right fun _ => hcSatR_iff_of_emb (equivEmb e) (fun r _ => e.surjective r) (fun y => ?_)
      (fun y => mem_equiv e) φ (J.chkEmb.mem_Rl_iff.2 hx)
    rw [← (equivEmb e).mem_proj_iff (J.chkEmb.isTreeOn hStr), equivEmb_apply, equivEmb_apply, equivEmb_apply,
      he, he, IsImg.emb_chk, IsImg.emb_chk]
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨_, (key B).1 hB⟩
  · rintro ⟨B, hB⟩
    obtain ⟨B, rfl⟩ := e.surjective B
    exact ⟨B, (key B).2 hB⟩

/-- For `A ∈ Hom_{<l}` of `V[G ↾ β]` the real `y` of `V[G ↾ β]` satisfies `φ` in `(HC, ∈, A, B)` if
and only if it does in `(HC*, ∈, A*, B*)`. -/
theorem hcSatR_isStar_pair (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A B : K.Ext}
    {A' B' : DerivedM G} (hA : IsStar h A A') (hB : IsStar h B B') (φ : (LP 2).BoundedFormula Empty 1)
    {y : K.Ext} {z : DerivedM G} (hy : y ∈ Rl K.Ext) (hz : (z : G.Ext) = h.emb y) :
    HCSatR ![A, B] φ ![y] ↔ HCSatR ![A', B'] φ ![z] := by
  have hzR : z ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G z).2 (hz ▸ (h.emb_mem_Rstar hl.1.1 hα).2 hy)
  rw [hcSatR_real_iff hy, hcSatR_real_iff hzR]
  exact hcSat_isStar_pair hl hα h hA hB φ _ _ fun _ => hz

/-- A set `A*` is also the set `B*` for a set `B ∈ Hom_{<l}` of each later model. -/
theorem IsStar.exists_step (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) {h : IsRestr G K} (h' : IsRestr G K')
    (hαβ : α ⊆ β) {A : K.Ext} {A' : G.Ext} (hA : IsStar h A A') :
    ∃ B, B ∈ HomLt (K'.chkEmb l) omega ∧ IsStar h' B A' := by
  obtain ⟨Y, T, h1, -, h2⟩ := hA
  have h3 := h1.step hl hα hβ h h' hαβ
  refine ⟨proj (h.step h' hαβ T) (h.step h' hαβ Y), ?_, _, _, h3, rfl, ?_⟩
  · rw [homLt_eq_uBk (hl.ext (sizeLt_levyCol hl hβ) K')]
    exact mem_UBk.2 ⟨_, _, h3, rfl⟩
  · rw [h.emb_step h' hαβ, h.emb_step h' hαβ]; exact h2

/-- **The statement about the collapse for the tree of a `Σ²₁(A)` set.** Let `A ∈ Hom*` be given by
the `l`-absolutely complemented tree `S` of `V[G ↾ α]`, and let the tree `T` of `V[G ↾ α]` project
to the set `U` that is defined in the derived model by `U(x) ↔ ∃ B ⊆ ℝ* (HC*, ∈, A, B) ⊨ φ[x]`. Then
`SigTree φ` holds for `T` and `S` in `V[G ↾ α]`.

If the condition fails in some extension, a condition `p` forces this. Below `p` there is a generic
filter `H` in the derived model. A real `x` of `V[G ↾ α][H]` is in `p[T]` if and only if `U(x)`. By
Lemma 7.4 (in the form of Corollary 7.8) `U(x)` has a witness in `Hom*`, that is, one in `Hom_{<l}`
of some `V[G ↾ β]`, and by Theorem 6.1 this is equivalent to a witness in `Hom_{<l}` of `V[G ↾
α][H]`.

Departure from the paper: the paper applies Lemma 7.4 in `M[g][h]`, after the embedding `j`. Here
Lemma 7.4 is applied for `V`, and `j` moves its conclusion, so that no collapse over `M[g][h]` is
needed. -/
theorem sigTree_of_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K)
    {φ : (LP 2).BoundedFormula Empty 1} {A U : DerivedM G} {Y S γ T : K.Ext}
    (hS : IsAbsCompl (K.chkEmb l) omega Y S) (hA : (A : G.Ext) = proj (h.emb S) (h.emb Y) ∩ Rstar G)
    (hU : ∀ x, x ∈ U ↔ x ∈ Rl (DerivedM G) ∧ ∃ B, B ⊆ Rl (DerivedM G) ∧ HCSatR ![A, B] φ ![x])
    (hT : IsTreeOn T γ) (hTU : (U : G.Ext) = proj (h.emb T) (h.emb γ) ∩ Rstar G) :
    SigTree φ (K.chkEmb l) Y S γ T := by
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  intro ℙ hP H₀
  by_contra hcon
  obtain ⟨p, hp, h0⟩ := (UP.sigAt φ).not.exists_forced H₀ ![chk (K.chkEmb l), chk Y, chk S, chk γ, chk T] hcon
  obtain ⟨H, hpH, β, hβ, hαβ, K₁, h₁, s, hs⟩ := exists_generic_stage hl hα h hP (H₀.mem_P hp)
  refine h0 H hpH ?_
  change SigAt φ (H.chkEmb (K.chkEmb l)) (H.chkEmb Y) (H.chkEmb S) (H.chkEmb γ) (H.chkEmb T)
  have hPs := hlK.sizeLt_of_mem_Vs hP
  -- the set `A` at the stage `β'`
  have hAst : ∀ {β' : V} (hαβ' : α ⊆ β') {K' : Generic (levyCol β')} (h' : IsRestr G K'), β' ∈ l →
      IsStar h' (proj (h.step h' hαβ' S) (h.step h' hαβ' Y)) (A : G.Ext) := fun hαβ' K' h' hβ' =>
    ⟨_, _, hS.step hl hα hβ' h h' hαβ', rfl, by rw [h.emb_step h' hαβ', h.emb_step h' hαβ']; exact hA⟩
  intro x hx
  -- the real `x` as an element of the derived model
  have hyR : IsImg.emb hs x ∈ Rl K₁.Ext := (IsImg.emb hs).mem_Rl_iff.2 hx
  have hzR : h₁.emb (IsImg.emb hs x) ∈ Rstar G := (h₁.emb_mem_Rstar hl.1.1 hβ).2 hyR
  let z : DerivedM G := ⟨h₁.emb (IsImg.emb hs x), (inL_left _ _).mem hzR⟩
  have hzR' : z ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G z).2 hzR
  have h1 : x ∈ proj (H.chkEmb T) (H.chkEmb γ) ↔ z ∈ U := by
    rw [← (IsImg.emb hs).mem_proj_iff (H.chkEmb.isTreeOn hT), IsImg.emb_chk, IsImg.emb_chk,
      ← h₁.emb.mem_proj_iff ((h.step h₁ hαβ).isTreeOn hT), h.emb_step h₁ hαβ, h.emb_step h₁ hαβ]
    change _ ↔ (z : G.Ext) ∈ (U : G.Ext)
    rw [hTU, mem_inter]
    exact (and_iff_left hzR).symm
  rw [h1, hU, and_iff_right hzR']
  constructor
  · rintro ⟨B, hB, hφ⟩
    have hAH : (A : G.Ext) ∈ Homstar G := (mem_Homstar hl.1.1 G).2 ⟨α, hα, K, h, Y, S, hS, hA⟩
    have h71 := theorem7_1 hl G
    obtain ⟨A', hA1, hA2, hA3⟩ := (h71.2 _).1 hAH
    obtain rfl : A' = A := Subtype.ext hA1
    -- a witness in `Hom*`, at a later stage
    obtain ⟨D, hD, hφ⟩ := (scsReflection_derivedM hl G).at_real φ hA3 hB hzR' hφ
    obtain ⟨β₂, hβ₂, K₂, h₂, D₀, -, hD₀⟩ :=
      (mem_Homstar_iff_exists_isStar hl _).1 ((h71.2 _).2 ⟨D, rfl, hD.subset, hD⟩)
    obtain ⟨δ, hδ, hβδ, hβ₂δ, K₃, h₃⟩ := exists_later G hl.1.1 hβ hβ₂
    have hαδ : α ⊆ δ := fun u hu => hβδ u (hαβ u hu)
    have hs₃ := h.isImg_step h₁ h₃ hαβ hβδ hαδ hs
    have hx₃ := h.emb_isImg_step h₁ h₃ hαβ hβδ hαδ hs x
    refine (h.sigHom_iff hl hα hδ h₃ hαδ hPs hs₃ hS φ hx).2 ?_
    obtain ⟨D₃, hD₃, h5⟩ := hD₀.exists_step hl hβ₂ hδ h₃ hβ₂δ
    exact ⟨D₃, hD₃, (hcSatR_isStar_pair hl hδ h₃ (hAst hαδ h₃ hδ) h5 φ
      ((IsImg.emb hs₃).mem_Rl_iff.2 hx) (by rw [hx₃, h₁.emb_step h₃ hβδ])).2 hφ⟩
  · intro hB
    obtain ⟨B, hB, hφ⟩ := (h.sigHom_iff hl hα hβ h₁ hαβ hPs hs hS φ hx).1 hB
    obtain ⟨B', hB', hBB⟩ := exists_isStar hl hβ h₁ hB
    refine ⟨B', ?_, (hcSatR_isStar_pair hl hβ h₁ (hAst hαβ h₁ hβ) hBB φ hyR rfl).1 hφ⟩
    obtain ⟨B₂, h3, h4, -⟩ := ((theorem7_1 hl G).2 _).1 hB'
    obtain rfl : B₂ = B' := Subtype.ext h3
    exact h4

end Stages

section Final

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- **The main step of Theorem 9.3 in the derived model.** Let `l` be a limit of Woodin cardinals
and of `<l`-strong cardinals, and let the tree `T` of `V[G ↾ α]` satisfy the condition `SigTree`.
Then `p[T] ∩ ℝ*` is in `Hom*`.

The model `V[G ↾ α]` is the ground model. A cardinal `κ > α` that is `<l`-strong in `V` is
`<l`-strong in `V[G ↾ α]` (`IsLtStrong.ext`). By `SigTree.isAbsCompl`, which applies Theorem 4.5 in
`V[G ↾ α]`, the tree `T` is `l`-absolutely complemented in `V[G ↾ α][g]` for a filter `g` on `Col(ω,
2^(2^κ))` in the derived model, and so in some `V[G ↾ β]`. -/
theorem mem_Homstar_of_sigTree (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    {G : Generic (levyCol l)} {α : V} {K : Generic (levyCol α)} (hα : α ∈ l) (h : IsRestr G K)
    {φ : (LP 2).BoundedFormula Empty 1} {Y S γ T : K.Ext} (hS : IsAbsCompl (K.chkEmb l) omega Y S)
    (hT : IsTreeOn T γ) (hφ : SigTree φ (K.chkEmb l) Y S γ T) :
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
