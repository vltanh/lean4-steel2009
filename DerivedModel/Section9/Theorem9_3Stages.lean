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
* `projEq_of_derivedM`: the equation in `V[G]` for the tree of a `Σ²₁(A)` set of the derived model.
* `IsRestr.mem_proj_of_witness`: a witness in `Hom_{<l}` of `V[G ↾ α][H]` gives a witness in the
  derived model.
* `StrongAt.mem_proj_of_projEq`: a real of `V[G ↾ α][H]` in `p[J(T)]` is in `p[T]`.
* `IsRestr.isAbsCompl_of_projEq`: such a tree has an `l`-absolute complement in `V[G ↾ α][g]`, for
  `g` generic on `Col(ω, 2^(2^κ))`, if `κ` is `<l`-strong in `V[G ↾ α]`.
* `mem_Homstar_of_projEq`: the projection of such a tree is in `Hom*`, if `l` is a limit of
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

/-- **The equation for the tree of a `Σ²₁(A)` set.** Let `A ∈ Hom*` be the set `p[S] ∩ ℝ*` for a
tree `S` of `V[G ↾ α]`, and let the tree `T` of `V[G ↾ α]` project to the set `U` that is defined in
the derived model by `U(x) ↔ ∃ B ⊆ ℝ* (HC*, ∈, A, B) ⊨ φ[x]`. Then `T` and `S` satisfy the equation
`p[T] ∩ ℝ* = {x | ∃ B ∈ L(ℝ*, Hom*) (HC*, ∈, p[S] ∩ ℝ*, B) ⊨ φ[x]}` in `V[G]`. -/
theorem projEq_of_derivedM (hl : IsLimWoodin l) (h : IsRestr G K) {φ : (LP 2).BoundedFormula Empty 1}
    {A U : DerivedM G} {Y S γ T : K.Ext} (hA : (A : G.Ext) = proj (h.emb S) (h.emb Y) ∩ Rstar G)
    (hU : ∀ x, x ∈ U ↔ x ∈ Rl (DerivedM G) ∧ ∃ B, B ⊆ Rl (DerivedM G) ∧ HCSatR ![A, B] φ ![x])
    (hTU : (U : G.Ext) = proj (h.emb T) (h.emb γ) ∩ Rstar G) :
    ProjEq φ (Rstar G) (Homstar G) (h.emb Y) (h.emb S) (h.emb γ) (h.emb T) := fun x hx => by
  let z : DerivedM G := ⟨x, (inL_left _ _).mem hx⟩
  have hz : z ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G z).2 hx
  have h1 : x ∈ proj (h.emb T) (h.emb γ) ↔ z ∈ U := by
    change _ ↔ (z : G.Ext) ∈ (U : G.Ext)
    rw [hTU, mem_inter]; exact (and_iff_left hx).symm
  rw [h1, hU, and_iff_right hz, ← hA]
  exact (relP_iff (N := InL (opair (Rstar G) (Homstar G))) (Φ := HasWitness φ) (c := ![(A : G.Ext), x]) ![A, z]
    fun i => by fin_cases i <;> rfl).symm

/-- **The witness in the derived model.** Let the trees `T` and `S` of `V[G ↾ α]` satisfy the
equation `p[T] ∩ ℝ* = {x | ∃ B ∈ L(ℝ*, Hom*) (HC*, ∈, p[S] ∩ ℝ*, B) ⊨ φ[x]}` in `V[G]`, where `S` is
`l`-absolutely complemented. Let the filter `H` be generic over `V[G ↾ α]` and belong to
`V[G ↾ β]`, and let `B ∈ Hom_{<l}` of `V[G ↾ α][H]` satisfy `(HC, ∈, p[S], B) ⊨ φ[x]` there, for a
real `x`. Then `x ∈ p[T]`.

This is the last step on p. 326: "using Lemma 7.3, we can push up the `Σ²₁` fact that `B` is
witnessing in `V[g][h]` to `L(ℝ*, Hom*)`, and we conclude that `U(x)`". The satisfaction passes to
the small extension `V[G ↾ β]` of `V[G ↾ α][H]` by the form of Theorem 3.6 with real parameters, and
from there to `(HC*, ∈, A*, B*)` by Lemma 7.3. -/
theorem IsRestr.mem_proj_of_witness (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) (h : IsRestr G K)
    (h' : IsRestr G K') (hαβ : α ⊆ β) {φ : (LP 2).BoundedFormula Empty 1} {Y S γ T : K.Ext}
    (hS : IsAbsCompl (K.chkEmb l) omega Y S) (hT : IsTreeOn T γ)
    (h0 : ProjEq φ (Rstar G) (Homstar G) (h.emb Y) (h.emb S) (h.emb γ) (h.emb T)) {ℙ : ForcingNotion K.Ext}
    (hP : SizeLt ℙ.P (K.chkEmb l)) {H : Generic ℙ} {s : K'.Ext} (hs : IsImg (h.step h' hαβ) H s) {x : H.Ext}
    (hx : x ∈ Rl H.Ext) {B : H.Ext} (hB : B ∈ HomLt (H.chkEmb (K.chkEmb l)) omega)
    (hφ : HCSatR ![proj (H.chkEmb S) (H.chkEmb Y), B] φ ![x]) : x ∈ proj (H.chkEmb T) (H.chkEmb γ) := by
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  have hlH := hlK.ext hP H
  let f : EndEmb H.Ext K'.Ext := IsImg.emb hs
  have hf : ∀ y, h'.emb (f (H.chkEmb y)) = h.emb y := fun y => by
    rw [show f (H.chkEmb y) = _ from IsImg.emb_chk hs y, h.emb_step h' hαβ]
  have hSH := hS.ext hlK hP H
  rw [H.chkEmb.map_omega] at hSH
  rw [homLt_eq_uBk hlH] at hB
  obtain ⟨YB, TB, hTB, rfl⟩ := mem_UBk.1 hB
  -- the satisfaction in `V[G ↾ β]`
  obtain ⟨𝕋, h𝕋, J, e, he⟩ := h.exists_quotient hl hβ h' hαβ hs
  have hext : ∀ {Y T : H.Ext}, IsAbsCompl (H.chkEmb (K.chkEmb l)) omega Y T →
      IsExtn (H.chkEmb (K.chkEmb l)) J (proj T Y) (proj (J.chkEmb T) (J.chkEmb Y)) := fun {Y T} hT =>
    .of_continues hlH h𝕋 (by rw [homLt_eq_uBk hlH]; exact mem_UBk.2 ⟨_, _, hT, rfl⟩)
      ⟨Y, T, hT, (projM_omega ..).symm, (projM_omega ..).symm⟩
  have h1 := (hcSatR_iff_ext hlH h𝕋 (A := ![proj (H.chkEmb S) (H.chkEmb Y), proj TB YB])
    (B := ![proj (J.chkEmb (H.chkEmb S)) (J.chkEmb (H.chkEmb Y)), proj (J.chkEmb TB) (J.chkEmb YB)])
    (Fin.forall_fin_two.2 ⟨hext hSH, hext hTB⟩) φ (x := ![x]) fun i => by fin_cases i; exact hx).1 hφ
  rw [show (fun i => J.chkEmb ((![x] : Fin 1 → H.Ext) i)) = ![J.chkEmb x] from
    funext fun i => by fin_cases i; rfl] at h1
  have htr : ∀ {Y T : H.Ext}, IsTreeOn T Y → ∀ y, equivEmb e y ∈ proj (f T) (f Y) ↔
      y ∈ proj (J.chkEmb T) (J.chkEmb Y) := fun {Y T} hT y => by
    rw [← (equivEmb e).mem_proj_iff (J.chkEmb.isTreeOn hT)]
    exact iff_of_eq (by rw [show f T = _ from (he T).symm, show f Y = _ from (he Y).symm]; rfl)
  have hTS : IsTreeOn S Y := let ⟨_, _, h2⟩ := hS; h2.left
  have hTB' : IsTreeOn TB YB := let ⟨_, _, h2⟩ := hTB; h2.left
  have h2 := (hcSatR_iff_of_emb (equivEmb e) (fun r _ => e.surjective r) (htr (H.chkEmb.isTreeOn hTS))
    (htr hTB') φ (J.chkEmb.mem_Rl_iff.2 hx)).1 h1
  rw [show equivEmb e (J.chkEmb x) = f x from he x] at h2
  -- Lemma 7.3
  have hstar : ∀ {Y T : H.Ext}, IsAbsCompl (H.chkEmb (K.chkEmb l)) omega Y T → ∃ A' : DerivedM G,
      (A' : G.Ext) = proj (h'.emb (f T)) (h'.emb (f Y)) ∩ Rstar G ∧ IsStar h' (proj (f T) (f Y)) A' :=
    fun {Y T} hT => by
      have h3 := h.isAbsCompl_quotient hl hα hβ h' hαβ hP hs hT
      have h4 : proj (h'.emb (f T)) (h'.emb (f Y)) ∩ Rstar G ∈ Homstar G :=
        (mem_Homstar hl.1.1 G).2 ⟨β, hβ, K', h', _, _, h3, rfl⟩
      exact ⟨⟨_, (inL_right _ _).mem h4⟩, rfl, _, _, h3, rfl, rfl⟩
  obtain ⟨A', hA', hAs⟩ := hstar hSH
  obtain ⟨B', hB', hBs⟩ := hstar hTB
  obtain ⟨x', hxR, hx'⟩ := exists_real_derivedM hl hβ h' (f.mem_Rl_iff.2 hx)
  have h3 := (hcSatR_isStar_pair hl hβ h' hAs hBs φ (f.mem_Rl_iff.2 hx) hx').1 h2
  have hBR : B' ⊆ Rl (DerivedM G) := fun y hy => (mem_Rl_derivedM_iff hl.1 G y).2
    (mem_inter.1 (show (y : G.Ext) ∈ _ from hB' ▸ (show (y : G.Ext) ∈ (B' : G.Ext) from hy))).2
  -- the definition of `U`
  have h4 := (h0 x' ((mem_Rl_derivedM_iff hl.1 G x').1 hxR)).2 (by
    rw [← hf, ← hf, ← hA']
    exact (relP_iff (N := InL (opair (Rstar G) (Homstar G))) (Φ := HasWitness φ)
      (c := ![(A' : G.Ext), (x' : G.Ext)]) ![A', x'] fun i => by fin_cases i <;> rfl).2 ⟨B', hBR, h3⟩)
  rwa [hx', ← hf, ← hf, h'.emb.mem_proj_iff (f.isTreeOn (H.chkEmb.isTreeOn hT)),
    f.mem_proj_iff (H.chkEmb.isTreeOn hT)] at h4

end Stages

section Final

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

/-- **The main claim in the proof of Theorem 9.3.** Let the trees `T` and `S` of `V[G ↾ α]` satisfy
the equation `p[T] ∩ ℝ* = {x | ∃ B ∈ L(ℝ*, Hom*) (HC*, ∈, p[S] ∩ ℝ*, B) ⊨ φ[x]}` in `V[G]`, where
`S` is `l`-absolutely complemented. Let `J` witness in `V[G ↾ α]` that `κ` is `δ`-strong. In a small
extension `V[G ↾ α][H]` with the properties in `StrongAt.exists_witness`, every real in `p[J(T)]` is
in `p[T]`.

Let a real of `V[G ↾ α][H]` be in `p[J(T)]` and not in `p[T]`. A condition `p` forces that there is
such a real and that `Hom_{γ₀} = Hom_{<l}`. The collapse is universal, so there is a filter `H' ∋ p`
that is generic over `V[G ↾ α]` and belongs to some `V[G ↾ β]` (`exists_generic_stage`). For the
reals of `V[G ↾ α][H']`, which are in `ℝ*`, the proof is the one of the paper: there is a witness
`B ∈ Hom_{<l}` in `V[G ↾ α][H']` (`StrongAt.exists_witness`), and by Lemma 7.3 it gives `x ∈ p[T]`
(`IsRestr.mem_proj_of_witness`). This is a contradiction. -/
theorem StrongAt.mem_proj_of_projEq (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {W : Type u}
    [L.Structure W] [IsZFC W] {i : EndEmb W K.Ext} {J : K.Ext ↪ₑ[L] W} {φ : (LP 2).BoundedFormula Empty 1}
    {κ δ Y S γ T : K.Ext} (hs : StrongAt κ δ i J) (hδ : IsWoodin δ) (hκδ : κ ∈ δ) (hδl : δ ∈ K.chkEmb l)
    (hS : IsAbsCompl (K.chkEmb l) omega Y S) (hT : IsTreeOn T γ)
    (h0 : ProjEq φ (Rstar G) (Homstar G) (h.emb Y) (h.emb S) (h.emb γ) (h.emb T)) {ℙ : ForcingNotion K.Ext}
    (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) (H : Generic ℙ) {γ₀ δ₀ δ₁ : K.Ext}
    (hγ₀ : HomK (H.chkEmb γ₀) omega = HomLt (H.chkEmb (K.chkEmb l)) omega) (hδ₀ : IsWoodin δ₀) (hγδ : γ₀ ∈ δ₀)
    (hPδ : SizeLt ℙ.P δ₀) (hδ₁ : IsWoodin δ₁) (hδδ : δ₀ ∈ δ₁) (hδδ' : δ₁ ∈ δ) {x : H.Ext}
    (hx : x ∈ proj (H.chkEmb (i (J T))) (H.chkEmb (i (J γ)))) : x ∈ proj (H.chkEmb T) (H.chkEmb γ) := by
  by_contra hx'
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  have hPl : ℙ.P ∈ Vs (K.chkEmb l) := Vs_mono hδ.1.1.1.1 hlK.1.1 (hlK.1.1.1 _ hδl) _ hP
  -- a condition forces that there is such a real
  have hU : UP.{u} fun _ (c : Fin 6 → _) => HomK (c 0) omega = HomLt (c 1) omega ∧
      ∃ x, x ∈ proj (c 2) (c 3) ∧ x ∉ proj (c 4) (c 5) := by prove_up
  obtain ⟨p, hp, h1⟩ := hU.exists_forced H
    ![chk γ₀, chk (K.chkEmb l), chk (i (J T)), chk (i (J γ)), chk T, chk γ] ⟨hγ₀, x, hx, hx'⟩
  -- a filter below this condition in some `V[G ↾ β]`
  obtain ⟨H', hp', β, hβ, hαβ, K', h', s, hs'⟩ := exists_generic_stage hl hα h hPl (H.mem_P hp)
  obtain ⟨hγ', y, hy, hy'⟩ := h1 H' hp'
  -- the argument for a real in `ℝ*`
  have hφ := h.collapseEq hl hα (let ⟨_, _, h2⟩ := hS; h2.left) hT h0
  obtain ⟨B, hB, hφ⟩ := hs.exists_witness hlK hδ hκδ hδl hS hT hφ hP hR H' hγ' hδ₀ hγδ hPδ hδ₁ hδδ hδδ' hy
  exact hy' (h.mem_proj_of_witness hl hα hβ h' hαβ hS hT h0 (hlK.sizeLt_of_mem_Vs hPl) hs'
    (mem_Rl.2 (mem_proj.1 hy).1) hB hφ)

/-- **The tree has a complement in the extension by `Col(ω, 2^(2^κ))`.** Let the trees `T` and `S`
of `V[G ↾ α]` satisfy the equation
`p[T] ∩ ℝ* = {x | ∃ B ∈ L(ℝ*, Hom*) (HC*, ∈, p[S] ∩ ℝ*, B) ⊨ φ[x]}` in `V[G]`, where `S` is
`l`-absolutely complemented, and let `κ < l` be `<l`-strong in `V[G ↾ α]`. Then `T` is
`l`-absolutely complemented in `V[G ↾ α][g]`, for every generic filter `g` on `Col(ω, 2^(2^κ))`.

For each Woodin cardinal `η < l` above `κ` choose `γ < l` such that every condition of `Col(ω, η)`
forces `Hom_γ = Hom_{<l}` over `V[G ↾ α][g]`, and Woodin cardinals `δ₀ < δ₁ < δ` above `γ` and `η`.
The `η`-absolute complement of `T` is the `δ`-absolute complement `S_η` of `J(T)` of Theorem 4.5,
where `J` witnesses that `κ` is `δ`-strong: a real `x ∉ p[S_η]` of a small extension of
`V[G ↾ α][g]` belongs to `V[G ↾ α][g][h]` for a filter `h` on `Col(ω, η)`, and there `x ∈ p[J(T)]`,
so `x ∈ p[T]` by `StrongAt.mem_proj_of_projEq`. The trees `S_η` are amalgamated
(`IsAbsCompl.of_forall_mem`).

The paper takes `g` generic for `Col(ω, |meas(κ)|)`. Theorem 4.5 is stated for `Col(ω, 2^(2^κ))`,
and this collapse is used here. -/
theorem IsRestr.isAbsCompl_of_projEq (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K)
    {φ : (LP 2).BoundedFormula Empty 1} {κ μ Y S γ T : K.Ext} (hκ : IsLtStrong (K.chkEmb l) κ)
    (hμ : IsCardOf (power (power κ)) μ) (hS : IsAbsCompl (K.chkEmb l) omega Y S) (hT : IsTreeOn T γ)
    (h0 : ProjEq φ (Rstar G) (Homstar G) (h.emb Y) (h.emb S) (h.emb γ) (h.emb T)) (g : Generic (colOm μ)) :
    IsAbsCompl (g.chkEmb (K.chkEmb l)) omega (g.chkEmb γ) (g.chkEmb T) := by
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  have hlO : IsOrd (K.chkEmb l) := hlK.1.1
  have hμl : ∀ {δ}, IsWoodin δ → κ ∈ δ → μ ∈ δ := fun hδ h => mem_of_leC_Vs hδ.1.1.1 hδ.1.Vs_leC
    (power_mem_Vs hδ.1.1.1 (power_mem_Vs hδ.1.1.1 (ord_mem_Vs hδ.1.1.1 h))) hμ.1 hμ.2.2
  refine .of_forall_mem (g.chkEmb.isLim_iff.2 hlK.1) fun η' hη' => ?_
  obtain ⟨η₀, hη₀, rfl⟩ := g.chkEmb.mem_map.1 hη'
  obtain ⟨η, hηl, h0η, hκη, hη⟩ := hlK.exists_above hη₀ hκ.1
  have hlimη : IsLim η := hη.1.1.1
  have hμη := hμl hη hκη
  have hgη : (colOm μ).P ∈ Vs η := omP_mem_Vs hlimη hη.1.2.1 hμη
  have hηg : IsWoodin (g.chkEmb η) := hη.chkEmb (sizeLt_of_mem_Vs hlimη hη.1.Vs_leC hgη) g
  suffices h1 : IsAbsCompl (g.chkEmb η) omega (g.chkEmb γ) (g.chkEmb T) from
    let ⟨_, _, h2⟩ := h1; ⟨_, _, h2.mono (g.chkEmb.subset_iff.2 (hlimη.1.1 _ h0η))⟩
  -- the ordinal `γ₀` for the filters on `Col(ω, η)`, and the forcing notion of the two steps
  have hgl : (colOm μ).P ∈ Vs (K.chkEmb l) := Vs_mono hlimη.1 hlO (hlO.1 _ hηl) _ hgη
  have hlK' : IsLimWoodin (g.chkEmb (K.chkEmb l)) := hlK.ext (hlK.sizeLt_of_mem_Vs hgl) g
  obtain ⟨γ₀, hγ₀, h2⟩ := exists_homK_eq_homLt_colOm hlK' (g.chkEmb.mem_iff.2 hηl)
  obtain ⟨γ₀, hγ₀l, rfl⟩ := g.chkEmb.mem_map.1 hγ₀
  have hHl : (colOm (g.chkEmb η)).P ∈ Vs (g.chkEmb (K.chkEmb l)) :=
    omP_mem_Vs hlK'.1 hlK'.omega_mem (g.chkEmb.mem_iff.2 hηl)
  obtain ⟨ℙ, hP, hR, hℙ⟩ := Generic.exists_iteration_small g hlK.1 hgl (hlK'.sizeLt_of_mem_Vs hHl)
  -- the Woodin cardinals `δ₀ < δ₁ < δ`
  obtain ⟨ξ₁, hξ₁, h3⟩ := mem_Vs'.1 hP
  obtain ⟨ξ₂, hξ₂, h4⟩ := mem_Vs'.1 hR
  obtain ⟨δ₂, hδ₂l, hξ₁δ, hξ₂δ, hδ₂⟩ := hlK.exists_above hξ₁ hξ₂
  obtain ⟨δ₀, hδ₀l, hγδ₀, hδ₂₀, hδ₀⟩ := hlK.exists_above hγ₀l hδ₂l
  obtain ⟨δ₁, hδ₁l, hδ₀₁, hηδ₁, hδ₁⟩ := hlK.exists_above hδ₀l hηl
  obtain ⟨δ, hδl, hδ₁δ, -, hδ⟩ := hlK.exists_above hδ₁l hδ₁l
  have hlim : IsLim δ := hδ.1.1.1
  have hPδ₀ : ℙ.P ∈ Vs δ₀ := mem_Vs'.2 ⟨ξ₁, hδ₀.1.1.1.1.trans hξ₁δ hδ₂₀, h3⟩
  have hδ₀δ : δ₀ ∈ δ := hlim.1.trans hδ₀₁ hδ₁δ
  have hP' : ℙ.P ∈ Vs δ := mem_Vs'.2 ⟨ξ₁, hlim.1.trans (hδ₀.1.1.1.1.trans hξ₁δ hδ₂₀) hδ₀δ, h3⟩
  have hR' : ℙ.R ∈ Vs δ := mem_Vs'.2 ⟨ξ₂, hlim.1.trans (hδ₀.1.1.1.1.trans hξ₂δ hδ₂₀) hδ₀δ, h4⟩
  have hηδ : η ∈ δ := hlim.1.trans hηδ₁ hδ₁δ
  have hκδ : κ ∈ δ := hlim.1.trans hκη hηδ
  -- the tree of Theorem 4.5 for an embedding that witnesses that `κ` is `δ`-strong
  obtain ⟨M, J, hJ⟩ := hκ.2.2 δ hδl
  have : IsZFC (classSub M) := isZFC_of_emb hJ.emb
  have hs := hJ.strongAt
  obtain ⟨Z, U, hU⟩ := theorem4_5 ⟨hδ.1.1.isCard, hδ.1.Vs_leC, leC_of_subset fun α hα => ord_mem_Vs hlim hα⟩
    hκδ hJ hT hμ g
  refine ⟨Z, U, by rw [← g.chkEmb.map_omega]; exact g.chkEmb.isTr hT, hU.right, fun 𝕊 ⟨ξ, hξ, h𝕊⟩ F => ?_⟩
  have hTg : IsTreeOn (g.chkEmb T) (g.chkEmb γ) := g.chkEmb.isTreeOn hT
  have hTJ : IsTreeOn (g.chkEmb (J T)) (g.chkEmb (J γ)) := hU.left
  have h5 := hU.generic 𝕊 ⟨ξ, (g.chkEmb.isLim_iff.2 hlim).1.trans hξ (g.chkEmb.mem_iff.2 hηδ), h𝕊⟩ F
  rw [F.chkEmb.map_omega, projM_omega, projM_omega] at h5
  rw [F.chkEmb.map_omega, projM_omega, projM_omega]
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h6 : x ∈ proj (F.chkEmb (g.chkEmb (J T))) (F.chkEmb (g.chkEmb (J γ))) :=
      hs.proj_subset hT (F.chkEmb.comp g.chkEmb) hx
    rwa [h5] at h6
  rw [← h5] at hx
  -- the real `x` belongs to the extension by `g` and a filter `F₁` on `Col(ω, η)`
  obtain ⟨𝕊', F', e', h7, -, h8⟩ := exists_small_copy h𝕊 F
  obtain ⟨F₁, s, hH⟩ := exists_isImg_colOm_of_isWoodin hηg
    (isTrans_mem_Vs hηg.1.1.1 h7 (ord_mem_Vs hηg.1.1.1 hξ)) F'
  obtain ⟨H, E, hE, hEs⟩ := hℙ F₁
  have h9 : ∀ x, equivEmb e' (F'.chkEmb x) = F.chkEmb x := h8
  obtain ⟨y, rfl⟩ : ∃ y, equivEmb e' y = x := e'.surjective x
  let f : EndEmb F'.Ext H.Ext := E.comp (IsImg.emb hH)
  have hf : ∀ x, f (F'.chkEmb (g.chkEmb x)) = H.chkEmb x := fun x => by
    rw [← hE]; exact congrArg E (IsImg.emb_chk hH _)
  rw [← h9, ← h9, (equivEmb e').mem_proj_iff (F'.chkEmb.isTreeOn hTJ),
    ← f.mem_proj_iff (F'.chkEmb.isTreeOn hTJ), hf, hf] at hx
  rw [← h9, ← h9, (equivEmb e').mem_proj_iff (F'.chkEmb.isTreeOn hTg),
    ← f.mem_proj_iff (F'.chkEmb.isTreeOn hTg), hf, hf]
  refine hs.mem_proj_of_projEq hl hα h hδ hκδ hδl hS hT h0 hP' hR' H ?_ hδ₀ hγδ₀
    (sizeLt_of_mem_Vs hδ₀.1.1.1 hδ₀.1.Vs_leC hPδ₀) hδ₁ hδ₀₁ hδ₁δ hx
  -- `Hom_γ₀ = Hom_{<l}` in the extension by `H`, which is the extension by `g` and `F₁`
  have hh := (UP.iff_equiv (P := fun _ (c : Fin 2 → _) => HomK (c 0) omega = HomLt (c 1) omega) (by prove_up)
    (equivOfMem (Equiv.ofBijective E ⟨E.inj, hEs⟩) fun _ _ => E.mem_iff)
      ![F₁.chkEmb (g.chkEmb γ₀), F₁.chkEmb (g.chkEmb (K.chkEmb l))]).2 (h2 F₁)
  change HomK (E (F₁.chkEmb (g.chkEmb γ₀))) omega = HomLt (E (F₁.chkEmb (g.chkEmb (K.chkEmb l)))) omega at hh
  rwa [hE, hE] at hh

/-- **The main step of Theorem 9.3 in the derived model.** Let `l` be a limit of Woodin cardinals
and of `<l`-strong cardinals, and let the trees `T` and `S` of `V[G ↾ α]` satisfy the equation
`p[T] ∩ ℝ* = {x | ∃ B ∈ L(ℝ*, Hom*) (HC*, ∈, p[S] ∩ ℝ*, B) ⊨ φ[x]}` in `V[G]`, where `S` is
`l`-absolutely complemented. Then `p[T] ∩ ℝ*` is in `Hom*`.

The model `V[G ↾ α]` is the ground model. A cardinal `κ > α` that is `<l`-strong in `V` is
`<l`-strong in `V[G ↾ α]` (`IsLtStrong.ext`). By `IsRestr.isAbsCompl_of_projEq`, which applies
Theorem 4.5 in `V[G ↾ α]`, the tree `T` is `l`-absolutely complemented in `V[G ↾ α][g]` for a filter
`g` on `Col(ω, 2^(2^κ))` in the derived model, and so in some `V[G ↾ β]`. -/
theorem mem_Homstar_of_projEq (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ)
    (hα : α ∈ l) (h : IsRestr G K) {φ : (LP 2).BoundedFormula Empty 1} {Y S γ T : K.Ext}
    (hS : IsAbsCompl (K.chkEmb l) omega Y S) (hT : IsTreeOn T γ)
    (h0 : ProjEq φ (Rstar G) (Homstar G) (h.emb Y) (h.emb S) (h.emb γ) (h.emb T)) :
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
    (h.isAbsCompl_of_projEq hl hα hκK ⟨hμ, h1, h2⟩ hS hT h0 g)
  rw [IsImg.emb_chk, IsImg.emb_chk] at h3
  exact (mem_Homstar hl.1.1 G).2 ⟨β, hβ, K', h', _, _, h3, by rw [h.emb_step h' hαβ, h.emb_step h' hαβ]⟩

end Final

end DerivedModel
