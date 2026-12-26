module

public import DerivedModel.Section7.Lemma7_4Claim3

/-!
# Lemma 7.4, Case 2: the canonical witness, and Claim 4

The definition of the minimal `φ`-witness in Case 2 of the proof of Lemma 7.4 of J. R. Steel, *The
derived model theorem*, and Claim 4 (p. 314). The parameter `a = ⟨⟨T, Y⟩, ⟨⟨S, Z⟩, x₀⟩⟩` is as in
Case 1.

* `HasDef φ R P a`, `InDef φ R P a u`: the canonical witness for `p[T] ∩ R` in `L(R, P)` with the
  parameters `p[S] ∩ R` and `x₀` exists, and `u` belongs to it. For `R = ℝ*` and `P = Hom*` this is
  the minimal witness of the derived model.
* `NoLow φ R P A`: no model `L(C, R)`, `C ∈ P`, has a `φ`-witness for `A`.
* `GoodD φ l a`: the hypotheses of Case 2 for the parameter `a`, for all filters on `Col(ω, <l)`.
* `GoodD.ext`: these hypotheses pass to small generic extensions.
* `GoodD.claim`: the model `V` defines the minimal witness of the derived model from `Hom_{<l}`, as
  in the claim of Case 1, with Claim 3 in place of `i_G(C) = C*`.
* `exists_segW_eq_of_towJ_ne`: the minimal set in the proof of Claim 4.
* `claim7_4_4`: Claim 4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The canonical witness of the derived model -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] (φ : (LP 2).BoundedFormula Empty 0)

/-- There is a canonical witness for `p[T] ∩ R` over `(R, P)`, with the parameters `p[S] ∩ R` and
`x₀`. -/
def HasDef (R P a : V) : Prop :=
  HasWit φ R (trA a ∩ R) (opair R P) (opair (opair R P) (opair (trC a ∩ R) (prX a)))

/-- The real `u` belongs to the canonical witness for `p[T] ∩ R` over `(R, P)`. -/
def InDef (R P a u : V) : Prop :=
  InWit φ R (trA a ∩ R) (opair R P) (opair (opair R P) (opair (trC a ∩ R) (prX a))) u

/-- No model `L(C, R)`, `C ∈ P`, has a `φ`-witness for `A`. -/
def NoLow (R P A : V) : Prop := ∀ C, C ∈ P → ∀ B, InL (opair C R) B → B ⊆ R → ¬ WitV φ R A B

end Defs

section Uniform

variable {n : ℕ} (φ : (LP 2).BoundedFormula Empty 0) {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem up_hasDef (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => HasDef φ (f₁ A c) (f₂ A c) (f₃ A c) := by
  have hA := ut_trA h₃; have hC := ut_trC h₃; have hX := ut_prX h₃
  exact .hasWit φ h₁ (hA.inter h₁) (.opair h₁ h₂) (.opair (.opair h₁ h₂) (.opair (hC.inter h₁) hX))

theorem up_inDef (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => InDef φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  have hA := ut_trA h₃; have hC := ut_trC h₃; have hX := ut_prX h₃
  exact .inWit φ h₁ (hA.inter h₁) (.opair h₁ h₂) (.opair (.opair h₁ h₂) (.opair (hC.inter h₁) hX)) h₄

theorem up_witV : UP fun (A : ZModel.{u}) (c : Fin 3 → A) => WitV φ (c 0) (c 1) (c 2) :=
  (D1.witV φ (n := 3) (.var 0) (.var 1) (.var 2)).pos.up

theorem up_noLow : UP fun (A : ZModel.{u}) (c : Fin 3 → A) => NoLow φ (c 0) (c 1) (c 2) := by
  have h : UP fun (A : ZModel.{u}) (c : Fin 5 → A) => WitV φ (c 0) (c 2) (c 4) :=
    (up_witV φ).subst (t := ![fun _ c => c 0, fun _ c => c 2, fun _ c => c 4]) fun i => by
      fin_cases i <;> exact .var _
  exact .all (.imp (.mem (.var _) (.var _)) (.all (.imp (by prove_up) (.imp (by prove_up) (.not h)))))

end Uniform

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {φ : (LP 2).BoundedFormula Empty 0}
  {R P A X : W}

/-- The elements of `L(X)` for a set `X` of a transitive model with all the ordinals belong to this
model. -/
theorem exists_of_inL (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) {B : U} (h : InL (e X) B) :
    ∃ B', e B' = B ∧ InL X B' := by
  obtain ⟨β, hβ, h1⟩ := h
  obtain ⟨β, rfl⟩ := hO β hβ
  rw [← e.map_Lv] at h1
  obtain ⟨B', h2, rfl⟩ := e.mem_map.1 h1
  exact ⟨B', rfl, β, e.isOrd_iff.1 hβ, h2⟩

theorem witV_emb (e : EndEmb W U) {B : W} : WitV φ (e R) (e A) (e B) ↔ WitV φ R A B :=
  (D1.witV φ (n := 3) (.var 0) (.var 1) (.var 2)).endEmb_iff e ![R, A, B]

omit [IsZF U] in
theorem subset_iff_of_emb (e : EndEmb W U) {R' : U} (hR : e (Rl W) = R') {B : W} : e B ⊆ R' ↔ B ⊆ Rl W := by
  rw [← hR, e.subset_iff]

/-- The formula `φ` in a transitive model, from the point of view of the larger model. -/
theorem hcSat_iff_of_emb (e : EndEmb W U) {R' : U} (hR : e (Rl W) = R') {B : W} (hA : A ⊆ Rl W) (hB : B ⊆ Rl W) :
    HCSat ![A, B] φ ![] ↔ WitV φ R' (e A) (e B) := by
  rw [← hR, witV_emb e]; exact (witV_iff hA hB).symm

theorem noLow_iff (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    NoLow φ (e R) (e P) (e A) ↔ NoLow φ R P A := by
  constructor
  · intro h C hC B hi hB h1
    exact h (e C) (e.mem_iff.2 hC) (e B) (by rw [← e.map_opair]; exact (e.inL_iff hO).2 hi) (e.subset_iff.2 hB)
      ((witV_emb e).2 h1)
  · intro h _ hC _ hi hB h1
    obtain ⟨C, hC', rfl⟩ := e.mem_map.1 hC
    rw [← e.map_opair] at hi
    obtain ⟨B, rfl, hi'⟩ := exists_of_inL e hO hi
    exact h C hC' B hi' (e.subset_iff.1 hB) ((witV_emb e).1 h1)

end Absolute

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZF U] {φ : (LP 2).BoundedFormula Empty 0}
  {R P a u : W}

theorem TrP.hasDef_iff (h : TrP a) (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    HasDef φ (e R) (e P) (e a) ↔ HasDef φ R P a := by
  rw [HasDef, ← h.map_trA e, ← h.map_trC e, ← map_prX e, ← e.map_opair, ← e.map_opair, ← e.map_opair]
  exact hasWit_iff e hO

theorem TrP.inDef_iff (h : TrP a) (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    InDef φ (e R) (e P) (e a) (e u) ↔ InDef φ R P a u := by
  rw [InDef, ← h.map_trA e, ← h.map_trC e, ← map_prX e, ← e.map_opair, ← e.map_opair, ← e.map_opair]
  exact inWit_iff e hO

theorem TrP.noLow_iff (h : TrP a) (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    NoLow φ (e R) (e P) (trA (e a) ∩ e R) ↔ NoLow φ R P (trA a ∩ R) := by
  rw [← h.map_trA e]
  exact DerivedModel.noLow_iff e hO

end Absolute

section SameReals

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {P ρ : W}

/-- The Wadge ranks are the same in two transitive models with the same reals. -/
theorem WFam.map (h : WFam P ρ) (e : EndEmb W U) (hR : e (Rl W) = Rl U) : WFam (e P) (e ρ) where
  sub := fun A hA => by
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    exact (subset_iff_of_emb e hR).2 (h.sub A hA')
  total := fun A hA B hB => by
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    obtain ⟨B, hB', rfl⟩ := e.mem_map.1 hB
    exact (h.total A hA' B hB').imp (e.wLe_iff hR).2 (e.wLe_iff hR).2
  down := fun A hA B hB => by
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    obtain ⟨B, rfl⟩ := exists_of_wLe_emb e hR hB
    exact e.mem_iff.2 (h.down A hA' B ((e.wLe_iff hR).1 hB))
  rk := fun A hA z => by
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    rw [← e.map_app]
    constructor
    · intro hz
      obtain ⟨z, hz', rfl⟩ := e.mem_map.1 hz
      obtain ⟨B, hB, h1, rfl⟩ := (h.rk A hA' z).1 hz'
      exact ⟨e B, e.mem_iff.2 hB, fun h2 => h1 ((e.wLe_iff hR).1 h2), e.map_app _ _⟩
    · rintro ⟨B, hB, h1, rfl⟩
      obtain ⟨B, hB', rfl⟩ := e.mem_map.1 hB
      rw [← e.map_app]
      exact e.mem_iff.2 ((h.rk A hA' _).2 ⟨B, hB', fun h2 => h1 ((e.wLe_iff hR).2 h2), rfl⟩)

end SameReals

/-! ### The hypotheses of Case 2 for a parameter -/

section Case2

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {ℙ : ForcingNotion V}
  {φ : (LP 2).BoundedFormula Empty 0} {a : V}

/-- The hypotheses of Case 2 for the parameter `a = ⟨⟨T, Y⟩, ⟨⟨S, Z⟩, x₀⟩⟩`: the trees `T` and `S`
are `l`-absolutely complemented, `x₀` is a real, the derived model has a canonical `φ`-witness for
`p[T] ∩ ℝ*` with the parameters `p[S] ∩ ℝ*` and `x₀`, and no model `L(C, ℝ*)`, `C ∈ Hom*`, has a
`φ`-witness. -/
structure GoodD (φ : (LP 2).BoundedFormula Empty 0) (l a : V) : Prop where
  left : IsAbsCompl l omega (psnd (pfst a)) (pfst (pfst a))
  right : IsAbsCompl l omega (psnd (pfst (psnd a))) (pfst (pfst (psnd a)))
  real : prX a ∈ Rl V
  wit : ∀ H : Generic (levyCol l), HasDef φ (Rstar H) (Homstar H) (H.chkEmb a)
  low : ∀ H : Generic (levyCol l), NoLow φ (Rstar H) (Homstar H) (trA (H.chkEmb a) ∩ Rstar H)

/-- The hypotheses of Case 2 do not depend on the generic filter. -/
theorem goodD_generic (hl : IsLim l) (G H : Generic (levyCol l)) (a : V) :
    (HasDef φ (Rstar G) (Homstar G) (G.chkEmb a) ↔ HasDef φ (Rstar H) (Homstar H) (H.chkEmb a)) ∧
      (NoLow φ (Rstar G) (Homstar G) (trA (G.chkEmb a) ∩ Rstar G) ↔
        NoLow φ (Rstar H) (Homstar H) (trA (H.chkEmb a) ∩ Rstar H)) := by
  refine ⟨generic_iff (Q := fun _ c => HasDef φ (c 2) (c 3) (c 1)) hl G H (up_hasDef φ (.var _) (.var _) (.var _)) ∅ a,
    generic_iff (Q := fun _ c => NoLow φ (c 2) (c 3) (trA (c 1) ∩ c 2)) hl G H ?_ ∅ a⟩
  have hA : UT.{u} fun M (c : Fin 4 → M) => trA (c 1) := ut_trA (.var _)
  exact (up_noLow φ).subst (t := ![fun _ c => c 2, fun _ c => c 3, fun _ c => trA (c 1) ∩ c 2]) fun i => by
    fin_cases i
    exacts [.var _, .var _, hA.inter (.var _)]

/-- The canonical witness and the hypotheses of Case 2 do not depend on the model over which `ℝ*` is
formed. -/
theorem SymPair.hasDef_iff (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {U : Type u} [L.Structure U] [IsZF U]
    {g : Generic ℙ} {H : Generic (levyCol l)}
    {J : Generic (levyCol (g.chkEmb l))} {e₁ : EndEmb H.Ext U} {e₂ : EndEmb J.Ext U} (h : SymPair e₁ e₂)
    (hO : ∀ β : U, IsOrd β → ∃ b, e₁ (H.chkEmb b) = β) (ha : TrP a) :
    (HasDef φ (Rstar H) (Homstar H) (H.chkEmb a) ↔ HasDef φ (Rstar J) (Homstar J) (J.chkEmb (g.chkEmb a))) ∧
      (∀ u, InDef φ (Rstar H) (Homstar H) (H.chkEmb a) (H.chkEmb u) ↔
        InDef φ (Rstar J) (Homstar J) (J.chkEmb (g.chkEmb a)) (J.chkEmb (g.chkEmb u))) ∧
      (NoLow φ (Rstar H) (Homstar H) (trA (H.chkEmb a) ∩ Rstar H) ↔
        NoLow φ (Rstar J) (Homstar J) (trA (J.chkEmb (g.chkEmb a)) ∩ Rstar J)) := by
  have hO₁ : ∀ β : U, IsOrd β → ∃ β', e₁ β' = β := fun β hβ => let ⟨b, hb⟩ := hO β hβ; ⟨_, hb⟩
  have hO₂ : ∀ β : U, IsOrd β → ∃ β', e₂ β' = β := fun β hβ => let ⟨b, hb⟩ := hO β hβ; ⟨_, (h.chk b).symm.trans hb⟩
  have h₁ := ha.map H.chkEmb
  have h₂ := (ha.map g.chkEmb).map J.chkEmb
  refine ⟨?_, fun u => ?_, ?_⟩
  · rw [← h₁.hasDef_iff e₁ hO₁, ← h₂.hasDef_iff e₂ hO₂, h.rstar hl.1.1, h.homstar hl hℙ, h.chk]
  · rw [← h₁.inDef_iff e₁ hO₁, ← h₂.inDef_iff e₂ hO₂, h.rstar hl.1.1, h.homstar hl hℙ, h.chk, h.chk]
  · rw [← h₁.noLow_iff e₁ hO₁, ← h₂.noLow_iff e₂ hO₂, h.rstar hl.1.1, h.homstar hl hℙ, h.chk]

namespace GoodD

variable (h : GoodD φ l a)

include h

omit [Countable V] in
theorem trP : TrP a := let ⟨_, _, h1⟩ := h.left; let ⟨_, _, h2⟩ := h.right; ⟨h1.left, h2.left⟩

/-- The hypotheses of Case 2 pass to small generic extensions, which have the same derived models.
-/
theorem ext (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (g : Generic ℙ) : GoodD φ (g.chkEmb l) (g.chkEmb a) := by
  have h1 := h.left.ext hl hℙ g
  have h2 := h.right.ext hl hℙ g
  simp only [g.chkEmb.map_omega, g.chkEmb.map_pfst, g.chkEmb.map_psnd] at h1 h2
  have h3 : ∀ J : Generic (levyCol (g.chkEmb l)), HasDef φ (Rstar J) (Homstar J) (J.chkEmb (g.chkEmb a)) ∧
      NoLow φ (Rstar J) (Homstar J) (trA (J.chkEmb (g.chkEmb a)) ∩ Rstar J) := fun J => by
    obtain ⟨ℍ, K, H, e, hp⟩ := exists_symPair hl hℙ g J
    have h4 := hp.hasDef_iff (φ := φ) hl hℙ (fun β hβ => ?_) h.trP
    · exact ⟨h4.1.1 (h.wit H), h4.2.2.1 (h.low H)⟩
    · obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hβ
      obtain ⟨β, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hβ)
      obtain ⟨b, rfl⟩ := g.exists_eq_chk_of_isOrd (J.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hβ))
      exact ⟨b, hp.chk b⟩
  refine ⟨h1, h2, ?_, fun J => (h3 J).1, fun J => (h3 J).2⟩
  rw [← map_prX]; exact g.chkEmb.mem_Rl_iff.2 h.real

/-- The parameter satisfies the hypothesis of Case 2 in each derived model. -/
theorem case2 (hl : IsLimWoodin l) (H : Generic (levyCol l)) : ∃ A' C' : DerivedM H,
    (A' : H.Ext) = trA (H.chkEmb a) ∩ Rstar H ∧ IsBStar H (trA a) A' ∧ Case2 φ A' ∧
      (C' : H.Ext) = trC (H.chkEmb a) ∩ Rstar H ∧ IsBStar H (trC a) C' := by
  let i : EndEmb (DerivedM H) H.Ext := InL.emb (opair (Rstar H) (Homstar H))
  have h1 : IsBStar H (trA a) (trA (H.chkEmb a) ∩ Rstar H) := ⟨_, _, h.left, rfl, by rw [trA_map]⟩
  have h2 : IsBStar H (trC a) (trC (H.chkEmb a) ∩ Rstar H) := ⟨_, _, h.right, rfl, by rw [trC_map]⟩
  let A' : DerivedM H := ⟨_, (inL_right _ _).mem (h1.mem_Homstar hl)⟩
  have hA' : A' ⊆ Rl (DerivedM H) := subset_Rl_of_mem_Homstar hl (h1.mem_Homstar hl)
  have hR : i (Rl (DerivedM H)) = Rstar H := coe_Rl_derivedM hl H
  have hw : ∀ B : DerivedM H, B ⊆ Rl (DerivedM H) →
      (HCSat ![A', B] φ ![] ↔ WitV φ (Rstar H) (trA (H.chkEmb a) ∩ Rstar H) (B : H.Ext)) := fun B hB =>
    hcSat_iff_of_emb i hR hA' hB
  have hsub : ∀ B : DerivedM H, (B : H.Ext) ⊆ Rstar H ↔ B ⊆ Rl (DerivedM H) := fun B => subset_iff_of_emb i hR
  refine ⟨A', ⟨_, (inL_right _ _).mem (h2.mem_Homstar hl)⟩, rfl, h1, ⟨?_, fun C B hC hi hB h3 => ?_⟩, rfl, h2⟩
  · obtain ⟨β, B, hB⟩ := h.wit H
    let B' : DerivedM H := ⟨B, β, hB.isOrd, hB.mem_Lv⟩
    have hB' := (hsub B').1 hB.subset
    exact ⟨B', hB', (hw B' hB').2 hB.witV⟩
  · exact h.low H C hC B ((inL_derivedM_iff hl).2 hi) ((hsub B).2 hB) ((hw B hB).1 h3)

/-- **The definition of the minimal witness.** The model `V` defines the minimal `φ`-witness of the
derived model, with `Hom_{<l}` in place of `Hom*`. This is the claim of Case 1 for the witness in
`L(ℝ*, Hom*)`. The paper: "Where we used in Case 1 that `i_G(C) = C*` for generic embeddings ..., we
use here that `i_G(Hom_{<λ}^{N[g]}) = Hom*` for such embeddings". -/
theorem claim (hl : IsLimWoodin l) (H : Generic (levyCol l)) : HasDef φ (Rl V) (HomLt l omega) a ∧ ∀ u, u ∈ Rl V →
    (InDef φ (Rl V) (HomLt l omega) a u ↔ InDef φ (Rstar H) (Homstar H) (H.chkEmb a) (H.chkEmb u)) := by
  let i : EndEmb (DerivedM H) H.Ext := InL.emb (opair (Rstar H) (Homstar H))
  obtain ⟨A', C', hAA, hA, hc, hCC, hC⟩ := h.case2 hl H
  obtain ⟨β₁, B₁, hB₁⟩ := h.wit H
  rw [← hAA, ← hCC] at hB₁
  -- an ordinal `β` with the properties of `γ₀`, above the level of the minimal witness
  obtain ⟨β', hβ'⟩ := hc.exists_isGam0 hl
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, i b₁ = β₁ := exists_ord_derivedM β₁ hB₁.isOrd
  let X : DerivedM H := opair (Rl (DerivedM H)) (homD H)
  have hR : i (Rl (DerivedM H)) = Rstar H := coe_Rl_derivedM hl H
  have hX : i X = opair (Rstar H) (Homstar H) := (i.map_opair _ _).trans (congrArg (opair · (Homstar H)) hR)
  have hbO : IsOrd b₁ := i.isOrd_iff.1 (hb₁ ▸ hB₁.isOrd)
  have hbβ : b₁ ⊆ β' ∪ b₁ := fun z hz => mem_union.2 (.inr hz)
  have hβ : IsGam0 φ A' (β' ∪ b₁) := by
    obtain ⟨B, h1, h2, h3⟩ := hβ'.wit
    obtain ⟨τ, h4, h5⟩ := hβ'.rk
    exact ⟨hβ'.isOrd.union hbO, ⟨B, Lv_mono (fun z hz => mem_union.2 (.inl hz)) _ h1, h2, h3⟩, τ, h4,
      fun A hA => mem_union.2 (.inl (h5 A hA))⟩
  obtain ⟨ℍ, K, g, G, α, β₀, F, e, hI, hβα, hβ₀', hrk'⟩ := exists_inPart hl H hβ.isOrd
  have ⟨ht, hin, hα, hω, he⟩ := hI
  -- Claim 3
  have h3 := claim7_4_3 hl hc hA hI hβ hβα hβ₀' hrk'
  have hβ₀ : H.chkEmb β₀ = i (β' ∪ b₁) := (K.chkEmb.inj hβ₀').symm
  have hrk : rk (Lv (i X) (i (β' ∪ b₁))) ∈ H.chkEmb α := by
    rw [← i.map_Lv, ← i.map_rk]; exact K.chkEmb.mem_iff.1 hrk'
  -- the parameters of the witness in the ultrapower
  have hA₁ : RepD K G (G.j (trA a)) A' := hA.repD hl ht rfl
  have hC₁ : RepD K G (G.j (trC a)) C' := hC.repD hl ht rfl
  have hjx := (realOf_j (G := G) (i := K.chkEmb.comp H.chkEmb) h.real).1
  let dR : setSub (Vs (F α)) := ⟨Rl G.Ult, hI.Rl_mem⟩
  let dA : setSub (Vs (F α)) := ⟨_, hI.mem_of_subset hA₁.1⟩
  let dC : setSub (Vs (F α)) := ⟨_, hI.mem_of_subset hC₁.1⟩
  let dx : setSub (Vs (F α)) := ⟨G.j (prX a), isTrans_Vs hI.isLim_F.1 _ hI.Rl_mem _ hjx⟩
  let dP : setSub (Vs (F α)) := ⟨G.j (HomLt l omega), hI.mem_of_family fun D hD =>
    let ⟨_, _, h4⟩ := (h3 D).1 hD; h4.1⟩
  have hR' : e dR = K.chkEmb (Rstar H) := hI.col_Rl hl rfl
  have hA' : e dA = K.chkEmb (A' : H.Ext) := hI.col_set hA₁
  have hC' : e dC = K.chkEmb (C' : H.Ext) := hI.col_set hC₁
  have hx' : e dx = K.chkEmb (H.chkEmb (prX a)) := hin.collapse_j he hα hω h.real rfl
  have hP' : e dP = K.chkEmb (Homstar H) := hI.col_family hl h3
  obtain ⟨dX, hdX, hX'⟩ := hin.collapse_opair (e := e) hα (x := dR) (y := dP)
  obtain ⟨dc, hdc, hc'⟩ := hin.collapse_opair (e := e) hα (x := dC) (y := dx)
  obtain ⟨dq, hdq, hq'⟩ := hin.collapse_opair (e := e) hα (x := dX) (y := dc)
  rw [hR', hP', ← K.chkEmb.map_opair] at hX'
  rw [hC', hx', ← K.chkEmb.map_opair] at hc'
  rw [hX', hc', ← K.chkEmb.map_opair] at hq'
  have hjR : G.j (Rl V) = Rl G.Ult := (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) G ![Rl V]).2 rfl
  have hjo : ∀ a b : V, G.j (opair a b) = opair (G.j a) (G.j b) := fun a b =>
    (up_j_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) G ![opair a b, a, b]).2 rfl
  have hXA : (dX : G.Ult) = G.j (opair (Rl V) (HomLt l omega)) := by rw [hdX, hjo, hjR]
  have hqA : (dq : G.Ult) = G.j (opair (opair (Rl V) (HomLt l omega)) (opair (trC a) (prX a))) := by
    rw [hdq, hXA, hdc, hjo (opair _ _), hjo (trC a)]
  -- the level of the witness
  obtain ⟨β₂, rfl⟩ := H.exists_eq_chk_of_isOrd hB₁.isOrd
  have hsub : H.chkEmb β₂ ⊆ i (β' ∪ b₁) := hb₁ ▸ i.subset_iff.2 hbβ
  have hβ₂O : IsOrd β₂ := H.chkEmb.isOrd_iff.1 hB₁.isOrd
  have hβ₂ : β₂ ∈ α := hβ₂O.mem_of_subset_of_mem hα.1 (H.chkEmb.subset_iff.1 (hβ₀ ▸ hsub)) hβα
  have hL : rk (Lv (e dX) (K.chkEmb.comp H.chkEmb β₂)) ∈ K.chkEmb.comp H.chkEmb α := by
    rw [hX']
    change rk (Lv (K.chkEmb _) (K.chkEmb (H.chkEmb β₂))) ∈ K.chkEmb (H.chkEmb α)
    rw [← K.chkEmb.map_Lv, ← K.chkEmb.map_rk, ← hX]
    exact K.chkEmb.mem_iff.2 ((isOrd_rk _).mem_of_subset_of_mem (H.chkEmb.isOrd_iff.2 hα.1)
      (rk_mono fun z => Lv_mono hsub z) hrk)
  have hB' : CanWit φ (e dR) (e dA) (e dX) (e dq) (K.chkEmb.comp H.chkEmb β₂) (K.chkEmb B₁) := by
    rw [hR', hA', hX', hq']
    refine (canWit_iff K.chkEmb).2 ?_
    rwa [map_prX]
  rw [HasDef]
  simp only [InDef]
  rw [inter_eq_left_of (trA_subset a), inter_eq_left_of (trC_subset a)]
  refine ⟨hin.hasWit he ht.mem_iff hα hω rfl rfl hXA hqA hβ₂ hL hB', fun u hu => ?_⟩
  refine (theta_iff_inWit φ).symm.trans ((hin.theta_iff he ht.mem_iff hα hω rfl rfl hXA hqA hβ₂ hL hB' hu).trans
    (K.chkEmb.mem_iff.trans ?_))
  rw [← hAA, ← hCC]
  exact ⟨fun h1 => ⟨_, _, hB₁, h1⟩, fun ⟨_, _, h1, h2⟩ => (h1.unique hB₁).2 ▸ h2⟩

end GoodD

/-! ### Claim 4 -/

/-- **The least set outside `Hom_{<l}` of the extension.** If `i_K(Hom_{<l})` is not
`Hom_{<l}^{V[J]}`, then `Hom_{<l}^{V[J]} = {B : B <_w C}` for a Wadge minimal
`C ∈ i_K(Hom_{<l}) \ Hom_{<l}^{V[J]}`, because `Hom_{<l}^{V[J]}` is an initial segment of
`i_K(Hom_{<l})`, by Corollary 5.6. The set `{B : B <_w C}` is computed in the ultrapower. -/
theorem exists_segW_eq_of_towJ_ne (hl : IsLimWoodin l) {δ : V} (hδ : IsWoodin δ) (hδl : δ ∈ l) {hlim : IsLim δ}
    {J : Generic (towerQ δ hlim)} {π : (J.uf (.countable hlim)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hlim) π) (hne : towJ J π (HomLt l omega) ≠ HomLt (J.chkEmb l) omega) :
    ∃ C, C ∈ (J.uf (.countable hlim)).j (HomLt l omega) ∧ hπ.emb (segW C) = HomLt (J.chkEmb l) omega := by
  let G := J.uf (.countable hlim)
  let ι : EndEmb G.Ult J.Ext := hπ.emb
  have hR : ι (Rl G.Ult) = Rl J.Ext := isCollapse_Rl hδ hπ
  have hlJ := hl.ext (sizeLt_towerQ hδ hδl hlim) J
  have h1 : HomLt (J.chkEmb l) omega ⊆ ι (G.j (HomLt l omega)) := (corollary5_6_2 hδ hπ hl hδl).1
  obtain ⟨ρ, hρ⟩ := exists_wFam_HomLt hl
  have hρ₁ : WFam (G.j (HomLt l omega)) (G.j ρ) := (up_j_iff up_wFam G ![HomLt l omega, ρ]).2 hρ
  have hρ₂ := hρ₁.map ι hR
  obtain ⟨S, hS⟩ : ∃ S : J.Ext, ∀ D, D ∈ S ↔ D ∈ ι (G.j (HomLt l omega)) ∧ D ∉ HomLt (J.chkEmb l) omega :=
    ⟨sep (ι (G.j (HomLt l omega))) fun D => D ∉ HomLt (J.chkEmb l) omega, fun D => mem_sep⟩
  obtain ⟨C, hC, hmin⟩ := hρ₂.exists_min (S := S) (fun D hD => ((hS D).1 hD).1) (by
    by_contra h0
    exact hne (SetModel.ext fun D => ⟨fun hD => by_contra fun h2 => h0 ⟨D, (hS D).2 ⟨hD, h2⟩⟩, fun hD => h1 D hD⟩))
  obtain ⟨hCP, hCQ⟩ := (hS C).1 hC
  have hseg : segW C = HomLt (J.chkEmb l) omega := SetModel.ext fun D => mem_segW.trans ⟨fun ⟨h2, h3⟩ => by_contra
    fun h4 => h3 (hmin D ((hS D).2 ⟨hρ₂.down C hCP D h2, h4⟩)), fun hD => by
      have h2 : ¬ WLe C D := fun h2 => hCQ (HomLt.of_wLe hlJ hD h2)
      exact ⟨(hρ₂.total C hCP D (h1 D hD)).resolve_left h2, h2⟩⟩
  obtain ⟨C, hC', rfl⟩ := ι.mem_map.1 hCP
  exact ⟨C, hC', (map_segW ι hR).trans hseg⟩

/-- **Claim 4** in the proof of Lemma 7.4 (p. 314): "let `δ < λ` be a successor Woodin of `N`, and
`K` be `ℚ_{<δ}`-generic over `N`; then `i_K(Hom_{<λ}^N) = Hom_{<λ}^{N[K]}`". Here
`towJ J π (Hom_{<l})` is `i_K(Hom_{<l})`, as a set of `V[J]`. The proof uses only that `δ` is a
Woodin cardinal below `l`.

If they differ, then `Hom_{<l}^{V[J]} = {B : B <_w C}` for a Wadge minimal
`C ∈ i_K(Hom_{<l}) \ Hom_{<l}^{V[J]}` (`exists_segW_eq_of_towJ_ne`). In `V[J]` there is a
`φ`-witness for `A` in `L(ℝ, Hom_{<l})` by Lemma 7.6 (`Case2.exists_witness_inL`): `Hom*` is an
initial segment of `i_G(Hom_{<l})` for the embedding `i_G` of `V[J]` in that lemma, so its
ultrapower has a witness in `L(ℝ, i_G(Hom_{<l}))`. The ultrapower of `i_K` has the reals and the
ordinals of `V[J]`, so that the witness in `V[J]` is one for `i_K(A)` in `L(ℝ, {B : B <_w C})` of
this ultrapower. As in the proof of Claim 3, this is against the hypothesis of Case 2. -/
theorem claim7_4_4 (hl : IsLimWoodin l) (h : GoodD φ l a) {δ : V} (hδ : IsWoodin δ) (hδl : δ ∈ l) {hlim : IsLim δ}
    {J : Generic (towerQ δ hlim)} {π : (J.uf (.countable hlim)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hlim) π) : towJ J π (HomLt l omega) = HomLt (J.chkEmb l) omega := by
  let G := J.uf (.countable hlim)
  let ι : EndEmb G.Ult J.Ext := hπ.emb
  have hR : ι (Rl G.Ult) = Rl J.Ext := isCollapse_Rl hδ hπ
  have hO : ∀ β : J.Ext, IsOrd β → ∃ β', ι β' = β := hπ.exists_eq_of_isOrd
  have hℙ := sizeLt_towerQ hδ hδl hlim
  have hlJ := hl.ext hℙ J
  by_contra hne
  obtain ⟨C, hC', hseg⟩ := exists_segW_eq_of_towJ_ne hl hδ hδl hπ hne
  change ι (segW C) = _ at hseg
  -- the witness in `V[J]`
  obtain ⟨H', -⟩ := exists_generic (levyCol (J.chkEmb l)) (empty_mem_colP (J.chkEmb l))
  obtain ⟨_, -, -, hA₁, hc₁, -⟩ := (h.ext hl hℙ J).case2 hlJ H'
  obtain ⟨B, hi, hBR, hφ⟩ := hc₁.exists_witness_inL hlJ hA₁
  rw [← hR, ← hseg, ← ι.map_opair] at hi
  obtain ⟨B, rfl, hi'⟩ := exists_of_inL ι hO hi
  have hBR' : B ⊆ Rl G.Ult := (subset_iff_of_emb ι hR).1 hBR
  -- it is a witness in the ultrapower
  obtain ⟨H, -⟩ := exists_generic (levyCol l) (empty_mem_colP l)
  obtain ⟨A', -, -, hA, hc, -⟩ := h.case2 hl H
  refine hc.no_witness_ult hl hA G hC' hi' hBR' ?_
  have h2 : G.j (trA a) = trA (G.j a) := by
    have hA : UT.{u} fun M (c : Fin 2 → M) => trA (c 1) := ut_trA (.var _)
    exact (up_j_iff (P := fun _ c => c 0 = trA (c 1)) (.eq (.var _) hA) G ![trA a, a]).2 rfl
  rw [← (isCollapse_parameter hδ hδl hπ h.left h.right h.real).1] at hφ
  have hAR := trA_subset (G.j a)
  rw [h2]
  exact (hcSat_iff_of_emb ι hR hAR hBR').2 ((witV_iff ((subset_iff_of_emb ι hR).2 hAR) hBR).2 hφ)

end Case2

end DerivedModel
