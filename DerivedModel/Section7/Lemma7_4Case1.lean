module

public import DerivedModel.Section7.Lemma7_4Claim
public import DerivedModel.Section7.Lemma7_4Compare
public import DerivedModel.Section7.Lemma7_4Production
public import DerivedModel.Section7.Lemma7_4Star
public import DerivedModel.Section7.ReflectionHomogeneity

/-!
# Lemma 7.4, Case 1

Case 1 of the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*: there are a `C ∈ Hom*`
and a set `B ∈ L(C, ℝ*)` with `(HC*, ∈, A*, B) ⊨ φ`. The canonical witness of `L(C, ℝ*)` for a real
parameter `x₀` is defined over all small extensions `N[g]` by the formula `θ`, by the claim of Case
1. By the tree production lemma, `θ` defines a set in `Hom_{<λ}`.

* `trA`, `trC`, `prX`: the set `p[T]`, the set `p[S]` and the real `x₀` for the parameter
  `a = ⟨⟨T, Y⟩, ⟨⟨S, Z⟩, x₀⟩⟩`.
* `HasCan φ R a`, `InCan φ R a u`: the canonical witness for `A ∩ R` over `(C ∩ R, R)` exists, and
  `u` belongs to it.
* `GoodC φ l a`: the trees are `l`-absolutely complemented, and the canonical witness exists over
  `ℝ*`.
* `GoodC.ext`, `GoodC.absolute`, `GoodC.tower`: the hypotheses of the tree production lemma for `θ`.
* `GoodC.exists_witness`: there is a `φ`-witness for `p[T]` in `Hom_{<l}`.
* `LCstar G C`: the model `L(C, ℝ*)`.
* `lemma7_4_case1`: Case 1 of Lemma 7.4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] (φ : (LP 2).BoundedFormula Empty 0)

/-- The set `p[T]` for the parameter `⟨⟨T, Y⟩, ⟨⟨S, Z⟩, x₀⟩⟩`. -/
noncomputable def trA (a : V) : V := projM (pfst (pfst a)) omega (psnd (pfst a))

/-- The set `p[S]` for the parameter `⟨⟨T, Y⟩, ⟨⟨S, Z⟩, x₀⟩⟩`. -/
noncomputable def trC (a : V) : V := projM (pfst (pfst (psnd a))) omega (psnd (pfst (psnd a)))

/-- The real `x₀` for the parameter `⟨⟨T, Y⟩, ⟨⟨S, Z⟩, x₀⟩⟩`. -/
noncomputable def prX (a : V) : V := psnd (psnd a)

/-- There is a canonical witness for `p[T] ∩ R` over `(p[S] ∩ R, R)`. -/
def HasCan (R a : V) : Prop := HasWit φ R (trA a ∩ R) (opair (trC a ∩ R) R) (opair (trC a ∩ R) (prX a))

/-- The real `u` belongs to the canonical witness for `p[T] ∩ R` over `(p[S] ∩ R, R)`. -/
def InCan (R a u : V) : Prop := InWit φ R (trA a ∩ R) (opair (trC a ∩ R) R) (opair (trC a ∩ R) (prX a)) u

/-- The parameter contains trees. -/
def TrP (a : V) : Prop :=
  IsTr omega (psnd (pfst a)) (pfst (pfst a)) ∧ IsTr omega (psnd (pfst (psnd a))) (pfst (pfst (psnd a)))

theorem trA_subset (a : V) : trA a ⊆ Rl V := projM_subset

theorem trC_subset (a : V) : trC a ⊆ Rl V := projM_subset

end Defs

section Uniform

variable {n : ℕ} (φ : (LP 2).BoundedFormula Empty 0) {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem ut_trA (h₁ : UT f₁) : UT fun A c => trA (f₁ A c) := by unfold trA; prove_up

theorem ut_trC (h₁ : UT f₁) : UT fun A c => trC (f₁ A c) := by unfold trC; prove_up

theorem ut_prX (h₁ : UT f₁) : UT fun A c => prX (f₁ A c) := by unfold prX; prove_up

theorem up_hasCan (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => HasCan φ (f₁ A c) (f₂ A c) := by
  have hA := ut_trA h₂; have hC := ut_trC h₂; have hX := ut_prX h₂
  exact .hasWit φ h₁ (hA.inter h₁) (.opair (hC.inter h₁) h₁) (.opair (hC.inter h₁) hX)

theorem up_inCan (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => InCan φ (f₁ A c) (f₂ A c) (f₃ A c) := by
  have hA := ut_trA h₂; have hC := ut_trC h₂; have hX := ut_prX h₂
  exact .inWit φ h₁ (hA.inter h₁) (.opair (hC.inter h₁) h₁) (.opair (hC.inter h₁) hX) h₃

end Uniform

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {φ : (LP 2).BoundedFormula Empty 0}
  {R a u : W}

theorem TrP.map (h : TrP a) (e : EndEmb W U) : TrP (e a) := by
  have h1 := e.isTr h.1
  have h2 := e.isTr h.2
  simp only [e.map_omega, e.map_pfst, e.map_psnd] at h1 h2
  exact ⟨h1, h2⟩

theorem trA_map (e : EndEmb W U) (a : W) : trA (e a) = projM (e (pfst (pfst a))) omega (e (psnd (pfst a))) := by
  simp only [trA, e.map_pfst, e.map_psnd]

theorem trC_map (e : EndEmb W U) (a : W) :
    trC (e a) = projM (e (pfst (pfst (psnd a)))) omega (e (psnd (pfst (psnd a)))) := by
  simp only [trC, e.map_pfst, e.map_psnd]

theorem map_prX (e : EndEmb W U) (a : W) : e (prX a) = prX (e a) := by
  simp only [prX, e.map_psnd]

end Absolute

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZF U] {φ : (LP 2).BoundedFormula Empty 0}
  {R a u : W}

theorem TrP.map_trA (h : TrP a) (e : EndEmb W U) (R : W) : e (trA a ∩ R) = trA (e a) ∩ e R := by
  rw [trA_map]; exact map_projM_inter e h.1 R

theorem TrP.map_trC (h : TrP a) (e : EndEmb W U) (R : W) : e (trC a ∩ R) = trC (e a) ∩ e R := by
  rw [trC_map]; exact map_projM_inter e h.2 R

theorem TrP.hasCan_iff (h : TrP a) (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    HasCan φ (e R) (e a) ↔ HasCan φ R a := by
  rw [HasCan, ← h.map_trA e, ← h.map_trC e, ← map_prX e, ← e.map_opair, ← e.map_opair]
  exact hasWit_iff e hO

theorem TrP.inCan_iff (h : TrP a) (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    InCan φ (e R) (e a) (e u) ↔ InCan φ R a u := by
  rw [InCan, ← h.map_trA e, ← h.map_trC e, ← map_prX e, ← e.map_opair, ← e.map_opair]
  exact inWit_iff e hO

end Absolute

section Collapse

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {ℙ : ForcingNotion V}
  {φ : (LP 2).BoundedFormula Empty 0}

omit [Countable V] in
/-- The canonical witness does not depend on the model over which `ℝ*` is formed. -/
theorem SymPair.hasCan_iff {U : Type u} [L.Structure U] [IsZF U] {g : Generic ℙ} {H : Generic (levyCol l)}
    {J : Generic (levyCol (g.chkEmb l))} {e₁ : EndEmb H.Ext U} {e₂ : EndEmb J.Ext U} (h : SymPair e₁ e₂)
    (hl : IsOrd l) (hO : ∀ β : U, IsOrd β → ∃ b, e₁ (H.chkEmb b) = β) {a : V} (ha : TrP a) :
    (HasCan φ (Rstar H) (H.chkEmb a) ↔ HasCan φ (Rstar J) (J.chkEmb (g.chkEmb a))) ∧
      ∀ u, InCan φ (Rstar H) (H.chkEmb a) (H.chkEmb u) ↔ InCan φ (Rstar J) (J.chkEmb (g.chkEmb a)) (J.chkEmb (g.chkEmb u)) := by
  have hO₁ : ∀ β : U, IsOrd β → ∃ β', e₁ β' = β := fun β hβ => let ⟨b, hb⟩ := hO β hβ; ⟨_, hb⟩
  have hO₂ : ∀ β : U, IsOrd β → ∃ β', e₂ β' = β := fun β hβ => let ⟨b, hb⟩ := hO β hβ; ⟨_, (h.chk b).symm.trans hb⟩
  constructor
  · rw [← (ha.map H.chkEmb).hasCan_iff e₁ hO₁, ← ((ha.map g.chkEmb).map J.chkEmb).hasCan_iff e₂ hO₂, h.rstar hl, h.chk]
  · intro u
    rw [← (ha.map H.chkEmb).inCan_iff e₁ hO₁, ← ((ha.map g.chkEmb).map J.chkEmb).inCan_iff e₂ hO₂, h.rstar hl, h.chk,
      h.chk]

omit [Countable V] in
/-- The generic ultrapower of the tower `ℚ_{<δ}` has the reals of `V[J]`. -/
theorem isCollapse_Rl {δ : V} (hδ : IsWoodin δ) {hlim : IsLim δ} {J : Generic (towerQ δ hlim)}
    {π : (J.uf (.countable hlim)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hlim) π) :
    hπ.emb (Rl (J.uf (.countable hlim)).Ult) = Rl J.Ext := by
  rw [← hπ.j_Rl hδ.hasStrongEmb]
  exact congrArg hπ.emb ((up_j_iff (P := fun _ c => Rl _ = c 0) (by prove_up) (J.uf (.countable hlim)) ![Rl V]).2 rfl)

omit [Countable V] in
/-- The sets `p[T]`, `p[S]` and the real `x₀` for the parameters `j(a)` and `a` are the same in the
generic ultrapower of the tower `ℚ_{<δ}` and in `V[J]`: "`N[G] ⊨ p[T] = p[i(T)]`". -/
theorem isCollapse_parameter {δ a : V} (hδ : IsWoodin δ) (hδl : δ ∈ l) {hlim : IsLim δ} {J : Generic (towerQ δ hlim)}
    {π : (J.uf (.countable hlim)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hlim) π)
    (hl : IsAbsCompl l omega (psnd (pfst a)) (pfst (pfst a)))
    (hr : IsAbsCompl l omega (psnd (pfst (psnd a))) (pfst (pfst (psnd a)))) (hx : prX a ∈ Rl V) :
    hπ.emb (trA ((J.uf (.countable hlim)).j a)) = trA (J.chkEmb a) ∧
      hπ.emb (trC ((J.uf (.countable hlim)).j a)) = trC (J.chkEmb a) ∧
        hπ.emb (prX ((J.uf (.countable hlim)).j a)) = prX (J.chkEmb a) := by
  let G := J.uf (.countable hlim)
  have hA : ∀ {T Y : V}, IsAbsCompl l omega Y T → hπ.emb (projM (G.j T) omega (G.j Y)) =
      projM (J.chkEmb T) omega (J.chkEmb Y) := fun {T Y} hT => by
    refine Eq.trans ?_ (Continues.eq_towJ hδ hδl hπ ⟨Y, T, hT, rfl, rfl⟩).symm
    exact congrArg hπ.emb ((up_j_iff (P := fun _ c => projM (c 0) omega (c 1) = c 2) (by prove_up) G
      ![T, Y, projM T omega Y]).2 rfl)
  have hf : ∀ x, G.j (pfst x) = pfst (G.j x) := fun x =>
    (up_j_iff (P := fun _ c => c 0 = pfst (c 1)) (by prove_up) G ![pfst x, x]).2 rfl
  have hs : ∀ x, G.j (psnd x) = psnd (G.j x) := fun x =>
    (up_j_iff (P := fun _ c => c 0 = psnd (c 1)) (by prove_up) G ![psnd x, x]).2 rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [trA_map, ← hA hl, trA, hf, hf, hs, hf]
  · rw [trC_map, ← hA hr, trC, hf, hf, hs, hs, hf, hs]
  · rw [← map_prX, ← isCollapse_j_real hπ hx, prX, prX, hs, hs]

/-- The canonical witness does not depend on the generic filter. -/
theorem hasCan_generic (hl : IsLim l) (G H : Generic (levyCol l)) (a : V) :
    HasCan φ (Rstar G) (G.chkEmb a) ↔ HasCan φ (Rstar H) (H.chkEmb a) :=
  generic_iff (Q := fun _ c => HasCan φ (c 2) (c 1)) hl G H (up_hasCan φ (.var _) (.var _)) ∅ a

/-- The parameter `a = ⟨⟨T, Y⟩, ⟨⟨S, Z⟩, x₀⟩⟩` consists of `l`-absolutely complemented trees `T` and
`S` and a real `x₀`, and `V[H]` has a canonical witness for `p[T] ∩ ℝ*` over `(p[S] ∩ ℝ*, ℝ*)` with
the parameter `x₀`. -/
structure GoodC (φ : (LP 2).BoundedFormula Empty 0) (l a : V) : Prop where
  left : IsAbsCompl l omega (psnd (pfst a)) (pfst (pfst a))
  right : IsAbsCompl l omega (psnd (pfst (psnd a))) (pfst (pfst (psnd a)))
  real : prX a ∈ Rl V
  wit : ∀ H : Generic (levyCol l), HasCan φ (Rstar H) (H.chkEmb a)

namespace GoodC

variable {a : V} (h : GoodC φ l a)

include h

omit [Countable V] in
theorem trP : TrP a := let ⟨_, _, h1⟩ := h.left; let ⟨_, _, h2⟩ := h.right; ⟨h1.left, h2.left⟩

/-- **The claim of Case 1** for the parameter `a`. -/
theorem claim (hl : IsLimWoodin l) (H : Generic (levyCol l)) : HasCan φ (Rl V) a ∧ ∀ u, u ∈ Rl V →
    (InCan φ (Rl V) a u ↔ InCan φ (Rstar H) (H.chkEmb a) (H.chkEmb u)) := by
  have h1 := h.wit H
  rw [HasCan, trA_map, trC_map, ← map_prX] at h1
  have h2 := lemma7_4_case1_claim (φ := φ) hl H h.left h.right h.real h1
  simp only [HasCan, InCan]
  rw [trA_map, trC_map, ← map_prX, inter_eq_of_subset (trA_subset a), inter_eq_of_subset (trC_subset a)]
  exact h2

/-- The properties of the parameter pass to small extensions. -/
theorem ext (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (g : Generic ℙ) : GoodC φ (g.chkEmb l) (g.chkEmb a) := by
  have h1 := h.left.ext hl hℙ g
  have h2 := h.right.ext hl hℙ g
  simp only [g.chkEmb.map_omega, g.chkEmb.map_pfst, g.chkEmb.map_psnd] at h1 h2
  refine ⟨h1, h2, ?_, fun J => ?_⟩
  · rw [← map_prX]; exact g.chkEmb.mem_Rl_iff.2 h.real
  · obtain ⟨ℍ, K, H, e, hp⟩ := exists_symPair hl hℙ g J
    refine ((hp.hasCan_iff hl.1.1 (fun β hβ => ?_) h.trP).1).1 (h.wit H)
    obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hβ
    obtain ⟨β, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hβ)
    obtain ⟨b, rfl⟩ := g.exists_eq_chk_of_isOrd (J.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hβ))
    exact ⟨b, hp.chk b⟩

/-- **Generic absoluteness of `θ`**: the first hypothesis of the tree production lemma. The derived
models of `V` and of a small extension `V[g]` are the same, and both `V` and `V[g]` define the
canonical witness there. -/
theorem absolute (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (g : Generic ℙ) {u : V} (hu : u ∈ Rl V) :
    InCan φ (Rl V) a u ↔ InCan φ (Rl g.Ext) (g.chkEmb a) (g.chkEmb u) := by
  have hlg := hl.ext hℙ g
  obtain ⟨J, -⟩ := exists_generic (levyCol (g.chkEmb l)) (empty_mem_colP (g.chkEmb l))
  obtain ⟨ℍ, K, H, e, hp⟩ := exists_symPair hl hℙ g J
  rw [(h.claim hl H).2 u hu, ((h.ext hl hℙ g).claim hlg J).2 _ (g.chkEmb.mem_Rl_iff.2 hu)]
  refine (hp.hasCan_iff hl.1.1 (fun β hβ => ?_) h.trP).2 u
  obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hβ
  obtain ⟨β, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hβ)
  obtain ⟨b, rfl⟩ := g.exists_eq_chk_of_isOrd (J.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hβ))
  exact ⟨b, hp.chk b⟩

omit [Countable V] in
/-- **Stationary tower correctness of `θ`**: the second hypothesis of the tree production lemma. The
generic ultrapower `M` of the tower `ℚ_{<δ}` has the reals and the ordinals of `V[J]`, and `j(p[T])`
is the projection of `T` in `V[J]`. -/
theorem tower {δ : V} (hδ : IsWoodin δ) (hδl : δ ∈ l) {hlim : IsLim δ} {J : Generic (towerQ δ hlim)}
    {π : (J.uf (.countable hlim)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hlim) π)
    (d : (J.uf (.countable hlim)).Ult) : InCan φ (Rl J.Ext) (J.chkEmb a) (hπ.emb d) ↔
      InCan φ (Rl _) ((J.uf (.countable hlim)).j a) d := by
  obtain ⟨h1, h2, h3⟩ := isCollapse_parameter hδ hδl hπ h.left h.right h.real
  have hR := isCollapse_Rl hδ hπ
  simp only [InCan, inter_eq_of_subset (trA_subset _), inter_eq_of_subset (trC_subset _)]
  rw [← h1, ← h2, ← h3, ← hR, ← hπ.emb.map_opair, ← hπ.emb.map_opair]
  exact inWit_iff hπ.emb hπ.exists_eq_of_isOrd

/-- **The end of Case 1.** The formula `θ` defines a `φ`-witness for `p[T]` in `Hom_{<l}`. -/
theorem exists_witness (hl : IsLimWoodin l) : ∃ B, B ∈ HomLt l omega ∧ HCSat ![trA a, B] φ ![] := by
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 2 → A) => InCan φ (Rl A) (c 1) (c 0) :=
    up_inCan φ (by prove_up) (.var _) (.var _)
  have h1 := mem_HomLt_of_correct hl χ a (fun ℙ hℙ G ℚ hℚ H x hx => by
      rw [← hχ ⟨G.Ext⟩, ← hχ ⟨H.Ext⟩]
      exact (h.ext hl hℙ G).absolute (hl.ext hℙ G) hℚ H hx) fun κ hκ => by
    obtain ⟨δ, hδl, hκδ, hδ⟩ := hl.2 κ hκ
    refine ⟨δ, hδl, hκδ, hδ, fun hlim J π hπ d _ => ?_⟩
    rw [← hχ ⟨J.Ext⟩, ← hχ ⟨_⟩]
    exact h.tower hδ hδl hπ d
  refine ⟨_, h1, ?_⟩
  obtain ⟨H, -⟩ := exists_generic (levyCol l) (empty_mem_colP l)
  obtain ⟨β, B, hB⟩ := (h.claim hl H).1
  have h2 : sep (Rl V) (fun x => χ.Realize Empty.elim ![x, a]) = B := by
    have h3 : ∀ x, χ.Realize Empty.elim ![x, a] ↔ x ∈ B := fun x => by
      rw [← hχ ⟨V⟩]; exact ⟨fun ⟨_, _, h1, h2⟩ => (h1.unique hB).2 ▸ h2, fun hx => ⟨_, _, hB, hx⟩⟩
    simp only [h3]
    exact SetModel.ext fun x => by rw [mem_sep]; exact and_iff_right_of_imp fun hx => hB.subset x hx
  have h4 := hB.witV
  rw [inter_eq_of_subset (trA_subset a)] at h4
  rw [h2]
  exact (witV_iff (trA_subset a) hB.subset).1 h4

end GoodC

end Collapse

/-! ### The models `L(C, ℝ*)` -/

section Models

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}

/-- The model `L(C, ℝ*)`. -/
noncomputable abbrev LCstar (G : Generic (levyCol l)) (C : G.Ext) : L.Substructure G.Ext := classSub (InL (opair C (Rstar G)))

omit [Countable V] in
/-- The model `L(C, ℝ*)` is contained in the derived model, for `C` in the derived model. -/
theorem inL_derivedM_of_LCstar {C x : G.Ext} (hC : InL (opair (Rstar G) (Homstar G)) C) (hx : InL (opair C (Rstar G)) x) :
    InL (opair (Rstar G) (Homstar G)) x := (InL.opair_mem hC (inL_left _ _)).trans hx

/-- The reals of `L(C, ℝ*)` are the elements of `ℝ*`. -/
theorem coe_Rl_LCstar (hl : IsLimWoodin l) {C : G.Ext} (hC : InL (opair (Rstar G) (Homstar G)) C) :
    ((Rl (LCstar G C) : LCstar G C) : G.Ext) = Rstar G := by
  let e := InL.emb (opair C (Rstar G))
  refine e.eq_of (x := Rl _) fun x => ⟨fun hx => ?_, ?_⟩
  · refine ⟨⟨x, (inL_right _ _).mem hx⟩, e.mem_Rl_iff.1 ?_, rfl⟩
    exact ((mem_Rstar hl.1.1 G).1 hx).1
  · rintro ⟨y, hy, rfl⟩
    have h1 : (y : G.Ext) ∈ Rl G.Ext := e.mem_Rl_iff.2 hy
    let z : DerivedM G := ⟨y, inL_derivedM_of_LCstar hC y.2⟩
    exact (mem_Rl_derivedM_iff hl.1 G z).1 ((InL.emb (opair (Rstar G) (Homstar G))).mem_Rl_iff.1 h1)

/-- Every set in `L(C, ℝ*)` is ordinal definable from `C` and a real in some level of the hierarchy
over `(C, ℝ*)`. -/
theorem exists_lvDef_LCstar (hl : IsLimWoodin l) {C B : G.Ext} (hC : InL (opair (Rstar G) (Homstar G)) C)
    (hCR : C ⊆ Rstar G) (hB : InL (opair C (Rstar G)) B) : ∃ x₀, x₀ ∈ Rstar G ∧ ∃ β α ξ m,
      LvDef (opair C (Rstar G)) (opair C x₀) β α ξ m B := by
  let e := InL.emb (opair C (Rstar G))
  have hR := coe_Rl_LCstar hl hC
  let c : LCstar G C := ⟨C, inL_left _ _⟩
  have hX : opair c (Rl (LCstar G C)) = InL.base (opair C (Rstar G)) := e.inj (by
    rw [e.map_opair]; exact congrArg (opair C) hR)
  have hall : ∀ z : LCstar G C, InL (opair c (Rl _)) z := fun z => hX ▸ InL.forall_base _ z
  have hc : c ⊆ Rl (LCstar G C) := e.subset_iff.1 (by change C ⊆ ((Rl (LCstar G C) : LCstar G C) : G.Ext); rwa [hR])
  obtain ⟨r, hr, hOD⟩ := isODR_of_inL hc (hall ⟨B, hB⟩)
  obtain ⟨β, α, ξ, m, h1⟩ := exists_lvDef_of_isOD hall hOD
  have hd : D1 fun (A : ZModel.{u}) (c : Fin 7 → A) => LvDef (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) :=
    .lvDef (.var _) (.var _) (.var _) (.var _) (.var _) (.var _) (.var _)
  have h2 := (hd.endEmb_iff e ![opair c (Rl _), opair c r, β, α, ξ, m, ⟨B, hB⟩]).2 h1
  have hr' : e r ∈ ((Rl (LCstar G C) : LCstar G C) : G.Ext) := e.mem_iff.2 hr
  rw [hR] at hr'
  refine ⟨e r, hr', e β, e α, e ξ, e m, ?_⟩
  change LvDef (e (opair c (Rl _))) (e (opair c r)) (e β) (e α) (e ξ) (e m) B at h2
  rwa [hX, e.map_opair] at h2

variable {K : Generic (levyCol α)} {φ : (LP 2).BoundedFormula Empty 0}

/-- **Theorem 6.1 for the models `V[G ↾ α]`.** A `φ`-witness in `Hom_{<l}` of `V[G ↾ γ]`,
`α ≤ γ < l`, for the continuation of a set of `V[G ↾ α]` gives one in `V[G ↾ α]`. -/
theorem IsRestr.exists_witness_down (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {γ : V} (hγ : γ ∈ l)
    {K' : Generic (levyCol γ)} (h' : IsRestr G K') (hαγ : α ⊆ γ) {Y T : K.Ext}
    (hT : IsAbsCompl (K.chkEmb l) omega Y T) (hB : ∃ B, B ∈ HomLt (K'.chkEmb l) (omega : K'.Ext) ∧
      HCSat ![projM (h.step h' hαγ T) omega (h.step h' hαγ Y), B] φ ![]) :
    ∃ B, B ∈ HomLt (K.chkEmb l) (omega : K.Ext) ∧ HCSat ![projM T omega Y, B] φ ![] := by
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  obtain ⟨𝕋, h𝕋, J, e, he⟩ := h.exists_small hl hγ h' hαγ
  have hA : projM T omega Y ∈ HomLt (K.chkEmb l) omega := by
    rw [homLt_eq_uBk hlK, mem_UBk]; exact ⟨Y, T, hT, rfl⟩
  refine (sigHom_iff_ext hlK hA h𝕋 J ⟨Y, T, hT, rfl, rfl⟩ φ).2 ?_
  obtain ⟨B, hB, h1⟩ := hB
  obtain ⟨B, rfl⟩ := e.surjective B
  have h2 : e (projM (J.chkEmb T) omega (J.chkEmb Y)) = projM (h.step h' hαγ T) omega (h.step h' hαγ Y) := by
    rw [← he, ← he]
    exact (UP.iff_equiv (P := fun _ c => c 0 = projM (c 1) omega (c 2)) (by prove_up) e
      ![projM (J.chkEmb T) omega (J.chkEmb Y), J.chkEmb T, J.chkEmb Y]).2 rfl
  refine ⟨B, (mem_HomLt_equiv e).1 ?_, (hcSat_equiv e).2 (h2 ▸ h1)⟩
  rwa [he, h.step_chk h' hαγ]

/-- **Lemma 7.4, Case 1.** Let `A ∈ Hom_{<l}` of `V[G ↾ α]`, `α < l`. If there are a `C ∈ Hom*` and
a set `B ⊆ ℝ*` in `L(C, ℝ*)` with `(HC*, ∈, A*, B) ⊨ φ`, then `(HC, ∈, A, B) ⊨ φ` in `V[G ↾ α]` for
some `B ∈ Hom_{<l}` of `V[G ↾ α]`.

The paper takes first the least level `γ₀` of `L(C*, ℝ*)` with any `φ`-witness, and then a real `x₀`
from which a witness is ordinal definable over this level. Here `x₀` is chosen first, for the given
witness (`exists_lvDef_LCstar`), and the level is the least one in which a witness is definable from
`C*` and `x₀`; for a real `x₀` from which a witness is definable in the level `γ₀` this is `γ₀`, so
that the argument does not change. The paper has `A*` as a third parameter, which is not needed. -/
theorem lemma7_4_case1 (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext} {A' : G.Ext}
    (hA' : IsStar h A A') {C B : G.Ext} (hC : C ∈ Homstar G) (hB : InL (opair C (Rstar G)) B) (hBR : B ⊆ Rstar G)
    (hφ : WitV φ (Rstar G) A' B) :
    ∃ B, B ∈ HomLt (K.chkEmb l) (omega : K.Ext) ∧ HCSat ![A, B] φ ![] := by
  have hlO := hl.1.1
  -- the canonical witness, with a real parameter
  have hC' : InL (opair (Rstar G) (Homstar G)) C := (inL_right _ _).mem hC
  obtain ⟨β, hβ, K₁, h₁, Z, S, hS, rfl⟩ := (mem_Homstar hlO G).1 hC
  obtain ⟨x₀, hx₀, β', α', ξ, m, h1⟩ := exists_lvDef_LCstar hl hC' (fun x hx => (mem_inter.1 hx).2) hB
  have hw : HasWit φ (Rstar G) A' (opair (proj (h₁.emb S) (h₁.emb Z) ∩ Rstar G) (Rstar G))
      (opair (proj (h₁.emb S) (h₁.emb Z) ∩ Rstar G) x₀) := exists_canWit ⟨h1, hBR, hφ⟩
  obtain ⟨Y, T, hT, rfl, rfl⟩ := hA'
  -- a model that contains the trees and the real
  obtain ⟨γ₀, hγ₀, K₀, h₀, x, hx, rfl⟩ := exists_stage hlO hx₀
  obtain ⟨γ₁, hγ₁, hαγ₁, hβγ₁, -, -⟩ := exists_later G hlO hα hβ
  obtain ⟨γ, hγ, hγγ₁, hγ₀γ, K₂, h₂⟩ := exists_later G hlO hγ₁ hγ₀
  have hαγ : α ⊆ γ := fun z hz => hγγ₁ z (hαγ₁ z hz)
  have hβγ : β ⊆ γ := fun z hz => hγγ₁ z (hβγ₁ z hz)
  have hl₂ := hl.ext (sizeLt_levyCol hl hγ) K₂
  let a : K₂.Ext := opair (opair (h.step h₂ hαγ T) (h.step h₂ hαγ Y))
    (opair (opair (h₁.step h₂ hβγ S) (h₁.step h₂ hβγ Z)) (h₀.step h₂ hγ₀γ x))
  have hT₂ := hT.step hl hα hγ h h₂ hαγ
  have hS₂ := hS.step hl hβ hγ h₁ h₂ hβγ
  have ha : TrP a := by
    obtain ⟨_, _, h3⟩ := hT₂
    obtain ⟨_, _, h4⟩ := hS₂
    simpa only [TrP, a, pfst_opair, psnd_opair] using And.intro h3.left h4.left
  have hwG : HasCan φ (Rstar G) (h₂.emb a) := by
    simp only [HasCan, trA_map, trC_map, ← map_prX]
    simp only [prX, a, pfst_opair, psnd_opair, h.emb_step, h₁.emb_step, h₀.emb_step, projM_omega]
    exact hw
  have hgood : GoodC φ (K₂.chkEmb l) a := by
    refine ⟨by simpa only [a, pfst_opair, psnd_opair] using hT₂, by simpa only [a, pfst_opair, psnd_opair] using hS₂,
      by simpa only [prX, a, psnd_opair] using (h₀.step h₂ hγ₀γ).mem_Rl_iff.2 hx, fun J' => ?_⟩
    obtain ⟨ℍ, M, J, e, hp, he⟩ := h₂.exists_symPair hl hγ
    refine (hasCan_generic hl₂.1 J J' a).1 ?_
    have hO : ∀ β : M.Ext, IsOrd β → ∃ b, M.chkEmb (G.chkEmb b) = β := fun β hβ => by
      obtain ⟨β, rfl⟩ := M.exists_eq_chk_of_isOrd hβ
      obtain ⟨b, rfl⟩ := G.exists_eq_chk_of_isOrd (M.chkEmb.isOrd_iff.1 hβ)
      exact ⟨b, rfl⟩
    have h3 := ((ha.map h₂.emb).hasCan_iff (φ := φ) (R := Rstar G) M.chkEmb
      fun β hβ => let ⟨b, hb⟩ := hO β hβ; ⟨_, hb⟩).2 hwG
    rw [← he, hp.rstar hlO] at h3
    exact ((ha.map J.chkEmb).hasCan_iff e fun β hβ => let ⟨b, hb⟩ := hO β hβ; ⟨_, (hp.chk b).symm.trans hb⟩).1 h3
  have h3 := hgood.exists_witness hl₂
  simp only [trA, a, pfst_opair, psnd_opair] at h3
  rw [← projM_omega]
  exact h.exists_witness_down hl hα hγ h₂ hαγ hT h3

end Models

end DerivedModel
