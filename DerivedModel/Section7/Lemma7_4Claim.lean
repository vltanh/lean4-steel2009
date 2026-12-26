module

public import DerivedModel.Section6.Correctness
public import DerivedModel.Section7.Lemma7_4Witness
public import DerivedModel.Section7.Lemma7_4Initial
public import DerivedModel.Section7.Lemma7_4Collapse
public import DerivedModel.Section7.Lemma7_6

/-!
# The claims in the proof of Lemma 7.4: the ultrapower

The proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*, compares the formula `θ` in a
model `V` with the canonical witness of the derived model. Lemma 7.6 gives an ultrapower
`i : V → Ult(V, G)` with the reals `ℝ*`, whose ordinals are well-founded up to the level `γ₀` of the
canonical witness.

* `InWit φ R A X q u`: the real `u` belongs to the canonical witness, with a set `R` in place of the
  set of reals, and `HasWit φ R A X q`: there is a canonical witness.
* `inWit_iff`, `hasWit_iff`: these relations are absolute between transitive models with the same
  ordinals.
* `HasInitial.theta_iff`: if the canonical witness of the outer model has its level in the
  well-founded part of the ultrapower, then `θ` holds in `V` exactly for the reals in this witness.
* `TowerReals.setOf_j`: the equality `i(A) = A*`.
* `lemma7_4_case1_claim`: the claim of Case 1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Membership in the canonical witness -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] (φ : (LP 2).BoundedFormula Empty 0)

/-- There is a canonical witness. -/
def HasWit (R A X q : V) : Prop := ∃ β B, CanWit φ R A X q β B

/-- The real `u` belongs to the canonical witness. -/
def InWit (R A X q u : V) : Prop := ∃ β B, CanWit φ R A X q β B ∧ u ∈ B

theorem theta_iff_inWit {A X q u : V} : Theta φ A X q u ↔ InWit φ (Rl V) A X q u := Iff.rfl

end Defs

section Uniform

variable {n : ℕ} (φ : (LP 2).BoundedFormula Empty 0) {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem _root_.SetModel.UP.canWit (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => CanWit φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) :=
  (d1_canWit φ).pos.up.subst (t := ![f₁, f₂, f₃, f₄, f₅, f₆]) fun i => by fin_cases i <;> assumption

theorem _root_.SetModel.UP.hasWit (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => HasWit φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  have h : UP fun (A : ZModel.{u}) (c : Fin 4 → A) => HasWit φ (c 0) (c 1) (c 2) (c 3) :=
    .ex (.ex (.canWit φ (.var _) (.var _) (.var _) (.var _) (.var _) (.var _)))
  exact h.subst (t := ![f₁, f₂, f₃, f₄]) fun i => by fin_cases i <;> assumption

theorem _root_.SetModel.UP.inWit (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => InWit φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  have h : UP fun (A : ZModel.{u}) (c : Fin 5 → A) => InWit φ (c 0) (c 1) (c 2) (c 3) (c 4) :=
    .ex (.ex (.and (.canWit φ (.var _) (.var _) (.var _) (.var _) (.var _) (.var _)) (.mem (.var _) (.var _))))
  exact h.subst (t := ![f₁, f₂, f₃, f₄, f₅]) fun i => by fin_cases i <;> assumption

end Uniform

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {φ : (LP 2).BoundedFormula Empty 0}
  {R A X q u : W}

/-- A canonical witness for parameters of a transitive model with the same ordinals belongs to this
model. -/
theorem CanWit.exists_emb (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) {β B : U}
    (h : CanWit φ (e R) (e A) (e X) (e q) β B) : ∃ β' B', e β' = β ∧ e B' = B ∧ CanWit φ R A X q β' B' := by
  obtain ⟨β', rfl⟩ := hO β h.isOrd
  have h1 := h.mem_Lv
  rw [← e.map_Lv] at h1
  obtain ⟨B', -, rfl⟩ := e.mem_map.1 h1
  exact ⟨β', B', rfl, rfl, (canWit_iff e).1 h⟩

theorem hasWit_iff (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    HasWit φ (e R) (e A) (e X) (e q) ↔ HasWit φ R A X q :=
  ⟨fun ⟨_, _, h⟩ => let ⟨β', B', _, _, h1⟩ := h.exists_emb e hO; ⟨β', B', h1⟩,
    fun ⟨_, _, h⟩ => ⟨_, _, (canWit_iff e).2 h⟩⟩

theorem inWit_iff (e : EndEmb W U) (hO : ∀ β : U, IsOrd β → ∃ β', e β' = β) :
    InWit φ (e R) (e A) (e X) (e q) (e u) ↔ InWit φ R A X q u := by
  constructor
  · rintro ⟨_, _, h, hu⟩
    obtain ⟨β', B', rfl, rfl, h1⟩ := h.exists_emb e hO
    exact ⟨β', B', h1, e.mem_iff.1 hu⟩
  · rintro ⟨_, _, h, hu⟩
    exact ⟨_, _, (canWit_iff e).2 h, e.mem_iff.2 hu⟩

end Absolute

/-! ### The ultrapower -/

section Ult

variable {V E : Type u} [L.Structure V] [L.Structure E] [IsZFC V] [IsZF E] {G : TowerUF V} {i : EndEmb V E}
  {Pc α : V} {g : E} {F : V → G.Ult} {φ : (LP 2).BoundedFormula Empty 0}

/-- The embedding `V → Ult(V, G)` is the identity on the reals. -/
theorem realOf_j {u : V} (hu : u ∈ Rl V) : RealOf G i (G.j u) (i u) := by
  refine ⟨(up_j_iff (P := fun _ c => c 0 ∈ Rl _) (by prove_up) G ![u]).2 hu, i.mem_Rl_iff.2 hu, fun n m _ _ => ?_⟩
  rw [← i.map_app, i.eq_iff]
  exact (up_j_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) G ![u, n, m]).symm

namespace HasInitial

variable (h : HasInitial G i α F) {e : EndEmb (setSub (Vs (F α))) E}
  (he : ∀ β, β ∈ α → ∀ d : setSub (Vs (F α)), (d : G.Ult) = F β → e d = i β)

include h he

omit he in
/-- The collapse and ordered pairs. -/
theorem collapse_opair (hα : IsLim α) {x y : setSub (Vs (F α))} :
    ∃ z : setSub (Vs (F α)), (z : G.Ult) = opair (x : G.Ult) (y : G.Ult) ∧ e z = opair (e x) (e y) := by
  have hFl := h.isLim_F hα (mem_succ.2 (.inr rfl)) hα
  let z : setSub (Vs (F α)) := ⟨opair (x : G.Ult) (y : G.Ult), opair_mem_Vs hFl x.2 y.2⟩
  exact ⟨z, rfl, (D0.span (P := fun _ c => c 0 = opair (c 1) (c 2))
    (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (setEmb (isTrans_Vs hFl.1)) e ![z, x, y]).1 rfl⟩

/-- The collapse is the identity on the reals of `V`. -/
theorem collapse_j (hα : IsLim α) (hω : omega ∈ α) {u : V} (hu : u ∈ Rl V) {d : setSub (Vs (F α))}
    (hd : (d : G.Ult) = G.j u) : e d = i u := by
  have h1 : RealOf G i (d : G.Ult) (i u) := hd ▸ realOf_j hu
  exact (h.collapse_real he hα hω h1.1).unique h1

/-- **The canonical witness in the ultrapower.** Suppose that the outer model has a canonical
witness `B` for parameters that are the images of elements `j(A), j(X), j(q)` of the well-founded
part, and that the level of `B` is in the well-founded part. Since the ultrapower computes the
levels up to the level of `B` correctly, `B` is the image of its canonical witness. -/
theorem exists_canWit_ult (hg : ∀ a, a ∈ G.J ↔ a ∈ Pc ∧ i a ∈ g) (hα : IsLim α) (hω : omega ∈ α) {A X q β : V} {B : E}
    {dR dA dX dq : setSub (Vs (F α))} (hR : (dR : G.Ult) = Rl G.Ult) (hA : (dA : G.Ult) = G.j A)
    (hX : (dX : G.Ult) = G.j X) (hq : (dq : G.Ult) = G.j q) (hβ : β ∈ α) (hL : rk (Lv (e dX) (i β)) ∈ i α)
    (hB : CanWit φ (e dR) (e dA) (e dX) (e dq) (i β) B) : ∃ B' : setSub (Vs (F α)), e B' = B ∧
      CanWit φ (Rl G.Ult) (G.j A) (G.j X) (G.j q) (F β) (B' : G.Ult) := by
  have hαα : α ∈ succ α := mem_succ.2 (.inr rfl)
  have hFl := h.isLim_F hα hαα hα
  have hVt : IsTrans (Vs (F α)) := isTrans_Vs hFl.1
  have hV : ∀ {n}, n ∈ α → F n ∈ Vs (F α) := fun hn => ord_mem_Vs hFl (h.mem_F hαα hn)
  let e₁ := setEmb hVt
  have hRV := h.Rl_mem_Vs hα hω
  have hsα : ∀ {b}, b ∈ succ β → b ∈ α := fun hb => hα.1.trans hb (hα.2.2 _ hβ)
  let o : setSub (Vs (F α)) := ⟨F omega, hV hω⟩
  let b : setSub (Vs (F α)) := ⟨F β, hV hβ⟩
  have hb : e b = i β := he β hβ b rfl
  -- the witness belongs to the well-founded part
  obtain ⟨B', rfl⟩ : ∃ B', e B' = B := by
    let Q : setSub (Vs (F α)) := ⟨_, h.lv_mem hg he hα hω hβ hL (mem_succ.2 (.inr rfl))⟩
    have h1 := hB.mem_Lv
    rw [← h.collapse_lv hg he hα hω hβ hL (mem_succ.2 (.inr rfl)) (Q := Q) rfl] at h1
    obtain ⟨B', -, h2⟩ := e.mem_map.1 h1
    exact ⟨B', h2.symm⟩
  rw [← hb] at hB
  have h1 : CanWit φ (dR : G.Ult) (dA : G.Ult) (dX : G.Ult) (dq : G.Ult) (F β) (B' : G.Ult) := by
    refine (canWit_span (e₁ := e₁) (e₂ := e) (o := o) (h.F_omega hα hω) hR (fun x hx => ?_) (fun u hu => ?_)
      fun b' hb' => ?_).2 hB
    · obtain ⟨d, hd, rfl⟩ := e.mem_map.1 hx
      have h2 : (d : G.Ult) ∈ (dR : G.Ult) := SetModel.coe_mem_coe.2 hd
      exact (h.collapse_real he hα hω (hR ▸ h2)).2.1
    · exact ⟨⟨u, isTrans_mem_Vs hFl hu hRV⟩, rfl⟩
    · obtain ⟨c, hc, h2⟩ : ∃ c, c ∈ succ β ∧ (b' : G.Ult) = F c := by
        rcases mem_succ.1 hb' with h2 | h2
        · obtain ⟨c, hc, h3⟩ := (h.mem_iff β (mem_succ.2 (.inl hβ)) _).1 h2
          exact ⟨c, mem_succ.2 (.inl hc), h3⟩
        · exact ⟨β, mem_succ.2 (.inr rfl), h2⟩
      refine ⟨⟨_, h.lv_mem hg he hα hω hβ hL hc⟩, congrArg (Lv (dX : G.Ult)) h2.symm, ?_⟩
      rw [h.collapse_lv hg he hα hω hβ hL hc rfl, he c (hsα hc) b' h2]
  rw [hR, hA, hX, hq] at h1
  exact ⟨B', rfl, h1⟩

/-- There is a canonical witness in `V`, since there is one in `Ult(V, G)` and `j` is elementary. -/
theorem hasWit (hg : ∀ a, a ∈ G.J ↔ a ∈ Pc ∧ i a ∈ g) (hα : IsLim α) (hω : omega ∈ α) {A X q β : V} {B : E}
    {dR dA dX dq : setSub (Vs (F α))} (hR : (dR : G.Ult) = Rl G.Ult) (hA : (dA : G.Ult) = G.j A)
    (hX : (dX : G.Ult) = G.j X) (hq : (dq : G.Ult) = G.j q) (hβ : β ∈ α) (hL : rk (Lv (e dX) (i β)) ∈ i α)
    (hB : CanWit φ (e dR) (e dA) (e dX) (e dq) (i β) B) : HasWit φ (Rl V) A X q := by
  obtain ⟨B', -, h1⟩ := h.exists_canWit_ult he hg hα hω hR hA hX hq hβ hL hB
  exact (up_j_iff (P := fun _ c => HasWit φ (Rl _) (c 0) (c 1) (c 2))
    (.hasWit φ (by prove_up) (.var _) (.var _) (.var _)) G ![A, X, q]).1 ⟨_, _, h1⟩

/-- **The formula `θ` in the ultrapower.** In the situation of `exists_canWit_ult`, a real `u` of
`V` belongs to `B` if and only if `θ` holds at `u` in `V`: this holds in `Ult(V, G)`, and `j` is
elementary. -/
theorem theta_iff (hg : ∀ a, a ∈ G.J ↔ a ∈ Pc ∧ i a ∈ g) (hα : IsLim α) (hω : omega ∈ α) {A X q u β : V} {B : E}
    {dR dA dX dq : setSub (Vs (F α))} (hR : (dR : G.Ult) = Rl G.Ult) (hA : (dA : G.Ult) = G.j A)
    (hX : (dX : G.Ult) = G.j X) (hq : (dq : G.Ult) = G.j q) (hβ : β ∈ α) (hL : rk (Lv (e dX) (i β)) ∈ i α)
    (hB : CanWit φ (e dR) (e dA) (e dX) (e dq) (i β) B) (hu : u ∈ Rl V) : Theta φ A X q u ↔ i u ∈ B := by
  obtain ⟨B', rfl, h1⟩ := h.exists_canWit_ult he hg hα hω hR hA hX hq hβ hL hB
  have hFl := h.isLim_F hα (mem_succ.2 (.inr rfl)) hα
  have hju := (realOf_j (G := G) (i := i) hu).1
  let d : setSub (Vs (F α)) := ⟨G.j u, isTrans_Vs hFl.1 _ (h.Rl_mem_Vs hα hω) _ hju⟩
  rw [← h.collapse_j he hα hω hu (d := d) rfl, e.mem_iff, ← SetModel.coe_mem_coe]
  exact (up_j_iff (up_theta φ) G ![A, X, q, u]).symm.trans h1.theta_iff

end HasInitial

end Ult

/-- **The equality `i(A) = A*`** (proof of Lemma 7.6(c)). Let `A = p[T]` for an `l`-absolutely
complemented tree `T` of `V`. Then `i(A) = p[T] ∩ ℝ*`. -/
theorem TowerReals.setOf_j {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] [Countable V] {G : TowerUF V}
    {l : V} {i : EndEmb V U} {g R : U} (h : TowerReals G l i g R) (hl : IsLimWoodin l) {Y T : V}
    (hT : IsAbsCompl l omega Y T) : SetOf G i (G.j (projM T omega Y)) (projM (i T) omega (i Y) ∩ R) := by
  obtain ⟨δ, hδ, -, ⟨s⟩⟩ := h.exists_stage ∅ (empty_mem_lim hl.1)
  have h1 := hT.ext hl (s.sizeLt_P hδ) s.J
  rw [s.J.chkEmb.map_omega] at h1
  have h2 := h.setOf_stage hl s hδ (D := s.uf.j (projM T omega Y)) h1
    (Continues.eq_towJ s.woodin hδ s.col ⟨Y, T, hT, rfl, rfl⟩).symm
  rwa [s.incl_j, s.E_chk, s.E_chk] at h2

/-- The tower `ℚ_{<l}` has a condition. -/
theorem exists_mem_condQ {V : Type u} [L.Structure V] [IsZFC V] {l : V} (hl : IsLim l) : ∃ b, b ∈ condQ l :=
  (towerQ l hl).isPoset.1

section Claim

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {φ : (LP 2).BoundedFormula Empty 0}

/-- **The ultrapower of Lemma 7.6 for the comparison of a witness.** For a set `x` and an ordinal
`β` of `V[H]` there are an outer model `V[H][K]` and an ultrapower of `V` with the reals `ℝ*`, whose
well-founded part contains `β` and the rank of the level `L_β(x)`. -/
theorem exists_towerReals (hl : IsLimWoodin l) (H : Generic (levyCol l)) (x : H.Ext) {β : H.Ext} (hβ : IsOrd β) :
    ∃ (ℍ : ForcingNotion H.Ext) (K : Generic ℍ) (g : K.Ext) (G : TowerUF V) (α β₀ : V) (F : V → G.Ult),
      TowerReals G l (K.chkEmb.comp H.chkEmb) g (K.chkEmb (Rstar H)) ∧ HasInitial G (K.chkEmb.comp H.chkEmb) α F ∧
        IsLim α ∧ omega ∈ α ∧ β₀ ∈ α ∧ H.chkEmb β₀ = β ∧ rk (Lv x β) ∈ H.chkEmb α := by
  obtain ⟨b, hb⟩ := exists_mem_condQ hl.1
  obtain ⟨β₀, rfl⟩ := H.exists_eq_chk_of_isOrd hβ
  obtain ⟨ρ, hρ⟩ := H.exists_eq_chk_of_isOrd (isOrd_rk (Lv x (H.chkEmb β₀)))
  have hβO := H.chkEmb.isOrd_iff.1 hβ
  have hρO : IsOrd ρ := H.chkEmb.isOrd_iff.1 (hρ ▸ isOrd_rk _)
  have hO := (hβO.union hρO).union isOrd_omega
  obtain ⟨α, hα, h1, -⟩ := exists_add_omega hO
  have h2 : ∀ {γ}, IsOrd γ → γ ⊆ (β₀ ∪ ρ) ∪ omega → γ ∈ α := fun hγ h2 =>
    ((hγ.subset_iff hO).1 h2).elim (fun h3 => hα.1.trans h3 h1) fun h3 => h3 ▸ h1
  obtain ⟨ℍ, K, g, G, k1, k2, k3, ⟨F, k4⟩, k5, k6, -⟩ := lemma7_6 hl H hα.1 hb
  refine ⟨ℍ, K, g, G, α, β₀, F, ⟨k1, fun β hβ => ?_, k5, fun x hx => (k6 x hx).trans K.chkEmb.mem_map.symm⟩, k4, hα,
    h2 isOrd_omega fun z hz => mem_union.2 (.inr hz),
    h2 hβO fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz))), rfl,
    hρ ▸ H.chkEmb.mem_iff.2 (h2 hρO fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))))⟩
  obtain ⟨δ, hβδ, hδ⟩ := exists_goodWd hl (mem_condQ.1 hb).1 hβ
  obtain ⟨J, hJ⟩ := k3 δ hδ.isLim hδ.1 hδ.2.1 hδ.2.2
  exact ⟨δ, hδ.1, hβδ, exists_towerStage hδ.isWoodin hδ.isLim hJ⟩

/-- **The claim of Case 1 of Lemma 7.4.** Let `A = p[T]` and `C = p[S]` for `l`-absolutely
complemented trees, and let `x₀` be a real. Suppose that `V[H]` has a canonical witness `B` for `A*`
in the hierarchy over `(C*, ℝ*)`, with the parameters `C*` and `x₀`. Then `V` has a canonical
witness for `A` with the parameters `C` and `x₀`, and for all reals `u` of `V`, the formula `θ`
holds in `V` for `(x₀, A, C)` and `u` if and only if `u ∈ B`.

The paper states the claim for the models `N[g]`, `g ∈ HC*`; here `V` is this model. The derived
models of `N` and `N[g]` are compared in `lemma7_4_case1_claim_collapse`. -/
theorem lemma7_4_case1_claim (hl : IsLimWoodin l) (H : Generic (levyCol l)) {T Y S Z x₀ : V}
    (hT : IsAbsCompl l omega Y T) (hS : IsAbsCompl l omega Z S) (hx : x₀ ∈ Rl V)
    (hw : HasWit φ (Rstar H) (projM (H.chkEmb T) omega (H.chkEmb Y) ∩ Rstar H)
      (opair (projM (H.chkEmb S) omega (H.chkEmb Z) ∩ Rstar H) (Rstar H))
      (opair (projM (H.chkEmb S) omega (H.chkEmb Z) ∩ Rstar H) (H.chkEmb x₀))) :
    HasWit φ (Rl V) (projM T omega Y) (opair (projM S omega Z) (Rl V)) (opair (projM S omega Z) x₀) ∧ ∀ u, u ∈ Rl V →
      (Theta φ (projM T omega Y) (opair (projM S omega Z) (Rl V)) (opair (projM S omega Z) x₀) u ↔
        InWit φ (Rstar H) (projM (H.chkEmb T) omega (H.chkEmb Y) ∩ Rstar H)
        (opair (projM (H.chkEmb S) omega (H.chkEmb Z) ∩ Rstar H) (Rstar H))
        (opair (projM (H.chkEmb S) omega (H.chkEmb Z) ∩ Rstar H) (H.chkEmb x₀)) (H.chkEmb u)) := by
  obtain ⟨β, B, hB⟩ := hw
  obtain ⟨ℍ, K, g, G, α, β₀, F, ht, h, hα, hω, hβ₀, rfl, hρ⟩ := exists_towerReals hl H
    (opair (projM (H.chkEmb S) omega (H.chkEmb Z) ∩ Rstar H) (Rstar H)) hB.isOrd
  obtain ⟨e, he⟩ := h.exists_emb ht.mem_iff hα
  have hFl := h.isLim_F hα (mem_succ.2 (.inr rfl)) hα
  have hRV := h.Rl_mem_Vs hα hω
  -- the reals, and the sets of reals of `V` with absolutely complemented trees
  have hproj : ∀ {T Y : V}, IsAbsCompl l omega Y T → ∃ d : setSub (Vs (F α)), (d : G.Ult) = G.j (projM T omega Y) ∧
      e d = K.chkEmb (projM (H.chkEmb T) omega (H.chkEmb Y) ∩ Rstar H) := fun {T Y} hT => by
    have h1 := ht.setOf_j hl hT
    refine ⟨⟨_, isTrans_mem_Vs hFl h1.1 hRV⟩, rfl, (h.collapse_set he hα hω h1).trans ?_⟩
    have h2 : IsTr omega (H.chkEmb Y) (H.chkEmb T) := by
      obtain ⟨_, _, h3⟩ := hT
      have h4 := H.chkEmb.isTr h3.left
      rwa [H.chkEmb.map_omega] at h4
    exact (map_projM_inter K.chkEmb h2 _).symm
  obtain ⟨dA, hA, hA'⟩ := hproj hT
  obtain ⟨dC, hC, hC'⟩ := hproj hS
  let dR : setSub (Vs (F α)) := ⟨Rl G.Ult, hRV⟩
  have hR' : e dR = K.chkEmb (Rstar H) := h.collapse_set he hα hω ⟨fun _ h => h, fun x hx => by
    obtain ⟨y, hy, rfl⟩ := K.chkEmb.mem_map.1 hx
    exact (ht.realOf_iff _ (K.chkEmb.mem_Rl_iff.2 ((mem_Rstar hl.1.1 H).1 hy).1)).2 hx,
    fun d x hx => ⟨fun _ => (ht.realOf_iff x hx.2.1).1 ⟨d, hx⟩, fun _ => hx.1⟩⟩
  have hjx := (realOf_j (G := G) (i := K.chkEmb.comp H.chkEmb) hx).1
  let dx : setSub (Vs (F α)) := ⟨G.j x₀, isTrans_Vs hFl.1 _ hRV _ hjx⟩
  have hx' : e dx = K.chkEmb (H.chkEmb x₀) := h.collapse_j he hα hω hx rfl
  obtain ⟨dX, hX, hX'⟩ := h.collapse_opair (e := e) hα (x := dC) (y := dR)
  obtain ⟨dq, hq, hq'⟩ := h.collapse_opair (e := e) hα (x := dC) (y := dx)
  rw [hC', hR', ← K.chkEmb.map_opair] at hX'
  rw [hC', hx', ← K.chkEmb.map_opair] at hq'
  have hjR : G.j (Rl V) = Rl G.Ult := (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) G ![Rl V]).2 rfl
  have hjo : ∀ a b : V, G.j (opair a b) = opair (G.j a) (G.j b) := fun a b =>
    (up_j_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) G ![opair a b, a, b]).2 rfl
  have hXA := hX.trans (show opair (dC : G.Ult) (dR : G.Ult) = G.j (opair (projM S omega Z) (Rl V)) by rw [hC, hjo, hjR])
  have hqA := hq.trans (show opair (dC : G.Ult) (dx : G.Ult) = G.j (opair (projM S omega Z) x₀) by rw [hC, hjo])
  have hL : rk (Lv (e dX) (K.chkEmb.comp H.chkEmb β₀)) ∈ K.chkEmb.comp H.chkEmb α := by
    rw [hX']
    change rk (Lv (K.chkEmb _) (K.chkEmb (H.chkEmb β₀))) ∈ K.chkEmb (H.chkEmb α)
    rw [← K.chkEmb.map_Lv, ← K.chkEmb.map_rk]
    exact K.chkEmb.mem_iff.2 hρ
  have hB' : CanWit φ (e dR) (e dA) (e dX) (e dq) (K.chkEmb.comp H.chkEmb β₀) (K.chkEmb B) := by
    rw [hR', hA', hX', hq']
    exact (canWit_iff K.chkEmb).2 hB
  refine ⟨h.hasWit he ht.mem_iff hα hω rfl hA hXA hqA hβ₀ hL hB', fun u hu =>
    (h.theta_iff he ht.mem_iff hα hω rfl hA hXA hqA hβ₀ hL hB' hu).trans (K.chkEmb.mem_iff.trans ?_)⟩
  exact ⟨fun h1 => ⟨_, _, hB, h1⟩, fun ⟨_, _, h1, h2⟩ => (h1.unique hB).2 ▸ h2⟩

end Claim

end DerivedModel
