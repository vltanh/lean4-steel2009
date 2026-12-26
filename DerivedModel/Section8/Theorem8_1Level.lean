module

public import DerivedModel.Section8.Theorem8_1Hull

/-!
# The class of a counterexample over a symmetric extension

A counterexample to reflection is described by the class `L(⟨p, R⟩)`, where `p` is the tuple of a good tree,
its cone ultrapower and a real, and `R` is a set of reals. The statement that `R` is the set of the reals of
this class and that the class satisfies `Ctx` is given by one formula, so it can be forced.

* `SymCt e ψ κ T κ' S x₀ R`: the class `L(⟨p, R⟩)` satisfies `Ctx`, and its reals are the elements of `R`.
* `relP_inL_iff`, `symCt_iff_of_emb`: properties of the class `L(X)` are absolute between transitive models with
  the same ordinals.
* `SymCt.exists_model`: the class as a model.
* `SymFc e ψ q κ T κ' S x₀ l`: the condition `q` of `Col(ω, <l)` forces `SymCt` for the reals of the symmetric
  extension.
* `not_symFc_of_hullPair`: no condition in a hull `X` forces this over the collapse of `X`.
* `exists_symCt_of_realLevels`: the property moves to a symmetric extension of a smaller model.

The arguments are those of `SetModel/Reflection/SymmetricLevel.lean` and `SetModel/Reflection/HullLevel.lean`,
with the class in place of a level that satisfies ZF.

## References

* J. R. Steel, *The derived model theorem*, Sections 6 and 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Absoluteness of properties of `L(X)` -/

section Abs

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
  (hO : ∀ α : U, IsOrd α → ∃ β, e β = α)

/-- The class `L(X)` is the same in transitive models with the same ordinals. -/
noncomputable def inLEquiv (X : W) : classSub (InL X) ≃[L] classSub (InL (e X)) :=
  equivOfMem (Equiv.ofBijective (fun x => ⟨e x, (e.inL_iff hO).2 x.property⟩)
    ⟨fun x y h => Subtype.ext (e.inj (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := e.exists_of_inL hO y.property
      exact ⟨⟨x, (e.inL_iff hO).1 (hx ▸ y.property)⟩, Subtype.ext hx.symm⟩⟩) fun x y => by
    rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]; exact e.mem_iff

theorem coe_inLEquiv (X : W) (x : classSub (InL X)) : (inLEquiv e hO X x : U) = e x := rfl

include hO

/-- A property that is given by one formula holds in `L(X)` of `W` if and only if it holds in `L(X)` of `U`. -/
theorem relP_inL_iff {k : ℕ} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hΦ : UP Φ) (X : W) (c : Fin k → W) :
    relP (InL (e X)) Φ (fun i => e (c i)) ↔ relP (InL X) Φ c := by
  have h1 : ∀ h : ∀ i, InL X (c i), (Φ ⟨classSub (InL (e X))⟩ (fun i => ⟨e (c i), (e.inL_iff hO).2 (h i)⟩) ↔
      Φ ⟨classSub (InL X)⟩ fun i => ⟨c i, h i⟩) := fun h =>
    UP.map_iff hΦ (inLEquiv e hO X).toElementaryEmbedding fun i => ⟨c i, h i⟩
  exact ⟨fun ⟨h, h2⟩ => ⟨fun i => (e.inL_iff hO).1 (h i), (h1 _).1 h2⟩,
    fun ⟨h, h2⟩ => ⟨fun i => (e.inL_iff hO).2 (h i), (h1 h).2 h2⟩⟩

end Abs

/-! ### The class of a counterexample -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set from which the class is constructed: the pair of the tuple of `κ`, `T`, `κ'`, `S`, `x₀` and the set
`R`. -/
noncomputable def ctxX (κ T κ' S x₀ R : V) : V :=
  opair (opair (opair κ T) (opair (opair κ' S) x₀)) R

/-- The class `L(⟨p, R⟩)` satisfies `Ctx`, and its reals are the elements of `R`. -/
def SymCt (e : Fin 5 → ℕ) (ψ : RF 0) (κ T κ' S x₀ R : V) : Prop :=
  R ⊆ Rl V ∧ (∀ y, InL (ctxX κ T κ' S x₀ R) y → y ∈ Rl V → y ∈ R) ∧
    relP (InL (ctxX κ T κ' S x₀ R)) (fun _ (c : Fin 5 → _) => Ctx e ψ (c 0) (c 1) (c 2) (c 3) (c 4))
      ![κ, T, κ', S, x₀]

/-- The class as a transitive model of `Ctx`. -/
theorem SymCt.exists_model {e : Fin 5 → ℕ} {ψ : RF 0} {κ T κ' S x₀ R : V} (h : SymCt e ψ κ T κ' S x₀ R) :
    ∃ (Q : Type u) (_ : L.Structure Q) (_ : IsZF Q) (q : EndEmb Q V) (κ₁ T₁ κ₁' S₁ x₁ : Q),
    Ctx e ψ κ₁ T₁ κ₁' S₁ x₁ ∧ q κ₁ = κ ∧ q T₁ = T ∧ q κ₁' = κ' ∧ q S₁ = S ∧ q x₁ = x₀ ∧
    ∀ y, y ∈ Rl V → ((∃ r, y = q r) ↔ y ∈ R) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨classSub (InL (ctxX κ T κ' S x₀ R)), inferInstance, inferInstance, InL.emb _, ⟨κ, h3 0⟩, ⟨T, h3 1⟩,
    ⟨κ', h3 2⟩, ⟨S, h3 3⟩, ⟨x₀, h3 4⟩, h4, rfl, rfl, rfl, rfl, rfl, fun y hy =>
      ⟨fun ⟨r, hr⟩ => h2 y (hr ▸ r.property) hy, fun h => ⟨⟨y, (inL_right _ R).mem h⟩, rfl⟩⟩⟩

end Defs

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UT.ctxX {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => ctxX (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.ctxX; prove_up

@[defnu] protected theorem UP.symCt {e : Fin 5 → ℕ} {ψ : RF 0} {f₁ f₂ f₃ f₄ f₅ f₆ :
    ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅)
    (h₆ : UT f₆) : UP fun A c => SymCt e ψ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  refine .and (by prove_up) (.and (by unfold InL; prove_up) ?_)
  refine UP.relP_InL (UP.ctx e ψ) (UT.ctxX h₁ h₂ h₃ h₄ h₅ h₆) fun i => ?_
  fin_cases i <;> assumption

end Uniform

section Abs

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (g : EndEmb W U)

theorem map_ctxX (κ T κ' S x₀ R : W) :
    g (ctxX κ T κ' S x₀ R) = ctxX (g κ) (g T) (g κ') (g S) (g x₀) (g R) := by simp [ctxX]

/-- `SymCt` is absolute between transitive models with the same ordinals. -/
theorem symCt_iff_of_emb (hO : ∀ α : U, IsOrd α → ∃ β, g β = α) {e : Fin 5 → ℕ} {ψ : RF 0}
    {κ T κ' S x₀ R : W} : SymCt e ψ (g κ) (g T) (g κ') (g S) (g x₀) (g R) ↔ SymCt e ψ κ T κ' S x₀ R := by
  unfold SymCt
  simp only [← map_ctxX]
  refine and_congr ⟨fun h y hy => g.mem_Rl_iff.1 (h _ (g.mem_iff.2 hy)), fun h y hy => ?_⟩
    (and_congr ⟨fun h y hy hy' => g.mem_iff.1 (h _ ((g.inL_iff hO).2 hy) (g.mem_Rl_iff.2 hy')),
      fun h y hy hy' => ?_⟩ ?_)
  · obtain ⟨y, hy, rfl⟩ := g.mem_map.1 hy; exact g.mem_Rl_iff.2 (h y (g.mem_iff.1 hy))
  · obtain ⟨y, rfl⟩ := g.exists_of_inL hO hy
    exact g.mem_iff.2 (h y ((g.inL_iff hO).1 hy) (g.mem_Rl_iff.1 hy'))
  · rw [← relP_inL_iff g hO (UP.ctx e ψ)]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl

end Abs

/-! ### The forcing statement -/

/-- One formula defines `SymCt` for the reals of the symmetric extension. -/
theorem UP.symCt_symR (e : Fin 5 → ℕ) (ψ : RF 0) : UP.{u} fun _ (c : Fin 8 → _) =>
    SymCt e ψ (c 0) (c 1) (c 2) (c 3) (c 4) (symR (c 5) (c 6) (c 7)) := by prove_up

/-- A formula for `SymCt` and the reals of the symmetric extension. -/
noncomputable def sctF (e : Fin 5 → ℕ) (ψ : RF 0) : L.BoundedFormula Empty 8 := (UP.symCt_symR.{u} e ψ).choose

/-- The names of the parameters in `sctF`. -/
noncomputable def sctV {V : Type u} [L.Structure V] [IsZF V] (κ T κ' S x₀ l : V) : Fin 8 → V :=
  ![chk κ, chk T, chk κ', chk S, chk x₀, chk l, chk (symD l), genN (colP l)]

/-- The condition `q` of `Col(ω, <l)` forces that the class over the trees and the reals of the symmetric
extension satisfies `Ctx`. -/
def SymFc {V : Type u} [L.Structure V] [IsZF V] (e : Fin 5 → ℕ) (ψ : RF 0) (q κ T κ' S x₀ l : V) : Prop :=
  Forces (colP l) (colR l) (sctF.{u} e ψ) q (sctV κ T κ' S x₀ l)

theorem UP.symFc (e : Fin 5 → ℕ) (ψ : RF 0) :
    UP.{u} fun _ (c : Fin 7 → _) => SymFc e ψ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  refine (UP.forces (sctF.{u} e ψ) (m := 7) (f := fun _ c => colP (c 6)) (g := fun _ c => colR (c 6))
    (h := fun _ c => c 0) (v := ![fun _ c => chk (c 1), fun _ c => chk (c 2), fun _ c => chk (c 3),
      fun _ c => chk (c 4), fun _ c => chk (c 5), fun _ c => chk (c 6), fun _ c => chk (symD (c 6)),
      fun _ c => genN (colP (c 6))]) (by prove_up) (by prove_up)
      (by prove_up) fun i => ?_).congr fun A c =>
        iff_of_eq (congrArg (Forces (colP (c 6)) (colR (c 6)) (sctF.{u} e ψ) (c 0)) ?_)
  · fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]; prove_up)
  · ext i; fin_cases i <;> rfl

section SymFc

variable {V : Type u} [L.Structure V] [IsZF V] {e : Fin 5 → ℕ} {ψ : RF 0} {q κ T κ' S x₀ l : V}

theorem realize_sctF (H : Generic (levyCol l)) :
    (sctF.{u} e ψ).Realize Empty.elim (fun i => H.val (sctV κ T κ' S x₀ l i)) ↔
    SymCt e ψ (H.chkEmb κ) (H.chkEmb T) (H.chkEmb κ') (H.chkEmb S) (H.chkEmb x₀)
    (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) :=
  ((UP.symCt_symR.{u} e ψ).choose_spec ⟨H.Ext⟩ _).symm

/-- A condition as in `SymFc` belongs to the generic filter if `SymCt` holds in the extension. -/
theorem exists_symFc (H : Generic (levyCol l)) (h : SymCt e ψ (H.chkEmb κ) (H.chkEmb T) (H.chkEmb κ')
    (H.chkEmb S) (H.chkEmb x₀) (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen)) :
    ∃ q, q ∈ H ∧ SymFc e ψ q κ T κ' S x₀ l :=
  let ⟨q, h0, h1⟩ := (H.realize_iff _ _).1 ((realize_sctF H).2 h); ⟨q, h0, h1⟩

theorem SymFc.symCt (h : SymFc e ψ q κ T κ' S x₀ l) (H : Generic (levyCol l)) (hq : q ∈ H) :
    SymCt e ψ (H.chkEmb κ) (H.chkEmb T) (H.chkEmb κ') (H.chkEmb S) (H.chkEmb x₀)
    (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) :=
  (realize_sctF H).1 ((H.realize_iff _ _).2 ⟨q, hq, h⟩)

end SymFc

/-! ### The class over a hull pair -/

/-- **No condition forces a counterexample over the collapse of the first hull.** -/
theorem not_symFc_of_hullPair {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] [Countable A]
    [Countable N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l)
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l)
    {e : Fin 5 → ℕ} {ψ : RF 0} {q κ T κ' S x₀ ρ : P.X} (hX : HullHyp e P.lX κ T κ' S x₀ ρ)
    (hx₀ : ParHyp P.lX κ T x₀) (htr : P.tr (Vs (succ (ρ : A))) ∈ missP (T : A) κ ρ) : ¬ SymFc e ψ q κ T κ' S x₀ P.lX := by
  intro h
  obtain ⟨H, E, hq, hE, h1⟩ := P.exists_filter hinc hs h.mem
  obtain ⟨Q, _, _, f, κ₁, T₁, κ₁', S₁, x₁, h3, h4, h5, h6, h7, h8, h9⟩ := (h.symCt H hq).exists_model
  refine not_ctx_of_hullPair P hinc hX hx₀ htr (E.comp f) (κ₁ := κ₁) (T₁ := T₁) (κ₁' := κ₁') (S₁ := S₁)
    (x₁ := x₁) ?_ ?_ ?_ ?_ ?_ (fun y hy => ?_) (fun α hα => ?_) h3
  · rw [EndEmb.comp_apply, h4, hE]
  · rw [EndEmb.comp_apply, h5, hE]
  · rw [EndEmb.comp_apply, h6, hE]
  · rw [EndEmb.comp_apply, h7, hE]
  · rw [EndEmb.comp_apply, h8, hE]
  · rw [← h1 y hy, E.mem_map]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨f r, (h9 _ (E.mem_Rl_iff.1 hy)).1 ⟨r, rfl⟩, rfl⟩
    · rintro ⟨y, hy', rfl⟩
      obtain ⟨r, rfl⟩ := (h9 _ (E.mem_Rl_iff.1 hy)).2 hy'
      exact ⟨r, rfl⟩
  · obtain ⟨α', hα'⟩ := H.exists_eq_chk_of_isOrd (f.isOrd_iff.2 hα)
    obtain ⟨β, -, h12⟩ := P.exists_ord_eq (α := α') (H.chkEmb.isOrd_iff.1 (hα' ▸ f.isOrd_iff.2 hα))
    exact ⟨β, by rw [← h12, ← hE, EndEmb.comp_apply, hα']⟩

/-! ### The symmetric extension of a smaller model -/

/-- **A symmetric extension with a given class.** Let the reals and the levels below `l` of a model `W` be given
by a submodel `A` of an extension of `W`, such that `A` has all ordinals. If `SymCt` holds in `W` for the reals and
the trees, then it holds in the extension of `A` by some generic filter on `Col(ω, <l)`, for the reals of the
symmetric extension. -/
theorem exists_symCt_of_realLevels {A W U : Type u} [L.Structure A] [L.Structure W] [L.Structure U] [IsZFC A]
    [IsZF W] [IsZF U] [Countable A] [Countable U] {f : EndEmb A U} {i : EndEmb W U} {l₀ : A}
    (hrl : RealLevels f i l₀) (hOf : ∀ α : U, IsOrd α → ∃ β, f β = α) (hOi : ∀ α : U, IsOrd α → ∃ β, i β = α)
    {l : W} (hl : i l = f l₀) {e : Fin 5 → ℕ} {ψ : RF 0} {κ T κ' S x₀ : W}
    (h : SymCt e ψ κ T κ' S x₀ (Rl W)) {κ₀ T₀ κ₀' S₀ y₀ : A} (h1 : f κ₀ = i κ) (h2 : f T₀ = i T)
    (h3 : f κ₀' = i κ') (h4 : f S₀ = i S) (h5 : f y₀ = i x₀) : ∃ H : Generic (levyCol l₀),
    SymCt e ψ (H.chkEmb κ₀) (H.chkEmb T₀) (H.chkEmb κ₀') (H.chkEmb S₀) (H.chkEmb y₀)
    (symR (H.chkEmb l₀) (H.chkEmb (symD l₀)) H.gen) := by
  obtain ⟨ℍ, K, H, g, -, h7, h8⟩ := hrl.exists_symmetric hl (empty_mem_colP l₀)
  have hOg : ∀ α : K.Ext, IsOrd α → ∃ β, g β = α := fun α hα => by
    obtain ⟨α', rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨β, rfl⟩ := hOf α' (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨H.chkEmb β, h7 β⟩
  have hOK : ∀ α : K.Ext, IsOrd α → ∃ β, K.chkEmb.comp i β = α := fun α hα => by
    obtain ⟨α', rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨β, rfl⟩ := hOi α' (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨β, rfl⟩
  refine ⟨H, (symCt_iff_of_emb g hOg).1 ?_⟩
  have h9 : IsImg (K.chkEmb.comp f) H (g H.gen) := fun u => by
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := g.mem_map.1 hu
      obtain ⟨q, hq, rfl⟩ := H.mem_gen.1 hv
      exact ⟨q, hq, h7 q⟩
    · rintro ⟨q, hq, rfl⟩
      exact g.mem_map.2 ⟨H.chkEmb q, H.mem_gen.2 ⟨q, hq, rfl⟩, (h7 q).symm⟩
  have h10 : g (symR (H.chkEmb l₀) (H.chkEmb (symD l₀)) H.gen) = K.chkEmb (i (Rl W)) := by
    have h11 : g (symR (H.chkEmb l₀) (H.chkEmb (symD l₀)) H.gen) =
        symR (K.chkEmb.comp f l₀) (K.chkEmb.comp f (symD l₀)) (g H.gen) := by
      rw [g.map_symR, h7, h7]; rfl
    rw [h11]
    refine SetModel.ext fun y => (h9.mem_symR hrl.isLim.1).trans ((h8 y).symm.trans ?_)
    rw [K.chkEmb.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨i z, i.mem_iff.2 hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := i.mem_map.1 hw
      exact ⟨z, hz, rfl⟩
  rw [h10, h7, h7, h7, h7, h7, h1, h2, h3, h4, h5]
  exact (symCt_iff_of_emb (K.chkEmb.comp i) hOK).2 h

end DerivedModel
