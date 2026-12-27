module

public import DerivedModel.Section8.Theorem8_1Types

/-!
# The hull theorem for a counterexample with a parameter

The reflection theorem of the library (`SetModel.reflectsGood_SCS`) is about sentences with a set
`E` of reals and a real parameter, and it describes a counterexample by a level of `L(C, ℝ)` that
satisfies ZF. This file has the part of its proof that is about one pair of hulls, for a sentence
about a Suslin and co-Suslin set and a set `E`, and without levels.

* `jn2 A B`: the set of reals whose sections `0` and `1` are `A` and `B`.
* `parA κ T x`: the section of `p[T]` that is coded by the real `x`. For a good tree `T` every
  Suslin set has this form.
* `ParHyp l κ T x₀`: the sections that are coded by `evn x₀` and `odd x₀` are complements of each
  other, and so are the projections of their trees in all extensions by forcing notions below `l`.
* `Ctx e ψ κ T κ' S x₀`: the properties of a model `L(A, ℝ)` of AD in which the sentence `ψ` holds
  for the parameter `parA κ T (evn x₀)` and some set of reals, but for no Suslin and co-Suslin set.
  The predicate differs from `SetModel.Ctr` by the parameter and by the absence of the clause on
  levels.
* `UP.ctx`: one formula defines `Ctx` in all models of ZF.
* `not_ctx_of_hullPair`: two hulls `X ⊆ Y` exclude a transitive model of `Ctx` over the collapse of
  `X` with the reals of the collapse of `Y`.

The last theorem follows `SetModel.hullCore`. The comparison of the sets of reals with a section of
`p[T]` that is not in the model uses `exists_rd_of_tDetAll` in place of a level that satisfies AD.

The argument is not the one of Steel and Trang, who refer to unpublished notes for the case of a
largest Suslin cardinal. It is that of the reflection theorem of the library, with the comparison of
Wilson's thesis, in which types over a tree take the place of the envelope.

## References

* J. R. Steel, *The derived model theorem*, Sections 6 and 7.
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 1.
* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of
  California, Berkeley, 2012, Theorems 3.6.5 and 3.7.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

/-! ### Pairs of sets of reals, and the parameter -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set of reals whose sections `0` and `1` are `A` and `B`. -/
noncomputable def jn2 (A B : V) : V := sep (Rl V) fun z =>
  (evn z = cstR (num 0) ∧ odd z ∈ A) ∨ evn z = cstR (num 1) ∧ odd z ∈ B

@[defn] protected theorem DT.jn2 {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => jn2 (f c) (g c) := by unfold DerivedModel.jn2; prove_def

theorem jn2_subset (A B : V) : jn2 A B ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

/-- The section of the projection of `T` that is coded by the real `x`: the section at `odd x`, for
the number `tg x`. -/
noncomputable def parA (κ T x : V) : V := gsc (tg x) (proj T κ) (odd x)

@[defn] protected theorem DT.parA {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => parA (f c) (g c) (h c) := by unfold DerivedModel.parA; prove_def

/-- The two halves of the real `x₀` code sections of the projection of `T` that are complements of
each other, and the projections of the trees of these sections are complements of each other in all
extensions by forcing notions in `V_l`. -/
def ParHyp (l κ T x₀ : V) : Prop :=
  (∀ v, v ∈ Rl V → (v ∈ parA κ T (odd x₀) ↔ v ∉ parA κ T (evn x₀))) ∧
    CmBelow l (sctT (tg (evn x₀)) (odd (evn x₀)) T κ) (sctT (tg (odd x₀)) (odd (odd x₀)) T κ) κ

/-- The properties of a model `L(A, ℝ)` of AD and DC with a good tree `T` for the largest class of
Suslin sets, in which `ψ` holds for the pair of the parameter `parA κ T (evn x₀)` and some set of
reals, but for no such pair with a set that is reducible to a section of `p[T]` at a point of
`p[T]`. The ordinal `κ'` and the tree `S` are the cone ultrapowers of `κ` and `T`. -/
structure Ctx (e : Fin 5 → ℕ) (ψ : RF 0) (κ T κ' S x₀ : V) : Prop where
  ad : AD V
  dc : DC V
  gt : ∃ Ξ, IsGT e κ T Ξ ∧ ∀ E, E ⊆ Rl V → CapBy Ξ E
  last : Last κ T
  ulO : κ' = ulO κ
  ulT : S = ulT κ T
  real : x₀ ∈ Rl V
  gen : ∃ A, A ⊆ Rl V ∧ ∀ x, InL (opair A (Rl V)) x
  ex : ∃ E, E ⊆ Rl V ∧ ψ.Real (jn2 (parA κ T (evn x₀)) E) ![]
  not_rd : ∀ x, x ∈ proj T κ → ∀ r, r ∈ Rl V → IsCts (lam (Rl V) (cf (odd r))) →
    ¬ ψ.Real (jn2 (parA κ T (evn x₀)) (rd (gsc (num (e 2)) (proj T κ) x) r)) ![]

theorem ctx_iff {e : Fin 5 → ℕ} {ψ : RF 0} {κ T κ' S x₀ : V} :
    Ctx e ψ κ T κ' S x₀ ↔ AD V ∧ DC V ∧ (∃ Ξ, IsGT e κ T Ξ ∧ ∀ E, E ⊆ Rl V → CapBy Ξ E) ∧ Last κ T ∧
    κ' = SetModel.ulO κ ∧ S = SetModel.ulT κ T ∧ x₀ ∈ Rl V ∧
    (∃ A, A ⊆ Rl V ∧ ∀ x, InL (opair A (Rl V)) x) ∧
    (∃ E, E ⊆ Rl V ∧ ψ.Real (jn2 (parA κ T (evn x₀)) E) ![]) ∧
    ∀ x, x ∈ proj T κ → ∀ r, r ∈ Rl V → IsCts (lam (Rl V) (cf (odd r))) →
      ¬ ψ.Real (jn2 (parA κ T (evn x₀)) (rd (gsc (num (e 2)) (proj T κ) x) r)) ![] :=
  ⟨fun h => ⟨h.ad, h.dc, h.gt, h.last, h.ulO, h.ulT, h.real, h.gen, h.ex, h.not_rd⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

end Defs

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UT.jn2 {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => jn2 (f A c) (g A c) := by unfold DerivedModel.jn2; prove_up

@[defnu] protected theorem UT.parA {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UT fun A c => parA (f A c) (g A c) (h A c) := by unfold DerivedModel.parA; prove_up

theorem UP.parHyp : UP.{u} fun _ (c : Fin 4 → _) => ParHyp (c 0) (c 1) (c 2) (c 3) := by
  unfold ParHyp CmBelow; prove_up

/-- The truth of a real sentence is uniformly definable. -/
@[defnu] theorem UP.real₀ (ψ : RF 0) {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UP fun A c => ψ.Real (f A c) ![] :=
  (SetModel.UP.real ψ hf (t := ![]) fun i => i.elim0).congr fun _ _ =>
    iff_of_eq (congrArg _ (funext fun i => i.elim0))

/-- `Ctx` is given by one formula in all models of ZF. -/
theorem UP.ctx (e : Fin 5 → ℕ) (ψ : RF 0) :
    UP.{u} fun _ (c : Fin 5 → _) => Ctx e ψ (c 0) (c 1) (c 2) (c 3) (c 4) := by
  simp only [ctx_iff]
  unfold AD DC CapBy InL IsCts
  prove_up

end Uniform

/-! ### Pairs, parameters and embeddings -/

section Emb

theorem map_jn2 {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (d : EndEmb W U)
    (hR : d (Rl W) = Rl U) (A B : W) : d (jn2 A B) = jn2 (d A) (d B) := by
  rw [jn2, jn2, d.map_sep (P' := fun z => (evn z = cstR (num 0) ∧ odd z ∈ d A) ∨
    evn z = cstR (num 1) ∧ odd z ∈ d B) fun z _ => ?_, hR]
  rw [← d.map_evn, ← d.map_odd, ← d.map_num, ← d.map_num, ← d.map_cstR, ← d.map_cstR, d.eq_iff, d.eq_iff,
    d.mem_iff, d.mem_iff]

/-- The truth of a real sentence is the same in models with the same reals. -/
theorem real₀_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (d : EndEmb W U)
    (hR : d (Rl W) = Rl U) (ψ : RF 0) (E : W) : ψ.Real (d E) ![] ↔ ψ.Real E ![] := by
  have h := RF.real_endEmb d (fun y hy => d.exists_eq' (Rl W) y (hR.symm ▸ hy)) (E := E) ψ ![]
  rwa [show (fun j => d ((![] : Fin 0 → W) j)) = ![] from funext fun j => j.elim0] at h

end Emb

/-! ### One pair of hulls -/

section Hull

variable {A N : Type u} [L.Structure A] [L.Structure N]

section Inner

variable [IsZF A] [IsZF N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l)
  {Q : Type u} [L.Structure Q] [IsZF Q] (q : EndEmb Q N)
  (hqR : ∀ y, y ∈ Rl N → ((∃ r, y = q r) ↔ ∃ r : P.Y, y = P.cY r))
  (hqO : ∀ α : Q, IsOrd α → ∃ β : P.Y, P.cY β = q α)

include hqR hqO

/-- Every set of reals of the model of `Ctx` belongs to the collapse of `Y`: it is computed there
from the image of the cone ultrapower of the tree. -/
theorem exists_eq_of_ctx [Countable N] {e : Fin 5 → ℕ} {ψ : RF 0} {κ₁ T₁ κ₁' S₁ x₁ : Q}
    (hc : Ctx e ψ κ₁ T₁ κ₁' S₁ x₁) {κ' S : P.X} (hκ' : IsOrd κ') (hS : IsTreeOn S κ')
    (h1 : q κ₁' = P.cX κ') (h2 : q S₁ = P.cX S) {E : Q} (hE : E ⊆ Rl Q) : ∃ E' : P.Y, P.cY E' = q E := by
  obtain ⟨Ξ, hG, hcap⟩ := hc.gt
  obtain ⟨F, hF, hFT⟩ := P.exists_map κ'
  rw [hc.ulO] at h1
  rw [hc.ulT] at h2
  have hn := q.not_clash_ulT hG hc.ad hc.dc
  rw [h1, h2, ← P.cX.map_num, P.cX.clash_iff (num_mem_omega _) (.of_ord hκ') (.of_ord hκ')] at hn
  have hn' : ¬ Clash (num (e 4)) (P.j S) (P.j κ') (P.j S) (P.j κ') := fun h =>
    hn ((UP.map_iff (P := fun _ c => Clash (num (e 4)) (c 0) (c 1) (c 0) (c 1)) (by prove_up) P.j
      ![S, κ']).1 h)
  exact exists_eq_of_captured q P.cY (P.map_Rl_eq q hqR) hqO hc.ad hc.dc hG (P.isTreeOn_j hS)
    (P.isOrd_j hκ') hn' (h1 ▸ hF) (h2 ▸ hFT S hS) hE (hcap E hE)

/-- The model of `Ctx` is a transitive submodel of the collapse of `Y`, with the same reals. -/
theorem exists_emb_of_ctx [Countable N] {e : Fin 5 → ℕ} {ψ : RF 0} {κ₁ T₁ κ₁' S₁ x₁ : Q}
    (hc : Ctx e ψ κ₁ T₁ κ₁' S₁ x₁) {κ' S : P.X} (hκ' : IsOrd κ') (hS : IsTreeOn S κ')
    (h1 : q κ₁' = P.cX κ') (h2 : q S₁ = P.cX S) :
    ∃ d : EndEmb Q P.Y, (∀ x, P.cY (d x) = q x) ∧ d (Rl Q) = Rl P.Y := by
  have hR := P.map_Rl_eq q hqR
  obtain ⟨A₁, hA₁, hL⟩ := hc.gen
  obtain ⟨A', hA'⟩ := exists_eq_of_ctx P q hqR hqO hc hκ' hS h1 h2 hA₁
  obtain ⟨d, hd⟩ := q.exists_lift P.cY fun x => by
    obtain ⟨α, hα, hx⟩ := hL x
    obtain ⟨β, hβ⟩ := hqO α hα
    refine (P.cY.exists_eq' (Lv (opair A' (Rl P.Y)) β) (q x) ?_).imp fun _ h => h.symm
    rw [P.cY.map_Lv, P.cY.map_opair, hA', hβ, ← hR, ← q.map_opair, ← q.map_Lv]
    exact q.mem_iff.2 hx
  exact ⟨d, hd, P.cY.inj (by rw [hd, hR])⟩

end Inner

section Sections

variable [IsZFC A] [IsZFC N] [Countable N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l)
  {e : Fin 5 → ℕ} {κ T κ' S x₀ ρ : P.X} {Q : Type u} [L.Structure Q] [IsZF Q] {q : EndEmb Q N}
  (hqR : ∀ y, y ∈ Rl N → ((∃ r, y = q r) ↔ ∃ r : P.Y, y = P.cY r)) {κ₁ T₁ : Q} (hκ : q κ₁ = P.cX κ)
  (hT : q T₁ = P.cX T) (hκ₁ : IsOrd κ₁) (hT₁ : IsTreeOn T₁ κ₁) {d : EndEmb Q P.Y}
  (hd : ∀ x, P.cY (d x) = q x) (hdR : d (Rl Q) = Rl P.Y)

include hqR hκ hT hκ₁ hT₁ hd hdR

omit hqR in
/-- The section that is coded by the first half of a real of `X` as in `ParHyp` has the same image
in the collapse of `Y` as the section that is coded by this real in `Q`. -/
theorem map_parA_eq (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hκO : IsOrd κ)
    (hTt : IsTreeOn T κ) {y : P.X} (hyR : y ∈ Rl P.X) (hy : ParHyp P.lX κ T y) {y₁ : Q} (h : d y₁ = P.j y) :
    d (parA κ₁ T₁ (evn y₁)) = P.j (parA κ T (evn y)) := by
  have := P.countable.1
  have h0 := evn_mem hyR
  have h1 := odd_mem hyR
  have hcp : ∀ (n : P.X) (hn : n ∈ (omega : P.X)), IsCompl (towerQ (app P.δX n) (P.limX hn))
      (parA κ T (evn y)) (sctT (tg (evn y)) (odd (evn y)) T κ) (sctT (tg (odd y)) (odd (odd y)) T κ) κ :=
    fun n hn => by
      refine ⟨hκO, isTreeOn_sctT (tg_mem h0) (odd_mem h0) hTt, isTreeOn_sctT (tg_mem h1) (odd_mem h1) hTt,
        proj_sctT (tg_mem h0) (odd_mem h0), ?_,
        cmBelow_iff.1 hy.2 _ (P.towerQ_mem hinc hn).1 (P.towerQ_mem hinc hn).2⟩
      rw [proj_sctT (tg_mem h1) (odd_mem h1)]
      refine SetModel.ext fun z => ?_
      rw [mem_sdiff]
      exact ⟨fun hz => have hz' := gsc_subset z hz; ⟨hz', (hy.1 z hz').1 hz⟩, fun ⟨hz, h2⟩ => (hy.1 z hz).2 h2⟩
  have hyr : q y₁ = P.cX y := by rw [← hd, h, P.cY_j_real hyR]
  have hy₁ : y₁ ∈ Rl Q := q.mem_Rl_iff.1 (hyr ▸ P.cX.mem_Rl_iff.2 hyR)
  have h2 : P.j (parA κ T (evn y)) ⊆ Rl P.Y :=
    (UP.map_iff (P := fun B (c : Fin 1 → B) => c 0 ⊆ Rl B) (by prove_up) P.j ![parA κ T (evn y)]).2 gsc_subset
  have h3 : ∀ z, z ∈ Rl Q → (d z ∈ P.j (parA κ T (evn y)) ↔ z ∈ parA κ₁ T₁ (evn y₁)) := fun z hz => by
    have h4 := tg_mem (evn_mem hy₁)
    have h5 := odd_mem (evn_mem hy₁)
    rw [P.mem_j_iff hcp (d.mem_Rl_iff.2 hz),
      P.cX.mem_proj_sctT (tg_mem h0) (odd_mem h0) (P.cY.mem_Rl_iff.2 (d.mem_Rl_iff.2 hz)), hd,
      P.cX.map_tg, P.cX.map_odd, P.cX.map_evn, ← hyr, ← hκ, ← hT, ← q.map_evn, ← q.map_tg, ← q.map_odd,
      ← q.map_jn h5 hz, ← q.map_mk h4 (jn_mem h5 hz), q.mem_proj_iff_of_ord hT₁ (.of_ord hκ₁), parA, mem_gsc,
      and_iff_right hz]
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨z, hz', rfl⟩ := d.mem_map.1 hz
    exact (h3 z (gsc_subset z hz')).2 hz'
  · obtain ⟨z, hz', rfl⟩ := d.mem_map.1 (hdR ▸ h2 z hz)
    exact d.mem_iff.2 ((h3 z hz').1 hz)

/-- If `TDetAll` holds in `P.Y` for the sections at the reals of `X`, then it holds for all
sections. -/
theorem tDetAll_section (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n))
    (hX : HullHyp e P.lX κ T κ' S x₀ ρ) (hA : AD Q) {x : P.Y} (hx : x ∈ proj (P.j T) (P.j κ)) :
    TDetAll (num (e 0)) (gsc (num (e 2)) (proj (P.j T) (P.j κ)) x) := by
  refine (UP.map_iff (P := fun _ c => ∀ x, x ∈ proj (c 0) (c 1) →
    TDetAll (num (e 0)) (gsc (num (e 2)) (proj (c 0) (c 1)) x)) (by prove_up) P.j ![T, κ]).2
    (fun x hx => ?_) x hx
  obtain ⟨r, hr, -, h⟩ := P.exists_section hqR hκ hT hκ₁ hT₁ hd hdR hinc hX hx
  have h1 := tDetAll_of_mem d hdR hA (dc_of_isZFC P.Y _) (e 0) (C := gsc (num (e 2)) (proj T₁ κ₁) r)
    gsc_subset
  rw [h] at h1
  exact (UP.map_iff (P := fun _ c => TDetAll (num (e 0)) (c 0)) (by prove_up) P.j
    ![gsc (num (e 2)) (proj T κ) x]).1 h1

/-- If the sentence `ψ` holds in the collapse of `Y` for the parameter and a set that is reducible
to a section of the tree, then it holds in `Q` for the parameter and such a set. -/
theorem exists_real_section₀ (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n))
    (hX : HullHyp e P.lX κ T κ' S x₀ ρ) (hx₀ : ParHyp P.lX κ T x₀) (ψ : RF 0) {x₁ : Q} (hx₁ : d x₁ = P.j x₀)
    {x r : P.Y} (hx : x ∈ proj (P.j T) (P.j κ)) (hr : r ∈ Rl P.Y) (hc : IsCts (lam (Rl P.Y) (cf (odd r))))
    (hψ : ψ.Real (jn2 (P.j (parA κ T (evn x₀))) (rd (gsc (num (e 2)) (proj (P.j T) (P.j κ)) x) r)) ![]) :
    ∃ x, x ∈ proj T₁ κ₁ ∧ ∃ r, r ∈ Rl Q ∧ IsCts (lam (Rl Q) (cf (odd r))) ∧
      ψ.Real (jn2 (parA κ₁ T₁ (evn x₁)) (rd (gsc (num (e 2)) (proj T₁ κ₁) x) r)) ![] := by
  obtain ⟨x, hx, r, hr, hc, hψ⟩ := (UP.map_iff (P := fun B (c : Fin 3 → B) => ∃ x, x ∈ proj (c 0) (c 1) ∧
      ∃ r, r ∈ Rl B ∧ IsCts (lam (Rl B) (cf (odd r))) ∧
        ψ.Real (jn2 (c 2) (rd (gsc (num (e 2)) (proj (c 0) (c 1)) x) r)) ![]) (by unfold IsCts; prove_up) P.j
    ![T, κ, parA κ T (evn x₀)]).1 ⟨x, hx, r, hr, hc, hψ⟩
  obtain ⟨hr, hc, hψ⟩ := (UP.map_iff (P := fun B (c : Fin 4 → B) => c 2 ∈ Rl B ∧
      IsCts (lam (Rl B) (cf (odd (c 2)))) ∧ ψ.Real (jn2 (c 3) (rd (c 1) (c 2))) ![])
      (by unfold IsCts; prove_up) P.j
    ![x, gsc (num (e 2)) (proj T κ) x, r, parA κ T (evn x₀)]).2 ⟨hr, hc, hψ⟩
  obtain ⟨x', hx', -, h⟩ := P.exists_section hqR hκ hT hκ₁ hT₁ hd hdR hinc hX hx
  obtain ⟨r', hr', hrr⟩ := d.mem_map.1 (hdR.symm ▸ hr)
  have hrr : P.j r = d r' := hrr
  refine ⟨x', hx', r', hr', ?_, ?_⟩
  · rw [← d.isCts_cf_iff hdR, d.map_odd, ← hrr]; exact hc
  · rw [← real₀_iff d hdR, map_jn2 d hdR, d.map_rd hdR, h, ← hrr,
      map_parA_eq P hκ hT hκ₁ hT₁ hd hdR hinc hX.ord hX.tree hX.real hx₀ hx₁]
    exact hψ

end Sections

/-- **The hull theorem for one pair of hulls.** Let the trees satisfy `HullHyp` in the hull `X`, and
let the trace of `X` on `V_{ρ+1}` be missed by `T`. There is no transitive model `Q` of `Ctx` for
the images of the trees under the collapse of `X`, whose reals are the reals of the collapse of `Y`,
and whose ordinals belong to the collapse of `Y`. -/
theorem not_ctx_of_hullPair [IsZFC A] [IsZFC N] [Countable N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l)
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {e : Fin 5 → ℕ} {ψ : RF 0}
    {κ T κ' S x₀ ρ : P.X} (hX : HullHyp e P.lX κ T κ' S x₀ ρ)
    (hx₀ : ParHyp P.lX κ T x₀) (htr : P.tr (Vs (succ (ρ : A))) ∈ missP (T : A) κ ρ) {Q : Type u} [L.Structure Q] [IsZF Q]
    (q : EndEmb Q N) {κ₁ T₁ κ₁' S₁ x₁ : Q} (hκ : q κ₁ = P.cX κ) (hT : q T₁ = P.cX T)
    (hκ' : q κ₁' = P.cX κ') (hS : q S₁ = P.cX S) (hx : q x₁ = P.cX x₀)
    (hqR : ∀ y, y ∈ Rl N → ((∃ r, y = q r) ↔ ∃ r : P.Y, y = P.cY r))
    (hqO : ∀ α : Q, IsOrd α → ∃ β : P.Y, P.cY β = q α) : ¬ Ctx e ψ κ₁ T₁ κ₁' S₁ x₁ := by
  intro hc
  obtain ⟨d, hd, hdR⟩ := exists_emb_of_ctx P q hqR hqO hc hX.ord' hX.tree' hκ' hS
  obtain ⟨Ξ, hG, -⟩ := hc.gt
  obtain ⟨x, hxU, hsc⟩ := P.exists_scaleOn hκ hT hd hdR hX htr hG
  have hsd : Rl P.Y \ d (proj T₁ κ₁) = d (Rl Q \ proj T₁ κ₁) := by rw [d.map_sdiff, hdR]
  have hne := HullPair.ne_of_scaleOn hdR hc.ad hc.last.2 (hsd ▸ hsc)
  have hlev := tDetAll_section P hqR hκ hT hG.ord hG.tree hd hdR hinc hX hc.ad hxU
  obtain ⟨E, hE, hψ⟩ := hc.ex
  obtain ⟨r, hr, hcts, hEr⟩ :=
    exists_rd_of_tDetAll d hdR hc.ad (dc_of_isZFC P.Y _) hG hc.last.2 hsc hlev hne hE
  have hx₁ : d x₁ = P.j x₀ := P.cY.inj (by rw [hd, hx, P.cY_j_real hX.real])
  rw [← real₀_iff d hdR, map_jn2 d hdR, hEr,
    map_parA_eq P hκ hT hG.ord hG.tree hd hdR hinc hX.ord hX.tree hX.real hx₀ hx₁] at hψ
  obtain ⟨x', hx', r', hr', hc', h⟩ :=
    exists_real_section₀ P hqR hκ hT hG.ord hG.tree hd hdR hinc hX hx₀ ψ hx₁ hxU hr hcts hψ
  exact hc.not_rd x' hx' r' hr' hc' h

end Hull

end DerivedModel
