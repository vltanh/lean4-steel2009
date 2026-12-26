module

public import DerivedModel.Section9.Defs
public import DerivedModel.Section8.Lemma8_3Levels

/-!
# A relation without ordinal definable uniformization

Lemma 9.4 of J. R. Steel, *The derived model theorem*. The relation is `NotOD A x y`: the real `y`
is not ordinal definable from `A` and `x` in any `L(B, ℝ)`.

* `isPi21_notOD`: the relation is `Π²₁(A)`, because a set of reals can code a transitive set with a
  level of the hierarchy over a closed family in which `y` is defined from `A` and `x`.
* `exists_notOD`: it is total. The reals that are ordinal definable from `A` and `x` have a
  definable well-order, so they form a countable set under `AD`.
* `not_exists_unif`: a uniformization that is ordinal definable from `A` and `x₀` in `L(B, ℝ)` has
  an ordinal definable value at `x₀`.
* `exists_unif_of_scale`: a scale with this kind of definition gives such a uniformization.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section NoUnif

variable {W : Type u} [L.Structure W] [IsZF W] {A B x y z f : W}

/-- Under `AD` some real is not ordinal definable from `q`: the reals that are ordinal definable
from `q` have a definable well-order, so they form a countable set.

Lemma 9.4 (b) concerns definability in the models `L(B, ℝ)` for varying `B`. The model `L(B, ℝ)` is
determined by the Wadge rank of `B`, so a real that is ordinal definable in it from `A` and `x` is
ordinal definable from `A` and `x` in the universe (`ODIn.isOD`). The paper passes over this step.
-/
theorem exists_real_not_isOD (h : AD W) (q : W) : ∃ y, y ∈ Rl W ∧ ¬ IsOD q y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨α, hα, h1⟩ := exists_leC_ord_of_isOD (S := Rl W) (P := q) hcon
  exact not_Rl_leC_omega (h.countable_of_leC_ord (.refl _) hα h1)

@[defn] protected theorem DP.notOD {n : ℕ} {f g h : (Fin n → W) → W} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => NotOD (f c) (g c) (h c) := by unfold DerivedModel.NotOD; prove_def

/-- `R` is `Π²₁(A)`. -/
theorem isPi21_notOD (h : AD W) (hdc : DCon (Rl W)) (hA : A ⊆ Rl W) :
    IsPi21 A (sep (Rl W) fun z => NotOD A (evn z) (odd z)) := by
  obtain ⟨φ, hφ⟩ := exists_formula_of_s1.{u} (k := 2) (n := 1)
    (Q := fun A c => LvOD (c (Fin.last 2)) (opair (c (Fin.last 1).castSucc) (evn (c 0))) (odd (c 0)))
    (.lvOD (.var _) (.opair (.var _) (.evn (.var _))) (.odd (.var _))) 0 1
  have hQ : ∀ C z : W, C ⊆ Rl W → z ∈ Rl W →
      (QIn (fun A c => LvOD (c (Fin.last 2)) (opair (c (Fin.last 1).castSucc) (evn (c 0))) (odd (c 0)))
        C A ![z] ↔ ODIn C (opair A (evn z)) (odd z)) := fun C z hC hz => by
    rw [odIn_iff hC h hdc]
    let e := InL.emb (opair C (Rl W))
    constructor
    · rintro ⟨x', A', hx, hA, h1⟩
      have hx0 : e (x' 0) = z := hx 0
      refine ⟨opair A' (evn (x' 0)), odd (x' 0), ?_, ?_, h1⟩
      · change e _ = _
        rw [e.map_opair, e.map_evn, hx0]
        exact congrArg (opair · _) hA
      · change e _ = _
        rw [e.map_odd, hx0]
    · rintro ⟨q', y', hq, hy, h1⟩
      obtain ⟨z', hz'⟩ := InL.exists_real C hz
      have hz'' : e z' = z := hz'
      obtain ⟨A', hA'⟩ : ∃ A', e A' = A := by
        have h2 : upair A A ∈ e q' := by rw [show e q' = _ from hq]; simp [opair]
        obtain ⟨w, hw⟩ := e.exists_eq' _ _ h2
        have h3 : A ∈ e w := by rw [← hw]; simp
        exact (e.exists_eq' _ _ h3).imp fun _ h => h.symm
      refine ⟨![z'], A', fun i => by fin_cases i; exact hz', hA', ?_⟩
      have h2 : q' = opair A' (evn z') := e.inj (hq.trans (by
        rw [e.map_opair, e.map_evn, hz'', hA']))
      have h3 : y' = odd z' := e.inj (hy.trans (by rw [e.map_odd, hz'']))
      rw [h2, h3] at h1
      exact h1
  refine ⟨φ, fun z => ?_⟩
  rw [mem_sdiff, mem_sep]
  refine and_congr_right fun hz => ?_
  have h3 : ¬ (z ∈ Rl W ∧ NotOD A (evn z) (odd z)) ↔ ∃ B, B ⊆ Rl W ∧ ODIn B (opair A (evn z)) (odd z) := by
    rw [NotOD, and_iff_right hz, and_iff_right (odd_mem hz)]
    push Not; exact Iff.rfl
  rw [h3]
  obtain ⟨h1, h2⟩ := hφ ⟨W⟩ A ![z] hdc hA fun i => by fin_cases i; exact hz
  constructor
  · rintro ⟨B, hB, h3⟩
    obtain ⟨D, hD, h4⟩ := h2 B hB ((hQ B z hB hz).2 h3)
    exact ⟨D, hD, h4 ![A, D] rfl rfl⟩
  · rintro ⟨D, hD, h3⟩
    exact ⟨D, hD, (hQ D z hD hz).1 (h1 ![A, D] rfl h3)⟩

/-- `R` is total. -/
theorem exists_notOD (h : AD W) (hdc : DCon (Rl W)) (x : W) : ∃ y, NotOD A x y := by
  obtain ⟨y, hy, h1⟩ := exists_real_not_isOD h (opair A x)
  exact ⟨y, hy, fun B hB h2 => h1 (h2.isOD h hdc hB)⟩

/-- `R` has no uniformization that is ordinal definable from `A` and a real in some `L(B, ℝ)`. -/
theorem not_exists_unif : ¬ ∃ f B x₀, IsFunc f (Rl W) (Rl W) ∧ B ⊆ Rl W ∧ x₀ ∈ Rl W ∧
    ODIn B (opair A x₀) f ∧ ∀ x, x ∈ Rl W → NotOD A x (app f x) := by
  rintro ⟨f, B, x₀, -, hB, hx₀, ⟨q', f', hq, rfl, h1⟩, h2⟩
  let e := InL.emb (opair B (Rl W))
  obtain ⟨x', hx'⟩ := InL.exists_real B hx₀
  refine (h2 x₀ hx₀).2 B hB ⟨q', app f' x', hq, ?_, h1.app ?_⟩
  · change e (app f' x') = _
    rw [e.map_app]; exact congrArg _ hx'
  · obtain ⟨A', hA'⟩ : ∃ A', e A' = A := by
      have h2 : upair A A ∈ e q' := by rw [show e q' = _ from hq]; simp [opair]
      obtain ⟨w, hw⟩ := e.exists_eq' _ _ h2
      have h3 : A ∈ e w := by rw [← hw]; simp
      exact (e.exists_eq' _ _ h3).imp fun _ h => h.symm
    have h3 : q' = opair A' x' := e.inj (hq.trans (by rw [e.map_opair, hA', hx']))
    exact h3 ▸ .of_opair_right (.self x')

/-- The code of the relations `a, b ∈ U` and `ψ_m(a) ≤ ψ_m(b)`, where `U` is the domain of `ψ_0`. -/
noncomputable def scC (ψ : W) : W := sep (Rl W) fun w =>
  evn (odd w) ∈ dom (app ψ ∅) ∧ odd (odd w) ∈ dom (app ψ ∅) ∧
    app (app ψ (tg w)) (evn (odd w)) ⊆ app (app ψ (tg w)) (odd (odd w))

variable {ψ U a b m : W}

theorem scLe_scC (hm : m ∈ (omega : W)) (ha : a ∈ Rl W) (hb : b ∈ Rl W) (hU : dom (app ψ ∅) = U) :
    ScLe (scC ψ) m a b ↔ a ∈ U ∧ b ∈ U ∧ app (app ψ m) a ⊆ app (app ψ m) b := by
  have h1 := jn_mem ha hb
  rw [ScLe, scC, mem_sep, and_iff_right (mk_mem hm h1), odd_mk hm h1, evn_jn ha hb, odd_jn ha hb,
    tg_mk hm h1, hU]

/-- The relations of a scale form a scale in the sense of codes. -/
theorem scaleOn_scC (h : IsScale ψ U) : ScaleOn (scC ψ) U := by
  have hU : dom (app ψ ∅) = U := (h.isFn ∅ empty_mem_omega).dom_eq
  have hR := h.sub
  refine ⟨fun _ hw => ((mem_sep).1 hw).1, hR, fun m a b hm ha hb h1 => ?_, fun m a b c hm ha hb hc h1 h2 => ?_,
    fun m a b hm ha hb => ?_, fun m X hm hX hne => ?_, fun s x hs hx hc hev => ?_⟩
  · have h2 := (scLe_scC hm ha hb hU).1 h1; exact ⟨h2.1, h2.2.1⟩
  · rw [scLe_scC hm (hR a ha) (hR b hb) hU] at h1
    rw [scLe_scC hm (hR b hb) (hR c hc) hU] at h2
    exact (scLe_scC hm (hR a ha) (hR c hc) hU).2 ⟨ha, hc, fun x hx => h2.2.2 x (h1.2.2 x hx)⟩
  · rw [scLe_scC hm (hR a ha) (hR b hb) hU, scLe_scC hm (hR b hb) (hR a ha) hU]
    rcases (h.isOrd m _ hm ha).mem_or_subset (h.isOrd m _ hm hb) with h5 | h5
    exacts [.inl ⟨ha, hb, (h.isOrd m _ hm hb).1 _ h5⟩, .inr ⟨hb, ha, h5⟩]
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨β, hβ, ⟨a, ha, rfl⟩, h1⟩ := (h.isOrd m _ hm (hX a ha)).exists_least
      (P := fun β => ∃ a, a ∈ X ∧ app (app ψ m) a = β) ⟨a, ha, rfl⟩
    exact ⟨a, ha, fun b hb => (scLe_scC hm (hR a (hX a ha)) (hR b (hX b hb)) hU).2 ⟨hX a ha, hX b hb,
      ((h.isOrd m _ hm (hX b hb)).mem_or_subset hβ).resolve_left fun h6 => h1 _ h6 ⟨b, hb, rfl⟩⟩⟩
  · have hle : ∀ m i j, m ∈ (omega : W) → i ∈ (omega : W) → j ∈ (omega : W) →
        ScLe (scC ψ) m (app s i) (app s j) → app (app ψ m) (app s i) ⊆ app (app ψ m) (app s j) :=
      fun m i j hm hi hj h1 =>
        ((scLe_scC hm (hR _ (hs.app_mem hi)) (hR _ (hs.app_mem hj)) hU).1 h1).2.2
    have hev' : ∀ m, m ∈ (omega : W) → EvConst (app ψ m) s := fun m hm => by
      obtain ⟨N, hN, h1⟩ := hev m hm
      exact ⟨N, hN, fun i hi hNi => SetModel.ext fun u =>
        ⟨hle m i N hm hi hN (h1 i N hi hN hNi fun _ h => h) u,
          hle m N i hm hN hi (h1 N i hN hi (fun _ h => h) hNi) u⟩⟩
    have hxU := h.lim s x hs hx hc hev'
    refine ⟨hxU, fun m hm => ?_⟩
    obtain ⟨N, hN, h1⟩ := h.lsc s x hs hx hc hev' m hm
    exact ⟨N, hN, fun i hi hNi => (scLe_scC hm hx (hR _ (hs.app_mem hi)) hU).2 ⟨hxU, hs.app_mem hi, h1 i hi hNi⟩⟩

theorem _root_.SetModel.EndEmb.map_scC {W' : Type u} [L.Structure W'] [IsZF W'] (e : EndEmb W' W)
    (hR : e (Rl W') = Rl W) (ψ : W') : e (scC ψ) = scC (e ψ) := by
  rw [scC, scC, ← hR]
  refine e.map_sep fun w hw => ?_
  have h1 : e (tg w) = tg (e w) := by rw [tg, e.map_app, e.map_empty]; rfl
  have h2 : app (e ψ) ∅ = e (app ψ ∅) := by rw [e.map_app, e.map_empty]
  rw [← h1, h2, ← e.map_odd, ← e.map_evn, ← e.map_odd, ← e.map_app, ← e.map_app, ← e.map_app,
    ← e.map_dom, e.mem_iff, e.mem_iff, e.subset_iff]

/-- The uniformization given by the relations of a scale is absolute between models with the same
reals. -/
theorem _root_.SetModel.EndEmb.jn_mem_unS_scC {W' : Type u} [L.Structure W'] [IsZF W'] (e : EndEmb W' W)
    (hR : e (Rl W') = Rl W) {ψ x z : W'} (hx : x ∈ Rl W') : (z ∈ Rl W' ∧ jn x z ∈ UnS (scC ψ)) ↔
      e z ∈ Rl W ∧ jn (e x) (e z) ∈ UnS (scC (e ψ)) := by
  rw [← e.map_scC hR, ← e.map_unS fun y hy => e.exists_eq' _ _ (hR ▸ hy : y ∈ e (Rl W')), ← hR, e.mem_iff]
  refine and_congr_right fun hz => ?_
  rw [← e.map_jn hx hz, e.mem_iff]

/-- **A scale gives a uniformization with the same kind of definition.** Suppose that the relation `R` is
total and that the set of its pairs has a scale that is ordinal definable from `A` and a real in some
`L(B, ℝ)`. The function that the relations of the scale give is ordinal definable from the scale in
`L(B, ℝ)`, and it uniformizes `R`. -/
theorem exists_unif_of_scale (hdc : DCon (Rl W)) (ht : ∀ x, x ∈ Rl W → ∃ y, NotOD A x y) {ψ x₀ : W}
    (hψ : IsScale ψ (sep (Rl W) fun z => NotOD A (evn z) (odd z))) (h1 : ODIn B (opair A x₀) ψ) :
    ∃ f, IsFunc f (Rl W) (Rl W) ∧ ODIn B (opair A x₀) f ∧ ∀ x, x ∈ Rl W → NotOD A x (app f x) := by
  obtain ⟨q', ψ', hq, rfl, h1⟩ := h1
  let e := InL.emb (opair B (Rl W))
  have hRl : e (Rl _) = Rl W := InL.coe_Rl B
  have hU : ∀ {x y}, x ∈ Rl W → y ∈ Rl W →
      (jn x y ∈ sep (Rl W) (fun z => NotOD A (evn z) (odd z)) ↔ NotOD A x y) := fun hx hy => by
    rw [mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]
  have hS := (scaleOn_scC hψ).unif hdc
  have hS' : ∀ x, x ∈ Rl W → ∃! y, y ∈ Rl W ∧ jn x y ∈ UnS (scC (e ψ')) := fun x hx => by
    obtain ⟨y, hy⟩ := ht x hx
    exact hS.2 x hx ⟨y, hy.1, (hU hx hy.1).2 hy⟩
  -- the graph of the function, in `L(B, ℝ)`
  let F : ∀ M : ZModel.{u}, (Fin 1 → M) → M := fun M c =>
    sep (prod (Rl M) (Rl M)) fun p => jn (pfst p) (psnd p) ∈ UnS (scC (c 0))
  have hF : UT F := by unfold F UnS ScLt ScLtAt ScEq ScLe scC; prove_up
  have hf : ∀ {x y}, opair x y ∈ e (F ⟨_⟩ ![ψ']) ↔
      x ∈ Rl W ∧ y ∈ Rl W ∧ jn x y ∈ UnS (scC (e ψ')) := fun {x y} => by
    constructor
    · intro h2
      obtain ⟨p, hp, h3⟩ := e.mem_map.1 h2
      obtain ⟨hp, h4⟩ := (mem_sep).1 hp
      obtain ⟨x', y', hx, hy, rfl⟩ := mem_prod.1 hp
      obtain ⟨rfl, rfl⟩ := opair_inj.1 (h3.trans (e.map_opair x' y'))
      rw [pfst_opair, psnd_opair] at h4
      exact ⟨hRl.subst (motive := fun S => e x' ∈ S) (e.mem_iff.2 hx), (e.jn_mem_unS_scC hRl hx).1 ⟨hy, h4⟩⟩
    · rintro ⟨hx, hy, h2⟩
      obtain ⟨x', rfl⟩ := InL.exists_real B hx
      obtain ⟨y', rfl⟩ := InL.exists_real B hy
      have hx' : x' ∈ Rl _ := e.mem_iff.1 (hRl.symm ▸ hx : e x' ∈ e (Rl _))
      obtain ⟨hy', h3⟩ := (e.jn_mem_unS_scC hRl hx').2 ⟨hy, h2⟩
      change opair (e x') (e y') ∈ _
      rw [← e.map_opair, e.mem_iff]
      exact (mem_sep).2 ⟨opair_mem_prod.2 ⟨hx', hy'⟩, by rw [pfst_opair, psnd_opair]; exact h3⟩
  have hfn : IsFunc (e (F ⟨_⟩ ![ψ'])) (Rl W) (Rl W) := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · obtain ⟨p', hp', rfl⟩ := e.mem_map.1 hp
      obtain ⟨x, y, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hp').1
      rw [e.map_opair] at hp ⊢
      exact opair_mem_prod.2 ⟨(hf.1 hp).1, (hf.1 hp).2.1⟩
    · obtain ⟨y, hy, h2⟩ := hS' x hx
      exact ⟨y, hf.2 ⟨hx, hy⟩, fun z hz => h2 z (hf.1 hz).2⟩
  refine ⟨_, hfn, ⟨q', _, hq, rfl, IsOD.of_UT hF fun i => by fin_cases i; exact h1⟩, fun x hx => ?_⟩
  have h2 := (hf.1 (hfn.opair_app_mem hx)).2
  exact (hU hx h2.1).1 (hS.1 _ h2.2)

end NoUnif

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Lemma 9.4** (`lem:9.4`) (Kechris, Solovay). Assume `AD` and dependent choice for the reals,
and let `A` be a set of reals. The relation `R(x, y)`: "`y` is not ordinal definable from `A` and
`x` in any `L(B, ℝ)`"
(a) is `Π²₁(A)`, (b) is total, and (c) has no uniformization that is ordinal definable from `A` and
a real in some `L(B, ℝ)`. Only the models `L(B, ℝ)` that contain `A` count, which is part of `ODIn`.

For (b) the paper says that the reals `y` with `¬ R(x, y)` are ordinal definable from `A` and `x`,
so that they form a countable set. By definition they are ordinal definable in models `L(B, ℝ)` for
varying `B`. The model `L(B, ℝ)` is determined by the Wadge rank of `B`, so they are ordinal
definable from `A` and `x` in the universe (`ODIn.isOD`). This uses `AD` and dependent choice for
the reals. -/
theorem lemma9_4 (h : AD W) (hdc : DCon (Rl W)) {A : W} (hA : A ⊆ Rl W) :
    IsPi21 A (sep (Rl W) fun z => NotOD A (evn z) (odd z)) ∧
      (∀ x, x ∈ Rl W → ∃ y, NotOD A x y) ∧
        ¬ ∃ f B x₀, IsFunc f (Rl W) (Rl W) ∧ B ⊆ Rl W ∧ x₀ ∈ Rl W ∧ ODIn B (opair A x₀) f ∧
          ∀ x, x ∈ Rl W → NotOD A x (app f x) :=
  ⟨isPi21_notOD h hdc hA, fun x _ => exists_notOD h hdc x, not_exists_unif⟩

/-- For every set `A` of reals there is a `Π²₁(A)` set with no scale that is ordinal definable from
`A` and a real in some `L(B, ℝ)` (`text:no-od-scale`). The set of the pairs in the relation of Lemma 9.4
is such a set, because a scale gives a uniformization. -/
theorem exists_no_od_scale (h : AD W) (hdc : DCon (Rl W)) {A : W} (hA : A ⊆ Rl W) :
    ∃ U, IsPi21 A U ∧ U ⊆ Rl W ∧ ¬ ∃ ψ B x₀, IsScale ψ U ∧ B ⊆ Rl W ∧ x₀ ∈ Rl W ∧
      ODIn B (opair A x₀) ψ := by
  obtain ⟨h1, h2, h3⟩ := lemma9_4 h hdc hA
  refine ⟨_, h1, fun _ hz => ((mem_sep).1 hz).1, ?_⟩
  rintro ⟨ψ, B, x₀, hψ, hB, hx₀, hO⟩
  obtain ⟨f, hf, h4, h5⟩ := exists_unif_of_scale hdc h2 hψ hO
  exact h3 ⟨f, B, x₀, hf, hB, hx₀, h4, h5⟩

end DerivedModel
