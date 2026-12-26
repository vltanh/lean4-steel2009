module

public import DerivedModel.Section7.Lemma7_4Span
public import DerivedModel.Section7.Lemma7_6Homstar

/-!
# The well-founded part of the ultrapower of Lemma 7.6

Auxiliary facts for the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*. Let `G` be
an ultrafilter on the tower `ℚ_{<l}` that is given by a set `g` of an outer model `E ⊇ V`, and
suppose that the ordinals up to `α` are in the well-founded part of `Ult(V, G)`
(`HasInitial G i α F`).

* `HasInitial.exists_rel`: for a uniformly definable relation `P`, the relation `P([f], [f'])`
  between the functions `f, f'` of a set of `V` belongs to `E`. `HasInitial.exists_rel_ord`: the
  same for `P([f], F(β))`.
* `HasInitial.exists_emb`: the set `V_{F(α)}` of the ultrapower has a transitive collapse in `E`.
  The collapse sends `F(β)` to `β`.
* `HasInitial.collapse_real`, `HasInitial.collapse_set`: the collapse agrees with the notions
  `RealOf` and `SetOf` of Lemma 7.6.
* `HasInitial.lv_mem`, `HasInitial.collapse_lv`: the levels `L_γ(X)` of the ultrapower, for `γ` in
  the well-founded part, are the levels of `E`. This is what clause (b) of Lemma 7.6 gives in the
  proof of Lemma 7.4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V E : Type u} [L.Structure V] [L.Structure E] [IsZFC V] [IsZF E] {G : TowerUF V} {i : EndEmb V E}
  {Pc α : V} {g : E} {F : V → G.Ult}

/-! ### Relations between classes, in the outer model -/

section Rel

variable (hg : ∀ a, a ∈ G.J ↔ a ∈ Pc ∧ i a ∈ g)

include hg

/-- Relations between classes of functions belong to the outer model. -/
theorem exists_rel_cls {P : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hP : UP P) (S : V) (p : G.Ult) :
    ∃ r : E, ∀ f f' : G.Fnc, f.val ∈ S → f'.val ∈ S →
      (opair (i f.val) (i f'.val) ∈ r ↔ P ⟨G.Ult⟩ ![G.cls f, G.cls f', p]) := by
  obtain ⟨q, rfl⟩ := G.cls_surjective p
  have hPd : DP fun c : Fin 3 → V => P ⟨V⟩ c := hP.dp ⟨V⟩
  let Q : V → V → V → V → Prop := fun c f f' q => (Pr c (dom f) ∧ Pr c (dom f') ∧ Pr c (dom q)) ∧
    ∀ x, x ∈ c → P ⟨V⟩ ![kk x f, kk x f', kk x q]
  have hQ : ∀ {n : ℕ} {a b c d : (Fin n → V) → V}, DT a → DT b → DT c → DT d →
      DP fun v => Q (a v) (b v) (c v) (d v) := fun ha hb hc hd => by
    refine DP.and (by prove_def) (DP.all (DP.imp (DP.mem (DT.var _) ha.comp_init) ?_))
    exact DP.comp₃ (P := fun x y z => P ⟨V⟩ ![x, y, z])
      (hPd.congr fun c => iff_of_eq (congrArg _ (funext fun j => by fin_cases j <;> rfl)))
      (DT.kk (DT.var _) hb.comp_init) (DT.kk (DT.var _) hc.comp_init) (DT.kk (DT.var _) hd.comp_init)
  let Z : V := sep (prod Pc (prod S S)) fun z => Q (pfst z) (pfst (psnd z)) (psnd (psnd z)) q.val
  have hZ : ∀ c f f', opair c (opair f f') ∈ Z ↔ (c ∈ Pc ∧ f ∈ S ∧ f' ∈ S) ∧ Q c f f' q.val := fun c f f' => by
    have h1 : DP fun v : Fin 1 → V => Q (pfst (v 0)) (pfst (psnd (v 0))) (psnd (psnd (v 0))) q.val :=
      hQ (by prove_def) (by prove_def) (by prove_def) (.const _)
    refine (mem_sep h1).trans ?_
    simp only [opair_mem_prod, pfst_opair, psnd_opair]
  refine ⟨sep (prod (i S) (i S)) fun w => ∃ c, c ∈ g ∧ opair c w ∈ i Z, fun f f' hf hf' => ?_⟩
  rw [mem_sep, opair_mem_prod, and_iff_right ⟨i.mem_iff.2 hf, i.mem_iff.2 hf'⟩, up_cls_iff hP G ![f, f', q] |>
    fun h => (iff_of_eq (congrArg _ (funext fun j => by fin_cases j <;> rfl))).trans h]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨c, w, h1, rfl, h2⟩ := i.opair_mem.1 h
    rw [← i.map_opair, i.eq_iff] at h2
    subst h2
    obtain ⟨⟨h3, -⟩, ⟨h4, h5, h6⟩, h7⟩ := (hZ _ _ _).1 h1
    refine ⟨c, (hg c).2 ⟨h3, hc⟩, fun j => by fin_cases j <;> assumption, fun x hx => ?_⟩
    exact (iff_of_eq (congrArg _ (funext fun j => by fin_cases j <;> rfl))).1 (h7 x hx)
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨i c, ((hg c).1 hc).2, ?_⟩
    rw [← i.map_opair, ← i.map_opair, i.mem_iff]
    refine (hZ _ _ _).2 ⟨⟨((hg c).1 hc).1, hf, hf'⟩, ⟨h1 0, h1 1, h1 2⟩, fun x hx => ?_⟩
    exact (iff_of_eq (congrArg _ (funext fun j => by fin_cases j <;> rfl))).1 (h2 x hx)

end Rel

/-! ### The ordinals of the well-founded part -/

namespace HasInitial

variable (h : HasInitial G i α F)

include h

theorem mem_F {β γ : V} (hβ : β ∈ succ α) (hγ : γ ∈ β) : F γ ∈ F β := (h.mem_iff β hβ _).2 ⟨γ, hγ, rfl⟩

theorem isOrd_F (hα : IsOrd α) {β : V} (hβ : β ∈ succ α) : IsOrd (F β) := by
  have h1 : ∀ β, β ∈ succ α → IsTrans (F β) := fun β hβ y hy z hz => by
    obtain ⟨γ, hγ, rfl⟩ := (h.mem_iff β hβ y).1 hy
    have hγα := hα.succ.trans hγ hβ
    obtain ⟨δ, hδ, rfl⟩ := (h.mem_iff γ hγα z).1 hz
    exact h.mem_F hβ ((hα.succ.mem hβ).trans hδ hγ)
  refine ⟨h1 β hβ, fun y hy => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := (h.mem_iff β hβ y).1 hy
  exact h1 γ (hα.succ.trans hγ hβ)

theorem F_succ {β : V} (hβ : succ β ∈ succ α) (hβ' : β ∈ succ α) : F (succ β) = succ (F β) :=
  SetModel.ext fun u => by
    rw [h.mem_iff _ hβ, mem_succ, h.mem_iff _ hβ']
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact (mem_succ.1 hγ).imp (fun hγ => ⟨γ, hγ, rfl⟩) fun hγ => by rw [hγ]
    · rintro (⟨γ, hγ, rfl⟩ | rfl)
      · exact ⟨γ, mem_succ.2 (.inl hγ), rfl⟩
      · exact ⟨β, mem_succ.2 (.inr rfl), rfl⟩

theorem isLim_F (hα : IsLim α) {β : V} (hβ : β ∈ succ α) (hl : IsLim β) : IsLim (F β) := by
  refine ⟨h.isOrd_F hα.1 hβ, ?_, fun y hy => ?_⟩
  · obtain ⟨γ, hγ⟩ := hl.2.1
    exact ⟨_, h.mem_F hβ hγ⟩
  · obtain ⟨γ, hγ, rfl⟩ := (h.mem_iff β hβ y).1 hy
    have h1 := hl.2.2 _ hγ
    rw [← h.F_succ (hα.1.succ.trans h1 hβ) (hα.1.succ.trans hγ hβ)]
    exact h.mem_F hβ h1

theorem F_inj (hα : IsOrd α) {β γ : V} (hβ : β ∈ succ α) (hγ : γ ∈ succ α) (e : F β = F γ) : β = γ := by
  rcases (hα.succ.mem hβ).trichotomy (hα.succ.mem hγ) with h1 | h1 | h1
  · exact (mem_irrefl _ (e ▸ h.mem_F hγ h1)).elim
  · exact h1
  · exact (mem_irrefl _ (e ▸ h.mem_F hβ h1)).elim

theorem F_mem_iff (hα : IsOrd α) {β γ : V} (hβ : β ∈ succ α) (hγ : γ ∈ succ α) : F γ ∈ F β ↔ γ ∈ β := by
  refine ⟨fun h1 => ?_, h.mem_F hβ⟩
  obtain ⟨δ, hδ, h2⟩ := (h.mem_iff β hβ _).1 h1
  exact h.F_inj hα hγ (hα.succ.trans hδ hβ) h2 ▸ hδ

/-- There is a transitive set of `V` that contains the values of functions for all elements of the
well-founded part. -/
theorem exists_values (hα : IsLim α) : ∃ N : V, IsTrans N ∧ (∃ x, x ∈ N) ∧ Vs (F α) ⊆ G.j N ∧ F α ∈ G.j N := by
  obtain ⟨f, hf⟩ := G.cls_surjective (F α)
  obtain ⟨μ, -, hμ, hfμ, -⟩ := exists_isAlg_mem f.val
  have h1 : F α ∈ G.j (Vs μ) := hf ▸ UltClasses.cls_mem_j_of fun x _ => app_mem_Vs hμ hfμ
  have h2 : G.j (Vs μ) = Vs (G.j μ) := (up_j_iff (P := fun _ c => c 0 = Vs (c 1)) (by prove_up) G ![_, _]).2 rfl
  have h3 : IsOrd (G.j μ) := (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) G ![_]).2 hμ.1
  have h4 := h.isOrd_F hα.1 (mem_succ.2 (.inr rfl))
  refine ⟨Vs μ, isTrans_Vs hμ.1, ⟨_, hfμ⟩, ?_, h1⟩
  rw [h2] at h1 ⊢
  have h5 := (mem_Vs h3).1 h1
  rw [rk_ord h4] at h5
  exact Vs_mono h4 h3 (h3.1 _ h5)

variable (hg : ∀ a, a ∈ G.J ↔ a ∈ Pc ∧ i a ∈ g)

include hg

/-- Relations between classes of functions and ordinals of the well-founded part belong to the outer
model. -/
theorem exists_rel_ord (hα : IsLim α) {P : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hP : UP P) (S : V) (p : G.Ult) :
    ∃ r : E, ∀ f : G.Fnc, f.val ∈ S → ∀ β, β ∈ succ α →
      (opair (i f.val) (i β) ∈ r ↔ P ⟨G.Ult⟩ ![G.cls f, F β, p]) := by
  obtain ⟨N, hN, h0, h1, h2⟩ := h.exists_values hα
  have h3 : ∀ β, β ∈ succ α → ∃ f : G.Fnc, f.val ∈ fnS Pc N ∧ G.cls f = F β := fun β hβ => by
    have h4 : F β ∈ G.j N := by
      rcases mem_succ.1 hβ with hβ' | rfl
      · have h5 := h.isOrd_F hα.1 (mem_succ.2 (.inr rfl))
        have h6 := h.mem_F (mem_succ.2 (.inr rfl)) hβ'
        exact h1 _ ((mem_Vs h5).2 (by rwa [rk_ord (h5.mem h6)]))
      · exact h2
    obtain ⟨f, hf, hf'⟩ := TowerUF.exists_cls_eq G h4
    exact ⟨f, mem_fnS.2 ⟨((hg _).1 f.dm_mem).1, f.isFn, hf'⟩, hf⟩
  obtain ⟨r, hr⟩ := exists_rel_cls (i := i) hg hP (S ∪ fnS Pc N) p
  obtain ⟨Q, hQ⟩ := h.amenable (fnS Pc N)
  refine ⟨sep (prod (i S) (i (succ α))) fun w => ∃ k, k ∈ i (fnS Pc N) ∧ dom k ∈ g ∧ opair k (psnd w) ∈ Q ∧
    opair (pfst w) k ∈ r, fun f hf β hβ => ?_⟩
  rw [mem_sep, opair_mem_prod, and_iff_right ⟨i.mem_iff.2 hf, i.mem_iff.2 hβ⟩, pfst_opair, psnd_opair]
  constructor
  · rintro ⟨k, hk, hkg, h4, h5⟩
    obtain ⟨k, hk₁, rfl⟩ := i.mem_map.1 hk
    replace hk := hk₁
    rw [← i.map_dom] at hkg
    let k' : G.Fnc := ⟨k, dom k, (hg _).2 ⟨(mem_fnS.1 hk).1, hkg⟩, (mem_fnS.1 hk).2.1⟩
    rw [← (hQ k' hk β hβ).1 h4]
    exact (hr f k' (mem_union.2 (.inl hf)) (mem_union.2 (.inr hk))).1 h5
  · intro h4
    obtain ⟨k, hk, hk'⟩ := h3 β hβ
    refine ⟨i k.val, i.mem_iff.2 hk, by rw [← i.map_dom]; exact ((hg _).1 k.dm_mem).2, (hQ k hk β hβ).2 hk', ?_⟩
    exact (hr f k (mem_union.2 (.inl hf)) (mem_union.2 (.inr hk))).2 (hk' ▸ h4)

/-- A property of the ordinals of the well-founded part that is definable in the ultrapower gives a
set of the outer model. -/
theorem exists_sep_ord (hα : IsLim α) {P : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop} (hP : UP P) (p : G.Ult) :
    ∃ r : E, ∀ β, β ∈ succ α → (i β ∈ r ↔ P ⟨G.Ult⟩ ![F β, p]) := by
  obtain ⟨r, hr⟩ := h.exists_rel_ord hg hα (P := fun A c => P A ![c 1, c 2])
    (hP.subst (t := ![fun _ c => c 1, fun _ c => c 2]) (fun j => by fin_cases j <;> exact .var _) |>.congr
      fun A c => iff_of_eq (congrArg _ (funext fun j => by fin_cases j <;> rfl))) (upair (G.cst ∅).val (G.cst ∅).val) p
  refine ⟨sep (i (succ α)) fun β => opair (i (G.cst ∅).val) β ∈ r, fun β hβ => ?_⟩
  rw [mem_sep, and_iff_right (i.mem_iff.2 hβ)]
  exact hr (G.cst ∅) (by simp) β hβ

/-! ### The collapse of the well-founded part -/

/-- A set of the outer model gives the collapse of the elements of the ultrapower of rank smaller
than `F(α)`, on their representatives in a set `S` of `V`. -/
theorem exists_collapse (hα : IsLim α) : ∃ (S : V) (T c : E) (φ : G.Ult → E),
    (∀ d, d ∈ Vs (F α) → ∃ f : G.Fnc, f.val ∈ S ∧ G.cls f = d) ∧
    (∀ u, u ∈ T ↔ ∃ f : G.Fnc, f.val ∈ S ∧ G.cls f ∈ Vs (F α) ∧ u = i f.val) ∧
    (∀ f : G.Fnc, f.val ∈ S → G.cls f ∈ Vs (F α) → app c (i f.val) = φ (G.cls f)) ∧
    (∀ d, d ∈ Vs (F α) → ∀ z, z ∈ φ d ↔ ∃ d', d' ∈ d ∧ z = φ d') ∧
    ∀ d d', d ∈ Vs (F α) → d' ∈ Vs (F α) → φ d = φ d' → d = d' := by
  obtain ⟨N, hN, h0, h1, h2⟩ := h.exists_values hα
  have hαα : α ∈ succ α := mem_succ.2 (.inr rfl)
  have hFα := h.isOrd_F hα.1 hαα
  have hVt : IsTrans (Vs (F α)) := isTrans_Vs hFα
  obtain ⟨S, hS⟩ : ∃ S, S = fnS Pc N := ⟨_, rfl⟩
  have hrep : ∀ d, d ∈ Vs (F α) → ∃ f : G.Fnc, f.val ∈ S ∧ G.cls f = d := fun d hd => by
    obtain ⟨f, hf, hf'⟩ := TowerUF.exists_cls_eq G (h1 d hd)
    exact ⟨f, hS ▸ mem_fnS.2 ⟨((hg _).1 f.dm_mem).1, f.isFn, hf'⟩, hf⟩
  obtain ⟨rm, hrm⟩ := exists_rel_cls (i := i) hg (P := fun _ c => c 0 ∈ c 1) (by prove_up) S (G.j ∅)
  obtain ⟨rq, hrq⟩ := exists_rel_cls (i := i) hg (P := fun _ c => c 0 = c 1) (by prove_up) S (G.j ∅)
  obtain ⟨rv, hrv⟩ := h.exists_rel_ord hg hα (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) S (G.j ∅)
  obtain ⟨rr, hrr⟩ := h.exists_rel_ord hg hα (P := fun _ c => rk (c 0) = c 1) (by prove_up) S (G.j ∅)
  obtain ⟨T, hT⟩ : ∃ T, T = sep (i S) fun u => dom u ∈ g ∧ opair u (i α) ∈ rv := ⟨_, rfl⟩
  have hTm : ∀ u, u ∈ T ↔ ∃ f : G.Fnc, f.val ∈ S ∧ G.cls f ∈ Vs (F α) ∧ u = i f.val := fun u => by
    rw [hT, mem_sep]
    constructor
    · rintro ⟨h3, h4, h5⟩
      obtain ⟨f, hf, rfl⟩ := i.mem_map.1 h3
      rw [← i.map_dom] at h4
      have h6 := mem_fnS.1 (hS ▸ hf)
      let f' : G.Fnc := ⟨f, dom f, (hg _).2 ⟨h6.1, h4⟩, h6.2.1⟩
      exact ⟨f', hf, (hrv f' hf α hαα).1 h5, rfl⟩
    · rintro ⟨f, hf, h3, rfl⟩
      exact ⟨i.mem_iff.2 hf, by rw [← i.map_dom]; exact ((hg _).1 f.dm_mem).2, (hrv f hf α hαα).2 h3⟩
  have hm : ∀ {f f' : G.Fnc}, f.val ∈ S → f'.val ∈ S → (opair (i f.val) (i f'.val) ∈ rm ↔ G.cls f ∈ G.cls f') :=
    fun hf hf' => hrm _ _ hf hf'
  have hq : ∀ {f f' : G.Fnc}, f.val ∈ S → f'.val ∈ S → (opair (i f.val) (i f'.val) ∈ rq ↔ G.cls f = G.cls f') :=
    fun hf hf' => hrq _ _ hf hf'
  have hr : ∀ {f : G.Fnc} {β}, f.val ∈ S → β ∈ succ α → (opair (i f.val) (i β) ∈ rr ↔ rk (G.cls f) = F β) :=
    fun hf hβ => hrr _ hf _ hβ
  have hrk : ∀ {f : G.Fnc}, G.cls f ∈ Vs (F α) → ∃ β, β ∈ α ∧ rk (G.cls f) = F β := fun hf =>
    (h.mem_iff α hαα _).1 ((mem_Vs hFα).1 hf)
  have hsα : ∀ {β}, β ∈ α → β ∈ succ α := fun hβ => mem_succ.2 (.inl hβ)
  -- the relation is well founded
  obtain ⟨c, hc⟩ := SetModel.exists_collapse (S := T) (R := fun u v => opair u v ∈ rm) (by prove_def) fun B hB ⟨u, hu⟩ => by
    obtain ⟨f, hf, h3, rfl⟩ := (hTm u).1 (hB u hu)
    obtain ⟨β, hβ, h4⟩ := hrk h3
    obtain ⟨β', hβ', ⟨u', hu', h5⟩, h6⟩ := exists_minimal (x := i α) (P := fun β => ∃ u, u ∈ B ∧ opair u β ∈ rr)
      ⟨i β, i.mem_iff.2 hβ, _, hu, (hr hf (hsα hβ)).2 h4⟩
    obtain ⟨β', hβ₁, rfl⟩ := i.mem_map.1 hβ'
    refine ⟨u', hu', fun w hw hwu => ?_⟩
    obtain ⟨f₁, hf₁, h7, rfl⟩ := (hTm u').1 (hB u' hu')
    obtain ⟨f₂, hf₂, h8, rfl⟩ := (hTm w).1 (hB w hw)
    obtain ⟨γ, hγ, h9⟩ := hrk h8
    have h10 := rk_mem ((hm hf₂ hf₁).1 hwu)
    rw [(hr hf₁ (hsα hβ₁)).1 h5, h9] at h10
    exact h6 _ (i.mem_iff.2 ((h.F_mem_iff hα.1 (hsα hβ₁) (hsα hγ)).1 h10)) (i.mem_iff.2 hγ)
      ⟨_, hw, (hr hf₂ (hsα hγ)).2 h9⟩
  have hcm : ∀ {f : G.Fnc}, f.val ∈ S → G.cls f ∈ Vs (F α) → ∀ z, z ∈ app c (i f.val) ↔
      ∃ f' : G.Fnc, f'.val ∈ S ∧ G.cls f' ∈ G.cls f ∧ z = app c (i f'.val) := fun {f} hf hfV z => by
    rw [hc _ ((hTm _).2 ⟨f, hf, hfV, rfl⟩) z]
    constructor
    · rintro ⟨u, hu, h3, rfl⟩
      obtain ⟨f', hf', -, rfl⟩ := (hTm u).1 hu
      exact ⟨f', hf', (hm hf' hf).1 h3, rfl⟩
    · rintro ⟨f', hf', h3, rfl⟩
      exact ⟨_, (hTm _).2 ⟨f', hf', hVt _ hfV _ h3, rfl⟩, (hm hf' hf).2 h3, rfl⟩
  have hcongr : ∀ {f f' : G.Fnc}, f.val ∈ S → f'.val ∈ S → G.cls f ∈ Vs (F α) → G.cls f = G.cls f' →
      app c (i f.val) = app c (i f'.val) := fun hf hf' hV e => SetModel.ext fun z => by
    rw [hcm hf hV, hcm hf' (e ▸ hV), e]
  -- the collapse is injective
  have key : ∀ v : E, ∀ a, a ∈ T → ∀ b, b ∈ T → app c a = v → app c b = v → opair a b ∈ rq := fun v => by
    refine mem_induction (P := fun v => ∀ a, a ∈ T → ∀ b, b ∈ T → app c a = v → app c b = v → opair a b ∈ rq)
      (by prove_def) (fun v ih a ha b hb hav hbv => ?_) v
    obtain ⟨f₁, hf₁, h3, rfl⟩ := (hTm a).1 ha
    obtain ⟨f₂, hf₂, h4, rfl⟩ := (hTm b).1 hb
    have hsub : ∀ {f f' : G.Fnc}, f.val ∈ S → f'.val ∈ S → G.cls f ∈ Vs (F α) → G.cls f' ∈ Vs (F α) →
        app c (i f.val) = v → app c (i f'.val) = v → ∀ y, y ∈ G.cls f → y ∈ G.cls f' :=
        fun {f f'} hf hf' hV hV' hv hv' y hy => by
      obtain ⟨k, hk, rfl⟩ := hrep y (hVt _ hV _ hy)
      have h5 : app c (i k.val) ∈ v := hv ▸ (hcm hf hV _).2 ⟨k, hk, hy, rfl⟩
      obtain ⟨k', hk', h6, h7⟩ := (hcm hf' hV' _).1 (hv' ▸ h5)
      have h8 := (hq hk hk').1 (ih _ h5 _ ((hTm _).2 ⟨k, hk, hVt _ hV _ hy, rfl⟩) _
        ((hTm _).2 ⟨k', hk', hVt _ hV' _ h6, rfl⟩) rfl h7.symm)
      rwa [h8]
    exact (hq hf₁ hf₂).2 (SetModel.ext fun y => ⟨hsub hf₁ hf₂ h3 h4 hav hbv y, hsub hf₂ hf₁ h4 h3 hbv hav y⟩)
  have : Nonempty G.Fnc := ⟨G.cst ∅⟩
  choose! rep hrepS hrepc using id hrep
  have hφ : ∀ f : G.Fnc, f.val ∈ S → G.cls f ∈ Vs (F α) → app c (i f.val) = app c (i (rep (G.cls f)).val) :=
    fun f hf hV => hcongr hf (hrepS _ hV) hV (hrepc _ hV).symm
  refine ⟨S, T, c, fun d => app c (i (rep d).val), hrep, hTm, hφ, fun d hd z => ?_, fun d d' hd hd' e => ?_⟩
  · refine (hcm (hrepS d hd) ((hrepc d hd).symm ▸ hd) z).trans ⟨?_, ?_⟩
    · rintro ⟨f', hf', h3, rfl⟩
      rw [hrepc d hd] at h3
      exact ⟨_, h3, hφ f' hf' (hVt _ hd _ h3)⟩
    · rintro ⟨d', hd', rfl⟩
      have h3 := hVt _ hd _ hd'
      exact ⟨_, hrepS _ h3, by rwa [hrepc _ h3, hrepc d hd], rfl⟩
  · have h6 := (hq (hrepS d hd) (hrepS d' hd')).1 (key _ _ ((hTm _).2 ⟨_, hrepS d hd, (hrepc d hd).symm ▸ hd, rfl⟩) _
      ((hTm _).2 ⟨_, hrepS d' hd', (hrepc d' hd').symm ▸ hd', rfl⟩) rfl e.symm)
    rwa [hrepc d hd, hrepc d' hd'] at h6

/-- **The collapse of the well-founded part.** The elements of the ultrapower of rank smaller than
`F(α)` have a transitive collapse in the outer model. It sends `F(β)` to `β`. -/
theorem exists_emb (hα : IsLim α) : ∃ e : EndEmb (setSub (Vs (F α))) E,
    ∀ β, β ∈ α → ∀ d : setSub (Vs (F α)), (d : G.Ult) = F β → e d = i β := by
  obtain ⟨S, T, c, φ, hrep, hTm, hφ, hm, hinj⟩ := h.exists_collapse hg hα
  have hαα : α ∈ succ α := mem_succ.2 (.inr rfl)
  have hsα : ∀ {β}, β ∈ α → β ∈ succ α := fun hβ => mem_succ.2 (.inl hβ)
  have hFα := h.isOrd_F hα.1 hαα
  have hVt : IsTrans (Vs (F α)) := isTrans_Vs hFα
  let e : EndEmb (setSub (Vs (F α))) E :=
    { toFun := fun d => φ d
      mem_iff' := fun x y => by
        refine (hm y y.2 _).trans ⟨?_, fun hxy => ⟨x, SetModel.coe_mem_coe.2 hxy, rfl⟩⟩
        rintro ⟨d', h3, h4⟩
        exact SetModel.coe_mem_coe.1 (hinj _ _ x.2 (hVt _ y.2 _ h3) h4 ▸ h3)
      inj := fun x y hxy => Subtype.ext (hinj _ _ x.2 y.2 hxy)
      exists_eq' := fun x z hz => by
        obtain ⟨d', h3, rfl⟩ := (hm x x.2 z).1 hz
        exact ⟨⟨d', hVt _ x.2 _ h3⟩, rfl⟩ }
  refine ⟨e, fun β hβ => ?_⟩
  -- the ordinals
  obtain ⟨ro, hro⟩ := h.exists_rel_ord hg hα (P := fun _ c => c 0 = c 1) (by prove_up) S (G.j ∅)
  have hFV : ∀ {β}, β ∈ α → F β ∈ Vs (F α) := fun hβ => by
    have h3 := h.mem_F hαα hβ
    exact (mem_Vs hFα).2 (by rwa [rk_ord (hFα.mem h3)])
  have key₂ : ∀ β : E, β ∈ i α → ∀ u, u ∈ T → opair u β ∈ ro → app c u = β := fun β => by
    refine mem_induction (P := fun β => β ∈ i α → ∀ u, u ∈ T → opair u β ∈ ro → app c u = β) (by prove_def)
      (fun β ih hβ u hu huβ => ?_) β
    obtain ⟨β, hβ', rfl⟩ := i.mem_map.1 hβ
    obtain ⟨f, hf, hfV, rfl⟩ := (hTm u).1 hu
    have h3 : G.cls f = F β := (hro f hf β (hsα hβ')).1 huβ
    rw [hφ f hf hfV, h3]
    refine SetModel.ext fun z => (hm _ (hFV hβ') z).trans ⟨?_, fun hz => ?_⟩
    · rintro ⟨d', h4, rfl⟩
      obtain ⟨γ, hγ, rfl⟩ := (h.mem_iff β (hsα hβ') _).1 h4
      have hγα := hα.1.trans hγ hβ'
      obtain ⟨f', hf', h5⟩ := hrep _ (hFV hγα)
      rw [← h5, ← hφ f' hf' (h5 ▸ hFV hγα), ih _ (i.mem_iff.2 hγ) (i.mem_iff.2 hγα) _
        ((hTm _).2 ⟨f', hf', h5 ▸ hFV hγα, rfl⟩) ((hro f' hf' γ (hsα hγα)).2 h5)]
      exact i.mem_iff.2 hγ
    · obtain ⟨γ, hγ, rfl⟩ := i.mem_map.1 hz
      have hγα := hα.1.trans hγ hβ'
      obtain ⟨f', hf', h5⟩ := hrep _ (hFV hγα)
      refine ⟨F γ, h.mem_F (hsα hβ') hγ, ?_⟩
      rw [← h5, ← hφ f' hf' (h5 ▸ hFV hγα)]
      exact (ih _ (i.mem_iff.2 hγ) (i.mem_iff.2 hγα) _ ((hTm _).2 ⟨f', hf', h5 ▸ hFV hγα, rfl⟩)
        ((hro f' hf' γ (hsα hγα)).2 h5)).symm
  intro d hd
  obtain ⟨f, hf, h5⟩ := hrep d d.2
  have h6 := key₂ _ (i.mem_iff.2 hβ) _ ((hTm _).2 ⟨f, hf, h5 ▸ d.2, rfl⟩) ((hro f hf β (hsα hβ)).2 (h5.trans hd))
  rw [hφ f hf (h5 ▸ d.2), h5] at h6
  exact h6

/-! ### Natural numbers and reals -/

omit hg in
theorem j_nat (hα : IsLim α) (hω : omega ∈ α) {n : V} (hn : n ∈ (omega : V)) : G.j n = F n := by
  obtain ⟨a, ha, hac⟩ : ∃ a, a ∈ G.J ∧ ∀ x, (G.cst x).val = lam a fun _ => x := ⟨_, G.exists_mem.choose_spec, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ := h.amenable (repl omega fun n => lam a fun _ => n)
  have hsα : ∀ {n}, n ∈ (omega : V) → n ∈ succ α := fun hn => mem_succ.2 (.inl (hα.1.trans hn hω))
  have hQ' : ∀ n, n ∈ (omega : V) → (opair (lam (i a) fun _ => i n) (i n) ∈ Q ↔ G.j n = F n) := fun n hn => by
    have h1 := hQ (G.cst n) (by rw [hac]; exact mem_repl_of_mem hn) n (hsα hn)
    rw [hac] at h1
    rwa [← i.map_lam (F := fun _ => n) (F' := fun _ => i n) fun _ _ => rfl]
  have key : ∀ n : E, n ∈ omega → opair (lam (i a) fun _ => n) n ∈ Q := fun n hn => by
    refine omega_induction (P := fun n => opair (lam (i a) fun _ => n) n ∈ Q) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · have h1 := (hQ' ∅ empty_mem_omega).2 (by
        have h2 : G.j ∅ = ∅ := (up_j_iff (P := fun _ c => c 0 = ∅) (by prove_up) G ![∅]).2 rfl
        rw [h2]
        exact (eq_empty_iff.2 fun u hu => by
          obtain ⟨γ, hγ, -⟩ := (h.mem_iff ∅ (hsα empty_mem_omega) u).1 hu
          exact notMem_empty _ hγ).symm)
      rwa [i.map_empty] at h1
    · obtain ⟨k, hk, rfl⟩ := i.exists_omega hn
      have h1 := (hQ' k hk).1 ih
      have h2 : G.j (succ k) = succ (G.j k) := (up_j_iff (P := fun _ c => c 0 = succ (c 1)) (by prove_up) G ![_, _]).2 rfl
      have h3 := (hQ' (succ k) (succ_mem_omega hk)).2 (by
        rw [h2, h1, h.F_succ (hsα (succ_mem_omega hk)) (hsα hk)])
      rwa [i.map_succ] at h3
  exact (hQ' n hn).1 (key _ (i.mem_omega_iff.2 hn))

omit hg in
theorem F_omega (hα : IsLim α) (hω : omega ∈ α) : F omega = omega := by
  have hωα : omega ∈ succ α := mem_succ.2 (.inl hω)
  have hj : G.j omega = omega := (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) G ![omega]).2 rfl
  refine Subset.antisymm (fun u hu => ?_) fun u hu => mem_omega.1 hu _ ?_
  · obtain ⟨n, hn, rfl⟩ := (h.mem_iff _ hωα u).1 hu
    rw [← h.j_nat hα hω hn, ← hj]
    exact (up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) G ![_, _]).2 hn
  · have h1 := h.isLim_F hα hωα isLim_omega
    exact ⟨empty_mem_lim h1, h1.2.2⟩

omit hg in
theorem omega_mem_F (hα : IsLim α) (hω : omega ∈ α) : omega ∈ F α :=
  h.F_omega hα hω ▸ h.mem_F (mem_succ.2 (.inr rfl)) hω

omit hg in
theorem Rl_mem_Vs (hα : IsLim α) (hω : omega ∈ α) : Rl G.Ult ∈ Vs (F α) := by
  have h1 := h.isLim_F hα (mem_succ.2 (.inr rfl)) hα
  have h2 := ord_mem_Vs h1 (h.omega_mem_F hα hω)
  exact isTrans_mem_Vs h1 (fun x hx => mem_power.2 (mem_Rl.1 hx).1) (power_mem_Vs h1 (prod_mem_Vs h1 h2 h2))

section Emb

variable {e : EndEmb (setSub (Vs (F α))) E}
  (he : ∀ β, β ∈ α → ∀ d : setSub (Vs (F α)), (d : G.Ult) = F β → e d = i β)

include he

omit hg in
/-- The collapse sends a real of the ultrapower to the same real of the outer model. -/
theorem collapse_real (hα : IsLim α) (hω : omega ∈ α) {d : setSub (Vs (F α))} (hd : (d : G.Ult) ∈ Rl G.Ult) :
    RealOf G i d (e d) := by
  have hαα : α ∈ succ α := mem_succ.2 (.inr rfl)
  have hFl := h.isLim_F hα hαα hα
  have hVt : IsTrans (Vs (F α)) := isTrans_Vs hFl.1
  have hV : ∀ {n}, n ∈ α → F n ∈ Vs (F α) := fun hn => ord_mem_Vs hFl (h.mem_F hαα hn)
  have hnα : ∀ {n : V}, n ∈ (omega : V) → n ∈ α := fun hn => hα.1.trans hn hω
  let o : setSub (Vs (F α)) := ⟨F omega, hV hω⟩
  have ho : e o = omega := by rw [he omega hω o rfl, i.map_omega]
  have h1 : IsFunc (e d) omega omega := by
    have h2 := (D0.span (P := fun _ c => IsFunc (c 0) (c 1) (c 1))
      (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (setEmb hVt) e ![d, o]).1 (by
        change IsFunc (d : G.Ult) (F omega) (F omega)
        rw [h.F_omega hα hω]; exact mem_Rl.1 hd)
    change IsFunc (e d) (e o) (e o) at h2
    rwa [ho] at h2
  refine ⟨hd, mem_Rl.2 h1, fun n m hn hm => ?_⟩
  have hjn : ∀ {n}, n ∈ (omega : V) → G.j n ∈ omega := fun hn => by
    rw [← h.F_omega hα hω, h.j_nat hα hω hn]; exact h.mem_F (mem_succ.2 (.inl hω)) hn
  let n' : setSub (Vs (F α)) := ⟨F n, hV (hnα hn)⟩
  let m' : setSub (Vs (F α)) := ⟨F m, hV (hnα hm)⟩
  have h2 := D0.span (P := fun _ c => opair (c 0) (c 1) ∈ c 2)
      (.opairMem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (setEmb hVt) e ![n', m', d]
  change opair (F n) (F m) ∈ (d : G.Ult) ↔ opair (e n') (e m') ∈ e d at h2
  rw [he n (hnα hn) n' rfl, he m (hnα hm) m' rfl, ← h.j_nat hα hω hn, ← h.j_nat hα hω hm,
    h1.opair_mem_iff (i.mem_omega_iff.2 hn), (mem_Rl.1 hd).opair_mem_iff (hjn hn), eq_comm, eq_comm (a := i m)] at h2
  exact h2.symm

omit hg in
/-- The collapse sends a set of reals of the ultrapower to the set of the same reals of the outer
model. -/
theorem collapse_set (hα : IsLim α) (hω : omega ∈ α) {D : setSub (Vs (F α))} {B : E} (hD : SetOf G i D B) :
    e D = B := by
  have hVt : IsTrans (Vs (F α)) := isTrans_Vs (h.isOrd_F hα.1 (mem_succ.2 (.inr rfl)))
  refine e.eq_of fun u => ⟨fun hu => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hD.2.1 u hu
    have h1 := (hD.2.2 d u hd).2 hu
    let d' : setSub (Vs (F α)) := ⟨d, hVt _ D.2 _ h1⟩
    exact ⟨d', SetModel.coe_mem_coe.1 h1, hd.unique (h.collapse_real he hα hω (d := d') hd.1)⟩
  · rintro ⟨d, hd, rfl⟩
    have h1 : (d : G.Ult) ∈ (D : G.Ult) := SetModel.coe_mem_coe.2 hd
    exact (hD.2.2 _ _ (h.collapse_real he hα hω (hD.1 _ h1))).1 h1

/-! ### Levels -/

omit hg in
/-- A level of the constructible hierarchy that belongs to the well-founded part is a level of the
outer model. -/
theorem collapse_lv_of_mem (hα : IsLim α) (hω : omega ∈ F α) {x Q : setSub (Vs (F α))} {β : V} (hβ : β ∈ α)
    (hL : Lv (x : G.Ult) (F β) ∈ Vs (F α)) (hQ : (Q : G.Ult) = Lv (x : G.Ult) (F β)) : e Q = Lv (e x) (i β) := by
  have hαα : α ∈ succ α := mem_succ.2 (.inr rfl)
  have hFl := h.isLim_F hα hαα hα
  have hVt : IsTrans (Vs (F α)) := isTrans_Vs hFl.1
  have hsβ := hα.2.2 _ hβ
  have hO := h.isOrd_F hα.1 (mem_succ.2 (.inl hβ))
  have h1 : F (succ β) = succ (F β) := h.F_succ (mem_succ.2 (.inl hsβ)) (mem_succ.2 (.inl hβ))
  let b : setSub (Vs (F α)) := ⟨F β, ord_mem_Vs hFl (h.mem_F hαα hβ)⟩
  let b' : setSub (Vs (F α)) := ⟨F (succ β), ord_mem_Vs hFl (h.mem_F hαα hsβ)⟩
  obtain ⟨Q', h2, h3⟩ := exists_span_Lv (setEmb hVt) e hFl hω (fun u hu => ⟨⟨u, hu⟩, rfl⟩) (X := x) (β := b') (γ := b)
    ((setEmb hVt).isTrans_iff.1 (h.isOrd_F hα.1 (mem_succ.2 (.inl hsβ))).1) b'.2 (by
      change Lv (x : G.Ult) (F (succ β)) ∈ _
      rw [h1, Lv_succ hO]
      exact isTrans_mem_Vs hFl (fun y hy => mem_power.2 (mem_PDef.1 hy).1) (power_mem_Vs hFl hL))
    (SetModel.coe_mem_coe.1 (h.mem_F (mem_succ.2 (.inl hsβ)) (mem_succ.2 (.inr rfl)) : F β ∈ F (succ β)))
  obtain rfl : Q = Q' := Subtype.ext (hQ.trans h2.symm)
  rw [h3, he β hβ b rfl]

/-- **The levels of the well-founded part.** Let `x` be an element of the well-founded part. If the
rank of the level `L_γ(x)` of the outer model is smaller than `α`, then the levels `L_β(x)`,
`β ≤ γ`, of the ultrapower belong to the well-founded part. -/
theorem lv_mem (hα : IsLim α) (hω : omega ∈ α) {x : setSub (Vs (F α))} {γ : V} (hγ : γ ∈ α)
    (hL : rk (Lv (e x) (i γ)) ∈ i α) {β : V} (hβ : β ∈ succ γ) : Lv (x : G.Ult) (F β) ∈ Vs (F α) := by
  have hαα : α ∈ succ α := mem_succ.2 (.inr rfl)
  have hFl := h.isLim_F hα hαα hα
  have hVt : IsTrans (Vs (F α)) := isTrans_Vs hFl.1
  have hγs : succ γ ∈ α := hα.2.2 _ hγ
  have hsα : ∀ {β}, β ∈ α → β ∈ succ α := fun hβ => mem_succ.2 (.inl hβ)
  obtain ⟨r, hr⟩ := h.exists_sep_ord hg hα (P := fun _ c => Lv (pfst (c 1)) (c 0) ∈ Vs (psnd (c 1))) (by prove_up)
    (opair (x : G.Ult) (F α))
  have hr' : ∀ {β}, β ∈ α → (i β ∈ r ↔ Lv (x : G.Ult) (F β) ∈ Vs (F α)) := fun hβ => by
    refine (hr _ (hsα hβ)).trans ?_
    change Lv (pfst (opair (x : G.Ult) (F α))) _ ∈ Vs (psnd (opair (x : G.Ult) (F α))) ↔ _
    rw [pfst_opair, psnd_opair]; rfl
  have key : ∀ b : E, b ∈ i (succ γ) → b ∈ r := fun b => by
    refine mem_induction (P := fun b => b ∈ i (succ γ) → b ∈ r) (by prove_def) (fun b ih hb => ?_) b
    obtain ⟨β, hβ, rfl⟩ := i.mem_map.1 hb
    have hβα := hα.1.trans hβ hγs
    refine (hr' hβα).2 ?_
    obtain ⟨ρ, hρ, hρ'⟩ := i.mem_map.1 hL
    have hFρ := h.mem_F hαα hρ
    -- the elements of the level have rank at most `F(ρ)`, or they belong to the transitive closure of `{x}`
    refine isTrans_mem_Vs hFl (fun y hy => ?_) (union_mem_Vs hFl (tc_mem_Vs hFl x.2) (Vs_mem_Vs hFl hFρ))
    refine mem_union.2 ((mem_Lv.1 hy).imp_right ?_)
    rintro ⟨δ, hδ, hy⟩
    obtain ⟨δ, hδβ, rfl⟩ := (h.mem_iff β (hsα hβα) _).1 hδ
    have hδα := hα.1.trans hδβ hβα
    have h2 := (hr' hδα).1 (ih _ (i.mem_iff.2 hδβ) (i.mem_iff.2 ((hα.1.mem hγs).trans hδβ hβ)))
    let M : setSub (Vs (F α)) := ⟨_, h2⟩
    have h3 : e M = Lv (e x) (i δ) := h.collapse_lv_of_mem he hα (h.omega_mem_F hα hω) hδα h2 rfl
    obtain ⟨σ, hσ, h4⟩ := (h.mem_iff α hαα _).1 ((mem_Vs hFl.1).1 h2)
    let s : setSub (Vs (F α)) := ⟨F σ, ord_mem_Vs hFl (h.mem_F hαα hσ)⟩
    have h5 : i σ = rk (Lv (e x) (i δ)) := by
      rw [← h3, ← he σ hσ s rfl]
      exact span_rk (setEmb hVt) e hFl (fun u hu => ⟨⟨u, hu⟩, rfl⟩) h2 h4.symm
    have h6 : σ ∈ ρ := by
      rw [← i.mem_iff, h5, ← hρ']
      refine rk_mem (mem_Lv.2 (.inr ⟨i δ, i.mem_iff.2 ?_, ?_⟩))
      · rcases mem_succ.1 hβ with h7 | rfl
        · exact (hα.1.mem hγ).trans hδβ h7
        · exact hδβ
      · exact mem_PDef_of_formula (fun _ hz => hz) (n := 0) ⊤ (c := Fin.elim0) (fun j => j.elim0) fun z hz =>
          iff_of_true hz (by simp [RIn])
    refine (mem_Vs (hFl.1.mem hFρ)).2 ((isOrd_rk _).mem_of_subset_of_mem (hFl.1.mem hFρ) (rk_mono (mem_PDef.1 hy).1) ?_)
    rw [h4]
    exact h.mem_F (hsα hρ) h6
  exact (hr' (hα.1.trans hβ hγs)).1 (key _ (i.mem_iff.2 hβ))

/-- The levels `L_β(x)`, `β ≤ γ`, of the ultrapower are the levels of the outer model, under the
hypothesis of `lv_mem`. -/
theorem collapse_lv (hα : IsLim α) (hω : omega ∈ α) {x Q : setSub (Vs (F α))} {γ : V} (hγ : γ ∈ α)
    (hL : rk (Lv (e x) (i γ)) ∈ i α) {β : V} (hβ : β ∈ succ γ) (hQ : (Q : G.Ult) = Lv (x : G.Ult) (F β)) :
    e Q = Lv (e x) (i β) :=
  h.collapse_lv_of_mem he hα (h.omega_mem_F hα hω) (hα.1.trans hβ (hα.2.2 _ hγ)) (h.lv_mem hg he hα hω hγ hL hβ) hQ

end Emb

end HasInitial

end DerivedModel
