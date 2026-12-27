module

public import DerivedModel.Section7.Lemma7_6Transfer
public import DerivedModel.Section7.Lemma7_6Defs

/-!
# The ultrapower by the second filter

Let `H, G, F, E` have the properties of `IsPair` over `V`. This module derives the parts of Lemma
7.6 of J. R. Steel, *The derived model theorem*, that do not mention `Hom*`.

* `IsPair.genAt`: for a successor Woodin cardinal `δ < l` with `⋃b ∈ V_δ`, the set `G ∩ ℚ_{<δ}` is a
  `V`-generic filter. This is part (a).
* `IsPair.uf`: the filter `G` is an ultrafilter on the tower `ℚ_{<l}`, so that `Ult(V, G)` is
  defined.
* `IsPair.hasInitial`: the ordinals up to `α` are in the well-founded part of `Ult(V, G)`. This is
  part (b).
* `IsPair.exists_realOf`: each real of `Ult(V, G)` is a real of the outer model.
  `IsPair.exists_realOf_iff`: the reals of `Ult(V, G)` are the reals represented by the functions in
  `V`.
* `exists_tower_ultrafilter`: Lemma 7.6 without the clauses on `Hom*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l α b : V}

/-! ### Values of functions and classes in the ultrapower -/

namespace UltClasses

variable {J : TowerUF V} {f g : J.Fnc} {c : V}

theorem cls_eq_iff : J.cls f = J.cls g ↔ ∃ c, c ∈ J.J ∧ KEq c f.val g.val := TowerUF.cls_eq

theorem cls_mem_iff : J.cls f ∈ J.cls g ↔ ∃ c, c ∈ J.J ∧ KMem c f.val g.val := TowerUF.cls_mem

theorem cls_notMem_of (hc : c ∈ J.J) (h : KNot c f.val g.val) : J.cls f ∉ J.cls g := fun h1 => by
  obtain ⟨d, hd, h2⟩ := cls_mem_iff.1 h1
  obtain ⟨e, he, h3, h4⟩ := J.dir c d hc hd
  obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
    by_contra h5
    have h6 : e = ∅ := SetModel.ext fun z => ⟨fun hz => (h5 ⟨z, hz⟩).elim, fun hz => (notMem_empty z hz).elim⟩
    exact J.empty_notMem (h6 ▸ he)
  have h5 := h.2.2 _ (h3.2 x hx)
  have h6 := h2.2.2 _ (h4.2 x hx)
  rw [kk_inter h.1, kk_inter h.2.1] at h5
  rw [kk_inter h2.1, kk_inter h2.2.1] at h6
  exact h5 h6

/-- The class of a function with values in `N` belongs to `j(N)`. -/
theorem cls_mem_j_of {N : V} (h : ∀ x, x ∈ dom f.val → app f.val x ∈ N) : J.cls f ∈ J.j N :=
  (TowerUF.cls_mem_j J).2 ⟨dom f.val, f.dm_mem, .refl _, fun x hx => by rw [kk_eq_app hx]; exact h x hx⟩

/-- If a relation `F` between the ordinals `β ≤ α` and functions with values in `α + 1` has the
properties of the relation "`f` represents `β`", then the ordinals up to `α` are in the well-founded
part of the ultrapower. -/
theorem exists_initial_of (hα : IsOrd α) {F : V → J.Fnc → Prop} (h1 : ∀ β, β ∈ succ α → ∃ f, F β f)
    (h2 : ∀ β, β ∈ succ α → ∀ γ, γ ∈ β → ∀ f g, F β f → F γ g → J.cls g ∈ J.cls f)
    (h3 : ∀ β, β ∈ succ α → ∀ f g, F β f → F β g → J.cls f = J.cls g)
    (h4 : ∀ β, β ∈ succ α → ∀ f g, F β f → (∀ x, x ∈ dom g.val → app g.val x ∈ succ α) →
      (∃ γ, γ ∈ β ∧ F γ g) ∨ J.cls g ∉ J.cls f)
    (h5 : ∀ β, β ∈ succ α → ∀ f, F β f → ∀ x, x ∈ dom f.val → app f.val x ∈ succ α) :
    ∃ Φ : V → J.Ult, (∀ β, β ∈ succ α → ∀ f, F β f → J.cls f = Φ β) ∧
      ∀ β, β ∈ succ α → ∀ u, u ∈ Φ β ↔ ∃ γ, γ ∈ β ∧ u = Φ γ := by
  classical
  have h0 : ∀ β, ∃ u : J.Ult, β ∈ succ α → ∃ f, F β f ∧ J.cls f = u := fun β => by
    by_cases hβ : β ∈ succ α
    · obtain ⟨f, hf⟩ := h1 β hβ
      exact ⟨_, fun _ => ⟨f, hf, rfl⟩⟩
    · exact ⟨J.j ∅, fun h1 => (hβ h1).elim⟩
  choose Φ hΦ using h0
  have hc : ∀ β, β ∈ succ α → ∀ f, F β f → J.cls f = Φ β := fun β hβ f hf => by
    obtain ⟨f', hf', h6⟩ := hΦ β hβ
    exact (h3 β hβ f f' hf hf').trans h6
  refine ⟨Φ, hc, fun β hβ u => ?_⟩
  obtain ⟨f, hf, h6⟩ := hΦ β hβ
  constructor
  · intro hu
    -- the element `u` belongs to `j(α + 1)`
    have h7 : Φ β ∈ J.j (succ α) := h6 ▸ cls_mem_j_of (h5 β hβ f hf)
    have h8 : IsOrd (J.j (succ α)) :=
      (up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) J ![succ α]).2 hα.succ
    obtain ⟨g, rfl, hg⟩ := TowerUF.exists_cls_eq J (h8.trans hu h7)
    rcases h4 β hβ f g hf hg with ⟨γ, hγ, h9⟩ | h9
    · exact ⟨γ, hγ, hc γ (hα.succ.trans hγ hβ) g h9⟩
    · exact (h9 (h6 ▸ hu)).elim
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨g, hg, h7⟩ := hΦ γ (hα.succ.trans hγ hβ)
    rw [← h6, ← h7]
    exact h2 β hβ γ hγ f g hf hg

end UltClasses

open UltClasses

theorem fnS_fn {N f : V} (hf : f ∈ fnS (condQ l) N) : dom f ∈ condQ l ∧ IsFn f (dom f) :=
  ⟨(mem_fnS.1 hf).1, (mem_fnS.1 hf).2.1⟩

/-- Each condition of `ℚ_{<l}` belongs to `ℚ_{<δ}` for some good Woodin cardinal `δ`. -/
theorem exists_goodWd_condQ (hl : IsLimWoodin l) (hb : b ∈ condQ l) {a : V} (ha : a ∈ condQ l) :
    ∃ δ, GoodWd l b δ ∧ a ∈ condQ δ := by
  have ha' := mem_condQ.1 ha
  obtain ⟨δ, h3, hg⟩ := exists_goodWd hl (mem_condQ.1 hb).1 ((mem_Vs hl.1.1).1 ha'.1)
  exact ⟨δ, hg, mem_condQ.2 ⟨(mem_Vs hg.isLim.1).2 h3, ha'.2⟩⟩

namespace IsPair

variable {H G : V → Prop} {F E : V → V → Prop} (h : IsPair l α b H G F E)

include h in
theorem gUp_condQ (hl : IsOrd l) {δ a c : V} (hδ : δ ∈ l) (ha : a ∈ condQ δ) (hc : c ∈ condQ δ)
    (hac : Pr a c) (haG : G a) : G c :=
  h.gUp a (condQ_sub hl hδ ha) c (condQ_sub hl hδ hc) hac haG

/-- **Part (a).** The filter `G ∩ ℚ_{<δ}` is `V`-generic. -/
def genAt (hl : IsOrd l) {δ : V} (hδ : IsLim δ) (hg : GoodWd l b δ) : Generic (towerQ δ hδ) where
  carrier := {a | a ∈ condQ δ ∧ G a}
  mem_P ha := ha.1
  up := fun {a c} ha hac => by
    obtain ⟨-, h1, h2⟩ := le_towerRel.1 hac
    exact ⟨h1, h.gUp_condQ hl hg.1 ha.1 h1 h2 ha.2⟩
  dir := fun {a c} ha hc => by
    obtain ⟨d, h1, ⟨h2, h3⟩, h4⟩ := h.gDir δ hg.1 hg a ha.1 c hc.1 ha.2 hc.2
    exact ⟨d, ⟨h1, h4⟩, le_towerRel.2 ⟨h1, ha.1, h2⟩, le_towerRel.2 ⟨h1, hc.1, h3⟩⟩
  meets := fun D hD => by
    obtain ⟨d, h1, h2⟩ := h.gGen δ hg.1 hg (D ∩ condQ δ) (fun d hd => (mem_inter.1 hd).2) fun a ha => by
      obtain ⟨d, h1, h2⟩ := hD a ha
      obtain ⟨h3, -, h4⟩ := le_towerRel.1 h2
      exact ⟨d, mem_inter.2 ⟨h1, h3⟩, h4⟩
    exact ⟨d, (mem_inter.1 h1).1, (mem_inter.1 h1).2, h2⟩

theorem mem_genAt (hl : IsOrd l) {δ : V} (hδ : IsLim δ) (hg : GoodWd l b δ) {a : V} :
    a ∈ h.genAt hl hδ hg ↔ a ∈ condQ δ ∧ G a := Iff.rfl

/-- The ultrafilter on the tower `ℚ_{<l}`. -/
def uf (hl : IsLimWoodin l) (hb : b ∈ condQ l) : TowerUF V where
  J := {a | a ∈ condQ l ∧ G a}
  exists_mem := ⟨b, hb, h.gb⟩
  empty_notMem h0 := by
    obtain ⟨x, hx⟩ := (mem_condQ.1 h0.1).2.1.nonempty
    exact notMem_empty x hx
  dir a c ha hc := by
    obtain ⟨δ, d, hg, h1, h2, h3, h4⟩ := h.dir hl hb ha.1 hc.1 ha.2 hc.2
    exact ⟨d, ⟨condQ_sub hl.1.1 hg.1 h1, h4⟩, h2, h3⟩
  ultra a ha D := by
    obtain ⟨δ, hg, h1⟩ := exists_goodWd_condQ hl hb ha.1
    obtain ⟨d, h2, h3, h4⟩ := ((h.genAt hl.1.1 hg.isLim hg).uf (.countable hg.isLim)).ultra a ⟨h1, ha.2⟩ D
    exact ⟨d, ⟨condQ_sub hl.1.1 hg.1 h2.1, h2.2⟩, h3, h4⟩

theorem mem_uf (hl : IsLimWoodin l) (hb : b ∈ condQ l) {a : V} :
    a ∈ (h.uf hl hb).J ↔ a ∈ condQ l ∧ G a := Iff.rfl

variable (hl : IsLimWoodin l) (hb : b ∈ condQ l)

/-- A function on a member of the filter, as a function of the ultrapower. -/
def fnc {f : V} (hf : dom f ∈ condQ l ∧ IsFn f (dom f)) (hG : G (dom f)) : (h.uf hl hb).Fnc :=
  ⟨f, dom f, ⟨hf.1, hG⟩, hf.2⟩

theorem fnc_val {f : V} (hf : dom f ∈ condQ l ∧ IsFn f (dom f)) (hG : G (dom f)) :
    (h.fnc hl hb hf hG).val = f := rfl

theorem val_mem_fnS {N : V} {f : (h.uf hl hb).Fnc} (hf : ∀ x, x ∈ dom f.val → app f.val x ∈ N) :
    f.val ∈ fnS (condQ l) N ∧ G (dom f.val) :=
  ⟨mem_fnS.2 ⟨f.dm_mem.1, f.isFn, hf⟩, f.dm_mem.2⟩

/-! ### Part (b): the well-founded part -/

/-- The classes of the functions that represent the ordinals up to `α` in the relation `F` form an
initial segment of the ordinals of the ultrapower. -/
theorem exists_initial (hα : IsOrd α) : ∃ Φ : V → (h.uf hl hb).Ult,
    (∀ β, β ∈ succ α → ∀ f : (h.uf hl hb).Fnc, f.val ∈ Fords l α ∧ F β f.val →
      (h.uf hl hb).cls f = Φ β) ∧
    ∀ β, β ∈ succ α → ∀ u, u ∈ Φ β ↔ ∃ γ, γ ∈ β ∧ u = Φ γ := by
  refine exists_initial_of hα (F := fun β f => f.val ∈ Fords l α ∧ F β f.val) (fun β hβ => ?_)
    (fun β hβ γ hγ f g hf hg => ?_) (fun β hβ f g hf hg => ?_) (fun β hβ f g hf hg => ?_)
    fun β _ f hf => (mem_fnS.1 hf.1).2.2
  · obtain ⟨f, hf, hF⟩ := h.fEx β hβ
    exact ⟨h.fnc hl hb (fnS_fn hf) (h.fDom β hβ f hf hF), hf, hF⟩
  · obtain ⟨c, hc, h4, h5⟩ := h.fMem β hβ γ hγ f.val hf.1 g.val hg.1 hf.2 hg.2
    exact cls_mem_iff.2 ⟨c, ⟨hc, h5⟩, h4⟩
  · obtain ⟨c, hc, h3, h4⟩ := h.fEq β hβ f.val hf.1 g.val hg.1 hf.2 hg.2
    exact cls_eq_iff.2 ⟨c, ⟨hc, h4⟩, h3⟩
  · obtain ⟨h1, h2⟩ := h.val_mem_fnS hl hb hg
    rcases h.fInit β hβ f.val hf.1 g.val h1 hf.2 h2 with ⟨γ, hγ, hF'⟩ | ⟨c, hc, h4, h5⟩
    · exact .inl ⟨γ, hγ, h1, hF'⟩
    · exact .inr (cls_notMem_of ⟨hc, h5⟩ h4)

end IsPair

/-! ### The filters that are given by a set of an outer model -/

section Outer

variable {U : Type u} [L.Structure U] [IsZF U] (i : EndEmb V U) {R : U}
  (h : IsPair l α b (fun p => i (aH p) ∈ R) (fun a => i (aG a) ∈ R) (fun β f => i (aF β f) ∈ R)
    fun f t => i (aE f t) ∈ R)
  (hl : IsLimWoodin l) (hb : b ∈ condQ l)

theorem map_aG (c : V) : i (aG c) = aG (i c) := by
  rw [aG, aG, i.map_opair, i.map_succ, i.map_empty]

theorem map_aF (β f : V) : i (aF β f) = aF (i β) (i f) := by
  rw [aF, aF, i.map_opair, i.map_opair, i.map_succ, i.map_succ, i.map_empty]

/-- **Part (b).** The ordinal `α` is in the well-founded part of the ultrapower. -/
theorem IsPair.hasInitial (hα : IsOrd α) : ∃ Φ, HasInitial (h.uf hl hb) i α Φ := by
  obtain ⟨Φ, h1, h2⟩ := h.exists_initial hl hb hα
  refine ⟨Φ, h2, fun S => ?_⟩
  -- the triples `⟨c, f, f'⟩` with equal values on `c`
  let T : V := sep (prod (condQ l) (prod S (Fords l α))) fun z => KEq (pfst z) (pfst (psnd z)) (psnd (psnd z))
  have hT : ∀ c f f', opair c (opair f f') ∈ T ↔ (c ∈ condQ l ∧ f ∈ S ∧ f' ∈ Fords l α) ∧ KEq c f f' :=
    fun c f f' => by
      rw [mem_sep (by unfold KEq; prove_def)]
      simp only [opair_mem_prod, pfst_opair, psnd_opair]
  let g : U := sep (prod (i S) (i (succ α))) fun z => ∃ f', aF (psnd z) f' ∈ R ∧
    ∃ c, aG c ∈ R ∧ opair c (opair (pfst z) f') ∈ i T
  refine ⟨g, fun f hfS β hβ => ?_⟩
  have hg : opair (i f.val) (i β) ∈ g ↔ ∃ f', aF (i β) f' ∈ R ∧
      ∃ c, aG c ∈ R ∧ opair c (opair (i f.val) f') ∈ i T := by
    rw [mem_sep (by unfold aF aG; prove_def), opair_mem_prod, pfst_opair, psnd_opair]
    exact and_iff_right ⟨i.mem_iff.2 hfS, i.mem_iff.2 hβ⟩
  rw [hg]
  constructor
  · rintro ⟨f', h3, c, h4, h5⟩
    obtain ⟨c, z, h6, rfl, h7⟩ := i.opair_mem.1 h5
    obtain ⟨y, f', rfl, h8, rfl⟩ := i.opair_eq h7.symm
    rw [← i.inj h8] at h6
    obtain ⟨⟨h9, -, h10⟩, h11⟩ := (hT _ _ _).1 h6
    rw [← map_aF] at h3
    rw [← map_aG] at h4
    rw [← h1 β hβ (h.fnc hl hb (fnS_fn h10) (h.fDom β hβ f' h10 h3)) ⟨h10, h3⟩]
    exact cls_eq_iff.2 ⟨c, ⟨h9, h4⟩, h11⟩
  · intro h3
    obtain ⟨f', hf', hF⟩ := h.fEx β hβ
    rw [← h1 β hβ (h.fnc hl hb (fnS_fn hf') (h.fDom β hβ f' hf' hF)) ⟨hf', hF⟩] at h3
    obtain ⟨c, hc, h4⟩ := cls_eq_iff.1 h3
    refine ⟨i f', by rw [← map_aF]; exact hF, i c, by rw [← map_aG]; exact hc.2, ?_⟩
    rw [← i.map_opair, ← i.map_opair, i.mem_iff]
    exact (hT _ _ _).2 ⟨⟨hc.1, hfS, hf'⟩, h4⟩

/-! ### The reals of the ultrapower -/

omit [IsZF U] in
/-- The reals of the ultrapower are the classes of the functions with reals as values. -/
theorem IsPair.cls_mem_Rl {f : V} (hf : f ∈ Freals l) (hG : i (aG (dom f)) ∈ R) :
    (h.uf hl hb).cls (h.fnc hl hb (fnS_fn hf) hG) ∈ Rl (h.uf hl hb).Ult := by
  rw [← TowerUF.j_Rl']
  exact cls_mem_j_of (mem_fnS.1 hf).2.2

omit [IsZF U] in
theorem IsPair.app_cls {f n m : V} (hf : f ∈ Freals l) (hG : i (aG (dom f)) ∈ R) :
    app ((h.uf hl hb).cls (h.fnc hl hb (fnS_fn hf) hG)) ((h.uf hl hb).j n) = (h.uf hl hb).j m ↔
      ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m := TowerUF.app_cls_iff _

include h hl hb in
/-- A function of `V` with reals as values and domain in the filter represents a real of `U`. -/
theorem IsPair.exists_real {f : V} (hf : f ∈ Freals l) (hG : i (aG (dom f)) ∈ R) :
    ∃ x, x ∈ Rl U ∧ ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
      (opair (i n) (i m) ∈ x ↔ ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m) := by
  let x : U := sep (prod omega omega) fun z => ∃ c, aG c ∈ R ∧ opair c (opair (i f) z) ∈ i (valS l)
  have hx : ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
      (opair (i n) (i m) ∈ x ↔ ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m) := fun n m hn hm => by
    rw [mem_sep (by unfold aG; prove_def), opair_mem_prod,
      and_iff_right ⟨i.mem_omega_iff.2 hn, i.mem_omega_iff.2 hm⟩]
    constructor
    · rintro ⟨c, h1, h2⟩
      obtain ⟨c, z, h3, rfl, h4⟩ := i.opair_mem.1 h2
      rw [← i.map_opair, ← i.map_opair] at h4
      rw [← i.inj h4] at h3
      obtain ⟨⟨h5, -⟩, h6⟩ := mem_valS.1 h3
      exact ⟨c, ⟨h5, by rw [map_aG]; exact h1⟩, h6⟩
    · rintro ⟨c, ⟨h1, h2⟩, h3⟩
      refine ⟨i c, by rw [← map_aG]; exact h2, ?_⟩
      rw [← i.map_opair, ← i.map_opair, ← i.map_opair, i.mem_iff]
      exact mem_valS.2 ⟨⟨h1, hf, hn, hm⟩, h3⟩
  refine ⟨x, mem_Rl.2 ⟨fun z hz => ((mem_sep (by unfold aG; prove_def)).1 hz).1, fun n hn => ?_⟩, hx⟩
  rw [← i.map_omega] at hn
  obtain ⟨n, hn', rfl⟩ := i.mem_map.1 hn
  obtain ⟨t, ht, hE⟩ := h.eEx f hf hG
  obtain ⟨m, hm, c, hc, -, -, ⟨h1, -⟩, h2, -⟩ := h.eVal f hf t ht n hn' hE
  refine ⟨i m, (hx n m hn' hm).2 ⟨c, ⟨hc, h2⟩, h1⟩, fun k hk => ?_⟩
  have h3 := (opair_mem_prod.1 ((mem_sep (by unfold aG; prove_def)).1 hk).1).2
  rw [← i.map_omega] at h3
  obtain ⟨k, hk', rfl⟩ := i.mem_map.1 h3
  obtain ⟨c', ⟨hc', h4⟩, h5⟩ := (hx n k hn' hk').1 hk
  rw [h.kVal_unique hl hb hc hc' h2 h4 h1 h5]

/-- The real `x` of `U` is the class of `f` if and only if it has the values of `f`. -/
theorem IsPair.realOf_iff {f : V} (hf : f ∈ Freals l) (hG : i (aG (dom f)) ∈ R) {x : U} :
    RealOf (h.uf hl hb) i ((h.uf hl hb).cls (h.fnc hl hb (fnS_fn hf) hG)) x ↔ x ∈ Rl U ∧
      ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
        (opair (i n) (i m) ∈ x ↔ ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m) := by
  refine (and_iff_right (h.cls_mem_Rl i hl hb hf hG)).trans (and_congr_right fun hx =>
    forall_congr' fun n => forall_congr' fun m => imp_congr_right fun hn => imp_congr_right fun hm => ?_)
  rw [h.app_cls i hl hb hf hG, (mem_Rl.1 hx).opair_mem_iff (i.mem_omega_iff.2 hn), eq_comm]

/-- Each real of the ultrapower is a real of `U`. -/
theorem IsPair.exists_realOf {d : (h.uf hl hb).Ult} (hd : d ∈ Rl (h.uf hl hb).Ult) :
    ∃ x, RealOf (h.uf hl hb) i d x := by
  rw [← TowerUF.j_Rl'] at hd
  obtain ⟨f', rfl, hf'⟩ := TowerUF.exists_cls_eq _ hd
  obtain ⟨f, hf, hG, rfl⟩ : ∃ (f : V) (hf : f ∈ Freals l) (hG : i (aG (dom f)) ∈ R),
      h.fnc hl hb (fnS_fn hf) hG = f' :=
    ⟨f'.val, (h.val_mem_fnS hl hb hf').1, (h.val_mem_fnS hl hb hf').2, rfl⟩
  obtain ⟨x, hx, h1⟩ := h.exists_real i hl hb hf hG
  exact ⟨x, (h.realOf_iff i hl hb hf hG).2 ⟨hx, h1⟩⟩

/-- The reals of the ultrapower are the reals that are represented by functions of `V`. -/
theorem IsPair.exists_realOf_iff {x : U} (hx : x ∈ Rl U) :
    (∃ d, RealOf (h.uf hl hb) i d x) ↔ ∃ f, f ∈ Freals l ∧ ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
      (opair (i n) (i m) ∈ x ↔ ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m) := by
  constructor
  · rintro ⟨d, hd⟩
    have h1 := hd.1
    rw [← TowerUF.j_Rl'] at h1
    obtain ⟨f', rfl, hf'⟩ := TowerUF.exists_cls_eq _ h1
    obtain ⟨f, hf, hG, rfl⟩ : ∃ (f : V) (hf : f ∈ Freals l) (hG : i (aG (dom f)) ∈ R),
        h.fnc hl hb (fnS_fn hf) hG = f' :=
      ⟨f'.val, (h.val_mem_fnS hl hb hf').1, (h.val_mem_fnS hl hb hf').2, rfl⟩
    exact ⟨f, hf, ((h.realOf_iff i hl hb hf hG).1 hd).2⟩
  · rintro ⟨f, hf, h1⟩
    have hx' := mem_Rl.1 hx
    have hG : i (aG (dom f)) ∈ R := by
      have h3 := hx'.opair_app_mem empty_mem_omega
      have h4 : app x ∅ ∈ i omega := by rw [i.map_omega]; exact hx'.app_mem empty_mem_omega
      obtain ⟨m, hm, h4⟩ := i.mem_map.1 h4
      rw [h4] at h3
      obtain ⟨c, ⟨hc, h5⟩, h6⟩ := (h1 ∅ m empty_mem_omega hm).1 (by rw [i.map_empty]; exact h3)
      exact h.gUp c hc _ (dom_mem_of_fnS hf) h6.1 h5
    exact ⟨_, (h.realOf_iff i hl hb hf hG).2 ⟨hx, h1⟩⟩

end Outer

/-! ### Lemma 7.6 without the clauses on `Hom*` -/

/-- **The ultrafilter on the tower.** Lemma 7.6 without the clauses on `Hom*`: in a generic
extension of `V[H]` there is an ultrafilter on `ℚ_{<l}` that contains `b`, whose restrictions to the
towers at the successor Woodin cardinals above `rk ⋃b` are generic, such that `α` is in the
well-founded part of the ultrapower and the reals of the ultrapower are the elements of `ℝ*`. -/
theorem exists_tower_ultrafilter [Countable V] (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hα : IsOrd α)
    (hb : b ∈ condQ l) :
    ∃ (ℍ : ForcingNotion H.Ext) (K : Generic ℍ) (g : K.Ext) (G : TowerUF V),
      let i : EndEmb V K.Ext := K.chkEmb.comp H.chkEmb
      (∀ a, a ∈ G.J ↔ a ∈ condQ l ∧ i a ∈ g) ∧ b ∈ G.J ∧
      (∀ δ (hδ : IsLim δ), δ ∈ l → IsSuccWoodin δ → sUnion b ∈ Vs δ →
        ∃ J : Generic (towerQ δ hδ), ∀ a, a ∈ J ↔ a ∈ G.J ∧ a ∈ condQ δ) ∧
      (∃ F, HasInitial G i α F) ∧
      (∀ d, d ∈ Rl G.Ult → ∃ x, RealOf G i d x) ∧
      ∀ x, x ∈ Rl K.Ext → ((∃ d, RealOf G i d x) ↔ ∃ y, y ∈ Rstar H ∧ x = K.chkEmb y) := by
  obtain ⟨ℍ, K, R, h, h1⟩ := exists_pair hl hα hb H
  refine ⟨ℍ, K, sep (K.chkEmb (H.chkEmb (condQ l))) (fun a => aG a ∈ R), h.uf hl hb, fun a => ?_,
    ⟨hb, h.gb⟩, fun δ hδ hδl hδ' hbδ => ⟨h.genAt hl.1.1 hδ ⟨hδl, hδ', hbδ⟩, fun a => ?_⟩,
    h.hasInitial _ hl hb hα, fun d hd => h.exists_realOf _ hl hb hd, fun x hx => ?_⟩
  · rw [mem_sep (by unfold aG; prove_def)]
    change _ ∧ (K.chkEmb.comp H.chkEmb) (aG a) ∈ R ↔ _
    rw [map_aG]
    exact and_congr_right fun ha => (and_iff_right (K.chkEmb.mem_iff.2 (H.chkEmb.mem_iff.2 ha))).symm
  · exact ⟨fun ha => ⟨⟨condQ_sub hl.1.1 hδl ha.1, ha.2⟩, ha.1⟩, fun ha => ⟨ha.2, ha.1.2⟩⟩
  · rw [h.exists_realOf_iff _ hl hb hx, ← h1 x hx, K.chkEmb.mem_map]

end DerivedModel
