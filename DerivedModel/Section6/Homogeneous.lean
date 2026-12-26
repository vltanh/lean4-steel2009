module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section6.Absorption

/-!
# Homogeneity of collapses

* `IsHomogP ℙ`: for every condition `p` and every generic extension `V[G]` by `ℙ` there is a generic
  filter `G'` with `p ∈ G'` and an isomorphism of `V[G']` with `V[G]` over `V`.
* `IsAut ℙ f`, `IsWkHomog ℙ`: the automorphisms of `ℙ`, and the usual definition of a weakly
  homogeneous poset by automorphisms. `IsWkHomog.isHomogP`: such a poset is homogeneous.
* `IsFinFun ℙ`: the conditions of `ℙ` are functions, ordered by reverse inclusion, and they are
  closed under subsets and under the modification of a condition along another one.
  `IsFinFun.isHomogP`: such a poset is homogeneous, by a change of the generic function on the
  domain of a condition.
* `isHomogP_colOm`, `isHomogP_levyCol`: the collapses `Col(ω, κ)` and `Col(ω, <δ)` are homogeneous.
* `IsHomogP.exists_ground`: a subset of a set of `V` that is definable in `V[G]` from elements of
  `V` belongs to `V`, if `ℙ` is homogeneous.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-- The poset `ℙ` is homogeneous: each condition belongs to a generic filter with the same extension
as a given one, up to an isomorphism over `V`. -/
def IsHomogP [IsZF V] (ℙ : ForcingNotion V) : Prop := ∀ (G : Generic ℙ) (p : V), p ∈ ℙ.P →
  ∃ (G' : Generic ℙ) (e : G'.Ext ≃[L] G.Ext), p ∈ G' ∧ ∀ x, e (G'.chkEmb x) = G.chkEmb x

/-- Two generic filters, each of which belongs to the extension by the other one, have isomorphic
extensions. -/
theorem exists_equiv_of_isImg [IsZFC V] {ℙ ℚ : ForcingNotion V} {G : Generic ℙ} {G' : Generic ℚ}
    {s : G.Ext} {t : G'.Ext} (hs : IsImg G.chkEmb G' s) (ht : IsImg G'.chkEmb G t) :
    ∃ e : G'.Ext ≃[L] G.Ext, ∀ x, e (G'.chkEmb x) = G.chkEmb x := by
  let E := IsImg.emb hs
  have h1 : E t = G.gen := SetModel.ext fun u => by
    rw [IsImg.push hs ht u, G.mem_gen]; rfl
  have hsurj : Function.Surjective E := fun y => by
    obtain ⟨a, rfl⟩ := G.val_surjective y
    refine ⟨ev t (G'.chkEmb a), ?_⟩
    rw [E.map_ev, h1, IsImg.emb_chk hs, G.ev_gen]
  exact ⟨equivOfMem (Equiv.ofBijective E ⟨E.inj, hsurj⟩) fun x y => E.mem_iff, IsImg.emb_chk hs⟩

/-! ### Automorphisms -/

/-- The function `f ∈ V` is an automorphism of the poset `ℙ`. -/
structure IsAut [IsZF V] (ℙ : ForcingNotion V) (f : V) : Prop where
  func : IsFunc f ℙ.P ℙ.P
  surj : ∀ q, q ∈ ℙ.P → ∃ p, p ∈ ℙ.P ∧ app f p = q
  le_iff : ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P → (Le ℙ.P ℙ.R (app f p) (app f q) ↔ Le ℙ.P ℙ.R p q)

/-- The poset `ℙ` is weakly homogeneous: for all conditions `p` and `q` some automorphism maps `p`
to a condition that is compatible with `q`. -/
def IsWkHomog [IsZF V] (ℙ : ForcingNotion V) : Prop := ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P →
  ∃ f, IsAut ℙ f ∧ ∃ r, Le ℙ.P ℙ.R r (app f p) ∧ Le ℙ.P ℙ.R r q

/-- The preimage of a generic filter under an automorphism. -/
noncomputable def IsAut.pre [IsZF V] {ℙ : ForcingNotion V} {f : V} (h : IsAut ℙ f) (G : Generic ℙ) :
    Generic ℙ where
  carrier := {p | p ∈ ℙ.P ∧ app f p ∈ G}
  mem_P h := h.1
  up := fun ⟨h1, h2⟩ h3 => ⟨h3.2.1, G.up h2 ((h.le_iff _ _ h1 h3.2.1).2 h3)⟩
  dir := by
    rintro p q ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨r, hr, h5, h6⟩ := G.dir h2 h4
    obtain ⟨r, hr', rfl⟩ := h.surj r (G.mem_P hr)
    exact ⟨r, ⟨hr', hr⟩, (h.le_iff _ _ hr' h1).1 h5, (h.le_iff _ _ hr' h3).1 h6⟩
  meets D hD := by
    have hs : ∀ z, z ∈ sep D (fun d => d ∈ ℙ.P) ↔ z ∈ D ∧ z ∈ ℙ.P := fun z => by rw [mem_sep]
    have hm : ∀ z, z ∈ repl (sep D fun d => d ∈ ℙ.P) (fun d => app f d) ↔
        ∃ d, (d ∈ D ∧ d ∈ ℙ.P) ∧ z = app f d := fun z => by
      rw [mem_repl]; simp only [hs]
    obtain ⟨d, hd, hdG⟩ := G.meets (repl (sep D fun d => d ∈ ℙ.P) fun d => app f d) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := h.surj q hq
      obtain ⟨d, hd, h1⟩ := hD p hp
      exact ⟨_, (hm _).2 ⟨d, ⟨hd, h1.1⟩, rfl⟩, (h.le_iff _ _ h1.1 hp).2 h1⟩
    obtain ⟨d, ⟨h1, h2⟩, rfl⟩ := (hm d).1 hd
    exact ⟨d, h1, h2, hdG⟩

theorem IsAut.mem_pre [IsZF V] {ℙ : ForcingNotion V} {f : V} (h : IsAut ℙ f) {G : Generic ℙ} {p : V} :
    p ∈ h.pre G ↔ p ∈ ℙ.P ∧ app f p ∈ G := Iff.rfl

/-- A weakly homogeneous poset is homogeneous. -/
theorem IsWkHomog.isHomogP [IsZFC V] {ℙ : ForcingNotion V} (h : IsWkHomog ℙ) : IsHomogP ℙ :=
    fun G p hp => by
  obtain ⟨q₀, hq₀⟩ := G.exists_mem
  have hd : DP fun c : Fin 1 → V => (fun r => ∃ f, IsAut ℙ f ∧ Le ℙ.P ℙ.R r (app f p)) (c 0) := by
    have : ∀ f, IsAut ℙ f ↔ IsFunc f ℙ.P ℙ.P ∧ (∀ q, q ∈ ℙ.P → ∃ p, p ∈ ℙ.P ∧ app f p = q) ∧
        ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P → (Le ℙ.P ℙ.R (app f p) (app f q) ↔ Le ℙ.P ℙ.R p q) := fun f =>
      ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    simp only [this]
    prove_def
  obtain ⟨r, hr, -, f, hf, h1⟩ := G.meets_below
      (D := fun r => ∃ f, IsAut ℙ f ∧ Le ℙ.P ℙ.R r (app f p)) hd hq₀ fun q hq => by
    obtain ⟨f, hf, r, h1, h2⟩ := h p q hp hq.1
    exact ⟨r, h2, f, hf, h1⟩
  have hs : IsImg G.chkEmb (hf.pre G) (sep (G.chkEmb ℙ.P) fun r => app (G.chkEmb f) r ∈ G.gen) := by
    intro w
    rw [mem_sep]
    constructor
    · rintro ⟨h2, h3⟩
      obtain ⟨q, hq, rfl⟩ := G.chkEmb.mem_map.1 h2
      rw [← G.chkEmb.map_app] at h3
      exact ⟨q, ⟨hq, G.chk_mem_gen.1 h3⟩, rfl⟩
    · rintro ⟨q, ⟨h2, h3⟩, rfl⟩
      exact ⟨G.chkEmb.mem_iff.2 h2, by rw [← G.chkEmb.map_app]; exact G.chk_mem_gen.2 h3⟩
  have ht : IsImg (hf.pre G).chkEmb G
      (repl (hf.pre G).gen fun r => app ((hf.pre G).chkEmb f) r) := by
    intro w
    rw [mem_repl]
    constructor
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨q, hq, rfl⟩ := (hf.pre G).mem_gen.1 hq'
      exact ⟨app f q, hq.2, ((hf.pre G).chkEmb.map_app f q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p', hp', rfl⟩ := hf.surj q (G.mem_P hq)
      exact ⟨_, (hf.pre G).chk_mem_gen.2 ⟨hp', hq⟩, (hf.pre G).chkEmb.map_app f p'⟩
  obtain ⟨e, he⟩ := exists_equiv_of_isImg hs ht
  exact ⟨_, e, ⟨hp, G.up hr h1⟩, he⟩

/-! ### Modification of a condition -/

section Mod

variable [IsZF V] {p q u a b : V}

/-- The function `q` changed to `p` on the domain of `p`. -/
noncomputable def mdf (p q : V) : V := p ∪ sep q fun z => pfst z ∉ dom p

@[defn] protected theorem DT.mdf {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => mdf (f c) (g c) := by unfold DerivedModel.mdf; prove_def

theorem mem_mdf {z : V} : z ∈ mdf p q ↔ z ∈ p ∨ z ∈ q ∧ pfst z ∉ dom p := by
  rw [mdf, mem_union, mem_sep]

theorem subset_mdf : p ⊆ mdf p q := fun _ h => mem_mdf.2 (.inl h)

theorem mdf_mono {q' : V} (h : q ⊆ q') : mdf p q ⊆ mdf p q' := fun z hz =>
  mem_mdf.2 ((mem_mdf.1 hz).imp id fun ⟨h1, h2⟩ => ⟨h z h1, h2⟩)

/-- The pairs of a function: every element is a pair, and the values are unique. -/
def IsFnl (p : V) : Prop := (∀ z, z ∈ p → ∃ a b, z = opair a b) ∧
  ∀ a b c, opair a b ∈ p → opair a c ∈ p → b = c

/-- A modification along `p` is undone by the modification along `u`, if `u ⊆ q` has the domain of
`p`. -/
theorem mdf_mdf (hq : IsFnl q) (hp : IsFnl p) (hu : dom u = dom p) (huq : u ⊆ q) :
    mdf u (mdf p q) = q := by
  refine SetModel.ext fun z => ?_
  rw [mem_mdf, mem_mdf, hu]
  constructor
  · rintro (h | ⟨h | h, h1⟩)
    · exact huq z h
    · obtain ⟨a, b, rfl⟩ := hp.1 z h
      exact (h1 (by rw [pfst_opair]; exact mem_dom.2 ⟨b, h⟩)).elim
    · exact h.1
  · intro h
    by_cases h1 : pfst z ∈ dom p
    · obtain ⟨a, b, rfl⟩ := hq.1 z h
      rw [pfst_opair, ← hu] at h1
      obtain ⟨c, hc⟩ := mem_dom.1 h1
      exact .inl (hq.2 a b c h (huq _ hc) ▸ hc)
    · exact .inr ⟨.inr ⟨h, h1⟩, h1⟩

theorem _root_.SetModel.EndEmb.map_mdf {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) (p q : W) : e (mdf p q) = mdf (e p) (e q) := by
  unfold mdf
  rw [e.map_union, e.map_sep (P' := fun z => pfst z ∉ dom (e p)) fun z _ => by
    rw [← e.map_pfst, ← e.map_dom, e.mem_iff] ]

/-- The conditions of `ℙ` are functions, ordered by reverse inclusion. The set of the conditions is
closed under subsets and under modifications. -/
structure IsFinFun (ℙ : ForcingNotion V) : Prop where
  le_iff : ∀ q p, Le ℙ.P ℙ.R q p ↔ q ∈ ℙ.P ∧ p ∈ ℙ.P ∧ p ⊆ q
  fnl : ∀ p, p ∈ ℙ.P → IsFnl p
  sub : ∀ p q, p ∈ ℙ.P → q ⊆ p → q ∈ ℙ.P
  mod : ∀ p q, p ∈ ℙ.P → q ∈ ℙ.P → mdf p q ∈ ℙ.P

end Mod

namespace IsFinFun

variable [IsZF V] {ℙ : ForcingNotion V} (h : IsFinFun ℙ) (G : Generic ℙ) {p u : V}

include h

/-- A generic filter contains a condition with a given domain. -/
theorem exists_dom_eq (hp : p ∈ ℙ.P) : ∃ u, u ∈ G ∧ dom u = dom p := by
  obtain ⟨q₀, hq₀⟩ := G.exists_mem
  obtain ⟨r, hr, -, h1⟩ := G.meets_below (D := fun r => dom p ⊆ dom r) (by prove_def) hq₀
    fun q hq => ⟨mdf q p, (h.le_iff _ _).2 ⟨h.mod q p hq.1 hp, hq.1, subset_mdf⟩, fun a ha => by
      by_cases h1 : a ∈ dom q
      · obtain ⟨b, hb⟩ := mem_dom.1 h1
        exact mem_dom.2 ⟨b, subset_mdf _ hb⟩
      · obtain ⟨b, hb⟩ := mem_dom.1 ha
        exact mem_dom.2 ⟨b, mem_mdf.2 (.inr ⟨hb, by rwa [pfst_opair]⟩)⟩⟩
  have hs : sep r (fun z => pfst z ∈ dom p) ⊆ r := fun z hz => ((mem_sep).1 hz).1
  refine ⟨sep r fun z => pfst z ∈ dom p, G.up hr ((h.le_iff _ _).2
    ⟨G.mem_P hr, h.sub r _ (G.mem_P hr) hs, hs⟩), SetModel.ext fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := mem_dom.1 ha
    have := ((mem_sep).1 hb).2
    rwa [pfst_opair] at this
  · intro ha
    obtain ⟨b, hb⟩ := mem_dom.1 (h1 a ha)
    exact mem_dom.2 ⟨b, (mem_sep).2 ⟨hb, by rwa [pfst_opair]⟩⟩

/-- Two members of a filter have a common extension in it. -/
theorem exists_sup {q r : V} (hq : q ∈ G) (hr : r ∈ G) : ∃ s, s ∈ G ∧ q ⊆ s ∧ r ⊆ s := by
  obtain ⟨s, hs, h1, h2⟩ := G.dir hq hr
  exact ⟨s, hs, ((h.le_iff _ _).1 h1).2.2, ((h.le_iff _ _).1 h2).2.2⟩

/-- The generic filter that is changed to `p` on the domain of `p`. -/
noncomputable def modG (hp : p ∈ ℙ.P) (hu : u ∈ G) (hup : dom u = dom p) : Generic ℙ where
  carrier := {r | r ∈ ℙ.P ∧ ∃ q, q ∈ G ∧ r ⊆ mdf p q}
  mem_P h := h.1
  up := fun ⟨_, q, hq, h1⟩ h2 => by
    obtain ⟨-, h3, h4⟩ := (h.le_iff _ _).1 h2
    exact ⟨h3, q, hq, fun z hz => h1 z (h4 z hz)⟩
  dir := by
    rintro r r' ⟨h1, q, hq, h2⟩ ⟨h1', q', hq', h2'⟩
    obtain ⟨s, hs, h3, h4⟩ := h.exists_sup G hq hq'
    have h5 := h.mod p s hp (G.mem_P hs)
    exact ⟨mdf p s, ⟨h5, s, hs, Subset.refl _⟩,
      (h.le_iff _ _).2 ⟨h5, h1, Subset.trans h2 (mdf_mono h3)⟩,
      (h.le_iff _ _).2 ⟨h5, h1', Subset.trans h2' (mdf_mono h4)⟩⟩
  meets D hD := by
    obtain ⟨r, hr, -, d, hd, hdP, h1⟩ := G.meets_below
      (D := fun r => ∃ d, d ∈ D ∧ d ∈ ℙ.P ∧ d ⊆ mdf p r) (by prove_def) hu fun q hq => by
        obtain ⟨hq1, hu1, huq⟩ := (h.le_iff _ _).1 hq
        obtain ⟨d, hd, h1⟩ := hD (mdf p q) (h.mod p q hp hq1)
        obtain ⟨h2, -, h3⟩ := (h.le_iff _ _).1 h1
        have h4 : q ⊆ mdf u d := by
          have := mdf_mono (p := u) h3
          rwa [mdf_mdf (h.fnl q hq1) (h.fnl p hp) hup huq] at this
        refine ⟨mdf u d, (h.le_iff _ _).2 ⟨h.mod u d hu1 h2, hq1, h4⟩, d, hd, h2, ?_⟩
        rw [mdf_mdf (h.fnl d h2) (h.fnl u hu1) hup.symm (Subset.trans subset_mdf h3)]
        exact Subset.refl _
    exact ⟨d, hd, hdP, r, hr, h1⟩

theorem mem_modG {hp : p ∈ ℙ.P} {hu : u ∈ G} {hup : dom u = dom p} {r : V} :
    r ∈ h.modG G hp hu hup ↔ r ∈ ℙ.P ∧ ∃ q, q ∈ G ∧ r ⊆ mdf p q := Iff.rfl

/-- The filter `G` is obtained from its modification by the inverse modification. -/
theorem mem_iff_modG {hp : p ∈ ℙ.P} {hu : u ∈ G} {hup : dom u = dom p} {r : V} :
    r ∈ G ↔ r ∈ ℙ.P ∧ ∃ q, q ∈ h.modG G hp hu hup ∧ r ⊆ mdf u q := by
  constructor
  · intro hr
    obtain ⟨s, hs, h1, h2⟩ := h.exists_sup G hr hu
    refine ⟨G.mem_P hr, mdf p s, ⟨h.mod p s hp (G.mem_P hs), s, hs, Subset.refl _⟩, ?_⟩
    rwa [mdf_mdf (h.fnl s (G.mem_P hs)) (h.fnl p hp) hup h2]
  · rintro ⟨hr, q, ⟨-, q₀, hq₀, h1⟩, h2⟩
    obtain ⟨s, hs, h3, h4⟩ := h.exists_sup G hq₀ hu
    refine G.up hs ((h.le_iff _ _).2 ⟨G.mem_P hs, hr, Subset.trans h2 ?_⟩)
    have := mdf_mono (p := u) (Subset.trans h1 (mdf_mono h3))
    rwa [mdf_mdf (h.fnl s (G.mem_P hs)) (h.fnl p hp) hup h4] at this

omit h in
/-- The set of a filter that is defined from another one by a modification. -/
theorem isImg_mod {G G' : Generic ℙ} (hG : ∀ r, r ∈ G' ↔ r ∈ ℙ.P ∧ ∃ q, q ∈ G ∧ r ⊆ mdf p q) :
    IsImg G.chkEmb G' (sep (G.chkEmb ℙ.P) fun r => ∃ q, q ∈ G.gen ∧ r ⊆ mdf (G.chkEmb p) q) := by
  intro w
  rw [mem_sep]
  constructor
  · rintro ⟨h1, q, hq, h2⟩
    obtain ⟨r, hr, rfl⟩ := G.chkEmb.mem_map.1 h1
    obtain ⟨q, hq', rfl⟩ := G.mem_gen.1 hq
    change _ ⊆ mdf (G.chkEmb p) (G.chkEmb q) at h2
    rw [← G.chkEmb.map_mdf, G.chkEmb.subset_iff] at h2
    exact ⟨r, (hG r).2 ⟨hr, q, hq', h2⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨h1, q, hq, h2⟩ := (hG r).1 hr
    refine ⟨G.chkEmb.mem_iff.2 h1, G.chkEmb q, G.chk_mem_gen.2 hq, ?_⟩
    rw [← G.chkEmb.map_mdf, G.chkEmb.subset_iff]
    exact h2

end IsFinFun

/-- A poset of functions that is closed under modifications is homogeneous. -/
theorem IsFinFun.isHomogP [IsZFC V] {ℙ : ForcingNotion V} (h : IsFinFun ℙ) : IsHomogP ℙ :=
    fun G p hp => by
  obtain ⟨u, hu, hup⟩ := h.exists_dom_eq G hp
  obtain ⟨e, he⟩ := exists_equiv_of_isImg (G := G) (G' := h.modG G hp hu hup)
    (isImg_mod fun r => h.mem_modG G) (isImg_mod fun r => h.mem_iff_modG G)
  exact ⟨_, e, (h.mem_modG G).2 ⟨hp, u, hu, subset_mdf⟩, he⟩

/-! ### The collapses -/

section Collapse

variable [IsZF V] {κ δ p q X : V}

theorem isFnl_mdf (hp : IsFnl p) (hq : IsFnl q) : IsFnl (mdf p q) := by
  refine ⟨fun z hz => (mem_mdf.1 hz).elim (hp.1 z) fun h => hq.1 z h.1, fun a b c hb hc => ?_⟩
  have key : ∀ b, opair a b ∈ mdf p q → opair a b ∈ p ∨ opair a b ∈ q ∧ a ∉ dom p := fun b hb => by
    have := mem_mdf.1 hb
    rwa [pfst_opair] at this
  rcases key b hb with h1 | ⟨h1, h1'⟩ <;> rcases key c hc with h2 | ⟨h2, h2'⟩
  · exact hp.2 a b c h1 h2
  · exact (h2' (mem_dom.2 ⟨b, h1⟩)).elim
  · exact (h1' (mem_dom.2 ⟨c, h2⟩)).elim
  · exact hq.2 a b c h1 h2

theorem mdf_mem_fins (hp : p ∈ fins X) (hq : q ∈ fins X) : mdf p q ∈ fins X :=
  union_mem_fins hp (fins_of_subset hq fun _ hz => ((mem_sep).1 hz).1)

theorem isFinFun_colOm (κ : V) : IsFinFun (colOm κ) where
  le_iff _ _ := le_omR
  fnl p hp := ⟨fun z hz => by
    obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (fins_subset (mem_omP.1 hp).1 z hz)
    exact ⟨a, b, h⟩, (mem_omP.1 hp).2⟩
  sub p q hp h := mem_omP.2 ⟨fins_of_subset (mem_omP.1 hp).1 h,
    fun m a b h1 h2 => (mem_omP.1 hp).2 m a b (h _ h1) (h _ h2)⟩
  mod p q hp hq := by
    have hf : ∀ r, r ∈ omP κ → IsFnl r := fun r hr => ⟨fun z hz => by
      obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (fins_subset (mem_omP.1 hr).1 z hz)
      exact ⟨a, b, h⟩, (mem_omP.1 hr).2⟩
    exact mem_omP.2 ⟨mdf_mem_fins (mem_omP.1 hp).1 (mem_omP.1 hq).1, (isFnl_mdf (hf p hp) (hf q hq)).2⟩

theorem isFinFun_levyCol (δ : V) : IsFinFun (levyCol δ) := by
  have hf : ∀ r, r ∈ colP δ → IsFnl r := fun r hr => ⟨fun z hz => by
    obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (fins_subset (mem_colP.1 hr).1 z hz)
    exact ⟨a, b, h⟩, (mem_colP.1 hr).2.1⟩
  refine ⟨fun _ _ => le_colR, hf, fun p q hp h => ?_, fun p q hp hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
    exact mem_colP.2 ⟨fins_of_subset h1 h, fun z β γ hb hc => h2 z β γ (h _ hb) (h _ hc),
      fun α n β hb => h3 α n β (h _ hb)⟩
  · refine mem_colP.2 ⟨mdf_mem_fins (mem_colP.1 hp).1 (mem_colP.1 hq).1,
      (isFnl_mdf (hf p hp) (hf q hq)).2, fun α n β h => ?_⟩
    exact (mem_mdf.1 h).elim ((mem_colP.1 hp).2.2 α n β) fun h => (mem_colP.1 hq).2.2 α n β h.1

end Collapse

theorem isHomogP_colOm [IsZFC V] (κ : V) : IsHomogP (colOm κ) := (isFinFun_colOm κ).isHomogP

theorem isHomogP_levyCol [IsZFC V] (δ : V) : IsHomogP (levyCol δ) := (isFinFun_levyCol δ).isHomogP

/-! ### Definable subsets of the ground model -/

/-- **Homogeneity and definability.** Let `ℙ` be homogeneous. If a subset `x ∈ V[G]` of a set
`a ∈ V` is definable in `V[G]` from elements of `V`, then `x` belongs to `V`. -/
theorem IsHomogP.exists_ground [Countable V] [IsZFC V] {ℙ : ForcingNotion V} (hh : IsHomogP ℙ)
    (G : Generic ℙ) {n : ℕ} {Q : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop} (hQ : UP.{u} Q)
    (v : Fin n → V) (a : V) {x : G.Ext} (hx : x ⊆ G.chkEmb a)
    (h : ∀ w, w ∈ a → (G.chkEmb w ∈ x ↔
      Q ⟨G.Ext⟩ (Fin.cons (G.chkEmb w) fun i => G.chkEmb (v i)))) : ∃ y, x = G.chkEmb y := by
  let F : V → Prop := fun w => ∃ p, p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H →
    Q ⟨H.Ext⟩ fun i => H.val ((Fin.cons (chk w) fun i => chk (v i) : Fin (n + 1) → V) i)
  have hF : DP fun c : Fin 1 → V => F (c 0) := by
    refine .ex ?_
    have := DP.subst (UP.forced ℙ hQ) (t := fun i (c : Fin 2 → V) =>
      (Fin.cons (c 1) (Fin.cons (chk (c 0)) fun i => chk (v i)) : Fin (n + 2) → V) i) fun i => by
        refine Fin.cases (.var _) (fun i => ?_) i
        refine Fin.cases ?_ (fun i => .const _) i
        exact .chk (.var _)
    exact this
  have hval : ∀ (H : Generic ℙ) w, (fun i => H.val ((Fin.cons (chk w) fun i => chk (v i) :
      Fin (n + 1) → V) i)) = Fin.cons (H.chkEmb w) fun i => H.chkEmb (v i) := fun H w =>
    funext fun i => by refine Fin.cases rfl (fun i => rfl) i
  refine ⟨sep a F, SetModel.ext fun u => ?_⟩
  rw [G.chkEmb.mem_map]
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := G.chkEmb.mem_map.1 (hx u hu)
    obtain ⟨p, hp, h1⟩ := hQ.exists_forced G (Fin.cons (chk w) fun i => chk (v i))
      (by rw [hval]; exact (h w hw).1 hu)
    exact ⟨w, (mem_sep hF).2 ⟨hw, p, G.mem_P hp, h1⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwa, p, hp, h1⟩ := (mem_sep hF).1 hw
    obtain ⟨G', e, hp', he⟩ := hh G p hp
    have h2 := h1 G' hp'
    rw [hval] at h2
    have h3 := (UP.iff_equiv hQ e _).2 h2
    refine (h w hwa).2 ?_
    convert h3 using 1
    refine funext fun i => Fin.cases ?_ (fun i => ?_) i
    · exact (he w).symm
    · exact (he (v i)).symm

end DerivedModel
