module

public import DerivedModel.Section5.TreeProductionAtomic

/-!
# Forcing over transitive sets

`SetGen m N j P R g`: the set `N` is transitive, `j : N → V` is `Σ_m`-elementary, and `g` is an
`N`-generic filter on the poset `(P, R)` of `N`.

* `SetGen.exists_mem`, `SetGen.dir`, `SetGen.up`, `SetGen.meets_below`: the properties of the
  filter.
* `SetGen.ev_eq_iff`, `SetGen.ev_mem_iff`: the truth lemma for the atomic formulas.
* `SetGen.isTrans_ext`: the extension `N[g]` is transitive.
* `SetGen.isPoset_image`, `SetGen.le_iff`: the image of the poset under `j`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Names

variable {V : Type u} [L.Structure V] [IsZF V] {P R g a u : V}

/-- The elements of the value of a name, for a nonempty set `g ⊆ P`. -/
theorem mem_ev_iff (hg : g ⊆ P) (hne : ∃ p, p ∈ g) :
    u ∈ ev g a ↔ ∃ c s, NE P a c s ∧ s ∈ g ∧ u = ev g c := by
  by_cases h1 : ∃ x, a = chk x
  · obtain ⟨x, rfl⟩ := h1
    rw [ev_chk]
    constructor
    · intro hu
      obtain ⟨s, hs⟩ := hne
      exact ⟨chk u, s, NE_chk.2 ⟨hg _ hs, u, hu, rfl⟩, hs, by simp⟩
    · rintro ⟨c, s, h, -, rfl⟩
      obtain ⟨-, y, hy, rfl⟩ := NE_chk.1 h
      simpa using hy
  by_cases h2 : ∃ x, a = nm x
  · obtain ⟨τ, rfl⟩ := h2
    rw [mem_ev_nm]
    exact exists_congr fun c => exists_congr fun s =>
      ⟨fun ⟨hs, h, h'⟩ => ⟨NE_nm.2 ⟨hg _ hs, h⟩, hs, h'⟩, fun ⟨h, hs, h'⟩ => ⟨hs, (NE_nm.1 h).2, h'⟩⟩
  · rw [ev_of_ne (fun x h => h1 ⟨x, h⟩) fun x h => h2 ⟨x, h⟩]
    refine iff_of_false (notMem_empty u) ?_
    rintro ⟨c, s, ⟨-, ⟨τ, h, -⟩ | ⟨x, -, h, -⟩⟩, -⟩
    · exact h2 ⟨τ, h⟩
    · exact h1 ⟨x, h⟩

end Names

/-- The set `N` is transitive, `j : N → V` is `Σ_m`-elementary, and `g` is an `N`-generic filter on
the poset `(P, R)` of `N`. -/
structure SetGen {V : Type u} [L.Structure V] [IsZF V] (m : ℕ) (N j P R g : V) : Prop where
  trans : IsTrans N
  elem : SigmaElem m N j
  memP : P ∈ N
  memR : R ∈ N
  poset : IsPoset P R
  gen : IsGenOver N P R g

namespace SetGen

section Basic

variable {V : Type u} [L.Structure V] [IsZF V] {m : ℕ} {N j P R g : V} (h : SetGen m N j P R g)
  (hm : 1 ≤ m)

include h

theorem of_le {k : ℕ} (hk : k ≤ m) : SetGen k N j P R g :=
  ⟨h.trans, h.elem.of_le hk, h.memP, h.memR, h.poset, h.gen⟩

theorem mem_P {p : V} (hp : p ∈ g) : p ∈ P := h.gen.1 _ hp

theorem mem_N {p : V} (hp : p ∈ P) : p ∈ N := h.trans _ h.memP _ hp

theorem up {p q : V} (hp : p ∈ g) (hq : Le P R p q) : q ∈ g := h.gen.2.1 _ _ hp hq

theorem dir {p q : V} (hp : p ∈ g) (hq : q ∈ g) : ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q :=
  h.gen.2.2.1 _ _ hp hq

theorem exists_mem : ∃ p, p ∈ g := by
  obtain ⟨d, -, hd⟩ := h.gen.2.2.2 P h.memP fun p hp => ⟨p, hp, h.poset.refl hp⟩
  exact ⟨d, hd⟩

theorem mem_ev {a u : V} : u ∈ ev g a ↔ ∃ c s, NE P a c s ∧ s ∈ g ∧ u = ev g c :=
  mem_ev_iff h.gen.1 h.exists_mem

include hm

theorem el_mem {a : V} (ha : a ∈ N) : el a ∈ N :=
  (h.elem.s1t hm h.trans (f := fun _ c => el (c 0)) (S1T.el (.var 0)) (c := ![a]) fun i => by
    fin_cases i; exact ha).1

theorem ne_mem {a c s : V} (ha : a ∈ N) (hc : NE P a c s) : c ∈ N :=
  h.trans _ (h.el_mem hm ha) _ (DerivedModel.mem_el hc)

/-- The filter meets the sets of `N` that are dense below one of its elements. -/
theorem meets_below {D p : V} (hD : D ∈ N) (hp : p ∈ g)
    (hd : ∀ q, Le P R q p → ∃ d, d ∈ D ∧ Le P R d q) : ∃ d, d ∈ D ∧ d ∈ g := by
  have h1 : S1T fun (A : ZModel.{u}) (c : Fin 4 → A) =>
      sep (c 0) fun r => r ∈ c 2 ∨ ∀ s, s ∈ c 0 → Le (c 0) (c 1) s r → ¬ Le (c 0) (c 1) s (c 3) := by
    prove_s1
  have h2 := (h.elem.s1t hm h.trans h1 (c := ![P, R, D, p]) fun i => by
    fin_cases i
    exacts [h.memP, h.memR, hD, h.mem_N (h.mem_P hp)]).1
  change sep P (fun r => r ∈ D ∨ ∀ s, s ∈ P → Le P R s r → ¬ Le P R s p) ∈ N at h2
  obtain ⟨d, hd1, hd2⟩ := h.gen.2.2.2 _ h2 fun q hq => by
    by_cases h3 : ∀ s, s ∈ P → Le P R s q → ¬ Le P R s p
    · exact ⟨q, (mem_sep).2 ⟨hq, .inr h3⟩, h.poset.refl hq⟩
    · push Not at h3
      obtain ⟨s, -, h4, h5⟩ := h3
      obtain ⟨d, h6, h7⟩ := hd s h5
      exact ⟨d, (mem_sep).2 ⟨h7.1, .inl h6⟩, h.poset.trans h7 h4⟩
  obtain ⟨-, h3 | h3⟩ := (mem_sep).1 hd1
  · exact ⟨d, h3, hd2⟩
  · obtain ⟨r, hr, h4, h5⟩ := h.dir hd2 hp
    exact (h3 r h4.1 h4 h5).elim

/-- The filter meets the set of the conditions that are matched. -/
theorem exists_match {a b p c s : V} (hb : b ∈ N) (hc : c ∈ N) (hp : p ∈ g) (hs : s ∈ g)
    (hac : NE P a c s) (hM : Match P R (FEq P R) p a b) :
    ∃ d t r, NE P b d t ∧ t ∈ g ∧ r ∈ g ∧ FEq P R r c d := by
  have h1 : S1T fun (A : ZModel.{u}) (e : Fin 4 → A) =>
      sep (e 0) fun r => ∃ d, d ∈ el (e 2) ∧ ∃ t, t ∈ e 0 ∧ NE (e 0) (e 2) d t ∧ Le (e 0) (e 1) r t ∧
        FEq (e 0) (e 1) r (e 3) d := by prove_s1
  have h2 := (h.elem.s1t hm h.trans h1 (c := ![P, R, b, c]) fun i => by
    fin_cases i
    exacts [h.memP, h.memR, hb, hc]).1
  change sep P (fun r => ∃ d, d ∈ el b ∧ ∃ t, t ∈ P ∧ NE P b d t ∧ Le P R r t ∧ FEq P R r c d) ∈ N at h2
  obtain ⟨q, hq, h3, h4⟩ := h.dir hp hs
  obtain ⟨r, hr, hr'⟩ := h.meets_below hm h2 hq fun q' hq' => by
    obtain ⟨r, d, t, h5, h6, h7, h8⟩ := hM c s q' hac (h.poset.trans hq' h3) (h.poset.trans hq' h4)
    exact ⟨r, (mem_sep).2 ⟨h5.1, d, DerivedModel.mem_el h6, t, h6.1, h6, h7, h8⟩, h5⟩
  obtain ⟨-, d, -, t, -, h5, h6, h7⟩ := (mem_sep).1 hr
  exact ⟨d, t, r, h5, h.up hr' h6, hr', h7⟩

/-- **The truth lemma for equations**, over a transitive set. -/
theorem ev_eq_iff {a b : V} (ha : a ∈ N) (hb : b ∈ N) :
    ev g a = ev g b ↔ ∃ p, p ∈ g ∧ FEq P R p a b := by
  constructor
  · -- the conditions that decide the equation
    refine name_induction (P := P) (Q := fun a => ∀ b, a ∈ N → b ∈ N → ev g a = ev g b →
      ∃ p, p ∈ g ∧ FEq P R p a b) (by prove_def) (fun a ih b ha hb hab => ?_) a b ha hb
    have h1 : S1T fun (A : ZModel.{u}) (e : Fin 4 → A) => sep (e 0) fun p =>
        FEq (e 0) (e 1) p (e 2) (e 3) ∨
        (∃ c, c ∈ el (e 2) ∧ ∃ s, s ∈ e 0 ∧ NE (e 0) (e 2) c s ∧ Le (e 0) (e 1) p s ∧
          ∀ r, r ∈ e 0 → Le (e 0) (e 1) r p → ∀ d, d ∈ el (e 3) → ∀ t, t ∈ e 0 → NE (e 0) (e 3) d t →
            Le (e 0) (e 1) r t → ¬ FEq (e 0) (e 1) r c d) ∨
        ∃ c, c ∈ el (e 3) ∧ ∃ s, s ∈ e 0 ∧ NE (e 0) (e 3) c s ∧ Le (e 0) (e 1) p s ∧
          ∀ r, r ∈ e 0 → Le (e 0) (e 1) r p → ∀ d, d ∈ el (e 2) → ∀ t, t ∈ e 0 → NE (e 0) (e 2) d t →
            Le (e 0) (e 1) r t → ¬ FEq (e 0) (e 1) r d c := by prove_s1
    have h2 := (h.elem.s1t hm h.trans h1 (c := ![P, R, a, b]) fun i => by
      fin_cases i
      exacts [h.memP, h.memR, ha, hb]).1
    change sep P (fun p => FEq P R p a b ∨
      (∃ c, c ∈ el a ∧ ∃ s, s ∈ P ∧ NE P a c s ∧ Le P R p s ∧ ∀ r, r ∈ P → Le P R r p →
        ∀ d, d ∈ el b → ∀ t, t ∈ P → NE P b d t → Le P R r t → ¬ FEq P R r c d) ∨
      ∃ c, c ∈ el b ∧ ∃ s, s ∈ P ∧ NE P b c s ∧ Le P R p s ∧ ∀ r, r ∈ P → Le P R r p →
        ∀ d, d ∈ el a → ∀ t, t ∈ P → NE P a d t → Le P R r t → ¬ FEq P R r d c) ∈ N at h2
    obtain ⟨p, hp, hpg⟩ := h.gen.2.2.2 _ h2 fun p hp => by
      by_contra hn
      push Not at hn
      refine hn p ((mem_sep).2 ⟨hp, .inl ?_⟩) (h.poset.refl hp)
      refine Bisim.fEq (E := fun r c d => FEq P R r c d ∨ Le P R r p ∧ c = a ∧ d = b) (by prove_def)
        ?_ (.inr ⟨h.poset.refl hp, rfl, rfl⟩)
      rintro r c d (h3 | ⟨h3, rfl, rfl⟩)
      · obtain ⟨h4, h5, h6⟩ := fEq_bisim P R r c d h3
        exact ⟨h4, h5.mono fun _ _ _ => .inl, h6.mono fun _ _ _ => .inl⟩
      · refine ⟨h3.1, fun x s q hx hq hqs => ?_, fun x s q hx hq hqs => ?_⟩
        · by_contra h4
          push Not at h4
          refine hn q ((mem_sep).2 ⟨hq.1, .inr (.inl ⟨x, DerivedModel.mem_el hx, s, hx.1, hx, hqs,
            fun r' _ hr' d' _ t _ hd' ht h5 => (h4 r' d' t hr' hd' ht).1 h5⟩)⟩) (h.poset.trans hq h3)
        · by_contra h4
          push Not at h4
          refine hn q ((mem_sep).2 ⟨hq.1, .inr (.inr ⟨x, DerivedModel.mem_el hx, s, hx.1, hx, hqs,
            fun r' _ hr' d' _ t _ hd' ht h5 => (h4 r' d' t hr' hd' ht).1 h5⟩)⟩) (h.poset.trans hq h3)
    obtain ⟨-, h3 | ⟨c, -, s, -, hc, hps, h3⟩ | ⟨c, -, s, -, hc, hps, h3⟩⟩ := (mem_sep).1 hp
    · exact ⟨p, hpg, h3⟩
    · have h4 : ev g c ∈ ev g b := hab ▸ h.mem_ev.2 ⟨c, s, hc, h.up hpg hps, rfl⟩
      obtain ⟨d, t, hd, ht, h5⟩ := h.mem_ev.1 h4
      obtain ⟨p', hp', h6⟩ := ih c s hc d (h.ne_mem hm ha hc) (h.ne_mem hm hb hd) h5
      obtain ⟨q, hq, h7, h8⟩ := h.dir hpg hp'
      obtain ⟨r, -, h9, h10⟩ := h.dir hq ht
      exact (h3 r h9.1 (h.poset.trans h9 h7) d (DerivedModel.mem_el hd) t hd.1 hd h10
        (h6.mono h.poset (h.poset.trans h9 h8))).elim
    · have h4 : ev g c ∈ ev g a := hab ▸ h.mem_ev.2 ⟨c, s, hc, h.up hpg hps, rfl⟩
      obtain ⟨d, t, hd, ht, h5⟩ := h.mem_ev.1 h4
      obtain ⟨p', hp', h6⟩ := ih d t hd c (h.ne_mem hm ha hd) (h.ne_mem hm hb hc) h5.symm
      obtain ⟨q, hq, h7, h8⟩ := h.dir hpg hp'
      obtain ⟨r, -, h9, h10⟩ := h.dir hq ht
      exact (h3 r h9.1 (h.poset.trans h9 h7) d (DerivedModel.mem_el hd) t hd.1 hd h10
        (h6.mono h.poset (h.poset.trans h9 h8))).elim
  · refine name_induction (P := P) (Q := fun a => ∀ b, a ∈ N → b ∈ N → (∃ p, p ∈ g ∧ FEq P R p a b) →
      ev g a = ev g b) (by prove_def) (fun a ih b ha hb ⟨p, hp, h1⟩ => ?_) a b ha hb
    refine SetModel.ext fun u => ?_
    rw [h.mem_ev, h.mem_ev]
    constructor
    · rintro ⟨c, s, hc, hs, rfl⟩
      obtain ⟨d, t, r, hd, ht, hr, h2⟩ := h.exists_match hm hb (h.ne_mem hm ha hc) hp hs hc
        (fEq_bisim P R p a b h1).2.1
      exact ⟨d, t, hd, ht, ih c s hc d (h.ne_mem hm ha hc) (h.ne_mem hm hb hd) ⟨r, hr, h2⟩⟩
    · rintro ⟨c, s, hc, hs, rfl⟩
      obtain ⟨d, t, r, hd, ht, hr, h2⟩ := h.exists_match hm ha (h.ne_mem hm hb hc) hp hs hc
        (fEq_bisim P R p b a h1.symm).2.1
      exact ⟨d, t, hd, ht, (ih d t hd c (h.ne_mem hm ha hd) (h.ne_mem hm hb hc) ⟨r, hr, h2.symm⟩).symm⟩

/-- **The truth lemma for the membership**, over a transitive set. -/
theorem ev_mem_iff {a b : V} (ha : a ∈ N) (hb : b ∈ N) :
    ev g a ∈ ev g b ↔ ∃ p, p ∈ g ∧ FMem P R p a b := by
  constructor
  · intro h1
    obtain ⟨c, s, hc, hs, h2⟩ := h.mem_ev.1 h1
    obtain ⟨p, hp, h3⟩ := (h.ev_eq_iff hm ha (h.ne_mem hm hb hc)).1 h2
    obtain ⟨q, hq, h4, h5⟩ := h.dir hp hs
    exact ⟨q, hq, h4.1, fun r hr => ⟨r, c, s, h.poset.refl hr.1, hc, h.poset.trans hr h5,
      h3.mono h.poset (h.poset.trans hr h4)⟩⟩
  · rintro ⟨p, hp, -, h1⟩
    have h2 : S1T fun (A : ZModel.{u}) (e : Fin 4 → A) =>
        sep (e 0) fun r => ∃ d, d ∈ el (e 2) ∧ ∃ t, t ∈ e 0 ∧ NE (e 0) (e 2) d t ∧ Le (e 0) (e 1) r t ∧
          FEq (e 0) (e 1) r (e 3) d := by prove_s1
    have h3 := (h.elem.s1t hm h.trans h2 (c := ![P, R, b, a]) fun i => by
      fin_cases i
      exacts [h.memP, h.memR, hb, ha]).1
    change sep P (fun r => ∃ d, d ∈ el b ∧ ∃ t, t ∈ P ∧ NE P b d t ∧ Le P R r t ∧ FEq P R r a d) ∈ N at h3
    obtain ⟨r, hr, hr'⟩ := h.meets_below hm h3 hp fun q hq => by
      obtain ⟨r, d, t, h5, h6, h7, h8⟩ := h1 q hq
      exact ⟨r, (mem_sep).2 ⟨h5.1, d, DerivedModel.mem_el h6, t, h6.1, h6, h7, h8⟩, h5⟩
    obtain ⟨-, d, -, t, -, h5, h6, h7⟩ := (mem_sep).1 hr
    exact h.mem_ev.2 ⟨d, t, h5, h.up hr' h6, (h.ev_eq_iff hm ha (h.ne_mem hm hb h5)).2 ⟨r, hr', h7⟩⟩

/-- The extension of a transitive set is transitive. -/
theorem isTrans_ext : IsTrans (repl N (ev g)) := fun x hx y hy => by
  obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hx
  obtain ⟨c, s, hc, -, rfl⟩ := h.mem_ev.1 hy
  exact (mem_repl).2 ⟨c, h.ne_mem hm ha hc, rfl⟩

theorem app_mem_iff {x y : V} (hx : x ∈ N) (hy : y ∈ N) : app j x ∈ app j y ↔ x ∈ y :=
  h.elem.d1 hm h.trans (P := fun A (c : Fin 2 → A) => c 0 ∈ c 1) (by prove_s1) (c := ![x, y])
    fun i => by fin_cases i <;> assumption

theorem mem_image {p : V} (hp : p ∈ P) : app j p ∈ app j P :=
  (h.app_mem_iff hm (h.mem_N hp) h.memP).2 hp

theorem le_iff {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    Le (app j P) (app j R) (app j p) (app j q) ↔ Le P R p q :=
  h.elem.d1 hm h.trans (P := fun A (c : Fin 4 → A) => Le (c 0) (c 1) (c 2) (c 3)) (by prove_s1)
    (c := ![P, R, p, q]) fun i => by
      fin_cases i
      exacts [h.memP, h.memR, h.mem_N hp, h.mem_N hq]

/-- The image of the poset is a poset. -/
theorem isPoset_image : IsPoset (app j P) (app j R) :=
  (h.elem.d1 hm h.trans (P := fun A (c : Fin 2 → A) => IsPoset (c 0) (c 1)) (by prove_s1)
    (c := ![P, R]) fun i => by
      fin_cases i
      exacts [h.memP, h.memR]).2 h.poset

end Basic

end SetGen

end DerivedModel
