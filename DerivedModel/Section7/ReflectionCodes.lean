module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section2.MeasureLemmas

/-!
# Codes of hereditarily countable sets by reals

A hereditarily countable set `u` is given by a function `f` from `ω` onto a transitive set `t` with
`f(0) = u`, and `f` is determined by the relation `{(m, n) : f(m) ∈ f(n)}` on `ω`, by Mostowski's
collapsing theorem. The relation is given by three reals `z`, `p`, `q`: it is the set of the pairs
`(p(i), q(i))` with `z(i) = 0`.

* `HCode z p q u`: the reals `z`, `p`, `q` code the set `u`.
* `exists_hCode`: every hereditarily countable set has a code. `HCode.unique`, `HCode.isHC`.
* `HCode.map`: codes are preserved by end embeddings.
* `HCode.exists_eq`: a transitive submodel that contains the code of a set contains the set.
* `d0_hCode₀`: the relation is given by a `Δ₀` formula with witnesses in the hereditarily countable
  sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {z p q u u' f t : V}

/-- The function `f` maps `ω` onto the transitive set `t`, `f(0) = u`, and the reals `z`, `p`, `q`
give the relation `{(m, n) : f(m) ∈ f(n)}`. -/
def HCode₀ (z p q u f t : V) : Prop := IsFunc f omega t ∧ IsTrans t ∧
  (∀ a, a ∈ t → ∃ n, n ∈ (omega : V) ∧ a = app f n) ∧ u = app f ∅ ∧
    ∀ m, m ∈ (omega : V) → ∀ n, n ∈ (omega : V) → (app f m ∈ app f n ↔
      ∃ i, i ∈ (omega : V) ∧ ∅ = app z i ∧ m = app p i ∧ n = app q i)

/-- The reals `z`, `p`, `q` code the set `u`. -/
def HCode (z p q u : V) : Prop :=
  (z ∈ Rl V ∧ p ∈ Rl V ∧ q ∈ Rl V) ∧ ∃ f t, HCode₀ z p q u f t

/-- The relation is given by a `Δ₀` formula, with the parameter `ω`. -/
theorem d0_hCode₀ : D0.{u} fun _ (c : Fin 7 → _) =>
    c 6 = omega ∧ HCode₀ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  have hv : ∀ i : Fin 7, Vr.{u} fun A (c : Fin 7 → A) => c i := fun i => ⟨i, fun _ _ => rfl⟩
  have h0 : D0.{u} fun _ (c : Fin 7 → _) => ∀ a, a ∈ c 5 → ∀ b, b ∈ a → b ∈ c 5 := by prove_d0
  have h1 : D0.{u} fun _ (c : Fin 7 → _) => ∀ a, a ∈ c 5 → ∃ n, n ∈ c 6 ∧ a = app (c 4) n := by
    prove_d0
  have h2 : D0.{u} fun _ (c : Fin 7 → _) => ∃ o, o ∈ c 6 ∧ (∀ x, x ∈ o → ¬ x = x) ∧ c 3 = app (c 4) o := by
    prove_d0
  have h3 : D0.{u} fun _ (c : Fin 7 → _) => ∀ m, m ∈ c 6 → ∀ n, n ∈ c 6 → (app (c 4) m ∈ app (c 4) n ↔
        ∃ i, i ∈ c 6 ∧ (∃ o, o ∈ c 6 ∧ (∀ x, x ∈ o → ¬ x = x) ∧ o = app (c 0) i) ∧ m = app (c 1) i ∧
          n = app (c 2) i) := by prove_d0
  have h := D0.and (D0.isOmega (hv 6)) (.and (.isFunc (hv 4) (hv 6) (hv 5)) (.and h0 (.and h1 (.and h2 h3))))
  refine h.congr fun A c => and_congr_right fun h6 => ?_
  have h4 : ∀ P : A → Prop, (∃ o, o ∈ (omega : A) ∧ (∀ x, x ∈ o → ¬ True) ∧ P o) ↔ P ∅ := fun P =>
    ⟨fun ⟨o, _, h, h'⟩ => eq_empty_iff.2 (fun x hx => h x hx trivial) ▸ h',
      fun h => ⟨∅, empty_mem_omega, fun x hx => (notMem_empty x hx).elim, h⟩⟩
  rw [h6]
  simp only [h4]
  rfl

theorem HCode₀.map_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) {z p q u f t : W} :
    HCode₀ (e z) (e p) (e q) (e u) (e f) (e t) ↔ HCode₀ z p q u f t := by
  have h := d0_hCode₀.{u}.endEmb e ![z, p, q, u, f, t, omega]
  have h1 : (omega : U) = omega ∧ HCode₀ (e z) (e p) (e q) (e u) (e f) (e t) ↔
      (omega : W) = omega ∧ HCode₀ z p q u f t := by
    refine Iff.trans ?_ h
    change _ ↔ e omega = omega ∧ _
    rw [e.map_omega]; rfl
  simpa using h1

/-- Codes are preserved by end embeddings. -/
theorem HCode.map {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    {z p q u : W} (h : HCode z p q u) : HCode (e z) (e p) (e q) (e u) :=
  let ⟨⟨h1, h2, h3⟩, f, t, h⟩ := h
  ⟨⟨e.mem_Rl_iff.2 h1, e.mem_Rl_iff.2 h2, e.mem_Rl_iff.2 h3⟩, e f, e t, (HCode₀.map_iff e).2 h⟩

theorem HCode₀.isHC (h : HCode₀ z p q u f t) : IsHC u := by
  obtain ⟨h1, h2, h3, rfl, -⟩ := h
  have h4 : app f ∅ ∈ t := h1.app_mem empty_mem_omega
  exact LeC.trans (leC_of_subset (tc_subset h2 (h2 _ h4)))
    (leC_of_surj_ord isOrd_omega (F := app f) fun b hb => let ⟨n, hn, h⟩ := h3 b hb; ⟨n, hn, h.symm⟩)

theorem HCode.isHC (h : HCode z p q u) : IsHC u := let ⟨_, _, _, h⟩ := h; h.isHC

/-- The function `f` is the collapse of the relation that the reals give. -/
theorem HCode₀.eq_collapse (h : HCode₀ z p q u f t) {c : V}
    (hc : ∀ n, n ∈ (omega : V) → ∀ y, y ∈ app c n ↔ ∃ m, m ∈ (omega : V) ∧
      (∃ i, i ∈ (omega : V) ∧ ∅ = app z i ∧ m = app p i ∧ n = app q i) ∧ y = app c m) :
    ∀ n, n ∈ (omega : V) → app c n = app f n := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  have key : ∀ a, ∀ n, n ∈ (omega : V) → app f n = a → app c n = a := fun a => by
    refine mem_induction (P := fun a => ∀ n, n ∈ (omega : V) → app f n = a → app c n = a)
      (by prove_def) (fun a ih n hn ha => ?_) a
    refine SetModel.ext fun y => ?_
    rw [hc n hn]
    constructor
    · rintro ⟨m, hm, h6, rfl⟩
      have h7 := (h5 m hm n hn).2 h6
      rw [ha] at h7
      rw [ih _ h7 m hm rfl]; exact h7
    · intro hy
      obtain ⟨m, hm, rfl⟩ := h3 y (h2 _ (ha ▸ h1.app_mem hn) y hy)
      exact ⟨m, hm, (h5 m hm n hn).1 (ha ▸ hy), (ih _ hy m hm rfl).symm⟩
  exact fun n hn => key _ n hn rfl

/-- The value of a code is unique. -/
theorem HCode.unique (h : HCode z p q u) (h' : HCode z p q u') : u = u' := by
  obtain ⟨-, f, t, h⟩ := h
  obtain ⟨-, f', t', h'⟩ := h'
  have h1 := h.eq_collapse (c := f') fun n hn y => by
    constructor
    · intro hy
      obtain ⟨m, hm, rfl⟩ := h'.2.2.1 y (h'.2.1 _ (h'.1.app_mem hn) y hy)
      exact ⟨m, hm, (h'.2.2.2.2 m hm n hn).1 hy, rfl⟩
    · rintro ⟨m, hm, h2, rfl⟩
      exact (h'.2.2.2.2 m hm n hn).2 h2
  rw [h.2.2.2.1, h'.2.2.2.1, h1 _ empty_mem_omega]

/-- **Every hereditarily countable set has a code.** -/
theorem exists_hCode (hu : IsHC u) : ∃ z p q, HCode z p q u := by
  let t : V := tc (upair u u)
  have ht : IsTrans t := isTrans_tc _
  have hut : u ∈ t := subset_tc _ _ (by simp)
  have htc : t ≼ᶜ omega := by
    have h1 : t ⊆ upair u u ∪ tc u := tc_subset (fun y hy w hw => by
      rcases mem_union.1 hy with hy | hy
      · rw [mem_upair, or_self] at hy
        exact mem_union.2 (.inr (subset_tc _ _ (hy ▸ hw)))
      · exact mem_union.2 (.inr (isTrans_tc u y hy w hw))) fun y hy => mem_union.2 (.inl hy)
    exact LeC.trans (leC_of_subset h1) (union_leC_omega (singleton_leC_omega u) hu)
  obtain ⟨g, hg, hg1, hg2⟩ := exists_enum_omega u htc
  obtain ⟨f, hf, hf0, hf1⟩ := exists_rec_omega u (T := fun k _ => app g k) (by prove_def)
  have hft : ∀ n, n ∈ (omega : V) → app f n ∈ t := fun n hn => by
    rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
    · rwa [hf0]
    · rw [hf1 k hk]
      rcases hg1 k hk with h | h
      · exact h
      · rwa [h]
  obtain ⟨e, he, he'⟩ := exists_enum_pairs (V := V)
  classical
  let F : V → V := fun i => if app f (pfst (app e i)) ∈ app f (psnd (app e i)) then ∅ else succ ∅
  have hF : DT fun c : Fin 1 → V => F (c 0) := DT.ite (by prove_def) (by prove_def) (by prove_def)
  have he1 : ∀ i, i ∈ (omega : V) → pfst (app e i) ∈ (omega : V) ∧ psnd (app e i) ∈ (omega : V) :=
    fun i hi => by
      obtain ⟨a, b, ha, hb, h⟩ := mem_prod.1 (he.app_mem hi)
      rw [h, pfst_opair, psnd_opair]; exact ⟨ha, hb⟩
  refine ⟨lam omega F, lam omega fun i => pfst (app e i), lam omega fun i => psnd (app e i),
    ⟨mem_Rl.2 (isFunc_lam (fun i _ => ?_) hF), mem_Rl.2 (isFunc_lam fun i hi => (he1 i hi).1),
      mem_Rl.2 (isFunc_lam fun i hi => (he1 i hi).2)⟩, f, t, hf.isFunc hft, ht, fun a ha => ?_,
    hf0.symm, fun m hm n hn => ?_⟩
  · by_cases h : app f (pfst (app e i)) ∈ app f (psnd (app e i))
    · simp only [F, ite_eq_left h]; exact empty_mem_omega
    · simp only [F, ite_eq_right h]; exact succ_mem_omega empty_mem_omega
  · obtain ⟨k, hk, rfl⟩ := hg2 a ha
    exact ⟨succ k, succ_mem_omega hk, (hf1 k hk).symm⟩
  · constructor
    · intro h
      obtain ⟨i, hi, h1⟩ := he' _ (opair_mem_prod.2 ⟨hm, hn⟩)
      refine ⟨i, hi, ?_, ?_, ?_⟩
      · rw [app_lam hi hF]
        simp only [F, h1, pfst_opair, psnd_opair, ite_eq_left h]
      · rw [app_lam hi, h1, pfst_opair]
      · rw [app_lam hi, h1, psnd_opair]
    · rintro ⟨i, hi, h1, h2, h3⟩
      rw [app_lam hi] at h2 h3
      rw [app_lam hi hF] at h1
      subst h2 h3
      by_contra h
      simp only [F, ite_eq_right h] at h1
      exact succ_ne_empty _ h1.symm

/-- **Decoding in a submodel.** A transitive submodel that contains the code of a set contains the
set. -/
theorem HCode.exists_eq {B U : Type u} [L.Structure B] [L.Structure U] [IsZF B] [IsZF U]
    (e : EndEmb B U) {z p q : B} {u : U} (h : HCode (e z) (e p) (e q) u) :
    ∃ y, e y = u ∧ HCode z p q y := by
  obtain ⟨⟨hz, hp, hq⟩, f, t, h⟩ := h
  let R : B → B → Prop := fun m n => ∃ i, i ∈ (omega : B) ∧ ∅ = app z i ∧ m = app p i ∧ n = app q i
  have hR : ∀ {m n}, m ∈ (omega : B) → n ∈ (omega : B) →
      (R m n ↔ app f (e m) ∈ app f (e n)) := fun {m n} hm hn => by
    rw [h.2.2.2.2 _ (e.mem_omega_iff.2 hm) _ (e.mem_omega_iff.2 hn)]
    constructor
    · rintro ⟨i, hi, h1, h2, h3⟩
      exact ⟨e i, e.mem_omega_iff.2 hi, by rw [← e.map_app, ← h1, e.map_empty],
        by rw [← e.map_app, ← h2], by rw [← e.map_app, ← h3]⟩
    · rintro ⟨i, hi, h1, h2, h3⟩
      obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
      exact ⟨i, hi', e.inj (by rw [e.map_app, e.map_empty]; exact h1),
        e.inj (by rw [e.map_app]; exact h2), e.inj (by rw [e.map_app]; exact h3)⟩
  obtain ⟨c, hc⟩ := exists_collapse (S := (omega : B)) (R := R) (by unfold R; prove_def)
    fun S hS ⟨x, hx⟩ => by
      obtain ⟨y, hy, h1⟩ := exists_disjoint (x := repl (e S) (app f))
        (nonempty_iff.2 ⟨_, (mem_repl).2 ⟨e x, e.mem_iff.2 hx, rfl⟩⟩)
      obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hy
      obtain ⟨n, hn', rfl⟩ := e.mem_map.1 hn
      have hn : n ∈ S := e.mem_iff.1 hn
      exact ⟨n, hn, fun m hm h2 => h1 _ ((hR (hS m hm) (hS n hn)).1 h2)
        ((mem_repl).2 ⟨e m, e.mem_iff.2 hm, rfl⟩)⟩
  -- the image of the collapse is `f`
  have h1 : ∀ n, n ∈ (omega : B) → e (app c n) = app f (e n) := by
    have h2 := h.eq_collapse (c := e c) fun n hn y => by
      obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      rw [← e.map_app, e.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨m, hm, h2, rfl⟩ := (hc n hn' y).1 hy
        exact ⟨e m, e.mem_omega_iff.2 hm,
          (h.2.2.2.2 _ (e.mem_omega_iff.2 hm) _ hn).1 ((hR hm hn').1 h2), e.map_app _ _⟩
      · rintro ⟨m, hm, h2, rfl⟩
        obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
        exact ⟨app c m, (hc n hn' _).2 ⟨m, hm', (hR hm' hn').2 ((h.2.2.2.2 _ hm _ hn).2 h2), rfl⟩,
          (e.map_app _ _).symm⟩
    exact fun n hn => by rw [e.map_app]; exact h2 _ (e.mem_omega_iff.2 hn)
  refine ⟨app c ∅, by rw [h1 _ empty_mem_omega, e.map_empty, h.2.2.2.1],
    ⟨e.mem_Rl_iff.1 hz, e.mem_Rl_iff.1 hp, e.mem_Rl_iff.1 hq⟩, lam omega (app c), repl omega (app c),
    isFunc_lam fun n hn => (mem_repl).2 ⟨n, hn, rfl⟩, fun y hy w hw => ?_, fun a ha => ?_,
    (app_lam empty_mem_omega).symm, fun m hm n hn => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hy
    obtain ⟨m, hm, -, rfl⟩ := (hc n hn w).1 hw
    exact (mem_repl).2 ⟨m, hm, rfl⟩
  · obtain ⟨n, hn, rfl⟩ := (mem_repl).1 ha
    exact ⟨n, hn, (app_lam hn).symm⟩
  · rw [app_lam hm, app_lam hn, ← e.mem_iff, h1 m hm, h1 n hn, ← hR hm hn]

end DerivedModel
