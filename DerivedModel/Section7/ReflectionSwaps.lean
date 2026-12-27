module

public import DerivedModel.Basic.Absorption
public import DerivedModel.Section7.Homstar

/-!
# Homogeneity of the Levy collapse

Let `s ∈ V` be an involution of `ω` and `α ⊆ l`. The map `swC α s` on `Col(ω, <l)` replaces each
coordinate `(β, n)` with `β ∉ α` by `(β, s(n))`. It is an automorphism of `Col(ω, <l)` that fixes
the conditions of `Col(ω, <α)`.

* `swG G`: the generic filter `{p : swC α s p ∈ G}`.
* `exists_swG_stage`: `V[swG G]` and `V[G]` are isomorphic over `V`. The isomorphism maps
  `swG G ↾ α` to `G ↾ α`, and the sets of `V[swG G ↾ β]` to the sets of `V[G ↾ β]`.
* `map_homSym_of_stage`: such an isomorphism maps `ℝ*` to `ℝ*` and `HomSym l` to `HomSym l`.
  `exists_swG_equiv`: so it maps `Hom*` to `Hom*`.
* `exists_swap_mem`: if `p` is a condition whose restriction to `α` is in `G`, then `p` belongs to
  some filter `swG G`.
* `exists_equiv_of_range`: two end embeddings with the same range have isomorphic domains.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section

variable {V : Type u} [L.Structure V] [IsZF V] {s k n z p q α δ : V}

/-- The function `s` is an involution of `ω`. -/
def IsInvol (s : V) : Prop :=
  IsFunc s omega omega ∧ ∀ n, n ∈ (omega : V) → app s (app s n) = n

/-- For each natural number `k` there is an involution of `ω` that maps the numbers below `k` to
numbers that are not below `k`. -/
theorem exists_isInvol (hk : k ∈ (omega : V)) : ∃ s : V, IsInvol s ∧ ∀ n, n ∈ k → app s n ∉ k := by
  have hkO : IsOrd k := isOrd_omega.mem hk
  have hsub : ∀ {n}, n ∈ k → n ∈ (omega : V) := fun h => isOrd_omega.trans h hk
  have hadd : ∀ {n}, n ∈ k → addN k n ∈ (omega : V) := fun h => addN_mem hk (hsub h)
  have hin : ∀ {n}, n ∈ k → addN k n ∈ addN k k := fun h => addN_mem_addN h
  have hinj : ∀ {m n}, m ∈ k → n ∈ k → addN k m = addN k n → m = n := fun h h' =>
    addN_inj (hkO.mem h) (hkO.mem h')
  let Q : V → V → Prop := fun m n => (m ∈ k ∧ n = addN k m) ∨ (n ∈ k ∧ m = addN k n) ∨
    (m ∉ addN k k ∧ m = n)
  let s : V := sep (prod omega omega) fun z => Q (pfst z) (psnd z)
  have hs : ∀ m n, opair m n ∈ s ↔ (m ∈ (omega : V) ∧ n ∈ (omega : V)) ∧ Q m n := fun m n => by
    rw [mem_sep (show DP fun c : Fin 1 → V => Q (pfst (c 0)) (psnd (c 0)) by prove_def),
      opair_mem_prod, pfst_opair, psnd_opair]
  have hsymm : ∀ {m n}, opair m n ∈ s → opair n m ∈ s := fun {m n} h => by
    obtain ⟨h1, h2⟩ := (hs m n).1 h
    refine (hs n m).2 ⟨h1.symm, ?_⟩
    rcases h2 with h2 | h2 | ⟨h2, rfl⟩
    · exact .inr (.inl h2)
    · exact .inl h2
    · exact .inr (.inr ⟨h2, rfl⟩)
  have huniq : ∀ {m n n'}, opair m n ∈ s → opair m n' ∈ s → n' = n := fun {m n n'} h h' => by
    have hn : ∀ {m}, m ∈ k → m ∈ addN k k := fun h => subset_addN _ _ _ h
    rcases ((hs _ _).1 h).2 with ⟨h1, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, rfl⟩ <;>
      rcases ((hs _ _).1 h').2 with ⟨h3, rfl⟩ | ⟨h3, h4⟩ | ⟨h3, rfl⟩
    · rfl
    · exact (addN_notMem _ _ (h4 ▸ h1)).elim
    · exact (h3 (hn h1)).elim
    · exact (addN_notMem _ _ (h2 ▸ h3)).elim
    · exact hinj h3 h1 (h4.symm.trans h2)
    · exact (h3 (h2 ▸ hin h1)).elim
    · exact (h1 (hn h3)).elim
    · exact (h1 (h4 ▸ hin h3)).elim
    · rfl
  have hf : IsFunc s omega omega := by
    refine ⟨fun z hz => ((mem_sep).1 hz).1, fun m hm => ?_⟩
    have h1 : ∃ n, opair m n ∈ s := by
      by_cases h1 : m ∈ addN k k
      · rcases ((hkO.addN hkO).2 m).1 h1 with h2 | ⟨j, hj, rfl⟩
        · exact ⟨_, (hs _ _).2 ⟨⟨hm, hadd h2⟩, .inl ⟨h2, rfl⟩⟩⟩
        · exact ⟨j, (hs _ _).2 ⟨⟨hm, hsub hj⟩, .inr (.inl ⟨hj, rfl⟩)⟩⟩
      · exact ⟨m, (hs _ _).2 ⟨⟨hm, hm⟩, .inr (.inr ⟨h1, rfl⟩)⟩⟩
    obtain ⟨n, h1⟩ := h1
    exact ⟨n, h1, fun n' h2 => huniq h1 h2⟩
  refine ⟨s, ⟨hf, fun n hn => ?_⟩, fun n hn => ?_⟩
  · exact ((hf.opair_mem_iff (hf.app_mem hn)).1 (hsymm (hf.opair_app_mem hn))).symm
  · have h1 : opair n (addN k n) ∈ s := (hs _ _).2 ⟨⟨hsub hn, hadd hn⟩, .inl ⟨hn, rfl⟩⟩
    rw [← (hf.opair_mem_iff (hsub hn)).1 h1]
    exact addN_notMem _ _

open Classical in
/-- The element `((β, n), v)` of a condition is replaced by `((β, s(n)), v)` if `β ∉ α`. -/
noncomputable def swE (α s z : V) : V := if pfst (pfst z) ∈ α then z else
  opair (opair (pfst (pfst z)) (app s (psnd (pfst z)))) (psnd z)

@[defn] protected theorem DT.swE {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => swE (f c) (g c) (h c) := by
  classical
  unfold swE; exact DT.ite (by prove_def) (by prove_def) (by prove_def)

theorem swE_opair_of_mem {β n v : V} (h : β ∈ α) :
    swE α s (opair (opair β n) v) = opair (opair β n) v := by
  rw [swE, pfst_opair, pfst_opair, ite_eq_left h]

theorem swE_opair {β n v : V} (h : β ∉ α) :
    swE α s (opair (opair β n) v) = opair (opair β (app s n)) v := by
  rw [swE, pfst_opair, pfst_opair, ite_eq_right h, psnd_opair, psnd_opair]

/-- The image of a condition under `swE`. -/
noncomputable def swC (α s p : V) : V := repl p (swE α s)

@[defn] protected theorem DT.swC {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => swC (f c) (g c) (h c) := by unfold swC; prove_def

theorem mem_colS {x : V} : x ∈ colS δ ↔
    ∃ β n v, (β ∈ δ ∧ n ∈ (omega : V) ∧ v ∈ δ) ∧ x = opair (opair β n) v := by
  rw [colS, mem_prod]
  constructor
  · rintro ⟨a, v, ha, hv, rfl⟩
    obtain ⟨β, n, hβ, hn, rfl⟩ := mem_prod.1 ha
    exact ⟨β, n, v, ⟨hβ, hn, hv⟩, rfl⟩
  · rintro ⟨β, n, v, ⟨hβ, hn, hv⟩, rfl⟩
    exact ⟨_, _, opair_mem_prod.2 ⟨hβ, hn⟩, hv, rfl⟩

theorem swE_mem_colS (hs : IsInvol s) (hz : z ∈ colS δ) : swE α s z ∈ colS δ := by
  obtain ⟨β, n, v, ⟨hβ, hn, hv⟩, rfl⟩ := mem_colS.1 hz
  by_cases h : β ∈ α
  · rwa [swE_opair_of_mem h]
  · rw [swE_opair h]; exact mem_colS.2 ⟨_, _, _, ⟨hβ, hs.1.app_mem hn, hv⟩, rfl⟩

theorem swE_swE (hs : IsInvol s) (hz : z ∈ colS δ) : swE α s (swE α s z) = z := by
  obtain ⟨β, n, v, ⟨hβ, hn, hv⟩, rfl⟩ := mem_colS.1 hz
  by_cases h : β ∈ α
  · rw [swE_opair_of_mem h, swE_opair_of_mem h]
  · rw [swE_opair h, swE_opair h, hs.2 n hn]

theorem mem_swC (hs : IsInvol s) (hp : p ⊆ colS δ) (hz : z ∈ colS δ) :
    z ∈ swC α s p ↔ swE α s z ∈ p := by
  rw [swC, mem_repl]
  constructor
  · rintro ⟨w, hw, rfl⟩; rwa [swE_swE hs (hp w hw)]
  · exact fun h => ⟨_, h, (swE_swE hs hz).symm⟩

theorem swC_subset_colS (hs : IsInvol s) (hp : p ⊆ colS δ) : swC α s p ⊆ colS δ := fun z hz => by
  obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
  exact swE_mem_colS hs (hp w hw)

theorem swC_mono (h : p ⊆ q) : swC α s p ⊆ swC α s q := fun z hz => by
  obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
  exact (mem_repl).2 ⟨w, h w hw, rfl⟩

theorem swC_swC (hs : IsInvol s) (hp : p ⊆ colS δ) : swC α s (swC α s p) = p :=
  SetModel.ext fun z => by
    constructor
    · intro h
      have hz := swC_subset_colS hs (swC_subset_colS hs hp) z h
      rw [mem_swC hs (swC_subset_colS hs hp) hz, mem_swC hs hp (swE_mem_colS hs hz), swE_swE hs hz] at h
      exact h
    · intro h
      rw [mem_swC hs (swC_subset_colS hs hp) (hp z h), mem_swC hs hp (swE_mem_colS hs (hp z h)),
        swE_swE hs (hp z h)]
      exact h

theorem colP_subset' (hp : p ∈ colP δ) : p ⊆ colS δ := fun _ h => colP_subset hp h

theorem swC_mem_colP (hs : IsInvol s) (hp : p ∈ colP δ) : swC α s p ∈ colP δ := by
  have hpS := colP_subset' hp
  obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
  have key : ∀ {β n v}, opair (opair β n) v ∈ swC α s p → ∃ n', opair (opair β n') v ∈ p ∧
      ∀ v', opair (opair β n) v' ∈ swC α s p → opair (opair β n') v' ∈ p := fun {β n v} h => by
    have hsw : ∀ {v}, opair (opair β n) v ∈ swC α s p → swE α s (opair (opair β n) v) ∈ p :=
      fun h => (mem_swC hs hpS (swC_subset_colS hs hpS _ h)).1 h
    by_cases hβ : β ∈ α
    · exact ⟨n, by have := hsw h; rwa [swE_opair_of_mem hβ] at this, fun v' h' => by
        have := hsw h'; rwa [swE_opair_of_mem hβ] at this⟩
    · exact ⟨app s n, by have := hsw h; rwa [swE_opair hβ] at this, fun v' h' => by
        have := hsw h'; rwa [swE_opair hβ] at this⟩
  refine mem_colP.2 ⟨repl_mem_fins h1 fun x hx => swE_mem_colS hs (hpS x hx), fun z v v' hz hz' => ?_,
    fun β n v h => ?_⟩
  · obtain ⟨β, n, w, -, h4⟩ := mem_colS.1 (swC_subset_colS hs hpS _ hz)
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
    obtain ⟨n', h5, h6⟩ := key hz
    exact h2 _ _ _ h5 (h6 _ hz')
  · obtain ⟨n', h5, -⟩ := key h
    exact h3 _ _ _ h5

theorem swC_eq_self (hp : p ∈ colP α) : swC α s p = p := by
  have h : ∀ z, z ∈ p → swE α s z = z := fun z hz => by
    obtain ⟨β, n, v, ⟨hβ, -, -⟩, rfl⟩ := mem_colS.1 (colP_subset hp hz)
    exact swE_opair_of_mem hβ
  refine SetModel.ext fun z => (mem_repl).trans ⟨?_, fun hz => ⟨z, hz, (h z hz).symm⟩⟩
  rintro ⟨w, hw, rfl⟩; rwa [h w hw]

theorem swC_subset_iff (hs : IsInvol s) (hp : p ⊆ colS δ) (hq : q ⊆ colS δ) :
    swC α s p ⊆ swC α s q ↔ p ⊆ q :=
  ⟨fun h => by have := swC_mono (α := α) (s := s) h; rwa [swC_swC hs hp, swC_swC hs hq] at this,
    swC_mono⟩

/-- The generic filter `{p : swC α s p ∈ G}`. -/
noncomputable def swG (G : Generic (levyCol δ)) (α : V) (hs : IsInvol s) : Generic (levyCol δ) where
  carrier := {p | p ∈ colP δ ∧ swC α s p ∈ G}
  mem_P h := h.1
  up := fun {p q} hp h => by
    obtain ⟨-, hq, h1⟩ := le_colR.1 h
    exact ⟨hq, G.up hp.2 (le_colR.2 ⟨G.mem_P hp.2, swC_mem_colP hs hq, swC_mono h1⟩)⟩
  dir := fun {p q} hp hq => by
    obtain ⟨r, hr, h1, h2⟩ := G.dir hp.2 hq.2
    have hrP : r ∈ colP δ := G.mem_P hr
    have h3 : ∀ {p}, p ∈ colP δ → swC α s p ⊆ r → p ⊆ swC α s r := fun hp h => by
      have := swC_mono (α := α) (s := s) h
      rwa [swC_swC hs (colP_subset' hp)] at this
    have h4 := swC_mem_colP (α := α) hs hrP
    exact ⟨swC α s r, ⟨h4, by rwa [swC_swC hs (colP_subset' hrP)]⟩,
      le_colR.2 ⟨h4, hp.1, h3 hp.1 (le_colR.1 h1).2.2⟩,
      le_colR.2 ⟨h4, hq.1, h3 hq.1 (le_colR.1 h2).2.2⟩⟩
  meets := fun D hD => by
    obtain ⟨d, hd, hdG⟩ := G.meets (repl (D ∩ colP δ) (swC α s)) fun p hp => by
      have hp' : p ∈ colP δ := hp
      obtain ⟨d, hd, h1⟩ := hD _ (swC_mem_colP (α := α) hs hp')
      obtain ⟨hdP, -, h1⟩ := le_colR.1 h1
      have h2 := swC_mono (α := α) (s := s) h1
      rw [swC_swC hs (colP_subset' hp')] at h2
      exact ⟨_, (mem_repl).2 ⟨d, mem_inter.2 ⟨hd, hdP⟩, rfl⟩,
        le_colR.2 ⟨swC_mem_colP hs hdP, hp', h2⟩⟩
    obtain ⟨d, h1, rfl⟩ := (mem_repl).1 hd
    obtain ⟨h1, h2⟩ := mem_inter.1 h1
    exact ⟨d, h1, h2, hdG⟩

theorem mem_swG {G : Generic (levyCol δ)} {hs : IsInvol s} :
    p ∈ swG G α hs ↔ p ∈ colP δ ∧ swC α s p ∈ G := Iff.rfl

/-- A condition of `G ↾ α` stays in the filter. -/
theorem mem_swG_of_mem_colP {G : Generic (levyCol δ)} {hs : IsInvol s} (hp : p ∈ colP α) (hα : α ⊆ δ) :
    p ∈ swG G α hs ↔ p ∈ G := by
  rw [mem_swG, swC_eq_self hp]; exact and_iff_right (colP_mono hα _ hp)

/-- **Homogeneity.** If the restriction to `α` of a condition `p` is in `G`, then `p` belongs to the
image of `G` under some swap that fixes `Col(ω, <α)`. -/
theorem exists_swap_mem (hα : IsOrd α) (G : Generic (levyCol δ)) (hp : p ∈ colP δ)
    (hpα : p ∩ colS α ∈ G) : ∃ (s : V) (hs : IsInvol s), p ∈ swG G α hs := by
  -- the numbers that occur in a condition are bounded
  have hbd : ∀ {q}, q ∈ colP δ → ∃ k, k ∈ (omega : V) ∧ ∀ β n v, opair (opair β n) v ∈ q → n ∈ k :=
      fun {q} hq => by
    refine fins_induction (P := fun q => ∃ k, k ∈ (omega : V) ∧
      ∀ β n v, opair (opair β n) v ∈ q → n ∈ k) ⟨∅, empty_mem_omega, fun β n v h =>
        (notMem_empty _ h).elim⟩ (fun q x hq hx ⟨k, hk, h⟩ => ?_) (mem_colP.1 hq).1 (by prove_def)
    obtain ⟨a, w, ha, -, rfl⟩ := mem_prod.1 hx
    obtain ⟨γ, m, -, hm, rfl⟩ := mem_prod.1 ha
    refine ⟨k ∪ succ m, isOrd_omega.union_mem hk (succ_mem_omega hm), fun β n v h1 => ?_⟩
    rcases mem_union.1 h1 with h1 | h1
    · exact mem_union.2 (.inl (h _ _ _ h1))
    · rw [mem_upair, or_self, opair_inj, opair_inj] at h1
      exact mem_union.2 (.inr (mem_succ.2 (.inr h1.1.2)))
  let D : V → Prop := fun r => ∃ s, IsInvol s ∧ swC α s p ⊆ r
  have hD : DP fun c : Fin 1 → V => D (c 0) := by unfold D IsInvol; prove_def
  obtain ⟨r, hr, -, s, hs, h1⟩ := G.meets_below (D := D) hD hpα fun q hq => by
    obtain ⟨hqP, -, hpq⟩ := le_colR.1 hq
    obtain ⟨k, hk, h1⟩ := hbd hp
    obtain ⟨m, hm, h2⟩ := hbd hqP
    obtain ⟨s, hs, h3⟩ := exists_isInvol (isOrd_omega.union_mem hk hm)
    have hsp := swC_mem_colP (α := α) hs hp
    have hu : swC α s p ∪ q ∈ colP δ := by
      obtain ⟨h4, h5, h6⟩ := mem_colP.1 hsp
      obtain ⟨h7, h8, h9⟩ := mem_colP.1 hqP
      -- the two conditions agree on common coordinates
      have key : ∀ {z v v'}, opair z v ∈ swC α s p → opair z v' ∈ q → v = v' := fun {z v v'} hv hv' => by
        obtain ⟨w, hw, h10⟩ := (mem_repl).1 hv
        obtain ⟨β, n, x, ⟨hβ, hn, hx⟩, rfl⟩ := mem_colS.1 (colP_subset' hp w hw)
        by_cases hβα : β ∈ α
        · rw [swE_opair_of_mem hβα, opair_inj] at h10
          obtain ⟨rfl, rfl⟩ := h10
          have hvα : v ∈ α := hα.trans ((mem_colP.1 hp).2.2 _ _ _ hw) hβα
          exact h8 _ _ _ (hpq _ (mem_inter.2 ⟨hw, mem_colS.2 ⟨_, _, _, ⟨hβα, hn, hvα⟩, rfl⟩⟩)) hv'
        · rw [swE_opair hβα, opair_inj] at h10
          obtain ⟨rfl, rfl⟩ := h10
          exact (h3 n (mem_union.2 (.inl (h1 _ _ _ hw))) (mem_union.2 (.inr (h2 _ _ _ hv')))).elim
      refine mem_colP.2 ⟨union_mem_fins h4 h7, fun z v v' hv hv' => ?_, fun β n v hv => ?_⟩
      · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hv' with hv' | hv'
        · exact h5 _ _ _ hv hv'
        · exact key hv hv'
        · exact (key hv' hv).symm
        · exact h8 _ _ _ hv hv'
      · rcases mem_union.1 hv with hv | hv
        · exact h6 _ _ _ hv
        · exact h9 _ _ _ hv
    exact ⟨_, le_colR.2 ⟨hu, hqP, fun z hz => mem_union.2 (.inr hz)⟩, s, hs,
      fun z hz => mem_union.2 (.inl hz)⟩
  exact ⟨s, hs, hp, G.up hr (le_colR.2 ⟨G.mem_P hr, swC_mem_colP hs hp, h1⟩)⟩

end

/-! ### Isomorphic models -/

/-- Two end embeddings with the same range have isomorphic domains. -/
theorem exists_equiv_of_range {A B U : Type u} [L.Structure A] [L.Structure B] [L.Structure U]
    (e₁ : EndEmb A U) (e₂ : EndEmb B U) (h : ∀ u, (∃ a, e₁ a = u) ↔ ∃ b, e₂ b = u) :
    ∃ i : A ≃[L] B, ∀ a, e₂ (i a) = e₁ a := by
  choose i hi using fun a => (h (e₁ a)).1 ⟨a, rfl⟩
  have hb : Function.Bijective i := by
    refine ⟨fun a b hab => e₁.inj (by rw [← hi, ← hi, hab]), fun b => ?_⟩
    obtain ⟨a, ha⟩ := (h (e₂ b)).2 ⟨b, rfl⟩
    exact ⟨a, e₂.inj ((hi a).trans ha)⟩
  refine ⟨equivOfMem (Equiv.ofBijective i hb) fun x y => ?_, hi⟩
  change i x ∈ i y ↔ x ∈ y
  rw [← e₂.mem_iff, hi, hi, e₁.mem_iff]

/-- Absolutely complemented trees are preserved by isomorphisms. -/
theorem IsAbsCompl.equiv {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    [Countable W] (e : W ≃[L] U) {κ X Y T : W} :
    IsAbsCompl (e κ) (e X) (e Y) (e T) ↔ IsAbsCompl κ X Y T := by
  have : Countable U := e.symm.injective.countable
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  refine Iff.trans ?_ ((realize_equiv e χ ![κ, X, Y, T]).trans (hχ W ![κ, X, Y, T]).symm)
  refine (hχ U ![e κ, e X, e Y, e T]).trans (iff_of_eq ?_)
  congr 1; ext i; fin_cases i <;> rfl

section Iso

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l α β s : V}

/-- The models `V[G ↾ β]` are closed under values of names. -/
theorem inExt_trans (hβ : IsOrd β) (hβl : β ⊆ l) {G : Generic (levyCol l)} {x y : G.Ext}
    (h1 : InExt G.chkEmb (gRestr G β) x) (h2 : InExt G.chkEmb x y) :
    InExt G.chkEmb (gRestr G β) y :=
  let ⟨_, h⟩ := exists_isRestr G hβ hβl
  IsImg.trans h h1 h2

/-- An image of `G ↾ β` under a function of `V` belongs to `V[G ↾ β]`. -/
theorem inExt_repl_gRestr (hβ : IsOrd β) (hβl : β ⊆ l) (G : Generic (levyCol l)) (f : V) :
    InExt G.chkEmb (gRestr G β) (repl (gRestr G β) (app (G.chkEmb f))) := by
  obtain ⟨K, h⟩ := exists_isRestr G hβ hβl
  have h : IsImg G.chkEmb K (gRestr G β) := h
  refine h.inExt_iff.2 ⟨repl K.gen (app (K.chkEmb f)), ?_⟩
  rw [h.emb.map_repl (F' := app (G.chkEmb f)) (fun w _ => by rw [h.emb.map_app, h.emb_chk]), h.emb_gen]

theorem gRestr_self (G : Generic (levyCol l)) : gRestr G l = G.gen := by
  refine SetModel.ext fun x => ?_
  rw [mem_gRestr, G.mem_gen]
  exact ⟨fun ⟨p, h, _, h'⟩ => ⟨p, h, h'⟩, fun ⟨p, h, h'⟩ => ⟨p, h, G.mem_P h, h'⟩⟩

/-- **The isomorphism of the extensions by `swG G` and by `G`.** It maps `swG G ↾ α` to `G ↾ α`, and
the sets of `V[swG G ↾ β]` to the sets of `V[G ↾ β]`, for all `β`. -/
theorem exists_swG_stage (hκ : IsOrd κ) (G : Generic (levyCol κ)) (hs : IsInvol s) :
    ∃ E : (swG G α hs).Ext ≃[L] G.Ext, (∀ x, E ((swG G α hs).chkEmb x) = G.chkEmb x) ∧
      (α ⊆ κ → E (gRestr (swG G α hs) α) = gRestr G α) ∧
      ∀ β, IsOrd β → β ⊆ κ → ∀ y, InExt G.chkEmb (gRestr G β) (E y) ↔
        InExt (swG G α hs).chkEmb (gRestr (swG G α hs) β) y := by
  let H : Generic (levyCol κ) := swG G α hs
  let f : V := lam (colP κ) (swC α s)
  have happ : ∀ (M : Generic (levyCol κ)) {p}, p ∈ colP κ →
      app (M.chkEmb f) (M.chkEmb p) = M.chkEmb (swC α s p) := fun M p hp => by
    rw [← M.chkEmb.map_app, app_lam hp]
  have hsw : ∀ {p}, p ∈ colP κ → swC α s (swC α s p) = p := fun hp => swC_swC hs (colP_subset' hp)
  have hHG : ∀ {p}, p ∈ G → swC α s p ∈ H := fun {p} hp =>
    ⟨swC_mem_colP hs (G.mem_P hp), by rw [hsw (G.mem_P hp)]; exact hp⟩
  have hx : IsImg G.chkEmb H (repl G.gen (app (G.chkEmb f))) := fun u => by
    rw [mem_repl]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨_, hHG hp, happ G (G.mem_P hp)⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, G.mem_gen.2 ⟨_, hq.2, rfl⟩, by
        change _ = app _ (G.chkEmb (swC α s q))
        rw [happ G (swC_mem_colP hs hq.1), hsw hq.1]⟩
  let e : EndEmb H.Ext G.Ext := IsImg.emb hx
  have hchk : ∀ x, e (H.chkEmb x) = G.chkEmb x := fun x => IsImg.emb_chk hx x
  have hmem : ∀ {β}, β ⊆ κ → ∀ u, u ∈ e (gRestr H β) ↔ ∃ q, q ∈ H ∧ q ∈ colP β ∧ u = G.chkEmb q := by
    intro β _ u
    rw [e.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, h1, h2, rfl⟩ := (mem_gRestr H).1 hw
      exact ⟨q, h1, h2, hchk q⟩
    · rintro ⟨q, h1, h2, rfl⟩
      exact ⟨_, (mem_gRestr H).2 ⟨q, h1, h2, rfl⟩, (hchk q).symm⟩
  -- the images of the restrictions
  have h1 : ∀ {β}, β ⊆ κ → e (gRestr H β) = repl (gRestr G β) (app (G.chkEmb f)) := fun {β} hβ => by
    refine SetModel.ext fun u => (hmem hβ u).trans (Iff.trans ?_ (mem_repl).symm)
    constructor
    · rintro ⟨q, hq, h2, rfl⟩
      exact ⟨_, (mem_gRestr G).2 ⟨_, hq.2, swC_mem_colP hs h2, rfl⟩, by
        rw [happ G (swC_mem_colP hs hq.1), hsw hq.1]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, h2, rfl⟩ := (mem_gRestr G).1 hw
      exact ⟨_, hHG hp, swC_mem_colP hs h2, happ G (G.mem_P hp)⟩
  have h2 : ∀ {β}, β ⊆ κ → e (repl (gRestr H β) (app (H.chkEmb f))) = gRestr G β := fun {β} hβ => by
    rw [e.map_repl (F' := app (G.chkEmb f)) (fun w _ => by rw [e.map_app, hchk])]
    refine SetModel.ext fun u => (mem_repl).trans (Iff.trans ?_ (mem_gRestr G).symm)
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, hq, h2, rfl⟩ := (hmem hβ w).1 hw
      exact ⟨_, hq.2, swC_mem_colP hs h2, happ G hq.1⟩
    · rintro ⟨p, hp, h2, rfl⟩
      exact ⟨_, (hmem hβ _).2 ⟨_, hHG hp, swC_mem_colP hs h2, rfl⟩, by
        rw [happ G (swC_mem_colP hs (G.mem_P hp)), hsw (G.mem_P hp)]⟩
  -- the extensions by the restrictions
  have h3 : ∀ {β}, IsOrd β → β ⊆ κ → ∀ u : G.Ext, InExt G.chkEmb (gRestr G β) u ↔
      ∃ y, InExt H.chkEmb (gRestr H β) y ∧ e y = u := fun {β} hβ hβl u => by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨ev (repl (gRestr H β) (app (H.chkEmb f))) (H.chkEmb a),
        inExt_trans hβ hβl (inExt_repl_gRestr hβ hβl H f) ⟨a, rfl⟩, by rw [e.map_ev, h2 hβl, hchk]⟩
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      rw [e.map_ev, hchk]
      exact inExt_trans hβ hβl (h1 hβl ▸ inExt_repl_gRestr hβ hβl G f) ⟨a, rfl⟩
  have hsurj : ∀ u : G.Ext, ∃ y, e y = u := fun u => by
    obtain ⟨a, rfl⟩ := G.val_surjective u
    obtain ⟨y, -, hy⟩ := (h3 hκ (Subset.refl _) (G.val a)).1 ⟨a, by rw [gRestr_self, G.ev_gen]⟩
    exact ⟨y, hy⟩
  have h3' : ∀ {β}, IsOrd β → β ⊆ κ → ∀ y : H.Ext,
      InExt G.chkEmb (gRestr G β) (e y) ↔ InExt H.chkEmb (gRestr H β) y := fun hβ hβl y =>
    (h3 hβ hβl _).trans ⟨fun ⟨y', h, h'⟩ => e.inj h' ▸ h, fun h => ⟨y, h, rfl⟩⟩
  refine ⟨equivOfMem (Equiv.ofBijective e ⟨e.inj, hsurj⟩) fun _ _ => e.mem_iff, hchk, fun hα => ?_,
    fun β hβ hβl y => h3' hβ hβl y⟩
  refine SetModel.ext fun u => (hmem hα u).trans (Iff.trans ?_ (mem_gRestr G).symm)
  exact exists_congr fun q => ⟨fun ⟨h, h4, h5⟩ => ⟨(mem_swG_of_mem_colP h4 hα).1 h, h4, h5⟩,
    fun ⟨h, h4, h5⟩ => ⟨(mem_swG_of_mem_colP h4 hα).2 h, h4, h5⟩⟩

/-- An isomorphism over `V` of the extensions by two filters on `Col(ω, <κ)` that respects the
models `V[G ↾ β]` maps `ℝ*` to `ℝ*` and `HomSym l` to `HomSym l`. -/
theorem map_homSym_of_stage [Countable V] (hκ : IsOrd κ) {H G : Generic (levyCol κ)} (E : H.Ext ≃[L] G.Ext)
    (hchk : ∀ x, E (H.chkEmb x) = G.chkEmb x) (hst : ∀ β, IsOrd β → β ⊆ κ → ∀ y,
      InExt G.chkEmb (gRestr G β) (E y) ↔ InExt H.chkEmb (gRestr H β) y) (l : V) :
    E (Rstar H) = Rstar G ∧ E (HomSym l H) = HomSym l G := by
  let e : EndEmb H.Ext G.Ext := equivEmb E
  have hR : e (Rstar H) = Rstar G := by
    refine SetModel.ext fun u => ?_
    obtain ⟨y, rfl⟩ := E.surjective u
    change e y ∈ _ ↔ e y ∈ _
    rw [e.mem_iff, mem_Rstar hκ, mem_Rstar hκ, e.mem_Rl_iff]
    exact and_congr_right fun _ => exists_congr fun β => and_congr_right fun hβ =>
      (hst β (hκ.mem hβ) (hκ.1 _ hβ) y).symm
  refine ⟨hR, SetModel.ext fun u => ?_⟩
  obtain ⟨y, rfl⟩ := E.surjective u
  change e y ∈ e _ ↔ e y ∈ _
  rw [e.mem_iff, mem_homSym hκ, mem_homSym hκ]
  refine exists_congr fun β => and_congr_right fun hβ => ?_
  have hβO := hκ.mem hβ
  have hβl := hκ.1 _ hβ
  -- the two extensions by the restrictions are isomorphic
  have key : ∀ (K : Generic (levyCol β)) (h : IsRestr H K) (K₁ : Generic (levyCol β))
      (h' : IsRestr G K₁), ∃ i : K.Ext ≃[L] K₁.Ext, (∀ x, h'.emb (i x) = e (h.emb x)) ∧
        (∀ x, i (K.chkEmb x) = K₁.chkEmb x) := fun K h K₁ h' => by
    obtain ⟨i, hi⟩ := exists_equiv_of_range (e.comp h.emb) h'.emb fun u => by
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := (IsImg.inExt_iff h').1 ((hst β hβO hβl _).2 ((IsImg.inExt_iff h).2 ⟨a, rfl⟩))
        exact ⟨b, hb.symm⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨y, hy⟩ := E.surjective (h'.emb b)
        obtain ⟨a, rfl⟩ := (IsImg.inExt_iff h).1 ((hst β hβO hβl y).1 (hy ▸ (IsImg.inExt_iff h').2 ⟨b, rfl⟩))
        exact ⟨a, hy⟩
    refine ⟨i, hi, fun x => h'.emb.inj ?_⟩
    rw [hi, EndEmb.comp_apply]
    exact (congrArg e (IsImg.emb_chk h x)).trans ((hchk x).trans (IsImg.emb_chk h' x).symm)
  have hproj : ∀ T Y : H.Ext, e (proj T Y) = proj (e T) (e Y) := fun T Y =>
    (UP.iff_equiv (P := fun _ (c : Fin 3 → _) => c 0 = proj (c 1) (c 2)) (by prove_up) E ![proj T Y, T, Y]).2 rfl
  have hom : ∀ (K K₁ : Generic (levyCol β)) (i : K.Ext ≃[L] K₁.Ext), i (omega : K.Ext) = omega :=
    fun _ _ i => (equivEmb i).map_omega
  constructor
  · rintro ⟨K, h, Y, T, h4, h5⟩
    obtain ⟨K₁, h'⟩ := exists_isRestr G hβO hβl
    obtain ⟨i, hi, hi'⟩ := key K h K₁ h'
    refine ⟨K₁, h', i Y, i T, ?_, ?_⟩
    · have := (IsAbsCompl.equiv i).2 h4
      rwa [hi', hom K K₁ i] at this
    · rw [hi, hi, ← hproj, ← hR, ← e.map_inter, ← h5]
  · rintro ⟨K₁, h', Y, T, h4, h5⟩
    obtain ⟨K, h⟩ := exists_isRestr H hβO hβl
    obtain ⟨i, hi, hi'⟩ := key K h K₁ h'
    obtain ⟨Y, rfl⟩ := i.surjective Y
    obtain ⟨T, rfl⟩ := i.surjective T
    refine ⟨K, h, Y, T, (IsAbsCompl.equiv i).1 ?_, e.inj ?_⟩
    · rwa [hi', hom K K₁ i]
    · rw [h5, hi, hi, ← hproj, ← hR, ← e.map_inter]

/-- The isomorphism of the extensions by `swG G` and by `G` maps `Hom*` to `Hom*`. -/
theorem exists_swG_equiv [Countable V] (hl : IsOrd l) (hαl : α ⊆ l) (G : Generic (levyCol l))
    (hs : IsInvol s) : ∃ E : (swG G α hs).Ext ≃[L] G.Ext,
      (∀ x, E ((swG G α hs).chkEmb x) = G.chkEmb x) ∧ E (gRestr (swG G α hs) α) = gRestr G α ∧
        E (Rstar (swG G α hs)) = Rstar G ∧ E (Homstar (swG G α hs)) = Homstar G :=
  let ⟨E, hE, hα, hst⟩ := exists_swG_stage hl G hs
  ⟨E, hE, hα hαl, map_homSym_of_stage hl E hE hst l⟩

end Iso

end DerivedModel
