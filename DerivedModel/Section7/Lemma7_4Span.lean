module

public import SetModel.Determinacy.Models
public import SetModel.SetTheory.LeastLevel
public import SetModel.SetTheory.LevyLevels

/-!
# Constructible levels in two models with a common initial part

Auxiliary facts for the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*. The
ultrapower `Ult(V, G)` of Lemma 7.6 can be ill-founded. Its elements whose rank is in the
well-founded part form a structure `D` that is an initial part of the ultrapower `U` and, by the
collapse, of the outer model `E`. The structure `D` is not a model of ZF.

* `D0.span`: bounded formulas have the same truth value in `U` and in `E` for the elements of `D`.
* `span_rk`: the ranks of the two models correspond to each other.
* `LvSW`: a bounded description of the sequence of the levels `L_γ(X)`, `γ < β`, with witnesses.
* `exists_span_Lv`: if the levels `L_γ(X)`, `γ ≤ β`, of `U` are in `D`, then the levels `L_γ(X)`,
  `γ < β`, of the two models correspond to each other.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- Bounded formulas have the same truth value in two models of ZF for the elements of a common
initial part. -/
theorem _root_.SetModel.D0.span {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D0 P) {D U E : Type u}
    [L.Structure D] [L.Structure U] [L.Structure E] [IsZF U] [IsZF E] (e₁ : EndEmb D U) (e₂ : EndEmb D E)
    (c : Fin n → D) : P ⟨U⟩ (fun i => e₁ (c i)) ↔ P ⟨E⟩ fun i => e₂ (c i) := by
  obtain ⟨φ, hφ, h1⟩ := h
  exact (h1 ⟨U⟩ _).trans ((e₁.realize_delta0 hφ c).trans ((e₂.realize_delta0 hφ c).symm.trans (h1 ⟨E⟩ _).symm))

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The finite sequence `s` is a descending chain for `∈` from `X` to `z` in the set `T`. -/
def ChnW (o T F X z : V) : Prop :=
  ∃ s, s ∈ F ∧ ∃ k, k ∈ o ∧ ∃ e, e ∈ o ∧ (∀ x, x ∉ e) ∧ X = app s e ∧ z = app s k ∧
    ∀ i, i ∈ k → ∃ j, j ∈ o ∧ j = succ i ∧ ∃ y, y ∈ T ∧ y = app s j ∧ ∃ x, x ∈ T ∧ x = app s i ∧ y ∈ x

/-- `T` is the transitive closure of `{X}`, and `F` the set of its finite sequences. -/
def TcW (o X T F : V) : Prop :=
  (∀ x, x ∈ T → ∀ y, y ∈ x → y ∈ T) ∧ X ∈ T ∧ SeqW o T F ∧ ∀ z, z ∈ T → ChnW o T F X z

/-- `W` is `V_ω`, and `F` the set of its finite sequences. -/
def VoW (o W F : V) : Prop :=
  (∀ x, x ∈ W → ∀ y, y ∈ x → y ∈ W) ∧ SeqW o W F ∧ (∃ e, e ∈ W ∧ ∀ x, x ∉ e) ∧
    (∀ x, x ∈ W → ∀ y, y ∈ W → ∃ z, z ∈ W ∧ (∀ u, u ∈ x → u ∈ z) ∧ y ∈ z ∧ ∀ u, u ∈ z → u ∈ x ∨ u = y) ∧
    ∀ x, x ∈ W → ∃ s, s ∈ F ∧ ∀ y, y ∈ x → ∃ i, i ∈ o ∧ opair i y ∈ s

/-- `y` is the subset of `Q` defined by the formula `c` from the sequence `s`. -/
def DfI (o Q F S c s y : V) : Prop :=
  (∀ x, x ∈ y → x ∈ Q) ∧ ∀ x, x ∈ Q → (x ∈ y ↔ ∃ t, t ∈ F ∧ SnocW o t s x ∧ t ∈ app S c)

/-- `P` is the set of the definable subsets of `Q`. -/
def PdW (o W Q F S P : V) : Prop :=
  (∀ y, y ∈ P → ∃ c, c ∈ W ∧ ∃ s, s ∈ F ∧ DfI o Q F S c s y) ∧
    ∀ c, c ∈ W → ∀ s, s ∈ F → ∃ y, y ∈ P ∧ DfI o Q F S c s y

/-- `𝓛` is the sequence of the levels over `T` of length `β`, and `𝓟` the sequence of the sets of
their definable subsets. The set `B` contains the witnesses. -/
def LvSW (o W T β B 𝓛 𝓟 : V) : Prop :=
  IsFn 𝓛 β ∧ IsFn 𝓟 β ∧ ∃ n₀, n₀ ∈ o ∧ ∃ n₁, n₁ ∈ o ∧ ∃ n₂, n₂ ∈ o ∧ ∃ n₃, n₃ ∈ o ∧ NumW n₀ n₁ n₂ n₃ ∧
    ∀ γ, γ ∈ β → ∃ Q, Q ∈ B ∧ ∃ F, F ∈ B ∧ ∃ S, S ∈ B ∧ ∃ P, P ∈ B ∧ opair γ Q ∈ 𝓛 ∧ opair γ P ∈ 𝓟 ∧
      SeqW o Q F ∧ SatW n₀ n₁ n₂ n₃ o W Q F S ∧ PdW o W Q F S P ∧ (∀ x, x ∈ T → x ∈ Q) ∧
      (∀ δ, δ ∈ γ → ∃ P', P' ∈ B ∧ opair δ P' ∈ 𝓟 ∧ ∀ x, x ∈ P' → x ∈ Q) ∧
      ∀ x, x ∈ Q → x ∈ T ∨ ∃ δ, δ ∈ γ ∧ ∃ P', P' ∈ B ∧ opair δ P' ∈ 𝓟 ∧ x ∈ P'

end Defs

/-! ### The descriptions are bounded formulas -/

section Bounded

syntax "sp_step" : tactic

local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.imp ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.iff ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.or ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.and ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.eq ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.mem ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.memApp ?_ ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.eqApp ?_ ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.opairMem ?_ ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.isSucc ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.isFn ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.bex ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.ball ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.isEmpty ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.numW ?_ ?_ ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.seqW ?_ ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| with_reducible refine D0.snocW ?_ ?_ ?_ ?_)
local macro_rules | `(tactic| sp_step) =>
                    `(tactic| with_reducible refine D0.satW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
local macro_rules | `(tactic| sp_step) => `(tactic| exact ⟨_, fun _ _ => rfl⟩)

theorem d0_tcW : D0 fun (A : ZModel.{u}) (c : Fin 4 → A) => TcW (c 0) (c 1) (c 2) (c 3) := by
  unfold TcW ChnW; repeat' sp_step

theorem d0_voW : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) => VoW (c 0) (c 1) (c 2) := by
  unfold VoW; repeat' sp_step

theorem d0_lvSW : D0 fun (A : ZModel.{u}) (c : Fin 7 → A) =>
    LvSW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  unfold LvSW PdW DfI; repeat' sp_step

end Bounded

/-! ### The descriptions in a model of ZF -/

section Values

variable {V : Type u} [L.Structure V] [IsZF V] {X T F W Q S P β B 𝓛 𝓟 : V}

/-- The bounded description of the transitive closure of `{X}`. -/
theorem tcW_iff : TcW omega X T F ↔ T = tc (upair X X) ∧ F = FinSeq T := by
  constructor
  · rintro ⟨hT, hX, hF, h⟩
    obtain rfl := seqW_iff.1 hF
    refine ⟨Subset.antisymm (fun z hz => ?_) (tc_subset hT fun z hz => ?_), rfl⟩
    · obtain ⟨s, -, k, hk, e, -, he, h0, rfl, h1⟩ := h z hz
      obtain rfl := eq_empty_iff.2 he
      have h2 : ∀ i, i ∈ (omega : V) → i ∈ succ k → app s i ∈ tc (upair X X) := fun i hi => by
        refine omega_induction (P := fun i => i ∈ succ k → app s i ∈ tc (upair X X)) (by prove_def)
          (fun _ => h0 ▸ subset_tc _ _ (by simp)) (fun i hi ih hik => ?_) hi
        have h3 : i ∈ k := by
          have h4 := (isOrd_omega.mem hk).succ
          rcases mem_succ.1 hik with h5 | h5
          · exact (isOrd_omega.mem hk).trans (mem_succ.2 (.inr rfl)) h5
          · exact h5 ▸ mem_succ.2 (.inr rfl)
        obtain ⟨_, -, rfl, y, -, rfl, x, -, rfl, h5⟩ := h1 i h3
        exact isTrans_tc _ _ (ih (mem_succ.2 (.inl h3))) _ h5
      exact h2 k hk (mem_succ.2 (.inr rfl))
    · obtain rfl : z = X := by simpa using hz
      exact hX
  · rintro ⟨rfl, rfl⟩
    have hT := isTrans_tc (upair X X)
    have hX : X ∈ tc (upair X X) := subset_tc _ _ (by simp)
    refine ⟨fun x hx y hy => hT x hx y hy, hX, seqW_iff.2 rfl, fun z hz => ?_⟩
    have hd : ∀ z, z ∈ sep (tc (upair X X)) (fun z => ChnW omega (tc (upair X X)) (FinSeq (tc (upair X X))) X z) ↔
        z ∈ tc (upair X X) ∧ ChnW omega (tc (upair X X)) (FinSeq (tc (upair X X))) X z := fun z => by
      rw [mem_sep (by unfold ChnW; prove_def)]
    refine ((hd z).1 (tc_subset (fun x hx y hy => ?_) (fun w hw => ?_) z hz)).2
    · obtain ⟨h1, s, hs, k, hk, e, he, he0, h2, rfl, h3⟩ := (hd x).1 hx
      obtain rfl := eq_empty_iff.2 he0
      have hyT := hT _ h1 y hy
      -- the sequence `s ↾ (k + 1)`, followed by `y`
      obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
      have hsk : succ k ∈ (omega : V) := succ_mem_omega hk
      let r : V := lam (succ k) (app s)
      have hr0 : ∀ i, i ∈ succ k → app s i ∈ tc (upair X X) := fun i hi => by
        have hi' := isOrd_omega.trans hi hsk
        refine omega_induction (P := fun i => i ∈ succ k → app s i ∈ tc (upair X X)) (by prove_def)
          (fun _ => h2 ▸ hX) (fun i hi ih hik => ?_) hi' hi
        have h4 : i ∈ k := by
          rcases mem_succ.1 hik with h5 | h5
          · exact (isOrd_omega.mem hk).trans (mem_succ.2 (.inr rfl)) h5
          · exact h5 ▸ mem_succ.2 (.inr rfl)
        obtain ⟨_, -, rfl, y, h5, rfl, -⟩ := h3 i h4
        exact h5
      have hr : IsFunc r (succ k) (tc (upair X X)) := (isFn_lam _).isFunc fun i hi => by
        rw [app_lam hi]; exact hr0 i hi
      have hr1 : ∀ i, i ∈ succ k → app (snoc r y) i = app s i := fun i hi => by
        rw [app_snoc_of_mem hr hyT hi, app_lam hi]
      have hk0 : ∅ ∈ succ k := by
        rcases isOrd_empty.trichotomy (isOrd_omega.mem hk) with h | h | h
        · exact mem_succ.2 (.inl h)
        · exact h ▸ mem_succ.2 (.inr rfl)
        · exact (notMem_empty _ h).elim
      refine (hd y).2 ⟨hyT, snoc r y, snoc_mem_FinSeq (mem_FinSeq.2 ⟨_, hsk, hr⟩) hyT, succ k, hsk, ∅,
        empty_mem_omega, notMem_empty, by rw [hr1 _ hk0]; exact h2, (app_snoc_last hr hyT).symm, fun i hi => ?_⟩
      have hi' := isOrd_omega.trans hi hsk
      refine ⟨_, succ_mem_omega hi', rfl, ?_⟩
      rcases mem_succ.1 hi with h4 | rfl
      · obtain ⟨_, -, rfl, w, h5, rfl, x, h6, rfl, h7⟩ := h3 i h4
        have h8 : succ i ∈ succ k := ((isOrd_omega.mem hi').succ.mem_succ_iff (isOrd_omega.mem hk)).2 fun z hz =>
          (mem_succ.1 hz).elim (fun h => (isOrd_omega.mem hk).trans h h4) fun h => h ▸ h4
        exact ⟨_, h5, (hr1 _ h8).symm, _, h6, (hr1 _ hi).symm, h7⟩
      · exact ⟨_, hyT, (app_snoc_last hr hyT).symm, _, h1, (hr1 _ hi).symm, hy⟩
    · obtain rfl : w = X := by simpa using hw
      refine (hd w).2 ⟨hX, snoc ∅ w, snoc_mem_FinSeq (empty_mem_FinSeq _) hX, ∅, empty_mem_omega, ∅,
        empty_mem_omega, notMem_empty, ?_, ?_, fun i hi => (notMem_empty i hi).elim⟩
      all_goals
        obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 (empty_mem_FinSeq (tc (upair w w)))
        obtain rfl : m = ∅ := by
          rw [← hs.dom_eq]; exact eq_empty_iff.2 fun z hz => let ⟨y, h⟩ := mem_dom.1 hz; notMem_empty _ h
        exact (app_snoc_last hs hX).symm

/-- The bounded description of `V_ω`. -/
theorem voW_iff : VoW omega W F ↔ W = Vs omega ∧ F = FinSeq W := by
  have hz : ∀ {x y z : V}, (∀ u, u ∈ x → u ∈ z) ∧ y ∈ z ∧ (∀ u, u ∈ z → u ∈ x ∨ u = y) ↔ z = x ∪ upair y y :=
    fun {x y z} => by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine SetModel.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩
        · simpa using h3 u hu
        · rcases mem_union.1 hu with h | h
          · exact h1 u h
          · obtain rfl : u = y := by simpa using h
            exact h2
      · rintro rfl
        exact ⟨fun u hu => by simp [hu], by simp, fun u hu => by simpa using hu⟩
  rw [eq_Vs_omega_iff]
  constructor
  · rintro ⟨h1, h2, ⟨e, he, he0⟩, h3, h4⟩
    obtain rfl := seqW_iff.1 h2
    obtain rfl := eq_empty_iff.2 he0
    refine ⟨⟨fun x hx y hy => h1 x hx y hy, he, fun x hx y hy => ?_, fun x hx => ?_⟩, rfl⟩
    · obtain ⟨z, h5, h6⟩ := h3 x hx y hy
      exact hz.1 h6 ▸ h5
    · obtain ⟨s, hs, h5⟩ := h4 x hx
      refine ⟨s, hs, fun y hy => ?_⟩
      obtain ⟨i, -, h6⟩ := h5 y hy
      obtain ⟨m, hm, hs'⟩ := mem_FinSeq.1 hs
      exact ⟨i, mem_dom.2 ⟨y, h6⟩, (hs'.opair_mem_iff (opair_mem_prod.1 (hs'.1 _ h6)).1).1 h6⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨fun x hx y hy => h1 x hx y hy, seqW_iff.2 rfl, ⟨∅, h2, notMem_empty⟩, fun x hx y hy =>
      ⟨_, h3 x hx y hy, hz.2 rfl⟩, fun x hx => ?_⟩
    obtain ⟨s, hs, h5⟩ := h4 x hx
    refine ⟨s, hs, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := h5 y hy
    obtain ⟨m, hm, hs'⟩ := mem_FinSeq.1 hs
    rw [hs'.dom_eq] at hi
    exact ⟨i, isOrd_omega.trans hi hm, hs'.opair_app_mem hi⟩

/-- The bounded description of a definable subset. -/
theorem dfI_iff {c s y : V} (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq Q) :
    DfI omega Q (FinSeq Q) (lam (Vs omega) (Sat Q)) c s y ↔
      y ⊆ Q ∧ ∀ x, x ∈ Q → (x ∈ y ↔ snoc s x ∈ Sat Q c) := by
  unfold DfI
  rw [app_lam hc]
  refine and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun hx => iff_congr Iff.rfl ?_)
  constructor
  · rintro ⟨t, -, h1, h2⟩; exact (snocW_iff hs).1 h1 ▸ h2
  · exact fun h => ⟨_, snoc_mem_FinSeq hs hx, (snocW_iff hs).2 rfl, h⟩

/-- The bounded description of the set of the definable subsets of `Q`. -/
theorem pdW_iff : PdW omega (Vs omega) Q (FinSeq Q) (lam (Vs omega) (Sat Q)) P ↔ P = PDef Q := by
  constructor
  · rintro ⟨h1, h2⟩
    refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨c, hc, s, hs, h⟩ := h1 y hy
      obtain ⟨h3, h4⟩ := (dfI_iff hc hs).1 h
      exact mem_PDef.2 ⟨h3, c, hc, s, hs, h4⟩
    · obtain ⟨hy, c, hc, s, hs, h3⟩ := mem_PDef.1 hy
      obtain ⟨y', hy', h⟩ := h2 c hc s hs
      obtain ⟨h4, h5⟩ := (dfI_iff hc hs).1 h
      rwa [show y = y' from SetModel.ext fun x => ⟨fun hx => (h5 x (hy x hx)).2 ((h3 x (hy x hx)).1 hx),
        fun hx => (h3 x (h4 x hx)).2 ((h5 x (h4 x hx)).1 hx)⟩]
  · rintro rfl
    refine ⟨fun y hy => ?_, fun c hc s hs => ?_⟩
    · obtain ⟨hy, c, hc, s, hs, h3⟩ := mem_PDef.1 hy
      exact ⟨c, hc, s, hs, (dfI_iff hc hs).2 ⟨hy, h3⟩⟩
    · have h : ∀ x, x ∈ sep Q (fun x => snoc s x ∈ Sat Q c) ↔ x ∈ Q ∧ snoc s x ∈ Sat Q c := fun x => mem_sep
      have h' : sep Q (fun x => snoc s x ∈ Sat Q c) ⊆ Q := fun x hx => ((h x).1 hx).1
      have h3 : ∀ x, x ∈ Q → (x ∈ sep Q (fun x => snoc s x ∈ Sat Q c) ↔ snoc s x ∈ Sat Q c) := fun x hx =>
        (h x).trans (and_iff_right hx)
      exact ⟨_, mem_PDef.2 ⟨h', c, hc, s, hs, h3⟩, (dfI_iff hc hs).2 ⟨h', h3⟩⟩

theorem empty_mem_Lv (X γ : V) : ∅ ∈ Lv X γ := (isTrans_Lv X γ).empty_mem ⟨X, self_mem_Lv X γ⟩

/-- A sequence with the bounded description is the sequence of the constructible levels. -/
theorem LvSW.eq (h : LvSW omega (Vs omega) (tc (upair X X)) β B 𝓛 𝓟) (hβ : IsTrans β) {γ : V} (hγ : γ ∈ β) :
    app 𝓛 γ = Lv X γ ∧ app 𝓟 γ = PDef (Lv X γ) := by
  obtain ⟨h1, h2, n₀, -, n₁, -, n₂, -, n₃, -, h3, h4⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := numW_iff.1 h3
  refine mem_induction (P := fun γ => γ ∈ β → app 𝓛 γ = Lv X γ ∧ app 𝓟 γ = PDef (Lv X γ)) (by prove_def)
    (fun γ ih hγ => ?_) γ hγ
  obtain ⟨Q, -, F, -, S, -, P, -, hQ, hP, hF, hS, hPd, h5, h6, h7⟩ := h4 γ hγ
  have hQ' := (h1.opair_mem_iff hγ).1 hQ
  have hP' := (h2.opair_mem_iff hγ).1 hP
  have h8 : ∀ {δ P'}, δ ∈ γ → opair δ P' ∈ 𝓟 → P' = PDef (Lv X δ) := fun hδ h =>
    ((h2.opair_mem_iff (hβ _ hγ _ hδ)).1 h).trans (ih _ hδ (hβ _ hγ _ hδ)).2
  have h9 : Q = Lv X γ := SetModel.ext fun x => by
    rw [mem_Lv]
    constructor
    · intro hx
      refine (h7 x hx).imp_right ?_
      rintro ⟨δ, hδ, P', -, h10, h11⟩
      exact ⟨δ, hδ, h8 hδ h10 ▸ h11⟩
    · rintro (hx | ⟨δ, hδ, hx⟩)
      · exact h5 x hx
      · obtain ⟨P', -, h10, h11⟩ := h6 δ hδ
        exact h11 x (h8 hδ h10 ▸ hx)
  subst h9
  obtain rfl := seqW_iff.1 hF
  obtain rfl := (satW_iff (empty_mem_Lv X γ)).1 hS
  exact ⟨hQ'.symm, hP'.symm.trans (pdW_iff.1 hPd)⟩

/-- A set that contains the witnesses for the bounded description of the levels. -/
noncomputable def bdL (M : V) : V :=
  power M ∪ (power (FinSeq M) ∪ power (prod (Vs omega) (power (FinSeq M))))

/-- The sequence of the constructible levels has the bounded description. -/
theorem lvSW_lv (X : V) {β : V} (hβ : IsTrans β) :
    LvSW omega (Vs omega) (tc (upair X X)) β (bdL (Lv X β)) (lam β (Lv X)) (lam β fun γ => PDef (Lv X γ)) := by
  have h0 := empty_mem_omega (V := V)
  have h2 := succ_mem_omega (succ_mem_omega h0)
  have hP : ∀ {δ}, δ ∈ β → PDef (Lv X δ) ⊆ Lv X β := fun hδ x hx => mem_Lv.2 (.inr ⟨_, hδ, hx⟩)
  have hPB : ∀ {δ}, δ ∈ β → PDef (Lv X δ) ∈ bdL (Lv X β) := fun hδ =>
    mem_union.2 (.inl (mem_power.2 (hP hδ)))
  have hPo : ∀ {δ}, δ ∈ β → opair δ (PDef (Lv X δ)) ∈ lam β fun γ => PDef (Lv X γ) := fun hδ =>
    (mem_lam).2 ⟨_, hδ, rfl⟩
  refine ⟨isFn_lam _, isFn_lam _, _, h0, _, succ_mem_omega h0, _, h2, _, succ_mem_omega h2,
    numW_iff.2 ⟨rfl, rfl, rfl, rfl⟩, fun γ hγ => ?_⟩
  have h3 : Lv X γ ⊆ Lv X β := Lv_mono fun x hx => hβ _ hγ _ hx
  have h4 := FinSeq_mono h3
  refine ⟨Lv X γ, mem_union.2 (.inl (mem_power.2 h3)), FinSeq (Lv X γ),
    mem_union.2 (.inr (mem_union.2 (.inl (mem_power.2 h4)))), lam (Vs omega) (Sat (Lv X γ)),
    mem_union.2 (.inr (mem_union.2 (.inr (mem_power.2 fun p hp => ?_)))), _, hPB hγ, (mem_lam).2 ⟨γ, hγ, rfl⟩,
    hPo hγ, seqW_iff.2 rfl, (satW_iff (empty_mem_Lv X γ)).2 rfl, pdW_iff.2 rfl, fun x hx => mem_Lv.2 (.inl hx),
    fun δ hδ => ⟨_, hPB (hβ _ hγ _ hδ), hPo (hβ _ hγ _ hδ), fun x hx => mem_Lv.2 (.inr ⟨δ, hδ, hx⟩)⟩, fun x hx => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := (mem_lam).1 hp
    exact opair_mem_prod.2 ⟨hc, mem_power.2 fun s hs => h4 s (Sat_subset _ _ s hs)⟩
  · refine (mem_Lv.1 hx).imp_right ?_
    rintro ⟨δ, hδ, h5⟩
    exact ⟨δ, hδ, _, hPB (hβ _ hγ _ hδ), hPo (hβ _ hγ _ hδ), h5⟩

end Values

/-! ### Ranks -/

section Ranks

variable {V : Type u} [L.Structure V] [IsZF V] {ζ M X β : V}

theorem finSeq_mem_Vs (hζ : IsLim ζ) (hω : omega ∈ ζ) (hM : M ∈ Vs ζ) : FinSeq M ∈ Vs ζ :=
  isTrans_mem_Vs hζ (fun _ hs => mem_power.2 (let ⟨_, hn, h⟩ := mem_FinSeq.1 hs
    fun p hp => let ⟨_, _, ha, hb, e⟩ := mem_prod.1 (h.1 p hp)
      e ▸ opair_mem_prod.2 ⟨isOrd_omega.trans ha hn, hb⟩))
    (power_mem_Vs hζ (prod_mem_Vs hζ (ord_mem_Vs hζ hω) hM))

theorem bdL_mem_Vs (hζ : IsLim ζ) (hω : omega ∈ ζ) (hM : M ∈ Vs ζ) : bdL M ∈ Vs ζ :=
  have h := finSeq_mem_Vs hζ hω hM
  union_mem_Vs hζ (power_mem_Vs hζ hM) (union_mem_Vs hζ (power_mem_Vs hζ h)
    (power_mem_Vs hζ (prod_mem_Vs hζ (Vs_mem_Vs hζ hω) (power_mem_Vs hζ h))))

theorem lam_mem_Vs {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hζ : IsLim ζ) (hβ : β ∈ Vs ζ)
    (hM : M ∈ Vs ζ) (h : ∀ x, x ∈ β → F x ⊆ M) : lam β F ∈ Vs ζ :=
  isTrans_mem_Vs hζ (fun _ hp => let ⟨_, hx, e⟩ := (mem_lam hF).1 hp
    e ▸ opair_mem_prod.2 ⟨hx, mem_power.2 (h _ hx)⟩) (prod_mem_Vs hζ hβ (power_mem_Vs hζ hM))

theorem tc_mem_Vs {d : V} (hζ : IsLim ζ) (hd : d ∈ Vs ζ) : tc (upair d d) ∈ Vs ζ := by
  refine isTrans_mem_Vs hζ (tc_subset (isTrans_Vs (isOrd_rk d).succ) fun z hz => ?_)
    (Vs_mem_Vs hζ (hζ.2.2 _ ((mem_Vs hζ.1).1 hd)))
  obtain rfl : z = d := by simpa using hz
  exact mem_Vs_succ_rk z

end Ranks

/-! ### Levels in two models with a common initial part -/

section Span

variable {D U E : Type u} [L.Structure D] [L.Structure U] [L.Structure E] [IsZF U] [IsZF E] (e₁ : EndEmb D U)
  (e₂ : EndEmb D E)

/-- Two models with a common initial part have the same `ω`. -/
theorem span_omega {o : D} : e₁ o = omega ↔ e₂ o = omega :=
  D0.span (P := fun _ c => c 0 = omega) (.isOmega ⟨_, fun _ _ => rfl⟩) e₁ e₂ ![o]

/-- The ranks in two models with a common initial part. -/
theorem span_rk {ζ : U} (hζ : IsLim ζ) (hr : ∀ u, u ∈ Vs ζ → ∃ d, e₁ d = u) {d ρ : D} (hd : e₁ d ∈ Vs ζ)
    (h : e₁ ρ = rk (e₁ d)) : e₂ ρ = rk (e₂ d) := by
  have hT := isTrans_tc (upair (e₁ d) (e₁ d))
  have hdT : e₁ d ∈ tc (upair (e₁ d) (e₁ d)) := subset_tc _ _ (by simp)
  have hrd := hζ.2.2 _ ((mem_Vs hζ.1).1 hd)
  obtain ⟨T, hTe⟩ := hr _ (tc_mem_Vs hζ hd)
  obtain ⟨r, hre⟩ := hr _ (lam_mem_Vs (F := rk) (by prove_def) hζ (tc_mem_Vs hζ hd) (ord_mem_Vs hζ hrd)
    fun x hx => by
      have h1 : x ∈ Vs (succ (rk (e₁ d))) := tc_subset (isTrans_Vs (isOrd_rk _).succ) (fun z hz => by
        obtain rfl : z = e₁ d := by simpa using hz
        exact mem_Vs_succ_rk _) x hx
      exact (isOrd_rk _).succ.1 _ ((mem_Vs (isOrd_rk _).succ).1 h1))
  have h1 : (∀ x, x ∈ e₂ T → ∀ y, y ∈ x → y ∈ e₂ T) ∧ RkW (e₂ T) (e₂ r) ∧ opair (e₂ d) (e₂ ρ) ∈ e₂ r :=
    (D0.span (P := fun _ c => (∀ x, x ∈ c 0 → ∀ y, y ∈ x → y ∈ c 0) ∧ RkW (c 0) (c 1) ∧ opair (c 2) (c 3) ∈ c 1)
      (.and (.isTrans ⟨_, fun _ _ => rfl⟩) (.and (.rkW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.opairMem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) e₁ e₂ ![T, r, d, ρ]).1 (by
      change (∀ x, x ∈ e₁ T → ∀ y, y ∈ x → y ∈ e₁ T) ∧ RkW (e₁ T) (e₁ r) ∧ opair (e₁ d) (e₁ ρ) ∈ e₁ r
      rw [hTe, hre, h]
      exact ⟨fun x hx y hy => hT x hx y hy, (rkW_iff hT).2 rfl, (mem_lam).2 ⟨_, hdT, rfl⟩⟩)
  obtain ⟨h2, h3, h4⟩ := h1
  rw [(rkW_iff fun x hx y hy => h2 x hx y hy).1 h3] at h4
  obtain ⟨x, -, h5⟩ := (mem_lam).1 h4
  obtain ⟨rfl, h6⟩ := opair_inj.1 h5
  exact h6

/-- **The constructible levels in two models with a common initial part.** If `L_β(X)` in the sense
of `U` belongs to the common part, then the levels `L_γ(X)`, for `γ < β`, of the two models are
given by the same elements of the common part. -/
theorem exists_span_Lv {ζ : U} (hζ : IsLim ζ) (hω : omega ∈ ζ) (hr : ∀ u, u ∈ Vs ζ → ∃ d, e₁ d = u) {X β : D}
    (hβ : IsTrans β) (hβζ : e₁ β ∈ Vs ζ) (hL : Lv (e₁ X) (e₁ β) ∈ Vs ζ) {γ : D} (hγ : γ ∈ β) :
    ∃ Q : D, e₁ Q = Lv (e₁ X) (e₁ γ) ∧ e₂ Q = Lv (e₂ X) (e₂ γ) := by
  have hT : tc (upair (e₁ X) (e₁ X)) ∈ Vs ζ := isTrans_mem_Vs hζ (fun x hx => mem_Lv.2 (.inl hx)) hL
  have hW := Vs_mem_Vs hζ hω
  have hP : ∀ {δ}, δ ∈ e₁ β → PDef (Lv (e₁ X) δ) ⊆ Lv (e₁ X) (e₁ β) := fun hδ x hx =>
    mem_Lv.2 (.inr ⟨_, hδ, hx⟩)
  have hβ' : IsTrans (e₁ β) := e₁.isTrans_iff.2 hβ
  obtain ⟨o, ho⟩ := hr _ (ord_mem_Vs hζ hω)
  obtain ⟨W, hWe⟩ := hr _ hW
  obtain ⟨F, hF⟩ := hr _ (finSeq_mem_Vs hζ hω hW)
  obtain ⟨T, hTe⟩ := hr _ hT
  obtain ⟨T', hT'⟩ := hr _ (finSeq_mem_Vs hζ hω hT)
  obtain ⟨B, hB⟩ := hr _ (bdL_mem_Vs hζ hω hL)
  obtain ⟨S, hS⟩ := hr _ (lam_mem_Vs (F := Lv (e₁ X)) (by prove_def) hζ hβζ hL fun δ hδ =>
    Lv_mono fun x hx => hβ' _ hδ _ hx)
  obtain ⟨P, hPe⟩ := hr _ (lam_mem_Vs (F := fun γ => PDef (Lv (e₁ X) γ)) (by prove_def) hζ hβζ hL fun δ hδ => hP hδ)
  have h0 : e₂ o = omega := (span_omega e₁ e₂).1 ho
  have h1 : VoW (e₂ o) (e₂ W) (e₂ F) := (D0.span d0_voW e₁ e₂ ![o, W, F]).1 (by
    change VoW (e₁ o) (e₁ W) (e₁ F); rw [ho, hWe, hF]; exact voW_iff.2 ⟨rfl, rfl⟩)
  have h2 : TcW (e₂ o) (e₂ X) (e₂ T) (e₂ T') := (D0.span d0_tcW e₁ e₂ ![o, X, T, T']).1 (by
    change TcW (e₁ o) (e₁ X) (e₁ T) (e₁ T'); rw [ho, hTe, hT']; exact tcW_iff.2 ⟨rfl, rfl⟩)
  have h3 : LvSW (e₂ o) (e₂ W) (e₂ T) (e₂ β) (e₂ B) (e₂ S) (e₂ P) :=
    (D0.span d0_lvSW e₁ e₂ ![o, W, T, β, B, S, P]).1 (by
      change LvSW (e₁ o) (e₁ W) (e₁ T) (e₁ β) (e₁ B) (e₁ S) (e₁ P)
      rw [ho, hWe, hTe, hB, hS, hPe]; exact lvSW_lv _ hβ')
  rw [h0] at h1 h2 h3
  rw [(voW_iff.1 h1).1, (tcW_iff.1 h2).1] at h3
  obtain ⟨Q, hQ⟩ := hr (Lv (e₁ X) (e₁ γ)) (isTrans_mem_Vs hζ (Lv_mono fun x hx => hβ' _ (e₁.mem_iff.2 hγ) _ hx) hL)
  refine ⟨Q, hQ, ?_⟩
  have h4 : opair (e₁ γ) (e₁ Q) ∈ e₁ S := by
    rw [hS, hQ]; exact (mem_lam).2 ⟨_, e₁.mem_iff.2 hγ, rfl⟩
  have h5 : opair (e₂ γ) (e₂ Q) ∈ e₂ S := (D0.span (P := fun _ c => opair (c 0) (c 1) ∈ c 2)
    (.opairMem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) e₁ e₂ ![γ, Q, S]).1 h4
  rw [(h3.1.opair_mem_iff (e₂.mem_iff.2 hγ)).1 h5]
  exact (h3.eq (e₂.isTrans_iff.2 hβ) (e₂.mem_iff.2 hγ)).1

end Span

end DerivedModel
