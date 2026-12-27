module

public import DerivedModel.Section2.MeasureLemmas
public import DerivedModel.Section9.Theorem9_1Measure

/-!
# Ranks of positions in a game on sets of finite sequences of reals

Let two players choose reals in turns. The digits of the reals of a run are read as the digits of
one real: `dgs p` is the initial segment of this real that a position `p` decides. Let `T` be a tree
on `ω × κ` whose projection is the set of the runs that a player loses. Let `𝒬` be a set of nonempty
sets of positions, the conditions. The player who moves at the elements of `E` wants to rank the
attempts to find a branch of `T` along the run.

* `RkStep E T κ 𝒬 Y C t`: the step of the definition. If the opponent moves at `k = dom t`, then for
  all conditions `C' ⊆ C` with the digits `s` and `(s, t) ∈ T`, all conditions `D` over `C'` and all
  `α < κ` the pair `(D, t ⌢ α)` is in `Y`. If the player moves at `k`, then such `C'` are dense
  below `C`, with the existence of `D` in place of all `D`.
* `RkL E T κ 𝒬 α`: the set of the pairs `(C, t)` of rank at most `α`.
* `rnk E T κ 𝒬 p t`: the least rank of a pair `(C, t)` with `p ∈ C`.
* `Ranked.of_dense`: if the conditions with a rank are dense below `C`, then `C` has a rank.
* `exists_common_branch`: if the empty position has no rank for the two players with the trees `T`
  and `T'`, then the projections of `T` and `T'` have a common element.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 13.3. The ranks take the
  place of the auxiliary games of Lemma 13.17 there, and the conditions that of the partial order
  from `HOD`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Definitions -/

/-- The digits that the position `p` decides: the digit with the number `⟨m, i⟩` is the digit `i` of
the move `m`. -/
noncomputable def dgs (p : V) : V := lam (dom p) fun i => app (app p (prl i)) (prr i)

/-- The elements of `C` have the digits `s`. -/
def Dcd (C s : V) : Prop := ∀ p, p ∈ C → dgs p = s

/-- The condition `D` consists of extensions by one move of elements of `C`. -/
def Over (k C D : V) : Prop := D ⊆ pw (Rl V) (succ k) ∧ ∀ u, u ∈ D → rst u k ∈ C

/-- The step at a move of the opponent. -/
def RkOpp (T κ 𝒬 Y C t : V) : Prop := ∀ C' s D α, C' ∈ 𝒬 → C' ⊆ C → Dcd C' s → opair s t ∈ T →
  D ∈ 𝒬 → Over (dom t) C' D → α ∈ κ → opair D (snoc t α) ∈ Y

/-- The step at a move of the player. -/
def RkPl (T κ 𝒬 Y C t : V) : Prop := ∀ C', C' ∈ 𝒬 → C' ⊆ C → ∃ C'' s, C'' ∈ 𝒬 ∧ C'' ⊆ C' ∧ Dcd C'' s ∧
  (opair s t ∈ T → ∃ D, D ∈ 𝒬 ∧ Over (dom t) C'' D ∧ ∀ α, α ∈ κ → opair D (snoc t α) ∈ Y)

/-- The step of the definition of the ranks. -/
def RkStep (E T κ 𝒬 Y C t : V) : Prop :=
  (dom t ∉ E → RkOpp T κ 𝒬 Y C t) ∧ (dom t ∈ E → RkPl T κ 𝒬 Y C t)

section Definable

variable {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V}

@[defn] protected theorem DT.dgs (h₀ : DT f₀) : DT fun c => dgs (f₀ c) := by
  unfold DerivedModel.dgs; prove_def

@[defn] protected theorem DP.dcd (h₀ : DT f₀) (h₁ : DT f₁) : DP fun c => Dcd (f₀ c) (f₁ c) := by
  unfold DerivedModel.Dcd; prove_def

@[defn] protected theorem DP.over (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) :
    DP fun c => Over (f₀ c) (f₁ c) (f₂ c) := by unfold DerivedModel.Over; prove_def

@[defn] protected theorem DP.rkOpp (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DP fun c => RkOpp (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.RkOpp; prove_def

@[defn] protected theorem DP.rkPl (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DP fun c => RkPl (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.RkPl; prove_def

@[defn] protected theorem DP.rkStep (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => RkStep (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold DerivedModel.RkStep; prove_def

end Definable

/-- The pairs of rank at most `α`. -/
noncomputable def RkL (E T κ 𝒬 α : V) : V := recV (fun α g => sep (prod 𝒬 (FinSeq κ)) fun z =>
  RkStep E T κ 𝒬 (bigU α (app g)) (pfst z) (psnd z)) α

@[defn] protected theorem DT.rkL {f₀ f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => RkL (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.RkL; prove_def

/-- The pair `(C, t)` has a rank. -/
def Ranked (E T κ 𝒬 C t : V) : Prop := ∃ α, IsOrd α ∧ opair C t ∈ RkL E T κ 𝒬 α

/-- The position `p` has a rank at `t`. -/
def HasRk (E T κ 𝒬 p t : V) : Prop := ∃ C, C ∈ 𝒬 ∧ p ∈ C ∧ Ranked E T κ 𝒬 C t

/-- The rank of the position `p` at `t`. -/
noncomputable def rnk (E T κ 𝒬 p t : V) : V :=
  lst fun α => ∃ C, C ∈ 𝒬 ∧ p ∈ C ∧ opair C t ∈ RkL E T κ 𝒬 α

section Definable

variable {f₀ f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V}

@[defn] protected theorem DP.ranked (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DP fun c => Ranked (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.Ranked; prove_def

@[defn] protected theorem DP.hasRk (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DP fun c => HasRk (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.HasRk; prove_def

@[defn] protected theorem DT.rnk (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) : DT fun c => rnk (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.rnk; prove_def

end Definable

section Uniform

variable {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.dgs (h₀ : UT f₀) : UT fun A c => dgs (f₀ A c) := by
  unfold DerivedModel.dgs; prove_up

@[defnu] protected theorem UP.dcd (h₀ : UT f₀) (h₁ : UT f₁) :
    UP fun A c => Dcd (f₀ A c) (f₁ A c) := by unfold DerivedModel.Dcd; prove_up

@[defnu] protected theorem UP.over (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) :
    UP fun A c => Over (f₀ A c) (f₁ A c) (f₂ A c) := by unfold DerivedModel.Over; prove_up

@[defnu] protected theorem UP.rkOpp (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UP fun A c => RkOpp (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.RkOpp; prove_up

@[defnu] protected theorem UP.rkPl (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UP fun A c => RkPl (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.RkPl; prove_up

@[defnu] protected theorem UP.rkStep (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => RkStep (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.RkStep; prove_up

@[defnu] protected theorem UT.rkL (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => RkL (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold DerivedModel.RkL; prove_up

@[defnu] protected theorem UP.ranked (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UP fun A c => Ranked (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.Ranked; prove_up

@[defnu] protected theorem UP.hasRk (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UP fun A c => HasRk (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.HasRk; prove_up

@[defnu] protected theorem UT.rnk (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UT fun A c => rnk (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.rnk; prove_up

end Uniform

/-! ### The levels -/

section Levels

variable {E T κ 𝒬 Y Y' C C' D t α β k : V}

theorem RkStep.mono (h : RkStep E T κ 𝒬 Y C t) (hY : Y ⊆ Y') : RkStep E T κ 𝒬 Y' C t := by
  refine ⟨fun hk C' s D α h1 h2 h3 h4 h5 h6 h7 => hY _ (h.1 hk C' s D α h1 h2 h3 h4 h5 h6 h7),
    fun hk C' h1 h2 => ?_⟩
  obtain ⟨C'', s, h3, h4, h5, h6⟩ := h.2 hk C' h1 h2
  exact ⟨C'', s, h3, h4, h5, fun h7 => let ⟨D, h8, h9, h10⟩ := h6 h7
    ⟨D, h8, h9, fun α hα => hY _ (h10 α hα)⟩⟩

theorem mem_RkL : opair C t ∈ RkL E T κ 𝒬 α ↔ (C ∈ 𝒬 ∧ t ∈ FinSeq κ) ∧
    RkStep E T κ 𝒬 (bigU α (RkL E T κ 𝒬)) C t := by
  rw [RkL, recV_eq, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact and_congr_right fun _ => iff_of_eq (congrArg (fun Y => RkStep E T κ 𝒬 Y C t)
    (bigU_congr fun y hy => app_lam hy))

theorem RkL_mono (h : α ⊆ β) (h1 : opair C t ∈ RkL E T κ 𝒬 α) : opair C t ∈ RkL E T κ 𝒬 β := by
  obtain ⟨h2, h3⟩ := mem_RkL.1 h1
  refine mem_RkL.2 ⟨h2, h3.mono fun z hz => ?_⟩
  obtain ⟨γ, hγ, hz⟩ := (mem_bigU).1 hz
  exact (mem_bigU).2 ⟨γ, h γ hγ, hz⟩

/-- The set of the pairs with a rank. -/
noncomputable def RkS (E T κ 𝒬 : V) : V :=
  sep (prod 𝒬 (FinSeq κ)) fun z => Ranked E T κ 𝒬 (pfst z) (psnd z)

theorem Ranked.mem (h : Ranked E T κ 𝒬 C t) : C ∈ 𝒬 ∧ t ∈ FinSeq κ :=
  let ⟨_, _, h⟩ := h; (mem_RkL.1 h).1

theorem mem_RkS : opair C t ∈ RkS E T κ 𝒬 ↔ Ranked E T κ 𝒬 C t := by
  rw [RkS, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact and_iff_right_of_imp fun h => h.mem

/-- A pair has a rank if and only if the step holds for the set of the pairs with a rank. -/
theorem ranked_iff : Ranked E T κ 𝒬 C t ↔ (C ∈ 𝒬 ∧ t ∈ FinSeq κ) ∧
    RkStep E T κ 𝒬 (RkS E T κ 𝒬) C t := by
  constructor
  · rintro ⟨α, hα, h⟩
    obtain ⟨h1, h2⟩ := mem_RkL.1 h
    refine ⟨h1, h2.mono fun z hz => ?_⟩
    obtain ⟨β, hβ, hz⟩ := (mem_bigU).1 hz
    obtain ⟨C', t', rfl⟩ : ∃ C' t', z = opair C' t' := by
      rw [RkL, recV_eq, mem_sep] at hz
      obtain ⟨a, b, -, -, h⟩ := mem_prod.1 hz.1
      exact ⟨a, b, h⟩
    exact mem_RkS.2 ⟨β, hα.mem hβ, hz⟩
  · rintro ⟨h1, h2⟩
    -- an ordinal above all ranks
    let r : V → V := fun z => lst fun α => z ∈ RkL E T κ 𝒬 α
    have hr : DT fun c : Fin 1 → V => r (c 0) := by prove_def
    refine ⟨bigU (prod 𝒬 (FinSeq κ)) fun z => succ (r z), isOrd_sUnion fun β hβ => ?_,
      mem_RkL.2 ⟨h1, h2.mono fun z hz => ?_⟩⟩
    · obtain ⟨q, -, rfl⟩ := (mem_repl).1 hβ
      exact (isOrd_lst _).succ
    · obtain ⟨hz1, hz2⟩ := (mem_sep).1 hz
      obtain ⟨C', t', -, -, rfl⟩ := mem_prod.1 hz1
      rw [pfst_opair, psnd_opair] at hz2
      obtain ⟨α, hα, h3⟩ := hz2
      exact (mem_bigU).2 ⟨r (opair C' t'), (mem_bigU).2 ⟨_, hz1, mem_succ.2 (.inr rfl)⟩,
        (lst_spec (P := fun α => opair C' t' ∈ RkL E T κ 𝒬 α) hα h3).2.1⟩

theorem HasRk.spec {p : V} (h : HasRk E T κ 𝒬 p t) : IsOrd (rnk E T κ 𝒬 p t) ∧
    ∃ C, C ∈ 𝒬 ∧ p ∈ C ∧ opair C t ∈ RkL E T κ 𝒬 (rnk E T κ 𝒬 p t) := by
  obtain ⟨C, hC, hp, α, hα, h1⟩ := h
  obtain ⟨h2, h3, -⟩ := lst_spec (P := fun α => ∃ C, C ∈ 𝒬 ∧ p ∈ C ∧ opair C t ∈ RkL E T κ 𝒬 α) hα
    ⟨C, hC, hp, h1⟩
  exact ⟨h2, h3⟩

theorem rnk_subset {p : V} (hα : IsOrd α) (hC : C ∈ 𝒬) (hp : p ∈ C) (h : opair C t ∈ RkL E T κ 𝒬 α) :
    HasRk E T κ 𝒬 p t ∧ rnk E T κ 𝒬 p t ⊆ α :=
  ⟨⟨C, hC, hp, α, hα, h⟩, lst_subset (P := fun α => ∃ C, C ∈ 𝒬 ∧ p ∈ C ∧ opair C t ∈ RkL E T κ 𝒬 α) hα
    ⟨C, hC, hp, h⟩⟩

/-- A pair of a smaller level gives a smaller rank. -/
theorem rnk_mem_of_mem_bigU {p : V} (hα : IsOrd α) (hC : C ∈ 𝒬) (hp : p ∈ C)
    (h : opair C t ∈ bigU α (RkL E T κ 𝒬)) : HasRk E T κ 𝒬 p t ∧ rnk E T κ 𝒬 p t ∈ α := by
  obtain ⟨β, hβ, h⟩ := (mem_bigU).1 h
  obtain ⟨h1, h2⟩ := rnk_subset (hα.mem hβ) hC hp h
  exact ⟨h1, h1.spec.1.mem_of_subset_of_mem hα h2 hβ⟩

end Levels

/-! ### Digits -/

section Digits

variable {p k : V}

theorem prl_mem_of_mem (hk : k ∈ (omega : V)) {i : V} (hi : i ∈ k) : prl i ∈ k := by
  by_cases h0 : i = ∅
  · subst h0
    rcases lst_eq_iff.1 (rfl : prl (∅ : V) = _) with ⟨-, ⟨j, hj, hm, h⟩, -⟩ | ⟨-, h⟩
    · exact (pr_ne hm hj h.symm).elim
    · rw [h]; exact hi
  · obtain ⟨m, j, hm, hj, rfl⟩ := exists_pr (mem_omega_of_mem hk hi) h0
    rw [prl_pr hm hj]
    exact (isOrd_of_mem_omega hk).trans (mem_pr hm hj).1 hi

theorem dgs_mem_pw (hp : p ∈ pw (Rl V) k) : dgs p ∈ pw (omega : V) k := by
  have hk := mem_omega_of_mem_pw hp
  have hf := (mem_pw_iff hk).1 hp
  refine (mem_pw_iff hk).2 ?_
  rw [dgs, hf.dom_eq]
  exact (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]
    exact (mem_Rl.1 (hf.app_mem (prl_mem_of_mem hk hi))).app_mem (prr_mem_omega i)

theorem dgs_mem_FinSeq (hp : p ∈ FinSeq (Rl V)) : dgs p ∈ FinSeq (omega : V) :=
  pw_subset _ (dgs_mem_pw (mem_pw_dom hp))

theorem dgs_rst (hp : p ∈ FinSeq (Rl V)) (hk : k ∈ (omega : V)) (h : k ⊆ dom p) :
    dgs (rst p k) = rst (dgs p) k := by
  have hf := isFunc_of_mem_FinSeq hp
  have h1 : IsFn (dgs p) (dom p) := isFn_lam _
  have h2 : IsFn (dgs (rst p k)) (dom (rst p k)) := isFn_lam _
  rw [dom_rst hp h] at h2
  refine h2.ext (h1.rst h) fun i hi => ?_
  rw [h1.app_rst h hi, dgs, app_lam (by rwa [dom_rst hp h]), dgs, app_lam (h i hi),
    hf.app_rst h (prl_mem_of_mem hk hi)]

/-- The real that a sequence of reals codes. -/
noncomputable def rds (x : V) : V := lam omega fun i => app (app x (prl i)) (prr i)

theorem rds_mem {x : V} (hx : IsFunc x omega (Rl V)) : rds x ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]
    exact (mem_Rl.1 (hx.app_mem (prl_mem_omega i))).app_mem (prr_mem_omega i))

theorem dgs_rst_branch {x : V} (hx : IsFunc x omega (Rl V)) (hk : k ∈ (omega : V)) :
    dgs (rst x k) = rst (rds x) k := by
  have hs := mem_omega_subset hk
  have h1 : IsFn (rds x) omega := isFn_lam _
  have h2 : IsFn (dgs (rst x k)) (dom (rst x k)) := isFn_lam _
  rw [dom_rst_branch hx hk] at h2
  refine h2.ext (h1.rst hs) fun i hi => ?_
  rw [h1.app_rst hs hi, dgs, app_lam (by rwa [dom_rst_branch hx hk]), rds, app_lam (hs i hi),
    hx.app_rst hs (prl_mem_of_mem hk hi)]

end Digits

/-! ### Conditions -/

/-- The closure properties of the set of conditions that the ranks need. -/
structure IsCds (𝒬 : V) : Prop where
  ne : ∀ C, C ∈ 𝒬 → ∃ p, p ∈ C
  sub : ∀ C, C ∈ 𝒬 → ∃ k, k ∈ (omega : V) ∧ C ⊆ pw (Rl V) k
  /-- the empty position -/
  one : pw (Rl V) ∅ ∈ 𝒬
  /-- the positions with given digits -/
  dig : ∀ p, p ∈ FinSeq (Rl V) → sep (pw (Rl V) (dom p)) (fun q => dgs q = dgs p) ∈ 𝒬
  inter : ∀ C C', C ∈ 𝒬 → C' ∈ 𝒬 → (∃ p, p ∈ C ∧ p ∈ C') → C ∩ C' ∈ 𝒬
  /-- the restrictions of the elements to `k` -/
  proj : ∀ D k, D ∈ 𝒬 → k ∈ (omega : V) → D ⊆ pw (Rl V) (succ k) → repl D (fun u => rst u k) ∈ 𝒬
  /-- the extensions of the elements by one move -/
  lift : ∀ C k, C ∈ 𝒬 → k ∈ (omega : V) → C ⊆ pw (Rl V) k →
    sep (pw (Rl V) (succ k)) (fun u => rst u k ∈ C) ∈ 𝒬

section Conditions

variable {E T κ 𝒬 C C' D t k : V}

/-- **Density.** If the conditions with a rank are dense below `C`, then `C` has a rank. -/
theorem Ranked.of_dense (hQ : IsCds 𝒬) (hE : ∀ k, k ∈ (omega : V) → k ∉ E → succ k ∈ E)
    (hC : C ∈ 𝒬) (ht : t ∈ FinSeq κ)
    (h : ∀ C', C' ∈ 𝒬 → C' ⊆ C → ∃ C'', C'' ∈ 𝒬 ∧ C'' ⊆ C' ∧ Ranked E T κ 𝒬 C'' t) :
    Ranked E T κ 𝒬 C t := by
  -- the moves of the player
  have key : ∀ C t, C ∈ 𝒬 → t ∈ FinSeq κ → dom t ∈ E →
      (∀ C', C' ∈ 𝒬 → C' ⊆ C → ∃ C'', C'' ∈ 𝒬 ∧ C'' ⊆ C' ∧ Ranked E T κ 𝒬 C'' t) →
        Ranked E T κ 𝒬 C t := fun C t hC ht hk h => by
    refine ranked_iff.2 ⟨⟨hC, ht⟩, fun hk' => (hk' hk).elim, fun _ C' hC' hCC' => ?_⟩
    obtain ⟨C₁, h1, h2, h3⟩ := h C' hC' hCC'
    obtain ⟨C₂, s, h4, h5, h6, h7⟩ := (ranked_iff.1 h3).2.2 hk C₁ h1 (Subset.refl _)
    exact ⟨C₂, s, h4, Subset.trans h5 h2, h6, h7⟩
  by_cases hk : dom t ∈ E
  · exact key C t hC ht hk h
  -- the moves of the opponent
  have hkω := dom_mem_omega ht
  refine ranked_iff.2 ⟨⟨hC, ht⟩, fun _ C' s D α hC' hCC' hs hst hD hDC hα => ?_, fun hk' => (hk hk').elim⟩
  have hta := snoc_mem_FinSeq ht hα
  refine mem_RkS.2 (key D _ hD hta (by rw [dom_snoc ht hα]; exact hE _ hkω hk) fun D' hD' hDD' => ?_)
  -- a condition with a rank below the projection of `D'`
  have h1 := hQ.proj D' (dom t) hD' hkω (Subset.trans hDD' hDC.1)
  have hm : ∀ z, z ∈ repl D' (fun u => rst u (dom t)) ↔ ∃ u, u ∈ D' ∧ z = rst u (dom t) :=
    fun z => mem_repl
  have h2 : repl D' (fun u => rst u (dom t)) ⊆ C' := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := (hm z).1 hz
    exact hDC.2 u (hDD' u hu)
  obtain ⟨C₁, h3, h4, h5⟩ := h _ h1 (Subset.trans h2 hCC')
  have h6 : C₁ ⊆ pw (Rl V) (dom t) := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := (hm z).1 (h4 z hz)
    exact rst_mem_pw (hDC.1 u (hDD' u hu)) hkω (subset_succ_self _)
  have hm' : ∀ u, u ∈ sep (pw (Rl V) (succ (dom t))) (fun u => rst u (dom t) ∈ C₁) ↔
      u ∈ pw (Rl V) (succ (dom t)) ∧ rst u (dom t) ∈ C₁ := fun u => mem_sep
  obtain ⟨p, hp⟩ := hQ.ne C₁ h3
  obtain ⟨u, hu, rfl⟩ := (hm p).1 (h4 p hp)
  have h7 := hQ.inter D' _ hD' (hQ.lift C₁ (dom t) h3 hkω h6)
    ⟨u, hu, (hm' u).2 ⟨hDC.1 u (hDD' u hu), hp⟩⟩
  exact ⟨_, h7, fun z hz => (mem_inter.1 hz).1, mem_RkS.1 ((ranked_iff.1 h5).2.1 hk C₁ s _ α h3
    (Subset.refl _) (fun p hp => hs p (h2 p (h4 p hp))) hst h7
      ⟨fun z hz => hDC.1 z (hDD' z (mem_inter.1 hz).1),
        fun z hz => ((hm' z).1 (mem_inter.1 hz).2).2⟩ hα)⟩

/-- A condition without a rank has a condition below which no condition has a rank. -/
theorem exists_not_ranked (hQ : IsCds 𝒬) (hE : ∀ k, k ∈ (omega : V) → k ∉ E → succ k ∈ E)
    (hC : C ∈ 𝒬) (ht : t ∈ FinSeq κ) (h : ¬ Ranked E T κ 𝒬 C t) :
    ∃ C', C' ∈ 𝒬 ∧ C' ⊆ C ∧ ∀ C'', C'' ∈ 𝒬 → C'' ⊆ C' → ¬ Ranked E T κ 𝒬 C'' t := by
  by_contra hcon
  push Not at hcon
  exact h (.of_dense hQ hE hC ht hcon)

/-- No condition below `C` has a rank at `t`. -/
def NoRk (E T κ 𝒬 C t : V) : Prop := ∀ C', C' ∈ 𝒬 → C' ⊆ C → ¬ Ranked E T κ 𝒬 C' t

@[defn] protected theorem DP.noRk {f₀ f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => NoRk (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.NoRk; prove_def

theorem NoRk.sub (h : NoRk E T κ 𝒬 C t) (hC : C' ⊆ C) : NoRk E T κ 𝒬 C' t := fun C'' h1 h2 =>
  h C'' h1 (Subset.trans h2 hC)

/-- **One move without ranks for both players.** The player with the tree `T` moves. -/
theorem exists_noRk_step {E' T' κ' t' : V} (hQ : IsCds 𝒬)
    (hE : ∀ k, k ∈ (omega : V) → k ∉ E → succ k ∈ E)
    (hE' : ∀ k, k ∈ (omega : V) → k ∉ E' → succ k ∈ E') (hC : C ∈ 𝒬)
    (ht : t ∈ FinSeq κ) (ht' : t' ∈ FinSeq κ') (htt : dom t' = dom t) (hk : dom t ∈ E) (hk' : dom t ∉ E')
    (h : NoRk E T κ 𝒬 C t) (h' : NoRk E' T' κ' 𝒬 C t') :
    ∃ D s α α', D ∈ 𝒬 ∧ Over (dom t) C D ∧ (∀ u, u ∈ D → dgs (rst u (dom t)) = s) ∧ opair s t ∈ T ∧
      opair s t' ∈ T' ∧ α ∈ κ ∧ α' ∈ κ' ∧ NoRk E T κ 𝒬 D (snoc t α) ∧ NoRk E' T' κ' 𝒬 D (snoc t' α') := by
  -- the condition from the first player
  have h1 : ¬ RkPl T κ 𝒬 (RkS E T κ 𝒬) C t := fun h1 => h C hC (Subset.refl _)
    (ranked_iff.2 ⟨⟨hC, ht⟩, fun h2 => (h2 hk).elim, fun _ => h1⟩)
  unfold RkPl at h1
  push Not at h1
  obtain ⟨C₁, hC₁, hCC₁, h1⟩ := h1
  -- the answer of the second player
  have h2 : ¬ RkOpp T' κ' 𝒬 (RkS E' T' κ' 𝒬) C₁ t' := fun h2 => h' C₁ hC₁ hCC₁
    (ranked_iff.2 ⟨⟨hC₁, ht'⟩, fun _ => h2, fun h3 => (hk' (htt ▸ h3)).elim⟩)
  unfold RkOpp at h2
  push Not at h2
  obtain ⟨C₂, s, D, α', hC₂, hCC₂, hs, hst', hD, hDC, hα', h3⟩ := h2
  rw [htt] at hDC
  obtain ⟨D₁, hD₁, hDD₁, h4⟩ := exists_not_ranked hQ hE' hD (snoc_mem_FinSeq ht' hα')
    fun h4 => h3 (mem_RkS.2 h4)
  -- the ordinal of the first player
  obtain ⟨hst, h5⟩ := h1 C₂ s hC₂ hCC₂ hs
  obtain ⟨α, hα, h6⟩ := h5 D₁ hD₁ ⟨Subset.trans hDD₁ hDC.1, fun u hu => hDC.2 u (hDD₁ u hu)⟩
  obtain ⟨D₂, hD₂, hDD₂, h7⟩ := exists_not_ranked hQ hE hD₁ (snoc_mem_FinSeq ht hα)
    fun h7 => h6 (mem_RkS.2 h7)
  have h8 := Subset.trans hDD₂ hDD₁
  exact ⟨D₂, s, α, α', hD₂, ⟨Subset.trans h8 hDC.1, fun u hu =>
    hCC₁ _ (hCC₂ _ (hDC.2 u (h8 u hu)))⟩, fun u hu => hs _ (hDC.2 u (h8 u hu)), hst, hst', hα, hα', h7,
    NoRk.sub h4 hDD₂⟩

/-- **The two players cannot both fail to rank the empty position.** -/
theorem exists_common_branch {E' T' κ' : V} (hQ : IsCds 𝒬)
    (hDC : DCon (prod 𝒬 (prod (FinSeq κ) (FinSeq κ'))))
    (hE : ∀ k, k ∈ (omega : V) → (succ k ∈ E ↔ k ∉ E)) (hE' : ∀ k, k ∈ (omega : V) → (k ∈ E' ↔ k ∉ E))
    (h : ¬ Ranked E T κ 𝒬 (pw (Rl V) ∅) ∅) (h' : ¬ Ranked E' T' κ' 𝒬 (pw (Rl V) ∅) ∅) :
    ∃ x y y', x ∈ Rl V ∧ IsBranch T κ x y ∧ IsBranch T' κ' x y' := by
  have hE1 : ∀ k, k ∈ (omega : V) → k ∉ E → succ k ∈ E := fun k hk h => (hE k hk).2 h
  have hE2 : ∀ k, k ∈ (omega : V) → k ∉ E' → succ k ∈ E' := fun k hk h =>
    (hE' _ (succ_mem_omega hk)).2 fun h1 => h ((hE' k hk).2 ((hE k hk).1 h1))
  -- the states
  let I : V → Prop := fun z => pfst z ⊆ pw (Rl V) (dom (pfst (psnd z))) ∧
    dom (psnd (psnd z)) = dom (pfst (psnd z)) ∧ NoRk E T κ 𝒬 (pfst z) (pfst (psnd z)) ∧
      NoRk E' T' κ' 𝒬 (pfst z) (psnd (psnd z))
  let R : V → V → Prop := fun z w => ∃ s α α', Over (dom (pfst (psnd z))) (pfst z) (pfst w) ∧
    (∀ u, u ∈ pfst w → dgs (rst u (dom (pfst (psnd z)))) = s) ∧ opair s (pfst (psnd z)) ∈ T ∧
      opair s (psnd (psnd z)) ∈ T' ∧ α ∈ κ ∧ α' ∈ κ' ∧ pfst (psnd w) = snoc (pfst (psnd z)) α ∧
        psnd (psnd w) = snoc (psnd (psnd z)) α'
  have hZ : ∀ z, z ∈ sep (prod 𝒬 (prod (FinSeq κ) (FinSeq κ'))) I ↔
      z ∈ prod 𝒬 (prod (FinSeq κ) (FinSeq κ')) ∧ I z := fun z => mem_sep
  have h0 : ∃ C, C ∈ 𝒬 ∧ C ⊆ pw (Rl V) ∅ ∧ NoRk E T κ 𝒬 C ∅ ∧ NoRk E' T' κ' 𝒬 C ∅ := by
    have h1 : ∀ C, C ∈ 𝒬 → C ⊆ pw (Rl V) ∅ → C = pw (Rl V) ∅ := fun C hC h1 => by
      obtain ⟨p, hp⟩ := hQ.ne C hC
      refine Subset.antisymm h1 fun q hq => ?_
      rwa [mem_pw_zero.1 hq, ← mem_pw_zero.1 (h1 p hp)]
    exact ⟨_, hQ.one, Subset.refl _, fun C hC h2 => by rwa [h1 C hC h2],
      fun C hC h2 => by rwa [h1 C hC h2]⟩
  obtain ⟨C₀, hC₀, hC₀', h1, h2⟩ := h0
  obtain ⟨f, hf, hf0, hf1⟩ := (hDC.sub fun z hz => ((hZ z).1 hz).1).exists_seq (R := R)
    (x₀ := opair C₀ (opair ∅ ∅)) ((hZ _).2 ⟨opair_mem_prod.2 ⟨hC₀, opair_mem_prod.2
      ⟨empty_mem_FinSeq _, empty_mem_FinSeq _⟩⟩, by
        simp only [I, pfst_opair, psnd_opair, dom_empty]; exact ⟨hC₀', trivial, h1, h2⟩⟩)
    fun z hz => by
      obtain ⟨hz, h3⟩ := (hZ z).1 hz
      obtain ⟨C, q, hC, hq, rfl⟩ := mem_prod.1 hz
      obtain ⟨t, t', ht, ht', rfl⟩ := mem_prod.1 hq
      simp only [I, pfst_opair, psnd_opair] at h3
      obtain ⟨h3, h4, h5, h6⟩ := h3
      obtain ⟨D, s, α, α', hD, hCD, hs, hst, hst', hα, hα', h7, h8⟩ : ∃ D s α α', D ∈ 𝒬 ∧
          Over (dom t) C D ∧ (∀ u, u ∈ D → dgs (rst u (dom t)) = s) ∧ opair s t ∈ T ∧
          opair s t' ∈ T' ∧ α ∈ κ ∧ α' ∈ κ' ∧ NoRk E T κ 𝒬 D (snoc t α) ∧
            NoRk E' T' κ' 𝒬 D (snoc t' α') := by
        by_cases hk : dom t ∈ E
        · exact exists_noRk_step hQ hE1 hE2 hC ht ht' h4 hk
            (fun h => (hE' _ (dom_mem_omega ht)).1 h hk) h5 h6
        · obtain ⟨D, s, α', α, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := exists_noRk_step hQ hE2 hE1 hC
            ht' ht h4.symm (h4 ▸ (hE' _ (dom_mem_omega ht)).2 hk) (h4 ▸ hk) h6 h5
          rw [h4] at g2 g3
          exact ⟨D, s, α, α', g1, g2, g3, g5, g4, g7, g6, g9, g8⟩
      refine ⟨opair D (opair (snoc t α) (snoc t' α')), (hZ _).2 ⟨opair_mem_prod.2 ⟨hD, opair_mem_prod.2
        ⟨snoc_mem_FinSeq ht hα, snoc_mem_FinSeq ht' hα'⟩⟩, ?_⟩, ?_⟩
      · simp only [I, pfst_opair, psnd_opair, dom_snoc ht hα, dom_snoc ht' hα']
        exact ⟨hCD.1, by rw [h4], h7, h8⟩
      · simp only [R, pfst_opair, psnd_opair]
        exact ⟨s, α, α', hCD, hs, hst, hst', hα, hα', rfl, rfl⟩
  have hfm : ∀ i, i ∈ (omega : V) → pfst (app f i) ∈ 𝒬 ∧ pfst (psnd (app f i)) ∈ FinSeq κ ∧
      psnd (psnd (app f i)) ∈ FinSeq κ' ∧ I (app f i) := fun i hi => by
    obtain ⟨h3, h4⟩ := (hZ _).1 (hf.app_mem hi)
    obtain ⟨C, q, hC, hq, h5⟩ := mem_prod.1 h3
    obtain ⟨t, t', ht, ht', rfl⟩ := mem_prod.1 hq
    refine ⟨?_, ?_, ?_, h4⟩
    all_goals rw [h5]; simp only [pfst_opair, psnd_opair]; assumption
  have hd : ∀ i, i ∈ (omega : V) → dom (pfst (psnd (app f i))) = i := fun i hi => by
    refine omega_induction (P := fun i => dom (pfst (psnd (app f i))) = i) (by prove_def)
      (by rw [hf0, psnd_opair, pfst_opair, dom_empty]) (fun i hi ih => ?_) hi
    obtain ⟨s, α, α', -, -, -, -, hα, -, h3, -⟩ := hf1 i hi
    rw [h3, dom_snoc (hfm i hi).2.1 hα, ih]
  have hd' : ∀ i, i ∈ (omega : V) → dom (psnd (psnd (app f i))) = i := fun i hi =>
    (hfm i hi).2.2.2.2.1.trans (hd i hi)
  -- the branches
  obtain ⟨y, hy, hy1⟩ := exists_branch_of_chain (Z := κ) (c := lam omega fun i => pfst (psnd (app f i)))
    fun i hi => by
      obtain ⟨s, α, α', -, -, -, -, hα, -, h3, -⟩ := hf1 i hi
      rw [app_lam hi, app_lam (succ_mem_omega hi), h3]
      refine ⟨mem_pw.2 ⟨(hfm i hi).2.1, hd i hi⟩, ?_⟩
      have h4 := (isFunc_of_mem_FinSeq (hfm i hi).2.1).rst_snoc hα
      rw [hd i hi] at h4
      exact h4.symm
  obtain ⟨y', hy', hy1'⟩ := exists_branch_of_chain (Z := κ')
    (c := lam omega fun i => psnd (psnd (app f i))) fun i hi => by
      obtain ⟨s, α, α', -, -, -, -, -, hα', -, h3⟩ := hf1 i hi
      rw [app_lam hi, app_lam (succ_mem_omega hi), h3]
      refine ⟨mem_pw.2 ⟨(hfm i hi).2.2.1, hd' i hi⟩, ?_⟩
      have h4 := (isFunc_of_mem_FinSeq (hfm i hi).2.2.1).rst_snoc hα'
      rw [hd' i hi] at h4
      exact h4.symm
  -- the digits
  obtain ⟨c, hc, h3⟩ := exists_fn_of_unique (R := fun i s => ∀ u, u ∈ pfst (app f (succ i)) →
      dgs (rst u i) = s) (omega : V) (fun i hi => by
        obtain ⟨s, α, α', -, h3, -⟩ := hf1 i hi
        rw [hd i hi] at h3
        exact ⟨s, h3⟩) fun i hi s s' h3 h4 => by
      obtain ⟨u, hu⟩ := hQ.ne _ (hfm _ (succ_mem_omega hi)).1
      exact (h3 u hu).symm.trans (h4 u hu)
  have hov : ∀ i, i ∈ (omega : V) → Over i (pfst (app f i)) (pfst (app f (succ i))) := fun i hi => by
    obtain ⟨s, α, α', h3, -⟩ := hf1 i hi
    rwa [hd i hi] at h3
  have hcT : ∀ i, i ∈ (omega : V) → opair (app c i) (rst y i) ∈ T ∧ opair (app c i) (rst y' i) ∈ T' :=
      fun i hi => by
    obtain ⟨s, α, α', -, h4, h5, h6, -⟩ := hf1 i hi
    obtain ⟨u, hu⟩ := hQ.ne _ (hfm _ (succ_mem_omega hi)).1
    rw [hd i hi] at h4
    rw [← h3 i hi u hu, h4 u hu, hy1 i hi, hy1' i hi, app_lam hi, app_lam hi]
    exact ⟨h5, h6⟩
  obtain ⟨x, hx, hx1⟩ := exists_branch_of_chain (Z := (omega : V)) (c := c) fun i hi => by
    have hi' := succ_mem_omega hi
    obtain ⟨u, hu⟩ := hQ.ne _ (hfm _ (succ_mem_omega hi')).1
    have h4 := (hov _ hi').2 u hu
    have h5 := (hov _ hi).1 _ h4
    have h6 : rst (rst u (succ i)) i = rst u i := rst_rst (subset_succ_self i)
    rw [← h3 i hi _ h4, ← h3 _ hi' u hu, h6]
    refine ⟨?_, ?_⟩
    · rw [← h6]; exact dgs_mem_pw (rst_mem_pw h5 hi (subset_succ_self i))
    · rw [← h6]
      exact (dgs_rst (pw_subset _ h5) hi (by rw [(mem_pw.1 h5).2]; exact subset_succ_self i))
  exact ⟨x, y, y', mem_Rl.2 hx, ⟨hy, fun i hi => hx1 i hi ▸ (hcT i hi).1⟩,
    ⟨hy', fun i hi => hx1 i hi ▸ (hcT i hi).2⟩⟩

/-- **A move of the opponent decreases the rank.** -/
theorem HasRk.opponent {p y α : V} (hQ : IsCds 𝒬) (hp : p ∈ FinSeq (Rl V)) (htp : dom t = dom p)
    (hk : dom p ∉ E) (h : HasRk E T κ 𝒬 p t) (hs : opair (dgs p) t ∈ T) (hy : y ∈ Rl V) (hα : α ∈ κ) :
    HasRk E T κ 𝒬 (snoc p y) (snoc t α) ∧
      rnk E T κ 𝒬 (snoc p y) (snoc t α) ∈ rnk E T κ 𝒬 p t := by
  obtain ⟨hr, C, hC, hpC, h1⟩ := h.spec
  have hpd := dom_mem_omega hp
  obtain ⟨k, -, hCk⟩ := hQ.sub C hC
  obtain rfl : dom p = k := (mem_pw.1 (hCk p hpC)).2
  have hm : ∀ q, q ∈ sep (pw (Rl V) (dom p)) (fun q => dgs q = dgs p) ↔
      q ∈ pw (Rl V) (dom p) ∧ dgs q = dgs p := fun q => mem_sep
  -- the elements of `C` with the digits of `p`
  have h2 := hQ.inter C _ hC (hQ.dig p hp) ⟨p, hpC, (hm p).2 ⟨mem_pw_dom hp, rfl⟩⟩
  have h3 := hQ.lift _ (dom p) h2 hpd fun q hq => hCk q (mem_inter.1 hq).1
  have hm' : ∀ u, u ∈ sep (pw (Rl V) (succ (dom p))) (fun u => rst u (dom p) ∈
      C ∩ sep (pw (Rl V) (dom p)) (fun q => dgs q = dgs p)) ↔ u ∈ pw (Rl V) (succ (dom p)) ∧
        rst u (dom p) ∈ C ∩ sep (pw (Rl V) (dom p)) (fun q => dgs q = dgs p) := fun u => mem_sep
  have h4 : Over (dom p) (C ∩ sep (pw (Rl V) (dom p)) fun q => dgs q = dgs p) _ :=
    ⟨fun u hu => ((hm' u).1 hu).1, fun u hu => ((hm' u).1 hu).2⟩
  rw [← htp] at h4 h3 hk
  refine rnk_mem_of_mem_bigU hr h3
    (htp.symm ▸ (hm' _).2 ⟨mem_pw.2 ⟨snoc_mem_FinSeq hp hy, dom_snoc hp hy⟩, ?_⟩)
    ((mem_RkL.1 h1).2.1 hk _ (dgs p) _ α (htp.symm ▸ h2) (fun q hq => (mem_inter.1 hq).1)
      (fun q hq => ((hm q).1 (htp ▸ (mem_inter.1 hq).2)).2) hs h3 (htp.symm ▸ h4) hα)
  rw [(isFunc_of_mem_FinSeq hp).rst_snoc hy]
  exact mem_inter.2 ⟨hpC, (hm p).2 ⟨mem_pw_dom hp, rfl⟩⟩

/-- **A move of the player.** Below a condition of level `α` some condition over a given one has
smaller levels. -/
theorem exists_over_of_mem_RkL {s α : V} (hQ : IsCds 𝒬) (hk : dom t ∈ E)
    (h : opair C t ∈ RkL E T κ 𝒬 α) (hC' : C' ∈ 𝒬) (hCC' : C' ⊆ C) (hs : Dcd C' s) (hst : opair s t ∈ T) :
    ∃ D, D ∈ 𝒬 ∧ Over (dom t) C' D ∧ ∀ β, β ∈ κ → opair D (snoc t β) ∈ bigU α (RkL E T κ 𝒬) := by
  obtain ⟨C₁, s', h1, h2, h3, h4⟩ := (mem_RkL.1 h).2.2 hk C' hC' hCC'
  obtain ⟨p, hp⟩ := hQ.ne C₁ h1
  obtain rfl : s = s' := (hs p (h2 p hp)).symm.trans (h3 p hp)
  obtain ⟨D, h5, h6, h7⟩ := h4 hst
  exact ⟨D, h5, ⟨h6.1, fun u hu => h2 _ (h6.2 u hu)⟩, h7⟩

end Conditions

end DerivedModel
