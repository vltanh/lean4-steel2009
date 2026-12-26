module

public import DerivedModel.Section8.Lemma8_2Formulas
public import DerivedModel.Section8.Lemma8_3Scale

/-!
# `Δ²₁` members of collections of sets of reals

This file supports Lemma 8.2 of J. R. Steel, *The derived model theorem*: if a projective collection
of sets of reals has a member that is ordinal definable in some `L(B, ℝ)`, then it has a `Δ²₁`
member.

* `BasAt ψ R c P v D`: the sequence `v = (δ, η, β, α, ξ, m)` of ordinals defines the set `D` in the
  level `L_β(B, ℝ)` for the sets `B` of Wadge rank `η`, where `β ≥ ω`, and `D` has the property `ψ`.
* `ODIn.exists_basAt`: such data exist below `Θ`, by the reflection argument of Lemma 8.3.
* `exists_isDelta21_of_basAt`: the set with the lexicographically least data is `Δ²₁`, by the
  criterion `isSigma21_of_wkOn`: every long enough initial segment of the Wadge order decides
  membership.
* `ODIn.exists_isDelta21`: the two together.
* `IsDelta21.secR`, `exists_isDelta21_of_pair`: the sections of `Δ²₁` sets, and the footnote on
  `Σ²₁` collections.

The paper takes a Wadge minimal set `A` such that the collection has a member that is ordinal
definable in `L(A, ℝ)`, and the first such member in a natural wellorder of the ordinal definable
sets of `L(A, ℝ)`. The data `(η, β, α, ξ, m)` give this choice: the rank of `A`, and a definition of
the member in `L(A, ℝ)`.

Departure from the paper: a bound `δ < Θ` of the other data comes first. For a `Σ²₁` definition of
the member one set of reals has to witness that no smaller data define a member. For the data over a
set `A'` of smaller rank this is a statement on all levels of `L(A', ℝ)`. If the rank of `A` is
minimal, then `Θ` of `L(A', ℝ)` is at most this rank, so that the sets of reals of smaller rank
decide the statement. But they do not decide whether the rank of `A` is minimal: the first data over
`A'` can lie at a level above all levels that a given set of reals codes. The proof in the paper
gives no set of reals that excludes this. With `δ` in front, the smaller data are elements of one
`L_γ` over the sets of Wadge rank less than some `γ < Θ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

theorem _root_.SetModel.S1T.num {n : ℕ} (k : ℕ) : S1T fun (A : ZModel.{u}) (_ : Fin n → A) =>
    (num k : A) := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact .succ ih

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set `D` of reals satisfies the real formula `ψ`, and the sequence `v = (δ, η, β, α, ξ, m)`
of ordinals defines it: `(α, ξ, m)` defines `D` in `L_β(B, R)` for an element `B` of `P` with the
rank `η`, where `β ≥ ω`, and `δ` is a bound of the other ordinals. -/
def BasAt (ψ : RF 0) (R c P v D : V) : Prop :=
  (∀ i, i ∈ dom v → i ≠ ∅ → app v i ∈ app v ∅) ∧ D ⊆ R ∧
    (omega ⊆ app v (num 2) ∧ ∃ B, B ∈ lvE c P (app v (num 1)) ∧
      LvDef (opair B R) ∅ (app v (num 2)) (app v (num 3)) (app v (num 4)) (app v (num 5)) D) ∧
      ψ.realV R omega D ![]

/-- The sequence `v` is the lexicographically least sequence in `γ` that defines a set as in
`BasAt`. -/
def BasLeast (ψ : RF 0) (γ R c P v D : V) : Prop :=
  (v ∈ FinSeq γ ∧ dom v = num 6) ∧ BasAt ψ R c P v D ∧ ∀ v', v' ∈ FinSeq γ → dom v' = num 6 →
    LexLt v' v →
    ∀ B, B ∈ lvE c P (app v' (num 1)) → ∀ D', D' ∈ Lv (opair B R) (app v' (num 2)) →
      ¬ BasAt ψ R c P v' D'

end Defs

section S1

variable {n : ℕ} {f g h k j i : ∀ A : ZModel.{u}, (Fin n → A) → A} (ψ : RF 0)

theorem _root_.SetModel.D1.basAt (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) (hj : S1T j) :
    D1 fun A c => BasAt ψ (f A c) (g A c) (h A c) (k A c) (j A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 5 → A) => BasAt ψ (c 0) (c 1) (c 2) (c 3) (c 4) := by
    unfold BasAt
    have h5 : ∀ k : ℕ, S1T fun (A : ZModel.{u}) (c : Fin 5 → A) => app (c 3) (num k) :=
      fun k => .app (.var _) (.num k)
    refine .and (by prove_s1) (.and (by prove_s1) (.and
      (.and (.subset .omega (h5 2)) (.bex (.lvE (.var _) (.var _) (h5 1))
        (.lvDef (.opair (.var _) (.var _)) .empty
        (.app (.var _) (.num 2)) (.app (.var _) (.num 3)) (.app (.var _) (.num 4))
          (.app (.var _) (.num 5))
        (.var _)))) ?_))
    exact (D1.realV ψ (.var 0) (.var 4) (t := fun i => i.elim0) fun i => i.elim0).congr fun _ _ =>
      iff_of_eq (congrArg _ (funext fun i => i.elim0))
  exact h'.comp (θ := ![f, g, h, k, j]) fun i => by fin_cases i <;> assumption

theorem _root_.SetModel.D1.basLeast (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) (hj : S1T j)
    (hi : S1T i) :
    D1 fun A c => BasLeast ψ (f A c) (g A c) (h A c) (k A c) (j A c) (i A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 6 → A) => BasLeast ψ (c 0) (c 1) (c 2) (c 3)
    (c 4) (c 5) := by
    unfold BasLeast
    repeat' first
      | refine D1.basAt ψ ?_ ?_ ?_ ?_ ?_
      | refine D1.lexLt ?_ ?_
      | refine S1T.lvE ?_ ?_ ?_
      | refine S1T.num _
      | s1_step
  exact h'.comp (θ := ![f, g, h, k, j, i]) fun i => by fin_cases i <;> assumption

/-- The real `c 5` is in the set with the least data in `c 0`. -/
theorem d1_basMem : D1 fun (A : ZModel.{u}) (c : Fin 6 → A) => IsOrd (c 0) ∧ ∃ v, v ∈ FinSeq (c 0) ∧
    ∃ B, B ∈ lvE (c 3) (c 4) (app v (num 1)) ∧ ∃ D, D ∈ Lv (opair B (c 1)) (app v (num 2)) ∧
      BasLeast ψ (c 0) (c 1) (c 3) (c 4) v D ∧ c 5 ∈ D := by
  repeat' first
    | refine D1.basLeast ψ ?_ ?_ ?_ ?_ ?_ ?_
    | refine S1T.lvE ?_ ?_ ?_
    | refine S1T.num _
    | s1_step

/-- The real `c 5` is not in the set with the least data in `c 0`. -/
theorem d1_basNotMem : D1 fun (A : ZModel.{u}) (c : Fin 6 → A) => IsOrd (c 0) ∧
    ∃ v, v ∈ FinSeq (c 0) ∧
    ∃ B, B ∈ lvE (c 3) (c 4) (app v (num 1)) ∧ ∃ D, D ∈ Lv (opair B (c 1)) (app v (num 2)) ∧
      BasLeast ψ (c 0) (c 1) (c 3) (c 4) v D ∧ c 5 ∉ D := by
  repeat' first
    | refine D1.basLeast ψ ?_ ?_ ?_ ?_ ?_ ?_
    | refine S1T.lvE ?_ ?_ ?_
    | refine S1T.num _
    | s1_step

end S1

section Least

variable {V : Type u} [L.Structure V] [IsZF V] {ψ : RF 0} {θ γ c P v v' D D' : V}

theorem BasAt.mem_Lv {R : V} (h : BasAt ψ R c P v D) :
    ∃ B, B ∈ lvE c P (app v (num 1)) ∧ D ∈ Lv (opair B R) (app v (num 2)) :=
  let ⟨B, h1, h2⟩ := h.2.2.1.2; ⟨B, h1, h2.2.2.2.2.2.1⟩

/-- The data `v` define at most one set. -/
theorem BasAt.unique (hw : IsWadgeWo V) (h : BasAt ψ (Rl V) (wrF V) (power (Rl V)) v D)
    (h' : BasAt ψ (Rl V) (wrF V) (power (Rl V)) v D') : D = D' := by
  obtain ⟨-, -, ⟨h1, B, hB, h2⟩, -⟩ := h
  obtain ⟨-, -, ⟨-, B', hB', h3⟩, -⟩ := h'
  rw [LvDef, Lv_eq_of_mem_lvE hw h2.1 h1 _ hB' _ hB] at h3
  exact h2.unique h3

/-- **The set with the least data.** Assume `AD` and dependent choice for the reals. If data below
`Θ` define a set of reals with the property `ψ`, then there is a `Δ²₁` set of reals with the
property `ψ`. -/
theorem exists_isDelta21_of_basAt (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ)
    (hv : IsFunc v (num 6) θ)
    (hD : BasAt ψ (Rl V) (wrF V) (power (Rl V)) v D) :
    ∃ D, D ⊆ Rl V ∧ ψ.Real D ![] ∧ IsDelta21 ∅ D := by
  have hw := h.isWadgeWo hdc
  have h6 : (num 6 : V) ∈ (omega : V) := num_mem_omega 6
  have hW := isWellOn_kbR_funcs hθ.1 h6
  have hn : ∀ {i : ℕ}, i < 6 → (num i : V) ∈ (num 6 : V) := fun h => num_mem_num h
  have hdp : DP fun d : Fin 1 → V => ∃ D, BasAt ψ (Rl V) (wrF V) (power (Rl V)) (d 0) D := by
    have h1 := (D1.basAt ψ (n := 5) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).pos.up.dp ⟨V⟩
    have h2 : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g →
        DP fun d => BasAt ψ (Rl V) (wrF V) (power (Rl V)) (f d) (g d) := fun {n f g} hf hg =>
      h1.subst (t := ![fun _ => Rl V, fun _ => wrF V, fun _ => power (Rl V), f, g]) fun i => by
        fin_cases i <;> first | exact .const _ | assumption
    prove_def
  -- the least data
  have hS : ∀ v, v ∈ sep (funcs (num 6) θ) (fun v => ∃ D, BasAt ψ (Rl V) (wrF V)
    (power (Rl V)) v D) ↔
      IsFunc v (num 6) θ ∧ ∃ D, BasAt ψ (Rl V) (wrF V) (power (Rl V)) v D := fun v => by
        rw [mem_sep hdp, mem_funcs]
  obtain ⟨w, hwS, hwmin⟩ := hW.2.2 _ (fun v hv => mem_funcs.2 ((hS v).1 hv).1)
    ⟨v, (hS v).2 ⟨hv, D, hD⟩⟩
  obtain ⟨hwf, E, hE⟩ := (hS w).1 hwS
  have hlex : ∀ {u v}, IsFunc u (num 6) θ → IsFunc v (num 6) θ →
    (opair u v ∈ kbR (memR θ) θ ↔ LexLt u v) :=
    fun hu hv => by
      rw [← hW.wrk_mem_iff (mem_funcs.2 hu) (mem_funcs.2 hv), wrk_mem_iff_lexLt hθ.1 h6 hu hv]
  -- the data below `γ` in terms of an initial segment of the Wadge order
  have hB : ∀ {γ c P v D}, γ ∈ θ → WkOn (Rl V) c P γ → IsFunc v (num 6) γ →
      (BasAt ψ (Rl V) c P v D ↔ BasAt ψ (Rl V) (wrF V) (power (Rl V)) v D) := fun hγ hP hv => by
    rw [BasAt, BasAt, hP.lvE_eq hw (hv.app_mem (hn (by decide)))]
  have hFin : ∀ {γ v}, v ∈ FinSeq γ ∧ dom v = num 6 ↔ IsFunc v (num 6) γ := fun {γ v} =>
    ⟨fun ⟨h1, h2⟩ => h2 ▸ (mem_FinSeq_dom h1).2, fun h1 => ⟨mem_FinSeq.2 ⟨_, h6, h1⟩, h1.dom_eq⟩⟩
  have hup : ∀ {γ v}, γ ∈ θ → IsFunc v (num 6) γ → IsFunc v (num 6) θ := fun hγ hv =>
    hv.isFn.isFunc fun i hi => hθ.1.1 _ hγ _ (hv.app_mem hi)
  have h0 : (∅ : V) ∈ (num 6 : V) := hn (i := 0) (by decide)
  have hwγ : ∀ {γ}, γ ∈ θ → app w ∅ ∈ γ → IsFunc w (num 6) γ := fun {γ} hγ h1 =>
    hwf.isFn.isFunc fun i hi => by
      by_cases h2 : i = ∅
      · exact h2 ▸ h1
      · exact (hθ.1.mem hγ).1 _ h1 _ (hE.1 i (hwf.dom_eq.symm ▸ hi) h2)
  have hleast : ∀ {γ c P}, γ ∈ θ → WkOn (Rl V) c P γ → app w ∅ ∈ γ → BasLeast ψ γ (Rl V) c P w E :=
    fun hγ hP h1 => by
    refine ⟨hFin.2 (hwγ hγ h1), (hB hγ hP (hwγ hγ h1)).2 hE, fun v hv hvd hvw _ _ D' _ hD' => ?_⟩
    have hv' := hFin.1 ⟨hv, hvd⟩
    have hvθ := hup hγ hv'
    exact hwmin v ((hS v).2 ⟨hvθ, D', (hB hγ hP hv').1 hD'⟩) ((hlex hvθ hwf).2 hvw)
  have huniq : ∀ {γ c P v D}, γ ∈ θ → WkOn (Rl V) c P γ → BasLeast ψ γ (Rl V) c P v D → D = E := by
    intro γ c P v D hγ hP ⟨hv, h1, h2⟩
    have hv' := hFin.1 hv
    have hvθ := hup hγ hv'
    have h3 := (hB hγ hP hv').1 h1
    have h4 : ¬ LexLt v w := fun h4 => hwmin v ((hS v).2 ⟨hvθ, D, h3⟩) ((hlex hvθ hwf).2 h4)
    have hγo := hθ.1.mem hγ
    have hvo := hγo.mem (hv'.app_mem h0)
    have hwo := hθ.1.mem (hwf.app_mem h0)
    have h5 : app w ∅ ∈ γ := by
      rcases hvo.trichotomy hwo with h5 | h5 | h5
      · exact (h4 ⟨∅, hvθ.dom_eq.symm ▸ h0, by rw [rst_empty, rst_empty], h5⟩).elim
      · exact h5 ▸ hv'.app_mem h0
      · exact hγo.1 _ (hv'.app_mem h0) _ h5
    have h6 : ¬ LexLt w v := fun h6 => by
      have h7 := (hB hγ hP (hwγ hγ h5)).2 hE
      obtain ⟨B, hB1, hB2⟩ := h7.mem_Lv
      exact h2 w (hFin.2 (hwγ hγ h5)).1 hwf.dom_eq h6 B hB1 E hB2 h7
    obtain rfl : v = w := by
      rcases hW.2.1 v (mem_funcs.2 hvθ) w (mem_funcs.2 hwf) with h7 | h7 | h7
      · exact (h4 ((hlex hvθ hwf).1 h7)).elim
      · exact h7
      · exact (h6 ((hlex hwf hvθ).1 h7)).elim
    exact h3.unique hw hE
  have hER : E ⊆ Rl V := hE.2.1
  have hsub : (∅ : V) ⊆ Rl V := fun _ h => (notMem_empty _ h).elim
  have hγ₀ : succ (app w ∅) ∈ θ := hθ.isLim.2.2 _ (hwf.app_mem h0)
  have hmem : ∀ {γ}, succ (app w ∅) ⊆ γ → app w ∅ ∈ γ := fun h => h _ (mem_succ.2 (.inr rfl))
  refine ⟨E, hER, (RF.realV_iff (fun _ h => h) ψ fun i => i.elim0).1 hE.2.2.2, ?_, ?_⟩
  · refine isSigma21_of_wkOn h hdc hθ hsub hER (d1_basMem ψ) (fun _ _ h => h.1) ?_ fun x hx =>
      ⟨_, hγ₀, fun γ hγ h1 c P hP => ?_⟩
    · rintro γ hγ c P x - hP ⟨-, v, -, _, -, D, -, h1, h2⟩
      exact huniq hγ hP h1 ▸ h2
    · have h2 := hleast hγ hP (hmem h1)
      obtain ⟨B, hB1, hB2⟩ := h2.2.1.mem_Lv
      exact ⟨hθ.1.mem hγ, w, h2.1.1, B, hB1, E, hB2, h2, hx⟩
  · refine isSigma21_of_wkOn h hdc hθ hsub (fun x hx => (mem_sdiff.1 hx).1) (d1_basNotMem ψ)
      (fun _ _ h => h.1) ?_
      fun x hx => ⟨_, hγ₀, fun γ hγ h1 c P hP => ?_⟩
    · rintro γ hγ c P x hx hP ⟨-, v, -, _, -, D, -, h1, h2⟩
      exact mem_sdiff.2 ⟨hx, huniq hγ hP h1 ▸ h2⟩
    · have h2 := hleast hγ hP (hmem h1)
      obtain ⟨B, hB1, hB2⟩ := h2.2.1.mem_Lv
      exact ⟨hθ.1.mem hγ, w, h2.1.1, B, hB1, E, hB2, h2, (mem_sdiff.1 hx).2⟩

end Least

section Exists

variable {V : Type u} [L.Structure V] [IsZF V] {ψ : RF 0} {θ B D : V}

/-- The relation of the reflection argument: the set `c 6` of reals has the property `ψ`, and it is
defined by the data `c 2` to `c 5` in the hierarchy over the set `c 1` of reals and the reals. -/
def BasRel (ψ : RF 0) (M : ZModel.{u}) (c : Fin (1 + 6) → M) : Prop :=
  ((omega ⊆ c 2 ∧ LvDef (opair (c 1) (c 0)) ∅ (c 2) (c 3) (c 4) (c 5) (c 6)) ∧ c 6 ⊆ c 0) ∧
    ψ.realV (c 0) omega (c 6) ![] ∧ c 1 ⊆ c 0

theorem d1_basRel (ψ : RF 0) : D1 (BasRel.{u} ψ) :=
  .and (.and (.and (.subset .omega (.var _)) (.lvDef (.opair (.var _) (.var _)) .empty
    (.var _) (.var _)
    (.var _) (.var _) (.var _))) (.subset (.var _) (.var _)))
    (.and ((D1.realV ψ (.var 0) (.var 6) (t := fun i => i.elim0) fun i => i.elim0).congr fun _ _ =>
      iff_of_eq (congrArg _ (funext fun i => i.elim0))) (.subset (.var _) (.var _)))

/-- **Small data.** Assume `AD` and dependent choice for the reals. If a set of reals that is
ordinal definable in some `L(B, ℝ)` has the property `ψ`, then data below `Θ` define a set of reals
with the property `ψ`. -/
theorem ODIn.exists_basAt (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hB : B ⊆ Rl V)
    (hD : D ⊆ Rl V)
    (h1 : ODIn B ∅ D) (hψ : ψ.Real D ![]) :
    ∃ v D', IsFunc v (num 6) θ ∧ BasAt ψ (Rl V) (wrF V) (power (Rl V)) v D' := by
  let e := InL.emb (opair B (Rl V))
  have hRl : e (Rl _) = Rl V := InL.coe_Rl B
  obtain ⟨q, D, hq, rfl, h2⟩ := h1
  obtain rfl : q = ∅ := e.inj (hq.trans e.map_empty.symm)
  have hsub : ∀ {y}, e y ⊆ Rl V → y ⊆ Rl _ := fun {y} h => e.subset_iff.1
    (Eq.mpr (congrArg (e y ⊆ ·) hRl) h)
  obtain ⟨β, α, ξ, m, hβl, h3, -⟩ := exists_lvDef_of_inL (InL.forall_set B) h2
  have h4 : ψ.Real D ![] := by
    have h4 := (RF.real_endEmb e (fun y hy => (InL.exists_real B hy).imp fun _ h => h.symm) ψ
      (E := D) (c := ![])).1
      ((iff_of_eq (congrArg _ (funext fun i => i.elim0))).1 hψ)
    exact h4
  have h5 : BasRel ψ ⟨classSub (InL (opair B (Rl V)))⟩ (Fin.append ![Rl _] ![InL.set B, β, α,
    ξ, m, D]) :=
    ⟨⟨⟨omega_subset_of_isLim hβl, h3⟩, hsub hD⟩, (RF.realV_iff (fun _ h => h) ψ fun i => i.elim0).2
      h4, hsub hB⟩
  obtain ⟨N, hN, hNR, -, w, hwN, h6⟩ := exists_small_witness (C := InL.set B) (hsub hB)
    (InL.forall_set B)
    (d1_basRel ψ).pos (c := ![Rl _]) (fun i z hz => mem_union.2 (by fin_cases i; exact .inr hz)) h5
  have hNR' : IsImR (e N) := e.isImR hRl hNR
  have hNt : IsTrans (e N) := e.isTrans_iff.2 hN
  have h7 : BasRel ψ ⟨V⟩ ![Rl V, e (w 0), e (w 1), e (w 2), e (w 3), e (w 4), e (w 5)] := by
    refine Eq.mp (congrArg _ (funext fun i => ?_)) ((d1_basRel.{u} ψ).pos.endEmb e h6)
    fin_cases i
    exacts [hRl, rfl, rfl, rfl, rfl, rfl, rfl]
  obtain ⟨⟨⟨hω, h8⟩, h9⟩, h10, h11⟩ := h7
  change omega ⊆ e (w 1) at hω
  change LvDef (opair (e (w 0)) (Rl V)) ∅ (e (w 1)) (e (w 2)) (e (w 3)) (e (w 4)) (e (w 5)) at h8
  change e (w 5) ⊆ Rl V at h9
  change ψ.realV (Rl V) omega (e (w 5)) ![] at h10
  change e (w 0) ⊆ Rl V at h11
  have hs : ∀ i, (∃ z, z ∈ e (w i)) → IsImR (e (w i)) := fun i hi =>
    hNR'.of_subset (hNt _ (e.mem_iff.2 (hwN i))) hi
  obtain ⟨η, h12⟩ : ∃ η, wr (e (w 0)) = η := ⟨_, rfl⟩
  have hη : η ∈ θ := h12 ▸ (h.isWadgeWo hdc).wr_mem_theta hθ h11
  have hβ : e (w 1) ∈ θ := hθ.mem_of_isImR h8.1 (hs 1 ⟨_, h8.2.1⟩)
  have hβs := hθ.1.1 _ hβ
  have hm : e (w 4) ∈ θ := hθ.1.1 _ hθ.omega_mem _ h8.2.2.2.1
  obtain ⟨δ, hδ, h13⟩ := exists_common_bound hθ.isLim ![η, e (w 1), e (w 2), e (w 3),
    e (w 4)] fun i => by
    fin_cases i
    exacts [hη, hβ, hβs _ h8.2.1, hβs _ h8.2.2.1, hm]
  have hc : ∀ i, (![δ, η, e (w 1), e (w 2), e (w 3), e (w 4)] : Fin 6 → V) i ∈ θ := fun i => by
    fin_cases i
    exacts [hδ, hη, hβ, hβs _ h8.2.1, hβs _ h8.2.2.1, hm]
  have ha := app_sq hc
  refine ⟨_, e (w 5), isFunc_sq hc, fun i hi hi0 => ?_, h9, ?_, h10⟩
  · rw [(isFunc_sq hc).dom_eq] at hi
    obtain ⟨i, rfl⟩ := mem_num_iff.1 hi
    rw [ha i, show app (sq ![δ, η, e (w 1), e (w 2), e (w 3), e (w 4)]) ∅ = δ from ha 0]
    refine Fin.cases (fun h => (h rfl).elim) (fun i _ => h13 i) i hi0
  · rw [show app (sq ![δ, η, e (w 1), e (w 2), e (w 3), e (w 4)]) (num 1) = η from ha 1,
      show app (sq ![δ, η, e (w 1), e (w 2), e (w 3), e (w 4)]) (num 2) = e (w 1) from ha 2,
      show app (sq ![δ, η, e (w 1), e (w 2), e (w 3), e (w 4)]) (num 3) = e (w 2) from ha 3,
      show app (sq ![δ, η, e (w 1), e (w 2), e (w 3), e (w 4)]) (num 4) = e (w 3) from ha 4,
      show app (sq ![δ, η, e (w 1), e (w 2), e (w 3), e (w 4)]) (num 5) = e (w 4) from ha 5]
    exact ⟨hω, _, mem_lvE_wrF.2 ⟨h11, h12⟩, h8⟩

/-- **The `Δ²₁` basis theorem.** Assume `AD` and dependent choice for the reals. If a set of reals
that is ordinal definable in some `L(B, ℝ)` has the property `ψ`, then a `Δ²₁` set of reals has the
property `ψ`. -/
theorem ODIn.exists_isDelta21 (h : AD V) (hdc : DCon (Rl V)) (hB : B ⊆ Rl V) (hD : D ⊆ Rl V)
    (h1 : ODIn B ∅ D)
    (hψ : ψ.Real D ![]) : ∃ D, D ⊆ Rl V ∧ ψ.Real D ![] ∧ IsDelta21 ∅ D := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  obtain ⟨v, D', hv, hD'⟩ := h1.exists_basAt h hdc hθ hB hD hψ
  exact exists_isDelta21_of_basAt h hdc hθ hv hD'

end Exists

/-! ### Sets paired with a witness -/

section Pair

variable {V : Type u} [L.Structure V] [IsZF V] {U D : V}

/-- The sections of a `Σ²₁` set of reals are `Σ²₁`. -/
theorem IsSigma21.secR (h : IsSigma21 ∅ U) (i : ℕ) : IsSigma21 ∅ (DerivedModel.secR U (num i)) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSatR.{u} φ
  obtain ⟨χ, hχ⟩ : UR fun A E (c : Fin 1 → A) => (∀ y, y ∈ Rl A → jn (cstR (num 0)) y ∉ E) ∧
      ψ.Real E ![jn (cstR (num i)) (c 0)] := by
    refine .and (by prove_ur) ?_
    exact (UR.comp (P := fun A E c => ψ.Real E c) ⟨_, fun _ _ _ _ => Iff.rfl⟩
      (θ := ![fun _ _ c => jn (cstR (num i)) (c 0)]) fun j => by
        fin_cases j; change URT fun _ _ c => jn (cstR (num i)) (c 0); prove_ur).congr
          fun A E c _ => iff_of_eq (congrArg _ (funext fun j => by fin_cases j; rfl))
  obtain ⟨φ', hφ'⟩ := HP.exists_real.{u} (1 : Fin 2) χ
  have h0 : (∅ : V) ⊆ Rl V := fun _ h => (notMem_empty _ h).elim
  refine ⟨φ', fun x => ?_⟩
  rw [DerivedModel.secR, mem_sep]
  refine and_congr_right fun hx => ?_
  have hx' : ∀ j, (![x] : Fin 1 → V) j ∈ Rl V := fun j => by fin_cases j; exact hx
  have hj : jn (cstR (num i)) x ∈ Rl V := jn_mem (cstR_mem (num_mem_omega i)) hx
  have hj' : ∀ j, (![jn (cstR (num i)) x] : Fin 1 → V) j ∈ Rl V := fun j => by fin_cases j; exact hj
  rw [hφ, and_iff_right hj]
  constructor
  · rintro ⟨B, hB, h1⟩
    refine ⟨glB ∅ B, glB_subset, (hφ' ⟨V⟩ ![∅, glB ∅ B] ![x] hx').2
      ((hχ ⟨V⟩ (glB ∅ B) ![x] hx').1 ⟨fun y hy h2 => ?_, ?_⟩)⟩
    · exact ((jn_mem_glB (num_mem_omega 0) hy).1 h2).elim (fun h => notMem_empty _ h.2)
        fun h => h.1 rfl
    · refine (hψ ⟨V⟩ (glB ∅ B) ![jn (cstR (num i)) x] glB_subset hj').1 ?_
      exact Eq.mpr (congrArg (fun E => HCSatR E φ ![jn (cstR (num i)) x]) (secR_glB h0 hB)) h1
  · rintro ⟨E, hE, h1⟩
    obtain ⟨h2, h3⟩ := (hχ ⟨V⟩ E ![x] hx').2 ((hφ' ⟨V⟩ ![∅, E] ![x] hx').1 h1)
    refine ⟨DerivedModel.secR E (num 1), fun y hy => ((mem_sep).1 hy).1, ?_⟩
    refine Eq.mp (congrArg (fun E => HCSatR E φ ![jn (cstR (num i)) x]) (funext fun j => ?_))
      ((hψ ⟨V⟩ E ![jn (cstR (num i)) x] hE hj').2 h3)
    fin_cases j
    · exact eq_empty_iff.2 fun y hy => h2 y ((mem_sep).1 hy).1 ((mem_sep).1 hy).2
    · rfl

theorem IsDelta21.secR (h : IsDelta21 ∅ D) (i : ℕ) : IsDelta21 ∅ (DerivedModel.secR D (num i)) := by
  refine ⟨h.1.secR i, ?_⟩
  rw [show Rl V \ DerivedModel.secR D (num i) = DerivedModel.secR (Rl V \ D) (num i)
    from SetModel.ext fun y => ?_]
  · exact h.2.secR i
  · rw [mem_sdiff, DerivedModel.secR, DerivedModel.secR, mem_sep, mem_sep, mem_sdiff]
    exact and_congr_right fun hy => by
      rw [and_iff_right hy, and_iff_right (jn_mem (cstR_mem (num_mem_omega i)) hy)]

/-- **A set paired with its witness** (`fn:24`). Let `S` be the collection of the sets `B` of reals
such that `(HC, ∈, ∅, B, C) ⊨ φ` for some set `C` of reals. If a `Δ²₁` set `D` codes a pair `(B, C)`
with `(HC, ∈, ∅, B, C) ⊨ φ`, then `B` is a `Δ²₁` member of `S`. So a `Δ²₁` basis for the projective
collections of sets of reals gives a `Δ²₁` basis for the `Σ²₁` collections. -/
theorem exists_isDelta21_of_pair {φ : (LP 3).BoundedFormula Empty 0} {S : V → Prop}
    (hS : ∀ B, S B ↔ B ⊆ Rl V ∧ ∃ C, C ⊆ Rl V ∧ HCSat ![∅, B, C] φ ![]) (hD : IsDelta21 ∅ D)
    (h : HCSat ![∅, DerivedModel.secR D (num 0), DerivedModel.secR D (num 1)] φ ![]) : ∃ B, S B ∧
      IsDelta21 ∅ B :=
  have hs : ∀ i, DerivedModel.secR D i ⊆ Rl V := fun _ _ hy => ((mem_sep).1 hy).1
  ⟨_, (hS _).2 ⟨hs _, _, hs _, h⟩, hD.secR 0⟩

end Pair

end DerivedModel
