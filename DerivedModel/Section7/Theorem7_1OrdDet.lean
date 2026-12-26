module

public import DerivedModel.Section7.Defs
public import DerivedModel.Section7.Theorem7_1Codes

/-!
# Ordinal Determinacy by reflection

The part of the proof of Theorem 7.1 of J. R. Steel, *The derived model theorem*, on Ordinal Determinacy. Let
`W` be a model of ZF, `AD` and dependent choice for the reals in which the true statements `∃ E ⊆ ℝ, ψ(E)`,
`ψ` a real formula, are witnessed by Suslin and co-Suslin sets. Then `W` satisfies Ordinal Determinacy
(`ReflectsGood.ordDet`).

A counterexample is a game on an ordinal `l < Θ` with a payoff `f⁻¹(A)`. Elements of `l` are coded by reals
through a prewellorder of length `l`, plays by reals `z` through their sections `sc z k`, and strategies
by reals through the Coding Lemma, applied to a prewellorder of the pairs of a position and a move. So
the statement that a set of reals codes a counterexample has only quantifiers over the reals (`CtrOD`).
There is no counterexample with a Suslin and co-Suslin set, by the theorem of Moschovakis and Woodin on
the determinacy of games on ordinals (`AD.isDet_of_scs` of the library). This is the part of
footnote 11 (`fn:11-ordinal-determinacy`) that concerns Ordinal Determinacy.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {n : ℕ}

/-! ### Several sets coded by one -/

/-- The section of the set `E` of reals with the tag `i`. -/
noncomputable def tsec {W : Type u} [L.Structure W] [IsZF W] (i : ℕ) (E : W) : W :=
  sep (Rl W) fun y => mk (num i) y ∈ E

theorem UR.mem_tsec {i : ℕ} {f : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hf : URT f) :
    UR fun A E c => f A E c ∈ tsec i E := by
  refine UR.congr (P := fun A E c => mk (num i) (f A E c) ∈ E) (by prove_ur) fun A E c hc => ?_
  unfold tsec
  rw [mem_sep]
  exact and_iff_right (hf.1 A E c hc)

theorem UR.tsec₀ {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (hP : UR P) (i : ℕ) :
    UR fun A E c => P A (tsec i E) c :=
  UR.subst₀ hP (Q := fun _ E y => mk (num i) y ∈ E) (by prove_ur) fun A E => by prove_def

theorem UR.isSPw_tsec {i : ℕ} : UR fun A E (_ : Fin n → A) => IsSPw (tsec i E) :=
  UR.tsec₀ (P := fun _ E _ => IsSPw E) UR.isSPw i

theorem UR.cdd_tsec {i : ℕ} {f g : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hf : URT f) (hg : URT g) :
    UR fun A E c => Cdd (tsec i E) (f A E c) (g A E c) :=
  (UR.tsec₀ (P := fun _ E c => Cdd E (c 0) (c 1)) UR.cdd i).comp (θ := ![f, g]) fun i => by fin_cases i <;> first | exact hf | exact hg

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.mem_tsec ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible exact UR.isSPw_tsec)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.cdd_tsec ?_ ?_)

section

variable {W : Type u} [L.Structure W] [IsZF W]

theorem mem_tsec {i : ℕ} {E y : W} : y ∈ tsec i E ↔ y ∈ Rl W ∧ mk (num i) y ∈ E := by
  unfold tsec; exact mem_sep

theorem tsec_subset (i : ℕ) (E : W) : tsec i E ⊆ Rl W := fun _ h => (mem_tsec.1 h).1

/-- Finitely many sets of reals are the sections of one set. -/
theorem exists_tsec (m : ℕ) (A : ℕ → W) (hA : ∀ i, A i ⊆ Rl W) :
    ∃ E, E ⊆ Rl W ∧ ∀ i, i < m → tsec i E = A i := by
  induction m with
  | zero => exact ⟨∅, fun x hx => (notMem_empty x hx).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨E, hE, h1⟩ := ih
    have hm : ∀ w, w ∈ sep (Rl W) (fun w => (tg w ≠ num m ∧ w ∈ E) ∨ (tg w = num m ∧ odd w ∈ A m)) ↔
        w ∈ Rl W ∧ ((tg w ≠ num m ∧ w ∈ E) ∨ (tg w = num m ∧ odd w ∈ A m)) := fun w => mem_sep
    refine ⟨_, fun w hw => ((hm w).1 hw).1, fun i hi => SetModel.ext fun y => ?_⟩
    rw [mem_tsec, hm]
    constructor
    · rintro ⟨hy, -, h2⟩
      rw [tg_mk (num_mem_omega i) hy, odd_mk (num_mem_omega i) hy] at h2
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have h4 : i ≠ m := fun h => h2 (h ▸ rfl)
        rw [← h1 i (by omega)]; exact mem_tsec.2 ⟨hy, h3⟩
      · rw [num_eq_iff.1 h2]; exact h3
    · intro h
      have hy := hA i y h
      refine ⟨hy, mk_mem (num_mem_omega i) hy, ?_⟩
      rw [tg_mk (num_mem_omega i) hy, odd_mk (num_mem_omega i) hy]
      by_cases h4 : i = m
      · subst h4; exact .inr ⟨rfl, h⟩
      · refine .inl ⟨fun h5 => h4 (num_eq_iff.1 h5), ?_⟩
        rw [← h1 i (by omega)] at h
        exact (mem_tsec.1 h).2

/-- The sections of a Suslin and co-Suslin set are Suslin and co-Suslin. -/
theorem _root_.SetModel.SCS.tsec {E : W} (hE : SCS E) (i : ℕ) : SCS (tsec i E) := by
  have h1 : IsCts (lam (Rl W) fun y : W => mk (num i) y) := isCts_jn_right (cstR_mem (num_mem_omega i))
  convert hE.pre h1 using 1
  refine SetModel.ext fun y => ?_
  rw [mem_tsec, mem_pre]
  exact and_congr_right fun hy => by rw [app_lam hy]

/-! ### Plays and positions -/

/-- The reals `x` and `y` are equivalent for the prewellorder `R`. -/
def EqvR (R x y : W) : Prop := jn x y ∉ R ∧ jn y x ∉ R

theorem NmOf.eqvR_iff {R π κ x y : W} (h : NmOf R π κ) (hx : x ∈ Rl W) (hy : y ∈ Rl W) :
    EqvR R x y ↔ app π x = app π y := by
  rw [EqvR, h.2 x y hx hy, h.2 y x hy hx]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ⟨h1 ▸ mem_irrefl _, h1 ▸ mem_irrefl _⟩⟩
  exact (((h.1.isOrd_app hx).trichotomy (h.1.isOrd_app hy)).resolve_left h1).resolve_right h2

/-- The play that is coded by the real `z`, for the norm `π`. -/
noncomputable def plR (π z : W) : W := lam omega fun k => app π (sc z k)

@[defn] protected theorem DT.plR {f g : (Fin n → W) → W} (hf : DT f) (hg : DT g) :
    DT fun c => plR (f c) (g c) := by unfold DerivedModel.plR; prove_def

theorem app_plR {π z k : W} (hk : k ∈ (omega : W)) : app (plR π z) k = app π (sc z k) := app_lam hk

/-- The position that is coded by the real `u`. -/
noncomputable def psR (π u : W) : W := rst (plR π (odd u)) (tg u)

@[defn] protected theorem DT.psR {f g : (Fin n → W) → W} (hf : DT f) (hg : DT g) :
    DT fun c => psR (f c) (g c) := by unfold DerivedModel.psR; prove_def

/-- The reals `w` and `w'` code the same pair of a position and a move. -/
def SameP (R w w' : W) : Prop := tg (evn w) = tg (evn w') ∧
  (∀ i, i ∈ (omega : W) → i ∈ tg (evn w) → EqvR R (sc (odd (evn w)) i) (sc (odd (evn w')) i)) ∧
    EqvR R (odd w) (odd w')

variable {R π l : W} (h : NmOf R π l)

include h

theorem NmOf.isFunc_plR {z : W} (hz : z ∈ Rl W) : IsFunc (plR π z) omega l :=
  (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact h.1.2.1.app_mem (sc_mem hz hk)

theorem NmOf.exists_plR (hW : AD W) {p : W} (hp : IsFunc p omega l) : ∃ z, z ∈ Rl W ∧ plR π z = p := by
  obtain ⟨f, hf, h1⟩ := hW.exists_seq (P := fun k x => app π x = app p k)
    (fun k hk => h.1.2.2 _ (hp.app_mem hk)) (by prove_def)
  obtain ⟨z, hz, h2⟩ := exists_sc hf
  exact ⟨z, hz, (h.isFunc_plR hz).ext hp fun k hk => by rw [app_plR hk, h2 k hk, h1 k hk]⟩

omit h in
theorem psR_mk {k z : W} (hk : k ∈ (omega : W)) (hz : z ∈ Rl W) :
    psR π (mk k z) = rst (plR π z) k := by
  rw [psR, tg_mk hk hz, odd_mk hk hz]

theorem NmOf.psR_mem {v : W} (hv : v ∈ Rl W) : psR π v ∈ FinSeq l :=
  (h.isFunc_plR (odd_mem hv)).rst_mem_FinSeq (tg_mem hv)

theorem NmOf.sameP_iff {w w' : W} (hw : w ∈ Rl W) (hw' : w' ∈ Rl W) :
    SameP R w w' ↔ opair (psR π (evn w)) (app π (odd w)) = opair (psR π (evn w')) (app π (odd w')) := by
  have h1 := evn_mem hw
  have h1' := evn_mem hw'
  have hd : ∀ {v}, v ∈ Rl W → dom (psR π v) = tg v := fun hv =>
    ((h.isFunc_plR (odd_mem hv)).rst (mem_omega_subset (tg_mem hv))).dom_eq
  have ha : ∀ {v i}, v ∈ Rl W → i ∈ tg v → app (psR π v) i = app π (sc (odd v) i) := fun hv hi => by
    have h2 := mem_omega_subset (tg_mem hv)
    rw [psR, (h.isFunc_plR (odd_mem hv)).app_rst h2 hi, app_plR (h2 _ hi)]
  rw [opair_inj, SameP, h.eqvR_iff (odd_mem hw) (odd_mem hw'), ← and_assoc]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨h2, h3⟩
    refine (mem_FinSeq_dom (h.psR_mem h1)).2.isFn.ext (hd h1 ▸ h2 ▸ hd h1' ▸
      (mem_FinSeq_dom (h.psR_mem h1')).2.isFn) fun i hi => ?_
    rw [hd h1] at hi
    have hi' : i ∈ (omega : W) := mem_omega_subset (tg_mem h1) i hi
    rw [ha h1 hi, ha h1' (h2 ▸ hi)]
    exact (h.eqvR_iff (sc_mem (odd_mem h1) hi') (sc_mem (odd_mem h1') hi')).1 (h3 i hi' hi)
  · intro h2
    have h3 : tg (evn w) = tg (evn w') := by rw [← hd h1, h2, hd h1']
    refine ⟨h3, fun i hi hi' => ?_⟩
    rw [h.eqvR_iff (sc_mem (odd_mem h1) hi) (sc_mem (odd_mem h1') hi), ← ha h1 hi', h2,
      ha h1' (h3 ▸ hi')]

theorem NmOf.exists_psR (hW : AD W) (h0 : l ≠ ∅) {s : W} (hs : s ∈ FinSeq l) :
    ∃ v, v ∈ Rl W ∧ psR π v = s := by
  classical
  obtain ⟨a, ha⟩ := nonempty_iff.1 h0
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
  have hd : DT fun c : Fin 1 → W => if c 0 ∈ dom s then app s (c 0) else a :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  have hq : IsFunc (lam omega fun k => if k ∈ dom s then app s k else a) omega l :=
    (isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]
      split_ifs with h3
      · exact h2.app_mem h3
      · exact ha
  obtain ⟨z, hz, h3⟩ := h.exists_plR hW hq
  refine ⟨mk (dom s) z, mk_mem h1 hz, ?_⟩
  have h4 := mem_omega_subset h1
  rw [psR_mk h1 hz, h3]
  refine (hq.rst h4).isFn.ext h2.isFn fun i hi => ?_
  rw [hq.app_rst h4 hi, app_lam (h4 _ hi), ite_eq_left hi]

end

/-! ### Counterexamples -/

section

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The set `E` of reals codes a counterexample to Ordinal Determinacy. Its sections are a prewellorder `R`, of
length `l`, a prewellorder of the codes of pairs of a position and a move, a set `A` of reals, and
the graph of a continuous function `f` from the plays to the reals. No code of a strategy, relative to the
second prewellorder, wins the game with the payoff `f⁻¹(A)` for one of the players. -/
def CtrOD (E : W) : Prop :=
  IsSPw (tsec 0 E) ∧ IsSPw (tsec 1 E) ∧
  (∀ w, w ∈ Rl W → ∀ w', w' ∈ Rl W → (EqvR (tsec 1 E) w w' ↔ SameP (tsec 0 E) w w')) ∧
  (∀ z, z ∈ Rl W → ∃ y, y ∈ Rl W ∧ jn z y ∈ tsec 3 E) ∧
  (∀ z, z ∈ Rl W → ∀ z', z' ∈ Rl W → ∀ y, y ∈ Rl W → ∀ y', y' ∈ Rl W →
    (∀ i, i ∈ (omega : W) → EqvR (tsec 0 E) (sc z i) (sc z' i)) → jn z y ∈ tsec 3 E →
      jn z' y' ∈ tsec 3 E → y = y') ∧
  (∀ z, z ∈ Rl W → ∀ y, y ∈ Rl W → jn z y ∈ tsec 3 E → ∀ k, k ∈ (omega : W) → ∃ m, m ∈ (omega : W) ∧
    ∀ z', z' ∈ Rl W → ∀ y', y' ∈ Rl W →
      (∀ i, i ∈ (omega : W) → i ∈ m → EqvR (tsec 0 E) (sc z i) (sc z' i)) → jn z' y' ∈ tsec 3 E →
        app y' k = app y k) ∧
  (∀ e, e ∈ Rl W → (∀ v, v ∈ Rl W → ∃ x, x ∈ Rl W ∧ Cdd (tsec 1 E) e (jn v x)) →
    ∃ z, z ∈ Rl W ∧ ∃ y, y ∈ Rl W ∧ jn z y ∈ tsec 3 E ∧ y ∉ tsec 2 E ∧ ∀ k, k ∈ (omega : W) →
      Cdd (tsec 1 E) e (jn (mk (dbl k) z) (sc z (dbl k)))) ∧
  ∀ e, e ∈ Rl W → (∀ v, v ∈ Rl W → ∃ x, x ∈ Rl W ∧ Cdd (tsec 1 E) e (jn v x)) →
    ∃ z, z ∈ Rl W ∧ ∃ y, y ∈ Rl W ∧ jn z y ∈ tsec 3 E ∧ y ∈ tsec 2 E ∧ ∀ k, k ∈ (omega : W) →
      Cdd (tsec 1 E) e (jn (mk (succ (dbl k)) z) (sc z (succ (dbl k))))

theorem UR.ctrOD : UR fun A E (_ : Fin n → A) => CtrOD E := by
  unfold CtrOD SameP EqvR; prove_ur

/-- A set `N` with a definable map `D` of the reals onto it, `N` well-orderable, is given by a
prewellorder of the reals. -/
theorem exists_nmOf_of_map {N : W} (hN : WellOrderable N) {D : W → W}
    (hD : DP fun c : Fin 2 → W => c 1 = D (c 0))
    (hm : ∀ x, x ∈ Rl W → D x ∈ N) : ∃ R π κ, R ⊆ Rl W ∧ NmOf R π κ ∧
      ∀ x y, x ∈ Rl W → y ∈ Rl W → (app π x = app π y ↔ D x = D y) := by
  obtain ⟨κ₀, i, hκ, hi, hinj⟩ : ∃ κ₀ i, IsOrd κ₀ ∧ IsFunc i N κ₀ ∧
      ∀ a b, a ∈ N → b ∈ N → app i a = app i b → a = b := by
    obtain ⟨κ₀, hκ, i, hi⟩ := hN
    exact ⟨κ₀, i, hκ, hi.1, hi.2⟩
  have hD' : ∀ {n : ℕ} {f : (Fin n → W) → W}, DT f → DT fun c => D (f c) := fun hf => DT.comp₁ hD hf
  have ho : ∀ {x}, x ∈ Rl W → IsOrd (app i (D x)) := fun hx => hκ.mem (hi.app_mem (hm _ hx))
  obtain ⟨π, κ, h1, h2⟩ := exists_norm (X := Rl W) (R := fun x y => app i (D x) ⊆ app i (D y))
    (fun x y hx hy => ((ho hx).mem_or_subset (ho hy)).imp (fun h => (ho hy).1 _ h) fun h => h)
    (fun x y z _ _ _ h1 h2 w hw => h2 w (h1 w hw))
    (fun B hB ⟨x, hx⟩ => by
      obtain ⟨β, h1, ⟨y, hy, rfl⟩, h3⟩ := (ho (hB x hx)).exists_least
        (P := fun β => ∃ y, y ∈ B ∧ β = app i (D y)) ⟨x, hx, rfl⟩ (by prove_def)
      exact ⟨y, hy, fun z hz => ((ho (hB z hz)).mem_or_subset h1).resolve_left
        fun h4 => h3 _ h4 ⟨z, hz, rfl⟩⟩) (by prove_def)
  refine ⟨sep (Rl W) fun w => app π (evn w) ∈ app π (odd w), π, κ, fun w hw => ((mem_sep).1 hw).1,
    ⟨h1, fun x y hx hy => ?_⟩, fun x y hx hy => ?_⟩
  · rw [mem_sep (P := fun w => app π (evn w) ∈ app π (odd w)), evn_jn hx hy, odd_jn hx hy]
    exact and_iff_right (jn_mem hx hy)
  · constructor
    · intro h3
      refine hinj _ _ (hm x hx) (hm y hy) (SetModel.ext fun z => ⟨?_, ?_⟩)
      · exact (h2 x y hx hy).2 (h3 ▸ Subset.refl _) z
      · exact (h2 y x hy hx).2 (h3 ▸ Subset.refl _) z
    · intro h3
      exact SetModel.ext fun z => ⟨(h2 x y hx hy).1 (h3 ▸ Subset.refl _) z,
        (h2 y x hy hx).1 (h3 ▸ Subset.refl _) z⟩

/-- Every ordinal that is an image of the reals is given by a prewellorder of the reals. -/
theorem exists_nmOf_of_isImR {l : W} (hl : IsOrd l) (h : IsImR l) : ∃ R π, R ⊆ Rl W ∧ NmOf R π l := by
  obtain ⟨π, h1⟩ := (isImR_iff_exists_isNm hl).1 h
  refine ⟨sep (Rl W) fun w => app π (evn w) ∈ app π (odd w), π, fun w hw => ((mem_sep).1 hw).1, h1,
    fun x y hx hy => ?_⟩
  rw [mem_sep (P := fun w => app π (evn w) ∈ app π (odd w)), evn_jn hx hy, odd_jn hx hy]
  exact and_iff_right (jn_mem hx hy)

/-- **A failure of Ordinal Determinacy is coded by a set of reals.** -/
theorem _root_.SetModel.AD.exists_ctrOD (hW : AD W) {l f A : W} (hl : IsOrd l) (hI : IsImR l) (h0 : l ≠ ∅)
    (hf : IsCtsM l f) (hA : A ⊆ Rl W)
    (hdet : ¬ IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)) :
    ∃ E, E ⊆ Rl W ∧ CtrOD E := by
  obtain ⟨R, π, hR, hπ⟩ := exists_nmOf_of_isImR hl hI
  have hN : WellOrderable (prod (FinSeq l) l) := by
    have h1 : IsOrd (l ∪ omega) := hl.union isOrd_omega
    have h2 : omega ⊆ l ∪ omega := fun z hz => mem_union.2 (.inr hz)
    have h3 : l ≼ᶜ l ∪ omega := leC_of_subset fun z hz => mem_union.2 (.inl hz)
    exact ⟨_, h1, (prod_leC (FinSeq_leC_of_leC h3 h1 h2) h3).trans (square_leC_ord h1 h2)⟩
  obtain ⟨R₂, π₂, κ₂, hR₂, hπ₂, h2⟩ := exists_nmOf_of_map hN
    (D := fun w => opair (psR π (evn w)) (app π (odd w))) (by prove_def)
    fun w hw => opair_mem_prod.2 ⟨hπ.psR_mem (evn_mem hw), hπ.1.2.1.app_mem (odd_mem hw)⟩
  let F : W := sep (Rl W) fun w => app f (plR π (evn w)) = odd w
  have hF : ∀ {z y}, z ∈ Rl W → y ∈ Rl W → (jn z y ∈ F ↔ app f (plR π z) = y) := fun {z y} hz hy => by
    change jn z y ∈ sep (Rl W) (fun w => app f (plR π (evn w)) = odd w) ↔ _
    rw [mem_sep (P := fun w => app f (plR π (evn w)) = odd w), evn_jn hz hy, odd_jn hz hy]
    exact and_iff_right (jn_mem hz hy)
  obtain ⟨E, hE, hs⟩ := exists_tsec 4 (fun i => match i with | 0 => R | 1 => R₂ | 2 => A | _ => F)
    fun i => by
      match i with
      | 0 => exact hR
      | 1 => exact hR₂
      | 2 => exact hA
      | _ + 3 => exact fun w hw => ((mem_sep (P := fun w => app f (plR π (evn w)) = odd w)).1 hw).1
  have e0 : tsec 0 E = R := hs 0 (by omega)
  have e1 : tsec 1 E = R₂ := hs 1 (by omega)
  have e2 : tsec 2 E = A := hs 2 (by omega)
  have e3 : tsec 3 E = F := hs 3 (by omega)
  have hP : ∀ {p}, p ∈ sep (funcs omega l) (fun p => app f p ∈ A) ↔ p ∈ funcs omega l ∧ app f p ∈ A :=
    mem_sep
  have hpl : ∀ {z}, z ∈ Rl W → plR π z ∈ funcs omega l := fun hz => mem_funcs.2 (hπ.isFunc_plR hz)
  -- a code of a strategy gives a strategy, and a play that defeats it
  have key : ∀ (M : W) (B : W), (¬ ∃ σ, Wins l σ M B) → ∀ e, e ∈ Rl W →
      (∀ v, v ∈ Rl W → ∃ x, x ∈ Rl W ∧ Cdd R₂ e (jn v x)) → ∃ z, z ∈ Rl W ∧ plR π z ∉ B ∧
        ∀ k, k ∈ (omega : W) → k ∈ M → Cdd R₂ e (jn (mk k z) (sc z k)) := by
    intro M B hM e he ht
    have hd : ∀ s, s ∈ FinSeq l → ∃ ξ, ξ ∈ l ∧ ∃ v x, v ∈ Rl W ∧ x ∈ Rl W ∧ psR π v = s ∧ app π x = ξ ∧
        Cdd R₂ e (jn v x) := fun s hs => by
      obtain ⟨v, hv, h3⟩ := hπ.exists_psR hW h0 hs
      obtain ⟨x, hx, h4⟩ := ht v hv
      exact ⟨_, hπ.1.2.1.app_mem hx, v, x, hv, hx, h3, rfl, h4⟩
    have hs : ∀ s, s ∈ FinSeq l → _ := fun s hs =>
      lst_spec (P := fun ξ => ξ ∈ l ∧ ∃ v x, v ∈ Rl W ∧ x ∈ Rl W ∧ psR π v = s ∧ app π x = ξ ∧
        Cdd R₂ e (jn v x)) (hl.mem (hd s hs).choose_spec.1) (hd s hs).choose_spec
    obtain ⟨σ, hσ⟩ : ∃ σ : W, σ = lam (FinSeq l) fun s => lst fun ξ => ξ ∈ l ∧ ∃ v x, v ∈ Rl W ∧
      x ∈ Rl W ∧ psR π v = s ∧ app π x = ξ ∧ Cdd R₂ e (jn v x) := ⟨_, rfl⟩
    have h3 : ∀ s, s ∈ FinSeq l → app σ s ∈ l ∧ ∃ v x, v ∈ Rl W ∧ x ∈ Rl W ∧ psR π v = s ∧
        app π x = app σ s ∧ Cdd R₂ e (jn v x) := fun s h4 => by
      rw [hσ, app_lam h4]; exact (hs s h4).2.1
    have h4 : ¬ Wins l σ M B := fun h => hM ⟨σ, h⟩
    have h5 : ∃ p, IsFunc p omega l ∧ Follows σ M p ∧ p ∉ B := by
      by_contra h6
      push Not at h6
      exact h4 ⟨(hσ ▸ isFn_lam _).isFunc fun s hs => (h3 s hs).1, h6⟩
    obtain ⟨p, hp, h6, h7⟩ := h5
    obtain ⟨z, hz, rfl⟩ := hπ.exists_plR hW hp
    refine ⟨z, hz, h7, fun k hk hkM => ?_⟩
    obtain ⟨-, v, x, hv, hx, h8, h9, h10⟩ := h3 _ (hp.rst_mem_FinSeq hk)
    have h11 := jn_mem (mk_mem hk hz) (sc_mem hz hk)
    rw [hπ₂.cdd_iff he h11, (h2 _ _ h11 (jn_mem hv hx)).2 ?_, ← hπ₂.cdd_iff he (jn_mem hv hx)]
    · exact h10
    · rw [evn_jn (mk_mem hk hz) (sc_mem hz hk), odd_jn (mk_mem hk hz) (sc_mem hz hk), evn_jn hv hx,
        odd_jn hv hx, psR_mk hk hz, h8, h9, ← h6 k hk hkM, app_plR hk]
  refine ⟨E, hE, ?_⟩
  unfold CtrOD
  rw [e0, e1, e2, e3]
  have hfm : ∀ {z}, z ∈ Rl W → app f (plR π z) ∈ Rl W := fun hz => hf.1.app_mem (hpl hz)
  refine ⟨hπ.isSPw, hπ₂.isSPw, fun w hw w' hw' => ?_, fun z hz => ?_, fun z hz z' hz' y hy y' hy' h3 h4 h5
    => ?_, fun z hz y hy h3 k hk => ?_, fun e he ht => ?_, fun e he ht => ?_⟩
  · rw [hπ₂.eqvR_iff hw hw', h2 w w' hw hw', hπ.sameP_iff hw hw']
  · exact ⟨_, hfm hz, (hF hz (hfm hz)).2 rfl⟩
  · rw [← (hF hz hy).1 h4, ← (hF hz' hy').1 h5]
    refine congrArg (app f) ((hπ.isFunc_plR hz).ext (hπ.isFunc_plR hz') fun k hk => ?_)
    rw [app_plR hk, app_plR hk]
    exact (hπ.eqvR_iff (sc_mem hz hk) (sc_mem hz' hk)).1 (h3 k hk)
  · obtain ⟨m, hm, h4⟩ := hf.2 _ k (hpl hz) hk
    refine ⟨m, hm, fun z' hz' y' hy' h5 h6 => ?_⟩
    rw [← (hF hz hy).1 h3, ← (hF hz' hy').1 h6]
    have hms := mem_omega_subset hm
    refine h4 _ (hpl hz') (((hπ.isFunc_plR hz').rst hms).ext ((hπ.isFunc_plR hz).rst hms) fun i hi => ?_)
    have hi' := hms i hi
    rw [(hπ.isFunc_plR hz').app_rst hms hi, (hπ.isFunc_plR hz).app_rst hms hi, app_plR hi', app_plR hi']
    exact ((hπ.eqvR_iff (sc_mem hz hi') (sc_mem hz' hi')).1 (h5 i hi' hi)).symm
  · obtain ⟨z, hz, h3, h4⟩ := key evs _ (fun h => hdet (.inl h)) e he ht
    refine ⟨z, hz, _, hfm hz, (hF hz (hfm hz)).2 rfl, fun h5 => h3 (hP.2 ⟨hpl hz, h5⟩), fun k hk => ?_⟩
    exact h4 _ (dbl_mem hk) (dbl_mem_evs hk)
  · obtain ⟨z, hz, h3, h4⟩ := key (omega \ evs) _ (fun h => hdet (.inr h)) e he ht
    refine ⟨z, hz, _, hfm hz, (hF hz (hfm hz)).2 rfl, ?_, fun k hk => ?_⟩
    · by_contra h5
      exact h3 (mem_sdiff.2 ⟨hpl hz, fun h6 => h5 (hP.1 h6).2⟩)
    · exact h4 _ (succ_mem_omega (dbl_mem hk)) (mem_evs_iff_dbl hk).2

/-- **No counterexample to Ordinal Determinacy is coded by a Suslin and co-Suslin set.**
(`fn:11-ordinal-determinacy`) -/
theorem _root_.SetModel.AD.not_ctrOD (hW : AD W) (hD : DCon (Rl W)) {E : W} (hE : SCS E) : ¬ CtrOD E := by
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨π, l, hπ⟩ := h1.exists_nmOf hD
  obtain ⟨π₂, κ₂, hπ₂⟩ := h2.exists_nmOf hD
  have hx₀ : cstR (∅ : W) ∈ Rl W := cstR_mem empty_mem_omega
  have hpl : ∀ {z}, z ∈ Rl W → plR π z ∈ funcs omega l := fun hz => mem_funcs.2 (hπ.isFunc_plR hz)
  have heq : ∀ {z z'}, z ∈ Rl W → z' ∈ Rl W → plR π z = plR π z' →
      ∀ i, i ∈ (omega : W) → EqvR (tsec 0 E) (sc z i) (sc z' i) := fun hz hz' h i hi => by
    rw [hπ.eqvR_iff (sc_mem hz hi) (sc_mem hz' hi), ← app_plR hi, h, app_plR hi]
  -- the function on the plays
  obtain ⟨f, hf, hf'⟩ := exists_fn_of_unique (R := fun p y => y ∈ Rl W ∧ ∃ z, z ∈ Rl W ∧ plR π z = p ∧
      jn z y ∈ tsec 3 E) (funcs omega l) (fun p hp => by
        obtain ⟨z, hz, h9⟩ := hπ.exists_plR hW (mem_funcs.1 hp)
        obtain ⟨y, hy, h10⟩ := h4 z hz
        exact ⟨y, hy, z, hz, h9, h10⟩) (fun p _ y y' hy hy' => by
        obtain ⟨hy, z, hz, h9, h10⟩ := hy
        obtain ⟨hy', z', hz', h9', h10'⟩ := hy'
        exact h5 z hz z' hz' y hy y' hy' (heq hz hz' (h9.trans h9'.symm)) h10 h10')
  have hfy : ∀ {z y}, z ∈ Rl W → y ∈ Rl W → jn z y ∈ tsec 3 E → app f (plR π z) = y :=
      fun {z y} hz hy h9 => by
    obtain ⟨hy', z', hz', h9', h10'⟩ := hf' _ (hpl hz)
    exact h5 z' hz' z hz _ hy' y hy (heq hz' hz h9') h10' h9
  have hfc : IsCtsM l f := by
    refine ⟨hf.isFunc fun p hp => (hf' p hp).1, fun p k hp hk => ?_⟩
    obtain ⟨hy, z, hz, rfl, h9⟩ := hf' p hp
    obtain ⟨m, hm, h10⟩ := h6 z hz _ hy h9 k hk
    refine ⟨m, hm, fun q hq h11 => ?_⟩
    obtain ⟨hy', z', hz', rfl, h9'⟩ := hf' q hq
    refine h10 z' hz' _ hy' (fun i hi him => ?_) h9'
    have hms := mem_omega_subset hm
    rw [hπ.eqvR_iff (sc_mem hz hi) (sc_mem hz' hi), ← app_plR hi, ← app_plR hi,
      ← (hπ.isFunc_plR hz).app_rst hms him, ← h11, (hπ.isFunc_plR hz').app_rst hms him]
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  have hdet := hW.isDet_of_scs hD hθ (hπ.1.mem_theta hθ) (.refl l) ⟨_, hπ.1.2.1.app_mem hx₀⟩ hfc
    (hE.tsec 2) evs
  have hP : ∀ {p}, p ∈ sep (funcs omega l) (fun p => app f p ∈ tsec 2 E) ↔
    p ∈ funcs omega l ∧ app f p ∈ tsec 2 E := mem_sep
  -- a winning strategy has a code
  have key : ∀ σ M B, Wins l σ M B → ∃ e, e ∈ Rl W ∧
      (∀ v, v ∈ Rl W → ∃ x, x ∈ Rl W ∧ Cdd (tsec 1 E) e (jn v x)) ∧ ∀ z, z ∈ Rl W →
        (∀ k, k ∈ (omega : W) → k ∈ M → Cdd (tsec 1 E) e (jn (mk k z) (sc z k))) → plR π z ∈ B := by
    intro σ M B hσ
    have hX : ∀ w, w ∈ sep (Rl W) (fun w => app σ (psR π (evn w)) = app π (odd w)) ↔
      w ∈ Rl W ∧ app σ (psR π (evn w)) = app π (odd w) := fun w => mem_sep
    obtain ⟨e, he, h9⟩ := hW.exists_cdd hπ₂ (X := sep (Rl W) fun w =>
      app σ (psR π (evn w)) = app π (odd w)) (fun w hw => ((hX w).1 hw).1) (fun w w' hw hw' h10 => by
        obtain ⟨hw, h11⟩ := (hX w).1 hw
        have h12 := (hπ.sameP_iff hw hw').1 ((h3 w hw w' hw').1 ((hπ₂.eqvR_iff hw hw').2 h10))
        obtain ⟨h13, h14⟩ := opair_inj.1 h12
        exact (hX w').2 ⟨hw', by rw [← h13, h11, h14]⟩)
    refine ⟨e, he, fun v hv => ?_, fun z hz h10 => ?_⟩
    · obtain ⟨x, hx, h10⟩ := hπ.1.2.2 _ (hσ.1.app_mem (hπ.psR_mem hv))
      refine ⟨x, hx, (h9 _ (jn_mem hv hx)).2 ((hX _).2 ⟨jn_mem hv hx, ?_⟩)⟩
      rw [evn_jn hv hx, odd_jn hv hx, h10]
    · refine hσ.2 _ (hπ.isFunc_plR hz) fun k hk hkM => ?_
      have h11 := mk_mem hk hz
      have h12 := sc_mem hz hk
      have h13 := ((hX _).1 ((h9 _ (jn_mem h11 h12)).1 (h10 k hk hkM))).2
      rw [evn_jn h11 h12, odd_jn h11 h12, psR_mk hk hz] at h13
      rw [app_plR hk, h13]
  rcases hdet with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · obtain ⟨e, he, ht, h9⟩ := key σ _ _ hσ
    obtain ⟨z, hz, y, hy, h10, h11, h12⟩ := h7 e he ht
    refine h11 ?_
    rw [← hfy hz hy h10]
    refine (hP.1 (h9 z hz fun k hk hkM => ?_)).2
    obtain ⟨-, j, hj, rfl⟩ := mem_evs.1 hkM
    exact h12 j hj
  · obtain ⟨e, he, ht, h9⟩ := key σ _ _ hσ
    obtain ⟨z, hz, y, hy, h10, h11, h12⟩ := h8 e he ht
    refine (mem_sdiff.1 (h9 z hz fun k hk hkM => ?_)).2 (hP.2 ⟨hpl hz, by rwa [hfy hz hy h10]⟩)
    obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hk
    · exact ((mem_sdiff.1 hkM).2 (dbl_mem_evs hj)).elim
    · exact h12 j hj

/-- **Ordinal Determinacy by reflection.** If real formulas reflect to Suslin and co-Suslin sets, then
Ordinal Determinacy holds. -/
theorem _root_.SetModel.ReflectsGood.ordDet (hW : AD W) (hD : DCon (Rl W))
    (hr : ReflectsGood (SCS (V := W))) : OrdDet W := by
  intro θ l f A hθ hl h0 hf hA
  by_contra hdet
  obtain ⟨E, hE, h1⟩ := hW.exists_ctrOD (hθ.isOrd.mem hl) (hθ.isImR hl h0) h0 hf hA hdet
  obtain ⟨E', hE', h2⟩ := hr.exists_of_UR (P := fun _ E => CtrOD E) UR.ctrOD hE h1
  exact hW.not_ctrOD hD hE' h2

end

end DerivedModel
