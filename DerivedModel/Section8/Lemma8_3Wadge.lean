module

public import DerivedModel.Section8.Lemma8_3Levels

/-!
# Initial segments of the Wadge order in `Σ₁` form

* `join2 R B C`: one set of reals that codes the two sets `B` and `C` of reals.
* `WLeV R B C`, `RdV R B C c`: the relations "`B` is below `C` in the Wadge order" and "if `c` is a
  code, then `B` is the set with the code `c` relative to `C`", with a set `R` in place of the set
  of reals. They are given by real formulas about `join2 R B C`, so they are `Δ₁` relations.
* `WkOn R c P γ`: the set `P` is an initial segment of the Wadge order, and `c : P → γ` is its rank
  function. This is a `Δ₁` relation (`D1.wkOn`). For the set of all reals, `P` is the set of the
  sets of reals with a Wadge rank in `γ` (`WkOn.mem_iff`).
* `WkOn.map`, `exists_wkOn_inL`: initial segments of the Wadge order of `L(C, ℝ)` are initial
  segments of the Wadge order of the universe, and the one below `C` belongs to `L(C, ℝ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Real formulas about two sets of reals -/

/-- The set of the reals `w` with `odd w ∈ B` if `w(0) = 0`, and `odd w ∈ C` if `w(0) = 1`, where
`w(0)` is the first digit of `evn w`. -/
noncomputable def join2 {V : Type u} [L.Structure V] [IsZF V] (R B C : V) : V :=
  sep R fun w => (app (evn w) ∅ = ∅ ∧ odd w ∈ B) ∨ (app (evn w) ∅ = succ ∅ ∧ odd w ∈ C)

section Join

variable {V : Type u} [L.Structure V] [IsZF V] {B C y : V}

theorem join2_subset : join2 (Rl V) B C ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

theorem secR_join2 (hB : B ⊆ Rl V) (hC : C ⊆ Rl V) :
    secR (join2 (Rl V) B C) (num 0) = B ∧ secR (join2 (Rl V) B C) (num 1) = C := by
  have h : ∀ i, i ∈ (omega : V) → ∀ y, y ∈ secR (join2 (Rl V) B C) i ↔ y ∈ Rl V ∧
      ((i = ∅ ∧ y ∈ B) ∨ (i = succ ∅ ∧ y ∈ C)) := fun i hi y => by
    rw [secR, mem_sep]
    refine and_congr_right fun hy => ?_
    have h1 := cstR_mem hi
    rw [join2, mem_sep, and_iff_right (jn_mem h1 hy), evn_jn h1 hy, odd_jn h1 hy,
      app_cstR empty_mem_omega]
  have h1 : (∅ : V) ≠ succ ∅ := (succ_ne_empty _).symm
  constructor
  · refine SetModel.ext fun y => (h _ empty_mem_omega y).trans ?_
    simp only [h1, false_and, or_false, true_and]
    exact and_iff_right_of_imp (hB y)
  · refine SetModel.ext fun y => (h _ (succ_mem_omega empty_mem_omega) y).trans ?_
    simp only [h1.symm, false_and, false_or, true_and]
    exact and_iff_right_of_imp (hC y)

end Join

section S1

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.evn ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.odd ?_)

theorem _root_.SetModel.S1T.join2 (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    S1T fun A c => join2 (f A c) (g A c) (h A c) := by
  have h1 := hg.comp_init
  have h2 := hh.comp_init
  unfold DerivedModel.join2; prove_s1

/-- The bounded form of a real formula about two sets of reals. -/
theorem _root_.SetModel.D1.realV {m : ℕ} (φ : RF m) (hf : S1T f) (hg : S1T g)
    {t : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A} (ht : ∀ i, S1T (t i)) :
    D1 fun A c => φ.realV (f A c) omega (g A c) fun i => t i A c := by
  have h1 : D1 fun (A : ZModel.{u}) (c : Fin (m + 3) → A) =>
      φ.realV (c (Fin.last _)) (c (Fin.last _).castSucc) (c (Fin.last m).castSucc.castSucc)
        fun i => c i.castSucc.castSucc.castSucc :=
    .of_d0 (.realV φ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ fun i =>
      ⟨_, fun _ _ => rfl⟩)
  let θ : Fin (m + 3) → ∀ A : ZModel.{u}, (Fin n → A) → A :=
    Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin n → A) → A)
      (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin n → A) → A)
        (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin n → A) → A) t g) fun _ _ => omega) f
  have hθ : ∀ i, S1T (θ i) := Fin.lastCases (by simpa [θ] using hf)
    (Fin.lastCases (by simpa [θ] using S1T.omega)
    (Fin.lastCases (by simpa [θ] using hg) fun i => by simpa [θ] using ht i))
  exact (h1.comp hθ).congr fun A c => by simp [θ]

end S1

/-- The real `odd c` is a code of a continuous function. -/
def CtsCode {V : Type u} [L.Structure V] [IsZF V] (c : V) : Prop :=
  ∀ x, x ∈ Rl V → ∀ k, k ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ ∀ y, y ∈ Rl V →
    (∀ i, i ∈ (omega : V) → i ∈ m → app y i = app x i) → app (cf (odd c) y) k = app (cf (odd c) x) k

/-- For all reals `x`, `x ∈ B` if and only if `x` is in the set with the code `c` relative to `C`.
-/
def IsRd {V : Type u} [L.Structure V] [IsZF V] (B C c : V) : Prop :=
  ∀ x, x ∈ Rl V → (x ∈ B ↔ (app c ∅ = ∅ ↔ cf (odd c) x ∈ C))

section Reductions

variable {V : Type u} [L.Structure V] [IsZF V] {B C c : V}

theorem ctsCode_iff (hc : c ∈ Rl V) : CtsCode c ↔ IsCts (lam (Rl V) (cf (odd c))) := by
  have h0 := odd_mem hc
  have h1 : IsFunc (lam (Rl V) (cf (odd c))) (Rl V) (Rl V) :=
    (isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact cf_mem h0 hx
  rw [isCts_iff, and_iff_right h1]
  refine forall₂_congr fun x hx => forall₂_congr fun k _ => exists_congr fun m =>
    and_congr_right fun hm =>
    forall₂_congr fun y hy => ?_
  rw [app_lam hx, app_lam hy]
  refine imp_congr_left ⟨fun h => ?_, fun h i hi him => ?_⟩
  · have hmω := mem_omega_subset hm
    exact ((mem_Rl.1 hy).rst hmω).ext ((mem_Rl.1 hx).rst hmω) fun i hi => by
      rw [(mem_Rl.1 hy).app_rst hmω hi, (mem_Rl.1 hx).app_rst hmω hi]; exact h i (hmω i hi) hi
  · have hmω := mem_omega_subset hm
    rw [← (mem_Rl.1 hy).app_rst hmω him, h, (mem_Rl.1 hx).app_rst hmω him]

theorem isRd_iff (hB : B ⊆ Rl V) : IsRd B C c ↔ B = rd C c := by
  constructor
  · intro h
    exact SetModel.ext fun x => ⟨fun hx => mem_rd.2 ⟨hB x hx, (h x (hB x hx)).1 hx⟩,
      fun hx => (h x (mem_rd.1 hx).1).2 (mem_rd.1 hx).2⟩
  · rintro rfl x hx
    rw [mem_rd, and_iff_right hx]; rfl

theorem wLe_iff_isRd (hB : B ⊆ Rl V) : (∃ c, c ∈ Rl V ∧ CtsCode c ∧ IsRd B C c) ↔ WLe B C := by
  rw [wLe_iff_exists_rd]
  exact exists_congr fun c => and_congr_right fun hc => and_congr (ctsCode_iff hc) (isRd_iff hB)

end Reductions

theorem _root_.SetModel.UR.memSct {n : ℕ} {f g : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hf : URT f)
    (hg : URN g) : UR fun A E c => f A E c ∈ secR E (g A E c) :=
  (UR.mem (.jn (.cstR hg) hf)).congr fun A E c hc => by
    rw [secR, mem_sep]; exact and_iff_right (hf.1 A E c hc)

local macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.memSct ?_ ?_)

theorem exists_rdF : ∃ φ : RF 1, ∀ (A : ZModel.{u}) (E : A) (c : Fin 1 → A), (∀ i, c i ∈ Rl A) →
    ((CtsCode (c 0) → IsRd (secR E ∅) (secR E (succ ∅)) (c 0)) ↔ φ.Real E c) := by
  have h : UR fun (A : ZModel.{u}) E (c : Fin 1 → A) =>
      CtsCode (c 0) → IsRd (secR E ∅) (secR E (succ ∅)) (c 0) := by unfold CtsCode IsRd; prove_ur
  exact h

theorem exists_wLeF : ∃ φ : RF 0, ∀ (A : ZModel.{u}) (E : A) (c : Fin 0 → A), (∀ i, c i ∈ Rl A) →
    ((∃ c, c ∈ Rl A ∧ CtsCode c ∧ IsRd (secR E ∅) (secR E (succ ∅)) c) ↔ φ.Real E c) := by
  have h : UR fun (A : ZModel.{u}) E (_ : Fin 0 → A) =>
      ∃ c, c ∈ Rl A ∧ CtsCode c ∧ IsRd (secR E ∅) (secR E (succ ∅)) c := by
        unfold CtsCode IsRd; prove_ur
  exact h

/-- The bounded form of "if `c` is a code, then `B` is the set with the code `c` relative to `C`".
-/
def RdV {V : Type u} [L.Structure V] [IsZF V] (R B C c : V) : Prop :=
  exists_rdF.{u}.choose.realV R omega (join2 R B C) ![c]

/-- The bounded form of the Wadge order. -/
def WLeV {V : Type u} [L.Structure V] [IsZF V] (R B C : V) : Prop :=
  exists_wLeF.{u}.choose.realV R omega (join2 R B C) ![]

section Bounded

variable {V : Type u} [L.Structure V] [IsZF V] {B C c : V}

theorem rdV_iff (hB : B ⊆ Rl V) (hC : C ⊆ Rl V) (hc : c ∈ Rl V) :
    RdV (Rl V) B C c ↔ (IsCts (lam (Rl V) (cf (odd c))) → B = rd C c) := by
  have h1 : ∀ i, (![c] : Fin 1 → V) i ∈ Rl V := fun i => by fin_cases i; exact hc
  obtain ⟨h2, h3⟩ := secR_join2 hB hC
  rw [RdV, RF.realV_iff (fun _ h => h) _ h1, ← exists_rdF.{u}.choose_spec ⟨V⟩ _ _ h1]
  change (CtsCode c → IsRd (secR (join2 (Rl V) B C) (num 0)) (secR (join2 (Rl V) B C) (num 1)) c) ↔
    _
  rw [h2, h3, ctsCode_iff hc, isRd_iff hB]

theorem wLeV_iff (hB : B ⊆ Rl V) (hC : C ⊆ Rl V) : WLeV (Rl V) B C ↔ WLe B C := by
  have h1 : ∀ i, (![] : Fin 0 → V) i ∈ Rl V := fun i => i.elim0
  obtain ⟨h2, h3⟩ := secR_join2 hB hC
  rw [WLeV, RF.realV_iff (fun _ h => h) _ h1, ← exists_wLeF.{u}.choose_spec ⟨V⟩ _ _ h1]
  change (∃ c, c ∈ Rl V ∧ CtsCode c ∧
    IsRd (secR (join2 (Rl V) B C) (num 0)) (secR (join2 (Rl V) B C) (num 1)) c) ↔ _
  rw [h2, h3, wLe_iff_isRd hB]

end Bounded

section S1

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem _root_.SetModel.D1.rdV (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) :
    D1 fun A c => RdV (f A c) (g A c) (h A c) (k A c) :=
  (D1.realV exists_rdF.{u}.choose hf (.join2 hf hg hh) (t := ![k]) fun i => by
    fin_cases i; exact hk).congr fun A c => iff_of_eq (congrArg _ (funext fun i => by
      fin_cases i; rfl))

theorem _root_.SetModel.D1.wLeV (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    D1 fun A c => WLeV (f A c) (g A c) (h A c) :=
  (D1.realV exists_wLeF.{u}.choose hf (.join2 hf hg hh) (t := fun i => i.elim0) fun i =>
    i.elim0).congr
    fun _ _ => iff_of_eq (congrArg _ (funext fun i => i.elim0))

end S1

/-! ### Initial segments of the Wadge order -/

/-- `P` is an initial segment of the Wadge order of the sets of elements of `R`, and `c` is the rank
function of `P`, with the range `γ`. For the set `R` of all reals this says that `γ` is a set of
Wadge ranks and `P` is the set of the sets of reals with a Wadge rank in `γ` (`WkOn.mem_iff`). -/
def WkOn {V : Type u} [L.Structure V] [IsZF V] (R c P γ : V) : Prop :=
  (IsFunc c P γ ∧ (∀ B, B ∈ P → B ⊆ R) ∧ ∀ ζ, ζ ∈ γ → ∃ B, B ∈ P ∧ app c B = ζ) ∧
    (∀ B, B ∈ P → ∀ z, z ∈ app c B → ∃ B', B' ∈ P ∧ ¬ WLeV R B B' ∧ z = app c B') ∧
      (∀ B, B ∈ P → ∀ B', B' ∈ P → ¬ WLeV R B B' → app c B' ∈ app c B) ∧
        ∀ B, B ∈ P → ∀ a, a ∈ R → ∃ B', B' ∈ P ∧ RdV R B' B a

theorem _root_.SetModel.D1.wkOn {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f)
    (hg : S1T g) (hh : S1T h) (hk : S1T k) : D1 fun A c => WkOn (f A c) (g A c) (h A c)
      (k A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 4 → A) => WkOn (c 0) (c 1) (c 2) (c 3) := by
    unfold WkOn
    repeat' first | refine D1.wLeV ?_ ?_ ?_ | refine D1.rdV ?_ ?_ ?_ ?_ | s1_step
  exact h'.comp (θ := ![f, g, h, k]) fun i => by fin_cases i <;> assumption

section Segments

variable {V : Type u} [L.Structure V] [IsZF V] {A B C c P γ : V}

/-- The values are the Wadge ranks. -/
theorem WkOn.app_eq (hW : WkOn (Rl V) c P γ) (h : IsWadgeWo V) (hB : B ∈ P) : app c B = wr B := by
  obtain ⟨⟨hc, hP, -⟩, h1, h2, h3⟩ := hW
  refine h.induction (P := fun B => B ∈ P → app c B = wr B) (fun B hBR ih hB => ?_) (hP B hB)
    (by prove_def) hB
  have h4 : ∀ B', B' ⊆ Rl V → ¬ WLe B B' → B' ∈ P := fun B' hB' h5 => by
    obtain ⟨a, ha, ha1, rfl⟩ := ((h.1 B B' hBR hB').resolve_left h5).exists_rd
    obtain ⟨B'', h6, h7⟩ := h3 B hB a ha
    rwa [← (rdV_iff (hP _ h6) hBR ha).1 h7 ha1]
  refine SetModel.ext fun z => (Iff.trans ?_ (h.mem_wr hBR).symm)
  constructor
  · intro hz
    obtain ⟨B', hB', h5, rfl⟩ := h1 B hB z hz
    rw [wLeV_iff hBR (hP _ hB')] at h5
    exact ⟨B', hP _ hB', h5, ih B' (hP _ hB') h5 hB'⟩
  · rintro ⟨B', hB', h5, rfl⟩
    have h6 := h4 B' hB' h5
    rw [← ih B' hB' h5 h6]
    exact h2 B hB B' h6 (by rwa [wLeV_iff hBR hB'])

/-- The initial segment is the set of the sets of reals with a Wadge rank in `γ`. -/
theorem WkOn.mem_iff (hW : WkOn (Rl V) c P γ) (h : IsWadgeWo V) (hB : B ⊆ Rl V) : B ∈ P ↔
    wr B ∈ γ := by
  constructor
  · intro h1; rw [← hW.app_eq h h1]; exact hW.1.1.app_mem h1
  · intro h1
    obtain ⟨B', hB', h2⟩ := hW.1.2.2 _ h1
    have hB'R := hW.1.2.1 _ hB'
    rw [hW.app_eq h hB'] at h2
    obtain ⟨a, ha, ha1, rfl⟩ := ((h.wr_eq_iff hB'R hB).1 h2).2.exists_rd
    obtain ⟨B'', h6, h7⟩ := hW.2.2.2 B' hB' a ha
    rwa [← (rdV_iff (hW.1.2.1 _ h6) hB'R ha).1 h7 ha1]

/-- **Existence of initial segments.** -/
theorem exists_wkOn (h : IsWadgeWo V) (hA : A ⊆ Rl V) :
    ∃ c P, WkOn (Rl V) c P (wr A) ∧ A ∉ P := by
  let P : V := sep (power (Rl V)) fun B => wr B ∈ wr A
  have hP : ∀ B, B ∈ P ↔ B ⊆ Rl V ∧ wr B ∈ wr A := fun B => by rw [mem_sep, mem_power]
  have hc : ∀ B, B ∈ P → app (lam P wr) B = wr B := fun B hB => app_lam hB
  have hd : ∀ B B', B ∈ P → B' ⊆ Rl V → WLe B' B → B' ∈ P := fun B B' hB hB' h1 => by
    obtain ⟨h2, h3⟩ := (hP B).1 hB
    exact (hP B').2 ⟨hB', (isOrd_wr _).mem_of_subset_of_mem (isOrd_wr _)
      ((h.wr_subset_iff hB' h2).2 h1) h3⟩
  refine ⟨lam P wr, P, ⟨⟨(isFn_lam _).isFunc fun B hB => by rw [hc B hB]; exact ((hP B).1 hB).2,
    fun B hB => ((hP B).1 hB).1, fun ζ hζ => ?_⟩, fun B hB z hz => ?_, fun B hB B' hB' h1 => ?_,
      fun B hB a ha => ?_⟩, fun h1 => mem_irrefl _ ((hP A).1 h1).2⟩
  · obtain ⟨B, hB, rfl⟩ := h.exists_wr_eq hA hζ
    exact ⟨B, (hP B).2 ⟨hB, hζ⟩, hc _ ((hP B).2 ⟨hB, hζ⟩)⟩
  · have hBR := ((hP B).1 hB).1
    rw [hc B hB, h.mem_wr hBR] at hz
    obtain ⟨B', hB', h1, rfl⟩ := hz
    have h2 := hd B B' hB hB' ((h.1 _ _ hBR hB').resolve_left h1)
    exact ⟨B', h2, by rwa [wLeV_iff hBR hB'], (hc _ h2).symm⟩
  · have hBR := ((hP B).1 hB).1
    have hBR' := ((hP B').1 hB').1
    rw [wLeV_iff hBR hBR'] at h1
    rw [hc B hB, hc B' hB', h.mem_wr hBR]
    exact ⟨B', hBR', h1, rfl⟩
  · have hBR := ((hP B).1 hB).1
    by_cases h1 : IsCts (lam (Rl V) (cf (odd a)))
    · have h2 := hd B _ hB (rd_subset B a) (rd_wLe h1)
      exact ⟨_, h2, (rdV_iff (rd_subset B a) hBR ha).2 fun _ => rfl⟩
    · exact ⟨B, hB, (rdV_iff hBR hBR ha).2 fun h2 => (h1 h2).elim⟩

/-- An initial segment of the Wadge order of `L(C, ℝ)` is one of the Wadge order of the universe. -/
theorem WkOn.map {c P γ : classSub (InL (opair C (Rl V)))} (hW : WkOn (Rl _) c P γ) :
    WkOn (Rl V) (c : V) P γ := by
  have h1 := (SetModel.D1.wkOn (n := 4) (.var 0) (.var 1) (.var 2) (.var 3)).pos.endEmb
    (InL.emb (opair C (Rl V)))
    (c := ![Rl _, c, P, γ]) hW
  have h2 : InL.emb (opair C (Rl V)) (Rl _) = Rl V := InL.coe_Rl C
  change WkOn (InL.emb (opair C (Rl V)) (Rl _)) (c : V) P γ at h1
  rwa [h2] at h1

/-- The initial segment of the Wadge order below the set `C` of reals belongs to `L(C, ℝ)`. -/
theorem exists_wkOn_inL (h : AD V) (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) :
    ∃ c P γ : classSub (InL (opair C (Rl V))), WkOn (Rl _) c P γ ∧ (γ : V) = wr C ∧
      C ∉ (P : V) := by
  let e := InL.emb (opair C (Rl V))
  have hR : ∀ y, y ∈ Rl V → ∃ y', e y' = y := fun y hy => InL.exists_real C hy
  have hRl : e (Rl _) = Rl V := InL.coe_Rl C
  have hC' : InL.set C ⊆ Rl _ := e.subset_iff.1 (by rw [hRl]; exact hC)
  have hw := h.isWadgeWo hdc
  have hw' := (e.ad hR h).isWadgeWo (e.dcon_Rl hR hdc)
  obtain ⟨c, P, h1, h2⟩ := exists_wkOn hw' hC'
  have h3 := h1.map
  have h4 : C ∉ (P : V) := fun h4 => h2 (e.mem_iff.1 h4)
  refine ⟨c, P, _, h1, ?_, h4⟩
  have ho : IsOrd (e (wr (InL.set C))) := e.isOrd_iff.2 (isOrd_wr _)
  have h5 : e (wr (InL.set C)) ⊆ wr C := by
    rw [← (isOrd_wr C).not_mem_iff ho]
    exact fun h5 => h4 ((h3.mem_iff hw hC).2 h5)
  refine Subset.antisymm h5 ((ho.not_mem_iff (isOrd_wr C)).1 fun h6 => ?_)
  obtain ⟨B, hB, h7⟩ := hw.exists_wr_eq hC h6
  have h8 : WLe B C := (hw.wr_subset_iff hB hC).1 (h7 ▸ h5)
  obtain ⟨a, ha, -, rfl⟩ := h8.exists_rd
  obtain ⟨a', rfl⟩ := hR a ha
  have h9 : rd C (e a') = e (rd (InL.set C) a') := (e.map_rd hRl (InL.set C) a').symm
  have h10 : rd (InL.set C) a' ∉ P := fun h10 => by
    have h11 := (h3.mem_iff hw hB).1 (h9 ▸ e.mem_iff.2 h10)
    rw [← h7] at h11; exact mem_irrefl _ h11
  rw [h1.mem_iff hw' (rd_subset _ _), hw'.wr_mem_iff (rd_subset _ _) hC', not_not, ← e.wLe_iff hRl,
    ← h9] at h10
  have h12 := (hw.wr_subset_iff hC hB).2 h10
  rw [← h7] at h12
  exact mem_irrefl _ (h12 _ h6)

end Segments

end DerivedModel
