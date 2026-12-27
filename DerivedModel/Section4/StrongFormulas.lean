module

public import DerivedModel.Section3.ClosureExt
public import DerivedModel.Section4.StrongStep
public import DerivedModel.Section4.StrongBase

/-!
# Real formulas and nested real quantifiers

* `atP φ`: the locally constant properties of an atomic real formula `φ`. The set that `φ` defines
  is the uniform `Σ¹₂` set of these properties or its complement.
* `exists_prj`: the set of reals that a real formula defines arises from uniform `Σ¹₂` sets by the
  operations of `Prj`, in the same way in all models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {B : Type u} [L.Structure B] [IsZF B]

/-- The locally constant property with the index `m` that belongs to an atomic formula, at the code
`z` of the values of the variables: the formulas `x_a = ⟨x_b, x_c⟩` and `x_a = (x_b)_{x_c(0)}` fail
at the digit `m`, and the other formulas hold. -/
def atomC : ∀ {n : ℕ}, RF n → B → B → Prop
  | n, .jn a b c, m, z => ¬ (app (vals n z a) (dbl m) = app (vals n z b) m ∧
      app (vals n z a) (succ (dbl m)) = app (vals n z c) m)
  | n, .sec a b c, m, z => ¬ app (vals n z a) m = app (sc (vals n z b) (app (vals n z c) ∅)) m
  | n, .val a b c, _, z => app (vals n z a) (app (vals n z b) ∅) = app (vals n z c) ∅
  | n, .suc a b, _, z => app (vals n z b) ∅ = succ (app (vals n z a) ∅)
  | _, _, _, _ => False

theorem dp_atomC {n : ℕ} (φ : RF n) {k : ℕ} {f g : (Fin k → B) → B} (hf : DT f) (hg : DT g) :
    DP fun c => atomC φ (f c) (g c) := by
  cases φ <;> simp only [atomC] <;> prove_def

theorem lcp_atomC {n : ℕ} (φ : RF n) {m : B} (hm : m ∈ (omega : B)) :
    LCP fun w => atomC φ m (evn (evn w)) := by
  have hv : ∀ i : Fin n, LCR fun w : B => vals n (evn (evn w)) i := fun i => LCR.id.evn.evn.vals i
  have h0 : ∀ i : Fin n, LCN fun w : B => app (vals n (evn (evn w)) i) ∅ :=
    fun i => (hv i).app (.const empty_mem_omega)
  have hc := LCN.const hm
  cases φ with
  | jn a b c => exact ((((hv a).app hc.dbl).eq ((hv b).app hc)).and
      (((hv a).app hc.dbl.succ).eq ((hv c).app hc))).not
  | sec a b c => exact (((hv a).app hc).eq (((hv b).sc (h0 c)).app hc)).not
  | val a b c => exact ((hv a).app (h0 b)).eq (h0 c)
  | suc a b => exact (h0 b).eq (h0 a).succ
  | falsum => exact .const _
  | mem _ => exact .const _
  | imp _ _ => exact .const _
  | all _ => exact .const _

theorem map_atomC {A : Type u} [L.Structure A] [IsZF A] (E : EndEmb A B) {n : ℕ} (φ : RF n) {m z : A} :
    atomC φ (E m) (E z) ↔ atomC φ m z := by
  cases φ <;> simp only [atomC, sc, ← map_vals, ← E.map_empty, ← E.map_app, ← E.map_dbl, ← E.map_succ,
    ← E.map_row, E.eq_iff]

end Defs

/-- The locally constant properties of an atomic formula. -/
def atP {n : ℕ} (φ : RF n) : LPred.{u} where
  P _ m w := atomC φ m (evn (evn w))
  dp _ := dp_atomC φ (by prove_def) (by prove_def)
  map {_ _} E {_ _} _ _ := by rw [← E.map_evn, ← E.map_evn]; exact map_atomC E φ
  lc _ _ hm := lcp_atomC φ hm

variable {B : Type u} [L.Structure B] [IsZF B]

theorem mem_sig_atP {n : ℕ} {φ : RF n} {z : B} : z ∈ (atP φ).sig.S ⟨B⟩ ↔
    z ∈ Rl B ∧ ∃ m, m ∈ (omega : B) ∧ atomC φ m z := by
  refine (atP φ).mem_sigS.trans (and_congr_right fun hz => ?_)
  have h1 : ∀ y y', y ∈ Rl B → y' ∈ Rl B → ∀ m, (atP φ).At m (jn (jn z y) y') ↔ atomC φ m z :=
    fun y y' hy hy' m => by
      change atomC φ m (evn (evn (jn (jn z y) y'))) ↔ _
      rw [evn_jn (jn_mem hz hy) hy', evn_jn hz hy]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨m, hm, h2⟩ := h y hy
    exact ⟨m, hm, (h1 y y hy hy m).1 h2⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨z, hz, fun y' hy' => ⟨m, hm, (h1 z y' hz hy' m).2 h⟩⟩

/-- The class of the uniform `Σ¹₂` sets. -/
def IsSg (D : RSet.{u}) : Prop := ∃ Q : LPred.{u}, D = Q.sig

/-- **Real formulas define sets of finite depth.** -/
theorem exists_prj : ∀ {n : ℕ} (φ : RF n), ∃ (N : ℕ) (D : RSet.{u}), Prj IsSg N D ∧
    ∀ (B : Type u) [L.Structure B] [IsZF B], D.S ⟨B⟩ = rfS φ (∅ : B)
  | n, .falsum => ⟨0, _, .base ⟨atP (.falsum (n := n)), rfl⟩, fun B _ _ => SetModel.ext fun z => by
      rw [mem_sig_atP, mem_rfS]
      exact and_congr_right fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => h.elim⟩⟩
  | n, .mem i => ⟨0, _, .base ⟨atP (.mem i), rfl⟩, fun B _ _ => SetModel.ext fun z => by
      rw [mem_sig_atP, mem_rfS]
      exact and_congr_right fun _ => ⟨fun ⟨_, _, h⟩ => h.elim, fun h => (notMem_empty _ h).elim⟩⟩
  | n, .jn a b c => ⟨0, _, .compl (.base ⟨atP (.jn a b c), rfl⟩), fun B _ _ => SetModel.ext fun z => by
      refine mem_sdiff.trans ?_
      rw [mem_sig_atP, mem_rfS]
      refine and_congr_right fun hz => ?_
      rw [and_iff_right hz]
      have hv := fun i => vals_mem (n := n) hz i
      constructor
      · intro h
        push Not at h
        have h2 : ∀ m, m ∈ (omega : B) → app (vals n z a) (dbl m) = app (vals n z b) m ∧
            app (vals n z a) (succ (dbl m)) = app (vals n z c) m := fun m hm => not_not.1 (h m hm)
        refine ⟨(mem_Rl.1 (evn_mem (hv a))).ext (mem_Rl.1 (hv b)) fun m hm => ?_,
          (mem_Rl.1 (odd_mem (hv a))).ext (mem_Rl.1 (hv c)) fun m hm => ?_⟩
        · rw [app_evn hm]; exact (h2 m hm).1
        · rw [app_odd hm]; exact (h2 m hm).2
      · rintro ⟨h1, h2⟩ ⟨m, hm, h3⟩
        exact h3 ⟨by rw [← h1, app_evn hm], by rw [← h2, app_odd hm]⟩⟩
  | n, .sec a b c => ⟨0, _, .compl (.base ⟨atP (.sec a b c), rfl⟩), fun B _ _ => SetModel.ext fun z => by
      refine mem_sdiff.trans ?_
      rw [mem_sig_atP, mem_rfS]
      refine and_congr_right fun hz => ?_
      rw [and_iff_right hz]
      have hv := fun i => vals_mem (n := n) hz i
      constructor
      · intro h
        push Not at h
        exact (mem_Rl.1 (hv a)).ext (mem_Rl.1 (sc_mem (hv b)
          ((mem_Rl.1 (hv c)).app_mem empty_mem_omega))) fun m hm => not_not.1 (h m hm)
      · rintro h1 ⟨m, hm, h3⟩
        exact h3 (congrArg (app · m) h1)⟩
  | n, .val a b c => ⟨0, _, .base ⟨atP (.val a b c), rfl⟩, fun B _ _ => SetModel.ext fun z => by
      rw [mem_sig_atP, mem_rfS]
      exact and_congr_right fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨∅, empty_mem_omega, h⟩⟩⟩
  | n, .suc a b => ⟨0, _, .base ⟨atP (.suc a b), rfl⟩, fun B _ _ => SetModel.ext fun z => by
      rw [mem_sig_atP, mem_rfS]
      exact and_congr_right fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨∅, empty_mem_omega, h⟩⟩⟩
  | n, .imp φ ψ => by
    obtain ⟨N, D, hD, h⟩ := exists_prj φ
    obtain ⟨N', D', hD', h'⟩ := exists_prj ψ
    refine ⟨max N N', _, ((hD.mono_le (le_max_left N N')).inter
      (hD'.mono_le (le_max_right N N')).compl).compl, fun B _ _ => SetModel.ext fun z => ?_⟩
    refine mem_sdiff.trans ?_
    rw [show (D.inter D'.compl).S ⟨B⟩ = D.S ⟨B⟩ ∩ (Rl B \ D'.S ⟨B⟩) from rfl, h, h', mem_inter,
      mem_sdiff, mem_rfS, mem_rfS, mem_rfS]
    change _ ↔ z ∈ Rl B ∧ (φ.Real ∅ (vals n z) → ψ.Real ∅ (vals n z))
    tauto
  | n, .all φ => by
    obtain ⟨N, D, hD, h⟩ := exists_prj φ
    refine ⟨N + 1, _, hD.compl.ex.compl, fun B _ _ => SetModel.ext fun z => ?_⟩
    refine mem_sdiff.trans ?_
    rw [show D.compl.ex.S ⟨B⟩ = exRl (Rl B \ D.S ⟨B⟩) from rfl, h, mem_rfS, exRl, mem_sep]
    refine and_congr_right fun hz => ⟨fun h1 y hy => ?_, fun h1 ⟨_, y, hy, h2⟩ => ?_⟩
    · by_contra h2
      refine h1 ⟨hz, y, hy, mem_sdiff.2 ⟨jn_mem hz hy, fun h3 => h2 ?_⟩⟩
      rw [mem_rfS, vals_jn hz hy] at h3
      exact h3.2
    · refine (mem_sdiff.1 h2).2 (mem_rfS.2 ⟨jn_mem hz hy, ?_⟩)
      rw [vals_jn hz hy]; exact h1 y hy

end DerivedModel
