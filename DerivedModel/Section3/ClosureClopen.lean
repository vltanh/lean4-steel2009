module

public import DerivedModel.Section3.ClosureComb
public import SetModel.Determinacy.RealFormulas

/-!
# Finite sequences of reals in one real, and local constancy

Lemmas for the induction on real formulas in the proof of Theorem 3.6 of J. R. Steel, *The derived
model theorem*.

* `vals n z : Fin n → V`: the reals `c_0, …, c_{n-1}` that the real `z` codes, by repeated halving;
  every sequence of reals has a code (`exists_vals`), and `vals n z i = cps z (vd n i)` for a
  function `vd n i` on `ω`.
* `LCN f`, `LCR F`, `LCP P`: the function `f` from the reals to `ω` is locally constant, every digit
  of the function `F` from the reals to the reals is locally constant, and the property `P` of reals
  is locally constant. `LCP.isClopenR`: such a property defines a clopen set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes of finite sequences of reals -/

/-- The reals `c_0, …, c_{n-1}` that the real `z` codes. -/
noncomputable def vals : ∀ n : ℕ, V → Fin n → V
  | 0, _ => Fin.elim0
  | n + 1, z => Fin.snoc (vals n (evn z)) (odd z)

@[simp] theorem vals_last (z : V) : vals (n + 1) z (Fin.last n) = odd z := by simp [vals]

@[simp] theorem vals_castSucc (z : V) (i : Fin n) :
    vals (n + 1) z i.castSucc = vals n (evn z) i := by simp [vals]

theorem DT.vals' : ∀ {n : ℕ} (i : Fin n) {m : ℕ} {f : (Fin m → V) → V}, DT f →
    DT fun c => vals n (f c) i
  | 0, i, _, _, _ => i.elim0
  | n + 1, i, _, f, hf => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hf.odd
    · simpa using DT.vals' i hf.evn

@[defn] protected theorem DT.vals {n : ℕ} {i : Fin n} {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) :
    DT fun c => vals n (f c) i := DT.vals' i hf

theorem vals_mem : ∀ {n : ℕ} {z : V}, z ∈ Rl V → ∀ i, vals n z i ∈ Rl V
  | 0, _, _, i => i.elim0
  | n + 1, z, hz, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using odd_mem hz
    · rw [vals_castSucc]; exact vals_mem (evn_mem hz) i

theorem vals_jn {z y : V} (hz : z ∈ Rl V) (hy : y ∈ Rl V) :
    vals (n + 1) (jn z y) = Fin.snoc (vals n z) y := by
  rw [vals, evn_jn hz hy, odd_jn hz hy]

/-- Every finite sequence of reals has a code. -/
theorem exists_vals : ∀ {n : ℕ} (c : Fin n → V), (∀ i, c i ∈ Rl V) → ∃ z, z ∈ Rl V ∧ vals n z = c
  | 0, c, _ => ⟨cstR ∅, cstR_mem empty_mem_omega, funext fun i => i.elim0⟩
  | n + 1, c, hc => by
    obtain ⟨z, hz, h⟩ := exists_vals (Fin.init c) fun i => hc _
    refine ⟨jn z (c (Fin.last n)), jn_mem hz (hc _), ?_⟩
    rw [vals_jn hz (hc _), h, Fin.snoc_init_self]

/-- The digits of `z` that give the `i`-th real coded by `z`. -/
noncomputable def vd : ∀ n : ℕ, Fin n → V
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (lam omega fun k => succ (dbl k))
    fun i => lam omega fun k => dbl (app (vd n i) k)

theorem vd_last : (vd (n + 1) (Fin.last n) : V) = lam omega fun k => succ (dbl k) := by simp [vd]

theorem vd_castSucc (i : Fin n) :
    (vd (n + 1) i.castSucc : V) = lam omega fun k => dbl (app (vd n i) k) := by simp [vd]

theorem isFunc_vd : ∀ {n : ℕ} (i : Fin n), IsFunc (vd n i : V) omega omega
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [vd_last]
      exact (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact succ_mem_omega (dbl_mem hk)
    · rw [vd_castSucc]
      exact (isFn_lam _).isFunc fun k hk => by
        rw [app_lam hk]; exact dbl_mem ((isFunc_vd i).app_mem hk)

theorem cps_vd : ∀ {n : ℕ} (i : Fin n) {z : V}, z ∈ Rl V → cps z (vd n i) = vals n z i
  | 0, i, _, _ => i.elim0
  | n + 1, i, z, hz => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [vd_last, vals_last, cps, odd]
      exact lam_congr fun k hk => by rw [app_lam hk]
    · rw [vd_castSucc, vals_castSucc, ← cps_vd i (evn_mem hz), cps, cps]
      exact lam_congr fun k hk => by
        rw [app_lam hk, evn, app_lam ((isFunc_vd i).app_mem hk)]

section Emb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem map_vals : ∀ {n : ℕ} (z : W) (i : Fin n), e (vals n z i) = vals n (e z) i
  | 0, _, i => i.elim0
  | n + 1, z, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [vals_last, vals_last, e.map_odd]
    · rw [vals_castSucc, vals_castSucc, map_vals, e.map_evn]

theorem map_vd : ∀ {n : ℕ} (i : Fin n), e (vd n i) = vd n i
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [vd_last, vd_last, e.map_lam (F' := fun k => succ (dbl k)) fun k _ => by simp, e.map_omega]
    · rw [vd_castSucc, vd_castSucc, e.map_lam (F' := fun k => dbl (app (vd n i) k)) fun k _ => by
        rw [e.map_dbl, e.map_app, map_vd], e.map_omega]

end Emb

/-! ### Local constancy -/

/-- The function `f` from the reals to `ω` is locally constant. -/
def LCN (f : V → V) : Prop := ∀ x, x ∈ Rl V → f x ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧
  ∀ y, y ∈ Rl V → rst y k = rst x k → f y = f x

/-- Every digit of the function `F` from the reals to the reals is locally constant. -/
def LCR (F : V → V) : Prop := ∀ x, x ∈ Rl V → F x ∈ Rl V ∧ ∀ m, m ∈ (omega : V) →
  ∃ k, k ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y k = rst x k → app (F y) m = app (F x) m

/-- The property `P` of reals is locally constant. -/
def LCP (P : V → Prop) : Prop := ∀ x, x ∈ Rl V → ∃ k, k ∈ (omega : V) ∧
  ∀ y, y ∈ Rl V → rst y k = rst x k → (P y ↔ P x)

theorem LCP.isClopenR {P : V → Prop} (h : LCP P)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : IsClopenR (sep (Rl V) P) :=
      isClopenR_sep h hP

/-- Two moduli of local constancy have a common one. -/
theorem exists_common {x k₁ k₂ : V} (h₁ : k₁ ∈ (omega : V)) (h₂ : k₂ ∈ (omega : V)) :
    ∃ k, k ∈ (omega : V) ∧
      ∀ y : V, rst y k = rst x k → rst y k₁ = rst x k₁ ∧ rst y k₂ = rst x k₂ := by
  obtain ⟨k, hk, h3, h4⟩ := exists_omega_max h₁ h₂
  have h4 := (isOrd_of_mem_omega hk).1 _ h4
  exact ⟨k, hk, fun y h => ⟨by rw [← rst_rst h3, h, rst_rst h3],
    by rw [← rst_rst h4, h, rst_rst h4]⟩⟩

theorem LCR.id : LCR fun x : V => x := fun _ hx => ⟨hx, fun m hm =>
  ⟨succ m, succ_mem_omega hm, fun _ hy h => app_eq_of_rst hx hy hm h⟩⟩

theorem LCR.app {F g : V → V} (hF : LCR F) (hg : LCN g) : LCN fun x => app (F x) (g x) :=
    fun x hx => by
  obtain ⟨h1, k₁, hk₁, h2⟩ := hg x hx
  obtain ⟨h3, h4⟩ := hF x hx
  obtain ⟨k₂, hk₂, h5⟩ := h4 _ h1
  obtain ⟨k, hk, h6⟩ := exists_common (x := x) hk₁ hk₂
  exact ⟨(mem_Rl.1 h3).app_mem h1, k, hk, fun y hy h => by
    change SetModel.app (F y) (g y) = SetModel.app (F x) (g x)
    rw [h2 y hy (h6 y h).1, h5 y hy (h6 y h).2]⟩

theorem LCN.const {a : V} (ha : a ∈ (omega : V)) : LCN fun _ : V => a :=
  fun _ _ => ⟨ha, ∅, empty_mem_omega, fun _ _ _ => rfl⟩

theorem LCN.map {f : V → V} (hf : LCN f) {g : V → V}
    (hg : ∀ m, m ∈ (omega : V) → g m ∈ (omega : V)) : LCN fun x => g (f x) := fun x hx => by
  obtain ⟨h1, k, hk, h2⟩ := hf x hx
  exact ⟨hg _ h1, k, hk, fun y hy h => congrArg g (h2 y hy h)⟩

theorem LCN.succ {f : V → V} (hf : LCN f) : LCN fun x => SetModel.succ (f x) :=
  hf.map fun _ => succ_mem_omega

theorem LCN.dbl {f : V → V} (hf : LCN f) : LCN fun x => SetModel.dbl (f x) :=
  hf.map fun _ => dbl_mem

theorem LCR.evn {F : V → V} (hF : LCR F) : LCR fun x => evn (F x) := fun x hx => by
  obtain ⟨h1, h2⟩ := hF x hx
  refine ⟨evn_mem h1, fun m hm => ?_⟩
  obtain ⟨k, hk, h3⟩ := h2 _ (dbl_mem hm)
  exact ⟨k, hk, fun y hy h => by
    change SetModel.app (SetModel.evn (F y)) m = SetModel.app (SetModel.evn (F x)) m
    rw [SetModel.evn, SetModel.evn, app_lam hm, app_lam hm, h3 y hy h]⟩

theorem LCR.odd {F : V → V} (hF : LCR F) : LCR fun x => odd (F x) := fun x hx => by
  obtain ⟨h1, h2⟩ := hF x hx
  refine ⟨odd_mem h1, fun m hm => ?_⟩
  obtain ⟨k, hk, h3⟩ := h2 _ (succ_mem_omega (dbl_mem hm))
  exact ⟨k, hk, fun y hy h => by
    change SetModel.app (SetModel.odd (F y)) m = SetModel.app (SetModel.odd (F x)) m
    rw [SetModel.odd, SetModel.odd, app_lam hm, app_lam hm, h3 y hy h]⟩

theorem LCR.vals {F : V → V} (hF : LCR F) : ∀ {n : ℕ} (i : Fin n), LCR fun x => vals n (F x) i
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hF.odd
    · simpa using hF.evn.vals i

theorem LCR.sc {F g : V → V} (hF : LCR F) (hg : LCN g) : LCR fun x => sc (F x) (g x) :=
    fun x hx => by
  obtain ⟨h1, k₁, hk₁, h2⟩ := hg x hx
  obtain ⟨h3, h4⟩ := hF x hx
  refine ⟨sc_mem h3 h1, fun m hm => ?_⟩
  rcases omega_cases (pr_mem h1 hm) with h | ⟨j, hj, h⟩
  · exact absurd h (pr_ne h1 hm)
  obtain ⟨k₂, hk₂, h5⟩ := h4 j hj
  obtain ⟨k, hk, h6⟩ := exists_common (x := x) hk₁ hk₂
  exact ⟨k, hk, fun y hy h' => by
    change SetModel.app (SetModel.sc (F y) (g y)) m = SetModel.app (SetModel.sc (F x) (g x)) m
    rw [h2 y hy (h6 y h').1, app_sc h1 hm hj h.symm, app_sc h1 hm hj h.symm, h5 y hy (h6 y h').2]⟩

theorem LCN.eq {f g : V → V} (hf : LCN f) (hg : LCN g) : LCP fun x => f x = g x := fun x hx => by
  obtain ⟨-, k₁, hk₁, h1⟩ := hf x hx
  obtain ⟨-, k₂, hk₂, h2⟩ := hg x hx
  obtain ⟨k, hk, h3⟩ := exists_common (x := x) hk₁ hk₂
  exact ⟨k, hk, fun y hy h => by
    change f y = g y ↔ f x = g x
    rw [h1 y hy (h3 y h).1, h2 y hy (h3 y h).2]⟩

theorem LCP.and {P Q : V → Prop} (hP : LCP P) (hQ : LCP Q) : LCP fun x => P x ∧ Q x :=
    fun x hx => by
  obtain ⟨k₁, hk₁, h1⟩ := hP x hx
  obtain ⟨k₂, hk₂, h2⟩ := hQ x hx
  obtain ⟨k, hk, h3⟩ := exists_common (x := x) hk₁ hk₂
  exact ⟨k, hk, fun y hy h => and_congr (h1 y hy (h3 y h).1) (h2 y hy (h3 y h).2)⟩

theorem LCP.not {P : V → Prop} (hP : LCP P) : LCP fun x => ¬ P x := fun x hx => by
  obtain ⟨k, hk, h1⟩ := hP x hx
  exact ⟨k, hk, fun y hy h => not_congr (h1 y hy h)⟩

theorem LCP.const (p : Prop) : LCP fun _ : V => p :=
  fun _ _ => ⟨∅, empty_mem_omega, fun _ _ _ => Iff.rfl⟩

end DerivedModel
