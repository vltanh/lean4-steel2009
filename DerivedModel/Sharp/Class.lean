module

public import DerivedModel.Sharp.Statements

/-!
# The sharp as the type of a class of indiscernibles

J. R. Steel, *The derived model theorem*, p. 312, defines `C^#` as the type of a closed unbounded
class of indiscernibles for `L(C, ℝ)`, in the language of set theory with names for the reals. The
definition of `IsSharp` speaks about sequences of indiscernibles of all limit lengths, and about
truth in levels of `L(C, ℝ)`. This file proves the statement about the class and about truth in
`L(C, ℝ)`, in models of ZF.

* `IsSharp.exists_class`: if `B` is `C^#`, then `B` is the type of a closed unbounded class of
  indiscernibles for `L(C, ℝ)`.
* `IsSharp.mem_iff_rC_ind`: the same for the function `jF C B`, which lists the indiscernibles.
* `IsSharp.mem_iff_rC`: the case without indiscernibles, the truth of a formula in `L(C, ℝ)` at a
  real.
* `IsSharp.exists_eq_fv`: every element of `L(C, ℝ)` is the value of a term at a real and finitely
  many elements of the class.
* `InL.exists_stage_op`: reflection of a formula from `L(X)` to a level that is closed under an
  operation on ordinals.

For the proof let `jF C B ξ` be the indiscernible with the index `ξ`. A limit ordinal `Θ` that is
closed under `jF C B` is an indiscernible with itself as the index. Among these ordinals there are
some for which the level `L_Θ(C, ℝ)` reflects a given formula, and `B` decides the truth in this
level.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- **Reflection for `L(X)`**, with a level that is closed under an operation `T` on ordinals. -/
theorem InL.exists_stage_op {V : Type u} [L.Structure V] [IsZF V] {X : V} {n k : ℕ}
    (φ : L.BoundedFormula Empty n) (c : Fin k → V) (hc : ∀ i, InL X (c i)) {T : V → V}
    (hT : DT fun c : Fin 1 → V => T (c 0)) (hTo : ∀ α, IsOrd α → IsOrd (T α)) :
    ∃ Θ, IsLim Θ ∧ (∀ α, α ∈ Θ → T α ∈ Θ) ∧ (∀ i, c i ∈ Lv X Θ) ∧
      ∀ e : Fin n → V, (∀ i, e i ∈ Lv X Θ) → (RIn (Lv X Θ) φ e ↔ RC (InL X) φ e) := by
  obtain ⟨G, hG, hGo, h1⟩ := exists_reflecting_op_class (N := InL X) (by prove_def) φ
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) :=
    fun hf => hG.subst (t := fun _ => _) fun _ => hf
  have hT' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => T (f c) :=
    fun hf => hT.subst (t := fun _ => _) fun _ => hf
  let Q : V → V → Prop := fun α β => ∀ x, x ∈ Vs α → InL X x → x ∈ Lv X β
  have hQ : ∀ α, IsOrd (lst (Q α)) ∧ Q α (lst (Q α)) := fun α => by
    obtain ⟨β, hβ, h⟩ := InL.exists_bound (X := X) (Vs α)
    have := lst_spec (P := Q α) hβ h
    exact ⟨this.1, this.2.1⟩
  have hQd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => lst (Q (f c)) :=
    fun hf => by prove_def
  obtain ⟨α₀, hα₀, hcα⟩ := exists_Vs_bound c
  obtain ⟨Θ, hΘ, h2, h3, -⟩ := exists_closed_stage isReg_omega hα₀
    (G := fun α => (G α ∪ T α) ∪ (lst (Q α) ∪ succ (rk (Lv X α))))
      (by prove_def) fun α hα => ((hGo α hα).union (hTo α hα)).union ((hQ α).1.union (isOrd_rk _).succ)
  have ho : ∀ α, α ∈ Θ → IsOrd α := fun α hα => hΘ.1.mem hα
  have k0 : ∀ {f : V → V}, (∀ α, IsOrd α → IsOrd (f α)) →
      (∀ α, f α ⊆ (G α ∪ T α) ∪ (lst (Q α) ∪ succ (rk (Lv X α)))) → ∀ α, α ∈ Θ → f α ∈ Θ :=
    fun hf hs α hα => (hf α (ho α hα)).mem_of_subset_of_mem hΘ.1 (hs α) (h3 α hα)
  have k1 := k0 hGo fun α z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))
  have k2 := k0 hTo fun α z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))
  have k3 := k0 (fun α _ => (hQ α).1) fun α z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
  have k4 := k0 (f := fun α => succ (rk (Lv X α))) (fun α _ => (isOrd_rk _).succ)
    fun α z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))
  have key : Lv X Θ = sep (Vs Θ) (InL X) := SetModel.ext fun x => by
    rw [mem_sep]
    constructor
    · intro hx
      refine ⟨?_, Θ, hΘ.1, hx⟩
      rw [Lv_lim hΘ, mem_bigU] at hx
      obtain ⟨α, hα, hx⟩ := hx
      exact (mem_Vs hΘ.1).2 (hΘ.1.trans (rk_mem hx) (hΘ.1.trans (mem_succ.2 (.inr rfl)) (k4 α hα)))
    · rintro ⟨hx, hxL⟩
      have h4 := hΘ.2.2 _ ((mem_Vs hΘ.1).1 hx)
      have h5 := (hQ _).2 x (mem_Vs_succ_rk x) hxL
      rw [Lv_lim hΘ, mem_bigU]
      exact ⟨_, k3 _ h4, h5⟩
  refine ⟨Θ, hΘ, k2, fun i => ?_, ?_⟩
  · rw [key, mem_sep]; exact ⟨Vs_mono hα₀ hΘ.1 ((hα₀.subset_iff hΘ.1).2 (.inl h2)) _ (hcα i), hc i⟩
  · rw [key]; exact h1 Θ hΘ k1

open Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {B C r x α n v : V}

/-- **The type of the indiscernibles.** Let `B` be the sharp of `C`, and let `K` be the number of
the formula `φ`. For a real `r` and an increasing sequence `v` of ordinals of the length `n`, the
real that codes `n`, `K` and `r` is in `B` if and only if `φ` is true in `L(C, ℝ)` at `(C, ℝ)`, `r`
and the sequence of the indiscernibles with the indices `v(0), …, v(n - 1)`. -/
theorem IsSharp.mem_iff_rC_ind (h : IsSharp C B) {φ : L.BoundedFormula Empty 3} {K : ℕ}
    (hK : (hfe (num K) : V) = code φ) (hr : r ∈ Rl V) (hn : n ∈ (omega : V)) (hα : IsOrd α)
    (hv : IncS v n α) :
    mk n (mk (num K) r) ∈ B ↔
      RC (InL (opair C (Rl V))) φ ![opair C (Rl V), r, lam n fun k => jF C B (app v k)] := by
  obtain ⟨Θ, hΘ, hΘT, -, h1⟩ := InL.exists_stage_op (X := opair C (Rl V)) φ (k := 0) ![]
    (fun i => i.elim0) (T := fun ξ => succ α ∪ jF C B ξ) (by prove_def)
    fun ξ hξ => hα.succ.union (h.jF_spec hξ).1
  have hαΘ : α ∈ Θ := hΘ.1.trans (mem_union.2 (.inl (mem_succ.2 (.inr rfl)))) (hΘT _ (empty_mem_lim hΘ))
  have hjΘ : jF C B Θ = Θ := h.jF_eq_self hΘ fun ξ hξ =>
    (h.jF_spec (hΘ.1.mem hξ)).1.mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inr hz)) (hΘT ξ hξ)
  obtain ⟨α', hα', hΘα, -⟩ := exists_add_omega hΘ.1
  obtain ⟨i, hi⟩ := h.2 α' hα'
  have hiΘ : app i Θ = Θ := (IsSharp.jF_eq hi hΘα).symm.trans hjΘ
  have hv' : IncS v n α' := hv.subset fun z hz => hα'.1.trans (hΘ.1.trans hz hαΘ) hΘα
  have hu : IncS (snoc v Θ) (succ n) α' := hv'.snoc (isOrd_of_mem_omega hn).1 hΘα
    fun k hk => hΘ.1.trans (hv.app_mem hk) hαΘ
  have hl : n ∈ succ n := mem_succ.2 (.inr rfl)
  have hs : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  have h3 : rst (cmp i (snoc v Θ)) n = lam n fun k => jF C B (app v k) := by
    have hd : DT fun c : Fin 1 → V => jF C B (app v (c 0)) := by prove_def
    refine (IsFunc.rst hu.isFn_cmp hs).isFn.ext (isFn_lam _ hd) fun k hk => ?_
    rw [IsFn.app_rst hu.isFn_cmp hs hk, hu.app_cmp (hs k hk), app_snoc_of_mem hv'.1 hΘα hk, app_lam hk hd,
      IsSharp.jF_eq hi (hv'.app_mem hk)]
  have h4 : app (cmp i (snoc v Θ)) n = Θ := by
    rw [hu.app_cmp hl, app_snoc_last hv'.1 hΘα, hiΘ]
  have hsm := hi.toIsInd.seq_mem hn hu
  rw [h3, app_snoc_last hv'.1 hΘα, hiΘ] at hsm
  have hc : ∀ j, (![opair C (Rl V), r, lam n fun k => jF C B (app v k)] : Fin 3 → V) j ∈
      Lv (opair C (Rl V)) Θ := fun j => by
    fin_cases j
    · exact self_mem_Lv _ _
    · exact mem_Lv_of_mem_right hr rfl
    · exact hsm
  have hK' := num_mem_omega (V := V) K
  have h2 := hi.type _ (mk_mem hn (mk_mem hK' hr)) (snoc v Θ) (by rwa [tg_mk hn (mk_mem hK' hr)])
  rw [tg_mk hn (mk_mem hK' hr), odd_mk hn (mk_mem hK' hr), tg_mk hK' hr, odd_mk hK' hr] at h2
  rw [h2, Sharp.Tr, hK, h3, h4, ← h1 _ hc, ← sq_mem_Sat φ hc]
  rfl

/-- **Truth in `L(C, ℝ)` at a real.** The case of `IsSharp.mem_iff_rC_ind` without
indiscernibles. -/
theorem IsSharp.mem_iff_rC (h : IsSharp C B) {φ : L.BoundedFormula Empty 3} {K : ℕ}
    (hK : (hfe (num K) : V) = code φ) (hr : r ∈ Rl V) :
    mk ∅ (mk (num K) r) ∈ B ↔ RC (InL (opair C (Rl V))) φ ![opair C (Rl V), r, ∅] := by
  have h1 := h.mem_iff_rC_ind hK hr empty_mem_omega isOrd_empty (v := ∅)
    ⟨isFunc_empty _, fun b hb => (notMem_empty b hb).elim⟩
  rwa [show (lam ∅ fun k => jF C B (app ∅ k)) = ∅ from
    (isFn_lam _).ext (isFunc_empty ∅).isFn fun k hk => (notMem_empty k hk).elim] at h1

/-- Every element of `L(C, ℝ)` is the value of a term at a real and finitely many indiscernibles. -/
theorem IsSharp.exists_eq_fv (h : IsSharp C B) (hx : InL (opair C (Rl V)) x) :
    ∃ α v n t, IsOrd α ∧ n ∈ (omega : V) ∧ IncS v (succ n) α ∧ t ∈ Rl V ∧
      x = Fv (opair C (Rl V)) (lam (succ n) fun k => jF C B (app v k)) n t := by
  obtain ⟨δ, hδ, hA⟩ := hx
  obtain ⟨α, hα, hδα, -⟩ := exists_add_omega hδ
  obtain ⟨i, hi⟩ := h.2 α hα
  obtain ⟨n, hn, v, hv, t, ht, h1⟩ := hi.gen α (mem_succ.2 (.inr rfl)) hi.lim δ hδα x
    (Lv_mono (hi.subset_app hδα) _ hA)
  refine ⟨α, v, n, t, hα.1, hn, hv, ht, h1.trans ?_⟩
  rw [SetModel.cmp, hv.1.dom_eq]
  exact congrArg (fun w => Fv (opair C (Rl V)) w n t) (lam_congr fun k hk => (IsSharp.jF_eq hi (hv.app_mem hk)).symm)

/-- **The sharp is the type of a closed unbounded class of indiscernibles** (`text:sharp`). This is
the definition of `C^#` on p. 312. Let `B` be `C^#` in the sense of `IsSharp`. There is a definable,
strictly increasing and continuous function `J` on the ordinals, which lists a closed unbounded
class, such that `B` is the type of this class: for every formula `φ` with the number `K`, every
natural number `n`, every real `r` and every increasing sequence `v` of ordinals of the length `n`,
the real that codes `n`, `K` and `r` is in `B` if and only if `φ` is true in `L(C, ℝ)` at `(C, ℝ)`,
`r` and the sequence `J(v(0)), …, J(v(n - 1))`. The left side does not depend on `v`, so the
elements of the class are indiscernible. Every formula has a number `K`, which is the same in all
models (`Sharp.Nb.code`). One real `r` codes finitely many names for reals.

Departure from the paper: the pair `(C, ℝ)` is a parameter, so that the language has a name for `C`.
The paper names only the reals, but its proof of Claim 3 of Lemma 7.4 uses that the sets of reals in
`L(C, ℝ)` are reducible to `C^#` (`IsSharp.exists_pre`), and the terms for these sets contain `C`.

The converse, that the type of every such class is a sharp in the sense of `IsSharp`, is not stated
here. -/
theorem IsSharp.exists_class (h : IsSharp C B) : ∃ J : V → V, (DT fun c : Fin 1 → V => J (c 0)) ∧
    (∀ ξ, IsOrd ξ → IsOrd (J ξ)) ∧ (∀ ξ η, IsOrd ξ → η ∈ ξ → J η ∈ J ξ) ∧
    (∀ ξ, IsLim ξ → ∀ δ, δ ∈ J ξ → ∃ η, η ∈ ξ ∧ δ ∈ J η) ∧
    ∀ (φ : L.BoundedFormula Empty 3) (K : ℕ), (hfe (num K) : V) = code φ → ∀ n, n ∈ (omega : V) → ∀ r, r ∈ Rl V →
      ∀ α v, IsOrd α → IncS v n α → (mk n (mk (num K) r) ∈ B ↔
        RC (InL (opair C (Rl V))) φ ![opair C (Rl V), r, lam n fun k => J (app v k)]) :=
  ⟨jF C B, dt_jF, fun _ hξ => (h.jF_spec hξ).1, fun _ η hξ hη => (h.jF_spec hξ).2.2.1 η hη,
    fun _ hξ => (h.jF_spec hξ.1).2.2.2 hξ, fun _ _ hK _ hn _ hr _ _ hα hv => h.mem_iff_rC_ind hK hr hn hα hv⟩

end DerivedModel
