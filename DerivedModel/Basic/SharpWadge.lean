module

public import DerivedModel.Basic.SharpGam

/-!
# Sharps and the Wadge order

Let `B` be the sharp of the set `C` of reals.

* `Sharp.IsGam.exists_pre`: every set of reals in `L(C, ℝ)` is a continuous preimage of `B`.
* `Sharp.IsGam.inL_section`: the type of the sequences of `n` indiscernibles is in `L(C, ℝ)`.
* `Sharp.IsGam.not_inL`: the sharp is not in `L(C, ℝ)`.
* `Sharp.IsGam.exists_pre_of_not_inL`: under `AD` and dependent choice for the reals, the sharp is a
  continuous preimage of every set of reals that is not in `L(C, ℝ)`. The reductions of the types of the
  sequences of `n` indiscernibles are chosen by countable choice for the reals.

The first three statements are standard for the sharp of a real: A. Kanamori, *The Higher Infinite*,
Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {C D S s A B α β i g v w n m r t a b d x y z X W F : V}

/-- **Separation in `L(X)`** for a `Δ₁` relation with parameters in `L(X)`. -/
theorem inL_sep {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hP : D1 P) (ha : InL X a)
    {c : Fin k → V} (hc : ∀ j, InL X (c j)) :
    ∃ b, InL X b ∧ ∀ z, z ∈ b ↔ z ∈ a ∧ P ⟨V⟩ (Fin.snoc c z) := by
  let e := InL.emb X
  let c' : Fin k → classSub (InL X) := fun j => ⟨c j, hc j⟩
  have hd : DP fun d : Fin 1 → classSub (InL X) => P ⟨classSub (InL X)⟩ (Fin.snoc (α := fun _ => _) c' (d 0)) := by
    refine ((hP.pos.up.dp ⟨classSub (InL X)⟩).subst (t := Fin.snoc (α := fun _ => (Fin 1 → _) → _)
      (fun j _ => c' j) fun d => d 0) ?_).congr fun d => ?_
    · exact Fin.lastCases (by simpa using DT.var 0) fun j => by simpa using DT.const (c' j)
    · refine iff_of_eq (congrArg _ (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  obtain ⟨b, hb⟩ := InL.exists_sep (P := fun z => P ⟨classSub (InL X)⟩ (Fin.snoc (α := fun _ => _) c' z)) hd ⟨a, ha⟩
  have h1 : ∀ z : classSub (InL X), P ⟨V⟩ (Fin.snoc (α := fun _ => V) c z) ↔
      P ⟨classSub (InL X)⟩ (Fin.snoc (α := fun _ => _) c' z) := fun z => by
    rw [← hP.endEmb_iff e]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [e, c']
  refine ⟨b, b.property, fun z => ⟨fun hz => ?_, fun ⟨hz, h2⟩ => ?_⟩⟩
  · have h2 := (hb ⟨z, b.property.mem hz⟩).1 (SetModel.coe_mem_coe.1 hz)
    exact ⟨SetModel.coe_mem_coe.2 h2.1, (h1 _).2 h2.2⟩
  · exact SetModel.coe_mem_coe.2 ((hb ⟨z, ha.mem hz⟩).2 ⟨SetModel.coe_mem_coe.1 hz, (h1 _).1 h2⟩)

theorem exists_incS (hα : IsLim α) (hn : n ∈ (omega : V)) : ∃ v, IncS v n α := by
  refine ⟨lam n fun k => k, (isFn_lam _).isFunc fun k hk => ?_, fun b hb a ha => ?_⟩
  · rw [app_lam hk]; exact omega_subset_of_isLim hα _ (isOrd_omega.trans hk hn)
  · rw [app_lam hb, app_lam ((isOrd_of_mem_omega hn).trans ha hb)]; exact ha

/-- Separation in `L(X)` for a relation that has the same meaning in `L(X)` and in the universe. -/
theorem inL_sep_of_iff {P : V → Prop} {P' : classSub (InL X) → Prop}
    (hP : DP fun c : Fin 1 → classSub (InL X) => P' (c 0)) (h : ∀ z : classSub (InL X), P z ↔ P' z)
    (ha : InL X a) : ∃ b, InL X b ∧ ∀ z, z ∈ b ↔ z ∈ a ∧ P z := by
  obtain ⟨b, hb⟩ := InL.exists_sep hP ⟨a, ha⟩
  refine ⟨b, b.property, fun z => ⟨fun hz => ?_, fun ⟨hz, h2⟩ => ?_⟩⟩
  · have h2 := (hb ⟨z, b.property.mem hz⟩).1 (SetModel.coe_mem_coe.1 hz)
    exact ⟨SetModel.coe_mem_coe.2 h2.1, (h _).2 h2.2⟩
  · exact SetModel.coe_mem_coe.2 ((hb ⟨z, ha.mem hz⟩).2 ⟨SetModel.coe_mem_coe.1 hz, (h _).1 h2⟩)

/-- Only the first digit and the odd half of a real decide whether it is in the type. -/
theorem IsInd.mem_iff_mk (h : IsInd C (Rl V) B α i) (hy : y ∈ Rl V) :
    y ∈ B ↔ SetModel.mk (tg y) (odd y) ∈ B := by
  have h1 := SetModel.tg_mem hy
  have h2 := odd_mem hy
  obtain ⟨v, hv⟩ := exists_incS h.lim (succ_mem_omega h1)
  have h3 := h.type _ (SetModel.mk_mem h1 h2) v (by rwa [tg_mk h1 h2])
  rw [tg_mk h1 h2, odd_mk h1 h2] at h3
  rw [h.type y hy v hv, h3]

/-- An increasing sequence of ordinals is at least the identity. -/
theorem IsInd.subset_app {c s ξ : V} (h : IsInd c s B α i) (hξ : ξ ∈ α) : ξ ⊆ app i ξ := by
  refine mem_induction (P := fun ξ => ξ ∈ α → ξ ⊆ app i ξ) (by prove_def) (fun ξ ih hξ η hη => ?_) ξ hξ
  have hηα := h.lim.1.trans hη hξ
  have h1 := ih η hη hηα
  exact (h.lim.1.mem hηα).mem_of_subset_of_mem (h.isOrd _ hξ) h1 (h.mono _ hξ _ hη)

/-- The type of the sequences of `n` indiscernibles is in `L(C, ℝ)`. -/
theorem IsInd.inL_section (h : IsInd C (Rl V) B α i) (hn : n ∈ (omega : V)) :
    InL (opair C (Rl V)) (sep (Rl V) fun z => SetModel.mk n z ∈ B) := by
  obtain ⟨v, hv⟩ := exists_incS h.lim (succ_mem_omega hn)
  have hsn := succ_mem_omega hn
  have hq : InL (opair C (Rl V)) (cmp i v) := by
    obtain ⟨l, hl, hb⟩ := hv.exists_bound hsn h.lim
    have hu := hv.snoc (isOrd_of_mem_omega hsn).1 hl hb
    have h1 := h.seq_mem hsn hu
    have hs : succ n ⊆ succ (succ n) := fun z hz => mem_succ.2 (.inl hz)
    rw [show rst (cmp i (snoc v l)) (succ n) = cmp i v from
      (IsFunc.rst hu.isFn_cmp hs).isFn.ext hv.isFn_cmp fun k hk => by
        rw [app_rst_of hu.isFn_cmp hs hk, hu.app_cmp (hs k hk), hv.app_cmp hk,
          app_snoc_of_mem hv.1 hl hk] ] at h1
    exact ⟨_, h.isOrd _ (hu.app_mem (mem_succ.2 (.inr rfl))), h1⟩
  obtain ⟨b, hb, h1⟩ := inL_sep (X := opair C (Rl V)) (a := Rl V) (c := ![opair C (Rl V), cmp i v, n])
    (P := fun A c => Tr (c 0) (c 1) (c 2) (tg (c 3)) (odd (c 3)))
    (D1.tr (.var _) (.var _) (.var _) (S1T.tg (.var _)) (.odd (.var _))) (inL_right _ _) (fun j => by
      fin_cases j
      exacts [inL_self _, hq, InL.ord _ (isOrd_of_mem_omega hn)])
  rwa [show (sep (Rl V) fun z => SetModel.mk n z ∈ B) = b from SetModel.ext fun z => ?_]
  rw [mem_sep, h1]
  refine and_congr_right fun hz => ?_
  have h2 := h.type _ (SetModel.mk_mem hn hz) v (by rwa [tg_mk hn hz])
  rw [tg_mk hn hz, odd_mk hn hz] at h2
  exact h2

/-- **Every set of reals in `L(C, ℝ)` is a continuous preimage of the sharp.** -/
theorem IsGam.exists_pre {ξ : V} (h : IsGam C (Rl V) B α i) (hA : A ⊆ Rl V) (hξ : ξ ∈ α)
    (hi : A ∈ Lv (opair C (Rl V)) (app i ξ)) : ∃ f, IsCts f ∧ A = pre (Rl V) f B := by
  obtain ⟨n, hn, v, hv, t, ht, h1⟩ := h.gen α (mem_succ.2 (.inr rfl)) h.lim ξ hξ A hi
  obtain ⟨K, hK⟩ := exists_typ.{u} (P := fun A c => evn (c 1) ∈ Fv (c 0) (c 2) (sUnion (dom (c 2))) (odd (c 1)))
    (.mem (.evn (.var _)) (S1T.fv (.var _) (.var _) (by prove_s1) (.odd (.var _))))
  have hsn := succ_mem_omega hn
  have hKω := num_mem_omega (V := V) K
  obtain ⟨l, hl, hb⟩ := hv.exists_bound hsn h.lim
  have hu := hv.snoc (isOrd_of_mem_omega hsn).1 hl hb
  have h2 : ∀ x, x ∈ Rl V → (SetModel.mk (succ n) (SetModel.mk (num K) (jn x t)) ∈ B ↔ x ∈ A) := fun x hx => by
    rw [hK ⟨V⟩ h.toIsInd.isLoc hsn hu (jn_mem hx ht)]
    change evn (jn x t) ∈ Fv (opair C (Rl V)) (rst (cmp i (snoc v l)) (succ n))
      (sUnion (dom (rst (cmp i (snoc v l)) (succ n)))) (odd (jn x t)) ↔ _
    have hs : succ n ⊆ succ (succ n) := fun z hz => mem_succ.2 (.inl hz)
    have h3 : rst (cmp i (snoc v l)) (succ n) = cmp i v :=
      (IsFunc.rst hu.isFn_cmp hs).isFn.ext hv.isFn_cmp fun k hk => by
        rw [app_rst_of hu.isFn_cmp hs hk, hu.app_cmp (hs k hk), hv.app_cmp hk, app_snoc_of_mem hv.1 hl hk]
    rw [h3, hv.isFn_cmp.dom_eq, sUnion_succ_of_isTrans (isOrd_of_mem_omega hn).1, evn_jn hx ht, odd_jn hx ht,
      ← h1]
  refine ⟨_, (isCts_mk hsn).comp ((isCts_mk hKω).comp (isCts_jn_left ht)), SetModel.ext fun x => ?_⟩
  rw [mem_pre]
  refine ⟨fun hx => ⟨hA x hx, ?_⟩, fun ⟨hx, h3⟩ => ?_⟩
  · have hx' := hA x hx
    rw [app_lam hx', app_lam hx', app_lam hx', app_lam (SetModel.jn_mem hx' ht),
      app_lam (SetModel.mk_mem hKω (SetModel.jn_mem hx' ht))]
    exact (h2 x hx').2 hx
  · rw [app_lam hx, app_lam hx, app_lam hx, app_lam (SetModel.jn_mem hx ht),
      app_lam (SetModel.mk_mem hKω (SetModel.jn_mem hx ht))] at h3
    exact (h2 x hx).1 h3

end Sharp

open Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {C D A B f n : V}

/-- Every set of reals in `L(C, ℝ)` is in one of the levels given by a sequence of indiscernibles. -/
theorem IsSharp.exists_level (h : IsSharp C B) (hi : InL (opair C (Rl V)) A) :
    ∃ α i ξ, IsGam C (Rl V) B α i ∧ ξ ∈ α ∧ A ∈ Lv (opair C (Rl V)) (app i ξ) := by
  obtain ⟨δ, hδ, hA⟩ := hi
  obtain ⟨α, hα, hδα, -⟩ := exists_add_omega hδ
  obtain ⟨i, hi⟩ := h.2 α hα
  exact ⟨α, i, δ, hi, hδα, Lv_mono (hi.subset_app hδα) _ hA⟩

/-- **The sharp is a complete set for `L(C, ℝ)`.** Every set of reals in `L(C, ℝ)` is a continuous
preimage of the sharp. -/
theorem IsSharp.exists_pre (h : IsSharp C B) (hA : A ⊆ Rl V) (hi : InL (opair C (Rl V)) A) :
    ∃ f, IsCts f ∧ A = pre (Rl V) f B := by
  obtain ⟨α, i, ξ, h1, hξ, h2⟩ := h.exists_level hi
  exact h1.exists_pre hA hξ h2

/-- The type of the sequences of `n` indiscernibles is in `L(C, ℝ)`. -/
theorem IsSharp.inL_section (h : IsSharp C B) (hn : n ∈ (omega : V)) :
    InL (opair C (Rl V)) (sep (Rl V) fun z => SetModel.mk n z ∈ B) := by
  obtain ⟨i, hi⟩ := h.2 _ isLim_omega
  exact hi.inL_section hn

/-- The continuous preimages of a set in `L(C, ℝ)` are in `L(C, ℝ)`. -/
theorem inL_pre (hi : InL (opair C (Rl V)) A) (hf : IsCts f) :
    InL (opair C (Rl V)) (pre (Rl V) f A) := by
  obtain ⟨c, hc, h⟩ := exists_code_cts hf
  let c' : classSub (InL (opair C (Rl V))) := ⟨c, (inL_right _ _).mem hc⟩
  let A' : classSub (InL (opair C (Rl V))) := ⟨A, hi⟩
  obtain ⟨b, hb, h1⟩ := inL_sep_of_iff (X := opair C (Rl V)) (P := fun z => cf c z ∈ A)
    (P' := fun z => cf c' z ∈ A') (by prove_def) (fun z => by
      rw [← (InL.emb (opair C (Rl V))).mem_iff, EndEmb.map_cf]; exact Iff.rfl) (inL_right C (Rl V))
  rwa [show pre (Rl V) f A = b from SetModel.ext fun x => ?_]
  rw [mem_pre, h1]
  refine and_congr_right fun hx => ?_
  rw [h x hx]

/-- **The sharp is not in `L(C, ℝ)`.** -/
theorem IsSharp.not_inL (h : IsSharp C B) : ¬ InL (opair C (Rl V)) B := by
  intro hi
  let B' : classSub (InL (opair C (Rl V))) := ⟨B, hi⟩
  obtain ⟨b, hb, h1⟩ := inL_sep_of_iff (X := opair C (Rl V)) (P := fun z => cf z z ∉ B)
    (P' := fun z => cf z z ∉ B') (by prove_def) (fun z => by
      rw [← (InL.emb (opair C (Rl V))).mem_iff, EndEmb.map_cf]; exact Iff.rfl) (inL_right C (Rl V))
  obtain ⟨f, hf, h2⟩ := h.exists_pre (fun x hx => ((h1 x).1 hx).1) hb
  obtain ⟨c, hc, h3⟩ := exists_code_cts hf
  have h4 : c ∈ b ↔ cf c c ∉ B := by
    rw [h1, and_iff_right hc]
  have h5 : c ∈ b ↔ cf c c ∈ B := by
    rw [h2, mem_pre, and_iff_right hc, h3 c hc]
  exact (iff_not_self (h5.symm.trans h4)).elim

/-- **The sharp is below every set of reals outside `L(C, ℝ)`.** Under `AD` and dependent choice for the
reals the sharp is a continuous preimage of every set of reals that is not in `L(C, ℝ)`. -/
theorem IsSharp.exists_pre_of_not_inL (hAD : AD V) (hdc : DCon (Rl V)) (h : IsSharp C B) (hD : D ⊆ Rl V)
    (hi : ¬ InL (opair C (Rl V)) D) : ∃ f, IsCts f ∧ B = pre (Rl V) f D := by
  -- the reductions of the types of the finite sequences
  have h1 : ∀ n, n ∈ (omega : V) → ∃ c, c ∈ Rl V ∧ IsCts (lam (Rl V) (cf c)) ∧
      ∀ z, z ∈ Rl V → (SetModel.mk n z ∈ B ↔ cf c z ∈ D) := fun n hn => by
    have h2 := h.inL_section hn
    rcases hAD.wadge (A := sep (Rl V) fun z => SetModel.mk n z ∈ B) (fun z hz => ((mem_sep).1 hz).1) hD with
      ⟨f, hf, h3⟩ | ⟨f, hf, h3⟩
    · obtain ⟨c, hc, h4⟩ := exists_code_cts hf
      refine ⟨c, hc, ?_, fun z hz => ?_⟩
      · rwa [show lam (Rl V) (cf c) = f from (isFn_lam _).ext hf.1.isFn fun x hx => by
          rw [app_lam hx, h4 x hx] ]
      · have h5 : z ∈ sep (Rl V) (fun z => SetModel.mk n z ∈ B) ↔ z ∈ pre (Rl V) f D := by rw [h3]
        rw [mem_sep, mem_pre, and_iff_right hz, and_iff_right hz] at h5
        rw [h5, h4 z hz]
    · refine (hi (h3 ▸ inL_pre ?_ hf)).elim
      obtain ⟨b, hb, h4⟩ := inL_sep (X := opair C (Rl V)) (a := Rl V) (c := ![_])
        (P := fun A c => ¬ c 1 ∈ c 0) (.not (.mem (.var _) (.var _))) (inL_right _ _)
        (fun j => by fin_cases j; exact h2)
      rwa [show Rl V \ _ = b from SetModel.ext fun z => by rw [mem_sdiff, h4]; exact Iff.rfl]
  obtain ⟨f, hf, h2⟩ := hdc.ccRl.exists_seq h1
  obtain ⟨i, hi⟩ := h.2 _ isLim_omega
  have hfm : ∀ {y}, y ∈ Rl V → app f (tg y) ∈ Rl V := fun hy => hf.app_mem (SetModel.tg_mem hy)
  have hc : IsCts (lam (Rl V) fun y => cf (app f (tg y)) (odd y)) := by
    refine isCts_of_digits (fun y hy => cf_mem (hfm hy) (odd_mem hy)) fun y hy k hk => ?_
    obtain ⟨n, hn, h3⟩ := ((h2 _ (SetModel.tg_mem hy)).1.comp isCts_odd).exists_digits hy hk
    refine ⟨succ n, succ_mem_omega hn, fun x hx hxy => ?_⟩
    have h4 : tg x = tg y := app_eq_of_rst hy hx empty_mem_omega
      (rst_eq_of_subset (fun z hz => by
        rcases mem_succ.1 hz with hz | rfl
        · exact (notMem_empty _ hz).elim
        · exact empty_mem_succ hn) hxy)
    have h5 := h3 x hx (rst_eq_of_subset (fun z hz => mem_succ.2 (.inl hz)) hxy)
    rw [app_lam hx, app_lam hy, app_lam hx, app_lam hy, app_lam (odd_mem hx), app_lam (odd_mem hy)] at h5
    rwa [h4]
  refine ⟨_, hc, SetModel.ext fun y => ?_⟩
  rw [mem_pre]
  refine ⟨fun hy => ⟨h.1 y hy, ?_⟩, fun ⟨hy, h3⟩ => ?_⟩
  · have hyR := h.1 y hy
    rw [app_lam hyR]
    exact ((h2 _ (SetModel.tg_mem hyR)).2 _ (odd_mem hyR)).1 ((hi.mem_iff_mk hyR).1 hy)
  · rw [app_lam hy] at h3
    exact (hi.mem_iff_mk hy).2 (((h2 _ (SetModel.tg_mem hy)).2 _ (odd_mem hy)).2 h3)

end DerivedModel
