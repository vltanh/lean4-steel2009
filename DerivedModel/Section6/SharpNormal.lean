module

public import DerivedModel.Basic.SharpGam
public import DerivedModel.Section6.SharpDefs
public import DerivedModel.Section6.SharpLevels

/-!
# The sharp of the reals from a normal measure

Let `U` be a normal ultrafilter on `κ`. The formulas that are true in `L_κ(ℝ)` at almost all finite
sets of ordinals below `κ` form the sharp of `ℝ`.

* `shp κ B`: the set of the reals that code a formula, a real and a natural number `n` such that the
  formula is true in `L_κ(ℝ)` at the real and at `n` indiscernibles, for the base `B` of a normal
  ultrafilter on `κ`.
* `IsNrm.exists_isLoc_of_isUp`: the increasing sequences of the elements of a set in `U` are
  sequences of indiscernibles, whose type is the set `shp κ U`. The values are elementary levels.
* `IsNrm.isRem`: these sequences are remarkable.
* `IsNrm.wf_er`: the relation between the terms at indices below a limit ordinal is well-founded.
* `NrmBase.isSharp_shp`: the set `shp κ B` is the sharp of `ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The real `y = mk n (mk k r)` is in `shp κ B` if and only if the formula with the number `k` is
true in `L_κ(ℝ)` at `r` and the sets of `n` elements of some `C ∈ B`. -/
noncomputable def shp (κ B : V) : V :=
  sep (Rl V) fun y => NrmTr κ B (Rl V) (tg y) (hfe (tg (odd y))) (odd (odd y))

theorem mem_shp {κ B y : V} : y ∈ shp κ B ↔
    y ∈ Rl V ∧ NrmTr κ B (Rl V) (tg y) (hfe (tg (odd y))) (odd (odd y)) := by
  unfold shp; exact mem_sep

end Defs

/-! ### Enumerations of finite sets of ordinals -/

section Enum

variable {V : Type u} [L.Structure V] [IsZF V] {n u κ C : V}

/-- The increasing enumeration of the set of the first `n` values of an increasing sequence. -/
theorem osz_enm_repl (hn : n ∈ (omega : V))
    (hu : ∀ b, b ∈ n → ∀ a, a ∈ b → app u a ∈ app u b) (hf : IsFn (rst u n) n)
    (hr : ∀ k, k ∈ n → app (rst u n) k = app u k) :
    osz (repl n (app u)) = n ∧ enm (repl n (app u)) = rst u n := by
  have hnO := isOrd_of_mem_omega hn
  have hm : ∀ z, z ∈ repl n (app u) ↔ ∃ k, k ∈ n ∧ z = app u k := fun z => mem_repl
  have hlt : ∀ a b, a ∈ n → b ∈ n → app u a ∈ app u b → a ∈ b := fun a b ha hb h1 => by
    rcases (hnO.mem ha).trichotomy (hnO.mem hb) with h2 | rfl | h2
    · exact h2
    · exact (mem_irrefl _ h1).elim
    · exact (mem_asymm h1 (hu a ha b h2)).elim
  have hcol : ∀ k, IsOrd k → k ∈ n → col (repl n (app u)) (app u k) = k := fun k hk =>
    hk.induction (P := fun k => k ∈ n → col (repl n (app u)) (app u k) = k) (fun k _ ih hkn =>
      SetModel.ext fun z => by
        rw [mem_col]
        constructor
        · rintro ⟨y, hy, hyr, rfl⟩
          obtain ⟨j, hj, rfl⟩ := (hm y).1 hyr
          have h1 := hlt j k hj hkn hy
          rw [ih j h1 hj]; exact h1
        · intro hz
          have h1 := hnO.trans hz hkn
          exact ⟨_, hu k hkn z hz, (hm _).2 ⟨z, h1, rfl⟩, (ih z hz h1).symm⟩)
  have hcol' : ∀ k, k ∈ n → col (repl n (app u)) (app u k) = k := fun k hk => hcol k (hnO.mem hk) hk
  constructor
  · refine SetModel.ext fun z => ?_
    rw [osz, mem_col]
    constructor
    · rintro ⟨y, hy, -, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (hm y).1 hy
      rw [hcol' j hj]; exact hj
    · exact fun hz => ⟨_, (hm _).2 ⟨z, hz, rfl⟩, (hm _).2 ⟨z, hz, rfl⟩, (hcol' z hz).symm⟩
  · refine SetModel.ext fun p => ?_
    rw [show rst u n = lam n (app u) from hf.ext (isFn_lam _) fun k hk => by
      rw [app_lam hk]; exact hr k hk, enm, mem_repl, mem_lam]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (hm y).1 hy
      exact ⟨j, hj, by rw [hcol' j hj]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, (hm _).2 ⟨j, hj, rfl⟩, by rw [hcol' j hj]⟩

end Enum

section Homog

variable {V : Type u} [L.Structure V] [IsZFC V] {κ U B : V}

theorem IsNrm.Rl_mem_Vs (h : IsNrm κ U) : Rl V ∈ Vs κ := by
  have hκ := h.inacc.isLim
  have hω := ord_mem_Vs hκ h.inacc.2.1
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 (power_mem_Vs hκ (prod_mem_Vs hκ hω hω))
  exact mem_Vs'.2 ⟨ξ, hξ, fun x hx => h1 x (mem_power.2 (mem_Rl.1 hx).1)⟩

/-- A set in `U` of indiscernibles for `L_κ(ℝ)` with the type `shp κ U`, whose elements give
elementary levels that are models of ZF. -/
theorem IsNrm.exists_homog_shp (h : IsNrm κ U) : ∃ C, C ∈ U ∧ C ⊆ κ ∧
    (∀ δ, δ ∈ C → IsLim δ ∧ IsZFs (Lv (opair ∅ (Rl V)) δ) ∧ ∀ c, c ∈ Vs (omega : V) →
      ∀ s, s ∈ FinSeq (Lv (opair ∅ (Rl V)) δ) →
        (s ∈ Sat (Lv (opair ∅ (Rl V)) δ) c ↔ s ∈ Sat (Lv (opair ∅ (Rl V)) κ) c)) ∧
    ∀ y, y ∈ Rl V → ∀ s, s ∈ fins C → osz s = tg y →
      (y ∈ shp κ U ↔ SatL κ (Rl V) (hfe (tg (odd y))) (odd (odd y)) s) := by
  have hκ := h.inacc.isLim
  have hR := h.Rl_mem_Vs
  have hX : opair ∅ (Rl V) ∈ Vs κ := opair_mem_Vs hκ (ord_mem_Vs hκ (empty_mem_lim hκ)) hR
  let F : V → V := fun s => sep (Rl V) fun y => SatL κ (Rl V) (hfe (tg (odd y))) (odd (odd y)) s
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun n C => C ∈ U ∧ C ⊆ κ ∧ ∃ a, a ∈ power (Rl V) ∧
    ∀ s, s ∈ fins C → osz s = n → F s = a) omega fun n hn =>
      h.exists_const_fins hn (power_mem_Vs hκ hR) (F := F)
        (fun s _ _ => mem_power.2 fun z hz => ((mem_sep).1 hz).1) hF
  have h1 := h.iInter_mem (I := omega) (F := G) (ord_mem_Vs hκ h.inacc.2.1) fun n hn => (hG n hn).1
  have h2 := h.inter_mem h.isLim_mem (h.inter_mem h1 (h.elem_levels_mem hX))
  refine ⟨_, h2, fun z hz => ((mem_sep).1 (mem_inter.1 hz).1).1, fun δ hδ => ?_, fun y hy s hs hsy => ?_⟩
  · obtain ⟨h3, h4⟩ := mem_inter.1 hδ
    exact ⟨((mem_sep).1 h3).2.1, ((mem_sep).1 (mem_inter.1 h4).2).2⟩
  · have hn : tg y ∈ (omega : V) := tg_mem hy
    obtain ⟨-, -, a, -, h3⟩ := hG _ hn
    have hC : ∀ z, z ∈ sep κ (fun δ => IsLim δ ∧ omega ∈ δ) ∩ (sep κ (fun α => ∀ i, i ∈ (omega : V) →
        α ∈ app G i) ∩ sep κ (fun δ => IsZFs (Lv (opair ∅ (Rl V)) δ) ∧ ∀ c, c ∈ Vs (omega : V) →
      ∀ s, s ∈ FinSeq (Lv (opair ∅ (Rl V)) δ) →
        (s ∈ Sat (Lv (opair ∅ (Rl V)) δ) c ↔ s ∈ Sat (Lv (opair ∅ (Rl V)) κ) c))) → z ∈ app G (tg y) :=
      fun z hz => ((mem_sep).1 (mem_inter.1 (mem_inter.1 hz).2).1).2 _ hn
    have h4 : ∀ s', s' ∈ fins (app G (tg y)) → osz s' = tg y →
        (SatL κ (Rl V) (hfe (tg (odd y))) (odd (odd y)) s' ↔ y ∈ a) := fun s' hs' hn' => by
      rw [← h3 s' hs' hn', mem_sep, and_iff_right hy]
    rw [h4 s (fins_mono hC s hs) hsy, mem_shp, and_iff_right hy]
    constructor
    · rintro ⟨C', hC', -, h5⟩
      obtain ⟨s', hs', hn'⟩ := h.exists_fins (h.inter_mem hC' h2) hn
      exact (h4 s' (fins_mono (fun z hz => hC z (mem_inter.1 hz).2) s' hs') hn').1
        (h5 s' (fins_mono (fun z hz => (mem_inter.1 hz).1) s' hs') hn')
    · exact fun h5 => ⟨_, h2, fun z hz => ((mem_sep).1 (mem_inter.1 hz).1).1, fun s' hs' hn' =>
        (h4 s' (fins_mono hC s' hs') hn').2 h5⟩

/-- There is a set in `U` such that all increasing sequences of its elements of the length `κ` are
sequences of indiscernibles for `L_κ(ℝ)` with the type `shp κ U`. -/
theorem IsNrm.exists_isLoc_of_isUp (h : IsNrm κ U) : ∃ C, C ∈ U ∧ C ⊆ κ ∧
    ∀ i, IsUp κ C i → Sharp.IsLoc ∅ (Rl V) (shp κ U) κ i := by
  obtain ⟨C, hC, hCκ, h1, h2⟩ := h.exists_homog_shp
  refine ⟨C, hC, hCκ, fun i ⟨hi, him⟩ => ?_⟩
  have hκ := h.inacc.isLim
  have hiO : ∀ ξ, ξ ∈ κ → IsOrd (app i ξ) := fun ξ hξ => hκ.1.mem (hCκ _ (hi.app_mem hξ))
  have hsat : ∀ {ξ η}, ξ ∈ κ → η ∈ κ → ξ ∈ η → app i ξ ∈ app i η := fun hξ hη h => him _ _ hξ hη h
  refine Sharp.IsInd.isLoc ⟨hκ, hi.isFn, hiO, fun η hη ξ hξ => hsat (hκ.1.trans hξ hη) hη hξ,
    fun ξ hξ => (h1 _ (hi.app_mem hξ)).2.1, fun η hη ξ hξ k hk q hq => ?_, fun y hy v hv => ?_⟩
  · have hξκ := hκ.1.trans hξ hη
    rw [(h1 _ (hi.app_mem hξκ)).2.2 k hk q hq, (h1 _ (hi.app_mem hη)).2.2 k hk q
      (FinSeq_mono (Lv_mono ((hiO η hη).1 _ (hsat hξκ hη hξ))) q hq)]
  · have hn : tg y ∈ (omega : V) := tg_mem hy
    have hnO := isOrd_of_mem_omega (succ_mem_omega hn)
    have hl : tg y ∈ succ (tg y) := mem_succ.2 (.inr rfl)
    have hsub : tg y ⊆ succ (tg y) := fun z hz => mem_succ.2 (.inl hz)
    have hu : ∀ b, b ∈ succ (tg y) → ∀ a, a ∈ b → app (cmp i v) a ∈ app (cmp i v) b := fun b hb a ha => by
      rw [hv.app_cmp hb, hv.app_cmp (hnO.1 b hb a ha)]
      exact hsat (hv.app_mem (hnO.1 b hb a ha)) (hv.app_mem hb) (hv.mono ha hb)
    obtain ⟨h3, h4⟩ := osz_enm_repl hn (fun b hb => hu b (hsub b hb)) (hv.isFn_cmp.rst hsub)
      fun k hk => IsFunc.app_rst hv.isFn_cmp hsub hk
    set s := repl (tg y) (app (cmp i v)) with hs
    have hms : ∀ z, z ∈ s ↔ ∃ k, k ∈ tg y ∧ z = app (cmp i v) k := fun z => mem_repl
    have hsC : s ∈ fins C := repl_mem_fins (X := tg y) (self_mem_fins hn) fun k hk => by
      rw [hv.app_cmp (hsub k hk)]; exact hi.app_mem (hv.app_mem (hsub k hk))
    have hδ := hi.app_mem (hv.app_mem hl)
    have hsδ : s ∈ fins (app i (app v (tg y))) := mem_fins_of_subset hsC fun z hz => by
      obtain ⟨k, hk, rfl⟩ := (hms z).1 hz
      rw [← hv.app_cmp hl]; exact hu _ hl k hk
    have h5 := asg_mem_FinSeq (h1 _ hδ).1 (odd_mem (odd_mem hy)) hsδ
    rw [h2 y hy s hsC h3, SatL, ← (h1 _ hδ).2.2 _ (hfe_mem (tg_mem (odd_mem hy))) _ h5, Sharp.Tr,
      hv.app_cmp hl, asg, h4]

omit [IsZFC V] in
theorem empty_inter_eq [IsZF V] (s : V) : ∅ ∩ s = ∅ :=
  eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).1

theorem isCl_Rl {D : V} : Sharp.IsCl (Rl V) D :=
  ⟨Subset.refl _, fun _ hn => cstR_mem hn, fun _ _ => jn_mem, fun _ _ _ _ _ _ h => h⟩

/-- An increasing function on an ordinal is above the identity. -/
theorem subset_app_of_isUp {C j ξ : V} (hκ : IsOrd κ) (hj : Sharp.IncS j κ C) (hC : ∀ α, α ∈ C → IsOrd α)
    (hξ : ξ ∈ κ) : ξ ⊆ app j ξ := by
  refine ((hC _ (hj.app_mem hξ)).mem_or_subset (hκ.mem hξ)).resolve_left fun h1 => ?_
  obtain ⟨η, -, ⟨h2, h3⟩, h4⟩ := (hκ.mem hξ).exists_least (P := fun η => η ∈ κ ∧ app j η ∈ η) ⟨hξ, h1⟩
  exact h4 _ h3 ⟨hκ.trans h3 h2, hj.mono h3 h2⟩

/-- The environment that moves the indices in the finite set `D` by an increasing operation `G`. -/
theorem isEnv_lam {i α D : V} (hi : Sharp.IsLoc ∅ (Rl V) B κ i) (hD : D ∈ fins α) {G : V → V}
    (hG : DT fun c : Fin 1 → V => G (c 0)) (hGκ : ∀ d, d ∈ D → G d ∈ κ)
    (hGm : ∀ d, d ∈ D → ∀ d', d' ∈ D → d' ∈ d → G d' ∈ G d) :
    Sharp.IsEnv ∅ B α κ (Rl V) i (lam D G) := by
  have hdom : dom (lam D G) = D := (isFn_lam _ hG).dom_eq
  have hfun : IsFunc (lam D G) (dom (lam D G)) κ := by
    rw [hdom]
    exact (isFn_lam _ hG).isFunc fun d hd => (app_lam hd hG).symm ▸ hGκ d hd
  refine ⟨by rwa [empty_inter_eq], by rwa [hdom], hfun, fun η hη ξ hξ h => ?_⟩
  rw [hdom] at hη hξ
  rw [app_lam hη hG, app_lam hξ hG]
  exact hGm η hη ξ hξ h

/-- The value of a term in the environment that moves the indices by `G`. -/
theorem ev_lam {i α D X t u n : V} {G : V → V} (hG : DT fun c : Fin 1 → V => G (c 0))
    (hn : n ∈ (omega : V)) (hu : Sharp.IncS u (succ n) α) (hD : ∀ k, k ∈ succ n → app u k ∈ D) :
    Sharp.ev X i (lam D G) (opair t u) = Sharp.Fv X (lam (succ n) fun k => app i (G (app u k))) n t := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  rw [Sharp.ev_opair hn hu]
  refine congrArg (fun w => Sharp.Fv X w n t) ?_
  have h1 : dom (SetModel.cmp (lam D G) u) = succ n := hu.isFn_cmp.dom_eq
  rw [SetModel.cmp, h1]
  exact lam_congr fun k hk => by rw [hu.app_cmp hk, app_lam (hD k hk) hG]

/-- The type decides if the value of a term is in the level given by `e`, and if a term has the same
value at two sequences of indices. So this does not change when the indices are moved by an
increasing operation `G` and the sequence of indiscernibles is replaced by another one. -/
theorem fv_transfer (hκ : IsLim κ) {i i' e n v v' t : V} (hi : Sharp.IsLoc ∅ (Rl V) B κ i)
    (hi' : Sharp.IsLoc ∅ (Rl V) B κ i') {G : V → V} (hG : DT fun c : Fin 1 → V => G (c 0))
    (hGκ : ∀ d, d ∈ κ → G d ∈ κ) (hGm : ∀ d, d ∈ κ → ∀ d', d' ∈ κ → d' ∈ d → G d' ∈ G d)
    (he : e ∈ κ) (hn : n ∈ (omega : V)) (hv : Sharp.IncS v (succ n) κ) (hv' : Sharp.IncS v' (succ n) κ)
    (ht : t ∈ Rl V) :
    let X := opair ∅ (Rl V)
    let W := fun u => Sharp.Fv X (lam (succ n) fun k => app i' (G (app u k))) n t
    (Sharp.Fv X (SetModel.cmp i v) n t ∈ Lv X (app i e) ↔ W v ∈ Lv X (app i' (G e))) ∧
      (Sharp.Fv X (SetModel.cmp i v') n t = Sharp.Fv X (SetModel.cmp i v) n t ↔ W v' = W v) := by
  intro X W
  have hsn := succ_mem_omega hn
  obtain ⟨c, hcD, hc⟩ := Sharp.IsColl.exists_nmX (C := ∅) (S := Rl V) (B := B) (f := fun A x => x 0)
    isCl_Rl hκ (.var 0)
  obtain ⟨tc, uc, nc, htc, hnc, huc, rfl⟩ := Sharp.mem_Dt.1 hcD
  have hc : ∀ i g, Sharp.IsEnv ∅ B κ κ (Rl V) i g → Sharp.Fits (Rl V) g (opair tc uc) →
      Sharp.ev X i g (opair tc uc) = X := fun i g h1 h2 => by
    have h3 := hc _ _ _ _ h1 h2
    rw [empty_inter_eq] at h3
    exact h3
  obtain ⟨K, hK⟩ := Sharp.exists_isOT.{u}
  obtain ⟨hoD, ho⟩ := hK ⟨V⟩ (C := ∅) (B := B) isCl_Rl hκ he
  have hran : ∀ {m u : V}, m ∈ (omega : V) → Sharp.IncS u m κ → repl m (app u) ∈ fins κ := fun hm hu =>
    repl_mem_fins (self_mem_fins hm) fun k hk => hu.app_mem hk
  have hmr : ∀ {m u k : V}, k ∈ m → app u k ∈ repl m (app u) := fun hk => (mem_repl).2 ⟨_, hk, rfl⟩
  let D : V := (repl (succ n) (app v) ∪ repl (succ n) (app v')) ∪
    ((repl (succ nc) (app uc) ∪ upair e e) ∪ upair (succ e) (succ e))
  have hD : D ∈ fins κ := union_mem_fins (union_mem_fins (hran hsn hv) (hran hsn hv'))
    (insert_mem_fins (insert_mem_fins (hran (succ_mem_omega hnc) huc) he) (hκ.succ_mem he))
  have hDκ : ∀ d, d ∈ D → d ∈ κ := fun d hd => (mem_fins.1 hD).1 d hd
  have hDv : ∀ k, k ∈ succ n → app v k ∈ D := fun k hk =>
    mem_union.2 (.inl (mem_union.2 (.inl (hmr hk))))
  have hDv' : ∀ k, k ∈ succ n → app v' k ∈ D := fun k hk =>
    mem_union.2 (.inl (mem_union.2 (.inr (hmr hk))))
  have hDc : ∀ k, k ∈ succ nc → app uc k ∈ D := fun k hk =>
    mem_union.2 (.inr (mem_union.2 (.inl (mem_union.2 (.inl (hmr hk))))))
  have hDe : e ∈ D :=
    mem_union.2 (.inr (mem_union.2 (.inl (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))))
  have hDe' : succ e ∈ D := mem_union.2 (.inr (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))
  have hE₀ := isEnv_lam hi hD (G := fun d => d) (.var 0) hDκ fun d _ d' _ h => h
  have hE₁ := isEnv_lam hi' hD hG (fun d hd => hGκ d (hDκ d hd)) fun d hd d' hd' =>
    hGm d (hDκ d hd) d' (hDκ d' hd')
  have hfit : ∀ {G' : V → V} (hG' : DT fun c : Fin 1 → V => G' (c 0)) {t' u' n' : V}, t' ∈ Rl V →
      Sharp.IncS u' (succ n') κ → (∀ k, k ∈ succ n' → app u' k ∈ D) →
      Sharp.Fits (Rl V) (lam D G') (opair t' u') := fun hG' t' u' n' ht' hu' hD' => by
    refine ⟨by rwa [pfst_opair], ?_⟩
    rw [psnd_opair, hu'.1.dom_eq, (isFn_lam _ hG').dom_eq]
    exact hD'
  have hfito : ∀ {i₁ : V} {G' : V → V} (hG' : DT fun c : Fin 1 → V => G' (c 0)),
      Sharp.IsEnv ∅ B κ κ (Rl V) i₁ (lam D G') → Sharp.Fits (Rl V) (lam D G') (Sharp.oT K e) :=
    fun hG' hE => (ho _ _ _ _ hE).1.2 (by rw [(isFn_lam _ hG').dom_eq]; exact ⟨hDe, hDe'⟩)
  -- the values of the terms in the environments
  have hval₀ : ∀ {u' : V}, Sharp.IncS u' (succ n) κ → (∀ k, k ∈ succ n → app u' k ∈ D) →
      Sharp.ev X i (lam D fun d => d) (opair t u') = Sharp.Fv X (SetModel.cmp i u') n t :=
    fun {u'} hu' hD' => by
    rw [ev_lam (G := fun d => d) (.var 0) hn hu' hD', SetModel.cmp, hu'.1.dom_eq]
  have hval₁ : ∀ {u' : V}, Sharp.IncS u' (succ n) κ → (∀ k, k ∈ succ n → app u' k ∈ D) →
      Sharp.ev X i' (lam D G) (opair t u') = W u' := fun hu' hD' => ev_lam hG hn hu' hD'
  have hoval : ∀ {i₁ : V} {G' : V → V} (hG' : DT fun c : Fin 1 → V => G' (c 0)),
      Sharp.IsEnv ∅ B κ κ (Rl V) i₁ (lam D G') → Sharp.ev X i₁ (lam D G') (Sharp.oT K e) = app i₁ (G' e) :=
    fun hG' hE => by
    have h1 := (ho _ _ _ _ hE).2 (hfito hG' hE)
    rwa [empty_inter_eq, app_lam hDe hG'] at h1
  have hterm : ∀ {u' : V}, Sharp.IncS u' (succ n) κ → opair t u' ∈ Sharp.Dt (Rl V) κ := fun hu' =>
    Sharp.mem_Dt.2 ⟨t, _, n, ht, hn, hu', rfl⟩
  constructor
  · have h1 := Sharp.ev_iff (P := fun A c => c 0 ∈ Lv (c 1) (c 2)) (.mem (.var 0) (.Lv (.var 1) (.var 2)))
      (a := ![opair t v, opair tc uc, Sharp.oT K e]) hκ.1 (Subset.refl _)
      (Sharp.IsColl.forall_fin3 (hterm hv) hcD hoD) hE₀ hE₁
      (Sharp.IsColl.forall_fin3 (P := Sharp.Fits _ _) (hfit (.var 0) ht hv hDv) (hfit (.var 0) htc huc hDc)
        (hfito (.var 0) hE₀))
      (Sharp.IsColl.forall_fin3 (P := Sharp.Fits _ _) (hfit hG ht hv hDv) (hfit hG htc huc hDc)
        (hfito hG hE₁))
    simp only [Matrix.cons_val, empty_inter_eq] at h1
    rwa [hval₀ hv hDv, hval₁ hv hDv, hc _ _ hE₀ (hfit (.var 0) htc huc hDc),
      hc _ _ hE₁ (hfit hG htc huc hDc), hoval (.var 0) hE₀, hoval hG hE₁] at h1
  · have h1 := Sharp.ev_iff (P := fun A c => c 0 = c 1) (.eq (.var 0) (.var 1))
      (a := ![opair t v', opair t v, opair t v]) hκ.1 (Subset.refl _)
      (Sharp.IsColl.forall_fin3 (hterm hv') (hterm hv) (hterm hv)) hE₀ hE₁
      (Sharp.IsColl.forall_fin3 (P := Sharp.Fits _ _) (hfit (.var 0) ht hv' hDv') (hfit (.var 0) ht hv hDv)
        (hfit (.var 0) ht hv hDv))
      (Sharp.IsColl.forall_fin3 (P := Sharp.Fits _ _) (hfit hG ht hv' hDv') (hfit hG ht hv hDv)
        (hfit hG ht hv hDv))
    simp only [Matrix.cons_val, empty_inter_eq] at h1
    rwa [hval₀ hv hDv, hval₁ hv hDv, hval₀ hv' hDv', hval₁ hv' hDv'] at h1

/-- A term gives a function of the indices above `e` that is constant on the finite subsets of a set
in `U`, if its values are in the level given by `e`. So the values do not depend on these indices.
-/
theorem IsNrm.fv_eq_of_lt (h : IsNrm κ U) {i e n v v' t : V} (hi : Sharp.IsLoc ∅ (Rl V) (shp κ U) κ i)
    (hiκ : IsFunc i κ κ) (he : e ∈ κ) (hn : n ∈ (omega : V)) (hv : Sharp.IncS v (succ n) κ)
    (hv' : Sharp.IncS v' (succ n) κ)
    (hvv : ∀ k, k ∈ succ n → app v k = app v' k ∨ (e ∈ app v k ∧ e ∈ app v' k)) (ht : t ∈ Rl V)
    (hin : Sharp.Fv (opair ∅ (Rl V)) (SetModel.cmp i v) n t ∈ Lv (opair ∅ (Rl V)) (app i e)) :
    Sharp.Fv (opair ∅ (Rl V)) (SetModel.cmp i v') n t = Sharp.Fv (opair ∅ (Rl V)) (SetModel.cmp i v) n t := by
  classical
  have hκ := h.inacc.isLim
  have hsn := succ_mem_omega hn
  set X : V := opair ∅ (Rl V) with hX
  have hXκ : X ∈ Vs κ := opair_mem_Vs hκ (ord_mem_Vs hκ (empty_mem_lim hκ)) h.Rl_mem_Vs
  set A := Lv X (app i e) with hA
  have hAκ : succ A ∈ Vs κ := by
    obtain ⟨β, hβ, hAβ⟩ := mem_Vs'.1 (h.inacc.Lv_mem_Vs hXκ (hiκ.app_mem he))
    refine mem_Vs'.2 ⟨succ β, hκ.succ_mem hβ, ?_⟩
    rw [Vs_succ (hκ.1.mem hβ)]
    intro z hz
    rcases mem_succ.1 hz with h1 | rfl
    · exact mem_power.2 fun y hy => hAβ _ (isTrans_Lv X _ _ h1 _ hy)
    · exact mem_power.2 hAβ
  -- the value of the term `t` at the indices of `v` up to `e` and the other indices in `s`
  let H : V → V → V := fun s k => if e ∈ app v k then app (enm s) k else app v k
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c) := fun hf hg =>
    hH.subst (t := ![_, _]) fun j => by fin_cases j; exacts [hf, hg]
  let w : V → V := fun s => lam (succ n) fun k => app i (H s k)
  let F : V → V := fun s => if Sharp.Fv X (w s) n t ∈ A then Sharp.Fv X (w s) n t else A
  have hF : DT fun c : Fin 1 → V => F (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  obtain ⟨C, hC, hCκ, a, -, hCa⟩ := h.exists_const_fins hsn hAκ (F := F) (fun s _ _ => by
    simp only [F]; split_ifs with h1
    · exact mem_succ.2 (.inl h1)
    · exact mem_succ.2 (.inr rfl)) hF
  obtain ⟨j, hj⟩ := h.exists_enum hC hCκ
  have hjI : Sharp.IncS j κ C := ⟨hj.1, fun b hb a ha => hj.2 a b (hκ.1.trans ha hb) hb ha⟩
  have hjs : ∀ {ξ}, ξ ∈ κ → ξ ⊆ app j ξ := fun hξ =>
    subset_app_of_isUp hκ.1 hjI (fun α hα => hκ.1.mem (hCκ _ hα)) hξ
  let G : V → V := fun d => if e ∈ d then app j d else d
  have hG : DT fun c : Fin 1 → V => G (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  have hGκ : ∀ d, d ∈ κ → G d ∈ κ := fun d hd => by
    simp only [G]; split_ifs
    · exact hCκ _ (hj.1.app_mem hd)
    · exact hd
  have hGm : ∀ d, d ∈ κ → ∀ d', d' ∈ κ → d' ∈ d → G d' ∈ G d := fun d hd d' hd' hdd => by
    simp only [G]
    by_cases h1 : e ∈ d'
    · have h2 : e ∈ d := (hκ.1.mem hd).trans h1 hdd
      rw [ite_eq_left h1, ite_eq_left h2]; exact hj.2 _ _ hd' hd hdd
    · rw [ite_eq_right h1]
      split_ifs with h2
      · exact hjs hd _ hdd
      · exact hdd
  -- the values of `F` at the images of `v` and `v'` in `C`
  have hFv : ∀ u, Sharp.IncS u (succ n) κ →
      (∀ k, k ∈ succ n → app v k = app u k ∨ (e ∈ app v k ∧ e ∈ app u k)) →
      (if Sharp.Fv X (lam (succ n) fun k => app i (G (app u k))) n t ∈ A then
        Sharp.Fv X (lam (succ n) fun k => app i (G (app u k))) n t else A) = a := fun u hu huv => by
    have hju := hu.cmp hjI (isOrd_of_mem_omega hsn).1
    obtain ⟨h1, h2⟩ := osz_enm_repl (u := cmp j u) hsn hju.2 (hju.1.isFn.rst (Subset.refl _))
      fun k hk => IsFunc.app_rst hju.1.isFn (Subset.refl _) hk
    have h3 := hCa (repl (succ n) (app (cmp j u)))
      (repl_mem_fins (self_mem_fins hsn) fun k hk => hju.app_mem hk) h1
    have h4 : w (repl (succ n) (app (cmp j u))) = lam (succ n) fun k => app i (G (app u k)) := by
      simp only [w, H, h2]
      refine lam_congr fun k hk => congrArg _ ?_
      rw [IsFunc.app_rst hju.1.isFn (Subset.refl _) hk, hu.app_cmp hk]
      simp only [G]
      rcases huv k hk with h5 | ⟨h5, h6⟩
      · rw [h5]
      · rw [ite_eq_left h5, ite_eq_left h6]
    simp only [F, h4] at h3
    exact h3
  have hee : G e = e := ite_eq_right (mem_irrefl e)
  obtain ⟨h1, h2⟩ := fv_transfer hκ hi hi hG hGκ hGm he hn hv hv' ht
  rw [hee] at h1
  have h3 := h1.1 hin
  have h4 := hFv v hv fun k _ => .inl rfl
  have h5 := hFv v' hv' hvv
  rw [ite_eq_left h3] at h4
  refine h2.2 ?_
  by_cases h6 : Sharp.Fv X (lam (succ n) fun k => app i (G (app v' k))) n t ∈ A
  · rw [ite_eq_left h6] at h5; exact h5.trans h4.symm
  · rw [ite_eq_right h6] at h5
    have h7 : Sharp.Fv X (lam (succ n) fun k => app i (G (app v k))) n t ∈ A := h3
    rw [h4, ← h5] at h7
    exact (mem_irrefl A h7).elim

/-- **Remarkable sequences.** If the value of a term is in the level given by `e`, then it does not
change when the indices that are at least `e` are replaced by other indices that are at least `e`.
The index `e` moves to an ordinal `γ` that is closed under a sequence `i₀` of indiscernibles and is
itself an indiscernible. The value is in the level `L_γ(ℝ)`, so it is in the level given by an index
`β < γ`. -/
theorem IsNrm.isRem (h : IsNrm κ U) {i : V} (hi : Sharp.IsLoc ∅ (Rl V) (shp κ U) κ i) :
    Sharp.IsRem ∅ (Rl V) κ i := by
  classical
  intro e he n hn v hv v' hv' hvv t ht hin
  have hκ := h.inacc.isLim
  obtain ⟨C, hC, hCκ, hloc⟩ := h.exists_isLoc_of_isUp
  obtain ⟨i₀, hi₀⟩ := h.exists_enum hC hCκ
  have hi₀κ : ∀ ξ, ξ ∈ κ → app i₀ ξ ∈ κ := fun ξ hξ => hCκ _ (hi₀.1.app_mem hξ)
  have hE := h.inter_mem hC (h.inter_mem h.isLim_mem (h.closed_mem hi₀κ))
  have hEκ : C ∩ (sep κ (fun δ => IsLim δ ∧ omega ∈ δ) ∩ sep κ (fun α => ∀ ξ, ξ ∈ α → app i₀ ξ ∈ α)) ⊆ κ :=
    fun z hz => hCκ _ (mem_inter.1 hz).1
  obtain ⟨j, hj⟩ := h.exists_enum hE hEκ
  have hup : ∀ {C' j' : V}, C' ⊆ κ → IsUp κ C' j' → ∀ {ξ}, ξ ∈ κ → ξ ⊆ app j' ξ := fun hC' hj' ξ hξ =>
    subset_app_of_isUp hκ.1 ⟨hj'.1, fun b hb a ha => hj'.2 a b (hκ.1.trans ha hb) hb ha⟩
      (fun α hα => hκ.1.mem (hC' _ hα)) hξ
  set γ := app j e with hγ
  obtain ⟨hγC, h1⟩ := mem_inter.1 (hj.1.app_mem he)
  obtain ⟨h1, h2⟩ := mem_inter.1 h1
  have hγl : IsLim γ := ((mem_sep).1 h1).2.1
  have hγκ : γ ∈ κ := ((mem_sep).1 h1).1
  have hγc : ∀ ξ, ξ ∈ γ → app i₀ ξ ∈ γ := ((mem_sep).1 h2).2
  -- the sequence of indiscernibles with the value `γ` at `γ`
  have hI : DT fun c : Fin 1 → V => if c 0 = γ then γ else app i₀ (c 0) :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  set i' := lam κ fun ξ => if ξ = γ then γ else app i₀ ξ with hi'
  have hi'a : ∀ {ξ}, ξ ∈ κ → app i' ξ = if ξ = γ then γ else app i₀ ξ := fun hξ => app_lam hξ hI
  have hi'u : IsUp κ C i' := by
    refine ⟨(isFn_lam _ hI).isFunc fun ξ hξ => ?_, fun a b ha hb hab => ?_⟩
    · rw [hi'a hξ]; split_ifs
      · exact hγC
      · exact hi₀.1.app_mem hξ
    · rw [hi'a ha, hi'a hb]
      by_cases h3 : a = γ
      · have h4 : b ≠ γ := fun h4 => mem_irrefl a (by rw [h3] at hab ⊢; rwa [h4] at hab)
        rw [ite_eq_left h3, ite_eq_right h4]
        exact hup hCκ hi₀ hb _ (h3 ▸ hab)
      · rw [ite_eq_right h3]
        split_ifs with h4
        · exact hγc a (h4 ▸ hab)
        · exact hi₀.2 a b ha hb hab
  have hi'l := hloc i' hi'u
  let G : V → V := fun d => if e ⊆ d then app j d else d
  have hG : DT fun c : Fin 1 → V => G (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  have hGκ : ∀ d, d ∈ κ → G d ∈ κ := fun d hd => by
    simp only [G]; split_ifs
    · exact hEκ _ (hj.1.app_mem hd)
    · exact hd
  have hGm : ∀ d, d ∈ κ → ∀ d', d' ∈ κ → d' ∈ d → G d' ∈ G d := fun d hd d' hd' hdd => by
    simp only [G]
    by_cases h1 : e ⊆ d'
    · have h2 : e ⊆ d := fun z hz => (hκ.1.mem hd).trans (h1 z hz) hdd
      rw [ite_eq_left h1, ite_eq_left h2]; exact hj.2 _ _ hd' hd hdd
    · rw [ite_eq_right h1]
      split_ifs with h2
      · exact hup hEκ hj hd _ hdd
      · exact hdd
  have hGe : ∀ d, d ∈ κ → e ⊆ d → γ ⊆ G d := fun d hd hed => by
    simp only [G]
    rw [ite_eq_left hed]
    rcases (hκ.1.mem he).trichotomy (hκ.1.mem hd) with h3 | h3 | h3
    · exact (hκ.1.mem (hEκ _ (hj.1.app_mem hd))).1 _ (hj.2 _ _ he hd h3)
    · rw [← h3]; exact Subset.refl _
    · exact (mem_irrefl d (hed d h3)).elim
  have hee : G e = γ := ite_eq_left (Subset.refl _)
  obtain ⟨h3, h4⟩ := fv_transfer hκ hi hi'l hG hGκ hGm he hn hv hv' ht
  have hW : ∀ {u}, Sharp.IncS u (succ n) κ → Sharp.IncS (lam (succ n) fun k => G (app u k)) (succ n) κ ∧
      SetModel.cmp i' (lam (succ n) fun k => G (app u k)) = lam (succ n) fun k => app i' (G (app u k)) :=
    fun {u} hu => by
    have hd : DT fun c : Fin 1 → V => G (app u (c 0)) := by prove_def
    refine ⟨⟨(isFn_lam _ hd).isFunc fun k hk => ?_, fun b hb a ha => ?_⟩, ?_⟩
    · rw [app_lam hk hd]; exact hGκ _ (hu.app_mem hk)
    · have ha' := (isOrd_of_mem_omega (succ_mem_omega hn)).1 b hb a ha
      rw [app_lam hb hd, app_lam ha' hd]
      exact hGm _ (hu.app_mem hb) _ (hu.app_mem ha') (hu.mono ha hb)
    · rw [SetModel.cmp, (isFn_lam _ hd).dom_eq]
      exact lam_congr fun k hk => by rw [app_lam hk hd]
  have h5 := h3.1 hin
  rw [hee, hi'a hγκ, ite_eq_left rfl, Lv_lim hγl, mem_bigU] at h5
  obtain ⟨β, hβ, h5⟩ := h5
  have hβκ := hκ.1.trans hβ hγκ
  refine h4.2 ?_
  simp only
  rw [← (hW hv).2, ← (hW hv').2]
  refine h.fv_eq_of_lt hi'l (hi'u.1.isFn.isFunc fun ξ hξ => hCκ _ (hi'u.1.app_mem hξ)) hβκ hn (hW hv).1
    (hW hv').1 (fun k hk => ?_) ht ?_
  · have hd : ∀ u, DT fun c : Fin 1 → V => G (app u (c 0)) := fun u => by prove_def
    rw [app_lam hk (hd v), app_lam hk (hd v')]
    rcases hvv k hk with h6 | ⟨h6, h7⟩
    · exact .inl (by rw [h6])
    · exact .inr ⟨hGe _ (hv.app_mem hk) h6 _ hβ, hGe _ (hv'.app_mem hk) h7 _ hβ⟩
  · rw [(hW hv).2, hi'a hβκ, ite_eq_right fun h6 : β = γ => mem_irrefl β (h6.symm ▸ hβ)]
    exact Lv_mono (hup hCκ hi₀ hβκ) _ h5

/-- **Well-foundedness.** The terms at indices below a limit ordinal have no descending sequence:
countably many indices can be moved to indices below `κ`. -/
theorem IsNrm.wf_er (h : IsNrm κ U) {i α : V} (hi : Sharp.IsLoc ∅ (Rl V) (shp κ U) κ i) (hα : IsLim α) {Q : V}
    (hQ : Q ⊆ Sharp.Dt (Rl V) α) (hne : ∃ a, a ∈ Q) :
    ∃ a, a ∈ Q ∧ ∀ b, b ∈ Q → ¬ Sharp.ER ∅ (shp κ U) α b a := by
  by_contra hno
  have hno : ∀ a, a ∈ Q → ∃ b, b ∈ Q ∧ Sharp.ER ∅ (shp κ U) α b a := fun a ha => by
    by_contra h1
    exact hno ⟨a, ha, fun b hb h2 => h1 ⟨b, hb, h2⟩⟩
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨f, hf, -, hf1⟩ := exists_dc (R := fun _ x y => Sharp.ER ∅ (shp κ U) α y x) (by prove_def) ha₀
    fun _ _ x hx => hno x hx
  -- the countable set of the indices of the terms in the sequence
  let D : V := sep α fun ξ => ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ dom (psnd (app f n)) ∧
    ξ = app (psnd (app f n)) k
  have hDm : ∀ ξ, ξ ∈ D ↔ ξ ∈ α ∧ ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ dom (psnd (app f n)) ∧
      ξ = app (psnd (app f n)) k := fun ξ => mem_sep
  have hfn : ∀ n, n ∈ (omega : V) → ∃ t u m, t ∈ Rl V ∧ m ∈ (omega : V) ∧ Sharp.IncS u (succ m) α ∧
      app f n = opair t u ∧ ∀ k, k ∈ succ m → app u k ∈ D := fun n hn => by
    obtain ⟨t, u, m, ht, hm, hu, h1⟩ := Sharp.mem_Dt.1 (hQ _ (hf.app_mem hn))
    refine ⟨t, u, m, ht, hm, hu, h1, fun k hk => (hDm _).2 ⟨hu.app_mem hk, n, hn, k, ?_, ?_⟩⟩
    · rwa [h1, psnd_opair, hu.1.dom_eq]
    · rw [h1, psnd_opair]
  have hDω : D ≼ᶜ omega := by
    refine (leC_of_subset (y := repl (prod omega omega) fun p => app (psnd (app f (pfst p))) (psnd p))
      fun ξ hξ => ?_).trans ((repl_leC _).trans omega_prod_leC)
    obtain ⟨-, n, hn, k, hk, rfl⟩ := (hDm ξ).1 hξ
    obtain ⟨t, u, m, -, hm, hu, h1, -⟩ := hfn n hn
    rw [h1, psnd_opair, hu.1.dom_eq] at hk
    exact (mem_repl).2 ⟨opair n k, opair_mem_prod.2 ⟨hn, mem_omega_of_mem (succ_mem_omega hm) hk⟩, by
      rw [pfst_opair, psnd_opair]⟩
  have hDO : ∀ ξ, ξ ∈ D → IsOrd ξ := fun ξ hξ => hα.1.mem ((hDm ξ).1 hξ).1
  -- the collapse of this set moves the indices to indices below `κ`
  have hκ := h.inacc.isLim
  have hO : osz D ∈ κ := by
    refine ((isOrd_osz hDO).mem_or_subset hκ.1).resolve_right fun h1 => ?_
    have h2 : osz D ⊆ repl D (col D) := fun z hz => by
      obtain ⟨y, hy, -, rfl⟩ := mem_col.1 hz
      exact (mem_repl).2 ⟨y, hy, rfl⟩
    exact h.inacc.1.isCard.2 _ h.inacc.2.1
      ((leC_of_subset h1).trans ((leC_of_subset h2).trans ((repl_leC _).trans hDω)))
  have hG : DT fun c : Fin 1 → V => col D (c 0) := by prove_def
  have hGκ : ∀ d, d ∈ D → col D d ∈ κ := fun d hd => hκ.1.trans (mem_col.2 ⟨d, hd, hd, rfl⟩) hO
  let X := opair ∅ (Rl V)
  let W : V → V := fun a => Sharp.Fv X (lam (dom (psnd a)) fun k => app i (col D (app (psnd a) k)))
    (sUnion (dom (psnd a))) (pfst a)
  have hWo : ∀ {t u m : V}, m ∈ (omega : V) → Sharp.IncS u (succ m) α →
      W (opair t u) = Sharp.Fv X (lam (succ m) fun k => app i (col D (app u k))) m t := fun hm hu => by
    simp only [W, psnd_opair, pfst_opair, hu.1.dom_eq, Sharp.sUnion_succ_of_isTrans (isOrd_of_mem_omega hm).1]
  refine not_descending_from (F := fun n => W (app f n)) (by prove_def) empty_mem_omega fun n hn _ => ?_
  obtain ⟨t, u, m, ht, hm, hu, h1, h2⟩ := hfn n hn
  obtain ⟨t', u', m', ht', hm', hu', h1', h2'⟩ := hfn _ (succ_mem_omega hn)
  have h3 := hf1 n hn
  rw [h1, h1'] at h3 ⊢
  obtain ⟨β, s, i₁, g, hE, hf₁, hf₂, h4⟩ := h3
  have hran : ∀ {m u : V}, m ∈ (omega : V) → Sharp.IncS u m α → repl m (app u) ∈ fins α := fun hm hu =>
    repl_mem_fins (self_mem_fins hm) fun k hk => hu.app_mem hk
  have hd := union_mem_fins (hran (succ_mem_omega hm) hu) (hran (succ_mem_omega hm') hu')
  set d := repl (succ m) (app u) ∪ repl (succ m') (app u') with hdd
  have hdD : ∀ z, z ∈ d → z ∈ D := fun z hz => by
    rcases mem_union.1 hz with h5 | h5
    · obtain ⟨k, hk, rfl⟩ := (mem_repl).1 h5; exact h2 k hk
    · obtain ⟨k, hk, rfl⟩ := (mem_repl).1 h5; exact h2' k hk
  have hdu : ∀ k, k ∈ succ m → app u k ∈ d := fun k hk => mem_union.2 (.inl ((mem_repl).2 ⟨k, hk, rfl⟩))
  have hdu' : ∀ k, k ∈ succ m' → app u' k ∈ d := fun k hk =>
    mem_union.2 (.inr ((mem_repl).2 ⟨k, hk, rfl⟩))
  have hE' := isEnv_lam hi hd hG (fun z hz => hGκ z (hdD z hz)) fun z _ z' hz' h5 =>
    col_mem_col h5 (hdD z' hz')
  have hfit : ∀ {t u m : V}, t ∈ Rl V → Sharp.IncS u (succ m) α → (∀ k, k ∈ succ m → app u k ∈ d) →
      Sharp.Fits (Rl V) (lam d (col D)) (opair t u) := fun ht hu h5 => by
    refine ⟨by rwa [pfst_opair], ?_⟩
    rw [psnd_opair, hu.1.dom_eq, (isFn_lam _ hG).dom_eq]
    exact h5
  have hterm : ∀ {t u m : V}, t ∈ Rl V → m ∈ (omega : V) → Sharp.IncS u (succ m) α →
      opair t u ∈ Sharp.Dt (Rl V) α := fun ht hm hu => Sharp.mem_Dt.2 ⟨_, _, _, ht, hm, hu, rfl⟩
  have h5 := Sharp.ev_iff (P := fun A c => c 0 ∈ c 1) (.mem (.var 0) (.var 1))
    (a := ![opair t' u', opair t u, opair t u]) hα.1 (Subset.refl _)
    (Sharp.IsColl.forall_fin3 (hterm ht' hm' hu') (hterm ht hm hu) (hterm ht hm hu)) hE hE'
    (Sharp.IsColl.forall_fin3 (P := Sharp.Fits _ _) hf₁ hf₂ hf₂)
    (Sharp.IsColl.forall_fin3 (P := Sharp.Fits _ _) (hfit ht' hu' hdu') (hfit ht hu hdu) (hfit ht hu hdu))
  simp only [Matrix.cons_val, empty_inter_eq] at h5 h4
  have h6 := h5.1 h4
  rw [ev_lam hG hm' hu' hdu', ev_lam hG hm hu hdu] at h6
  rwa [hWo hm' hu', hWo hm hu]

/-- The set `shp κ B` is the sharp of `ℝ`. -/
theorem NrmBase.isSharp_shp (hB : NrmBase κ B) : IsSharp ∅ (shp κ B) := by
  obtain ⟨U, hU, h1, h2⟩ := hB
  have h0 : shp κ B = shp κ U := SetModel.ext fun y => by
    rw [mem_shp, mem_shp, NrmBase.nrmTr_iff h1 h2]
  rw [h0]
  obtain ⟨C, hC, hCκ, hloc⟩ := hU.exists_isLoc_of_isUp
  obtain ⟨i, hi⟩ := hU.exists_enum hC hCκ
  have hi := hloc i hi
  have he : (∅ : V) ∩ Rl V = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).1
  refine ⟨fun y hy => (mem_shp.1 hy).1, fun α hα => ?_⟩
  obtain ⟨j, hj, -⟩ := Sharp.exists_isGam (C := ∅) hα isCl_Rl (fun r hr => ⟨Rl V, κ, i, hr, by rwa [he], by
    rw [he]; exact hU.isRem hi⟩) fun Q hQ hne => hU.wf_er hi hα hQ hne
  rw [he] at hj
  exact ⟨j, hj⟩

end Homog

end DerivedModel
