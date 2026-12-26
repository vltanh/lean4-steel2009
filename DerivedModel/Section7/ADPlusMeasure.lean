module

public import DerivedModel.Section7.ADPlusPeriodicity

/-!
# Winning strategies on an ordinal from winning strategies on countable subsets

Let `V` be a model of ZF and AD, and let `l` be an ordinal with a map `π` of the reals onto `l`. A
game on `l` with a payoff that has norms as in `IsRefNorm` is determined, if a function `F` on the
reals uniformizes the relation of the Coding Lemma for `π` (`IsUnifC l π F`).

* `AD.isDet_of_leC_omega`: the games on a countable set are determined.
* `DgF F x y`: the real `x` is in the closure of `{y}` under the operations of the degree `Dg` and
  the function `F`. It is a notion of degree with countably many predecessors (`isDegree_DgF`,
  `DgF.countable`).
* `aS l π F z`: the countable set of the values of `π` at the reals below `z`.
* `AD.cn_normal`: **normality of the cone measure**. An invariant function `g` with
  `g z ∈ aS l π F z` on a cone is constant on a cone. By the Coding Lemma one real codes the bases
  of the cones on which `g` avoids a value.
* `AD.exists_wins_of_cn`: if a player wins on `aS l π F z` for the `z` of a cone, then the canonical
  strategies `stM` agree on cones and give a winning strategy on `l`.
* `AD.isDet_of_isRefNorm`: the determinacy of the games on `l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Games on countable sets -/

/-- The number `k` with `m = 2k` or `m = 2k + 1`. -/
noncomputable def hfv (m : V) : V := lst fun k => k ∈ (omega : V) ∧ (m = dbl k ∨ m = succ (dbl k))

@[defn] protected theorem DT.hfv {f : (Fin n → V) → V} (hf : DT f) : DT fun c => hfv (f c) := by
  unfold DerivedModel.hfv; prove_def

theorem hfv_dbl {k : V} (hk : k ∈ (omega : V)) : hfv (dbl k) = k := by
  have h := (lst_spec (P := fun i => i ∈ (omega : V) ∧ (dbl k = dbl i ∨ dbl k = succ (dbl i)))
    (isOrd_of_mem_omega hk) ⟨hk, .inl rfl⟩).2.1
  exact (h.2.elim (fun h1 => dbl_inj hk h.1 h1) fun h1 => (dbl_ne hk h.1 h1).elim).symm

theorem hfv_succ_dbl {k : V} (hk : k ∈ (omega : V)) : hfv (succ (dbl k)) = k := by
  have h := (lst_spec (P := fun i => i ∈ (omega : V) ∧ (succ (dbl k) = dbl i ∨ succ (dbl k) = succ (dbl i)))
    (isOrd_of_mem_omega hk) ⟨hk, .inr rfl⟩).2.1
  exact (h.2.elim (fun h1 => (dbl_ne h.1 hk h1.symm).elim) fun h1 => dbl_inj hk h.1 (succ_inj h1)).symm

open Classical in
/-- The digits of the finite sequence `t` at the places `dbl j`, followed by the constant `a`. -/
noncomputable def evT (t a : V) : V := lam omega fun j => if dbl j ∈ dom t then app t (dbl j) else a

open Classical in
@[defn] protected theorem DT.evT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => evT (f c) (g c) := by unfold DerivedModel.evT; prove_def

open Classical in
/-- The digits of the finite sequence `t` at the places `dbl j + 1`, followed by the constant
`a`. -/
noncomputable def odT (t a : V) : V := lam omega fun j => if succ (dbl j) ∈ dom t then app t (succ (dbl j)) else a

open Classical in
@[defn] protected theorem DT.odT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => odT (f c) (g c) := by unfold DerivedModel.odT; prove_def

/-- **The games on a countable set are determined** under AD. -/
theorem _root_.SetModel.AD.isDet_of_leC_omega (h : AD V) {M P : V} (hM : M ≼ᶜ omega) (h0 : ∃ a, a ∈ M) :
    IsDet M evs P := by
  classical
  obtain ⟨a, ha⟩ := h0
  have hxe : ∀ {x x'}, IsFunc x omega M → IsFunc x' omega M → evn x' = evn x → SetModel.odd x' = SetModel.odd x →
      x' = x := fun hx hx' h1 h2 => hx'.ext hx fun m hm => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
    · rw [← app_evn hk, h1, app_evn hk]
    · rw [← app_odd hk, h2, app_odd hk]
  have hev : ∀ {x}, IsFunc x omega M → evn x ∈ funcs omega M := fun hx =>
    mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hx.app_mem (dbl_mem hk))
  have hod : ∀ {x}, IsFunc x omega M → SetModel.odd x ∈ funcs omega M := fun hx =>
    mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hx.app_mem (succ_mem_omega (dbl_mem hk)))
  have hetm : ∀ {t}, t ∈ FinSeq M → evT t a ∈ funcs omega M := fun ht =>
    mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]; split_ifs with h1
      exacts [(mem_FinSeq_dom ht).2.app_mem h1, ha])
  have hotm : ∀ {t}, t ∈ FinSeq M → odT t a ∈ funcs omega M := fun ht =>
    mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]; split_ifs with h1
      exacts [(mem_FinSeq_dom ht).2.app_mem h1, ha])
  have hhf : ∀ {t}, t ∈ FinSeq M → hfv (dom t) ∈ (omega : V) := fun ht => by
    obtain ⟨k, hk, h1 | h1⟩ := dbl_cases (mem_FinSeq_dom ht).1
    · rw [h1, hfv_dbl hk]; exact hk
    · rw [h1, hfv_succ_dbl hk]; exact hk
  rcases h.exists_conM_or_lipM hM ⟨a, ha⟩ (B := fun s f => ∃ x, x ∈ funcs omega M ∧ evn x = s ∧ SetModel.odd x = f ∧
    x ∈ P) with ⟨g, hg, h1⟩ | ⟨g, hg, h1⟩
  · refine .inl ⟨lam (FinSeq M) fun t => app (app g (odT t a)) (hfv (dom t)), (isFn_lam _).isFunc fun t ht => ?_,
      fun x hx hfol => ?_⟩
    · rw [app_lam ht]; exact (mem_funcs.1 (hg.1.app_mem (hotm ht))).app_mem (hhf ht)
    · have h2 : evn x = app g (SetModel.odd x) :=
        (mem_funcs.1 (hev hx)).ext (mem_funcs.1 (hg.1.app_mem (hod hx))) fun k hk => by
          have hkd := dbl_mem hk
          have ht := hx.rst_mem_FinSeq hkd
          rw [app_evn hk, hfol _ hkd (dbl_mem_evs hk), app_lam ht, (hx.rst (mem_omega_subset hkd)).dom_eq, hfv_dbl hk]
          refine hg.2 _ _ k (hotm ht) (hod hx) hk fun j hj => ?_
          have hj' := mem_omega_subset hk j hj
          have h3 := dbl_lt hk j hj
          rw [odT, app_lam hj', (hx.rst (mem_omega_subset hkd)).dom_eq, ite_eq_left h3,
            hx.app_rst (mem_omega_subset hkd) h3, app_odd hj']
      obtain ⟨x', hx', h3, h4, h5⟩ := h1 _ (hod hx)
      rwa [← hxe hx (mem_funcs.1 hx') (h3.trans h2.symm) h4]
  · refine .inr ⟨lam (FinSeq M) fun t => app (app g (evT t a)) (hfv (dom t)), (isFn_lam _).isFunc fun t ht => ?_,
      fun x hx hfol => mem_sdiff.2 ⟨mem_funcs.2 hx, fun hP => ?_⟩⟩
    · rw [app_lam ht]; exact (mem_funcs.1 (hg.1.app_mem (hetm ht))).app_mem (hhf ht)
    · have h2 : SetModel.odd x = app g (evn x) :=
        (mem_funcs.1 (hod hx)).ext (mem_funcs.1 (hg.1.app_mem (hev hx))) fun k hk => by
          have hkd := succ_mem_omega (dbl_mem hk)
          have ht := hx.rst_mem_FinSeq hkd
          rw [app_odd hk, hfol _ hkd (mem_sdiff.2 ⟨hkd, succ_dbl_notMem_evs hk⟩), app_lam ht,
            (hx.rst (mem_omega_subset hkd)).dom_eq, hfv_succ_dbl hk]
          refine hg.2 _ _ k (hetm ht) (hev hx) hk fun j hj => ?_
          have hj' := mem_omega_subset (succ_mem_omega hk) j hj
          have h3 : dbl j ∈ succ (dbl k) := by
            rcases mem_succ.1 hj with hj | rfl
            · exact mem_succ.2 (.inl (dbl_lt' hk hj))
            · exact mem_succ.2 (.inr rfl)
          rw [evT, app_lam hj', (hx.rst (mem_omega_subset hkd)).dom_eq, ite_eq_left h3,
            hx.app_rst (mem_omega_subset hkd) h3, app_evn hj']
      exact h1 _ (hev hx) ⟨x, mem_funcs.2 hx, rfl, h2, hP⟩

/-! ### The degree with a function -/

open Classical in
/-- The operations of the degree `Dg` and the function `F`. -/
noncomputable def opF (F j a b : V) : V := if j = num 4 then app F a else opnD j a b

open Classical in
@[defn] protected theorem DT.opF {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => opF (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.opF; prove_def

open Classical in
/-- The member with the number `t` of the closure of `{y}` under the operations `opF F`. -/
noncomputable def tvF (F y t : V) : V :=
  recV (fun t g => if IsTri t then opF F (prl t) (app g (prl (prr t))) (app g (prr (prr t))) else y) t

open Classical in
@[defn] protected theorem DT.tvF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => tvF (f c) (g c) (h c) := by unfold DerivedModel.tvF; prove_def

/-- The real `x` is in the closure of `{y}` under the operations of the degree `Dg` and the function
`F`. -/
def DgF (F x y : V) : Prop := ∃ t, t ∈ (omega : V) ∧ x = tvF F y t

@[defn] protected theorem DP.dgF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => DgF (f c) (g c) (h c) := by unfold DerivedModel.DgF; prove_def

section Degree

variable {F x y z a b t j : V}

theorem tvF_pr (F y : V) {j m i : V} (hj : j ∈ (omega : V)) (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) :
    tvF F y (pr j (pr m i)) = opF F j (tvF F y m) (tvF F y i) := by
  classical
  have hp := pr_mem hm hi
  have ho := (isOrd_of_mem_omega (pr_mem hj hp)).1 _ (mem_pr hj hp).2
  rw [tvF, recV_eq, ite_eq_left ⟨j, hj, m, hm, i, hi, rfl⟩, prl_pr hj hp, prr_pr hj hp, prl_pr hm hi, prr_pr hm hi,
    app_lam (ho _ (mem_pr hm hi).1), app_lam (ho _ (mem_pr hm hi).2)]
  rfl

theorem tvF_of_not (F y : V) (h : ¬ IsTri t) : tvF F y t = y := by
  classical
  rw [tvF, recV_eq, ite_eq_right h]

theorem DgF.refl (F y : V) : DgF F y y := ⟨∅, empty_mem_omega, (tvF_of_not F y not_isTri_empty).symm⟩

theorem DgF.opF (hj : j ∈ (omega : V)) (ha : DgF F a y) (hb : DgF F b y) : DgF F (opF F j a b) y := by
  obtain ⟨m, hm, rfl⟩ := ha
  obtain ⟨i, hi, rfl⟩ := hb
  exact ⟨pr j (pr m i), pr_mem hj (pr_mem hm hi), (tvF_pr F y hj hm hi).symm⟩

theorem DgF.trans (h : DgF F x y) (h' : DgF F y z) : DgF F x z := by
  obtain ⟨t, ht, rfl⟩ := h
  exact tvD_induction (P := fun t => DgF F (tvF F y t) z) (fun t _ h => by rwa [tvF_of_not F y h])
    (fun j m i hj hm hi h1 h2 => by rw [tvF_pr F y hj hm hi]; exact h1.opF hj h2) ht

theorem opF_num {k : ℕ} (hk : k ≠ 4) : opF F (num k) a b = opnD (num k) a b := by
  classical
  exact ite_eq_right fun h => hk (num_eq_iff.1 h)

theorem DgF.opnD {k : ℕ} (hk : k ≠ 4) (ha : DgF F a y) (hb : DgF F b y) : DgF F (opnD (num k) a b) y := by
  rw [← opF_num (F := F) hk]; exact ha.opF (num_mem_omega k) hb

/-- The degree is closed under the function. -/
theorem DgF.app (ha : DgF F a y) : DgF F (app F a) y := by
  classical
  have h := ha.opF (num_mem_omega 4) ha
  rwa [DerivedModel.opF, ite_eq_left rfl] at h

theorem DgF.evn (h : DgF F a y) : DgF F (evn a) y := by
  rw [← opnD_zero a a]; exact h.opnD (k := 0) (by decide) h

theorem DgF.odd (h : DgF F a y) : DgF F (SetModel.odd a) y := by
  rw [← opnD_one a a]; exact h.opnD (k := 1) (by decide) h

theorem DgF.jn (ha : DgF F a y) (hb : DgF F b y) : DgF F (jn a b) y := by
  rw [← opnD_two]; exact ha.opnD (k := 2) (by decide) hb

theorem DgF.cf (ha : DgF F a y) (hb : DgF F b y) : DgF F (cf a b) y := by
  rw [← opnD_three]; exact ha.opnD (k := 3) (by decide) hb

/-- A real has only countably many predecessors. -/
theorem DgF.countable (F y : V) : sep (Rl V) (fun x => DgF F x y) ≼ᶜ omega :=
  leC_of_surj_ord isOrd_omega (F := fun t => tvF F y t) fun x hx => by
    obtain ⟨-, t, ht, rfl⟩ := (mem_sep).1 hx
    exact ⟨t, ht, rfl⟩

/-- **`DgF F` is a notion of degree.** -/
theorem isDegree_DgF (F : V) : IsDegree (DgF F) where
  trans _ _ _ h h' := h.trans h'
  even w _ := (DgF.refl F w).evn
  odd' w _ := (DgF.refl F w).odd
  first σ hσ := by
    obtain ⟨f, hf, h1⟩ := exists_isContr_of_strategy hσ fun n hn => mem_evs_iff hn
    obtain ⟨r, hr, h2⟩ := exists_code_cts hf.isCts
    refine ⟨r, hr, fun w hw h3 h4 => ?_⟩
    obtain ⟨w', hw', h5, h6, h7⟩ := h1 _ (odd_mem hw)
    obtain rfl := h3.eq_of_odd h5 hw (mem_Rl.2 hw') (Eq.symm h6)
    have h8 : SetModel.evn w = SetModel.cf r (SetModel.odd w) := by rw [h2 _ (odd_mem hw)]; exact h7
    have h9 := (h4.cf (DgF.refl F _)).jn (DgF.refl F (SetModel.odd w))
    rwa [← h8, jn_evn_odd hw] at h9
  second σ hσ := by
    obtain ⟨f, hf, h1⟩ := exists_isCts_of_strategy isHalf_dbl isHalf_succ_dbl (E := omega \ evs) hσ
      (fun k hk h => (mem_sdiff.1 h).2 (dbl_mem_evs hk)) fun n hn h => by
        by_contra hcon
        exact h (mem_sdiff.2 ⟨hn, fun h1 => hcon ((mem_evs_iff hn).1 h1)⟩)
    obtain ⟨r, hr, h2⟩ := exists_code_cts hf
    refine ⟨r, hr, fun w hw h3 h4 => ?_⟩
    obtain ⟨w', hw', h5, h6, h7⟩ := h1 _ (evn_mem hw)
    obtain rfl := h3.eq_of_evn h5 hw (mem_Rl.2 hw') (Eq.symm h6)
    have h8 : SetModel.odd w = SetModel.cf r (SetModel.evn w) := by rw [h2 _ (evn_mem hw)]; exact h7
    have h9 := (DgF.refl F (SetModel.evn w)).jn (h4.cf (DgF.refl F _))
    rwa [← h8, jn_evn_odd hw] at h9

end Degree

/-! ### The normal measure -/

/-- The function `F` uniformizes the relation of the Coding Lemma for the map `π` of the reals to
`l`: from a real `r` and a code `c` it finds a member of the set with the code `c` at the value
`app π r`, if there is one. -/
def IsUnifC (l π F : V) : Prop := ∀ r c, r ∈ Rl V → c ∈ Rl V → app π r ∈ l →
  (∃ q, q ∈ Uc (fib (Rl V) π (app π r)) (abv (Rl V) π (app π r)) c) →
    app F (jn r c) ∈ Uc (fib (Rl V) π (app π r)) (abv (Rl V) π (app π r)) c

/-- The set of the values of `π` at the reals below `z`. -/
noncomputable def aS (l π F z : V) : V := sep l fun ξ => ∃ r, r ∈ Rl V ∧ DgF F r z ∧ app π r = ξ

@[defn] protected theorem DT.aS {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => aS (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.aS; prove_def

section Measure

variable {l π F z z' ξ : V}

theorem mem_aS : ξ ∈ aS l π F z ↔ ξ ∈ l ∧ ∃ r, r ∈ Rl V ∧ DgF F r z ∧ app π r = ξ := mem_sep

theorem aS_subset (l π F z : V) : aS l π F z ⊆ l := fun _ h => (mem_aS.1 h).1

theorem aS_leC_omega (l π F z : V) : aS l π F z ≼ᶜ omega :=
  leC_of_surj_ord isOrd_omega (F := fun t => app π (tvF F z t)) fun ξ hξ => by
    obtain ⟨-, r, -, ⟨t, ht, rfl⟩, rfl⟩ := mem_aS.1 hξ
    exact ⟨t, ht, rfl⟩

theorem aS_mono (h : DgF F z z') : aS l π F z ⊆ aS l π F z' := fun _ hξ =>
  let ⟨h1, r, hr, h2, h3⟩ := mem_aS.1 hξ
  mem_aS.2 ⟨h1, r, hr, h2.trans h, h3⟩

theorem aS_congr (h : DgF F z z') (h' : DgF F z' z) : aS l π F z = aS l π F z' :=
  Subset.antisymm (aS_mono h) (aS_mono h')

theorem aS_nonempty (hπ : IsFunc π (Rl V) l) (hz : z ∈ Rl V) : ∃ ξ, ξ ∈ aS l π F z :=
  ⟨_, mem_aS.2 ⟨hπ.app_mem hz, z, hz, DgF.refl F z, rfl⟩⟩

theorem cn_mem_aS (hs : ∀ ξ, ξ ∈ l → ∃ r, r ∈ Rl V ∧ app π r = ξ) (hξ : ξ ∈ l) :
    Cn (DgF F) fun z => ξ ∈ aS l π F z := by
  obtain ⟨r, hr, rfl⟩ := hs ξ hξ
  exact ⟨r, hr, fun z _ h => mem_aS.2 ⟨hξ, r, hr, h, rfl⟩⟩

/-- **Normality of the cone measure.** -/
theorem _root_.SetModel.AD.cn_normal (h : AD V) (hl : IsOrd l) (hF : IsUnifC l π F) {g : V → V}
    (hg : Cn (DgF F) fun z => g z ∈ aS l π F z)
    (hinv : ∀ x y, x ∈ Rl V → y ∈ Rl V → DgF F x y → DgF F y x → g x = g y)
    (hd : DT fun c : Fin 1 → V => g (c 0) := by prove_def) : ∃ ξ, ξ ∈ l ∧ Cn (DgF F) fun z => g z = ξ := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => g (f c) :=
    fun h => hd.subst (t := fun _ => _) fun _ => h
  have hD := isDegree_DgF F
  by_contra hcon
  have h1 : ∀ ξ, ξ ∈ l → ∃ b, b ∈ Rl V ∧ ∀ z, z ∈ Rl V → DgF F b z → g z ≠ ξ := fun ξ hξ =>
    (Cn.dich h hD (P := fun z => g z = ξ) fun x y hx hy hxy hyx h2 =>
      (hinv x y hx hy hxy hyx).symm.trans h2).resolve_left fun h2 => hcon ⟨ξ, hξ, h2⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = sep (Rl V) fun p => ∀ z, z ∈ Rl V → DgF F (odd p) z → g z ≠ app π (evn p) := ⟨_, rfl⟩
  have hZm : ∀ p, p ∈ Z ↔ p ∈ Rl V ∧ ∀ z, z ∈ Rl V → DgF F (odd p) z → g z ≠ app π (evn p) := fun p => by
    rw [hZ, mem_sep]
  obtain ⟨c, hc, h2⟩ := h.coding (π := π) (Subset.refl (Rl V)) hl (Z := Z) fun p hp => ((hZm p).1 hp).1
  obtain ⟨z, hz, h3, h4⟩ := Cn.exists hD (hg.and hD (cn_cone hc))
  obtain ⟨hξ, r, hr, h5, h6⟩ := mem_aS.1 h3
  have h7 : app π r ∈ l := h6 ▸ hξ
  obtain ⟨b, hb, h8⟩ := h1 _ h7
  have h9 := hF r c hr hc h7 ((h2 _ h7).2 ⟨jn r b, (hZm _).2 ⟨jn_mem hr hb, by
    rwa [evn_jn hr hb, odd_jn hr hb]⟩, mem_fib.2 ⟨by rwa [evn_jn hr hb], by rw [evn_jn hr hb]⟩⟩)
  obtain ⟨h10, h11⟩ := (h2 _ h7).1 _ h9
  exact ((hZm _).1 h10).2 z hz (h5.jn h4).app.odd (h6.symm.trans (mem_fib.1 h11).2.symm)

end Measure

/-! ### Integration of the canonical strategies -/

theorem isFunc_of_subset {A B C f : V} (h : IsFunc f A B) (hBC : B ⊆ C) : IsFunc f A C :=
  h.isFn.isFunc fun _ ha => hBC _ (h.app_mem ha)

theorem IsRefNorm.mono_set {M l P Φ : V} (h : IsRefNorm l P Φ) (hM : M ⊆ l) : IsRefNorm M P Φ := by
  have hf : funcs omega M ⊆ funcs omega l := fun x hx => mem_funcs.2 (isFunc_of_subset (mem_funcs.1 hx) hM)
  exact ⟨fun i x hi hx => h.isOrd i x hi (hf x hx), fun i j x y hi hj hij hx hy =>
    h.mono i j x y hi hj hij (hf x hx) (hf y hy), fun B p hB hp => h.lim B p (isFunc_of_subset hB hf) (hf p hp)⟩

section Integral

variable {l π F E P Φ : V}

/-- **Integration.** If a player wins the game on `aS l π F z` for the `z` of a cone, then the
player wins the game on `l`: the canonical strategies agree on cones. -/
theorem _root_.SetModel.AD.exists_wins_of_cn (h : AD V) (hl : IsOrd l)
    (hs : ∀ ξ, ξ ∈ l → ∃ r, r ∈ Rl V ∧ app π r = ξ) (hF : IsUnifC l π F) (hN : IsRefNorm l P Φ)
    (hw : Cn (DgF F) fun z => ∃ σ, Wins (aS l π F z) σ E P) : ∃ σ, Wins l σ E P := by
  have hD := isDegree_DgF F
  have hw' : Cn (DgF F) fun z => Wins (aS l π F z) (stM (aS l π F z) E P Φ) E P :=
    hw.mono fun z _ ⟨σ, hσ⟩ => h.wins_stM (aS_leC_omega l π F z) hl (aS_subset l π F z)
      (hN.mono_set (aS_subset l π F z)) hσ
  -- finite sequences belong to the small sets
  have hfin : ∀ {u k}, k ∈ (omega : V) → k ⊆ omega → IsFunc u k l →
      Cn (DgF F) fun z => u ∈ FinSeq (aS l π F z) := fun {u k} hk _ hu => by
    have h1 : Cn (DgF F) fun z => ∀ i, i ∈ (omega : V) → i ∈ k → app u i ∈ aS l π F z :=
      Cn.all h hD (P := fun i z => i ∈ k → app u i ∈ aS l π F z) fun i _ => by
        by_cases hik : i ∈ k
        · exact (cn_mem_aS hs (hu.app_mem hik)).mono fun _ _ h _ => h
        · exact .of_forall fun _ _ h => (hik h).elim
    exact h1.mono fun z _ h2 => mem_FinSeq.2 ⟨k, hk, hu.isFn.isFunc fun i hi => h2 i (mem_omega_subset hk i hi) hi⟩
  have hval : ∀ u, u ∈ FinSeq l → ∃ ξ, ξ ∈ l ∧ Cn (DgF F) fun z => app (stM (aS l π F z) E P Φ) u = ξ :=
      fun u hu => by
    obtain ⟨k, hk, hu⟩ := mem_FinSeq.1 hu
    exact h.cn_normal hl hF (g := fun z => app (stM (aS l π F z) E P Φ) u)
      ((hw'.and hD (hfin hk (mem_omega_subset hk) hu)).mono fun z _ h1 => h1.1.1.app_mem h1.2)
      fun x y _ _ hxy hyx => by
        rw [aS_congr hxy hyx]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = lam (FinSeq l) fun u =>
    lst fun ξ => ξ ∈ l ∧ Cn (DgF F) fun z => app (stM (aS l π F z) E P Φ) u = ξ := ⟨_, rfl⟩
  have hσu : ∀ u, u ∈ FinSeq l → app σ u ∈ l ∧ Cn (DgF F) fun z => app (stM (aS l π F z) E P Φ) u = app σ u :=
      fun u hu => by
    obtain ⟨ξ, hξ, h1⟩ := hval u hu
    rw [hσ, app_lam hu]
    exact (lst_spec (P := fun ξ => ξ ∈ l ∧ Cn (DgF F) fun z => app (stM (aS l π F z) E P Φ) u = ξ)
      (hl.mem hξ) ⟨hξ, h1⟩).2.1
  refine ⟨σ, IsFn.isFunc (hσ ▸ isFn_lam _) fun u hu => (hσu u hu).1, fun p hp hfol => ?_⟩
  have h1 : Cn (DgF F) fun z => ∀ k, k ∈ (omega : V) → app p k ∈ aS l π F z ∧
      (k ∈ E → app p k = app (stM (aS l π F z) E P Φ) (rst p k)) :=
    Cn.all h hD (P := fun k z => app p k ∈ aS l π F z ∧ (k ∈ E → app p k = app (stM (aS l π F z) E P Φ) (rst p k)))
      fun k hk => ((cn_mem_aS hs (hp.app_mem hk)).and hD (hσu _ (hp.rst_mem_FinSeq hk)).2).mono fun z _ h2 =>
        ⟨h2.1, fun hE => (hfol k hk hE).trans h2.2.symm⟩
  obtain ⟨z, -, h2, h3⟩ := Cn.exists hD (hw'.and hD h1)
  exact h2.2 p (hp.isFn.isFunc fun k hk => (h3 k hk).1) fun k hk hE => (h3 k hk).2 hE

/-- **Determinacy of games on an ordinal** under AD, for a payoff `P` such that `P` and its
complement have norms as in `IsRefNorm`. -/
theorem _root_.SetModel.AD.isDet_of_isRefNorm (h : AD V) (hl : IsOrd l) (hπ : IsFunc π (Rl V) l)
    (hs : ∀ ξ, ξ ∈ l → ∃ r, r ∈ Rl V ∧ app π r = ξ) (hF : IsUnifC l π F) (hN : IsRefNorm l P Φ) {Φ' : V}
    (hN' : IsRefNorm l (funcs omega l \ P) Φ') : IsDet l evs P := by
  have hD := isDegree_DgF F
  rcases Cn.dich h hD (P := fun z => ∃ σ, Wins (aS l π F z) σ evs P) (fun x y _ _ hxy hyx h1 => by
    rwa [← aS_congr hxy hyx]) with h1 | h1
  · exact .inl (h.exists_wins_of_cn hl hs hF hN h1)
  · refine .inr (h.exists_wins_of_cn hl hs hF hN' (h1.mono fun z hz h2 => ?_))
    obtain ⟨σ, hσ, h3⟩ := (h.isDet_of_leC_omega (aS_leC_omega l π F z) (aS_nonempty hπ hz)).resolve_left h2
    exact ⟨σ, hσ, fun x hx hfol => mem_sdiff.2 ⟨mem_funcs.2 (isFunc_of_subset hx (aS_subset l π F z)),
      (mem_sdiff.1 (h3 x hx hfol)).2⟩⟩

end Integral

end DerivedModel
