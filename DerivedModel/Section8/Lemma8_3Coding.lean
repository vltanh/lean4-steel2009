module

public import DerivedModel.Section8.Lemma8_3Formulas

/-!
# Transitive sets coded by sets of reals

A set of reals of the form `{x : ∃ C ⊆ ℝ, L(C, ℝ) ⊨ Q(x)}`, for a `Σ₁` relation `Q`, is `Σ²₁`: a set
`D` of reals codes a transitive set that is an image of the reals and in which the relation has a
witness.

* `SetCode D`: the relation `jn x y ∈ D` between the reals is well-founded, and the reals `cnum m`
  and `crl y` code the natural number `m` and the real `y`. By dependent choice for the reals such a
  relation collapses to a transitive set that contains the reals (`SetCode.exists_isCollE`), and
  every transitive set that is an image of the reals and contains them has a code
  (`exists_setCode`).
* `Wit χ D b x`: the set `D` codes a transitive set in which the formula `χ` is true at the reals
  `x`, the set of reals that the real `b` codes, and the set of all reals. `Wit.qIn` and
  `QIn.exists_wit`: soundness and completeness, for the models `L(C, ℝ)`.
* `exists_formula_of_s1`: the formula over the hereditarily countable sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {D N f b B r : V}

/-- The relation `jn x y ∈ D` between the reals has no descending sequence and only depends on the
elements of the sets that are coded, and the reals `cnum m` and `crl y` code the natural number `m`
and the real `y`. -/
def SetCode (D : V) : Prop :=
  (¬ ∃ z, z ∈ Rl V ∧ ∀ m, m ∈ (omega : V) → jn (sc z (succ m)) (sc z m) ∈ D) ∧
  (∀ a, a ∈ Rl V → ∀ a', a' ∈ Rl V → ∀ b, b ∈ Rl V → EqE D a a' → jn a b ∈ D → jn a' b ∈ D) ∧
  (∀ a, a ∈ Rl V → jn a (cnum ∅) ∉ D) ∧
  (∀ m, m ∈ (omega : V) →
    ∀ a, a ∈ Rl V → (jn a (cnum (succ m)) ∈ D ↔ jn a (cnum m) ∈ D ∨ EqE D a (cnum m))) ∧
    (∀ m, m ∈ (omega : V) → ∀ k, k ∈ (omega : V) → ∃ a, a ∈ Rl V ∧ OpE D a (cnum m) (cnum k)) ∧
      ∀ y, y ∈ Rl V → ∀ a,
        a ∈ Rl V → (jn a (crl y) ∈ D ↔ ∃ m, m ∈ (omega : V) ∧ OpE D a (cnum m) (cnum (app y m)))

/-- **Collapse of a code.** By dependent choice for the reals, the relation of a set `D` with
`SetCode D` collapses to membership in a transitive set, and the collapse has the prescribed values.
-/
theorem SetCode.exists_isCollE (h : SetCode D) (hdc : DCon (Rl V)) :
    ∃ N f, IsCollE D N f ∧ (∀ m, m ∈ (omega : V) → app f (cnum m) = m) ∧
      ∀ y, y ∈ Rl V → app f (crl y) = y := by
  obtain ⟨h1, h2, h3', h4', h5', h6'⟩ := h
  obtain ⟨c, hc⟩ := exists_collapse (S := Rl V) (R := fun a b => jn a b ∈ D)
      (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    -- outside `B` the relation is total for trivial reasons
    let R : V := sep (prod (Rl V) (Rl V)) fun p => ∃ a b, p = opair a b ∧ b ∈ B ∧
      (a ∈ B → jn b a ∈ D)
    have hR : ∀ a b, a ∈ Rl V → b ∈ Rl V → (opair a b ∈ R ↔ b ∈ B ∧ (a ∈ B → jn b a ∈ D)) :=
      fun a b ha hb => (mem_sep).trans ⟨fun ⟨_, a', b', h, h'⟩ => by
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h; exact h', fun h =>
          ⟨opair_mem_prod.2 ⟨ha, hb⟩, a, b, rfl, h⟩⟩
    obtain ⟨g, hg, hg0, h3⟩ := hdc R x₀ (hB _ hx₀) fun a ha => by
      by_cases haB : a ∈ B
      · obtain ⟨b, hb, hb'⟩ := hcon a haB
        exact ⟨b, hB _ hb, (hR a b ha (hB _ hb)).2 ⟨hb, fun _ => hb'⟩⟩
      · exact ⟨x₀, hB _ hx₀, (hR a x₀ ha (hB _ hx₀)).2 ⟨hx₀, fun h => absurd h haB⟩⟩
    have h4 : ∀ m, m ∈ (omega : V) → app g m ∈ B := fun m hm => by
      refine omega_induction (P := fun m => app g m ∈ B) (by prove_def) (hg0 ▸ hx₀)
        (fun m hm _ => ?_) hm
      exact ((hR _ _ (hg.app_mem hm) (hg.app_mem (succ_mem_omega hm))).1 (h3 m hm)).1
    obtain ⟨z, hz, h5⟩ := exists_sc hg
    refine h1 ⟨z, hz, fun m hm => ?_⟩
    rw [h5 _ (succ_mem_omega hm), h5 _ hm]
    exact ((hR _ _ (hg.app_mem hm) (hg.app_mem (succ_mem_omega hm))).1 (h3 m hm)).2 (h4 m hm)
  have h3 : ∀ u a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u → EqE D a b := fun u => by
    refine mem_induction (P := fun u =>
      ∀ a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u → EqE D a b) (by prove_def)
      (fun u ih a b ha hb hau hbu => ?_) u
    have key : ∀ a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u →
        ∀ d, d ∈ Rl V → jn d a ∈ D → jn d b ∈ D := fun a b ha hb hau hbu d hd h4 => by
      have h5 : app c d ∈ u := hau ▸ (hc a ha _).2 ⟨d, hd, h4, rfl⟩
      obtain ⟨d', hd', h6, h7⟩ := (hc b hb _).1 (hbu ▸ h5)
      exact h2 d' hd' d hd b hb (ih _ h5 d' d hd' hd h7.symm rfl) h6
    exact fun d hd => ⟨key a b ha hb hau hbu d hd, key b a hb ha hbu hau d hd⟩
  have hf : IsCollE D (repl (Rl V) (app c)) c := by
    refine ⟨fun y hy z hz => ?_, fun a ha => mem_repl_of_mem ha,
      fun y hy => ?_, fun a b ha hb => ⟨fun h4 => (hc b hb _).2 ⟨a, ha, h4, rfl⟩, fun h4 => ?_⟩⟩
    · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
      obtain ⟨b, hb, -, rfl⟩ := (hc a ha z).1 hz
      exact mem_repl_of_mem hb
    · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
      exact ⟨a, ha, rfl⟩
    · obtain ⟨d, hd, h5, h6⟩ := (hc b hb _).1 h4
      exact h2 d hd a ha b hb (h3 _ d a hd ha rfl h6) h5
  have hn := fun m hm => hf.app_cnum h3' h4' (m := m) hm
  exact ⟨_, _, hf, hn, fun y hy => hf.app_crl hn h5' h6' hy⟩

/-- The clauses of `SetCode` hold for the relation of a map of the reals onto a transitive set that
has the prescribed values. -/
theorem _root_.SetModel.IsCollE.setCode (h : IsCollE D N f)
    (h1 : ∀ m, m ∈ (omega : V) → app f (cnum m) = m) (h2 : ∀ y, y ∈ Rl V → app f (crl y) = y) :
    SetCode D := by
  have h7 : ∀ {a m k : V}, a ∈ Rl V → m ∈ (omega : V) → k ∈ (omega : V) →
      (OpE D a (cnum m) (cnum k) ↔ app f a = opair m k) := fun ha hm hk => by
    rw [h.opE_iff ha (cnum_mem hm) (cnum_mem hk), h1 _ hm, h1 _ hk]
  have hRN : Rl V ⊆ N := fun y hy => h2 y hy ▸ h.mem _ (crl_mem hy)
  refine ⟨fun ⟨z, hz, h3⟩ => ?_, fun a ha a' ha' b hb h3 h4 => ?_, fun a ha h3 => ?_,
    fun m hm a ha => ?_, fun m hm k hk => ?_, fun y hy a ha => ?_⟩
  · refine not_descending (c := f) (f := lam omega (sc z)) fun m hm => ?_
    rw [app_lam (succ_mem_omega hm), app_lam hm]
    exact (h.iff _ _ (sc_mem hz (succ_mem_omega hm)) (sc_mem hz hm)).1 (h3 m hm)
  · rw [h.iff a' b ha' hb, ← (h.eqE_iff ha ha').1 h3]; exact (h.iff a b ha hb).1 h4
  · have := (h.iff _ _ ha (cnum_mem empty_mem_omega)).1 h3
    rw [h1 _ empty_mem_omega] at this; exact notMem_empty _ this
  · rw [h.iff _ _ ha (cnum_mem (succ_mem_omega hm)), h.iff _ _ ha (cnum_mem hm),
      h.eqE_iff ha (cnum_mem hm), h1 _ (succ_mem_omega hm), h1 _ hm, mem_succ]
  · have h3 : IsFunc (lam omega fun _ : V => k) omega omega :=
      (isFn_lam _).isFunc fun i hi => by rwa [app_lam hi]
    have h4 : opair m k ∈ N := h.trans _ (hRN _ (mem_Rl.2 h3)) _ ((mem_lam).2 ⟨m, hm, rfl⟩)
    obtain ⟨a, ha, h5⟩ := h.surj _ h4
    exact ⟨a, ha, (h7 ha hm hk).2 h5⟩
  · have hy' := mem_Rl.1 hy
    rw [h.iff _ _ ha (crl_mem hy), h2 y hy, hy'.isFn.mem_iff]
    exact exists_congr fun m => and_congr_right fun hm => (h7 ha hm (hy'.app_mem hm)).symm

/-- **Existence of codes.** A transitive set that is an image of the reals and contains them is the
collapse of a set `D` of reals with `SetCode D`. -/
theorem exists_setCode (hN : IsTrans N) (hNR : IsImR N) (hR : Rl V ⊆ N) :
    ∃ D f, D ⊆ Rl V ∧ SetCode D ∧ IsCollE D N f ∧ ∀ y, y ∈ Rl V → app f (crl y) = y := by
  classical
  obtain ⟨f₀, hf₀, hf₀'⟩ := hNR
  let F : V → V := fun w => if tg w = ∅ then odd w else if tg w = succ ∅ then app (odd w) ∅
    else app f₀ (odd w)
  have hF : ∀ {m : ℕ} {g : (Fin m → V) → V}, DT g → DT fun c => F (g c) :=
    fun hg => .ite (by prove_def) (by prove_def) (.ite (by prove_def) (by prove_def) (by prove_def))
  have h01 : (succ ∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h02 : (succ (succ ∅) : V) ∈ (omega : V) := succ_mem_omega h01
  have happ : ∀ {w}, w ∈ Rl V → app (lam (Rl V) F) w = F w := fun hw => app_lam hw
  -- the numbers are in `N`
  have hωN : ∀ m, m ∈ (omega : V) → m ∈ N := fun m hm => by
    have h3 : IsFunc (lam omega fun _ : V => m) omega omega :=
      (isFn_lam _).isFunc fun i hi => by rwa [app_lam hi]
    have h4 : opair m m ∈ N := hN _ (hR _ (mem_Rl.2 h3)) _ ((mem_lam).2 ⟨m, hm, rfl⟩)
    exact hN _ (hN _ h4 (upair m m) (by simp [opair])) m (by simp)
  have hfn : ∀ m, m ∈ (omega : V) → app (lam (Rl V) F) (cnum m) = m := fun m hm => by
    rw [happ (cnum_mem hm)]
    simp only [F, cnum, tg_mk h01 (cstR_mem hm), odd_mk h01 (cstR_mem hm),
      ite_eq_right (succ_ne_empty (∅ : V)), ite_eq_left, app_cstR empty_mem_omega]
  have hfr : ∀ y, y ∈ Rl V → app (lam (Rl V) F) (crl y) = y := fun y hy => by
    rw [happ (crl_mem hy)]
    simp only [F, crl, tg_mk empty_mem_omega hy, odd_mk empty_mem_omega hy, ite_eq_left]
  have hE : ∀ w, w ∈ sep (Rl V) (fun w => app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w)) ↔
      w ∈ Rl V ∧ app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w) :=
    fun w => mem_sep
  have h : IsCollE (sep (Rl V) fun w => app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w)) N
      (lam (Rl V) F) := by
    refine ⟨hN, fun w hw => ?_, fun y hy => ?_, fun a b ha hb => ?_⟩
    · rw [happ hw]
      by_cases h3 : tg w = ∅
      · simp only [F, ite_eq_left h3]; exact hR _ (odd_mem hw)
      · by_cases h4 : tg w = succ ∅
        · simp only [F, ite_eq_right h3, ite_eq_left h4]
          exact hωN _ ((mem_Rl.1 (odd_mem hw)).app_mem empty_mem_omega)
        · simp only [F, ite_eq_right h3, ite_eq_right h4]
          exact hf₀.app_mem (odd_mem hw)
    · obtain ⟨r, hr, rfl⟩ := hf₀' y hy
      refine ⟨mk (succ (succ ∅)) r, mk_mem h02 hr, ?_⟩
      rw [happ (mk_mem h02 hr)]
      simp only [F, tg_mk h02 hr, odd_mk h02 hr, ite_eq_right (succ_ne_empty (succ (∅ : V))),
        ite_eq_right fun h : succ (succ (∅ : V)) = succ ∅ => succ_ne_empty _ (succ_inj h)]
    · rw [hE, evn_jn ha hb, odd_jn ha hb]
      exact and_iff_right (jn_mem ha hb)
  exact ⟨_, _, fun w hw => ((hE w).1 hw).1, h.setCode hfn hfr, h, hfr⟩

end Codes

section Witness

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {D N f b B r : V} {x : Fin n → V}

/-- The set of the reals `y` such that `crl y` is below `b` in the relation of `D`. -/
noncomputable def cset (D b : V) : V := sep (Rl V) fun y => jn (crl y) b ∈ D

theorem mem_cset {y : V} : y ∈ cset D b ↔ y ∈ Rl V ∧ jn (crl y) b ∈ D := mem_sep

theorem cset_subset : cset D b ⊆ Rl V := fun _ h => (mem_cset.1 h).1

/-- The elements of the set that `b` codes are reals. -/
def OnlyReals (D b : V) : Prop :=
  ∀ d, d ∈ Rl V → jn d b ∈ D → ∃ y, y ∈ Rl V ∧ EqE D d (crl y)

/-- The value of a real that codes only reals. -/
theorem OnlyReals.app_eq (h : OnlyReals D b) (hf : IsCollE D N f) (hr : ∀ y, y ∈ Rl V →
    app f (crl y) = y)
    (hb : b ∈ Rl V) : app f b = cset D b := by
  refine SetModel.ext fun y => ?_
  rw [hf.mem_iff hb, mem_cset]
  constructor
  · rintro ⟨d, hd, h1, rfl⟩
    obtain ⟨y, hy, h2⟩ := h d hd h1
    have h3 : app f d = y := ((hf.eqE_iff hd (crl_mem hy)).1 h2).trans (hr y hy)
    exact ⟨h3 ▸ hy, (hf.iff _ _ (crl_mem (h3 ▸ hy)) hb).2 (by
      rw [hr _ (h3 ▸ hy)]; exact (hf.iff _ _ hd hb).1 h1)⟩
  · rintro ⟨hy, h1⟩
    exact ⟨_, crl_mem hy, h1, (hr y hy).symm⟩

theorem _root_.SetModel.IsCollE.onlyReals (hf : IsCollE D N f)
    (hr : ∀ y, y ∈ Rl V → app f (crl y) = y) (hb : b ∈ Rl V) (h : app f b ⊆ Rl V) : OnlyReals D b :=
  fun _ hd h1 =>
    have h2 := h _ ((hf.iff _ _ hd hb).1 h1)
    ⟨_, h2, (hf.eqE_iff hd (crl_mem h2)).2 (hr _ h2).symm⟩

/-- The set `D` of reals codes a transitive set in which the formula `χ` is true at the reals `x`,
the set of reals that `b` codes, and the set of all reals. -/
def Wit (χ : L.BoundedFormula Empty (n + 2)) (D b : V) (x : Fin n → V) : Prop :=
  SetCode D ∧ OnlyReals D b ∧ ∃ r, r ∈ Rl V ∧ (OnlyReals D r ∧ ∀ y, y ∈ Rl V → jn (crl y) r ∈ D) ∧
    (RF.tr χ).Real D (Fin.snoc (Fin.snoc (fun i => crl (x i)) b : Fin (n + 1) → V) r : Fin
      (n + 2) → V)

/-- **Soundness.** The set that `D` codes is transitive, contains the parameters, and satisfies `χ`.
-/
theorem Wit.sound {χ : L.BoundedFormula Empty (n + 2)} (h : Wit χ D b x) (hdc : DCon (Rl V))
    (hb : b ∈ Rl V) (hx : ∀ i, x i ∈ Rl V) : ∃ N, IsTrans N ∧
      (∀ i, (Fin.snoc (Fin.snoc x (cset D b) : Fin (n + 1) → V) (Rl V) : Fin (n + 2) → V) i ∈ N) ∧
      RIn N χ (Fin.snoc (Fin.snoc x (cset D b) : Fin (n + 1) → V) (Rl V) : Fin (n + 2) → V) := by
  obtain ⟨h1, h2, r, hr, ⟨h3, h4⟩, h5⟩ := h
  obtain ⟨N, f, hf, -, hfr⟩ := h1.exists_isCollE hdc
  have hrR : app f r = Rl V := (h3.app_eq hf hfr hr).trans
    (SetModel.ext fun y => mem_cset.trans (and_iff_left_of_imp (h4 y)))
  have hc : ∀ i, (Fin.snoc (Fin.snoc (fun i => crl (x i)) b : Fin (n + 1) → V) r : Fin
    (n + 2) → V) i ∈
      Rl V := Fin.lastCases (by simpa using hr) (Fin.lastCases (by simpa using hb) fun i => by
        simpa using crl_mem (hx i))
  have hfc : (fun i => app f ((Fin.snoc (Fin.snoc (fun i => crl (x i)) b : Fin (n + 1) → V) r :
      Fin (n + 2) → V) i)) = Fin.snoc (Fin.snoc x (cset D b) : Fin (n + 1) → V) (Rl V) :=
    funext (Fin.lastCases (by simpa using hrR) (Fin.lastCases (by simpa using h2.app_eq hf hfr hb)
      fun i => by simpa using hfr _ (hx i)))
  exact ⟨N, hf.trans, fun i => hfc ▸ hf.mem _ (hc i), hfc ▸ (hf.real_tr χ hc).1 h5⟩

/-- **Completeness.** A transitive set that is an image of the reals and satisfies `χ` has a code.
-/
theorem exists_wit {χ : L.BoundedFormula Empty (n + 2)} (hN : IsTrans N) (hNR : IsImR N)
    (hR : Rl V ⊆ N) (hR' : Rl V ∈ N) (hB : B ⊆ Rl V) (hBN : B ∈ N) (hx : ∀ i, x i ∈ Rl V)
    (h : RIn N χ (Fin.snoc (Fin.snoc x B : Fin (n + 1) → V) (Rl V) : Fin (n + 2) → V)) :
    ∃ D b, D ⊆ Rl V ∧ b ∈ Rl V ∧ cset D b = B ∧ Wit χ D b x := by
  obtain ⟨D, f, hD, hDc, hf, hfr⟩ := exists_setCode hN hNR hR
  obtain ⟨b, hb, hfb⟩ := hf.surj B hBN
  obtain ⟨r, hr, hfR⟩ := hf.surj _ hR'
  have h1 : OnlyReals D b := hf.onlyReals hfr hb (hfb ▸ hB)
  have h2 : OnlyReals D r := hf.onlyReals hfr hr (hfR ▸ Subset.refl _)
  have hc : ∀ i, (Fin.snoc (Fin.snoc (fun i => crl (x i)) b : Fin (n + 1) → V) r : Fin
    (n + 2) → V) i ∈
      Rl V := Fin.lastCases (by simpa using hr) (Fin.lastCases (by simpa using hb) fun i => by
        simpa using crl_mem (hx i))
  have hfc : (fun i => app f ((Fin.snoc (Fin.snoc (fun i => crl (x i)) b : Fin (n + 1) → V) r :
      Fin (n + 2) → V) i)) = Fin.snoc (Fin.snoc x B : Fin (n + 1) → V) (Rl V) :=
    funext (Fin.lastCases (by simpa using hfR) (Fin.lastCases (by simpa using hfb)
      fun i => by simpa using hfr _ (hx i)))
  exact ⟨D, b, hD, hb, (h1.app_eq hf hfr hb).symm.trans hfb, hDc, h1, r, hr,
    ⟨h2, fun y hy => (hf.iff _ _ (crl_mem hy) hr).2 (by rw [hfr y hy, hfR]; exact hy)⟩,
    (hf.real_tr χ hc).2 (hfc ▸ h)⟩

/-- If every set is in `L(C, ℝ)`, then a formula that is true in all transitive sets with a certain
element is true in a transitive set that is an image of the reals. The parameters are subsets of a
transitive image `T` of the reals that contains the reals. -/
theorem exists_small_over {C T : V} (hC : C ⊆ Rl V) (hL : ∀ z : V, InL (opair C (Rl V)) z)
    (hT : IsTrans T) (hTI : IsImR T) {m : ℕ} {χ : L.BoundedFormula Empty m} {c : Fin m → V}
    (hc : ∀ i, c i ⊆ T) (h : ∃ t, ∀ N, IsTrans N → (∀ i, c i ∈ N) → t ∈ N → RIn N χ c) :
    ∃ N, IsTrans N ∧ IsImR N ∧ T ⊆ N ∧ (∀ i, c i ∈ N) ∧ RIn N χ c := by
  obtain ⟨t, ht⟩ := h
  -- the parameters form an image of the reals
  obtain ⟨P, hP, hcP⟩ : ∃ P : V, IsImR P ∧ ∀ i, c i ∈ P := by
    clear ht hc
    induction m with
    | zero => exact ⟨_, isImR_Rl, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨P, hP, h1⟩ := ih (χ := ⊥) (c := Fin.init c)
      exact ⟨P ∪ upair (c (Fin.last m)) (c (Fin.last m)), hP.union (isImR_singleton _),
        Fin.lastCases (mem_union.2 (.inr (by simp))) fun i => mem_union.2 (.inl (h1 i))⟩
  obtain ⟨l, hl, htl, -⟩ := exists_add_omega (isOrd_rk (upair (opair t P) (upair T T)))
  replace htl := (mem_Vs hl.1).2 htl
  have hN := isTrans_Vs hl.1
  have h1 := hN _ htl (opair t P) (by simp)
  have h2 := hN _ htl (upair T T) (by simp)
  have h3 := hN _ h1 (upair t P) (by simp [opair])
  have htN := hN _ h3 t (by simp)
  have hPN := hN _ (hN _ h3 P (by simp))
  have hTN := hN _ (hN _ h2 T (by simp))
  obtain ⟨M, hM, hMN, hMR, hS⟩ :=
    exists_hull_of_isImR (A := C) (N := Vs l) (hTI.union hP) (fun z =>
      isODR_of_inL hC (hL z)) fun z hz =>
      (mem_union.1 hz).elim (hTN z) (hPN z)
  have hTV : TV M (Vs l) := .of_sat hMN hMR.nonempty hS
  have hTM : T ⊆ M := fun z hz => hM z (mem_union.2 (.inl hz))
  have hcol : ∀ i, col M (c i) = c i := fun i => col_eq_self hT hTM (hc i)
  have hcM : ∀ i, c i ∈ M := fun i => hM _ (mem_union.2 (.inr (hcP i)))
  refine ⟨clp M, isTrans_clp M, hMR.image (F := col M) (fun z hz => mem_clp.2 ⟨z, hz, rfl⟩)
    fun y hy => let ⟨z, hz, h⟩ := mem_clp.1 hy; ⟨z, hz, h.symm⟩, fun y hy => mem_clp.2 ⟨y, hTM y hy,
      (col_eq_self hT hTM (hT _ hy)).symm⟩, fun i => mem_clp.2 ⟨_, hcM i, (hcol i).symm⟩, ?_⟩
  have h4 := (hTV.rIn hN χ hcM).2 (ht _ hN (fun i => hPN _ (hcP i)) htN)
  rwa [show (fun i => col M (c i)) = c from funext hcol] at h4

theorem isTrans_HF_union_Rl : IsTrans (Vs (omega : V) ∪ Rl V) := fun y hy z hz =>
    mem_union.2 (.inl (by
  rcases mem_union.1 hy with hy | hy
  · exact isTrans_Vs isOrd_omega y hy z hz
  · exact Rl_subset_Vs_omega hy z hz))

/-- The form of `exists_small_over` for parameters that are reals and sets of reals. -/
theorem exists_small {C : V} (hC : C ⊆ Rl V) (hL : ∀ z : V, InL (opair C (Rl V)) z)
    {m : ℕ} {χ : L.BoundedFormula Empty m} {c : Fin m → V} (hc : ∀ i, c i ⊆ Vs omega ∪ Rl V)
    (h : ∃ t, ∀ N, IsTrans N → (∀ i, c i ∈ N) → t ∈ N → RIn N χ c) :
    ∃ N, IsTrans N ∧ IsImR N ∧ Rl V ⊆ N ∧ (∀ i, c i ∈ N) ∧ RIn N χ c :=
  let ⟨N, h1, h2, h3, h4⟩ := exists_small_over hC hL isTrans_HF_union_Rl
    (isImR_Vs_omega.union isImR_Rl) hc h
  ⟨N, h1, h2, fun y hy => h3 y (mem_union.2 (.inr hy)), h4⟩

end Witness

/-! ### `Σ²₁` formulas for `Σ₁` relations -/

section Real

variable {n : ℕ}

theorem _root_.SetModel.UR.setCode : UR fun (A : ZModel.{u}) D (_ : Fin n → A) => SetCode D := by
  unfold SetCode; prove_ur

theorem _root_.SetModel.UR.onlyReals (i : Fin n) :
    UR fun (A : ZModel.{u}) D (c : Fin n → A) => OnlyReals D (c i) := by
  unfold OnlyReals; prove_ur

/-- One real formula defines `Wit χ`. -/
theorem _root_.SetModel.UR.wit (χ : L.BoundedFormula Empty (n + 2)) :
    UR fun (A : ZModel.{u}) D (c : Fin (n + 1) → A) => Wit χ D (c (Fin.last n)) (Fin.init c) := by
  refine .and .setCode (.and (.onlyReals _) (.ex (.and (.and (.onlyReals (Fin.last _)) ?_) ?_)))
  · prove_ur
  · refine (UR.comp (P := fun A E c => (RF.tr χ).Real E c) ⟨_, fun _ _ _ _ => Iff.rfl⟩
      (θ := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, A → (Fin (n + 2) → A) → A)
        (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, A → (Fin (n + 2) → A) → A)
          (fun i _ _ c => crl (c i.castSucc.castSucc)) fun _ _ c => c (Fin.last n).castSucc)
          fun _ _ c => c (Fin.last _))
      (Fin.lastCases (by simpa using URT.var _) (Fin.lastCases
        (by simpa using URT.var _) fun i => by
        simpa using URT.crl (.var _)))).congr fun A E c _ => iff_of_eq (congrArg _ (funext ?_))
    exact Fin.lastCases (by simp) (Fin.lastCases (by simp [Fin.init]) fun i => by simp [Fin.init])

end Real

section Emb

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {n : ℕ}

/-- **`Σ₁` relations are upward absolute.** -/
theorem _root_.SetModel.S1.endEmb {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P)
    (e : EndEmb W U) {c : Fin n → W} (hc : P ⟨W⟩ c) : P ⟨U⟩ fun i => e (c i) := by
  obtain ⟨φ, -, -, h1, h2⟩ := h.exists_rIn
  obtain ⟨t, ht⟩ := h2 ⟨W⟩ c hc
  -- a transitive set with the witness and the parameters
  obtain ⟨P, hP⟩ : ∃ P : W, ∀ i, c i ∈ P := by
    clear ht hc h1 h2 φ h P
    induction n with
    | zero => exact ⟨∅, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨P, h1⟩ := ih (c := Fin.init c)
      exact ⟨P ∪ upair (c (Fin.last m)) (c (Fin.last m)),
        Fin.lastCases (mem_union.2 (.inr (by simp))) fun i => mem_union.2 (.inl (h1 i))⟩
  have h3 := ht (tc (P ∪ upair t t)) (isTrans_tc _) (fun i =>
    subset_tc _ _ (mem_union.2 (.inl (hP i))))
    (subset_tc _ _ (mem_union.2 (.inr (by simp))))
  refine h1 ⟨U⟩ (e (tc (P ∪ upair t t))) _ ?_ (fun i => e.mem_iff.2
    (subset_tc _ _ (mem_union.2 (.inl (hP i)))))
    ((e.rIn_iff φ c).2 h3)
  exact e.isTrans_iff.2 (isTrans_tc _)

variable {D b : W} {x : Fin n → W}

/-- The set of reals that a real codes is absolute between models with the same reals. -/
theorem _root_.SetModel.EndEmb.map_cset (e : EndEmb W U) (hR : e (Rl W) = Rl U) (hb : b ∈ Rl W) :
    e (cset D b) = cset (e D) (e b) := by
  rw [cset, cset, ← hR]
  refine e.map_sep fun y hy => ?_
  have h2 : e (crl y) = crl (e y) := by rw [crl, e.map_mk empty_mem_omega hy, e.map_empty]; rfl
  rw [← h2, ← e.map_jn (crl_mem hy) hb]
  exact e.mem_iff

/-- `Wit` is absolute between models with the same reals. -/
theorem _root_.SetModel.EndEmb.wit_iff (e : EndEmb W U) (hR : e (Rl W) = Rl U)
    (χ : L.BoundedFormula Empty (n + 2)) (hb : b ∈ Rl W) (hx : ∀ i, x i ∈ Rl W) :
    Wit χ (e D) (e b) (fun i => e (x i)) ↔ Wit χ D b x := by
  have hm : ∀ {y}, y ∈ Rl W → e y ∈ Rl U := fun h => hR ▸ e.mem_iff.2 h
  obtain ⟨ψ, hψ⟩ := UR.wit.{u} χ
  have h1 := hψ ⟨W⟩ D (Fin.snoc x b) (forall_snoc_mem hx hb)
  have h2 := hψ ⟨U⟩ (e D) (Fin.snoc (fun i => e (x i)) (e b))
    (forall_snoc_mem (fun i => hm (hx i)) (hm hb))
  simp only [Fin.snoc_last, Fin.init_snoc] at h1 h2
  rw [h1, h2, ← RF.real_endEmb e (fun y hy => e.exists_eq' _ _ (hR ▸ hy : y ∈ e (Rl W))) ψ]
  exact iff_of_eq (congrArg _ (funext (Fin.lastCases (by simp) fun i => by simp)))

end Emb

/-- The relation `Q` holds in the model `L(C, ℝ)` for the reals `x`, the set `B` of reals and the
set of all reals. -/
def QIn {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
    (Q : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → Prop)
    (C B : V) (x : Fin n → V) : Prop :=
  ∃ (x' : Fin n → classSub (InL (opair C (Rl V)))) (B' : classSub (InL (opair C (Rl V)))),
    (∀ i, (x' i : V) = x i) ∧ (B' : V) = B ∧
      Q ⟨classSub (InL (opair C (Rl V)))⟩ (Fin.snoc (Fin.snoc x' B' : Fin (n + 1) → _) (Rl _) :
        Fin (n + 2) → _)

section Main

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {B C D b : V} {x : Fin n → V}

/-- **Soundness.** If `Wit χ D b x`, and the truth of `χ` in a transitive set implies `Q`, then `Q`
holds in `L(D, ℝ)`. -/
theorem Wit.qIn {Q : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → Prop}
    {χ : L.BoundedFormula Empty (n + 2)}
    (hχ : ∀ (A : ZModel.{u}) (N : A) (c : Fin (n + 2) → A), IsTrans N → (∀ i, c i ∈ N) →
      RIn N χ c → Q A c)
    (hdc : DCon (Rl V)) (hb : b ∈ Rl V) (hx : ∀ i, x i ∈ Rl V) (h : Wit χ D b x) :
    QIn Q D (cset D b) x := by
  let e := InL.emb (opair D (Rl V))
  have hR : ∀ y, y ∈ Rl V → ∃ y', e y' = y := fun y hy => InL.exists_real D hy
  choose x' hx' using fun i => hR _ (hx i)
  obtain ⟨b', hb'⟩ := hR b hb
  have hRl : e (Rl _) = Rl V := InL.coe_Rl D
  have hmem : ∀ {y}, e y ∈ Rl V → y ∈ Rl _ := fun {y} h => e.mem_iff.1
    (hRl.symm ▸ h : e y ∈ e (Rl _))
  have hxm := fun i => hmem (hx' i ▸ hx i)
  have hbm := hmem (hb' ▸ hb)
  have h1 : Wit χ (InL.set D) b' x' := (e.wit_iff hRl χ hbm hxm).1 (by
    rw [hb', show (fun i => e (x' i)) = x from funext hx']; exact h)
  obtain ⟨N, hN, hc, h6⟩ := h1.sound (e.dcon_Rl hR hdc) hbm hxm
  refine ⟨x', cset (InL.set D) b', hx', ?_, hχ ⟨_⟩ N _ hN hc h6⟩
  exact (e.map_cset hRl hbm).trans (by rw [hb']; rfl)

/-- **Completeness.** If `Q` holds in `L(C, ℝ)`, and `χ` is true in the transitive sets that contain
some witness for `Q`, then some set of reals codes a transitive set in which `χ` is true. -/
theorem QIn.exists_wit {Q : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → Prop}
    {χ : L.BoundedFormula Empty (n + 2)}
    (hχ : ∀ (A : ZModel.{u}) (c : Fin (n + 2) → A), Q A c →
      ∃ t, ∀ N, IsTrans N → (∀ i, c i ∈ N) → t ∈ N → RIn N χ c)
    (hC : C ⊆ Rl V) (hB : B ⊆ Rl V) (hx : ∀ i, x i ∈ Rl V) (h : QIn Q C B x) :
    ∃ D b, D ⊆ Rl V ∧ b ∈ Rl V ∧ cset D b = B ∧ Wit χ D b x := by
  obtain ⟨x', B', hx', rfl, h⟩ := h
  let e := InL.emb (opair C (Rl V))
  have hRl : e (Rl _) = Rl V := InL.coe_Rl C
  have hmem : ∀ {y}, e y ∈ Rl V → y ∈ Rl _ := fun {y} h => e.mem_iff.1
    (hRl.symm ▸ h : e y ∈ e (Rl _))
  have hsub : ∀ {y}, e y ⊆ Rl V → y ⊆ Rl _ := fun {y} h => e.subset_iff.1
    (hRl.symm ▸ h : e y ⊆ e (Rl _))
  have hxm := fun i => hmem (hx' i ▸ hx i)
  have hBm : B' ⊆ Rl _ := hsub hB
  have hc : ∀ i, (Fin.snoc (Fin.snoc x' B' : Fin (n + 1) → _) (Rl _) : Fin (n + 2) → _) i ⊆
      Vs omega ∪ Rl _ := by
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_)
    · rw [Fin.snoc_last]; exact fun y hy => mem_union.2 (.inr hy)
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact fun y hy => mem_union.2 (.inr (hBm y hy))
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact fun y hy => mem_union.2 (.inl (Rl_subset_Vs_omega (hxm i) y hy))
  obtain ⟨N, hN, hNR, hR, hcN, h1⟩ := exists_small (C := InL.set C) (hsub hC) (InL.forall_set C)
    hc (hχ _ _ h)
  obtain ⟨D, b, hD, hb, h2, h3⟩ := DerivedModel.exists_wit hN hNR hR
    (by simpa using hcN (Fin.last _)) hBm
    (by simpa using hcN (Fin.last _).castSucc) hxm h1
  have hRl' : ∀ y, y ∈ e (Rl _) → y ∈ Rl V := fun y hy => by rwa [hRl] at hy
  refine ⟨e D, e b, fun y hy => hRl' y (e.subset_iff.2 hD y hy), hRl' _ (e.mem_iff.2 hb),
    (e.map_cset hRl hb).symm.trans
    (congrArg e h2), ?_⟩
  have h4 := (e.wit_iff hRl χ hb hxm).2 h3
  rwa [show (fun i => e (x' i)) = x from funext hx'] at h4

end Main

/-! ### Formulas over the hereditarily countable sets -/

namespace HP

variable {k n : ℕ}

/-- The set is a real. -/
theorem isReal (i : Fin n) : HP fun A (_ : Fin k → A) (c : Fin n → HC A) => (c i).1 ∈ Rl A :=
  (HP.ex (P := fun _ _ c w => w.1 = omega ∧ IsFunc (c i).1 w.1 w.1)
    (.and (.of_d0 (.isOmega ⟨Fin.last n, fun _ _ => rfl⟩)) (.isFunc i.castSucc (Fin.last n)))).congr
      fun _ _ _ => ⟨fun h => ⟨⟨omega, isHC_omega⟩, rfl, mem_Rl.1 h⟩, fun ⟨_, hw, h⟩ =>
        mem_Rl.2 (hw ▸ h)⟩

/-- A relation given by a real formula, for one of the predicates. -/
theorem exists_ur (q : Fin k) {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (h : UR P) :
    ∃ P' : ∀ A : ZModel.{u}, (Fin k → A) → (Fin n → HC A) → Prop, HP P' ∧
      ∀ (A : ZModel.{u}) (E : Fin k → A) (c : Fin n → HC A), (∀ i, (c i).1 ∈ Rl A) →
        (P' A E c ↔ P A (E q) fun i => (c i).1) := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨φ, hφ⟩ := HP.exists_real.{u} q ψ
  refine ⟨fun A E c => HCSat E φ c, ⟨φ, fun _ _ _ => Iff.rfl⟩, fun A E c hc => ?_⟩
  rw [hψ A (E q) _ hc, ← hφ A E _ hc]
  refine ⟨fun h => ⟨c, fun _ => rfl, h⟩, fun ⟨c', hc', h⟩ => ?_⟩
  obtain rfl : c' = c := funext fun i => Subtype.ext (hc' i)
  exact h

end HP

/-- **`Σ₁` relations in the models `L(C, ℝ)` are `Σ²₁`.** Let `Q` be a `Σ₁` relation, and let `p`
and `q` be two of the predicates. There is a formula `φ` over the hereditarily countable sets such
that for reals `x` and every set `B` of reals as the predicate `p` the following holds. If `φ(x)` is
true for a set `D` of reals as the predicate `q`, then `Q` holds in `L(D, ℝ)` for `x`, `B` and `ℝ`.
If `Q` holds in some `L(C, ℝ)` for `x`, `B` and `ℝ`, then `φ(x)` is true for some set `D` of reals
as the predicate `q`. -/
theorem exists_formula_of_s1 {k n : ℕ} {Q : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → Prop} (hQ : S1 Q)
    (p q : Fin k) : ∃ φ : (LP k).BoundedFormula Empty n, ∀ (A : ZModel.{u}) (B : A) (x : Fin n → A),
      DCon (Rl A) → B ⊆ Rl A → (∀ i, x i ∈ Rl A) →
        (∀ E : Fin k → A, E p = B → HCSatR E φ x → QIn Q (E q) B x) ∧
          ∀ C, C ⊆ Rl A → QIn Q C B x → ∃ D, D ⊆ Rl A ∧
            ∀ E : Fin k → A, E p = B → E q = D → HCSatR E φ x := by
  obtain ⟨χ, -, -, h1, h2⟩ := hQ.exists_rIn
  obtain ⟨P, hP, hP'⟩ := HP.exists_ur q (UR.wit.{u} χ)
  obtain ⟨R, hR, hR'⟩ := HP.exists_ur (n := n + 2) q
    (P := fun _ D c => jn (crl (c (Fin.last _))) (c (Fin.last n).castSucc) ∈ D) (by prove_ur)
  obtain ⟨φ, hφ⟩ : HP fun A (E : Fin k → A) (c : Fin n → HC A) => ∃ b : HC A, b.1 ∈ Rl A ∧
      P A E (Fin.snoc c b) ∧ ∀ y : HC A, y.1 ∈ Rl A →
        (R A E (Fin.snoc (Fin.snoc c b : Fin (n + 1) → HC A) y) ↔
        y.1 ∈ E p) :=
    .ex (.and (.isReal (Fin.last _)) (.and (hP.congr fun A E c => by simp)
      (.all (.imp (.isReal (Fin.last _))
      (.iff (hR.congr fun A E c => by simp) (.pred p (Fin.last _)))))))
  -- the meaning of the formula
  have key : ∀ (A : ZModel.{u}) (E : Fin k → A) (x : Fin n → A), E p ⊆ Rl A → (∀ i, x i ∈ Rl A) →
      (HCSatR E φ x ↔ ∃ b, b ∈ Rl A ∧ Wit χ (E q) b x ∧ cset (E q) b = E p) := by
    intro A E x hB hx
    have h3 : ∀ (c : Fin n → HC A) (b : HC A), (∀ i, (c i).1 = x i) → b.1 ∈ Rl A →
        ((P A E (Fin.snoc c b) ∧ ∀ y : HC A, y.1 ∈ Rl A →
          (R A E (Fin.snoc (Fin.snoc c b : Fin (n + 1) → HC A) y) ↔ y.1 ∈ E p)) ↔
            Wit χ (E q) b.1 x ∧ cset (E q) b.1 = E p) := by
      intro c b hc hb
      have hc' : ∀ i, (c i).1 ∈ Rl A := fun i => hc i ▸ hx i
      have h4 : ∀ i, ((Fin.snoc c b : Fin (n + 1) → HC A) i).1 ∈ Rl A :=
        Fin.lastCases (by simpa using hb) fun i => by simpa using hc' i
      refine and_congr ?_ ?_
      · rw [hP' A E _ h4]
        simp only [Fin.snoc_last]
        exact iff_of_eq (congrArg _ (funext fun i => by simp [Fin.init, hc]))
      · have h5 : ∀ y : HC A, y.1 ∈ Rl A → (R A E (Fin.snoc (Fin.snoc c b : Fin (n + 1) → HC A) y) ↔
            jn (crl y.1) b.1 ∈ E q) := fun y hy => by
          rw [hR' A E _ (Fin.lastCases (by simpa using hy) fun i => by simpa using h4 i)]
          simp
        constructor
        · intro h
          refine SetModel.ext fun y => mem_cset.trans ⟨fun ⟨hy, h6⟩ => ?_, fun h6 => ?_⟩
          · exact (h ⟨y, isHC_real hy⟩ hy).1 ((h5 ⟨y, isHC_real hy⟩ hy).2 h6)
          · have hy := hB y h6
            exact ⟨hy, (h5 ⟨y, isHC_real hy⟩ hy).1 ((h ⟨y, isHC_real hy⟩ hy).2 h6)⟩
        · intro h y hy
          rw [h5 y hy, ← h, mem_cset, and_iff_right hy]
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨b, hb, h⟩ := (hφ A E c).2 h
      exact ⟨b.1, hb, (h3 c b hc hb).1 h⟩
    · rintro ⟨b, hb, h⟩
      refine ⟨fun i => ⟨x i, isHC_real (hx i)⟩, fun _ => rfl,
        (hφ A E _).1 ⟨⟨b, isHC_real hb⟩, hb, ?_⟩⟩
      exact (h3 _ ⟨b, isHC_real hb⟩ (fun _ => rfl) hb).2 h
  refine ⟨φ, fun A B x hdc hB hx => ⟨?_, fun C hC h => ?_⟩⟩
  · rintro E rfl h
    obtain ⟨b, hb, h3, h4⟩ := (key A E x hB hx).1 h
    exact h4 ▸ h3.qIn h1 hdc hb hx
  · obtain ⟨D, b, hD, hb, h3, h4⟩ := h.exists_wit h2 hC hB hx
    refine ⟨D, hD, fun E hE hE' => (key A E x (hE ▸ hB) hx).2 ⟨b, hb, hE' ▸ h4, ?_⟩⟩
    rw [hE, hE', h3]

end DerivedModel
