module

public import DerivedModel.Section5.Theorem5_3
public import DerivedModel.Section7.Lemma7_4
public import DerivedModel.Section7.Theorem7_1Borel
public import DerivedModel.Section8.Lemma8_3Formulas

/-!
# The sets in `Hom*` in the derived model

Facts on `Hom*` for the proof of Theorem 7.1 of J. R. Steel, *The derived model theorem*. They hold for the sets
in `Hom_{<l}` of the models `V[G ↾ α]`, and pass to the derived model because the structures `(HC, ∈, A)` of
these models are elementary substructures of `(HC*, ∈, A*)` (Lemma 7.3).

* `UR.isStar_iff`: a statement with quantifiers over the reals is true of `A` in `V[G ↾ α]` if and only if it is
  true of `A*` in the derived model.
* `isDet_of_mem_Homstar`, `cDcn_of_mem_Homstar`: determinacy of the sets in `Hom*`, and dependent choice for the
  relations in `Hom*`.
* `reflectsGood_Homstar`: real formulas reflect to `Hom*`, by Corollary 7.8.
* `RScl C E`: the set `C` of reals codes a scale on `E`, with quantifiers over the reals.
* `scs_of_mem_Homstar`: the sets in `Hom*` are Suslin and co-Suslin in the derived model, by Theorem 5.3.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Real formulas and formulas over `HC` -/

section Formulas

variable {k n : ℕ}

/-- The statement that a hereditarily countable set is a real with a property given by a real formula, for one of
the predicates. -/
theorem HP.real₁ (p : Fin k) (ψ : RF 1) (j : Fin n) : HP fun A (E : Fin k → A) (c : Fin n → HC A) =>
    (c j).1 ∈ Rl A ∧ ψ.Real (E p) ![(c j).1] := by
  refine HP.congr (P := fun A E c => ∃ w : HC A, w.1 = omega ∧ IsFunc (c j).1 w.1 w.1 ∧
    DerivedModel.realH w.1 (E p) ψ fun _ => c j) (.ex (.and (.of_d0 (.isOmega ⟨Fin.last n, fun _ _ => rfl⟩))
      (.and (.isFunc j.castSucc (Fin.last n)) (.realH p ψ (Fin.last n) fun _ => j.castSucc)))) fun A E c => ?_
  have h1 : (c j).1 ∈ Rl A → (DerivedModel.realH omega (E p) ψ (fun _ => c j) ↔ ψ.Real (E p) ![(c j).1]) := fun h => by
    rw [realH_iff ψ fun _ => h]
    exact iff_of_eq (congrArg _ (funext fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi; rfl))
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨⟨omega, isHC_omega⟩, rfl, mem_Rl.1 h2, (h1 h2).2 h3⟩
  · rintro ⟨w, hw, h2, h3⟩
    rw [hw] at h2 h3
    exact ⟨mem_Rl.2 h2, (h1 (mem_Rl.2 h2)).1 h3⟩

/-- One formula expresses that the second predicate is the section with the number `i` of the first. -/
theorem exists_formula_tsec (i : ℕ) : ∃ φ : (LP 2).BoundedFormula Empty 0,
    ∀ (A : ZModel.{u}) (E : Fin 2 → A), HCSat E φ ![] ↔ ∀ x, x ∈ Rl A → (x ∈ E 1 ↔ x ∈ tsec i (E 0)) := by
  have h0 : UR fun A E (c : Fin 1 → A) => c 0 ∈ tsec i E := by prove_ur
  obtain ⟨ψ, hψ⟩ := h0
  have hψ' : ∀ {A : ZModel.{u}} {E x : A}, x ∈ Rl A → (ψ.Real E ![x] ↔ x ∈ tsec i E) := fun {A E x} hx =>
    (hψ A E ![x] fun i => by fin_cases i; exact hx).symm
  obtain ⟨φ, hφ⟩ : HP fun A (E : Fin 2 → A) (_ : Fin 0 → HC A) => ∀ x : HC A,
      ¬ (x.1 ∈ E 1 ∧ (x.1 ∈ Rl A ∧ (RF.imp ψ .falsum).Real (E 0) ![x.1])) ∧
        ¬ (¬ x.1 ∈ E 1 ∧ (x.1 ∈ Rl A ∧ ψ.Real (E 0) ![x.1])) :=
    .all (.and (.not (.and (.pred 1 (Fin.last 0)) (.real₁ 0 _ (Fin.last 0))))
      (.not (.and (.not (.pred 1 (Fin.last 0))) (.real₁ 0 _ (Fin.last 0)))))
  refine ⟨φ, fun A E => (hφ A E _).symm.trans ⟨fun h x hx => ?_, fun h x => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨h1, h2⟩ := h ⟨x, isHC_real hx⟩
    constructor
    · intro h3
      by_contra h4
      exact h1 ⟨h3, hx, fun h5 => h4 ((hψ' hx).1 h5)⟩
    · intro h3
      by_contra h4
      exact h2 ⟨h4, hx, (hψ' hx).2 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact h3 ((hψ' h2).2 ((h x.1 h2).1 h1))
  · rintro ⟨h1, h2, h3⟩
    exact h1 ((h x.1 h2).2 ((hψ' h2).1 h3))

end Formulas

/-! ### Scales that are coded by sets of reals -/

section Scales

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The set `C` of reals codes a scale on `E`, with quantifiers over the reals: the norms have no descending
sequence, and sequences of reals are given by the sections of one real. -/
def RScl (C E : W) : Prop :=
  (∀ m, m ∈ (omega : W) → ∀ a, a ∈ Rl W → ∀ b, b ∈ Rl W → ScLe C m a b → a ∈ E ∧ b ∈ E) ∧
  (∀ m, m ∈ (omega : W) → ∀ a, a ∈ Rl W → ∀ b, b ∈ Rl W → ∀ c, c ∈ Rl W → a ∈ E → b ∈ E → c ∈ E →
    ScLe C m a b → ScLe C m b c → ScLe C m a c) ∧
  (∀ m, m ∈ (omega : W) → ∀ a, a ∈ Rl W → ∀ b, b ∈ Rl W → a ∈ E → b ∈ E → ScLe C m a b ∨ ScLe C m b a) ∧
  (∀ m, m ∈ (omega : W) → ∀ s, s ∈ Rl W → (∀ k, k ∈ (omega : W) → sc s k ∈ E) →
    ∃ k, k ∈ (omega : W) ∧ ScLe C m (sc s k) (sc s (succ k))) ∧
  ∀ s, s ∈ Rl W → ∀ x, x ∈ Rl W → (∀ k, k ∈ (omega : W) → sc s k ∈ E) →
    (∀ k, k ∈ (omega : W) → ∃ N, N ∈ (omega : W) ∧ ∀ i, i ∈ (omega : W) → ¬ i ∈ N → app (sc s i) k = app x k) →
    (∀ m, m ∈ (omega : W) → ∃ N, N ∈ (omega : W) ∧ ∀ i, i ∈ (omega : W) → ∀ j, j ∈ (omega : W) →
      ¬ i ∈ N → ¬ j ∈ N → ScLe C m (sc s i) (sc s j)) →
    x ∈ E ∧ ∀ m, m ∈ (omega : W) → ∃ N, N ∈ (omega : W) ∧ ∀ i, i ∈ (omega : W) → ¬ i ∈ N → ScLe C m x (sc s i)

theorem UR.rScl {n : ℕ} (i j : ℕ) : UR fun A E (_ : Fin n → A) => RScl (tsec i E) (tsec j E) := by
  unfold RScl SetModel.ScLe; prove_ur

theorem notMem_omega_iff {i N : W} (hi : i ∈ (omega : W)) (hN : N ∈ (omega : W)) : ¬ i ∈ N ↔ N ⊆ i := by
  constructor
  · exact fun h => ((isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hN)).resolve_left h
  · exact fun h h1 => mem_irrefl i (h i h1)

theorem RScl.scaleOn {C E : W} (hD : DCon (Rl W)) (hC : C ⊆ Rl W) (hE : E ⊆ Rl W) (h : RScl C E) :
    ScaleOn C E := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨hC, hE, fun m a b hm ha hb => h1 m hm a ha b hb,
    fun m a b c hm ha hb hc => h2 m hm a (hE a ha) b (hE b hb) c (hE c hc) ha hb hc,
    fun m a b hm ha hb => h3 m hm a (hE a ha) b (hE b hb) ha hb, fun m X hm hX ⟨a, ha⟩ => ?_,
    fun s x hs hx hsx hev => ?_⟩
  · by_contra hcon
    have h6 : ∀ x, x ∈ X → ∃ y, y ∈ X ∧ ¬ ScLe C m x y := fun x hx => by
      by_contra h7
      exact hcon ⟨x, hx, fun b hb => by_contra fun h8 => h7 ⟨b, hb, h8⟩⟩
    obtain ⟨f, hf, -, h7⟩ := (hD.sub fun x hx => hE x (hX x hx)).exists_seq (R := fun x y => ¬ ScLe C m x y) ha h6
      (by prove_def)
    obtain ⟨s, hs, h8⟩ := exists_sc (hf.isFn.isFunc fun k hk => hE _ (hX _ (hf.app_mem hk)))
    obtain ⟨k, hk, h9⟩ := h4 m hm s hs fun k hk => h8 k hk ▸ hX _ (hf.app_mem hk)
    rw [h8 k hk, h8 _ (succ_mem_omega hk)] at h9
    exact h7 k hk h9
  · obtain ⟨z, hz, h6⟩ := exists_sc (hs.isFn.isFunc fun k hk => hE _ (hs.app_mem hk))
    obtain ⟨h7, h8⟩ := h5 z hz x hx (fun k hk => h6 k hk ▸ hs.app_mem hk) (fun k hk => by
      obtain ⟨N, hN, h7⟩ := hsx k hk
      exact ⟨N, hN, fun i hi hiN => by rw [h6 i hi]; exact h7 i hi ((notMem_omega_iff hi hN).1 hiN)⟩) (fun m hm => by
      obtain ⟨N, hN, h7⟩ := hev m hm
      exact ⟨N, hN, fun i hi j hj hiN hjN => by
        rw [h6 i hi, h6 j hj]
        exact h7 i j hi hj ((notMem_omega_iff hi hN).1 hiN) ((notMem_omega_iff hj hN).1 hjN)⟩)
    refine ⟨h7, fun m hm => ?_⟩
    obtain ⟨N, hN, h9⟩ := h8 m hm
    exact ⟨N, hN, fun i hi hiN => by rw [← h6 i hi]; exact h9 i hi ((notMem_omega_iff hi hN).2 hiN)⟩

/-- The relation of a scale, as a set of reals. -/
theorem scLe_scaleRel {ψ A m a b : W} (hm : m ∈ (omega : W)) (ha : a ∈ Rl W) (hb : b ∈ Rl W) :
    ScLe (scaleRel ψ A) m a b ↔ a ∈ A ∧ b ∈ A ∧ app (app ψ m) a ⊆ app (app ψ m) b := by
  have h1 := jn_mem ha hb
  have h2 := cstR_mem hm
  rw [ScLe, scaleRel, mem_sep, and_iff_right (mk_mem hm h1), odd_mk hm h1, evn_jn ha hb, odd_jn ha hb, SetModel.mk,
    evn_jn h2 h1, cstR, app_lam empty_mem_omega]

/-- The relation of a scale codes a scale. -/
theorem IsScale.rScl {ψ A : W} (h : IsScale ψ A) : RScl (scaleRel ψ A) A := by
  have hle : ∀ {m s i j}, m ∈ (omega : W) → s ∈ Rl W → i ∈ (omega : W) → j ∈ (omega : W) →
      ScLe (scaleRel ψ A) m (sc s i) (sc s j) → app (app ψ m) (sc s i) ⊆ app (app ψ m) (sc s j) :=
    fun hm hs hi hj h1 => ((scLe_scaleRel hm (sc_mem hs hi) (sc_mem hs hj)).1 h1).2.2
  refine ⟨fun m hm a ha b hb h1 => ?_, fun m hm a ha b hb c hc _ _ _ h1 h2 => ?_,
    fun m hm a ha b hb haA hbA => ?_, fun m hm s hs hsA => ?_, fun s hs x hx hsA hsx hev => ?_⟩
  · have h2 := (scLe_scaleRel hm ha hb).1 h1
    exact ⟨h2.1, h2.2.1⟩
  · rw [scLe_scaleRel hm ha hb] at h1
    rw [scLe_scaleRel hm hb hc] at h2
    exact (scLe_scaleRel hm ha hc).2 ⟨h1.1, h2.2.1, fun x hx => h2.2.2 x (h1.2.2 x hx)⟩
  · rw [scLe_scaleRel hm ha hb, scLe_scaleRel hm hb ha]
    rcases (h.isOrd m _ hm haA).mem_or_subset (h.isOrd m _ hm hbA) with h5 | h5
    exacts [.inl ⟨haA, hbA, (h.isOrd m _ hm hbA).1 _ h5⟩, .inr ⟨hbA, haA, h5⟩]
  · obtain ⟨β, hβ, ⟨k, hk, rfl⟩, h1⟩ := (h.isOrd m _ hm (hsA ∅ empty_mem_omega)).exists_least
      (P := fun β => ∃ k, k ∈ (omega : W) ∧ app (app ψ m) (sc s k) = β) ⟨∅, empty_mem_omega, rfl⟩
    have hk' := succ_mem_omega hk
    exact ⟨k, hk, (scLe_scaleRel hm (sc_mem hs hk) (sc_mem hs hk')).2 ⟨hsA k hk, hsA _ hk',
      ((h.isOrd m _ hm (hsA _ hk')).mem_or_subset hβ).resolve_left fun h6 => h1 _ h6 ⟨_, hk', rfl⟩⟩⟩
  · obtain ⟨f, hf⟩ : ∃ f, f = lam (omega : W) (sc s) := ⟨_, rfl⟩
    have hf' : ∀ {i}, i ∈ (omega : W) → app f i = sc s i := fun hi => by rw [hf, app_lam hi]
    have hfA : IsFunc f omega A := by
      rw [hf]; exact (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hsA i hi
    have hc : ConvR f x := fun k hk => by
      obtain ⟨N, hN, h1⟩ := hsx k hk
      exact ⟨N, hN, fun i hi hiN => by rw [hf' hi]; exact h1 i hi ((notMem_omega_iff hi hN).2 hiN)⟩
    have hev' : ∀ m, m ∈ (omega : W) → EvConst (app ψ m) f := fun m hm => by
      obtain ⟨N, hN, h1⟩ := hev m hm
      have hNN : ¬ N ∈ N := mem_irrefl N
      refine ⟨N, hN, fun i hi hNi => ?_⟩
      have hiN := (notMem_omega_iff hi hN).2 hNi
      rw [hf' hi, hf' hN]
      exact SetModel.ext fun u => ⟨hle hm hs hi hN (h1 i hi N hN hiN hNN) u, hle hm hs hN hi (h1 N hN i hi hNN hiN) u⟩
    have hxA := h.lim f x hfA hx hc hev'
    refine ⟨hxA, fun m hm => ?_⟩
    obtain ⟨N, hN, h1⟩ := h.lsc f x hfA hx hc hev' m hm
    refine ⟨N, hN, fun i hi hiN => (scLe_scaleRel hm hx (sc_mem hs hi)).2 ⟨hxA, hsA i hi, ?_⟩⟩
    rw [← hf' hi]; exact h1 i hi ((notMem_omega_iff hi hN).1 hiN)

end Scales

/-! ### The transfer to the derived model -/

section Transfer

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)} {A : K.Ext} {A' : DerivedM G} {n : ℕ}

/-- The reals of `V[G ↾ α]` are reals of the derived model. -/
theorem exists_real_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {x : K.Ext} (hx : x ∈ Rl K.Ext) :
    ∃ x' : DerivedM G, x' ∈ Rl (DerivedM G) ∧ (x' : G.Ext) = h.emb x := by
  have h1 := (h.emb_mem_Rstar hl.1.1 hα).2 hx
  exact ⟨⟨_, (inL_left _ _).mem h1⟩, (mem_Rl_derivedM_iff hl.1 G _).2 h1, rfl⟩

/-- The set of the reals of the derived model is `ℝ*`. -/
theorem coe_Rl_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ((Rl (DerivedM G) : DerivedM G) : G.Ext) = Rstar G := by
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (InL.emb (opair (Rstar G) (Homstar G))).mem_map.1 hx
    exact (mem_Rl_derivedM_iff hl.1 G y).1 hy
  · obtain ⟨y, hy⟩ : ∃ y : DerivedM G, (y : G.Ext) = x := ⟨⟨x, (inL_left _ _).mem hx⟩, rfl⟩
    have h1 : y ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G y).2 (hy ▸ hx)
    rw [← hy]
    exact (InL.emb (opair (Rstar G) (Homstar G))).mem_iff.2 h1

/-- The sets in `Hom*` are sets of reals of the derived model. -/
theorem subset_Rl_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) :
    A' ⊆ Rl (DerivedM G) := fun x hx => by
  obtain ⟨α, hα, K, h, Y, T, -, h1⟩ := (mem_Homstar hl.1.1 G).1 hA
  have h2 : (x : G.Ext) ∈ (A' : G.Ext) := (SetModel.coe_mem_coe).2 hx
  rw [h1] at h2
  exact (mem_Rl_derivedM_iff hl.1 G x).2 (mem_inter.1 h2).2

/-- **The transfer of real formulas.** A statement with quantifiers over the reals is true of `A ∈ Hom_{<l}` in
`V[G ↾ α]` if and only if it is true of `A*` in the derived model. This is Lemma 7.3 for these statements. -/
theorem UR.isStar_iff {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (hP : UR P) (hl : IsLimWoodin l) (hα : α ∈ l)
    (h : IsRestr G K) (hA : A ∈ HomLt (K.chkEmb l) omega) (hA' : IsStar h A A') {x : Fin n → K.Ext}
    (hx : ∀ i, x i ∈ Rl K.Ext) {x' : Fin n → DerivedM G} (hx' : ∀ i, (x' i : G.Ext) = h.emb (x i)) :
    P ⟨K.Ext⟩ A x ↔ P ⟨DerivedM G⟩ A' x' := by
  obtain ⟨ψ, hψ⟩ := hP
  obtain ⟨φ, hφ⟩ := HP.exists_real.{u} (0 : Fin 1) ψ
  have hx₂ : ∀ i, x' i ∈ Rl (DerivedM G) := fun i =>
    (mem_Rl_derivedM_iff hl.1 G _).2 (hx' i ▸ (h.emb_mem_Rstar hl.1.1 hα).2 (hx i))
  refine (hψ ⟨K.Ext⟩ A x hx).trans (((hφ ⟨K.Ext⟩ ![A] x hx).symm.trans ?_).trans
    ((hφ ⟨DerivedM G⟩ ![A'] x' hx₂).trans (hψ ⟨DerivedM G⟩ A' x' hx₂).symm))
  have h1 := lemma7_3 hl hα h hA hA' φ (fun i => ⟨x i, isHC_real (hx i)⟩) (fun i => ⟨x' i, isHC_real (hx₂ i)⟩) hx'
  constructor
  · rintro ⟨c, hc, h2⟩
    have hc' : c = fun i => ⟨x i, isHC_real (hx i)⟩ := funext fun i => Subtype.ext (hc i)
    exact ⟨_, fun i => rfl, h1.1 (hc' ▸ h2)⟩
  · rintro ⟨c, hc, h2⟩
    have hc' : c = fun i => ⟨x' i, isHC_real (hx₂ i)⟩ := funext fun i => Subtype.ext (hc i)
    exact ⟨_, fun i => rfl, h1.2 (hc' ▸ h2)⟩

/-- The transfer of a statement about `A` without parameters. -/
theorem UR.isStar_iff₀ {P : ∀ A : ZModel.{u}, A → Prop} (hP : UR fun A E (_ : Fin 0 → A) => P A E)
    (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) (hA : A ∈ HomLt (K.chkEmb l) omega)
    (hA' : IsStar h A A') : P ⟨K.Ext⟩ A ↔ P ⟨DerivedM G⟩ A' :=
  UR.isStar_iff hP hl hα h hA hA' (x := ![]) (x' := ![]) (fun i => i.elim0) fun i => i.elim0

/-- The sets in `Hom*` are determined. -/
theorem isDet_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) : IsDet omega evs A' := by
  obtain ⟨α, hα, K, h, A, hA, h1⟩ := (mem_Homstar_iff_exists_isStar hl _).1 hA
  have hl' := hl.ext (sizeLt_levyCol hl hα) K
  exact isDet_iff_sDet.2 ((UR.isStar_iff₀ (P := fun _ E => SDet E) UR.sDet hl hα h hA h1).1
    (isDet_iff_sDet.1 (HomLt.isDet hl' hA)))

/-- Dependent choice for the relations on the reals that are in `Hom*`. -/
theorem cDcn_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) : CDcn A' := by
  obtain ⟨α, hα, K, h, A, hA, h1⟩ := (mem_Homstar_iff_exists_isStar hl _).1 hA
  exact (UR.isStar_iff₀ (P := fun _ E => CDcn E) UR.cDcn hl hα h hA h1).1
    (dcon_iff_cDcn.1 (dc_of_isZFC K.Ext (Rl K.Ext)) A (mem_HomLt.1 hA).1)

/-- The set `{x}*` is `{x}`. -/
theorem IsStar.singleton (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {x : K.Ext} (hx : x ∈ Rl K.Ext)
    (hA' : IsStar h (upair x x) A') {x' : DerivedM G} (hx' : (x' : G.Ext) = h.emb x) (z : DerivedM G) :
    z ∈ A' ∧ z ∈ Rl (DerivedM G) ↔ z = x' := by
  have hA := singleton_mem_HomLt (hl.ext (sizeLt_levyCol hl hα) K) hx
  have hU : UR fun A E (c : Fin 1 → A) => c 0 ∈ E ∧ ∀ z, z ∈ Rl A → z ∈ E → z = c 0 := by prove_ur
  obtain ⟨h1, h2⟩ := (UR.isStar_iff hU hl hα h hA hA' (x := ![x]) (x' := ![x'])
    (fun i => by fin_cases i; exact hx) fun i => by fin_cases i; exact hx').1
      ⟨mem_upair.2 (.inl rfl), fun z _ hz => (mem_upair.1 hz).elim id id⟩
  have h3 : x' ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G _).2 (hx' ▸ (h.emb_mem_Rstar hl.1.1 hα).2 hx)
  exact ⟨fun hz => h2 z hz.2 hz.1, fun hz => hz ▸ ⟨h1, h3⟩⟩

/-- **Reflection to `Hom*`.** If a real formula is true of a real `x` of the derived model and of some set of reals
there, then it is true of `x` and of a set in `Hom*`. This is Corollary 7.8 for the set `{x}` in `Hom*`. -/
theorem reflectsGood_Homstar (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ReflectsGood fun E : DerivedM G => (E : G.Ext) ∈ Homstar G := by
  intro ψ x hx ⟨E, hE, h1⟩
  obtain ⟨α, hα, K, h, y, hy, hxy⟩ := exists_stage hl.1.1 ((mem_Rl_derivedM_iff hl.1 G x).1 hx)
  obtain ⟨A, hA, hyA⟩ := exists_isStar hl hα h (singleton_mem_HomLt (hl.ext (sizeLt_levyCol hl hα) K) hy)
  have hz := hyA.singleton hl hα h hy hxy
  obtain ⟨φ, hφ⟩ : HP fun M (E : Fin 2 → M) (_ : Fin 0 → HC M) => ∃ x : HC M, x.1 ∈ E 0 ∧
      (x.1 ∈ Rl M ∧ ψ.Real (E 1) ![x.1]) := .ex (.and (.pred 0 (Fin.last 0)) (.real₁ 1 ψ (Fin.last 0)))
  obtain ⟨B, hB, h2⟩ := corollary7_8 hl G hA φ ⟨E, hE, (hφ ⟨DerivedM G⟩ ![A, E] ![]).1
    ⟨⟨x, isHC_real hx⟩, ((hz x).2 rfl).1, hx, h1⟩⟩
  obtain ⟨z, h3, h4, h5⟩ := (hφ ⟨DerivedM G⟩ ![A, B] ![]).2 h2
  have h6 : z.1 = x := (hz z.1).1 ⟨h3, h4⟩
  rw [h6] at h5
  exact ⟨B, hB, h5⟩

/-- Dependent choice for the reals of the derived model. -/
theorem dcon_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) : DCon (Rl (DerivedM G)) :=
  (reflectsGood_Homstar hl G).dcon fun _ hE => cDcn_of_mem_Homstar hl hE

/-- The sets in `Hom*` are Suslin in the derived model: a set `A ∈ Hom_{<l}` of `V[G ↾ α]` has a scale in
`Hom_{<l}` by Theorem 5.3, and the statement that a set of reals codes a scale on `A` passes to the derived
model. -/
theorem isSuslin_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) : IsSuslin A' := by
  obtain ⟨α, hα, K, h, A, hA₀, h1⟩ := (mem_Homstar_iff_exists_isStar hl _).1 hA
  have hl' := hl.ext (sizeLt_levyCol hl hα) K
  obtain ⟨ψ, hψ, hC⟩ := theorem5_3 hl' hA₀
  have hAR := (mem_HomLt.1 hA₀).1
  -- one set codes `A` and its scale
  obtain ⟨F, hF, h2⟩ := exists_fn_of_unique (R := fun m g => (m = ∅ ∧ g = scaleRel ψ A) ∨ (m ≠ ∅ ∧ g = A))
    (omega : K.Ext) (fun m _ => (em (m = ∅)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩)
    (by rintro m - g g' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩) <;>
          first | rfl | exact (h h').elim | exact (h' h).elim)
  obtain ⟨D, hD, h3⟩ := exists_code_HomLt hl' (hF.isFunc fun m hm => by
    rcases h2 m hm with ⟨-, h4⟩ | ⟨-, h4⟩ <;> rw [h4]
    exacts [hC, hA₀])
  have hD0 : tsec 0 D = scaleRel ψ A := SetModel.ext fun x => by
    have h4 : app F ∅ = scaleRel ψ A := (h2 ∅ empty_mem_omega).elim (fun h => h.2) fun h => (h.1 rfl).elim
    rw [mem_tsec, SetModel.mk, cstR, ← h4]
    constructor
    · exact fun h5 => (h3 _ x (num_mem_omega 0) h5.1).2 h5.2
    · intro h5
      have h6 : x ∈ Rl K.Ext := ((mem_sep).1 (h4 ▸ h5)).1
      exact ⟨h6, (h3 _ x (num_mem_omega 0) h6).1 h5⟩
  have hD1 : tsec 1 D = A := SetModel.ext fun x => by
    have h4 : app F (num 1) = A := (h2 _ (num_mem_omega 1)).elim (fun h => (succ_ne_empty _ h.1).elim) fun h => h.2
    rw [mem_tsec, SetModel.mk, cstR, ← h4]
    exact ⟨fun h5 => (h3 _ x (num_mem_omega 1) h5.1).2 h5.2, fun h5 =>
      ⟨hAR x (h4 ▸ h5), (h3 _ x (num_mem_omega 1) (hAR x (h4 ▸ h5))).1 h5⟩⟩
  obtain ⟨D', -, hD'⟩ := exists_isStar hl hα h hD
  -- `A'` is the section of `D'`
  have hA1 : tsec 1 D' = A' := by
    obtain ⟨φ, hφ⟩ := exists_formula_tsec.{u} 1
    have h4 := (hφ ⟨DerivedM G⟩ ![D', A']).1 ((hcSat_isStar_pair hl hα h hD' h1 φ ![] ![] fun i => i.elim0).1
      ((hφ ⟨K.Ext⟩ ![D, A]).2 fun x _ => by rw [← hD1]; exact Iff.rfl))
    exact SetModel.ext fun x => ⟨fun hx => (h4 x (mem_tsec.1 hx).1).2 hx, fun hx =>
      (h4 x (subset_Rl_of_mem_Homstar hl hA x hx)).1 hx⟩
  have h5 : RScl (tsec 0 D') (tsec 1 D') := (UR.isStar_iff₀ (P := fun _ E => RScl (tsec 0 E) (tsec 1 E))
    (UR.rScl 0 1) hl hα h hD hD').1 (by
      change RScl (tsec 0 D) (tsec 1 D)
      rw [hD0, hD1]; exact hψ.rScl)
  have hdc := dcon_derivedM hl G
  exact hA1 ▸ (h5.scaleOn hdc (tsec_subset _ _) (tsec_subset _ _)).isSuslin hdc.ccRl

/-- **The sets in `Hom*` are Suslin and co-Suslin in the derived model.** -/
theorem scs_of_mem_Homstar (hl : IsLimWoodin l) (hA : (A' : G.Ext) ∈ Homstar G) : SCS A' := by
  refine ⟨isSuslin_of_mem_Homstar hl hA, isSuslin_of_mem_Homstar hl ?_⟩
  have h1 := compl_mem_Homstar hl hA
  rw [← coe_Rl_derivedM hl G] at h1
  have h2 := (InL.emb (opair (Rstar G) (Homstar G))).map_sdiff (Rl (DerivedM G)) A'
  exact (congrArg (· ∈ Homstar G) h2).mpr h1

/-- **`AD⁺` in the derived model** from Corollary 7.8. -/
theorem adPlus_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) : ADPlus (DerivedM G) :=
  adPlus_of_reflectsGood (reflectsGood_Homstar hl G) (fun _ hE => isDet_of_mem_Homstar hl hE)
    (fun _ hE => cDcn_of_mem_Homstar hl hE) fun _ hE => scs_of_mem_Homstar hl hE

end Transfer

end DerivedModel
