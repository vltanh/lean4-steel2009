module

public import SetModel

/-!
# Real formulas for the axioms of `AD⁺`

The proof of Theorem 7.1 of J. R. Steel, *The derived model theorem*, expresses the failure of one
of the axioms of `AD⁺` by a statement about a set of reals in which all quantifiers range over the
reals.
This file has the tools for this step, in a model of ZF.

* `UR.subst₀`: a real formula remains one if the predicate is replaced by a set that a real formula
  defines.
* `SDet E`: the game with the payoff `E` is determined, with strategies that are coded by reals
  (`isDet_iff_sDet`). `UR.sDet`: this is given by a real formula.
* `CDcn E`: dependent choice for the relation `jn x y ∈ E` on the reals.
* `ReflectsGood.ad`, `ReflectsGood.dcon`: if real formulas reflect to a class of determined sets,
  then `AD` holds, and similarly for dependent choice for relations on the reals.
* `IsSPw R`: the set `R` of reals codes a strict prewellorder of the reals, `jn x y ∈ R` for
  `x < y`. It is given by a norm (`IsSPw.exists_isNm`).
* `Cdd R e p`: the real `p` belongs to the set with the code `e` relative to `R`. By the Coding
  Lemma every set of reals that is invariant under the equivalence relation of `R` has a code
  (`AD.exists_cdd`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {n : ℕ}

/-! ### Substitution of a definable set for the predicate -/

/-- A real formula remains one if the predicate is replaced by the set that a real formula
defines. -/
theorem UR.subst₀ {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} {Q : ∀ A : ZModel.{u}, A → A → Prop}
    (hP : UR P) (hQ : UR fun A E (c : Fin 1 → A) => Q A E (c 0))
    (hd : ∀ (A : ZModel.{u}) (E : A), DP fun d : Fin 1 → A => Q A E (d 0)) :
    UR fun A E c => P A (sep (Rl A) (Q A E)) c := by
  obtain ⟨φ, h1⟩ := hP
  obtain ⟨θ, h2⟩ := hQ
  refine ⟨θ.subst Fin.elim0 φ, fun A E c hc => ?_⟩
  refine Iff.trans ?_ (RF.real_subst θ φ Fin.elim0 hc).symm
  refine (h1 A _ c hc).trans ?_
  refine iff_of_eq (congrArg (fun S => φ.Real S c) (SetModel.ext fun y => ?_))
  rw [mem_sep (hd A E), RF.mem_ext]
  refine and_congr_right fun hy => ?_
  refine (h2 A E ![y] fun i => by fin_cases i; exact hy).trans ?_
  refine iff_of_eq (congrArg (θ.Real E) (funext fun i => ?_))
  fin_cases i; rfl

variable {W : Type u} [L.Structure W] [IsZF W]

/-! ### Determinacy -/

/-- The real `s` codes a strategy, and the real `x` follows it at the moves with an even number. -/
def FlwE (s x : W) : Prop := ∀ k, k ∈ (omega : W) → app x (dbl k) = app s (encn x (dbl k))

/-- The real `s` codes a strategy, and the real `x` follows it at the moves with an odd number. -/
def FlwO (s x : W) : Prop :=
  ∀ k, k ∈ (omega : W) → app x (succ (dbl k)) = app s (encn x (succ (dbl k)))

/-- The game on `ω` with the payoff `E` is determined, with strategies that are coded by reals. -/
def SDet (E : W) : Prop :=
  (∃ s, s ∈ Rl W ∧ ∀ x, x ∈ Rl W → FlwE s x → x ∈ E) ∨
    ∃ s, s ∈ Rl W ∧ ∀ x, x ∈ Rl W → FlwO s x → x ∉ E

theorem UR.sDet : UR fun A E (_ : Fin n → A) => SDet E := by
  unfold SDet FlwE FlwO; prove_ur

theorem rst_real_mem {x m : W} (hx : x ∈ Rl W) (hm : m ∈ (omega : W)) : rst x m ∈ FinSeq (omega : W) :=
  mem_FinSeq.2 ⟨m, hm, (mem_Rl.1 hx).rst (mem_omega_subset hm)⟩

/-- Every strategy is coded by a real. -/
theorem exists_code_strategy {σ : W} (hσ : IsFunc σ (FinSeq omega) omega) : ∃ s, s ∈ Rl W ∧
    ∀ x m, x ∈ Rl W → m ∈ (omega : W) → app s (encn x m) = app σ (rst x m) := by
  have hS : ∀ j v, v ∈ sep (omega : W) (fun v => ∃ x m, x ∈ Rl W ∧ m ∈ (omega : W) ∧
      j = encn x m ∧ v = app σ (rst x m)) ↔ v ∈ (omega : W) ∧ ∃ x m, x ∈ Rl W ∧ m ∈ (omega : W) ∧
      j = encn x m ∧ v = app σ (rst x m) := fun j v => mem_sep
  have key : ∀ x m, x ∈ Rl W → m ∈ (omega : W) → sUnion (sep (omega : W) (fun v => ∃ y k, y ∈ Rl W ∧
      k ∈ (omega : W) ∧ encn x m = encn y k ∧ v = app σ (rst y k))) = app σ (rst x m) :=
      fun x m hx hm => by
    have h1 : app σ (rst x m) ∈ (omega : W) := hσ.app_mem (rst_real_mem hx hm)
    refine SetModel.ext fun z => mem_sUnion.trans ⟨?_, fun hz => ⟨_, (hS _ _).2
      ⟨h1, x, m, hx, hm, rfl, rfl⟩, hz⟩⟩
    rintro ⟨v, hv, hz⟩
    obtain ⟨-, y, k, hy, hk, h2, rfl⟩ := (hS _ _).1 hv
    obtain ⟨rfl, h3⟩ := encn_inj hx hy hm hk h2
    rwa [h3]
  have hF : ∀ j, sUnion (sep (omega : W) (fun v => ∃ y k, y ∈ Rl W ∧
      k ∈ (omega : W) ∧ j = encn y k ∧ v = app σ (rst y k))) ∈ (omega : W) := fun j => by
    by_cases h : ∃ x m, x ∈ Rl W ∧ m ∈ (omega : W) ∧ j = encn x m
    · obtain ⟨x, m, hx, hm, rfl⟩ := h
      rw [key x m hx hm]
      exact hσ.app_mem (rst_real_mem hx hm)
    · convert (empty_mem_omega : (∅ : W) ∈ omega) using 1
      refine SetModel.ext fun z => iff_of_false (fun hz => ?_) (notMem_empty z)
      obtain ⟨v, hv, -⟩ := mem_sUnion.1 hz
      obtain ⟨-, y, k, hy, hk, h2, -⟩ := (hS _ _).1 hv
      exact h ⟨y, k, hy, hk, h2⟩
  refine ⟨lam omega fun j => sUnion (sep (omega : W) (fun v => ∃ y k, y ∈ Rl W ∧
      k ∈ (omega : W) ∧ j = encn y k ∧ v = app σ (rst y k))), mem_Rl.2 ((isFn_lam _).isFunc
        fun j hj => ?_), fun x m hx hm => ?_⟩
  · rw [app_lam hj]; exact hF j
  · rw [app_lam (encn_mem hx hm)]; exact key x m hx hm

theorem encn_rst_real {x m : W} (hx : x ∈ Rl W) (hm : m ∈ (omega : W)) :
    encn (rst x m) m = encn x m := by
  have hms := mem_omega_subset hm
  refine omega_induction (P := fun j => j ⊆ m → encn (rst x m) j = encn x j) (by prove_def)
    (fun _ => by rw [encn_empty, encn_empty]) (fun j hj ih h1 => ?_) hm (Subset.refl m)
  rw [encn_succ _ hj, encn_succ _ hj, ih fun z hz => h1 z (mem_succ.2 (.inl hz)),
    (mem_Rl.1 hx).app_rst hms (h1 j (mem_succ.2 (.inr rfl)))]

/-- Every real codes a strategy. -/
theorem exists_strategy_of_code {s : W} (hs : s ∈ Rl W) : ∃ σ, IsFunc σ (FinSeq (omega : W)) omega ∧
    ∀ x m, x ∈ Rl W → m ∈ (omega : W) → app σ (rst x m) = app s (encn x m) := by
  refine ⟨lam (FinSeq omega) fun u => app s (cod u), (isFn_lam _).isFunc fun u hu => ?_,
    fun x m hx hm => ?_⟩
  · rw [app_lam hu]
    exact (mem_Rl.1 hs).app_mem (cod_mem hu)
  · rw [app_lam (rst_real_mem hx hm), cod, ((mem_Rl.1 hx).rst (mem_omega_subset hm)).dom_eq,
      encn_rst_real hx hm]

theorem mem_evs_iff_dbl {k : W} (hk : k ∈ (omega : W)) :
    dbl k ∈ (evs : W) ∧ succ (dbl k) ∈ (omega \ evs : W) :=
  ⟨dbl_mem_evs hk, mem_sdiff.2 ⟨succ_mem_omega (dbl_mem hk), succ_dbl_notMem_evs hk⟩⟩

theorem follows_iff_flwE {σ s x : W} (h : ∀ m, m ∈ (omega : W) → app s (encn x m) = app σ (rst x m)) :
    Follows σ evs x ↔ FlwE s x := by
  constructor
  · intro h1 k hk
    rw [h _ (dbl_mem hk)]; exact h1 _ (dbl_mem hk) (dbl_mem_evs hk)
  · intro h1 m hm hme
    obtain ⟨-, k, hk, rfl⟩ := mem_evs.1 hme
    rw [← h _ hm]; exact h1 k hk

theorem follows_iff_flwO {σ s x : W} (h : ∀ m, m ∈ (omega : W) → app s (encn x m) = app σ (rst x m)) :
    Follows σ (omega \ evs) x ↔ FlwO s x := by
  constructor
  · intro h1 k hk
    rw [h _ (succ_mem_omega (dbl_mem hk))]
    exact h1 _ (succ_mem_omega (dbl_mem hk)) (mem_evs_iff_dbl hk).2
  · intro h1 m hm hme
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
    · exact ((mem_sdiff.1 hme).2 (dbl_mem_evs hk)).elim
    · rw [← h _ hm]; exact h1 k hk

/-- A game on `ω` is determined if and only if one of the players has a winning strategy that is
coded by a real. -/
theorem isDet_iff_sDet {E : W} : IsDet omega evs E ↔ SDet E := by
  constructor
  · rintro (⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩)
    · obtain ⟨s, hs, h1⟩ := exists_code_strategy hσ
      exact .inl ⟨s, hs, fun x hx hf => h x (mem_Rl.1 hx)
        ((follows_iff_flwE fun m hm => h1 x m hx hm).2 hf)⟩
    · obtain ⟨s, hs, h1⟩ := exists_code_strategy hσ
      exact .inr ⟨s, hs, fun x hx hf => (mem_sdiff.1 (h x (mem_Rl.1 hx)
        ((follows_iff_flwO fun m hm => h1 x m hx hm).2 hf))).2⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · obtain ⟨σ, hσ, h1⟩ := exists_strategy_of_code hs
      exact .inl ⟨σ, hσ, fun x hx hf => h x (mem_Rl.2 hx)
        ((follows_iff_flwE fun m hm => (h1 x m (mem_Rl.2 hx) hm).symm).1 hf)⟩
    · obtain ⟨σ, hσ, h1⟩ := exists_strategy_of_code hs
      exact .inr ⟨σ, hσ, fun x hx hf => mem_sdiff.2 ⟨mem_Rl.2 hx, h x (mem_Rl.2 hx)
        ((follows_iff_flwO fun m hm => (h1 x m (mem_Rl.2 hx) hm).symm).1 hf)⟩⟩

/-! ### Reflection to a class of determined sets -/

/-- Reflection of statements that one real formula expresses in all models. -/
theorem _root_.SetModel.ReflectsGood.exists_of_UR {𝒟 : W → Prop} (hr : ReflectsGood 𝒟)
    {P : ∀ A : ZModel.{u}, A → Prop} (hP : UR fun A E (_ : Fin 1 → A) => P A E) {E : W}
    (hE : E ⊆ Rl W) (h : P ⟨W⟩ E) : ∃ E', 𝒟 E' ∧ P ⟨W⟩ E' := by
  obtain ⟨φ, h1⟩ := hP
  have hx : cstR (∅ : W) ∈ Rl W := cstR_mem empty_mem_omega
  have hc : ∀ i : Fin 1, (![cstR ∅] : Fin 1 → W) i ∈ Rl W := fun i => by fin_cases i; exact hx
  obtain ⟨E', h2, h3⟩ := hr φ _ hx ⟨E, hE, (h1 ⟨W⟩ E _ hc).1 h⟩
  exact ⟨E', h2, (h1 ⟨W⟩ E' _ hc).2 h3⟩

/-- **`AD` by reflection.** If the statements about sets of reals reflect to a class of determined
sets, then all sets of reals are determined. -/
theorem _root_.SetModel.ReflectsGood.ad {𝒟 : W → Prop} (hr : ReflectsGood 𝒟) (hd : ∀ E, 𝒟 E → IsDet omega evs E) :
    AD W := fun A hA => by
  by_contra h
  obtain ⟨E, hE, h1⟩ := hr.exists_of_UR (P := fun A E => ¬ SDet E) UR.sDet.not hA
    fun h1 => h (isDet_iff_sDet.2 h1)
  exact h1 (isDet_iff_sDet.1 (hd E hE))

/-- Dependent choice for the relation `jn x y ∈ E` on the reals, where the sequence is given by the
sections of a real. -/
def CDcn (E : W) : Prop := (∀ x, x ∈ Rl W → ∃ y, y ∈ Rl W ∧ jn x y ∈ E) → ∀ x, x ∈ Rl W →
  ∃ z, z ∈ Rl W ∧ sc z ∅ = x ∧ ∀ k, k ∈ (omega : W) → jn (sc z k) (sc z (succ k)) ∈ E

theorem UR.cDcn : UR fun A E (_ : Fin n → A) => CDcn E := by unfold CDcn; prove_ur

theorem dcon_iff_cDcn : DCon (Rl W) ↔ ∀ E : W, E ⊆ Rl W → CDcn E := by
  constructor
  · intro h E _ h1 x hx
    obtain ⟨f, hf, hf0, h2⟩ := h.exists_seq (R := fun x y => jn x y ∈ E) hx h1 (by prove_def)
    obtain ⟨z, hz, h3⟩ := exists_sc hf
    exact ⟨z, hz, by rw [h3 _ empty_mem_omega, hf0], fun k hk => by
      rw [h3 k hk, h3 _ (succ_mem_omega hk)]; exact h2 k hk⟩
  · intro h R x₀ hx₀ hR
    have hm : ∀ {x y}, x ∈ Rl W → y ∈ Rl W →
        (jn x y ∈ sep (Rl W) (fun w => opair (evn w) (odd w) ∈ R) ↔ opair x y ∈ R) := fun hx hy => by
      rw [mem_sep (P := fun w => opair (evn w) (odd w) ∈ R), evn_jn hx hy, odd_jn hx hy]
      exact and_iff_right (jn_mem hx hy)
    obtain ⟨z, hz, h1, h2⟩ := h (sep (Rl W) fun w => opair (evn w) (odd w) ∈ R)
      (fun w hw => ((mem_sep).1 hw).1) (fun x hx => by
      obtain ⟨y, hy, h1⟩ := hR x hx
      exact ⟨y, hy, (hm hx hy).2 h1⟩) x₀ hx₀
    refine ⟨lam omega (sc z), (isFn_lam _).isFunc fun k hk => ?_, ?_, fun k hk => ?_⟩
    · rw [app_lam hk]; exact sc_mem hz hk
    · rw [app_lam empty_mem_omega, h1]
    · rw [app_lam hk, app_lam (succ_mem_omega hk)]
      exact (hm (sc_mem hz hk) (sc_mem hz (succ_mem_omega hk))).1 (h2 k hk)

/-- **Dependent choice for the reals by reflection.** -/
theorem _root_.SetModel.ReflectsGood.dcon {𝒟 : W → Prop} (hr : ReflectsGood 𝒟) (hd : ∀ E, 𝒟 E → CDcn E) :
    DCon (Rl W) := dcon_iff_cDcn.2 fun A hA => by
  by_contra h
  obtain ⟨E, hE, h1⟩ := hr.exists_of_UR (P := fun A E => ¬ CDcn E) UR.cDcn.not hA h
  exact h1 (hd E hE)

/-! ### Prewellorders and codes -/

/-- The set `R` of reals codes a strict prewellorder of the reals: `jn x y ∈ R` says that `x` is
below `y`, and there is no descending sequence. -/
structure IsSPw (R : W) : Prop where
  irr : ∀ x, x ∈ Rl W → jn x x ∉ R
  tr : ∀ x y z, x ∈ Rl W → y ∈ Rl W → z ∈ Rl W → jn x y ∈ R → jn y z ∈ R → jn x z ∈ R
  split : ∀ x y z, x ∈ Rl W → y ∈ Rl W → z ∈ Rl W → jn x y ∈ R → jn x z ∈ R ∨ jn z y ∈ R
  wf : ¬ ∃ s, s ∈ Rl W ∧ ∀ k, k ∈ (omega : W) → jn (sc s (succ k)) (sc s k) ∈ R

theorem isSPw_iff {R : W} : IsSPw R ↔ (∀ x, x ∈ Rl W → jn x x ∉ R) ∧
    (∀ x, x ∈ Rl W → ∀ y, y ∈ Rl W → ∀ z, z ∈ Rl W → jn x y ∈ R → jn y z ∈ R → jn x z ∈ R) ∧
    (∀ x, x ∈ Rl W → ∀ y, y ∈ Rl W → ∀ z, z ∈ Rl W → jn x y ∈ R → jn x z ∈ R ∨ jn z y ∈ R) ∧
    ¬ ∃ s, s ∈ Rl W ∧ ∀ k, k ∈ (omega : W) → jn (sc s (succ k)) (sc s k) ∈ R :=
  ⟨fun h => ⟨h.1, fun x hx y hy z hz => h.2 x y z hx hy hz, fun x hx y hy z hz => h.3 x y z hx hy hz,
    h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, fun x y z hx hy hz => h2 x hx y hy z hz,
    fun x y z hx hy hz => h3 x hx y hy z hz, h4⟩⟩

theorem UR.isSPw : UR fun A E (_ : Fin n → A) => IsSPw E := by
  refine UR.congr ?_ fun A E c _ => isSPw_iff
  prove_ur

/-- The norm `π` gives the strict prewellorder that is coded by `R`. -/
def NmOf (R π κ : W) : Prop := IsNm (Rl W) π κ ∧ ∀ x y, x ∈ Rl W → y ∈ Rl W →
  (jn x y ∈ R ↔ app π x ∈ app π y)

/-- Under dependent choice for the reals every strict prewellorder is given by a norm. -/
theorem IsSPw.exists_nmOf (hD : DCon (Rl W)) {R : W} (h : IsSPw R) : ∃ π κ, NmOf R π κ := by
  obtain ⟨π, κ, h1, h2⟩ := exists_norm (X := Rl W) (R := fun x y => jn y x ∉ R) (fun x y hx hy => by
    by_contra h1
    simp only [not_or, not_not] at h1
    exact h.irr x hx (h.tr x y x hx hy hx h1.2 h1.1)) (fun x y z hx hy hz h1 h2 h3 =>
      (h.split z x y hz hx hy h3).elim h2 h1) (fun B hB ⟨x, hx⟩ => by
    by_contra h1
    push Not at h1
    obtain ⟨f, hf, -, h2⟩ := (hD.sub hB).exists_seq (R := fun x y => jn y x ∈ R) hx h1 (by prove_def)
    obtain ⟨s, hs, h3⟩ := exists_sc (F := f) (hf.isFn.isFunc fun k hk => hB _ (hf.app_mem hk))
    exact h.wf ⟨s, hs, fun k hk => by
      rw [h3 k hk, h3 _ (succ_mem_omega hk)]; exact h2 k hk⟩)
  refine ⟨π, κ, h1, fun x y hx hy => ?_⟩
  have h3 := h2 y x hy hx
  have ho := h1.isOrd_app hx
  have ho' := h1.isOrd_app hy
  rw [← not_iff_not, h3]
  constructor
  · exact fun h4 h5 => mem_irrefl _ (h4 _ h5)
  · intro h4
    rcases ho.trichotomy ho' with h5 | h5 | h5
    · exact (h4 h5).elim
    · exact h5 ▸ Subset.refl _
    · exact ho.1 _ h5

/-- The prewellorder of a norm is a strict prewellorder. -/
theorem NmOf.isSPw {R π κ : W} (h : NmOf R π κ) : IsSPw R where
  irr x hx h1 := mem_irrefl _ ((h.2 x x hx hx).1 h1)
  tr x y z hx hy hz h1 h2 := (h.2 x z hx hz).2
    ((h.1.isOrd_app hz).trans ((h.2 x y hx hy).1 h1) ((h.2 y z hy hz).1 h2))
  split x y z hx hy hz h1 := by
    rw [h.2 x z hx hz, h.2 z y hz hy]
    have h2 := (h.2 x y hx hy).1 h1
    rcases (h.1.isOrd_app hx).trichotomy (h.1.isOrd_app hz) with h3 | h3 | h3
    · exact .inl h3
    · exact .inr (h3 ▸ h2)
    · exact .inr ((h.1.isOrd_app hy).trans h3 h2)
  wf := by
    rintro ⟨s, hs, h1⟩
    refine not_descending_from (F := fun k => app π (sc s k)) (by prove_def) empty_mem_omega
      fun k hk _ => ?_
    exact (h.2 _ _ (sc_mem hs (succ_mem_omega hk)) (sc_mem hs hk)).1 (h1 k hk)

/-- The real `p` is in the set with the code `e`, relative to the prewellorder `R`. -/
def Cdd (R e p : W) : Prop := ∃ q, q ∈ Rl W ∧ DrvE R p (jn e q)

theorem UR.cdd : UR fun A E (c : Fin 2 → A) => Cdd E (c 0) (c 1) := by
  unfold Cdd DrvE StpE FnlE; prove_ur

theorem NmOf.cdd_iff {R π κ e p : W} (h : NmOf R π κ) (he : e ∈ Rl W) (hp : p ∈ Rl W) :
    Cdd R e p ↔ app π p ∈ cds κ π e := by
  have h1 : ∀ {d w : W}, d ∈ Rl W → w ∈ Rl W →
      (DrvE R d w ↔ DrvE (sep (Rl W) fun w => app π (evn w) ∈ app π (odd w)) d w) := by
    intro d w hd hw
    obtain ⟨φ, h2⟩ := UR.drvE.{u}
    have hc : ∀ i : Fin 2, (![d, w] : Fin 2 → W) i ∈ Rl W := fun i => by
      fin_cases i <;> assumption
    refine (h2 ⟨W⟩ R ![d, w] hc).trans (Iff.trans ?_ (h2 ⟨W⟩ _ ![d, w] hc).symm)
    refine RF.real_congr (fun y hy => ?_) φ hc
    rw [mem_sep (P := fun w => app π (evn w) ∈ app π (odd w)), and_iff_right hy,
      ← h.2 _ _ (evn_mem hy) (odd_mem hy), jn_evn_odd hy]
  rw [mem_cds_iff_drvE h.1 rfl hp he]
  exact exists_congr fun q => and_congr_right fun hq => h1 hp (jn_mem he hq)

/-- **Codes of invariant sets.** By the Coding Lemma every set of reals that is invariant under the
equivalence relation of a prewellorder has a code relative to it. -/
theorem _root_.SetModel.AD.exists_cdd (hW : AD W) {R π κ : W} (h : NmOf R π κ) {X : W} (hX : X ⊆ Rl W)
    (hi : ∀ p q, p ∈ X → q ∈ Rl W → app π p = app π q → q ∈ X) :
    ∃ e, e ∈ Rl W ∧ ∀ p, p ∈ Rl W → (Cdd R e p ↔ p ∈ X) := by
  have hS : ∀ β, β ∈ repl X (app π) ↔ ∃ p, p ∈ X ∧ β = app π p := fun β => mem_repl
  obtain ⟨e, he, h1⟩ := hW.exists_cds (X := Rl W) (Subset.refl _) h.1.1 h.1.2.1 h.1.2.2
    (S := repl X (app π)) fun β hβ => by
      obtain ⟨p, hp, rfl⟩ := (hS β).1 hβ
      exact h.1.2.1.app_mem (hX p hp)
  refine ⟨e, he, fun p hp => ?_⟩
  rw [h.cdd_iff he hp, h1, hS]
  exact ⟨fun ⟨q, hq, h2⟩ => hi q p hq hp h2.symm, fun hp => ⟨p, hp, rfl⟩⟩

end DerivedModel
