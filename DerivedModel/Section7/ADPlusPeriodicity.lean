module

public import SetModel

/-!
# Canonical winning strategies on countable sets of ordinals

The third periodicity theorem of Moschovakis for games on a countable set `M` of ordinals, under AD and without
dependent choice. The payoff `P ⊆ M^ω` has a sequence of norms such that the limit of a convergent sequence
in `P` along which every norm is eventually constant is in `P`.

* `ConM M g`, `LipM M g`: `g` is a function on `M^ω` such that the digit `k` of a value depends on the first `k` digits
  of the argument, or on the first `k + 1`. They are the strategies of the first and of the second player in
  the games in which the players choose sequences digit by digit.
* `AD.exists_conM_or_lipM`: these games are determined. `AD.exists_seq_lipM`: countable choice for these functions.
* `IsRefNorm M P Φ`: the condition on the norms `Φ i` of `P`.
* `AD.exists_gdM`: among the moves in a position there is a best one, for the comparison of the move `ξ` with the move
  `η` by the game in which both continuations are played at the same time.
* `stM M E P Φ`: the strategy that chooses the least best move. `AD.wins_stM`: if the player on `E` has a winning
  strategy for `P`, then `stM M E P Φ` is one. It is defined from `M`, `E`, `P` and `Φ`.

`SetModel.Suslin.SecondPeriodicity` compares two reals by a game and gives a semiscale on `∀ℝ Q`, under dependent choice
for the reals. The theorem here is about strategies instead of semiscales, for moves in any countable set of ordinals.
It uses countable choice only: the boards of an infinite sequence of games are filled row by row (`exists_net`).

## Reference

* Y. N. Moschovakis, *Descriptive set theory*, Section 6E.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Strategies as functions on sequences -/

/-- The digit `k` of a value of `g` depends on the first `k` digits of the argument. -/
def ConM (M g : V) : Prop := IsFunc g (funcs omega M) (funcs omega M) ∧
  ∀ x y k, x ∈ funcs omega M → y ∈ funcs omega M → k ∈ (omega : V) → (∀ j, j ∈ k → app x j = app y j) →
    app (app g x) k = app (app g y) k

@[defn] protected theorem DP.conM {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => ConM (f c) (g c) := by unfold DerivedModel.ConM; prove_def

/-- The digit `k` of a value of `g` depends on the first `k + 1` digits of the argument. -/
def LipM (M g : V) : Prop := IsFunc g (funcs omega M) (funcs omega M) ∧
  ∀ x y k, x ∈ funcs omega M → y ∈ funcs omega M → k ∈ (omega : V) → (∀ j, j ∈ succ k → app x j = app y j) →
    app (app g x) k = app (app g y) k

@[defn] protected theorem DP.lipM {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => LipM (f c) (g c) := by unfold DerivedModel.LipM; prove_def

/-- The composition of the sequence `x` with the function `f`. -/
noncomputable def cmS (f x : V) : V := lam omega fun k => app f (app x k)

@[defn] protected theorem DT.cmS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cmS (f c) (g c) := by unfold DerivedModel.cmS; prove_def

section Games

variable {M N g f x y k i : V}

theorem app_cmS (hk : k ∈ (omega : V)) : app (cmS f x) k = app f (app x k) := app_lam hk

theorem cmS_mem (hf : IsFunc f N M) (hx : IsFunc x omega N) : cmS f x ∈ funcs omega M :=
  mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hf.app_mem (hx.app_mem hk))

theorem rst_eq_of_agree (hx : IsFunc x omega M) (hy : IsFunc y omega N) (hk : k ∈ (omega : V))
    (h : ∀ j, j ∈ k → app x j = app y j) : rst x k = rst y k := by
  have h1 := mem_omega_subset hk
  exact (hx.rst h1).isFn.ext (hy.rst h1).isFn fun j hj => by rw [hx.app_rst h1 hj, hy.app_rst h1 hj, h j hj]

/-- A countable nonempty set has an enumeration with a right inverse. -/
theorem exists_enum_inv (hM : M ≼ᶜ omega) (h0 : ∃ a, a ∈ M) :
    ∃ i c : V, IsFunc i omega M ∧ IsFunc c M omega ∧ ∀ a, a ∈ M → app i (app c a) = a := by
  obtain ⟨a₀, ha₀⟩ := h0
  obtain ⟨i, hi, h1, h2⟩ := exists_enum_omega a₀ hM
  have h3 : ∀ a, a ∈ M → _ := fun a ha =>
    let ⟨k, hk, h⟩ := h2 a ha
    lst_spec (P := fun k => k ∈ (omega : V) ∧ app i k = a) (isOrd_of_mem_omega hk) ⟨hk, h⟩
  refine ⟨i, lam M fun a => lst fun k => k ∈ (omega : V) ∧ app i k = a, hi.isFunc fun k hk =>
    (h1 k hk).elim id fun h => h ▸ ha₀, (isFn_lam _).isFunc fun a ha => ?_, fun a ha => ?_⟩
  · rw [app_lam ha]; exact (h3 a ha).2.1.1
  · rw [app_lam ha]; exact (h3 a ha).2.1.2

/-- **The games on a countable set are determined** under AD: two players choose the sequences `s` and `f` digit by
digit, and the first player wins if `B s f`. -/
theorem _root_.SetModel.AD.exists_conM_or_lipM (h : AD V) (hM : M ≼ᶜ omega) (h0 : ∃ a, a ∈ M) {B : V → V → Prop}
    (hB : DP fun c : Fin 2 → V => B (c 0) (c 1) := by prove_def) :
    (∃ g, ConM M g ∧ ∀ f, f ∈ funcs omega M → B (app g f) f) ∨
      ∃ g, LipM M g ∧ ∀ s, s ∈ funcs omega M → ¬ B s (app g s) := by
  obtain ⟨i, c, hi, hc, hic⟩ := exists_enum_inv hM h0
  have hB' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => B (f c) (g c) :=
    fun hf hg => DP.comp₂ hB hf hg
  have hiR : ∀ {w}, w ∈ Rl V → cmS i w ∈ funcs omega M := fun hw => cmS_mem hi (mem_Rl.1 hw)
  have hcR : ∀ {x}, x ∈ funcs omega M → cmS c x ∈ Rl V := fun hx => mem_Rl.2 (mem_funcs.1 (cmS_mem hc (mem_funcs.1 hx)))
  have hci : ∀ {x}, x ∈ funcs omega M → cmS i (cmS c x) = x := fun hx => by
    refine (mem_funcs.1 (hiR (hcR hx))).ext (mem_funcs.1 hx) fun k hk => ?_
    rw [app_cmS hk, app_cmS hk, hic _ ((mem_funcs.1 hx).app_mem hk)]
  have hm : ∀ {a b}, a ∈ Rl V → b ∈ Rl V → (jn a b ∈ sep (Rl V) (fun w => B (cmS i (evn w)) (cmS i (odd w))) ↔
      B (cmS i a) (cmS i b)) := fun ha hb => by
    rw [mem_sep, and_iff_right (jn_mem ha hb), evn_jn ha hb, odd_jn ha hb]
  rcases (h (sep (Rl V) fun w => B (cmS i (evn w)) (cmS i (odd w))) fun w hw => ((mem_sep).1 hw).1).lip with
    ⟨F, hF, h1⟩ | ⟨F, hF, h1⟩
  · refine .inl ⟨lam (funcs omega M) fun f => cmS i (app F (cmS c f)), ⟨(isFn_lam _).isFunc fun f hf => ?_,
      fun x y k hx hy hk hag => ?_⟩, fun f hf => ?_⟩
    · rw [app_lam hf]; exact hiR (hF.1.app_mem (hcR hf))
    · rw [app_lam hx, app_lam hy, app_cmS hk, app_cmS hk]
      refine congrArg (app i) (app_eq_of_rst (hF.1.app_mem (hcR hy)) (hF.1.app_mem (hcR hx)) hk
        (hF.2 _ _ k (hcR hx) (hcR hy) hk ?_))
      exact rst_eq_of_agree (mem_Rl.1 (hcR hx)) (mem_Rl.1 (hcR hy)) hk fun j hj => by
        have hj' := mem_omega_subset hk j hj
        rw [app_cmS hj', app_cmS hj', hag j hj]
    · rw [app_lam hf]
      have h2 := (hm (hF.1.app_mem (hcR hf)) (hcR hf)).1 (h1 _ (hcR hf))
      rwa [hci hf] at h2
  · refine .inr ⟨lam (funcs omega M) fun f => cmS i (app F (cmS c f)), ⟨(isFn_lam _).isFunc fun f hf => ?_,
      fun x y k hx hy hk hag => ?_⟩, fun f hf => ?_⟩
    · rw [app_lam hf]; exact hiR (hF.1.app_mem (hcR hf))
    · rw [app_lam hx, app_lam hy, app_cmS hk, app_cmS hk]
      refine congrArg (app i) (app_eq_of_rst (hF.1.app_mem (hcR hy)) (hF.1.app_mem (hcR hx)) hk
        (hF.2 _ _ (succ k) (hcR hx) (hcR hy) (succ_mem_omega hk) ?_))
      exact rst_eq_of_agree (mem_Rl.1 (hcR hx)) (mem_Rl.1 (hcR hy)) (succ_mem_omega hk) fun j hj => by
        have hj' := mem_omega_subset (succ_mem_omega hk) j hj
        rw [app_cmS hj', app_cmS hj', hag j hj]
    · rw [app_lam hf]
      have h2 := mt (hm (hcR hf) (hF.1.app_mem (hcR hf))).2 (h1 _ (hcR hf))
      rwa [hci hf] at h2

theorem ConM.lipM (hg : ConM M g) : LipM M g :=
  ⟨hg.1, fun x y k hx hy hk h => hg.2 x y k hx hy hk fun j hj => h j (mem_succ.2 (.inl hj))⟩

/-- The functions `g` with `LipM M g` for a countable set `M` are coded by reals. -/
theorem exists_lipM_dec (hM : M ≼ᶜ omega) (h0 : ∃ a, a ∈ M) : ∃ D : V → V, (DT fun c : Fin 1 → V => D (c 0)) ∧
    ∀ g, LipM M g → ∃ y, y ∈ Rl V ∧ D y = g := by
  obtain ⟨i, c, hi, hc, hic⟩ := exists_enum_inv hM h0
  have hiR : ∀ {w}, w ∈ Rl V → cmS i w ∈ funcs omega M := fun hw => cmS_mem hi (mem_Rl.1 hw)
  have hcR : ∀ {x}, x ∈ funcs omega M → cmS c x ∈ Rl V := fun hx => mem_Rl.2 (mem_funcs.1 (cmS_mem hc (mem_funcs.1 hx)))
  have hci : ∀ {x}, x ∈ funcs omega M → cmS i (cmS c x) = x := fun hx => by
    refine (mem_funcs.1 (hiR (hcR hx))).ext (mem_funcs.1 hx) fun k hk => ?_
    rw [app_cmS hk, app_cmS hk, hic _ ((mem_funcs.1 hx).app_mem hk)]
  refine ⟨fun y => lam (funcs omega M) fun x => cmS i (lip (sgc V) y (cmS c x)), by prove_def, fun g hg => ?_⟩
  have hF : IsLip (lam (Rl V) fun w => cmS c (app g (cmS i w))) := by
    refine isLip_of_digits ((isFn_lam _).isFunc fun w hw => ?_) fun x y k hx hy hk hag => ?_
    · rw [app_lam hw]; exact hcR (hg.1.app_mem (hiR hw))
    · rw [app_lam hx, app_lam hy, app_cmS hk, app_cmS hk]
      refine congrArg (app c) (hg.2 _ _ k (hiR hx) (hiR hy) hk fun j hj => ?_)
      have h1 := mem_omega_subset (succ_mem_omega hk)
      rw [app_cmS (h1 j hj), app_cmS (h1 j hj), ← (mem_Rl.1 hx).app_rst h1 hj, hag, (mem_Rl.1 hy).app_rst h1 hj]
  obtain ⟨y, hy, h1⟩ := isSegC_sgc.exists_lip hF
  have h2 : ∀ x, x ∈ funcs omega M → app (lam (funcs omega M) fun x => cmS i (lip (sgc V) y (cmS c x))) x =
      app g x := fun x hx => by
    rw [app_lam hx, h1 _ (hcR hx), app_lam (hcR hx), hci hx, hci (hg.1.app_mem hx)]
  exact ⟨y, hy, ((isFn_lam _).isFunc fun x hx => by rw [h2 x hx]; exact hg.1.app_mem hx).ext hg.1 h2⟩

/-- **Countable choice for strategies on a countable set.** -/
theorem _root_.SetModel.AD.exists_seq_lipM (h : AD V) (hM : M ≼ᶜ omega) (h0 : ∃ a, a ∈ M) {R : V → V → Prop}
    (hR : ∀ m, m ∈ (omega : V) → ∃ g, LipM M g ∧ R m g)
    (hd : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ G, IsFn G omega ∧ ∀ m, m ∈ (omega : V) → LipM M (app G m) ∧ R m (app G m) := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  obtain ⟨D, hD, h1⟩ := exists_lipM_dec hM h0
  have hD' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => D (f c) := fun hf =>
    hD.subst (t := fun _ => _) fun _ => hf
  obtain ⟨y, hy, h2⟩ := h.exists_seq (P := fun m y => LipM M (D y) ∧ R m (D y)) fun m hm => by
    obtain ⟨g, hg, h2⟩ := hR m hm
    obtain ⟨y, hy, rfl⟩ := h1 g hg
    exact ⟨y, hy, hg, h2⟩
  exact ⟨lam omega fun m => D (app y m), isFn_lam _, fun m hm => by rw [app_lam hm]; exact h2 m hm⟩

end Games

/-! ### Boards -/

section Boards

variable {M k : V}

/-- **Boards that are filled row by row.** A rule for the entry `k` of the board `m`, from the entries below `k` of
all boards, determines a sequence of boards. -/
theorem exists_net {G : V → V → V → V} (hG : DT fun c : Fin 3 → V => G (c 0) (c 1) (c 2))
    (h : ∀ Q k m, k ∈ (omega : V) → m ∈ (omega : V) → (∀ i, i ∈ (omega : V) → IsFunc (app Q i) k M) → G Q k m ∈ M) :
    ∃ B : V, IsFunc B omega (funcs omega M) ∧ ∀ k m, k ∈ (omega : V) → m ∈ (omega : V) →
      app (app B m) k = G (lam omega fun i => rst (app B i) k) k m := by
  have hG' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DT fun c => G (f c) (g c) (h c) :=
    fun hf hg hh => hG.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  let Q : V → V := natRec (lam omega fun _ => ∅) fun k q => lam omega fun m => snoc (app q m) (G q k m)
  have hQ : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Q (f c) := fun hf => by prove_def
  have hQ0 : Q ∅ = lam omega fun _ => ∅ := natRec_empty (by prove_def)
  have hQs : ∀ {k}, k ∈ (omega : V) → Q (succ k) = lam omega fun m => snoc (app (Q k) m) (G (Q k) k m) :=
    fun hk => natRec_succ (by prove_def) hk
  have h1 : ∀ k, k ∈ (omega : V) → IsFn (Q k) omega ∧ ∀ i, i ∈ (omega : V) → IsFunc (app (Q k) i) k M := fun k hk => by
    refine omega_induction (P := fun k => IsFn (Q k) omega ∧ ∀ i, i ∈ (omega : V) → IsFunc (app (Q k) i) k M)
      (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [hQ0]
      refine ⟨isFn_lam _, fun i hi => ?_⟩
      rw [app_lam hi]
      exact ⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩
    · rw [hQs hk]
      refine ⟨isFn_lam _, fun i hi => ?_⟩
      rw [app_lam hi]; exact isFunc_snoc (ih.2 i hi) (h _ k i hk hi ih.2)
  have hGm : ∀ {k m}, k ∈ (omega : V) → m ∈ (omega : V) → G (Q k) k m ∈ M := fun hk hm => h _ _ _ hk hm (h1 _ hk).2
  have h2 : ∀ k, k ∈ (omega : V) → ∀ j, j ∈ k → ∀ i, i ∈ (omega : V) → app (app (Q k) i) j = G (Q j) j i :=
      fun k hk => by
    refine omega_induction (P := fun k => ∀ j, j ∈ k → ∀ i, i ∈ (omega : V) → app (app (Q k) i) j = G (Q j) j i)
      (by prove_def) (fun j hj => (notMem_empty j hj).elim) (fun k hk ih j hj i hi => ?_) hk
    rw [hQs hk, app_lam hi]
    rcases mem_succ.1 hj with hj | rfl
    · rw [app_snoc_of_mem ((h1 k hk).2 i hi) (hGm hk hi) hj]; exact ih j hj i hi
    · exact app_snoc_last ((h1 _ hk).2 i hi) (hGm hk hi)
  have h3 : ∀ {m}, m ∈ (omega : V) → app (lam omega fun m => lam omega fun k => G (Q k) k m) m =
      lam omega fun k => G (Q k) k m := fun hm => app_lam hm
  have h4 : ∀ {m}, m ∈ (omega : V) → IsFunc (lam omega fun k => G (Q k) k m) omega M := fun hm =>
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hGm hk hm
  refine ⟨lam omega fun m => lam omega fun k => G (Q k) k m, (isFn_lam _).isFunc fun m hm => by
    rw [h3 hm]; exact mem_funcs.2 (h4 hm), fun k m hk hm => ?_⟩
  rw [h3 hm, app_lam hk]
  refine congrArg (fun q => G q k m) ((h1 k hk).1.ext (isFn_lam _) fun i hi => ?_)
  have hkω := mem_omega_subset hk
  rw [app_lam hi, h3 hi]
  refine ((h1 k hk).2 i hi).isFn.ext ((h4 hi).rst hkω).isFn fun j hj => ?_
  rw [(h4 hi).app_rst hkω hj, app_lam (hkω j hj)]
  exact h2 k hk j hj i hi

/-- A finite sequence that is computed downward from its last element. -/
theorem exists_row_down {F : V → V → V} (hF : DT fun c : Fin 2 → V => F (c 0) (c 1)) (hk : k ∈ (omega : V))
    (h : ∀ m v, m ∈ k → v ∈ M → F m v ∈ M) {b : V} (hb : b ∈ M) :
    ∃ r, IsFunc r (succ k) M ∧ app r k = b ∧ ∀ m, m ∈ k → app r m = F m (app r (succ m)) := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  refine omega_induction (P := fun k => (∀ m v, m ∈ k → v ∈ M → F m v ∈ M) → ∀ b, b ∈ M → ∃ r, IsFunc r (succ k) M ∧
    app r k = b ∧ ∀ m, m ∈ k → app r m = F m (app r (succ m))) (by prove_def) (fun _ b hb => ?_)
    (fun k hk ih h b hb => ?_) hk h b hb
  · refine ⟨lam (succ ∅) fun _ => b, (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hb,
      app_lam (mem_succ.2 (.inr rfl)), fun m hm => (notMem_empty m hm).elim⟩
  · have hkk : k ∈ succ k := mem_succ.2 (.inr rfl)
    obtain ⟨r, hr, h1, h2⟩ := ih (fun m v hm hv => h m v (mem_succ.2 (.inl hm)) hv) _ (h k b hkk hb)
    refine ⟨snoc r b, isFunc_snoc hr hb, app_snoc_last hr hb, fun m hm => ?_⟩
    rw [app_snoc_of_mem hr hb hm]
    rcases mem_succ.1 hm with hm | rfl
    · rw [app_snoc_of_mem hr hb (succ_mem_succ_of_mem (isOrd_of_mem_omega hk) hm)]; exact h2 m hm
    · rw [app_snoc_last hr hb]; exact h1

/-- A finite sequence that is computed upward from its first element. -/
theorem exists_row_up {F : V → V → V} (hF : DT fun c : Fin 2 → V => F (c 0) (c 1)) (hk : k ∈ (omega : V))
    (h : ∀ m v, m ∈ k → v ∈ M → F m v ∈ M) {a : V} (ha : a ∈ M) :
    ∃ r, IsFunc r (succ k) M ∧ app r ∅ = a ∧ ∀ m, m ∈ k → app r (succ m) = F m (app r m) := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have hO := isOrd_of_mem_omega hk
  have hkω := mem_omega_subset hk
  have h0 : natRec a F ∅ = a := natRec_empty (by prove_def)
  have hs : ∀ {m}, m ∈ (omega : V) → natRec a F (succ m) = F m (natRec a F m) := fun hm => natRec_succ (by prove_def) hm
  have hm : ∀ m, m ∈ (omega : V) → m ∈ succ k → natRec a F m ∈ M := fun m hm => by
    refine omega_induction (P := fun m => m ∈ succ k → natRec a F m ∈ M) (by prove_def) (fun _ => by rwa [h0])
      (fun m hm ih hmk => ?_) hm
    have h1 : m ∈ k := by
      rcases mem_succ.1 hmk with h2 | h2
      · exact hO.trans (mem_succ.2 (.inr rfl)) h2
      · exact h2 ▸ mem_succ.2 (.inr rfl)
    rw [hs hm]; exact h m _ h1 (ih (mem_succ.2 (.inl h1)))
  have hsω : succ k ⊆ omega := mem_omega_subset (succ_mem_omega hk)
  have h0k : ∅ ∈ succ k := (isOrd_empty.mem_or_subset hO).elim (fun h => mem_succ.2 (.inl h)) fun h =>
    mem_succ.2 (.inr (SetModel.ext fun z => ⟨fun hz => (notMem_empty z hz).elim, fun hz => h z hz⟩))
  refine ⟨lam (succ k) (natRec a F), (isFn_lam _).isFunc fun i hi => ?_, by rw [app_lam h0k, h0], fun m hmk => ?_⟩
  · rw [app_lam hi]; exact hm i (hsω i hi) hi
  · rw [app_lam (succ_mem_succ_of_mem hO hmk), app_lam (mem_succ.2 (.inl hmk)), hs (hkω m hmk)]

/-- A sequence of ordinals that does not increase from some place on is eventually constant. -/
theorem exists_ev_const {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) {N : V} (hN : N ∈ (omega : V))
    (hO : ∀ m, m ∈ (omega : V) → N ⊆ m → IsOrd (F m))
    (h : ∀ m, m ∈ (omega : V) → N ⊆ m → F (succ m) ⊆ F m) :
    ∃ N', N' ∈ (omega : V) ∧ N ⊆ N' ∧ ∀ m, m ∈ (omega : V) → N' ⊆ m → F m = F N' := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨β, -, ⟨N', hN', hNN', rfl⟩, h1⟩ := (hO N hN (Subset.refl N)).exists_least
    (P := fun β => ∃ m, m ∈ (omega : V) ∧ N ⊆ m ∧ β = F m) ⟨N, hN, Subset.refl N, rfl⟩ (by prove_def)
  refine ⟨N', hN', hNN', fun m hm hN'm => ?_⟩
  have h2 : F m ⊆ F N' := by
    refine omega_induction (P := fun m => N' ⊆ m → F m ⊆ F N') (by prove_def) (fun h3 => ?_) (fun m hm ih h3 => ?_)
      hm hN'm
    · rw [show N' = ∅ from SetModel.ext fun z => ⟨h3 z, fun hz => (notMem_empty z hz).elim⟩]; exact Subset.refl _
    · by_cases h4 : N' = succ m
      · rw [← h4]; exact Subset.refl _
      · have h5 : N' ⊆ m := by
          rcases (isOrd_of_mem_omega hN').mem_or_subset (isOrd_of_mem_omega hm) with h5 | h5
          · exact (isOrd_of_mem_omega hm).1 _ h5
          · rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hN') with h6 | h6
            · refine (h4 (SetModel.ext fun z => ⟨h3 z, fun hz => ?_⟩)).elim
              exact (mem_succ.1 hz).elim (fun h => (isOrd_of_mem_omega hN').trans h h6) fun h => h ▸ h6
            · exact h6
        exact Subset.trans (h m hm (Subset.trans hNN' h5)) (ih h5)
  exact ((hO m hm (Subset.trans hNN' hN'm)).mem_or_subset (hO N' hN' hNN')).elim
    (fun h3 => (h1 _ h3 ⟨m, hm, Subset.trans hNN' hN'm, rfl⟩).elim) fun h3 =>
      SetModel.ext fun z => ⟨h2 z, h3 z⟩

end Boards

/-! ### The comparison games -/

/-- The norms `Φ_i` on the set `P` refine each other, and the limit of a convergent sequence in `P ∩ M^ω` on which
each norm is eventually constant is in `P`. -/
structure IsRefNorm (M P Φ : V) : Prop where
  isOrd : ∀ i x, i ∈ (omega : V) → x ∈ funcs omega M → x ∈ P → IsOrd (app (app Φ i) x)
  mono : ∀ i j x y, i ∈ (omega : V) → j ∈ (omega : V) → i ⊆ j → x ∈ funcs omega M → y ∈ funcs omega M → x ∈ P →
    y ∈ P → app (app Φ j) x ⊆ app (app Φ j) y → app (app Φ i) x ⊆ app (app Φ i) y
  lim : ∀ B p, IsFunc B omega (funcs omega M) → p ∈ funcs omega M → (∀ m, m ∈ (omega : V) → app B m ∈ P) →
    (∀ k m, m ∈ (omega : V) → k ∈ m → app (app B m) k = app p k) →
    (∀ i, i ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ m, m ∈ (omega : V) → N ⊆ m →
      app (app Φ i) (app B m) = app (app Φ i) (app B N)) → p ∈ P

open Classical in
/-- The first board of the comparison game at the position `t` with the move `ξ`. The opponent chooses the digits
of `s` and the player the digits of `f`; on this board the player moves at the places in `E`. -/
noncomputable def bdX (E t ξ s f : V) : V := lam omega fun k => if k ∈ dom t then app t k else if k = dom t then ξ else
  if k ∈ E then app f k else app s k

open Classical in
@[defn] protected theorem DT.bdX {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) : DT fun c => bdX (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.bdX; prove_def

open Classical in
/-- The second board of the comparison game at the position `t`: here the opponent moves at the places in `E`, and he
chooses the first move after `t`. -/
noncomputable def bdY (E t s f : V) : V := lam omega fun k => if k ∈ dom t then app t k else if k = dom t then app s k else
  if k ∈ E then app s k else app f k

open Classical in
@[defn] protected theorem DT.bdY {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => bdY (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.bdY; prove_def

/-- The move `ξ` at the position `t` is at least as good as every other move: the player wins the game in which he
has to reach the payoff `P` with this move, with a value of the norm that is not larger, if the opponent
reaches it with a move of his choice. -/
def GdM (M E P Φ t ξ : V) : Prop := ∃ g, LipM M g ∧ ∀ s, s ∈ funcs omega M → bdY E t s (app g s) ∈ P →
  bdX E t ξ s (app g s) ∈ P ∧
    app (app Φ (dom t)) (bdX E t ξ s (app g s)) ⊆ app (app Φ (dom t)) (bdY E t s (app g s))

@[defn] protected theorem DP.gdM {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => GdM (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold DerivedModel.GdM; prove_def

open Classical in
/-- The digits below `k` that the player has chosen, on the boards `u` and `v`. -/
noncomputable def fTl (E n a₀ u v k : V) : V := lam omega fun j => if j ∈ k ∧ j ∉ succ n then
  if j ∈ E then app u j else app v j else a₀

open Classical in
@[defn] protected theorem DT.fTl {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => fTl (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold DerivedModel.fTl; prove_def

open Classical in
/-- The rule for a sequence of boards on which the opponent wins each comparison game. -/
noncomputable def rlA (E t a₀ Ξ g Q k m : V) : V := if k ∈ dom t then app t k else if k = dom t then app Ξ m else
  if k ∈ E then if m = ∅ then a₀ else
      app (app (app g (sUnion m)) (fTl E (dom t) a₀ (app Q (sUnion m)) (app Q m) k)) k
    else app (app (app g m) (fTl E (dom t) a₀ (app Q m) (app Q (succ m)) k)) k

open Classical in
@[defn] protected theorem DT.rlA {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DT fun c => rlA (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  unfold DerivedModel.rlA; prove_def

section Compare

variable {M E P Φ t ξ s f a₀ k u v : V}

theorem bd_mem {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ k, k ∈ (omega : V) → F k ∈ M) :
    lam omega F ∈ funcs omega M :=
  mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact h k hk)

theorem bdX_mem (ht : t ∈ FinSeq M) (hξ : ξ ∈ M) (hs : s ∈ funcs omega M) (hf : f ∈ funcs omega M) :
    bdX E t ξ s f ∈ funcs omega M := by
  classical
  refine bd_mem (by prove_def) fun k hk => ?_
  split_ifs with h1 h2 h3
  exacts [(mem_FinSeq_dom ht).2.app_mem h1, hξ, (mem_funcs.1 hf).app_mem hk, (mem_funcs.1 hs).app_mem hk]

theorem bdY_mem (ht : t ∈ FinSeq M) (hs : s ∈ funcs omega M) (hf : f ∈ funcs omega M) :
    bdY E t s f ∈ funcs omega M := by
  classical
  refine bd_mem (by prove_def) fun k hk => ?_
  split_ifs with h1 h2 h3
  exacts [(mem_FinSeq_dom ht).2.app_mem h1, (mem_funcs.1 hs).app_mem hk, (mem_funcs.1 hs).app_mem hk,
    (mem_funcs.1 hf).app_mem hk]

theorem fTl_mem {n : V} (ha : a₀ ∈ M) (hu : ∀ j, j ∈ k → app u j ∈ M) (hv : ∀ j, j ∈ k → app v j ∈ M) :
    fTl E n a₀ u v k ∈ funcs omega M := by
  classical
  refine bd_mem (by prove_def) fun j hj => ?_
  split_ifs with h1 h2
  exacts [hu j h1.1, hv j h1.1, ha]

/-- **A best move exists.** Otherwise the opponent wins the comparison game for every move. His strategies, played
against each other on a sequence of boards, give a sequence in `P` with descending values of a norm. -/
theorem _root_.SetModel.AD.exists_gdM (h : AD V) (hM : M ≼ᶜ omega) (h0 : ∃ a, a ∈ M) (hN : IsRefNorm M P Φ)
    (ht : t ∈ FinSeq M) : ∃ ξ, ξ ∈ M ∧ GdM M E P Φ t ξ := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hn, htf⟩ := mem_FinSeq_dom ht
  obtain ⟨n, hnd⟩ : ∃ n, n = dom t := ⟨_, rfl⟩
  rw [← hnd] at hn htf
  have hnO := isOrd_of_mem_omega hn
  obtain ⟨a₀, ha₀⟩ := h0
  obtain ⟨i, c, hi, hc, hic⟩ := exists_enum_inv hM ⟨a₀, ha₀⟩
  -- the strategies of the opponent
  let R : V → V → Prop := fun ξ g => ConM M g ∧ ∀ f, f ∈ funcs omega M → bdY E t (app g f) f ∈ P ∧
    (bdX E t ξ (app g f) f ∈ P → app (app Φ n) (bdY E t (app g f) f) ∈ app (app Φ n) (bdX E t ξ (app g f) f))
  have hR : ∀ ξ, ξ ∈ M → ∃ g, R ξ g := fun ξ hξ => by
    rcases h.exists_conM_or_lipM hM ⟨a₀, ha₀⟩ (B := fun s f => bdY E t s f ∈ P ∧ (bdX E t ξ s f ∈ P →
      app (app Φ n) (bdY E t s f) ∈ app (app Φ n) (bdX E t ξ s f))) with ⟨g, hg, h1⟩ | ⟨g, hg, h1⟩
    · exact ⟨g, hg, h1⟩
    · refine (hcon ξ hξ ⟨g, hg, fun s hs hY => ?_⟩).elim
      have h2 := h1 s hs
      push Not at h2
      obtain ⟨h3, h4⟩ := h2 hY
      have hgs := hg.1.app_mem hs
      rw [← hnd]
      exact ⟨h3, ((hN.isOrd n _ hn (bdY_mem ht hs hgs) hY).mem_or_subset
        (hN.isOrd n _ hn (bdX_mem ht hξ hs hgs) h3)).resolve_left h4⟩
  obtain ⟨G, -, hG⟩ := h.exists_seq_lipM hM ⟨a₀, ha₀⟩ (R := fun j g => R (app i j) g) fun j hj => by
    obtain ⟨g, hg⟩ := hR _ (hi.app_mem hj)
    exact ⟨g, hg.1.lipM, hg⟩
  have hG' : ∀ ξ, ξ ∈ M → R ξ (app G (app c ξ)) := fun ξ hξ => by
    have h1 := (hG _ (hc.app_mem hξ)).2
    rwa [hic ξ hξ] at h1
  -- the first moves
  obtain ⟨A₀, hA₀, hA₀'⟩ : ∃ A₀, A₀ ∈ funcs omega M ∧ ∀ k, k ∈ (omega : V) → app A₀ k = a₀ :=
    ⟨_, bd_mem (F := fun _ => a₀) (by prove_def) fun _ _ => ha₀, fun k hk => app_lam hk⟩
  let X : V → V := natRec a₀ fun _ ξ => app (app (app G (app c ξ)) A₀) n
  have hX : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => X (f c) := fun hf => by prove_def
  have hX0 : X ∅ = a₀ := natRec_empty (by prove_def)
  have hXs : ∀ {m}, m ∈ (omega : V) → X (succ m) = app (app (app G (app c (X m))) A₀) n := fun hm =>
    natRec_succ (by prove_def) hm
  have hXM : ∀ m, m ∈ (omega : V) → X m ∈ M := fun m hm =>
    omega_induction (P := fun m => X m ∈ M) (by prove_def) (by rwa [hX0]) (fun m hm ih => by
      rw [hXs hm]; exact (mem_funcs.1 ((hG' _ ih).1.1.app_mem hA₀)).app_mem hn) hm
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = lam (omega : V) X := ⟨_, rfl⟩
  have hΞ' : ∀ {m}, m ∈ (omega : V) → app Ξ m = X m := fun hm => by rw [hΞ, app_lam hm]
  obtain ⟨g, hg⟩ : ∃ g, g = lam (omega : V) fun m => app G (app c (X m)) := ⟨_, rfl⟩
  have hg' : ∀ {m}, m ∈ (omega : V) → R (X m) (app g m) := fun hm => by
    rw [hg, app_lam hm]; exact hG' _ (hXM _ hm)
  have hgM : ∀ {m f k}, m ∈ (omega : V) → f ∈ funcs omega M → k ∈ (omega : V) → app (app (app g m) f) k ∈ M :=
    fun hm hf hk => (mem_funcs.1 ((hg' hm).1.1.app_mem hf)).app_mem hk
  have hsU : ∀ {m}, m ∈ (omega : V) → sUnion (succ m) = m := fun hm => sUnion_succ (isOrd_of_mem_omega hm).1
  -- the boards
  obtain ⟨B, hB, hB'⟩ := exists_net (M := M) (G := fun Q k m => rlA E t a₀ Ξ g Q k m) (by prove_def)
    fun Q k m hk hm hQ => by
      have hq : ∀ i, i ∈ (omega : V) → ∀ j, j ∈ k → app (app Q i) j ∈ M := fun i hi j hj => (hQ i hi).app_mem hj
      unfold rlA
      split_ifs with h1 h2 h3 h4
      · exact htf.app_mem (hnd ▸ h1)
      · rw [hΞ' hm]; exact hXM m hm
      · exact ha₀
      · obtain ⟨m', hm', rfl⟩ := (omega_cases hm).resolve_left h4
        rw [hsU hm']
        exact hgM hm' (fTl_mem ha₀ (hq _ hm') (hq _ hm)) hk
      · exact hgM hm (fTl_mem ha₀ (hq _ hm) (hq _ (succ_mem_omega hm))) hk
  have hBf : ∀ {m}, m ∈ (omega : V) → IsFunc (app B m) omega M := fun hm => mem_funcs.1 (hB.app_mem hm)
  -- the moves of the player in the game number `m`
  let f : V → V := fun m => fTl E n a₀ (app B m) (app B (succ m)) omega
  have hf : ∀ {m}, m ∈ (omega : V) → f m ∈ funcs omega M := fun hm =>
    fTl_mem ha₀ (fun j hj => (hBf hm).app_mem hj) fun j hj => (hBf (succ_mem_omega hm)).app_mem hj
  have hfk : ∀ {m k}, m ∈ (omega : V) → k ∈ (omega : V) → k ∉ succ n → app (f m) k =
      if k ∈ E then app (app B m) k else app (app B (succ m)) k := fun {m k} hm hk hkn => by
    change app (fTl E n a₀ _ _ omega) k = _
    rw [fTl, app_lam hk, ite_eq_left ⟨hk, hkn⟩]
  have hfa : ∀ {m k}, m ∈ (omega : V) → k ∈ succ n → app (f m) k = a₀ := fun {m k} hm hkn => by
    change app (fTl E n a₀ _ _ omega) k = _
    rw [fTl, app_lam (mem_omega_subset (succ_mem_omega hn) k hkn), ite_eq_right fun h => h.2 hkn]
  have hft : ∀ {m k}, m ∈ (omega : V) → k ∈ (omega : V) → app (app (app g m)
      (fTl E n a₀ (app (lam omega fun i => rst (app B i) k) m) (app (lam omega fun i => rst (app B i) k) (succ m)) k)) k =
        app (app (app g m) (f m)) k := fun {m k} hm hk => by
    have hm' := succ_mem_omega hm
    have hkω := mem_omega_subset hk
    rw [app_lam hm, app_lam hm']
    have h1 : ∀ {m}, m ∈ (omega : V) → ∀ j, j ∈ k → app (rst (app B m) k) j = app (app B m) j :=
      fun hm j hj => (hBf hm).app_rst hkω hj
    refine (hg' hm).1.2 _ _ k (fTl_mem ha₀ (fun j hj => ?_) fun j hj => ?_) (hf hm) hk fun j hj => ?_
    · rw [h1 hm j hj]; exact (hBf hm).app_mem (hkω j hj)
    · rw [h1 hm' j hj]; exact (hBf hm').app_mem (hkω j hj)
    · have hj' := hkω j hj
      change _ = app (fTl E n a₀ _ _ omega) j
      rw [fTl, fTl, app_lam hj', app_lam hj', h1 hm j hj, h1 hm' j hj]
      simp only [hj, hj', true_and]
  have hYm : ∀ {m}, m ∈ (omega : V) → bdY E t (app (app g m) (f m)) (f m) = app B (succ m) := fun {m} hm => by
    have hm' := succ_mem_omega hm
    have hs := (hg' hm).1.1.app_mem (hf hm)
    refine (mem_funcs.1 (bdY_mem ht hs (hf hm))).ext (hBf hm') fun k hk => ?_
    rw [bdY, app_lam hk, hB' k _ hk hm', ← hnd]
    simp only [rlA, ← hnd]
    split_ifs with h1 h2 h3 h4
    · rfl
    · subst h2
      rw [hΞ' hm', hXs hm, ← (show app g m = app G (app c (X m)) by rw [hg, app_lam hm])]
      exact (hg' hm).1.2 _ _ k (hf hm) hA₀ hk fun j hj => by
        rw [hfa hm (mem_succ.2 (.inl hj)), hA₀' j (mem_omega_subset hk j hj)]
    · exact (succ_ne_empty _ h4).elim
    · rw [hsU hm, hft hm hk]
    · have hkn : k ∉ succ n := fun h => (mem_succ.1 h).elim h1 h2
      rw [hfk hm hk hkn, ite_eq_right h3, hB' k _ hk hm']
      simp only [rlA, ← hnd, h1, h2, h3, ite_false]
  have hXm : ∀ {m}, m ∈ (omega : V) → bdX E t (X m) (app (app g m) (f m)) (f m) = app B m := fun {m} hm => by
    have hs := (hg' hm).1.1.app_mem (hf hm)
    refine (mem_funcs.1 (bdX_mem ht (hXM m hm) hs (hf hm))).ext (hBf hm) fun k hk => ?_
    rw [bdX, app_lam hk, hB' k _ hk hm, ← hnd]
    simp only [rlA, ← hnd]
    by_cases h1 : k ∈ n
    · simp only [h1, ite_true]
    by_cases h2 : k = n
    · subst h2; simp only [h1, ite_false, ite_true]; exact (hΞ' hm).symm
    have hkn : k ∉ succ n := fun h => (mem_succ.1 h).elim h1 h2
    by_cases h3 : k ∈ E
    · rw [hfk hm hk hkn, hB' k _ hk hm]
      simp only [rlA, ← hnd, h1, h2, h3, ite_false, ite_true]
    · simp only [h1, h2, h3, ite_false]
      exact (hft hm hk).symm
  -- the values descend
  have key : ∀ {m}, m ∈ (omega : V) → app B (succ m) ∈ P ∧
      (app B m ∈ P → app (app Φ n) (app B (succ m)) ∈ app (app Φ n) (app B m)) := fun hm => by
    have h1 := (hg' hm).2 (f _) (hf hm)
    rwa [hYm hm, hXm hm] at h1
  exact not_descending_from (F := fun m => app (app Φ n) (app B (succ m))) (by prove_def) empty_mem_omega
    fun m hm _ => (key (succ_mem_omega hm)).2 (key hm).1

end Compare

/-! ### The canonical strategy -/

/-- The strategy that chooses the least best move. -/
noncomputable def stM (M E P Φ : V) : V :=
  lam (FinSeq M) fun t => lst fun ξ => ξ ∈ M ∧ (dom t ∈ E → GdM M E P Φ t ξ)

@[defn] protected theorem DT.stM {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => stM (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.stM; prove_def

open Classical in
/-- The digits up to `k` that the opponent has chosen, on the boards `u` and `v`; the last one is `a`. -/
noncomputable def sTl (E u v k a : V) : V := lam omega fun j => if j ∈ k then if j ∈ E then app u j else app v j else a

open Classical in
@[defn] protected theorem DT.sTl {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) : DT fun c => sTl (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.sTl; prove_def

/-- The answer at the place `k` of the strategy `app g m` on the boards `m` and `m + 1`, if the opponent plays `a`. -/
noncomputable def ansB (E g Q k m a : V) : V := app (app (app g m) (sTl E (app Q m) (app Q (succ m)) k a)) k

@[defn] protected theorem DT.ansB {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => ansB (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold DerivedModel.ansB; prove_def

/-- The entries `k` of the boards `0, …, k`. For `k ∈ E` they are computed from the first board on, which follows
`σ`; for `k ∉ E` they are computed from the board `k` down, where the play `p` is copied. -/
def IsRow (M E σ g p Q k r : V) : Prop := IsFunc r (succ k) M ∧
  (k ∈ E → app r ∅ = app σ (app Q ∅) ∧ ∀ m, m ∈ k → app r (succ m) = ansB E g Q k m (app r m)) ∧
  (k ∉ E → app r k = app p k ∧ ∀ m, m ∈ k → app r m = ansB E g Q k m (app r (succ m)))

@[defn] protected theorem DP.isRow {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DP fun c => IsRow (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  unfold DerivedModel.IsRow; prove_def

open Classical in
/-- The rule for the boards of the third periodicity theorem. -/
noncomputable def rlB (M E σ g p Q k m : V) : V :=
  if m ∈ succ k then app (leastSeq (sep (FinSeq M) fun r => IsRow M E σ g p Q k r)) m else app p k

open Classical in
@[defn] protected theorem DT.rlB {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DT fun c => rlB (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  unfold DerivedModel.rlB; prove_def

section Canonical

variable {M E P Φ κ σ g p Q k u v a : V}

theorem sTl_mem (ha : a ∈ M) (hu : ∀ j, j ∈ k → app u j ∈ M) (hv : ∀ j, j ∈ k → app v j ∈ M) :
    sTl E u v k a ∈ funcs omega M := by
  classical
  refine bd_mem (by prove_def) fun j hj => ?_
  split_ifs with h1 h2
  exacts [hu j h1, hv j h1, ha]

theorem exists_isRow (hσ : IsFunc σ (FinSeq M) M) (hg : ∀ m, m ∈ (omega : V) → LipM M (app g m))
    (hp : IsFunc p omega M) (hk : k ∈ (omega : V)) (hQ : ∀ i, i ∈ (omega : V) → IsFunc (app Q i) k M) :
    ∃ r, IsRow M E σ g p Q k r := by
  have h1 : ∀ m v, m ∈ k → v ∈ M → ansB E g Q k m v ∈ M := fun m v hm hv => by
    have hm' := mem_omega_subset hk m hm
    exact (mem_funcs.1 ((hg m hm').1.app_mem (sTl_mem hv (fun j hj => (hQ m hm').app_mem hj)
      fun j hj => (hQ _ (succ_mem_omega hm')).app_mem hj))).app_mem hk
  by_cases hE : k ∈ E
  · obtain ⟨r, hr, h2, h3⟩ := exists_row_up (F := fun m v => ansB E g Q k m v) (by prove_def) hk h1
      (hσ.app_mem (mem_FinSeq.2 ⟨k, hk, hQ ∅ empty_mem_omega⟩))
    exact ⟨r, hr, fun _ => ⟨h2, h3⟩, fun h => (h hE).elim⟩
  · obtain ⟨r, hr, h2, h3⟩ := exists_row_down (F := fun m v => ansB E g Q k m v) (by prove_def) hk h1
      (hp.app_mem hk)
    exact ⟨r, hr, fun h => (hE h).elim, fun _ => ⟨h2, h3⟩⟩

/-- **Canonical winning strategies** (third periodicity). Let `M` be a countable set of ordinals, and let `P` be a payoff
with norms as in `IsRefNorm`. If the player on `E` wins the game on `M`, then the strategy `stM M E P Φ`, which is
defined from `M`, wins. -/
theorem _root_.SetModel.AD.wins_stM (h : AD V) (hM : M ≼ᶜ omega) (hκ : IsOrd κ) (hMκ : M ⊆ κ) (hN : IsRefNorm M P Φ)
    (hσ : Wins M σ E P) : Wins M (stM M E P Φ) E P := by
  classical
  have h0 : ∃ a, a ∈ M := ⟨_, hσ.1.app_mem (empty_mem_FinSeq M)⟩
  have hst : ∀ t, t ∈ FinSeq M → app (stM M E P Φ) t ∈ M ∧ (dom t ∈ E → GdM M E P Φ t (app (stM M E P Φ) t)) :=
      fun t ht => by
    have h1 : ∃ ξ, ξ ∈ M ∧ (dom t ∈ E → GdM M E P Φ t ξ) := by
      obtain ⟨ξ, hξ, h1⟩ := h.exists_gdM (E := E) hM h0 hN ht
      exact ⟨ξ, hξ, fun _ => h1⟩
    obtain ⟨ξ, hξ, h1⟩ := h1
    rw [stM, app_lam ht]
    exact (lst_spec (P := fun ξ => ξ ∈ M ∧ (dom t ∈ E → GdM M E P Φ t ξ)) (hκ.mem (hMκ ξ hξ)) ⟨hξ, h1⟩).2.1
  refine ⟨(isFn_lam _).isFunc fun t ht => (hst t ht).1, fun p hp hfol => ?_⟩
  have hpt : ∀ {m}, m ∈ (omega : V) → rst p m ∈ FinSeq M := fun hm => hp.rst_mem_FinSeq hm
  have hpd : ∀ {m}, m ∈ (omega : V) → dom (rst p m) = m := fun hm => (hp.rst (mem_omega_subset hm)).dom_eq
  -- the strategies that compare the moves of the play with other moves
  obtain ⟨g, -, hg⟩ := h.exists_seq_lipM hM h0 (R := fun m g => (m ∈ E → ∀ s, s ∈ funcs omega M →
      bdY E (rst p m) s (app g s) ∈ P → bdX E (rst p m) (app p m) s (app g s) ∈ P ∧
        app (app Φ (dom (rst p m))) (bdX E (rst p m) (app p m) s (app g s)) ⊆
          app (app Φ (dom (rst p m))) (bdY E (rst p m) s (app g s))) ∧
      (m ∉ E → ∀ s, s ∈ funcs omega M → app g s = s)) fun m hm => by
    by_cases hE : m ∈ E
    · obtain ⟨g, hg, h1⟩ := (hst _ (hpt hm)).2 (by rwa [hpd hm])
      rw [← hfol m hm hE] at h1
      exact ⟨g, hg, fun _ => h1, fun h => (h hE).elim⟩
    · refine ⟨lam (funcs omega M) fun s => s, ⟨(isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hs,
        fun x y k hx hy hk hag => ?_⟩, fun h => (hE h).elim, fun _ s hs => app_lam hs⟩
      rw [app_lam hx, app_lam hy]; exact hag k (mem_succ.2 (.inr rfl))
  -- the boards
  have hrow : ∀ Q k, k ∈ (omega : V) → (∀ i, i ∈ (omega : V) → IsFunc (app Q i) k M) →
      IsRow M E σ g p Q k (leastSeq (sep (FinSeq M) fun r => IsRow M E σ g p Q k r)) := fun Q k hk hQ => by
    obtain ⟨r, hr⟩ := exists_isRow (E := E) hσ.1 (fun m hm => (hg m hm).1) hp hk hQ
    exact ((mem_sep).1 (leastSeq_spec hκ (fun z hz => FinSeq_mono hMκ z ((mem_sep).1 hz).1)
      ⟨r, (mem_sep).2 ⟨mem_FinSeq.2 ⟨_, succ_mem_omega hk, hr.1⟩, hr⟩⟩).1).2
  obtain ⟨B, hB, hB'⟩ := exists_net (M := M) (G := fun Q k m => rlB M E σ g p Q k m) (by prove_def)
    fun Q k m hk hm hQ => by
      unfold rlB
      split_ifs with h1
      · exact (hrow Q k hk hQ).1.app_mem h1
      · exact hp.app_mem hk
  have hBf : ∀ {m}, m ∈ (omega : V) → IsFunc (app B m) omega M := fun hm => mem_funcs.1 (hB.app_mem hm)
  -- the moves of the opponent on the boards `m` and `m + 1`
  let s : V → V := fun m => sTl E (app B m) (app B (succ m)) omega ∅
  have hs : ∀ {m}, m ∈ (omega : V) → s m ∈ funcs omega M := fun {m} hm => by
    refine bd_mem (by prove_def) fun j hj => ?_
    rw [ite_eq_left hj]
    split_ifs
    exacts [(hBf hm).app_mem hj, (hBf (succ_mem_omega hm)).app_mem hj]
  have hsk : ∀ {m k}, m ∈ (omega : V) → k ∈ (omega : V) → app (s m) k =
      if k ∈ E then app (app B m) k else app (app B (succ m)) k := fun {m k} hm hk => by
    change app (sTl E _ _ omega ∅) k = _
    rw [sTl, app_lam hk, ite_eq_left hk]
  -- the entries of the boards
  obtain ⟨Q, hQ⟩ : ∃ Q : V → V, Q = fun k => lam omega fun i => rst (app B i) k := ⟨_, rfl⟩
  have hQi : ∀ {k i}, i ∈ (omega : V) → app (Q k) i = rst (app B i) k := fun hi => by rw [hQ]; exact app_lam hi
  have hQf : ∀ {k}, k ∈ (omega : V) → ∀ i, i ∈ (omega : V) → IsFunc (app (Q k) i) k M := fun hk i hi => by
    rw [hQi hi]; exact (hBf hi).rst (mem_omega_subset hk)
  have hBk : ∀ {k m}, k ∈ (omega : V) → m ∈ (omega : V) → app (app B m) k = rlB M E σ g p (Q k) k m := fun hk hm => by
    rw [hB' _ _ hk hm, hQ]
  have hB1 : ∀ {k m}, k ∈ (omega : V) → m ∈ (omega : V) → k ∈ m → app (app B m) k = app p k := fun {k m} hk hm hkm => by
    rw [hBk hk hm, rlB, ite_eq_right fun h1 => ?_]
    rcases mem_succ.1 h1 with h1 | h1
    · exact mem_irrefl _ ((isOrd_of_mem_omega hk).trans hkm h1)
    · exact mem_irrefl _ (h1 ▸ hkm)
  have hB2 : ∀ {k m}, k ∈ (omega : V) → m ∈ succ k → app (app B m) k =
      app (leastSeq (sep (FinSeq M) fun r => IsRow M E σ g p (Q k) k r)) m := fun hk hm => by
    rw [hBk hk (mem_omega_subset (succ_mem_omega hk) _ hm), rlB, ite_eq_left hm]
  have hans : ∀ {k m a}, k ∈ (omega : V) → m ∈ k → a ∈ M → a = app (s m) k →
      ansB E g (Q k) k m a = app (app (app g m) (s m)) k := fun {k m a} hk hmk haM ha => by
    have hkω := mem_omega_subset hk
    have hm := hkω m hmk
    have hm' := succ_mem_omega hm
    have h1 : ∀ {m}, m ∈ (omega : V) → ∀ j, j ∈ k → app (rst (app B m) k) j = app (app B m) j :=
      fun hm j hj => (hBf hm).app_rst hkω hj
    unfold ansB
    rw [hQi hm, hQi hm']
    refine (hg m hm).1.2 _ _ k (sTl_mem haM (fun j hj => ?_) fun j hj => ?_) (hs hm) hk fun j hj => ?_
    · rw [h1 hm j hj]; exact (hBf hm).app_mem (hkω j hj)
    · rw [h1 hm' j hj]; exact (hBf hm').app_mem (hkω j hj)
    · have hj' := mem_omega_subset (succ_mem_omega hk) j hj
      rcases mem_succ.1 hj with hj | rfl
      · rw [hsk hm hj', sTl, app_lam hj', ite_eq_left hj, h1 hm j hj, h1 hm' j hj]
      · rw [sTl, app_lam hj', ite_eq_right (mem_irrefl _), ha]
  have hgk : ∀ {k m}, k ∈ (omega : V) → m ∈ k → app (app (app g m) (s m)) k =
      if k ∈ E then app (app B (succ m)) k else app (app B m) k := fun {k m} hk hmk => by
    have hm := mem_omega_subset hk m hmk
    have hm' := succ_mem_omega hm
    have h1 := hrow (Q k) k hk (hQf hk)
    have h2 : m ∈ succ k := mem_succ.2 (.inl hmk)
    have h3 : succ m ∈ succ k := succ_mem_succ_of_mem (isOrd_of_mem_omega hk) hmk
    by_cases hE : k ∈ E
    · rw [ite_eq_left hE, hB2 hk h3, (h1.2.1 hE).2 m hmk, ← hB2 hk h2]
      exact (hans hk hmk ((hBf hm).app_mem hk) (by rw [hsk hm hk, ite_eq_left hE])).symm
    · rw [ite_eq_right hE, hB2 hk h2, (h1.2.2 hE).2 m hmk, ← hB2 hk h3]
      exact (hans hk hmk ((hBf hm').app_mem hk) (by rw [hsk hm hk, ite_eq_right hE])).symm
  have h0k : ∀ {k}, k ∈ (omega : V) → ∅ ∈ succ k := fun {k} hk => by
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · exact mem_succ.2 (.inr rfl)
    · have h1 := isOrd_empty.mem_or_subset (isOrd_of_mem_omega hk)
      refine mem_succ.2 (.inl (h1.resolve_right fun h2 => notMem_empty j (h2 j (mem_succ.2 (.inr rfl)))))
  -- the first board follows `σ`
  have hP0 : app B ∅ ∈ P := hσ.2 _ (hBf empty_mem_omega) fun k hk hE => by
    rw [hB2 hk (h0k hk), ((hrow (Q k) k hk (hQf hk)).2.1 hE).1, hQi empty_mem_omega]
  -- the step from one board to the next
  have hstep : ∀ {m}, m ∈ (omega : V) → app B m ∈ P → app B (succ m) ∈ P ∧
      app (app Φ m) (app B (succ m)) ⊆ app (app Φ m) (app B m) := fun {m} hm hPm => by
    have hm' := succ_mem_omega hm
    have hmO := isOrd_of_mem_omega hm
    have hmm : m ∈ succ m := mem_succ.2 (.inr rfl)
    have hgs := (hg m hm).1.1.app_mem (hs hm)
    have hlt : ∀ {k}, k ∈ (omega : V) → k ∉ m → k ≠ m → m ∈ k := fun hk h1 h2 =>
      ((hmO.trichotomy (isOrd_of_mem_omega hk)).resolve_right fun h => h.elim (fun h => h2 h.symm) h1)
    by_cases hE : m ∈ E
    · have hY : bdY E (rst p m) (s m) (app (app g m) (s m)) = app B m := by
        refine (mem_funcs.1 (bdY_mem (hpt hm) (hs hm) hgs)).ext (hBf hm) fun k hk => ?_
        rw [bdY, app_lam hk, hpd hm]
        split_ifs with h1 h2 h3
        · rw [hp.app_rst (mem_omega_subset hm) h1, hB1 hk hm h1]
        · subst h2; rw [hsk hm hk, ite_eq_left hE]
        · rw [hsk hm hk, ite_eq_left h3]
        · rw [hgk hk (hlt hk h1 h2), ite_eq_right h3]
      have hX : bdX E (rst p m) (app p m) (s m) (app (app g m) (s m)) = app B (succ m) := by
        refine (mem_funcs.1 (bdX_mem (hpt hm) (hp.app_mem hm) (hs hm) hgs)).ext (hBf hm') fun k hk => ?_
        rw [bdX, app_lam hk, hpd hm]
        split_ifs with h1 h2 h3
        · rw [hp.app_rst (mem_omega_subset hm) h1, hB1 hk hm' (mem_succ.2 (.inl h1))]
        · subst h2; exact (hB1 hk hm' hmm).symm
        · rw [hgk hk (hlt hk h1 h2), ite_eq_left h3]
        · rw [hsk hm hk, ite_eq_right h3]
      have h1 := (hg m hm).2.1 hE _ (hs hm)
      rw [hY, hX, hpd hm] at h1
      exact h1 hPm
    · have h1 : app B (succ m) = app B m := (hBf hm').ext (hBf hm) fun k hk => by
        by_cases h1 : k ∈ m
        · rw [hB1 hk hm h1, hB1 hk hm' (mem_succ.2 (.inl h1))]
        by_cases h2 : k = m
        · subst h2
          rw [hB1 hk hm' hmm, hB2 hk hmm, ((hrow (Q k) k hk (hQf hk)).2.2 hE).1]
        have h3 := hgk hk (hlt hk h1 h2)
        rw [(hg m hm).2.2 hE _ (hs hm), hsk hm hk] at h3
        split_ifs at h3
        exacts [h3.symm, h3]
      rw [h1]; exact ⟨hPm, Subset.refl _⟩
  have hP : ∀ m, m ∈ (omega : V) → app B m ∈ P := fun m hm =>
    omega_induction (P := fun m => app B m ∈ P) (by prove_def) hP0 (fun m hm ih => (hstep hm ih).1) hm
  -- the limit
  refine hN.lim B p hB (mem_funcs.2 hp) hP (fun k m hm hkm => hB1 (mem_omega_subset hm k hkm) hm hkm) fun i hi => ?_
  obtain ⟨N, hN', -, h1⟩ := exists_ev_const (F := fun m => app (app Φ i) (app B m)) (by prove_def) hi
    (fun m hm _ => hN.isOrd i _ hi (hB.app_mem hm) (hP m hm)) fun m hm him =>
      hN.mono i m _ _ hi hm him (hB.app_mem (succ_mem_omega hm)) (hB.app_mem hm) (hP _ (succ_mem_omega hm)) (hP m hm)
        (hstep hm (hP m hm)).2
  exact ⟨N, hN', h1⟩

end Canonical

end DerivedModel
