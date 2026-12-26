module

public import DerivedModel.Section3.ClosureHom
public import SetModel.Determinacy.WadgeOrder
public import SetModel.Determinacy.FlipSets

/-!
# Descending sequences in the Wadge order

Martin's proof that the Wadge order is well-founded, for one descending sequence whose games are
determined, and the proof of Theorem 3.7 of J. R. Steel, *The derived model theorem*.

* `exists_contr_of_isDet`: the Wadge lemma for one determined game.
* `not_descending_of_games`: there is no sequence `⟨A_n⟩` of sets of reals such that the first player
  wins the Wadge games of `A_n` with `A_{n+1}` and with its complement, if no continuous preimage of
  `A_0` is a flip set.
* `false_of_flip_of_isDet`, `isCts_Zb`: a set is no flip set if one game with a payoff set that
  is continuously reducible to it is determined.
* `exists_hom_eq_homLt`: Theorem 3.7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **The Wadge lemma** for one determined game: the payoff set `P` of the first player is the set of the
plays `w` such that the digits of `w` with even numbers form an element of `A` and those with odd numbers
do not form an element of `B`, or conversely. -/
theorem exists_contr_of_isDet {A B P : V} (hA : A ⊆ Rl V) (hP : IsDet omega evs P)
    (hPm : ∀ w, w ∈ Rl V → (w ∈ P ↔ ¬ (evn w ∈ A ↔ odd w ∈ B))) :
    (∃ f, IsCts f ∧ A = pre (Rl V) f B) ∨
      ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A) := by
  have h0 := isHalf_dbl (V := V)
  have h1 := isHalf_succ_dbl (V := V)
  rcases hP with ⟨σ, hσ, h3⟩ | ⟨σ, hσ, h3⟩
  · obtain ⟨f, hf, h4⟩ := exists_isContr_of_strategy (E := evs) hσ fun n hn => by
      rw [mem_evs, and_iff_right hn]
    refine .inr ⟨f, hf, fun y hy => ?_⟩
    obtain ⟨w, hw, h5, h6, h7⟩ := h4 y hy
    have h8 := (hPm w (mem_Rl.2 hw)).1 (h3 w hw h5)
    change ¬ (hlf dbl w ∈ A ↔ hlf (fun k => succ (dbl k)) w ∈ B) at h8
    rw [h6, h7] at h8
    tauto
  · obtain ⟨f, hf, h4⟩ := exists_isCts_of_strategy h0 h1 (E := omega \ evs) hσ
      (fun k hk h => (mem_sdiff.1 h).2 (dbl_mem_evs hk)) fun n hn h => by
        by_contra h5
        exact h (mem_sdiff.2 ⟨hn, fun h6 => h5 (mem_evs.1 h6).2⟩)
    refine .inl ⟨f, hf, SetModel.ext fun x => ?_⟩
    rw [mem_pre]
    have key : ∀ x, x ∈ Rl V → (x ∈ A ↔ app f x ∈ B) := fun x hx => by
      obtain ⟨w, hw, h5, h6, h7⟩ := h4 x hx
      have h8 := mt (hPm w (mem_Rl.2 hw)).2 (mem_sdiff.1 (h3 w hw h5)).2
      change ¬ ¬ (hlf dbl w ∈ A ↔ hlf (fun k => succ (dbl k)) w ∈ B) at h8
      rwa [h6, h7, not_not] at h8
    exact ⟨fun h => ⟨hA x h, (key x (hA x h)).1 h⟩, fun h => (key x h.1).2 h.2⟩

/-- A set is not a flip set if the game in which the first player wins the plays `w` with `Zb w ∈ S` is
determined. -/
theorem false_of_flip_of_isDet {S : V} (h : IsDet omega evs (sep (Rl V) fun w => Zb w ∈ S))
    (hS : ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S)) :
    False := by
  have hm : ∀ w, w ∈ sep (Rl V) (fun w => Zb w ∈ S) ↔ w ∈ Rl V ∧ Zb w ∈ S := fun w => mem_sep
  rcases h with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · obtain ⟨c, x, k, hc, hx, hk, h2, h3, h4, h5⟩ :=
      exists_flip_plays (E := evs) hσ (i := succ ∅) (succ_mem_omega empty_mem_omega)
        (by have h2 := succ_dbl_notMem_evs (V := V) empty_mem_omega; rwa [dbl_empty] at h2)
        fun m hm => by
        obtain ⟨-, j, hj, rfl⟩ := mem_evs.1 hm
        exact succ_dbl_notMem_evs hj
    refine (hS k hk _ (isFunc_Zb x) h4).1 ((hm x).1 (h1 x (mem_Rl.1 hx) h3)).2 ?_
    rw [← h5]; exact ((hm c).1 (h1 c (mem_Rl.1 hc) h2)).2
  · obtain ⟨c, x, k, hc, hx, hk, h2, h3, h4, h5⟩ :=
      exists_flip_plays (E := omega \ evs) hσ (i := ∅) empty_mem_omega
        (fun h2 => (mem_sdiff.1 h2).2 (by
          have h3 := dbl_mem_evs (V := V) empty_mem_omega
          rwa [dbl_empty] at h3)) fun m hm hm' => by
        obtain ⟨hm, h2⟩ := mem_sdiff.1 hm
        obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hm
        · exact h2 (dbl_mem_evs hj)
        · rw [← dbl_succ hj] at hm'
          exact (mem_sdiff.1 hm').2 (dbl_mem_evs (succ_mem_omega hj))
    have h6 : ∀ w, w ∈ Rl V → Follows σ (omega \ evs) w → Zb w ∉ S :=
      fun w hw h6 h7 => (mem_sdiff.1 (h1 w (mem_Rl.1 hw) h6)).2 ((hm w).2 ⟨hw, h7⟩)
    exact h6 x hx h3 ((hS k hk _ (isFunc_Zb x) h4).2 (by rw [← h5]; exact h6 c hc h2))

theorem subset_bp {x m : V} (hx : x ∈ Rl V) (hm : m ∈ (omega : V)) : m ⊆ bp x m := by
  refine omega_induction (P := fun m => m ⊆ bp x m) (by unfold bp; prove_def)
    (fun z hz => (notMem_empty z hz).elim) (fun m hm ih z hz => ?_) hm
  have h1 := bp_lt hx (succ_mem_omega hm) (mem_succ.2 (.inr rfl) : m ∈ succ m)
  have h2 := isOrd_of_mem_omega (bp_mem hx (succ_mem_omega hm))
  rcases mem_succ.1 hz with h | rfl
  · exact h2.1 _ h1 _ (ih z h)
  · rcases ((isOrd_of_mem_omega hm).subset_iff (isOrd_of_mem_omega (bp_mem hx hm))).1 ih with h | h
    · exact h2.1 _ h1 _ h
    · exact (congrArg (· ∈ bp x (succ z)) h).mpr h1

/-- The breakpoints of `x` up to `k` depend only on the digits up to `k`. -/
theorem bp_eq_of_rst {x y k : V} (hx : x ∈ Rl V) (hk : k ∈ (omega : V))
    (h : ∀ i, i ∈ succ k → app x i = app y i) :
    ∀ m, m ∈ (omega : V) → bp x m ∈ succ k → bp y m = bp x m := fun m hm => by
  have hK := isOrd_of_mem_omega (succ_mem_omega hk)
  refine omega_induction (P := fun m => bp x m ∈ succ k → bp y m = bp x m) (by unfold bp; prove_def)
    (fun _ => ?_) (fun m hm ih h1 => ?_) hm
  · rw [bp_empty, bp_empty, h _ ((isOrd_empty.mem_or_subset hK).resolve_right
      fun h => notMem_empty k (h k (mem_succ.2 (.inr rfl))))]
  · have h2 := hK.1 _ h1 _ (bp_lt hx (succ_mem_omega hm) (mem_succ.2 (.inr rfl) : m ∈ succ m))
    have h3 : succ m ∈ succ k := by
      rcases ((isOrd_of_mem_omega (succ_mem_omega hm)).subset_iff
        (isOrd_of_mem_omega (bp_mem hx (succ_mem_omega hm)))).1
          (subset_bp hx (succ_mem_omega hm)) with h4 | h4
      · exact hK.1 _ h1 _ h4
      · exact h4 ▸ h1
    rw [bp_succ _ hm, bp_succ _ hm, ih h2, h _ h3]

theorem isCts_Zb : IsCts (lam (Rl V) fun x => Zb x) := by
  refine isCts_of_digits (fun x _ => mem_Rl.2 (isFunc_Zb x)) fun x hx k hk => ?_
  refine ⟨succ k, succ_mem_omega hk, fun y hy hyx => ?_⟩
  have h : ∀ i, i ∈ succ k → app x i = app y i := fun i hi => by
    rw [← (mem_Rl.1 hx).app_rst (mem_omega_subset (succ_mem_omega hk)) hi, ← hyx,
      (mem_Rl.1 hy).app_rst (mem_omega_subset (succ_mem_omega hk)) hi]
  have h1 := bp_eq_of_rst hx hk h
  have h2 := bp_eq_of_rst hy hk fun i hi => (h i hi).symm
  have h3 : (∃ m, m ∈ (omega : V) ∧ k = bp y m) ↔ ∃ m, m ∈ (omega : V) ∧ k = bp x m := by
    constructor
    · rintro ⟨m, hm, h3⟩
      exact ⟨m, hm, h3.trans (h2 m hm (h3 ▸ mem_succ.2 (.inr rfl))).symm⟩
    · rintro ⟨m, hm, h3⟩
      exact ⟨m, hm, h3.trans (h1 m hm (h3 ▸ mem_succ.2 (.inr rfl))).symm⟩
  classical
  rw [app_Zb hk, app_Zb hk]
  exact if_congr h3 rfl rfl

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Martin's argument** for one sequence `⟨A_n⟩` of sets of reals: the first player does not win all
Wadge games of `A_n` with `A_{n+1}` and with its complement, if no continuous preimage of `A_0` is a
flip set. -/
theorem not_descending_of_games {A : V}
    (hg₀ : ∀ n, n ∈ (omega : V) → ∃ f, IsContr f ∧
      ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∉ app A n))
    (hg₁ : ∀ n, n ∈ (omega : V) → ∃ f, IsContr f ∧
      ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∈ app A n))
    (hflip : ∀ f, IsCts f → (∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ →
      (z ∈ pre (Rl V) f (app A ∅) ↔ flp n z ∉ pre (Rl V) f (app A ∅))) → False) : False := by
  obtain ⟨g₀, -, h0⟩ := exists_fn (R := fun n f => IsContr f ∧
    ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∉ app A n)) (omega : V) hg₀ (by prove_def)
  obtain ⟨g₁, -, h1⟩ := exists_fn (R := fun n f => IsContr f ∧
    ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∈ app A n)) (omega : V) hg₁ (by prove_def)
  -- the contractions that a real chooses
  let C : V → V → Prop :=
    fun z F => ∀ n, n ∈ (omega : V) → (app z n = ∅ → app F n = app g₀ n) ∧
      (app z n ≠ ∅ → app F n = app g₁ n)
  have hC : ∀ z F, C z F → ∀ n, n ∈ (omega : V) → IsContr (app F n) := fun z F hF n hn => by
    by_cases h2 : app z n = ∅
    · rw [(hF n hn).1 h2]; exact (h0 n hn).1
    · rw [(hF n hn).2 h2]; exact (h1 n hn).1
  have hCeq : ∀ z z' F F',
      C z F → C z' F' → ∀ n, n ∈ (omega : V) → app z n = app z' n → app F n = app F' n :=
      fun z z' F F' hF hF' n hn he => by
    by_cases h2 : app z n = ∅
    · rw [(hF n hn).1 h2, (hF' n hn).1 (he ▸ h2)]
    · rw [(hF n hn).2 h2, (hF' n hn).2 (he ▸ h2)]
  obtain ⟨X, -, hX⟩ :=
    exists_fn (R := fun z x =>
      ∃ F, (∀ n, n ∈ (omega : V) → (app z n = ∅ → app F n = app g₀ n) ∧
        (app z n ≠ ∅ → app F n = app g₁ n)) ∧ IsFix F x) (Rl V) (fun z _ => by
      obtain ⟨F, -, hF⟩ :=
          exists_fn (R := fun n y => (app z n = ∅ → y = app g₀ n) ∧ (app z n ≠ ∅ → y = app g₁ n))
            (omega : V) (fun n _ => by
        by_cases h2 : app z n = ∅
        · exact ⟨_, fun _ => rfl, fun h => (h h2).elim⟩
        · exact ⟨_, fun h => (h2 h).elim, fun _ => rfl⟩) (by prove_def)
      obtain ⟨x, hx⟩ := exists_fixed (hC z F hF)
      exact ⟨x, F, hF, hx⟩) (by prove_def)
  have hG : ∀ z, z ∈ Rl V → app (lam (Rl V) fun z => app (app X z) ∅) z = app (app X z) ∅ :=
    fun z hz => app_lam hz
  have hcts : IsCts (lam (Rl V) fun z => app (app X z) ∅) := by
    have h2 : IsFunc (lam (Rl V) fun z => app (app X z) ∅) (Rl V) (Rl V) :=
        (isFn_lam _).isFunc fun z hz => by
      obtain ⟨F, hF, h3⟩ := hX z hz
      rw [hG z hz]; exact h3.1.app_mem empty_mem_omega
    refine ⟨h2, fun O hO => ⟨fun x hx => (mem_pre.1 hx).1, fun x hx => ?_⟩⟩
    obtain ⟨hx, hxO⟩ := mem_pre.1 hx
    obtain ⟨n, hn, h3⟩ := hO.2 _ hxO
    refine ⟨n, hn, fun y hy hyx => mem_pre.2 ⟨hy, h3 _ (h2.app_mem hy) ?_⟩⟩
    obtain ⟨F, hF, h4⟩ := hX y hy
    obtain ⟨F', hF', h4'⟩ := hX x hx
    rw [hG y hy, hG x hx]
    refine h4.rst_eq h4' (hC y F hF) hn ∅ empty_mem_omega fun i hi _ hin =>
      hCeq y x F F' hF hF' i hi ?_
    rw [empty_adn hn] at hin
    rw [← (mem_Rl.1 hy).app_rst (mem_omega_subset hn) hin, hyx,
      (mem_Rl.1 hx).app_rst (mem_omega_subset hn) hin]
  refine hflip _ hcts fun n hn z hz hzn => ?_
  have hzR := mem_Rl.2 hz
  have hz' := isFunc_flp (n := n) hz
  have hzR' := mem_Rl.2 hz'
  rw [mem_pre, mem_pre, and_iff_right hzR, and_iff_right hzR', hG z hzR, hG _ hzR']
  obtain ⟨F, hF, h2⟩ := hX z hzR
  obtain ⟨F', hF', h2'⟩ := hX _ hzR'
  have hd : ∀ i, i ∈ (omega : V) → i ≠ n → app F i = app F' i := fun i hi hin =>
    hCeq _ _ F F' hF hF' i hi (app_flp_ne (by rwa [hz.dom_eq]) hin).symm
  generalize app X z = x at h2 ⊢
  generalize app X (flp n z) = x' at h2' ⊢
  -- the two fixed points agree above `n`
  have hsn := succ_mem_omega hn
  have h3 : app x (succ n) = app x' (succ n) :=
      (mem_Rl.1 (h2.1.app_mem hsn)).eq_of_rst (mem_Rl.1 (h2'.1.app_mem hsn)) fun k hk =>
    h2.rst_eq h2' (hC z F hF) hk _ hsn fun i hi hni _ =>
      hd i hi fun h => mem_irrefl n (h ▸ hni n (mem_succ.2 (.inr rfl)))
  -- and they differ below
  have h4 : ∀ m, m ∈ (omega : V) →
      ∀ j, j ∈ (omega : V) → adn j m = n → (app x j ∈ app A j ↔ app x' j ∉ app A j) :=
      fun m hm => by
    refine omega_induction (P := fun m =>
      ∀ j, j ∈ (omega : V) → adn j m = n → (app x j ∈ app A j ↔ app x' j ∉ app A j)) (by prove_def)
      (fun j hj hjn => ?_) (fun m hm ih j hj hjn => ?_) hm
    · rw [adn_empty] at hjn
      subst hjn
      have h5 := h2'.1.app_mem hsn
      have h6 : app (flp j z) j ≠ ∅ := by
        rw [app_flp_self (by rwa [hz.dom_eq]), hzn]; exact swp_empty_ne
      rw [h2.2 j hj, h2'.2 j hj, h3, (hF j hj).1 hzn, (hF' j hj).2 h6, ← (h1 j hj).2 _ h5,
        (h0 j hj).2 _ h5, not_not]
    · have hj' := succ_mem_omega hj
      have h5 := ih _ hj' (by rw [succ_adn _ hm, ← adn_succ _ hm, hjn])
      have h6 : j ≠ n := fun h =>
        mem_irrefl n (by have h7 := mem_adn_succ hj hm; rwa [hjn, h] at h7)
      have h7 := h2.1.app_mem hj'
      have h7' := h2'.1.app_mem hj'
      rw [h2.2 j hj, h2'.2 j hj, ← hd j hj h6]
      by_cases h8 : app z j = ∅
      · rw [(hF j hj).1 h8]
        have h9 := (h0 j hj).2 _ h7
        have h9' := (h0 j hj).2 _ h7'
        tauto
      · rw [(hF j hj).2 h8]
        have h9 := (h1 j hj).2 _ h7
        have h9' := (h1 j hj).2 _ h7'
        tauto
  exact h4 n hn ∅ empty_mem_omega (empty_adn hn)

/-! ### Theorem 3.7 -/

variable {l κ κ' A B : V}

theorem IsHomK.subset {Y : V} (h : IsHomK κ Y A) : A ⊆ funcs omega Y :=
  let ⟨_, _, _, h⟩ := h; h ▸ homS_subset

/-- A continuous preimage of a `κ`-homogeneous set of reals is `κ`-homogeneous. -/
theorem IsHomK.preRl {f : V} (h : IsHomK κ omega A) (hf : IsCts f) : IsHomK κ omega (pre (Rl V) f A) :=
  h.preimage ⟨hf.1, fun _ _ hx hk => hf.exists_rst hx hk⟩

/-- For every `κ < l` there is `κ' < l` such that the complements of the sets in `Hom_{κ'}` are in
`Hom_κ`. -/
theorem IsLimWoodin.exists_sdiff (hl : IsLimWoodin l) (hκ : κ ∈ l) : ∃ κ', κ' ∈ l ∧ κ ⊆ κ' ∧
    ∀ A, IsHomK κ' omega A → IsHomK κ omega (Rl V \ A) := by
  obtain ⟨δ, δ', h1, h2, h3, h4⟩ := hl.exists_isPlus hκ
  exact ⟨δ', h4, h3.1.1.1 _ (h3.subset _ h1), fun A hA =>
    hA.isWHomK.sdiff h2 h3 ⟨omega, h2.1.2.1, .refl _⟩ κ h1⟩

theorem IsLimWoodin.exists_isPlusOf (hl : IsLimWoodin l) : ∃ κ, κ ∈ l ∧ IsPlusOf omega κ := by
  obtain ⟨κ, h1, h2⟩ := exists_succCard (V := V) (.refl omega)
  obtain ⟨δ, h3, h4, h5⟩ := hl.2 _ hl.omega_mem
  have h6 : κ ∈ δ := (h1.isOrd.mem_or_subset h5.isCard.1).resolve_right fun h => by
    obtain ⟨α, hα, h7⟩ := h5.1.2.2 omega h4
    exact not_power_leC omega (h7.trans ((h2 α).1 (h _ hα)).2)
  refine ⟨κ, hl.isOrd.1 _ h3 _ h6, ⟨h1.isOrd, fun α hα h => ?_⟩, fun h => ?_,
    fun α hα => ((h2 α).1 hα).2⟩
  · exact mem_irrefl κ ((h2 κ).2 ⟨h1.isOrd, h.trans ((h2 α).1 hα).2⟩)
  · exact mem_irrefl κ ((h2 κ).2 ⟨h1.isOrd, h⟩)

/-- There is `κ₀ < l` such that the Wadge games of the sets in `Hom_{κ₀}` with each other and with the
complements, and the games for flip sets, are determined. -/
theorem IsLimWoodin.exists_wadge (hl : IsLimWoodin l) : ∃ κ₀, κ₀ ∈ l ∧
    (∀ A B, IsHomK κ₀ omega A → IsHomK κ₀ omega B →
      ((∃ f, IsCts f ∧ A = pre (Rl V) f B) ∨
        ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A)) ∧
      ((∃ f, IsCts f ∧ A = pre (Rl V) f (Rl V \ B)) ∨
        ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∈ A))) ∧
    ∀ A, IsHomK κ₀ omega A → IsDet omega evs (sep (Rl V) fun w => Zb w ∈ A) := by
  have hY : (omega : V) ≠ ∅ := nonempty_iff.2 ⟨∅, empty_mem_omega⟩
  obtain ⟨κ₁, h1, hp⟩ := hl.exists_isPlusOf
  obtain ⟨κ₂, h2, h2', h2s⟩ := hl.exists_sdiff h1
  obtain ⟨κ₃, h3, h3', h3s⟩ := hl.exists_sdiff h2
  obtain ⟨κ₄, h4, h4', h4s⟩ := hl.exists_sdiff h3
  obtain ⟨κ₅, h5, h5', h5s⟩ := hl.exists_sdiff h4
  -- the Wadge game
  have key : ∀ A B, IsHomK κ₄ omega A → IsHomK κ₄ omega B →
      (∃ f, IsCts f ∧ A = pre (Rl V) f B) ∨
        ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A) := fun A B hA hB => by
    have a1 := h2s _ ((h3s _ ((hA.mono h4').preRl isCts_evn |>.inter ((h4s B hB).preRl isCts_odd))).inter
      (h3s _ (((h4s A hA).preRl isCts_evn).inter ((hB.mono h4').preRl isCts_odd))))
    refine exists_contr_of_isDet hA.subset (theorem2_7 hY hp a1) fun w hw => ?_
    have h6 : app (lam (Rl V) fun x => evn x) w = evn w := app_lam hw
    have h7 : app (lam (Rl V) fun x => odd x) w = odd w := app_lam hw
    simp only [mem_sdiff, mem_inter, mem_pre, hw, h6, h7, true_and, evn_mem hw, odd_mem hw]
    tauto
  refine ⟨κ₅, h5, fun A B hA hB => ⟨key A B (hA.mono h5') (hB.mono h5'), ?_⟩, fun A hA => ?_⟩
  · refine (key A _ (hA.mono h5') (h5s B hB)).imp id fun ⟨f, hf, h⟩ => ⟨f, hf, fun y hy => ?_⟩
    have h6 := h y hy
    rw [mem_sdiff, and_iff_right hy] at h6
    exact not_iff_not.1 h6
  · have h6 := theorem2_7 hY hp ((hA.preRl isCts_Zb).mono
      fun x hx => h5' _ (h4' _ (h3' _ (h2' _ hx))))
    rwa [show pre (Rl V) (lam (Rl V) fun x => Zb x) A = sep (Rl V) fun w => Zb w ∈ A from
      SetModel.ext fun w => by
        rw [mem_pre, mem_sep]; exact and_congr_right fun hw => by rw [app_lam hw] ] at h6

/-- **Theorem 3.7.** The sets `Hom_κ` for `κ < l` are eventually constant.

Departure from the paper: the paper uses the determinacy of all sets projective in the first set `A_0` of
a descending sequence. The set `A_0` is `κ_0`-homogeneous for some `κ_0 < l`, which gives as many levels
of the projective hierarchy over `A_0` as there are Woodin cardinals below `κ_0`, and these may be
finitely many. Here `κ_0` is chosen large enough for the games of the argument
(`IsLimWoodin.exists_wadge`). -/
theorem exists_hom_eq_homLt (hl : IsLimWoodin l) : ∃ κ, κ ∈ l ∧ Hom κ omega = HomLt l omega := by
  by_contra hne
  obtain ⟨κ₀, hκ₀, hw, hz⟩ := hl.exists_wadge
  have hstep : ∀ κ, κ ∈ l → ∃ κ', κ' ∈ l ∧ κ ⊆ κ' ∧ ∃ A, IsHomK κ omega A ∧
      ∀ B, IsHomK κ' omega B → ∀ f, IsCts f → A ≠ pre (Rl V) f B ∧ A ≠ pre (Rl V) f (Rl V \ B) :=
      fun κ hκ => by
    obtain ⟨A, hA, κ₁, hκ₁, hA'⟩ : ∃ A, IsHomK κ omega A ∧ ∃ κ₁, κ₁ ∈ l ∧ ¬ IsHomK κ₁ omega A := by
      by_contra h
      refine hne ⟨κ, hκ, SetModel.ext fun A => ?_⟩
      rw [mem_Hom, mem_HomLt]
      refine ⟨fun hA => ⟨hA.subset, fun κ₁ hκ₁ => ?_⟩, fun hA => hA.2 κ hκ⟩
      by_contra h1
      exact h ⟨A, hA, κ₁, hκ₁, h1⟩
    have hκκ : κ ⊆ κ₁ := by
      rcases (hl.isOrd.mem hκ₁).mem_or_subset (hl.isOrd.mem hκ) with h | h
      · exact (hA' (hA.mono ((hl.isOrd.mem hκ).1 _ h))).elim
      · exact h
    obtain ⟨κ₂, hκ₂, h1, h2⟩ := hl.exists_sdiff hκ₁
    refine ⟨κ₂, hκ₂, fun x hx => h1 x (hκκ x hx), A, hA, fun B hB f hf =>
      ⟨fun h => hA' ?_, fun h => hA' ?_⟩⟩
    · rw [h]; exact (hB.mono h1).preRl hf
    · rw [h]; exact (h2 B hB).preRl hf
  obtain ⟨K, -, hK⟩ := exists_fn (R := fun κ κ' => κ' ∈ l ∧ κ ⊆ κ' ∧ ∃ A, IsHomK κ omega A ∧
    ∀ B, IsHomK κ' omega B → ∀ f, IsCts f → A ≠ pre (Rl V) f B ∧ A ≠ pre (Rl V) f (Rl V \ B)) l hstep
    (by prove_def)
  obtain ⟨a, -, ha⟩ := exists_fn (R := fun κ A => IsHomK κ omega A ∧ ∀ B, IsHomK (app K κ) omega B →
    ∀ f, IsCts f → A ≠ pre (Rl V) f B ∧ A ≠ pre (Rl V) f (Rl V \ B)) l (fun κ hκ => (hK κ hκ).2.2)
    (by prove_def)
  obtain ⟨c, hc0, hcs⟩ : ∃ c : V, app c ∅ = κ₀ ∧ ∀ n, n ∈ (omega : V) → app c (succ n) = app K (app c n) := by
    refine ⟨lam omega fun n => natRec κ₀ (fun _ r => app K r) n, ?_, fun n hn => ?_⟩
    · rw [app_lam empty_mem_omega]; exact natRec_empty (by prove_def)
    · rw [app_lam (succ_mem_omega hn), app_lam hn]
      exact natRec_succ (H := fun _ r => app K r) (by prove_def) hn
  have hc : ∀ n, n ∈ (omega : V) → app c n ∈ l ∧ κ₀ ⊆ app c n := fun n hn => by
    refine omega_induction (P := fun n => app c n ∈ l ∧ κ₀ ⊆ app c n) (by prove_def)
      (by rw [hc0]; exact ⟨hκ₀, Subset.refl _⟩) (fun n hn ih => ?_) hn
    rw [hcs n hn]
    exact ⟨(hK _ ih.1).1, fun x hx => (hK _ ih.1).2.1 x (ih.2 x hx)⟩
  have happ : ∀ n, n ∈ (omega : V) → app (lam omega fun n => app a (app c n)) n = app a (app c n) :=
    fun n hn => app_lam hn
  have hH : ∀ n, n ∈ (omega : V) → IsHomK (app c n) omega (app a (app c n)) := fun n hn =>
    (ha _ (hc n hn).1).1
  have hN : ∀ n, n ∈ (omega : V) → ∀ f, IsCts f →
      app a (app c n) ≠ pre (Rl V) f (app a (app c (succ n))) ∧
        app a (app c n) ≠ pre (Rl V) f (Rl V \ app a (app c (succ n))) := fun n hn =>
    (ha _ (hc n hn).1).2 _ (hcs n hn ▸ hH _ (succ_mem_omega hn))
  have hG := fun n hn => hw _ _ ((hH n hn).mono (hc n hn).2)
    ((hH _ (succ_mem_omega hn)).mono (hc _ (succ_mem_omega hn)).2)
  refine not_descending_of_games (A := lam omega fun n => app a (app c n)) (fun n hn => ?_)
    (fun n hn => ?_) fun f hf hflip => ?_
  · rw [happ n hn, happ _ (succ_mem_omega hn)]
    exact (hG n hn).1.resolve_left fun ⟨f, hf, h⟩ => (hN n hn f hf).1 h
  · rw [happ n hn, happ _ (succ_mem_omega hn)]
    exact (hG n hn).2.resolve_left fun ⟨f, hf, h⟩ => (hN n hn f hf).2 h
  · rw [happ _ empty_mem_omega] at hflip
    exact false_of_flip_of_isDet (hz _ (((hH _ empty_mem_omega).mono (hc _ empty_mem_omega).2).preRl hf))
      hflip

end ZFC

end DerivedModel
