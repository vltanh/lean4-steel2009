module

public import DerivedModel.Sharp.Types

/-!
# Sharps: indiscernibles and their types

* `Sharp.IncS`: rules for increasing sequences.
* `Sharp.IsLoc c s B α i`: the sequence `i` gives indiscernibles for the levels of `L(c, s)`, where
  `s` is a set of reals that contains all the reals in these levels. The set `s` can be countable.
* `Sharp.exists_typ`: every `Δ₁` relation between `X`, a real and finitely many indiscernibles is
  decided by the type `B`, through one formula for all sequences and all models.
* `Sharp.exists_term`: a set that a `Δ₁` relation defines from `X`, a real and finitely many
  indiscernibles is the value of a term, through one formula for all sequences and all models.

The arguments are those for the sharp of a real in A. Kanamori, *The Higher Infinite*, Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {c s B α β i g v w n m r t : V}

/-! ### Increasing sequences -/

theorem IncS.app_mem (h : IncS v n α) (hm : m ∈ n) : app v m ∈ α := h.1.app_mem hm

theorem IncS.mono (h : IncS v n α) (hab : β ∈ m) (hb : m ∈ n) : app v β ∈ app v m := h.2 m hb β hab

/-- An increasing function on an ordinal is above the identity. -/
theorem IncS.subset_app {κ γ j r : V} (hκ : IsOrd κ) (hj : IncS j κ γ) (hD : ∀ α, α ∈ γ → IsOrd α)
    (hr : r ∈ κ) : r ⊆ app j r := by
  refine ((hD _ (hj.app_mem hr)).mem_or_subset (hκ.mem hr)).resolve_left fun h1 => ?_
  obtain ⟨η, -, ⟨h2, h3⟩, h4⟩ := (hκ.mem hr).exists_least (P := fun η => η ∈ κ ∧ app j η ∈ η) ⟨hr, h1⟩
  exact h4 _ h3 ⟨hκ.trans h3 h2, hj.mono h3 h2⟩

theorem IncS.subset (h : IncS v n α) (hs : α ⊆ β) : IncS v n β :=
  ⟨h.1.isFn.isFunc fun _ ha => hs _ (h.app_mem ha), h.2⟩

theorem IncS.app_cmp (h : IncS v n α) (hm : m ∈ n) : app (cmp i v) m = app i (app v m) := by
  rw [SetModel.cmp, h.1.dom_eq, app_lam hm]

theorem IncS.isFn_cmp (h : IncS v n α) : IsFn (cmp i v) n := by
  rw [SetModel.cmp, h.1.dom_eq]; exact isFn_lam _

/-- The composition of an increasing sequence with an increasing function. -/
theorem IncS.cmp (h : IncS v n α) (hg : IncS g α β) (hn : IsTrans n) : IncS (cmp g v) n β := by
  refine ⟨h.isFn_cmp.isFunc fun a ha => ?_, fun b hb a ha => ?_⟩
  · rw [h.app_cmp ha]; exact hg.app_mem (h.app_mem ha)
  · rw [h.app_cmp hb, h.app_cmp (hn b hb a ha)]
    exact hg.mono (h.mono ha hb) (h.app_mem hb)

/-- Increasing sequences reflect the order. -/
theorem IncS.lt_iff (h : IncS v n α) (hn : IsOrd n) {a b : V} (ha : a ∈ n) (hb : b ∈ n) :
    app v a ∈ app v b ↔ a ∈ b := by
  refine ⟨fun h1 => ?_, fun h1 => h.mono h1 hb⟩
  rcases (hn.mem ha).trichotomy (hn.mem hb) with h2 | rfl | h2
  · exact h2
  · exact (mem_irrefl _ h1).elim
  · exact (mem_asymm h1 (h.mono h2 ha)).elim

/-! ### Local sequences of indiscernibles -/

/-- The set `s` consists of reals, and it contains the reals in the levels that `i` gives. -/
structure IsLoc (c s B α i : V) : Prop extends IsInd c s B α i where
  sub : s ⊆ Rl V
  rl : ∀ ξ, ξ ∈ α → ∀ x, x ∈ Lv (opair c s) (app i ξ) → x ∈ Rl V → x ∈ s

theorem IsInd.isLoc (h : IsInd c (Rl V) B α i) : IsLoc c (Rl V) B α i :=
  { h with sub := Subset.refl _, rl := fun _ _ _ _ hx => hx }

namespace IsInd

variable (h : IsInd c s B α i)
include h

theorem incS : ∃ κ, IncS i α κ ∧ IsOrd κ := by
  refine ⟨sUnion (repl α fun ξ => succ (app i ξ)), ⟨h.isFn.isFunc fun ξ hξ => ?_, h.mono⟩,
    isOrd_sUnion fun z hz => ?_⟩
  · exact mem_sUnion.2 ⟨_, mem_repl_of_mem hξ, mem_succ.2 (.inr rfl)⟩
  · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
    exact (h.isOrd ξ hξ).succ

/-- A sequence of the first terms of an increasing sequence of indiscernibles is in the level that
the last term gives. -/
theorem seq_mem (hn : n ∈ (omega : V)) (hv : IncS v (succ n) α) :
    rst (cmp i v) n ∈ Lv (opair c s) (app i (app v n)) := by
  have hl : n ∈ succ n := mem_succ.2 (.inr rfl)
  refine FinSeq_mem (h.isZFs _ (hv.app_mem hl)) (mem_FinSeq.2 ⟨n, hn, ?_⟩)
  have hs : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  refine (IsFunc.rst hv.isFn_cmp hs).isFn.isFunc fun m hm => ?_
  rw [IsFunc.app_rst hv.isFn_cmp hs hm, hv.app_cmp (hs m hm)]
  exact ord_subset_Lv _ (h.isOrd _ (hv.app_mem hl)) _ (h.mono _ (hv.app_mem hl) _ (hv.mono hm hl))

theorem app_mem_Lv {a b : V} (hb : b ∈ α) (hab : a ∈ b) : app i a ∈ Lv (opair c s) (app i b) :=
  ord_subset_Lv _ (h.isOrd _ hb) _ (h.mono _ hb _ hab)

end IsInd

theorem mem_Lv_of_mem_right {X δ : V} (hr : r ∈ s) (hX : X = opair c s) : r ∈ Lv X δ := by
  have h1 : X ∈ Lv X δ := self_mem_Lv X δ
  have hT := isTrans_Lv X δ
  subst hX
  have h2 : upair c s ∈ Lv (opair c s) δ := hT _ h1 _ (by rw [opair]; simp)
  exact hT _ (hT _ h2 _ (by simp)) _ hr

theorem mem_Lv_of_mem_left {X δ : V} (hr : r ∈ c) (hX : X = opair c s) : r ∈ Lv X δ := by
  have h1 : X ∈ Lv X δ := self_mem_Lv X δ
  have hT := isTrans_Lv X δ
  subst hX
  have h2 : upair c s ∈ Lv (opair c s) δ := hT _ h1 _ (by rw [opair]; simp)
  exact hT _ (hT _ h2 _ (by simp)) _ hr

namespace IsLoc

variable (h : IsLoc c s B α i)
include h

/-- `s` is closed under `Σ₁` functions with real values. -/
theorem s1t_mem {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : S1T f) {d : Fin k → V}
    (hd : ∀ j, d j ∈ s) (hr : f ⟨V⟩ d ∈ Rl V) : f ⟨V⟩ d ∈ s := by
  obtain ⟨ξ, hξ⟩ := h.lim.2.1
  exact h.rl ξ hξ _ (mem_of_s1t (h.isZFs ξ hξ) hf fun j => mem_Lv_of_mem_right (hd j) rfl) hr

theorem tag_mem (hn : n ∈ (omega : V)) (hr : r ∈ s) : SetModel.mk n r ∈ s := by
  obtain ⟨ξ, hξ⟩ := h.lim.2.1
  have hM := h.isZFs ξ hξ
  refine h.rl ξ hξ _ (mem_of_s1t₂ hM (F := fun _ x y => SetModel.mk x y) (S1T.mk (.var _) (.var _))
    (hM.1 _ (omega_mem hM) n hn) (mem_Lv_of_mem_right hr rfl)) (SetModel.mk_mem hn (h.sub r hr))

theorem jn_mem {x y : V} (hx : x ∈ s) (hy : y ∈ s) : SetModel.jn x y ∈ s :=
  h.s1t_mem (f := fun _ c => SetModel.jn (c 0) (c 1)) (S1T.jn (.var _) (.var _)) (d := ![x, y])
    (fun j => by fin_cases j <;> assumption) (SetModel.jn_mem (h.sub x hx) (h.sub y hy))

theorem evn_mem {x : V} (hx : x ∈ s) : SetModel.evn x ∈ s :=
  h.s1t_mem (f := fun _ c => SetModel.evn (c 0)) (S1T.evn (.var _)) (d := ![x])
    (fun j => by fin_cases j; exact hx) (SetModel.evn_mem (h.sub x hx))

theorem odd_mem {x : V} (hx : x ∈ s) : SetModel.odd x ∈ s :=
  h.s1t_mem (f := fun _ c => SetModel.odd (c 0)) (S1T.odd (.var _)) (d := ![x])
    (fun j => by fin_cases j; exact hx) (SetModel.odd_mem (h.sub x hx))

theorem cst_mem (hn : n ∈ (omega : V)) : SetModel.cstR n ∈ s := by
  obtain ⟨ξ, hξ⟩ := h.lim.2.1
  have hM := h.isZFs ξ hξ
  exact h.rl ξ hξ _ (mem_of_s1t₁ hM (F := fun _ x => SetModel.cstR x) (S1T.cstR (.var _))
    (hM.1 _ (omega_mem hM) n hn)) (SetModel.cstR_mem hn)

end IsLoc

/-- **The types of the indiscernibles.** For every `Δ₁` relation `P` there is a formula whose number
`K` decides `P` in all local sequences of indiscernibles: `P` holds at `X`, the real `r` and the
first `n` terms of a sequence of `n + 1` indiscernibles if and only if the real `mk n (mk K r)` is
in the type. -/
theorem exists_typ {P : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hP : D1 P) : ∃ K : ℕ,
    ∀ (A : ZModel.{u}) {c s B α i : A}, IsLoc c s B α i → ∀ {n v r : A}, n ∈ (omega : A) →
      IncS v (succ n) α → r ∈ s →
        (mk n (mk (num K) r) ∈ B ↔ P A ![opair c s, r, rst (cmp i v) n]) := by
  obtain ⟨φ, hφ⟩ := hP.pos.up
  obtain ⟨K, hK⟩ := Nb.code φ
  refine ⟨K, fun A c s B α i h n v r hn hv hr => ?_⟩
  have hK' := num_mem_omega (V := A) K
  have hr' := h.sub r hr
  have hl : n ∈ succ n := mem_succ.2 (.inr rfl)
  have h1 := h.type _ (h.tag_mem hn (h.tag_mem hK' hr)) v (by rwa [tg_mk hn (SetModel.mk_mem hK' hr')])
  rw [tg_mk hn (SetModel.mk_mem hK' hr'), odd_mk hn (SetModel.mk_mem hK' hr'), tg_mk hK' hr', odd_mk hK' hr'] at h1
  rw [h1, Tr, hK, hv.app_cmp hl]
  have h2 : ∀ j, (![opair c s, r, rst (cmp i v) n] : Fin 3 → A) j ∈ Lv (opair c s) (app i (app v n)) := by
    intro j
    fin_cases j
    · exact self_mem_Lv _ _
    · exact mem_Lv_of_mem_right hr rfl
    · exact h.seq_mem hn hv
  exact (sq_mem_Sat φ h2).trans (rIn_iff_of_d1 (h.isZFs _ (hv.app_mem hl)) hP hφ h2)

/-- **Terms for the definable sets.** For every `Δ₁` relation `G` there is a formula whose number
`K` gives terms for the sets that `G` defines: if `z` is the only element of the level with
`G(X, r, i(v ↾ n), z)`, then `z` is the value of the term `mk K r` at the indiscernibles. -/
theorem exists_term {G : ∀ A : ZModel.{u}, (Fin 4 → A) → Prop} (hG : D1 G) : ∃ K : ℕ,
    ∀ (A : ZModel.{u}) {c s B α i : A}, IsLoc c s B α i → ∀ {n v r z : A}, n ∈ (omega : A) →
      IncS v (succ n) α → r ∈ s → z ∈ Lv (opair c s) (app i (app v n)) →
        (∀ y, y ∈ Lv (opair c s) (app i (app v n)) →
          (G A ![opair c s, r, rst (cmp i v) n, y] ↔ y = z)) →
            Fv (opair c s) (cmp i v) n (mk (num K) r) = z := by
  obtain ⟨φ, hφ⟩ := hG.pos.up
  obtain ⟨K, hK⟩ := Nb.code φ
  refine ⟨K, fun A c s B α i h n v r z hn hv hr hz hu => ?_⟩
  have hK' := num_mem_omega (V := A) K
  have hr' := h.sub r hr
  have hl : n ∈ succ n := mem_succ.2 (.inr rfl)
  have h1 : ∀ y, y ∈ Lv (opair c s) (app i (app v n)) →
      (snoc (snoc (snoc (snoc ∅ (opair c s)) (odd (mk (num K) r))) (rst (cmp i v) n)) y ∈
        Sat (Lv (opair c s) (app (cmp i v) n)) (hfe (tg (mk (num K) r))) ↔ y = z) := fun y hy => by
    rw [tg_mk hK' hr', odd_mk hK' hr', hK, hv.app_cmp hl, ← hu y hy]
    have h2 : ∀ j, (![opair c s, r, rst (cmp i v) n, y] : Fin 4 → A) j ∈
        Lv (opair c s) (app i (app v n)) := by
      intro j
      fin_cases j
      · exact self_mem_Lv _ _
      · exact mem_Lv_of_mem_right hr rfl
      · exact h.seq_mem hn hv
      · exact hy
    exact (sq_mem_Sat φ h2).trans (rIn_iff_of_d1 (h.isZFs _ (hv.app_mem hl)) hG hφ h2)
  refine SetModel.ext fun x => ?_
  rw [Fv, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨hy1, hy2⟩ := (mem_sep).1 hy
    rw [hv.app_cmp hl] at hy1
    have h3 := (hy2 z (by rwa [hv.app_cmp hl])).1 ((h1 z hz).2 rfl)
    rwa [h3]
  · intro hx
    refine ⟨z, (mem_sep).2 ⟨by rwa [hv.app_cmp hl], fun y hy => ?_⟩, hx⟩
    exact h1 y (by rwa [hv.app_cmp hl] at hy)

end Sharp

end DerivedModel
