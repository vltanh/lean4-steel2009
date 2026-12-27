module

public import DerivedModel.Section9.Theorem9_1Conditions

/-!
# The game on the reals

Let `T` be a homogeneous tree on `ω × κ` with the system `ν`. In a game on the reals the player who
moves at the elements of `E` wants the real with the digits of the run to be outside the projection
of `T`. The conditions are ordinal definable from a set `P`.

* `AeL I U l φ`: for almost all countable `X ⊆ l`, the statement `φ X t` holds for `U`-almost all
  `t ∈ I`.
* `GdP E T κ ν l P p`: the position `p` is good: for almost all `X`, almost all `t` give a rank of
  `p` for the conditions with an index in `X`.
* `ScP E T κ ν l P p y`: the move `y` decreases the rank of `p` almost everywhere.
* `PlHyp.opponent`, `PlHyp.exists_move`: at a good position every move of the opponent decreases the
  rank, and the player has such a move. The second fact is proved from the ordinal definable set of
  the good positions of least rank without such a move.
* `PlHyp.exists_wins`: a player with a good empty position has a winning strategy.
* `isDet_of_homogeneous`: the game is determined.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 13.3. The decreasing ranks
  have the role of the auxiliary games of Lemma 13.17 there.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Almost all pairs -/

/-- For almost all `X`, the statement `φ X t` holds for almost all `t`. -/
def AeL (I U l : V) (φ : V → V → Prop) : Prop := Lg l fun X => sep I (φ X) ∈ U

section Pairs

variable {I U l : V} {φ ψ : V → V → Prop}

theorem isMeasOn₁_all (hU : IsMeasOn₁ I U) {φ : V → V → Prop}
    (h : ∀ k, k ∈ (omega : V) → sep I (φ k) ∈ U)
    (hd : DP fun c : Fin 2 → V => φ (c 0) (c 1) := by prove_def) :
    sep I (fun t => ∀ k, k ∈ (omega : V) → φ k t) ∈ U := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => φ (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  refine ae_of_mem hU.ult (hU.add (repl omega fun k => sep I (φ k)) (fun A hA => ?_) ?_)
    fun t ht k hk => ?_
  · obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hA; exact h k hk
  · exact leC_of_surj_ord isOrd_omega (F := fun k => sep I (φ k)) fun A hA => by
      obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hA; exact ⟨k, hk, rfl⟩
  · exact ((mem_sep).1 (((mem_sep).1 ht).2 _ (mem_repl_of_mem hk (by prove_def)))).2

/-- An element of a countable set that is chosen almost everywhere is constant almost everywhere. -/
theorem isMeasOn₁_const (hU : IsMeasOn₁ I U) {X : V} (hX : X ≼ᶜ omega) {φ : V → V → Prop}
    (h : sep I (fun t => ∃ α, α ∈ X ∧ φ α t) ∈ U)
    (hd : DP fun c : Fin 2 → V => φ (c 0) (c 1) := by prove_def) :
    ∃ α, α ∈ X ∧ sep I (φ α) ∈ U := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => φ (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  by_contra hcon
  push Not at hcon
  obtain ⟨e, -, h1, h2⟩ := exists_enum_omega ∅ hX
  have h3 := isMeasOn₁_all hU (φ := fun k t => app e k ∈ X → ¬ φ (app e k) t) fun k hk => by
    by_cases hk' : app e k ∈ X
    · exact ae_mono hU.ult ((ae_not_iff hU.ult (P := φ (app e k)) (by prove_def)).2 (hcon _ hk'))
        fun t _ h _ => h
    · exact ae_of_forall hU.ult fun t _ h => (hk' h).elim
  obtain ⟨t, -, ⟨α, hα, h4⟩, h5⟩ := ae_exists hU.ult (ae_and hU.ult h h3)
  obtain ⟨k, hk, rfl⟩ := h2 α hα
  exact h5 k hk hα h4

theorem AeL.mono (hU : IsMeasOn₁ I U) (h : AeL I U l φ)
    (h' : ∀ X t, X ∈ Pc l → t ∈ I → φ X t → ψ X t)
    (hd : DP fun c : Fin 2 → V => φ (c 0) (c 1) := by prove_def)
    (hd' : DP fun c : Fin 2 → V => ψ (c 0) (c 1) := by prove_def) : AeL I U l ψ :=
  Lg.mono h fun X hX h1 => ae_mono hU.ult h1 (fun t ht => h' X t hX ht) (hd.comp₂ (.const X) (.var 0))
    (hd'.comp₂ (.const X) (.var 0))

theorem AeL.and (hl : LgHyp l) (hU : IsMeasOn₁ I U) (h : AeL I U l φ) (h' : AeL I U l ψ)
    (hd : DP fun c : Fin 2 → V => φ (c 0) (c 1) := by prove_def)
    (hd' : DP fun c : Fin 2 → V => ψ (c 0) (c 1) := by prove_def) :
    AeL I U l fun X t => φ X t ∧ ψ X t := by
  have h1 : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => φ (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  have h2 : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => ψ (f c) (g c) :=
    fun hf hg => DP.comp₂ hd' hf hg
  exact (Lg.and hl h h').mono fun X _ h3 => ae_and hU.ult h3.1 h3.2

theorem AeL.all (hl : LgHyp l) (hU : IsMeasOn₁ I U) {φ : V → V → V → Prop}
    (h : ∀ k, k ∈ (omega : V) → AeL I U l (φ k))
    (hd : DP fun c : Fin 3 → V => φ (c 0) (c 1) (c 2) := by prove_def) :
    AeL I U l fun X t => ∀ k, k ∈ (omega : V) → φ k X t := by
  have h1 : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => φ (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hd hf hg hh
  exact (Lg.all hl (P := fun k X => sep I (φ k X) ∈ U) h).mono fun X _ h2 =>
    isMeasOn₁_all hU (φ := fun k t => φ k X t) h2

theorem AeL.dich (hl : LgHyp l) (hU : IsMeasOn₁ I U)
    (hd : DP fun c : Fin 2 → V => φ (c 0) (c 1) := by prove_def) :
    AeL I U l φ ∨ AeL I U l fun X t => ¬ φ X t := by
  have h1 : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => φ (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  exact (Lg.dich hl (P := fun X => sep I (φ X) ∈ U)).imp_right fun h => h.mono fun X _ h2 =>
    (ae_not_iff hU.ult (P := φ X)).2 h2

theorem AeL.exists (hl : LgHyp l) (hU : IsMeasOn₁ I U) (h : AeL I U l φ)
    (hd : DP fun c : Fin 2 → V => φ (c 0) (c 1) := by prove_def) : ∃ X t, X ∈ Pc l ∧ t ∈ I ∧ φ X t := by
  obtain ⟨X, hX, h1⟩ := Lg.exists hl h
  obtain ⟨t, ht, h2⟩ := ae_exists hU.ult h1 (hd.comp₂ (.const X) (.var 0))
  exact ⟨X, t, hX, ht, h2⟩

/-- **Normality for pairs.** -/
theorem AeL.const (hl : LgHyp l) (hU : IsMeasOn₁ I U) {φ : V → V → V → Prop}
    (h : AeL I U l fun X t => ∃ α, α ∈ X ∧ φ α X t)
    (hd : DP fun c : Fin 3 → V => φ (c 0) (c 1) (c 2) := by prove_def) :
    ∃ α, α ∈ l ∧ AeL I U l (φ α) := by
  have h1 : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => φ (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hd hf hg hh
  exact Lg.const hl (Q := fun X α => sep I (φ α X) ∈ U) (Lg.mono h fun X hX h2 =>
    isMeasOn₁_const hU (mem_Pc.1 hX).2.1 (φ := fun α t => φ α X t) h2)

theorem AeL.of_lg (hU : IsMeasOn₁ I U) {P : V → Prop} (h : Lg l P) : AeL I U l fun X _ => P X :=
  h.mono fun _ _ h1 => (ae_const_iff hU.ult _).2 h1

theorem AeL.of_mem (hl : LgHyp l) {A : V} (hU : IsMeasOn₁ I U) (h : A ∈ U) : AeL I U l fun _ t => t ∈ A :=
  Lg.of_forall hl fun _ _ => (mem_iff_ae (hU.ult.sub A h)).1 h

end Pairs

/-! ### Good positions -/

/-- The position `p` is good: it has a rank almost everywhere. -/
def GdP (E T κ ν l P p : V) : Prop :=
  AeL (FinSeq κ) (app ν (dgs p)) l fun X t => HasRk E T κ (Qs P X) p t

/-- The move `y` decreases the rank of `p` almost everywhere, with all ordinals `α < κ`. -/
def ScP (E T κ ν l P p y : V) : Prop :=
  AeL (FinSeq κ) (app ν (dgs p)) l fun X t => ∀ α, α ∈ κ →
    HasRk E T κ (Qs P X) (snoc p y) (snoc t α) ∧
      rnk E T κ (Qs P X) (snoc p y) (snoc t α) ∈ rnk E T κ (Qs P X) p t

/-- The position `p` is good, and no move decreases its rank. -/
def BdP (E T κ ν l P p : V) : Prop :=
  GdP E T κ ν l P p ∧ ¬ ∃ y, y ∈ Rl V ∧ ScP E T κ ν l P p y

/-- The rank of `p` is at most the rank of `q` almost everywhere, with respect to the measure for
the digits `s`. -/
def LeP (E T κ ν l P s p q : V) : Prop :=
  AeL (FinSeq κ) (app ν s) l fun X t => rnk E T κ (Qs P X) p t ⊆ rnk E T κ (Qs P X) q t

/-- The set of the good positions with the digits `s` that no move improves and that have the least
ranks. -/
noncomputable def MnP (E T κ ν l P s : V) : V := sep (pw (Rl V) (dom s)) fun p => dgs p = s ∧
  BdP E T κ ν l P p ∧ ∀ q, q ∈ pw (Rl V) (dom s) → dgs q = s → BdP E T κ ν l P q →
    LeP E T κ ν l P s p q

section Definable

variable {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V}

@[defn] protected theorem DP.aeL {φ : (Fin n → V) → V → V → Prop} (h₀ : DT f₀) (h₁ : DT f₁)
    (h₂ : DT f₂) (hφ : DP fun c : Fin (n + 2) → V =>
      φ (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) :
    DP fun c => AeL (f₀ c) (f₁ c) (f₂ c) (φ c) := by
  have hφ' := @DP.closed₂ _ _ _ φ hφ
  unfold DerivedModel.AeL; prove_def

@[defn] protected theorem DP.gdP (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => GdP (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold DerivedModel.GdP; prove_def

@[defn] protected theorem DP.scP (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => ScP (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by
  unfold DerivedModel.ScP; prove_def

@[defn] protected theorem DP.bdP (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => BdP (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold DerivedModel.BdP; prove_def

@[defn] protected theorem DP.leP (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DP fun c => LeP (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  unfold DerivedModel.LeP; prove_def

end Definable

section Uniform

variable {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.aeL {φ : ∀ A : ZModel.{u}, (Fin n → A) → A → A → Prop} (h₀ : UT f₀)
    (h₁ : UT f₁) (h₂ : UT f₂) (hφ : UP fun A (c : Fin (n + 2) → A) =>
      φ A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) :
    UP fun A c => AeL (f₀ A c) (f₁ A c) (f₂ A c) (φ A c) := by
  unfold DerivedModel.AeL
  exact UP.lg h₂ (UP.mem (UT.sep (by prove_up) hφ) (by prove_up))

@[defnu] protected theorem UP.gdP (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => GdP (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.GdP; prove_up

@[defnu] protected theorem UP.scP (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) :
    UP fun A c => ScP (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by
  unfold DerivedModel.ScP; prove_up

@[defnu] protected theorem UP.bdP (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => BdP (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.BdP; prove_up

@[defnu] protected theorem UP.leP (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) (h₈ : UT f₈) :
    UP fun A c => LeP (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c)
      (f₈ A c) := by
  unfold DerivedModel.LeP; prove_up

@[defnu] protected theorem UT.mnP (h₀ : UT f₀) (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => MnP (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.MnP; prove_up

end Uniform

/-- The hypotheses on a player: the player moves at the elements of `E` and at least at every second
place, the tree `T` is homogeneous with the system `ν`, the conditions are ordinal definable from
`P`, and `l` is an ordinal above their number with the measure `Lg l`. -/
structure PlHyp (E T κ ν l P : V) : Prop where
  lg : LgHyp l
  num : enN P (Cdn P) ⊆ l
  ord : IsOrd l
  hom : IsHomogFor omega omega κ T ν
  alt : ∀ k, k ∈ (omega : V) → k ∉ E → succ k ∈ E
  odE : IsOD P E
  odT : IsOD P T
  odκ : IsOD P κ
  odν : IsOD P ν

section Player

variable {E T κ ν l P p q s y : V}

namespace PlHyp

variable (h : PlHyp E T κ ν l P)

include h

theorem isMeasOn₁ (hs : s ∈ FinSeq (omega : V)) : IsMeasOn₁ (FinSeq κ) (app ν s) :=
  mem_meas₁.1 (h.hom.sys.func.app_mem hs)

/-- Almost all `X` and `t`: the conditions are closed, and `t` is in the section of the tree. -/
theorem ae_base (hs : s ∈ FinSeq (omega : V)) : AeL (FinSeq κ) (app ν s) l fun X t =>
    IsCds (Qs P X) ∧ opair s t ∈ T ∧ dom t = dom s := by
  have hU := h.isMeasOn₁ hs
  refine ((AeL.of_lg hU (Lg.isCds h.lg h.num)).and h.lg hU (AeL.of_mem h.lg hU (h.hom.large s hs))
    ).mono hU fun X t _ _ h1 => ⟨h1.1, (mem_sect.1 h1.2).2, ?_⟩
  exact (h.hom.tree.of_mem (mem_sect.1 h1.2).2).2.2

/-- **At a good position every move of the opponent decreases the rank.** -/
theorem opponent (hp : p ∈ FinSeq (Rl V)) (hk : dom p ∉ E) (hg : GdP E T κ ν l P p) (hy : y ∈ Rl V) :
    ScP E T κ ν l P p y := by
  have hs := dgs_mem_pw (mem_pw_dom hp)
  have hU := h.isMeasOn₁ (pw_subset _ hs)
  refine (AeL.and h.lg hU hg (h.ae_base (pw_subset _ hs))).mono hU fun X t _ ht ⟨h1, h2, h3, h4⟩ α hα => ?_
  exact h1.opponent h2 hp (h4.trans (mem_pw.1 hs).2) hk h3 hy hα

/-- A move that decreases the rank gives a good position. -/
theorem gdP_snoc (hp : p ∈ FinSeq (Rl V)) (hy : y ∈ Rl V) (hg : ScP E T κ ν l P p y) :
    GdP E T κ ν l P (snoc p y) := by
  have hpy := snoc_mem_FinSeq hp hy
  have hs := dgs_mem_pw (mem_pw_dom hp)
  have hs' := dgs_mem_pw (mem_pw_dom hpy)
  have hsF := pw_subset _ hs
  have hsF' := pw_subset _ hs'
  have hU := h.isMeasOn₁ hsF
  have hU' := h.isMeasOn₁ hsF'
  have hd := dom_snoc hp hy
  have hsub : dgs p ⊆ dgs (snoc p y) := by
    have h1 := dgs_rst hpy (dom_mem_omega hp) (by rw [hd]; exact subset_succ_self _)
    rw [(isFunc_of_mem_FinSeq hp).rst_snoc hy] at h1
    rw [h1]; exact rst_subset
  have hdim := h.hom.sys.dim _ hsF
  have hdim' := h.hom.sys.dim _ hsF'
  rw [(mem_pw.1 hs).2] at hdim
  rw [(mem_pw.1 hs').2, hd] at hdim'
  refine Lg.mono hg fun X _ h1 => ?_
  have h2 := ((h.hom.sys.proj _ _ hsF hsF' hsub).ae_iff hU'.ult hU.ult hdim
    (P := fun t => ∀ α, α ∈ κ → HasRk E T κ (Qs P X) (snoc p y) (snoc t α) ∧
      rnk E T κ (Qs P X) (snoc p y) (snoc t α) ∈ rnk E T κ (Qs P X) p t)).1 h1
  refine ae_mono hU'.ult (ae_and hU'.ult h2 ((mem_iff_ae pw_subset).1 hdim'.2)) fun u hu ⟨h3, h4⟩ => ?_
  have h5 := (mem_pw_iff (succ_mem_omega (dom_mem_omega hp))).1 h4
  have h6 := (h3 _ (h5.app_mem (mem_succ.2 (.inr rfl)))).1
  rwa [snoc_rst_of_mem hu (by rw [h5.dom_eq]; exact mem_succ.2 (.inr rfl)), h5.rst_self] at h6

omit h in
theorem _root_.DerivedModel.mem_MnP : p ∈ MnP E T κ ν l P s ↔ p ∈ pw (Rl V) (dom s) ∧ dgs p = s ∧
    BdP E T κ ν l P p ∧ ∀ q, q ∈ pw (Rl V) (dom s) → dgs q = s → BdP E T κ ν l P q →
      LeP E T κ ν l P s p q := mem_sep

/-- If some good position with the digits `s` has no move that decreases the rank, then there is one
of least rank. -/
theorem exists_mem_MnP (hs : s ∈ FinSeq (omega : V)) (hp : p ∈ pw (Rl V) (dom s)) (hps : dgs p = s)
    (hb : BdP E T κ ν l P p) : ∃ p₀, p₀ ∈ MnP E T κ ν l P s := by
  by_contra hcon
  push Not at hcon
  have hU := h.isMeasOn₁ hs
  have hN : ∀ q, q ∈ sep (pw (Rl V) (dom s)) (fun q => dgs q = s ∧ BdP E T κ ν l P q) ↔
      q ∈ pw (Rl V) (dom s) ∧ dgs q = s ∧ BdP E T κ ν l P q := fun q => mem_sep
  have hD : DCon (sep (pw (Rl V) (dom s)) fun q => dgs q = s ∧ BdP E T κ ν l P q) :=
    (isImR_Rl.FinSeq.dcon h.lg.dc).sub fun q hq => pw_subset _ ((hN q).1 hq).1
  obtain ⟨f, hf, -, h1⟩ := hD.exists_seq (R := fun q q' => ¬ LeP E T κ ν l P s q q')
    ((hN p).2 ⟨hp, hps, hb⟩) fun q hq => by
      obtain ⟨h1, h2, h3⟩ := (hN q).1 hq
      by_contra h4
      push Not at h4
      exact hcon q (mem_MnP.2 ⟨h1, h2, h3, fun q' h5 h6 h7 => h4 q' ((hN q').2 ⟨h5, h6, h7⟩)⟩)
  have h2 : ∀ k, k ∈ (omega : V) → AeL (FinSeq κ) (app ν s) l fun X t =>
      HasRk E T κ (Qs P X) (app f k) t ∧
        ¬ rnk E T κ (Qs P X) (app f k) t ⊆ rnk E T κ (Qs P X) (app f (succ k)) t := fun k hk => by
    obtain ⟨-, h3, h4⟩ := (hN _).1 (hf.app_mem hk)
    have h5 := h4.1
    rw [GdP, h3] at h5
    exact AeL.and h.lg hU h5 ((AeL.dich h.lg hU).resolve_left (h1 k hk))
  obtain ⟨X, t, -, -, h3⟩ := AeL.exists h.lg hU (AeL.all h.lg hU (φ := fun k X t =>
    HasRk E T κ (Qs P X) (app f k) t ∧
      ¬ rnk E T κ (Qs P X) (app f k) t ⊆ rnk E T κ (Qs P X) (app f (succ k)) t) h2)
  refine not_descending_from (F := fun k => rnk E T κ (Qs P X) (app f k) t) (by prove_def)
    empty_mem_omega fun k hk _ => ?_
  exact ((h3 _ (succ_mem_omega hk)).1.spec.1.mem_or_subset (h3 k hk).1.spec.1).resolve_right (h3 k hk).2

/-- The set of the positions of least rank is a condition. -/
theorem MnP_mem (hs : s ∈ FinSeq (omega : V)) (h0 : ∃ p₀, p₀ ∈ MnP E T κ ν l P s) :
    MnP E T κ ν l P s ∈ Cdn P := by
  refine mem_Cdn.2 ⟨h0, ⟨dom s, dom_mem_omega hs, fun p hp => (mem_MnP.1 hp).1⟩, ?_⟩
  refine .of_UT (f := fun _ c => MnP (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)) (by prove_up)
    (c := ![E, T, κ, ν, l, P, s]) fun i => ?_
  fin_cases i
  exacts [h.odE, h.odT, h.odκ, h.odν, .ord h.ord, .self P,
    .of_mem_FinSeq (fun x hx => .ord (isOrd_of_mem_omega hx)) hs]

/-- **At a good position the player has a move that decreases the rank.** -/
theorem exists_move (hp : p ∈ FinSeq (Rl V)) (hk : dom p ∈ E) (hg : GdP E T κ ν l P p) :
    ∃ y, y ∈ Rl V ∧ ScP E T κ ν l P p y := by
  by_contra hcon
  obtain ⟨s, hs⟩ : ∃ s, s = dgs p := ⟨_, rfl⟩
  have hs' := dgs_mem_pw (mem_pw_dom hp)
  rw [← hs] at hs'
  have hsF := pw_subset _ hs'
  have hds : dom s = dom p := (mem_pw.1 hs').2
  have hkω : dom s ∈ (omega : V) := dom_mem_omega hsF
  have hU := h.isMeasOn₁ hsF
  have h0 := h.exists_mem_MnP hsF (hds.symm ▸ mem_pw_dom hp) hs.symm ⟨hg, hcon⟩
  have hM := h.MnP_mem hsF h0
  obtain ⟨p₀, hp₀⟩ := h0
  obtain ⟨hp1, hp2, hp3, hp4⟩ := mem_MnP.1 hp₀
  have hg₀ := hp3.1
  rw [GdP, hp2] at hg₀
  -- the condition that gives the rank of `p₀`
  obtain ⟨ξ, -, h1⟩ := AeL.const h.lg hU (φ := fun ξ X t => ξ ∈ enN P (Cdn P) ∧ p₀ ∈ cdI P ξ ∧
      HasRk E T κ (Qs P X) p₀ t ∧
        opair (cdI P ξ) t ∈ RkL E T κ (Qs P X) (rnk E T κ (Qs P X) p₀ t))
    (AeL.mono hU hg₀ fun X t _ _ h1 => by
      obtain ⟨-, C, hC, h2, h3⟩ := h1.spec
      obtain ⟨ξ, hξ, hξ', rfl⟩ := mem_Qs.1 hC
      exact ⟨ξ, hξ, hξ', h2, h1, h3⟩)
  obtain ⟨X₁, t₁, -, -, hξ, hξp, -⟩ := AeL.exists h.lg hU h1
  have hC := mem_Cdn.1 (cdI_mem hξ)
  have hC₀ : cdI P ξ ∩ MnP E T κ ν l P s ∈ Cdn P := by
    obtain ⟨k, hk', h2⟩ := hC.2.1
    exact mem_Cdn.2 ⟨⟨p₀, mem_inter.2 ⟨hξp, hp₀⟩⟩, ⟨k, hk', fun q hq => h2 q (mem_inter.1 hq).1⟩,
      hC.2.2.inter (isOD_of_mem_Cdn _ hM)⟩
  -- the condition over it
  obtain ⟨η, -, h2⟩ := AeL.const h.lg hU (φ := fun η X t => HasRk E T κ (Qs P X) p₀ t ∧
      η ∈ enN P (Cdn P) ∧ cdI P η ∈ Qs P X ∧ Over (dom s) (cdI P ξ ∩ MnP E T κ ν l P s) (cdI P η) ∧
        ∀ α, α ∈ κ → opair (cdI P η) (snoc t α) ∈
          bigU (rnk E T κ (Qs P X) p₀ t) (RkL E T κ (Qs P X)))
    (AeL.mono hU (AeL.and h.lg hU (AeL.and h.lg hU h1 (h.ae_base hsF))
      (AeL.of_lg hU (Lg.cnd_mem_Qs h.lg h.num hC₀)))
      fun X t _ _ ⟨⟨⟨_, _, h3, h4⟩, h5, h6, h7⟩, h8⟩ => by
        obtain ⟨D, hD, h9, h10⟩ := exists_over_of_mem_RkL h5 (by rwa [h7, hds]) h4 h8
          (fun q hq => (mem_inter.1 hq).1) (fun q hq => (mem_MnP.1 (mem_inter.1 hq).2).2.1) h6
        obtain ⟨η, hη, hη', rfl⟩ := mem_Qs.1 hD
        exact ⟨η, hη, h3, hη', hD, h7 ▸ h9, h10⟩)
  obtain ⟨X₂, t₂, -, -, -, hη, -, h3, -⟩ := AeL.exists h.lg hU h2
  obtain ⟨u, hu⟩ := (mem_Cdn.1 (cdI_mem hη)).1
  -- an element `q ⌢ y` of this condition
  have hu1 := h3.1 u hu
  have hu2 := (mem_pw_iff (succ_mem_omega hkω)).1 hu1
  obtain ⟨hq1, hq2, hq3, -⟩ := mem_MnP.1 (mem_inter.1 (h3.2 u hu)).2
  have hsu : snoc (rst u (dom s)) (app u (dom s)) = u := by
    rw [snoc_rst_of_mem (pw_subset _ hu1) (by rw [hu2.dom_eq]; exact mem_succ.2 (.inr rfl)), hu2.rst_self]
  refine hq3.2 ⟨app u (dom s), hu2.app_mem (mem_succ.2 (.inr rfl)), ?_⟩
  rw [ScP, hq2, hsu]
  refine AeL.mono hU (AeL.and h.lg hU h2 (hp4 _ hq1 hq2 hq3)) fun X t _ _ ⟨⟨h4, _, h5, _, h6⟩, h7⟩ α hα => ?_
  obtain ⟨h8, h9⟩ := rnk_mem_of_mem_bigU h4.spec.1 h5 hu (h6 α hα)
  exact ⟨h8, h7 _ h9⟩

/-- The empty position is good if it has a rank for almost all sets of conditions. -/
theorem gdP_empty (hr : Lg l fun X => Ranked E T κ (Qs P X) (pw (Rl V) ∅) ∅) : GdP E T κ ν l P ∅ := by
  have hd : dgs (∅ : V) = ∅ := by
    have h1 := dgs_mem_pw (mem_pw_zero.2 (rfl : (∅ : V) = ∅) : ∅ ∈ pw (Rl V) ∅)
    exact mem_pw_zero.1 h1
  have hs : (∅ : V) ∈ FinSeq (omega : V) := empty_mem_FinSeq _
  have hU := h.isMeasOn₁ hs
  rw [GdP, hd]
  refine AeL.mono hU (AeL.and h.lg hU (AeL.of_lg hU hr) (h.ae_base hs)) fun X t _ ht ⟨h1, h2, _, h4⟩ => ?_
  rw [dom_empty] at h4
  obtain rfl : t = ∅ := mem_pw_zero.1 (mem_pw.2 ⟨ht, h4⟩)
  exact ⟨_, h2.one, mem_pw_zero.2 rfl, h1⟩

end PlHyp

end Player

/-! ### Strategies -/

section Strategies

/-- The nested pairs of the first `k` terms of `p`. -/
noncomputable def nstR (p k : V) : V := natRec (cstR ∅) (fun i r => jn r (app p i)) k

@[defn] protected theorem DT.nstR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => nstR (f c) (g c) := by unfold DerivedModel.nstR; prove_def

/-- The real that codes a finite sequence of reals. -/
noncomputable def cdR (p : V) : V := jn (cstR (dom p)) (nstR p (dom p))

@[defn] protected theorem DT.cdR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cdR (f c) := by
  unfold DerivedModel.cdR; prove_def

theorem nstR_empty (p : V) : nstR p ∅ = cstR ∅ := natRec_empty (by prove_def)

theorem nstR_succ (p : V) {k : V} (hk : k ∈ (omega : V)) : nstR p (succ k) = jn (nstR p k) (app p k) :=
  natRec_succ (by prove_def) hk

theorem nstR_mem {p k : V} (hp : p ∈ FinSeq (Rl V)) (hk : k ∈ (omega : V)) (h : k ⊆ dom p) :
    nstR p k ∈ Rl V := by
  refine omega_induction (P := fun k => k ⊆ dom p → nstR p k ∈ Rl V) (by prove_def)
    (fun _ => by rw [nstR_empty]; exact cstR_mem empty_mem_omega) (fun k hk ih h => ?_) hk h
  rw [nstR_succ p hk]
  exact jn_mem (ih fun z hz => h z (mem_succ.2 (.inl hz)))
    ((mem_FinSeq_dom hp).2.app_mem (h k (mem_succ.2 (.inr rfl))))

theorem cdR_mem {p : V} (hp : p ∈ FinSeq (Rl V)) : cdR p ∈ Rl V :=
  jn_mem (cstR_mem (mem_FinSeq_dom hp).1) (nstR_mem hp (mem_FinSeq_dom hp).1 (Subset.refl _))

theorem cdR_inj {p q : V} (hp : p ∈ FinSeq (Rl V)) (hq : q ∈ FinSeq (Rl V)) (h : cdR p = cdR q) :
    p = q := by
  obtain ⟨hd, hpf⟩ := mem_FinSeq_dom hp
  obtain ⟨hd', hqf⟩ := mem_FinSeq_dom hq
  obtain ⟨h1, h2⟩ := jn_inj (cstR_mem hd) (nstR_mem hp hd (Subset.refl _)) (cstR_mem hd')
    (nstR_mem hq hd' (Subset.refl _)) h
  have h3 : dom p = dom q := by
    rw [← app_cstR (n := dom p) empty_mem_omega, h1, app_cstR empty_mem_omega]
  have key : ∀ k, k ∈ (omega : V) → k ⊆ dom p → nstR p k = nstR q k →
      ∀ i, i ∈ k → app p i = app q i := fun k hk => by
    refine omega_induction (P := fun k => k ⊆ dom p → nstR p k = nstR q k →
      ∀ i, i ∈ k → app p i = app q i) (by prove_def) (fun _ _ i hi => (notMem_empty i hi).elim)
        (fun k hk ih h h' i hi => ?_) hk
    have h4 : k ⊆ dom p := fun z hz => h z (mem_succ.2 (.inl hz))
    have h5 := h k (mem_succ.2 (.inr rfl))
    rw [nstR_succ p hk, nstR_succ q hk] at h'
    obtain ⟨h6, h7⟩ := jn_inj (nstR_mem hp hk h4) (hpf.app_mem h5) (nstR_mem hq hk (h3 ▸ h4))
      (hqf.app_mem (h3 ▸ h5)) h'
    rcases mem_succ.1 hi with hi | rfl
    exacts [ih h4 h6 i hi, h7]
  rw [← h3] at h2 hqf
  exact hpf.isFn.ext hqf.isFn (key _ hd (Subset.refl _) h2)

/-- With uniformization a strategy chooses moves with a definable property. -/
theorem UnifRl.exists_strategy (hu : UnifRl V) {R : V → V → Prop}
    (h : ∀ p, p ∈ FinSeq (Rl V) → ∃ y, y ∈ Rl V ∧ R p y)
    (hd : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ σ, IsFunc σ (FinSeq (Rl V)) (Rl V) ∧ ∀ p, p ∈ FinSeq (Rl V) → R p (app σ p) := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  obtain ⟨f, hf, h1⟩ := hu.exists_fn (R := fun r y => ∀ p, p ∈ FinSeq (Rl V) → cdR p = r → R p y)
    fun r hr => by
      by_cases h2 : ∃ p, p ∈ FinSeq (Rl V) ∧ cdR p = r
      · obtain ⟨p, hp, rfl⟩ := h2
        obtain ⟨y, hy, h3⟩ := h p hp
        exact ⟨y, hy, fun q hq h4 => cdR_inj hq hp h4 ▸ h3⟩
      · exact ⟨r, hr, fun p hp h3 => (h2 ⟨p, hp, h3⟩).elim⟩
  refine ⟨lam (FinSeq (Rl V)) fun p => app f (cdR p), (isFn_lam _).isFunc fun p hp => ?_, fun p hp => ?_⟩
  · rw [app_lam hp]; exact hf.app_mem (cdR_mem hp)
  · rw [app_lam hp]; exact h1 _ (cdR_mem hp) p hp rfl

variable {E T κ ν l P : V}

/-- **A player with a good empty position wins.** -/
theorem PlHyp.exists_wins (h : PlHyp E T κ ν l P) (hu : UnifRl V) (hg : GdP E T κ ν l P ∅) :
    ∃ σ, Wins (Rl V) σ E (sep (funcs omega (Rl V)) fun x => rds x ∉ proj T κ) := by
  obtain ⟨σ, hσ, h1⟩ := hu.exists_strategy (R := fun p y => dom p ∈ E → GdP E T κ ν l P p →
    ScP E T κ ν l P p y) fun p hp => by
      by_cases h1 : dom p ∈ E ∧ GdP E T κ ν l P p
      · obtain ⟨y, hy, h2⟩ := h.exists_move hp h1.1 h1.2
        exact ⟨y, hy, fun _ _ => h2⟩
      · exact ⟨_, cstR_mem empty_mem_omega, fun h2 h3 => (h1 ⟨h2, h3⟩).elim⟩
  refine ⟨σ, hσ, fun x hx hfol => (mem_sep).2 ⟨mem_funcs.2 hx, fun hxT => ?_⟩⟩
  have hF := fun k (hk : k ∈ (omega : V)) => hx.rst_mem_FinSeq hk
  -- all positions of the run are good
  have h2 : ∀ k, k ∈ (omega : V) → GdP E T κ ν l P (rst x k) →
      ScP E T κ ν l P (rst x k) (app x k) := fun k hk h2 => by
    by_cases hkE : k ∈ E
    · rw [hfol k hk hkE]
      exact h1 _ (hF k hk) (by rwa [dom_rst_branch hx hk]) h2
    · exact h.opponent (hF k hk) (by rwa [dom_rst_branch hx hk]) h2 (hx.app_mem hk)
  have h3 : ∀ k, k ∈ (omega : V) → GdP E T κ ν l P (rst x k) := fun k hk => by
    refine omega_induction (P := fun k => GdP E T κ ν l P (rst x k)) (by prove_def)
      (by rwa [rst_empty]) (fun k hk ih => ?_) hk
    have h4 := h.gdP_snoc (hF k hk) (hx.app_mem hk) (h2 k hk ih)
    rwa [hx.snoc_rst hk] at h4
  -- one set of conditions for all positions
  obtain ⟨X, -, h4⟩ := Lg.exists h.lg (Lg.all h.lg (P := fun k X => sep (FinSeq κ) (fun t =>
      ∀ α, α ∈ κ → HasRk E T κ (Qs P X) (snoc (rst x k) (app x k)) (snoc t α) ∧
        rnk E T κ (Qs P X) (snoc (rst x k) (app x k)) (snoc t α) ∈ rnk E T κ (Qs P X) (rst x k) t) ∈
          app ν (dgs (rst x k))) fun k hk => h2 k hk (h3 k hk))
  -- a thread
  have hc : CtblComplete (twr ν (rds x)) := by
    rw [← projM_omega, h.hom.proj_eq] at hxT
    exact (mem_homS.1 hxT).2
  obtain ⟨f, hf, h5⟩ := hc (lam omega fun k => sep (FinSeq κ) (fun t =>
      ∀ α, α ∈ κ → HasRk E T κ (Qs P X) (snoc (rst x k) (app x k)) (snoc t α) ∧
        rnk E T κ (Qs P X) (snoc (rst x k) (app x k)) (snoc t α) ∈ rnk E T κ (Qs P X) (rst x k) t))
    fun k hk => by
      rw [app_lam hk, app_twr hk, ← dgs_rst_branch hx hk]
      exact h4 k hk
  have h6 : ∀ k, k ∈ (omega : V) → rst f k ∈ FinSeq κ ∧
      ∀ α, α ∈ κ → HasRk E T κ (Qs P X) (snoc (rst x k) (app x k)) (snoc (rst f k) α) ∧
        rnk E T κ (Qs P X) (snoc (rst x k) (app x k)) (snoc (rst f k) α) ∈
          rnk E T κ (Qs P X) (rst x k) (rst f k) := fun k hk => by
    have h7 := h5 k hk
    rw [app_lam hk] at h7
    exact (mem_sep).1 h7
  have hfκ := isFunc_of_rst hf fun k hk => (h6 k hk).1
  refine not_descending_from (F := fun k => rnk E T κ (Qs P X) (rst x k) (rst f k)) (by prove_def)
    empty_mem_omega fun k hk _ => ?_
  have h7 := ((h6 k hk).2 _ (hfκ.app_mem hk)).2
  rwa [hx.snoc_rst hk, hfκ.snoc_rst hk] at h7

end Strategies

/-! ### Determinacy -/

section Determinacy

/-- If every set of reals is Suslin, then every relation on the reals has a uniformization. -/
theorem unifRl_of_isSuslin (hS : ∀ A : V, A ⊆ Rl V → IsSuslin A) : UnifRl V := fun E hE => by
  have hm : ∀ w, w ∈ sep (Rl V) (fun w => w ∈ E) ↔ w ∈ Rl V ∧ w ∈ E := fun w => mem_sep
  obtain ⟨F, hF, h1⟩ := (hS (sep (Rl V) fun w => w ∈ E) fun w hw => ((hm w).1 hw).1).exists_unif
  have h2 : ∀ x, x ∈ Rl V → ∃! z, z ∈ Rl V ∧ jn x z ∈ F := fun x hx => by
    obtain ⟨y, hy, h3⟩ := hE x hx
    exact h1 x hx ⟨y, hy, (hm _).2 ⟨jn_mem hx hy, h3⟩⟩
  obtain ⟨f, hf, h3⟩ := exists_fn_of_unique (R := fun x z => z ∈ Rl V ∧ jn x z ∈ F) (Rl V)
    (fun x hx => (h2 x hx).exists) fun x hx y z hy hz => (h2 x hx).unique hy hz
  exact ⟨f, hf.isFunc fun x hx => (h3 x hx).1, fun x hx => ((hm _).1 (hF _ (h3 x hx).2)).2⟩

/-- Uniformization gives dependent choice for the reals. -/
theorem UnifRl.dcon (hu : UnifRl V) : DCon (Rl V) := fun R x₀ hx₀ hR => by
  obtain ⟨f, hf, h1⟩ := hu.exists_fn (R := fun x y => opair x y ∈ R) hR
  let c : V → V := fun k => natRec x₀ (fun _ y => app f y) k
  have hc : DT fun a : Fin 1 → V => c (a 0) := by prove_def
  have h0 : c ∅ = x₀ := natRec_empty (by prove_def)
  have hs : ∀ k, k ∈ (omega : V) → c (succ k) = app f (c k) := fun k hk => natRec_succ (by prove_def) hk
  have hm : ∀ k, k ∈ (omega : V) → c k ∈ Rl V := fun k hk =>
    omega_induction (P := fun k => c k ∈ Rl V) (by prove_def) (h0 ▸ hx₀)
      (fun k hk ih => by rw [hs k hk]; exact hf.app_mem ih) hk
  refine ⟨lam omega c, (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hm k hk, ?_, fun k hk => ?_⟩
  · rw [app_lam empty_mem_omega, h0]
  · rw [app_lam hk, app_lam (succ_mem_omega hk), hs k hk]; exact h1 _ (hm k hk)

/-- The ordinal of a homogeneous tree on `ω × κ` is not empty. -/
theorem nonempty_of_isHomogFor {κ T ν : V} (h : IsHomogFor omega omega κ T ν) : ∃ α, α ∈ κ := by
  have h1 : snoc (∅ : V) ∅ ∈ FinSeq (omega : V) := snoc_mem_FinSeq (empty_mem_FinSeq _) empty_mem_omega
  have h2 := h.sys.dim _ h1
  rw [dom_snoc (empty_mem_FinSeq _) empty_mem_omega, dom_empty] at h2
  obtain ⟨u, hu⟩ := (mem_meas₁.1 (h.sys.func.app_mem h1)).ult.nonempty h2.2
  exact ⟨_, ((mem_pw_iff h2.1).1 hu).app_mem (mem_succ.2 (.inr rfl))⟩

/-- **Games on the reals with homogeneous payoff sets are determined**, if every set of reals is
Suslin: the runs that the first player loses are given by the projection of the homogeneous tree
`T`, and the runs that the second player loses by the projection of the homogeneous tree `T'`. -/
theorem isDet_of_homogeneous (h : AD V) (hS : ∀ A : V, A ⊆ Rl V → IsSuslin A) {θ A κ T ν κ' T' ν' : V}
    (hθ : IsTheta θ) (hκ : κ ∈ θ) (hκ' : κ' ∈ θ) (hT : IsHomogFor omega omega κ T ν)
    (hT' : IsHomogFor omega omega κ' T' ν') (hd : ∀ z, z ∈ proj T κ → z ∉ proj T' κ')
    (h1 : ∀ x, IsFunc x omega (Rl V) → x ∉ A → rds x ∈ proj T κ)
    (h2 : ∀ x, IsFunc x omega (Rl V) → x ∈ A → rds x ∈ proj T' κ') : IsDet (Rl V) evs A := by
  have hu := unifRl_of_isSuslin hS
  have hdc := hu.dcon
  have hI : ∀ {κ T ν : V}, κ ∈ θ → IsHomogFor omega omega κ T ν → IsImR κ := fun hκ hT =>
    let ⟨α, hα⟩ := nonempty_of_isHomogFor hT
    hθ.isImR hκ fun h0 => notMem_empty α (h0 ▸ hα)
  -- the parameter
  let P : V := opair (opair T (opair κ ν)) (opair T' (opair κ' ν'))
  have hP1 : IsOD P T := .of_opair_left (.of_opair_left (.self T))
  have hP2 : IsOD P κ := .of_opair_left (.of_opair_right (.of_opair_left (.self κ)))
  have hP3 : IsOD P ν := .of_opair_left (.of_opair_right (.of_opair_right (.self ν)))
  have hP1' : IsOD P T' := .of_opair_right (.of_opair_left (.self T'))
  have hP2' : IsOD P κ' := .of_opair_right (.of_opair_right (.of_opair_left (.self κ')))
  have hP3' : IsOD P ν' := .of_opair_right (.of_opair_right (.of_opair_right (.self ν')))
  have hE : IsOD P (evs : V) :=
    .of_UT (f := fun _ (_ : Fin 0 → _) => evs) (by prove_up) (c := ![]) fun i => i.elim0
  have hE' : IsOD P (omega \ evs : V) :=
    .of_UT (f := fun _ (_ : Fin 0 → _) => omega \ evs) (by prove_up) (c := ![]) fun i => i.elim0
  -- the measure
  obtain ⟨l, b, hl, hγl, hb⟩ := exists_isLms h hS hθ
    (hθ.isOrd.union_mem (AD.enN_cdn_mem h hS hθ P) hθ.omega_mem)
  have hL : LgHyp l := ⟨h, hdc, fun A hA => ⟨hS A hA, hS _ fun z hz => (mem_sdiff.1 hz).1⟩,
    ⟨θ, hθ, hl⟩, ⟨∅, hγl _ (mem_union.2 (.inr empty_mem_omega))⟩, ⟨b, hb⟩⟩
  have hγ : enN P (Cdn P) ⊆ l := fun z hz => hγl z (mem_union.2 (.inl hz))
  have hev : ∀ k, k ∈ (omega : V) → (succ k ∈ (evs : V) ↔ k ∉ (evs : V)) := fun k hk => by
    obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hk
    · exact iff_of_false (succ_dbl_notMem_evs hj) (not_not.2 (dbl_mem_evs hj))
    · rw [← dbl_succ hj]
      exact iff_of_true (dbl_mem_evs (succ_mem_omega hj)) (succ_dbl_notMem_evs hj)
  have hev' : ∀ k, k ∈ (omega : V) → (k ∈ (omega \ evs : V) ↔ k ∉ (evs : V)) := fun k hk => by
    rw [mem_sdiff, and_iff_right hk]
  have H : PlHyp evs T κ ν l P := ⟨hL, hγ, hθ.isOrd.mem hl, hT,
    fun k hk hkE => (hev k hk).2 hkE, hE, hP1, hP2, hP3⟩
  have H' : PlHyp (omega \ evs) T' κ' ν' l P := ⟨hL, hγ, hθ.isOrd.mem hl, hT',
    fun k hk hkE => (hev' _ (succ_mem_omega hk)).2 fun h3 => hkE ((hev' k hk).2 ((hev k hk).1 h3)),
    hE', hP1', hP2', hP3'⟩
  rcases Lg.dich hL (P := fun X => Ranked evs T κ (Qs P X) (pw (Rl V) ∅) ∅) with h3 | h3
  · -- the first player wins
    obtain ⟨σ, hσ, h4⟩ := H.exists_wins hu (H.gdP_empty h3)
    refine .inl ⟨σ, hσ, fun x hx hfol => by_contra fun h5 => ?_⟩
    exact ((mem_sep).1 (h4 x hx hfol)).2 (h1 x hx h5)
  · -- the second player wins
    have h4 : Lg l fun X => Ranked (omega \ evs) T' κ' (Qs P X) (pw (Rl V) ∅) ∅ :=
      (Lg.and hL h3 (Lg.isCds hL hγ)).mono fun X hX ⟨h4, h5⟩ => by
        by_contra h6
        obtain ⟨x, y, y', hx, hy, hy'⟩ := exists_common_branch h5
          (((isImR_Qs (mem_Pc.1 hX).2.1 ⟨_, h5.one⟩).prod
            ((hI hκ hT).FinSeq.prod (hI hκ' hT').FinSeq)).dcon hdc) hev hev' h4 h6
        exact hd x (mem_proj.2 ⟨mem_Rl.1 hx, y, hy⟩) (mem_proj.2 ⟨mem_Rl.1 hx, y', hy'⟩)
    obtain ⟨σ, hσ, h5⟩ := H'.exists_wins hu (H'.gdP_empty h4)
    refine .inr ⟨σ, hσ, fun x hx hfol => mem_sdiff.2 ⟨mem_funcs.2 hx, fun h6 => ?_⟩⟩
    exact ((mem_sep).1 (h5 x hx hfol)).2 (h2 x hx h6)

end Determinacy

end DerivedModel
