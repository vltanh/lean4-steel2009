module

public import DerivedModel.Section7.Lemma7_4Span
public import DerivedModel.Section8.Lemma8_3Scale

/-!
# The canonical witness

The formula `θ` in the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*. Let `φ` be a
sentence about the structures `(HC, ∈, A, B)`. A set `B` with `(HC, ∈, A, B) ⊨ φ` is a `φ`-witness
for `A`.

* `WitV φ R A B`: the bounded form of the statement that `B` is a `φ`-witness for `A`, with a set
  `R` in place of the set of reals.
* `WitAt φ R A X q β α ξ m B`: the set `B ⊆ R` is a `φ`-witness for `A`, and the ordinals `α, ξ, m`
  define it from `q` in the level `L_β(X)`.
* `CanWit φ R A X q β B`: in addition, `β` is the least level with such a witness, and `(α, ξ, m)`
  is the least triple that defines one there. There is at most one such pair `(β, B)`
  (`CanWit.unique`), and there is one if there is any witness that is ordinal definable from `q` in
  some level (`exists_canWit`).
* `Theta φ A X q u`: the real `u` belongs to the canonical witness. This is the formula `θ`.
* `canWit_iff`: the relation `CanWit` is absolute between transitive models of ZF.
* `canWit_span`: two models with a common initial part that contains the levels up to `β` agree on
  `CanWit`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] (φ : (LP 2).BoundedFormula Empty 0)

/-- The bounded form of the relation `(HC, ∈, A, B) ⊨ φ`, with a set `R` in place of the set of
reals. -/
def WitV (R A B : V) : Prop := (exists_real_of_HCSatR.{u} φ).choose.realV R omega (join2 R A B) ![]

/-- The set `B` is a `φ`-witness for `A`, and `(α, ξ, m)` defines it from `q` in the level `L_β(X)`.
-/
def WitAt (R A X q β α ξ m B : V) : Prop := LvDef X q β α ξ m B ∧ B ⊆ R ∧ WitV φ R A B

/-- The lexicographic order of quadruples. -/
def LexLE (β α ξ m β' α' ξ' m' : V) : Prop :=
  β ∈ β' ∨ (β = β' ∧ (α ∈ α' ∨ (α = α' ∧ (ξ ∈ ξ' ∨ (ξ = ξ' ∧ (m ∈ m' ∨ m = m'))))))

/-- **The canonical witness.** The ordinal `β` is the least level of the hierarchy over `X` with a
`φ`-witness for `A` that is ordinal definable from `q` in this level, and `B` is the witness with
the least defining ordinals.

The paper takes first the least level `γ₀` with any `φ`-witness and then the real in `q`; here `q`
comes first, and if a witness is definable from `q` in the level `γ₀`, then `β = γ₀`, so that the
argument does not change. -/
def CanWit (R A X q β B : V) : Prop :=
  ∃ α, α ∈ β ∧ ∃ ξ, ξ ∈ β ∧ ∃ m, m ∈ (omega : V) ∧ WitAt φ R A X q β α ξ m B ∧
    ∀ β', β' ∈ succ β → ∀ α', α' ∈ β' → ∀ ξ', ξ' ∈ β' → ∀ m', m' ∈ (omega : V) → ∀ B', B' ∈ Lv X β' →
      WitAt φ R A X q β' α' ξ' m' B' → LexLE β α ξ m β' α' ξ' m'

/-- The formula `θ` in the proof of Lemma 7.4: the real `u` belongs to the canonical `φ`-witness for
`A`. -/
def Theta (A X q u : V) : Prop := ∃ β B, CanWit φ (Rl V) A X q β B ∧ u ∈ B

end Defs

section Definable

variable {n : ℕ} (φ : (LP 2).BoundedFormula Empty 0) {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem _root_.SetModel.D1.witV (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) :
    D1 fun A c => WitV φ (f₁ A c) (f₂ A c) (f₃ A c) :=
  (D1.realV (exists_real_of_HCSatR.{u} φ).choose h₁ (.join2 h₁ h₂ h₃) (t := fun i => i.elim0) fun i => i.elim0).congr
    fun _ _ => iff_of_eq (congrArg _ (funext fun i => i.elim0))

theorem _root_.SetModel.D1.witAt (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) (h₅ : S1T f₅) (h₆ : S1T f₆)
    (h₇ : S1T f₇) (h₈ : S1T f₈) (h₉ : S1T f₉) : D1 fun A c =>
      WitAt φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) (f₉ A c) :=
  .and (.lvDef h₃ h₄ h₅ h₆ h₇ h₈ h₉) (.and (.subset h₉ h₁) (.witV φ h₁ h₂ h₉))

theorem d1_canWit : D1 fun (A : ZModel.{u}) (c : Fin 6 → A) => CanWit φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  unfold CanWit LexLE
  repeat' first
    | refine D1.witAt φ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | s1_step

theorem up_theta : UP fun (A : ZModel.{u}) (c : Fin 4 → A) => Theta φ (c 0) (c 1) (c 2) (c 3) := by
  have h : UP fun (A : ZModel.{u}) (c : Fin 6 → A) => CanWit φ (Rl A) (c 0) (c 1) (c 2) (c 4) (c 5) :=
    ((d1_canWit φ).pos.up.subst (t := ![fun A _ => Rl A, fun _ c => c 0, fun _ c => c 1, fun _ c => c 2,
      fun _ c => c 4, fun _ c => c 5]) fun i => by
        fin_cases i <;> first | exact .var _ | exact (by prove_up : UT fun A (_ : Fin 6 → A) => Rl A))
  exact .ex (.ex (.and h (by prove_up)))

end Definable

section Basic

variable {V : Type u} [L.Structure V] [IsZF V] {φ : (LP 2).BoundedFormula Empty 0}
  {R A X q β α ξ m B β' α' ξ' m' B' : V}

theorem witV_iff (hA : A ⊆ Rl V) (hB : B ⊆ Rl V) : WitV φ (Rl V) A B ↔ HCSat ![A, B] φ ![] := by
  obtain ⟨h1, h2⟩ := secR_join2 hA hB
  have h3 := (exists_real_of_HCSatR.{u} φ).choose_spec ⟨V⟩ (join2 (Rl V) A B) ![] join2_subset fun i => i.elim0
  rw [WitV, RF.realV_iff (fun _ h => h) _ fun i => i.elim0]
  refine h3.symm.trans ?_
  rw [show (fun i : Fin 2 => secR (join2 (Rl V) A B) (num i)) = ![A, B] from funext (Fin.forall_fin_two.2 ⟨h1, h2⟩)]
  constructor
  · rintro ⟨c, -, h⟩; rwa [Subsingleton.elim ![] c]
  · exact fun h => ⟨![], fun i => i.elim0, h⟩

theorem CanWit.witAt (h : CanWit φ R A X q β B) : ∃ α ξ m, WitAt φ R A X q β α ξ m B :=
  let ⟨α, _, ξ, _, m, _, h, _⟩ := h; ⟨α, ξ, m, h⟩

theorem CanWit.isOrd (h : CanWit φ R A X q β B) : IsOrd β := let ⟨_, _, _, h, _⟩ := h.witAt; h.1

theorem CanWit.subset (h : CanWit φ R A X q β B) : B ⊆ R := let ⟨_, _, _, _, h, _⟩ := h.witAt; h

theorem CanWit.witV (h : CanWit φ R A X q β B) : WitV φ R A B := let ⟨_, _, _, _, _, h⟩ := h.witAt; h

theorem CanWit.mem_Lv (h : CanWit φ R A X q β B) : B ∈ Lv X β := let ⟨_, _, _, h, _⟩ := h.witAt; h.2.2.2.2.2.1

theorem LexLE.antisymm (hβ : IsOrd β) (hβ' : IsOrd β') (hα : α ∈ β) (hα' : α' ∈ β') (hξ : ξ ∈ β) (hξ' : ξ' ∈ β')
    (hm : m ∈ (omega : V)) (h : LexLE β α ξ m β' α' ξ' m') (h' : LexLE β' α' ξ' m' β α ξ m) :
    β = β' ∧ α = α' ∧ ξ = ξ' ∧ m = m' := by
  have key : ∀ {a b : V}, IsOrd a → a ∈ b → b ∈ a → False := fun ha h1 h2 => mem_irrefl _ (ha.1 _ h2 _ h1)
  have e1 : β = β' := by
    rcases h with h | h
    · rcases h' with h' | h'
      · exact (key hβ h h').elim
      · exact h'.1.symm
    · exact h.1
  subst e1
  have h1 := (h.resolve_left (mem_irrefl _)).2
  have h1' := (h'.resolve_left (mem_irrefl _)).2
  have hαO := hβ.mem hα
  have e2 : α = α' := by
    rcases h1 with h | h
    · rcases h1' with h' | h'
      · exact (key hαO h h').elim
      · exact h'.1.symm
    · exact h.1
  subst e2
  have h2 := (h1.resolve_left (mem_irrefl _)).2
  have h2' := (h1'.resolve_left (mem_irrefl _)).2
  have hξO := hβ.mem hξ
  have e3 : ξ = ξ' := by
    rcases h2 with h | h
    · rcases h2' with h' | h'
      · exact (key hξO h h').elim
      · exact h'.1.symm
    · exact h.1
  subst e3
  have h3 := (h2.resolve_left (mem_irrefl _)).2
  have h3' := (h2'.resolve_left (mem_irrefl _)).2
  refine ⟨rfl, rfl, rfl, ?_⟩
  rcases h3 with h | h
  · rcases h3' with h' | h'
    · exact (key (isOrd_omega.mem hm) h h').elim
    · exact h'.symm
  · exact h

/-- **There is at most one canonical witness.** -/
theorem CanWit.unique (h : CanWit φ R A X q β B) (h' : CanWit φ R A X q β' B') : β = β' ∧ B = B' := by
  obtain ⟨α, hα, ξ, hξ, m, hm, h1, h2⟩ := h
  obtain ⟨α', hα', ξ', hξ', m', hm', h1', h2'⟩ := h'
  have hβ := h1.1.1
  have hβ' := h1'.1.1
  have hB := h1.1.2.2.2.2.2.1
  have hB' := h1'.1.2.2.2.2.2.1
  have key : LexLE β α ξ m β' α' ξ' m' ∧ LexLE β' α' ξ' m' β α ξ m := by
    rcases hβ.trichotomy hβ' with h | rfl | h
    · exact ⟨.inl h, h2' β (mem_succ.2 (.inl h)) α hα ξ hξ m hm B hB h1⟩
    · exact ⟨h2 _ (mem_succ.2 (.inr rfl)) _ hα' _ hξ' _ hm' _ hB' h1',
        h2' _ (mem_succ.2 (.inr rfl)) _ hα _ hξ _ hm _ hB h1⟩
    · exact ⟨h2 β' (mem_succ.2 (.inl h)) α' hα' ξ' hξ' m' hm' B' hB' h1', .inl h⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key.1.antisymm hβ hβ' hα hα' hξ hξ' hm key.2
  exact ⟨rfl, h1.1.unique h1'.1⟩

/-- The truth of `θ` in terms of the canonical witness. -/
theorem CanWit.theta_iff {u : V} (h : CanWit φ (Rl V) A X q β B) : Theta φ A X q u ↔ u ∈ B :=
  ⟨fun ⟨_, _, h1, h2⟩ => (h1.unique h).2 ▸ h2, fun h1 => ⟨_, _, h, h1⟩⟩

/-- **Existence of the canonical witness**, if there is a witness that is ordinal definable from `q`
in some level. -/
theorem exists_canWit (h : WitAt φ R A X q β α ξ m B) : ∃ β B, CanWit φ R A X q β B := by
  have hP : DP fun c : Fin 5 → V => WitAt φ R A X q (c 0) (c 1) (c 2) (c 3) (c 4) :=
    ((D1.witAt φ (n := 9) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
      (.var 8)).pos.up.dp ⟨V⟩).subst (t := ![fun _ => R, fun _ => A, fun _ => X, fun _ => q, fun c => c 0,
        fun c => c 1, fun c => c 2, fun c => c 3, fun c => c 4]) fun i => by
          fin_cases i <;> first | exact .const _ | exact .var _
  have hP₀ : ∀ {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V}, DT f₁ → DT f₂ → DT f₃ → DT f₄ → DT f₅ →
      DP fun c => WitAt φ R A X q (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := fun h₁ h₂ h₃ h₄ h₅ =>
    hP.subst (t := ![_, _, _, _, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨b, hb, ⟨α₁, ξ₁, m₁, B₁, h1⟩, hb'⟩ := h.1.1.exists_least
    (P := fun b => ∃ α ξ m B, WitAt φ R A X q b α ξ m B) ⟨α, ξ, m, B, h⟩
    (.ex (.ex (.ex (.ex (hP₀ (.var _) (.var _) (.var _) (.var _) (.var _))))))
  obtain ⟨a, ha, ⟨ξ₂, m₂, B₂, h2⟩, ha'⟩ := (hb.mem h1.1.2.1).exists_least
    (P := fun a => ∃ ξ m B, WitAt φ R A X q b a ξ m B) ⟨ξ₁, m₁, B₁, h1⟩
    (.ex (.ex (.ex (hP₀ (.const _) (.var _) (.var _) (.var _) (.var _)))))
  obtain ⟨x, hx, ⟨m₃, B₃, h3⟩, hx'⟩ := (hb.mem h2.1.2.2.1).exists_least
    (P := fun x => ∃ m B, WitAt φ R A X q b a x m B) ⟨m₂, B₂, h2⟩
    (.ex (.ex (hP₀ (.const _) (.const _) (.var _) (.var _) (.var _))))
  obtain ⟨k, hk, ⟨B₄, h4⟩, hk'⟩ := (isOrd_omega.mem h3.1.2.2.2.1).exists_least
    (P := fun k => ∃ B, WitAt φ R A X q b a x k B) ⟨B₃, h3⟩
    (.ex (hP₀ (.const _) (.const _) (.const _) (.var _) (.var _)))
  have tri : ∀ {s t : V}, IsOrd s → IsOrd t → t ∉ s → s ∈ t ∨ s = t := fun hs ht h =>
    (hs.trichotomy ht).imp_right fun h' => h'.resolve_right h
  refine ⟨b, B₄, a, h4.1.2.1, x, h4.1.2.2.1, k, h4.1.2.2.2.1, h4, fun β' _ α' _ ξ' _ m' _ B' _ h5 => ?_⟩
  refine (tri hb h5.1.1 fun h => hb' _ h ⟨_, _, _, _, h5⟩).imp_right ?_
  rintro rfl
  refine ⟨rfl, (tri ha (hb.mem h5.1.2.1) fun h => ha' _ h ⟨_, _, _, h5⟩).imp_right ?_⟩
  rintro rfl
  refine ⟨rfl, (tri hx (hb.mem h5.1.2.2.1) fun h => hx' _ h ⟨_, _, h5⟩).imp_right ?_⟩
  rintro rfl
  exact ⟨rfl, tri hk (isOrd_omega.mem h5.1.2.2.2.1) fun h => hk' _ h ⟨_, h5⟩⟩

/-- **Definability in the levels.** If every set is in `L(X)`, then a set that is ordinal definable
from `q` is ordinal definable from `q` in some level of the hierarchy over `X`. -/
theorem exists_lvDef_of_isOD {z : V} (hX : ∀ z, InL X z) (h : IsOD q z) : ∃ β α ξ m, LvDef X q β α ξ m z := by
  obtain ⟨α, ξ, m, hα, hξ, hm, hz⟩ := h.exists_odc
  obtain ⟨β, hβ, h1, h2, h3⟩ := InL.exists_stage (X := X) odcFormula.{u} ![z, q, α, ξ, m] fun _ => hX _
  have h4 : ∀ {α : V}, IsOrd α → α ∈ Lv X β → α ∈ β := fun hα h => by
    rw [h1] at h
    have := (mem_Vs hβ.1).1 ((mem_sep).1 h).1
    rwa [rk_ord hα] at this
  refine ⟨β, α, ξ, m, hβ.1, h4 hα (h2 2), h4 hξ (h2 3), hm, h2 1, h2 0, fun y hy => ?_⟩
  rw [h3 ![y, q, α, ξ, m] fun i => by
    fin_cases i <;> [exact hy; exact h2 1; exact h2 2; exact h2 3; exact h2 4] ]
  rw [rC_of_forall hX, realize_odcFormula, ← hz]

/-- If every set is in `L(X)`, then a `φ`-witness that is ordinal definable from `q` gives a
canonical witness. -/
theorem exists_canWit_of_isOD (hX : ∀ z, InL X z) (hA : A ⊆ Rl V) (hB : B ⊆ Rl V) (h : IsOD q B)
    (hφ : HCSat ![A, B] φ ![]) : ∃ β B, CanWit φ (Rl V) A X q β B :=
  let ⟨_, _, _, _, h1⟩ := exists_lvDef_of_isOD hX h
  exists_canWit ⟨h1, hB, (witV_iff hA hB).2 hφ⟩

end Basic

/-! ### Absoluteness -/

section Emb

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {φ : (LP 2).BoundedFormula Empty 0}

/-- The relation `CanWit` is absolute between transitive models. -/
theorem canWit_iff (e : EndEmb W U) {R A X q β B : W} :
    CanWit φ (e R) (e A) (e X) (e q) (e β) (e B) ↔ CanWit φ R A X q β B :=
  (d1_canWit φ).endEmb_iff e ![R, A, X, q, β, B]

end Emb

/-! ### Two models with a common initial part -/

section Bounded

/-- The bounded description of `LvDef`: `Q` is the level `L_β(X)` and `o` is `ω`. -/
def LvDefW {V : Type u} [L.Structure V] [IsZF V] (o Q q β α ξ m z : V) : Prop :=
  IsOrd β ∧ α ∈ β ∧ ξ ∈ β ∧ m ∈ o ∧ q ∈ Q ∧ z ∈ Q ∧
    ∀ y, y ∈ Q → (y = z ↔ RIn Q odcFormula.{u} ![y, q, α, ξ, m])

theorem d0_lvDefW : D0 fun (A : ZModel.{u}) (c : Fin 8 → A) =>
    LvDefW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := by
  unfold LvDefW
  refine .and (.isOrd ⟨_, fun _ _ => rfl⟩) (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.ball ⟨_, fun _ _ => rfl⟩ (.iff (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ?_)))))))
  exact (D0.rIn odcFormula.{u} (f := fun _ (c : Fin 9 → _) => c 1)
    (t := ![fun _ c => c 8, fun _ c => c 2, fun _ c => c 4, fun _ c => c 5, fun _ c => c 6]) ⟨_, fun _ _ => rfl⟩
      fun i => by fin_cases i <;> exact ⟨_, fun _ _ => rfl⟩).congr fun A c =>
        iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

/-- The bounded description of `join2 R A B`, for a set `R` of reals that is closed under the
pairing of reals. -/
def JoinW {V : Type u} [L.Structure V] [IsZF V] (o R A B J : V) : Prop :=
  (∀ w, w ∈ J → w ∈ R) ∧ ∀ w, w ∈ R → ∃ a, a ∈ R ∧ ∃ b, b ∈ R ∧ RF.JnV R o w a b ∧ (w ∈ J ↔
    (∃ z, z ∈ o ∧ (∀ x, x ∉ z) ∧ z = app a z ∧ b ∈ A) ∨
      ∃ z, z ∈ o ∧ (∀ x, x ∉ z) ∧ ∃ s, s ∈ o ∧ s = succ z ∧ s = app a z ∧ b ∈ B)

theorem d0_joinW : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) => JoinW (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold JoinW
  repeat' with_reducible first
    | refine D0.jnV ?_ ?_ ?_ ?_ ?_
    | refine D0.isEmpty ?_
    | refine D0.ball ?_ ?_
    | refine D0.bex ?_ ?_
    | refine D0.and ?_ ?_
    | refine D0.iff ?_ ?_
    | refine D0.or ?_ ?_
    | refine D0.isSucc ?_ ?_
    | refine D0.eqApp ?_ ?_ ?_
    | refine D0.mem ?_ ?_
    | (show Vr _; with_unfolding_all exact ⟨_, fun _ _ => rfl⟩)

variable {V : Type u} [L.Structure V] [IsZF V] {R A B J : V}

theorem JoinW.eq (hR : R ⊆ Rl V) (h : JoinW omega R A B J) : J = join2 R A B := by
  refine SetModel.ext fun w => ?_
  rw [join2, mem_sep]
  have key : w ∈ R → (w ∈ J ↔ (app (evn w) ∅ = ∅ ∧ odd w ∈ A) ∨ (app (evn w) ∅ = succ ∅ ∧ odd w ∈ B)) := fun hw => by
    obtain ⟨a, ha, b, hb, ⟨D, hD, h1, h2⟩, h3⟩ := h.2 w hw
    obtain ⟨rfl, rfl⟩ := (RF.jnV_iff (v := Rl V) (fun _ h => h) (hR w hw) (hR a ha) (hR b hb)).1 ⟨D, hR D hD, h1, h2⟩
    have hz : ∀ {z : V}, (∀ x, x ∉ z) ↔ z = ∅ := eq_empty_iff.symm
    simp only [hz] at h3
    rw [h3]
    refine or_congr ⟨?_, fun h => ⟨∅, empty_mem_omega, rfl, h.1.symm, h.2⟩⟩ ⟨?_, fun h =>
      ⟨∅, empty_mem_omega, rfl, _, succ_mem_omega empty_mem_omega, rfl, h.1.symm, h.2⟩⟩
    · rintro ⟨z, -, rfl, h1, h2⟩; exact ⟨h1.symm, h2⟩
    · rintro ⟨z, -, rfl, s, -, rfl, h1, h2⟩; exact ⟨h1.symm, h2⟩
  exact ⟨fun hw => ⟨h.1 w hw, (key (h.1 w hw)).1 hw⟩, fun hw => (key hw.1).2 hw.2⟩

theorem joinW_join2 : JoinW omega (Rl V) A B (join2 (Rl V) A B) := by
  refine ⟨join2_subset, fun w hw => ⟨evn w, evn_mem hw, odd w, odd_mem hw,
    (RF.jnV_iff (fun _ h => h) hw (evn_mem hw) (odd_mem hw)).2 ⟨rfl, rfl⟩, ?_⟩⟩
  have hz : ∀ {z : V}, (∀ x, x ∉ z) ↔ z = ∅ := eq_empty_iff.symm
  simp only [hz]
  rw [join2, mem_sep, and_iff_right hw]
  refine or_congr ⟨fun h => ⟨∅, empty_mem_omega, rfl, h.1.symm, h.2⟩, ?_⟩ ⟨fun h =>
      ⟨∅, empty_mem_omega, rfl, _, succ_mem_omega empty_mem_omega, rfl, h.1.symm, h.2⟩, ?_⟩
  · rintro ⟨z, -, rfl, h1, h2⟩; exact ⟨h1.symm, h2⟩
  · rintro ⟨z, -, rfl, s, -, rfl, h1, h2⟩; exact ⟨h1.symm, h2⟩

end Bounded

section Span

variable {D U E : Type u} [L.Structure D] [L.Structure U] [L.Structure E] [IsZF U] [IsZF E] {e₁ : EndEmb D U}
  {e₂ : EndEmb D E} {φ : (LP 2).BoundedFormula Empty 0} {o R A X q β α ξ m B Q : D}

/-- Two models whose common initial part contains the reals and the subsets of the set of the reals
of `U`, and the level `L_β(X)`, agree on `WitAt` at `β`. -/
theorem witAt_span (ho : e₁ o = omega) (hR : e₁ R = Rl U) (hR' : e₂ R ⊆ Rl E)
    (hD : ∀ u, u ⊆ Rl U → ∃ d, e₁ d = u) (hQ : e₁ Q = Lv (e₁ X) (e₁ β)) (hQ' : e₂ Q = Lv (e₂ X) (e₂ β)) :
    WitAt φ (e₁ R) (e₁ A) (e₁ X) (e₁ q) (e₁ β) (e₁ α) (e₁ ξ) (e₁ m) (e₁ B) ↔
      WitAt φ (e₂ R) (e₂ A) (e₂ X) (e₂ q) (e₂ β) (e₂ α) (e₂ ξ) (e₂ m) (e₂ B) := by
  have ho' : e₂ o = omega := (span_omega (e₁ := e₁) (e₂ := e₂)).1 ho
  refine and_congr ?_ (and_congr (e₁.subset_iff.trans e₂.subset_iff.symm) ?_)
  · have h1 := d0_lvDefW.{u}.span e₁ e₂ ![o, Q, q, β, α, ξ, m, B]
    change LvDefW (e₁ o) (e₁ Q) (e₁ q) (e₁ β) (e₁ α) (e₁ ξ) (e₁ m) (e₁ B) ↔
      LvDefW (e₂ o) (e₂ Q) (e₂ q) (e₂ β) (e₂ α) (e₂ ξ) (e₂ m) (e₂ B) at h1
    rwa [ho, ho', hQ, hQ'] at h1
  · obtain ⟨J, hJ⟩ := hD (join2 (Rl U) (e₁ A) (e₁ B)) join2_subset
    have h1 := d0_joinW.{u}.span e₁ e₂ ![o, R, A, B, J]
    change JoinW (e₁ o) (e₁ R) (e₁ A) (e₁ B) (e₁ J) ↔ JoinW (e₂ o) (e₂ R) (e₂ A) (e₂ B) (e₂ J) at h1
    rw [ho, ho', hR, hJ] at h1
    have h2 := (h1.1 joinW_join2).eq hR'
    have h3 := (D0.realV (exists_real_of_HCSatR.{u} φ).choose (m := 3) (f := fun _ c => c 0) (g := fun _ c => c 1)
      (h := fun _ c => c 2) (t := fun i => i.elim0) ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
        fun i => i.elim0).span e₁ e₂ ![R, o, J]
    have h4 : ∀ {M : Type u} (f : Fin 0 → M), f = ![] := fun f => funext fun i => i.elim0
    unfold WitV
    rw [hR, ← hJ, ← h2, ← hR, ← ho, ← ho']
    rwa [h4 (fun i => _), h4 (fun i => _)] at h3

/-- **Two models with a common initial part.** If the initial part contains the reals and the
subsets of the set of the reals of `U`, and the levels up to `β`, then the canonical witness is the
same in both models. -/
theorem canWit_span (ho : e₁ o = omega) (hR : e₁ R = Rl U) (hR' : e₂ R ⊆ Rl E)
    (hD : ∀ u, u ⊆ Rl U → ∃ d, e₁ d = u)
    (hQ : ∀ β' : D, e₁ β' ∈ succ (e₁ β) → ∃ Q, e₁ Q = Lv (e₁ X) (e₁ β') ∧ e₂ Q = Lv (e₂ X) (e₂ β')) :
    CanWit φ (e₁ R) (e₁ A) (e₁ X) (e₁ q) (e₁ β) (e₁ B) ↔ CanWit φ (e₂ R) (e₂ A) (e₂ X) (e₂ q) (e₂ β) (e₂ B) := by
  have ho' : e₂ o = omega := (span_omega (e₁ := e₁) (e₂ := e₂)).1 ho
  have hlex : ∀ {β α ξ m β' α' ξ' m' : D}, LexLE (e₁ β) (e₁ α) (e₁ ξ) (e₁ m) (e₁ β') (e₁ α') (e₁ ξ') (e₁ m') ↔
      LexLE (e₂ β) (e₂ α) (e₂ ξ) (e₂ m) (e₂ β') (e₂ α') (e₂ ξ') (e₂ m') := fun {_ _ _ _ _ _ _ _} => by
    simp only [LexLE, e₁.mem_iff, e₂.mem_iff, e₁.eq_iff, e₂.eq_iff]
  have hs : ∀ {β' : D}, e₁ β' ∈ succ (e₁ β) ↔ e₂ β' ∈ succ (e₂ β) := fun {_} => by
    rw [mem_succ, mem_succ, e₁.mem_iff, e₂.mem_iff, e₁.eq_iff, e₂.eq_iff]
  have hs₁ : ∀ {b}, b ∈ succ (e₁ β) → ∃ β', b = e₁ β' := fun hb => by
    rcases mem_succ.1 hb with h | rfl
    · obtain ⟨w, -, rfl⟩ := e₁.mem_map.1 h; exact ⟨w, rfl⟩
    · exact ⟨β, rfl⟩
  have hs₂ : ∀ {b}, b ∈ succ (e₂ β) → ∃ β', b = e₂ β' := fun hb => by
    rcases mem_succ.1 hb with h | rfl
    · obtain ⟨w, -, rfl⟩ := e₂.mem_map.1 h; exact ⟨w, rfl⟩
    · exact ⟨β, rfl⟩
  have hw : ∀ {β' α ξ m B : D}, e₁ β' ∈ succ (e₁ β) →
      (WitAt φ (e₁ R) (e₁ A) (e₁ X) (e₁ q) (e₁ β') (e₁ α) (e₁ ξ) (e₁ m) (e₁ B) ↔
        WitAt φ (e₂ R) (e₂ A) (e₂ X) (e₂ q) (e₂ β') (e₂ α) (e₂ ξ) (e₂ m) (e₂ B)) := fun hβ' => by
    obtain ⟨Q, h1, h2⟩ := hQ _ hβ'
    exact witAt_span ho hR hR' hD h1 h2
  have hββ : e₁ β ∈ succ (e₁ β) := mem_succ.2 (.inr rfl)
  unfold CanWit
  constructor
  · rintro ⟨_, hα, _, hξ, _, hm, h1, h2⟩
    obtain ⟨α, k₁, rfl⟩ := e₁.mem_map.1 hα
    obtain ⟨ξ, k₂, rfl⟩ := e₁.mem_map.1 hξ
    rw [← ho] at hm
    obtain ⟨m, k₃, rfl⟩ := e₁.mem_map.1 hm
    refine ⟨_, e₂.mem_iff.2 k₁, _, e₂.mem_iff.2 k₂, _, ho' ▸ e₂.mem_iff.2 k₃, (hw hββ).1 h1, ?_⟩
    intro β' hβ' α' hα' ξ' hξ' m' hm' B' hB' h3
    obtain ⟨β', rfl⟩ := hs₂ hβ'
    obtain ⟨α', k₄, rfl⟩ := e₂.mem_map.1 hα'
    obtain ⟨ξ', k₅, rfl⟩ := e₂.mem_map.1 hξ'
    rw [← ho'] at hm'
    obtain ⟨m', k₆, rfl⟩ := e₂.mem_map.1 hm'
    have hβ' := hs.2 hβ'
    obtain ⟨Q, h4, h5⟩ := hQ _ hβ'
    rw [← h5] at hB'
    obtain ⟨B', k₇, rfl⟩ := e₂.mem_map.1 hB'
    exact hlex.1 (h2 _ hβ' _ (e₁.mem_iff.2 k₄) _ (e₁.mem_iff.2 k₅) _ (ho ▸ e₁.mem_iff.2 k₆) _
      (h4 ▸ e₁.mem_iff.2 k₇) ((hw hβ').2 h3))
  · rintro ⟨_, hα, _, hξ, _, hm, h1, h2⟩
    obtain ⟨α, k₁, rfl⟩ := e₂.mem_map.1 hα
    obtain ⟨ξ, k₂, rfl⟩ := e₂.mem_map.1 hξ
    rw [← ho'] at hm
    obtain ⟨m, k₃, rfl⟩ := e₂.mem_map.1 hm
    refine ⟨_, e₁.mem_iff.2 k₁, _, e₁.mem_iff.2 k₂, _, ho ▸ e₁.mem_iff.2 k₃, (hw hββ).2 h1, ?_⟩
    intro β' hβ' α' hα' ξ' hξ' m' hm' B' hB' h3
    obtain ⟨β', rfl⟩ := hs₁ hβ'
    obtain ⟨α', k₄, rfl⟩ := e₁.mem_map.1 hα'
    obtain ⟨ξ', k₅, rfl⟩ := e₁.mem_map.1 hξ'
    rw [← ho] at hm'
    obtain ⟨m', k₆, rfl⟩ := e₁.mem_map.1 hm'
    obtain ⟨Q, h4, h5⟩ := hQ _ hβ'
    rw [← h4] at hB'
    obtain ⟨B', k₇, rfl⟩ := e₁.mem_map.1 hB'
    exact hlex.2 (h2 _ (hs.1 hβ') _ (e₂.mem_iff.2 k₄) _ (e₂.mem_iff.2 k₅) _ (ho' ▸ e₂.mem_iff.2 k₆) _
      (h5 ▸ e₂.mem_iff.2 k₇) ((hw hβ').1 h3))

end Span

end DerivedModel
