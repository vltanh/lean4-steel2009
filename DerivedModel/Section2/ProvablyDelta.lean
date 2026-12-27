module

public import DerivedModel.Section5.Shoenfield

/-!
# Provably `Δ¹₂` sets are universally Baire

The remark after Definition 2.16 of J. R. Steel, *The derived model theorem* (p. 286): every
provably-in-ZFC `Δ¹₂` set of reals is `κ`-universally Baire for all `κ`.

## Formulas

A `Σ¹₂` formula (`Sigma12`) is given in Kleene's normal form

  `φ(x, a) : ∃ y ∈ ω^ω, ∀ z ∈ ω^ω, ∃ n ∈ ω, ρ(x ↾ n, a ↾ n, y ↾ n, z ↾ n)`,

where `ρ` is a relation on finite sequences that a bounded formula of set theory defines with the
parameter `V_ω`. So `ρ` is an arithmetical relation, and all recursive relations are of this form. The
set of the reals with `φ(x, a)` is `φ.set a`. One syntactic object gives a set of reals in each model of
set theory. The class of the sets does not change if the matrix of the formula is an arbitrary
arithmetical formula, by the normal form theorem, and it is the class of the lightface `Σ¹₂` sets
for formulas `ρ` that do not use `a`.

The hypothesis "`φ` and `ψ` define complementary sets, provably in ZFC" is stated semantically: for
all reals `x` and `a` of every model of ZFC exactly one of `φ(x, a)` and `ψ(x, a)` holds. By the
completeness theorem and the theorem of Löwenheim and Skolem the models with a universe in one fixed
`Type u` are enough. The generic extensions of `V` are among them.

## The proof

The triples of finite sequences at which the matrix of `φ` fails form a set `φ.triples a`. It is the
same set in `V` and in `V[G]`, because the matrix is bounded and `V_ω` is absolute
(`EndEmb.map_triples`), and `φ.set a` is the `Σ¹₂` set that it defines (`Sigma12.set_eq`). So the
Shoenfield trees of `φ` and `ψ` project to `φ.set a` and `ψ.set a` in all extensions `V[G]` by
posets of size less than `κ`. These sets are complementary in `V[G]`, because `V[G]` is a model of
ZFC.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- A `Σ¹₂` formula in normal form: the matrix is a bounded formula `ρ(w, r, b, s, t)`, where `w`
stands for `V_ω` and the other variables for finite sequences of natural numbers. -/
structure Sigma12 where
  /-- The matrix of the formula. -/
  matrix : L.BoundedFormula Empty 5
  bounded : IsDelta0 matrix

namespace Sigma12

variable (φ : Sigma12)

/-- The formula holds at the reals `x` and `a` of the model `M`:
`∃ y ∀ z ∃ n ρ(x ↾ n, a ↾ n, y ↾ n, z ↾ n)`. -/
def Holds {M : Type u} [L.Structure M] [IsZF M] (x a : M) : Prop :=
  ∃ y, y ∈ Rl M ∧ ∀ z, z ∈ Rl M → ∃ n, n ∈ (omega : M) ∧
    φ.matrix.Realize Empty.elim ![Vs omega, rst x n, rst a n, rst y n, rst z n]

/-- The `Σ¹₂(a)` set `{x : φ(x, a)}` of reals. -/
noncomputable def set {M : Type u} [L.Structure M] [IsZF M] (a : M) : M :=
  sep (Rl M) fun x => φ.Holds x a

@[defnu] protected theorem _root_.SetModel.UP.sigma12Holds {n : ℕ}
    {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => φ.Holds (f A c) (g A c) := by
  have h : UP.{u} fun A (c : Fin 5 → A) => φ.matrix.Realize Empty.elim c := ⟨_, fun _ _ => Iff.rfl⟩
  have h1 : ∀ {m : ℕ} {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f₁ → UT f₂ → UT f₃ →
      UT f₄ → UP fun A c =>
        φ.matrix.Realize Empty.elim ![Vs omega, f₁ A c, f₂ A c, f₃ A c, f₄ A c] :=
    fun {m f₁ f₂ f₃ f₄} h₁ h₂ h₃ h₄ =>
      (h.subst (t := ![fun A _ => Vs omega, f₁, f₂, f₃, f₄]) fun i => by
        fin_cases i
        · exact UT.Vs UT.omega
        all_goals assumption).congr fun A c => iff_of_eq (congrArg _ (funext fun i => by
          fin_cases i <;> rfl))
  have h2 := @h1
  unfold Sigma12.Holds
  exact .ex (.and (by prove_up) (.all (.imp (by prove_up) (.ex (.and (by prove_up)
    (h2 (by prove_up) (by prove_up) (by prove_up) (by prove_up)))))))

theorem mem_set {M : Type u} [L.Structure M] [IsZF M] {x a : M} :
    x ∈ φ.set a ↔ x ∈ Rl M ∧ φ.Holds x a := by
  have h : UP.{u} fun A (c : Fin 2 → A) => φ.Holds (c 0) (c 1) :=
    UP.sigma12Holds φ (UT.var 0) (UT.var 1)
  exact mem_sep (h := DP.comp₂ (h.dp ⟨M⟩) (by prove_def) (by prove_def))

/-- The triples `(r, (s, t))` of finite sequences at which the matrix fails. -/
noncomputable def triples {M : Type u} [L.Structure M] [IsZF M] (a : M) : M :=
  sep (prod (FinSeq omega) (prod (FinSeq omega) (FinSeq omega))) fun p =>
    ¬ φ.matrix.Realize Empty.elim
      ![Vs omega, pfst p, rst a (dom (pfst p)), pfst (psnd p), psnd (psnd p)]

theorem dp_triples {M : Type u} [L.Structure M] [IsZF M] (a : M) : DP fun c : Fin 1 → M =>
    ¬ φ.matrix.Realize Empty.elim ![Vs omega, pfst (c 0), rst a (dom (pfst (c 0))),
      pfst (psnd (c 0)), psnd (psnd (c 0))] := by
  have h0 : DT fun _ : Fin 1 → M => (Vs omega : M) := by prove_def
  have h1 : DT fun c : Fin 1 → M => pfst (c 0) := by prove_def
  have h2 : DT fun c : Fin 1 → M => rst a (dom (pfst (c 0))) := by prove_def
  have h3 : DT fun c : Fin 1 → M => pfst (psnd (c 0)) := by prove_def
  have h4 : DT fun c : Fin 1 → M => psnd (psnd (c 0)) := by prove_def
  exact DP.not (((DP.of_formula φ.matrix).subst (t := ![fun _ => Vs omega, fun c => pfst (c 0),
    fun c => rst a (dom (pfst (c 0))), fun c => pfst (psnd (c 0)), fun c => psnd (psnd (c 0))])
      fun i => by fin_cases i <;> assumption).congr fun c => iff_of_eq (congrArg _ (funext fun i => by
      fin_cases i <;> rfl)))

theorem mem_triples {M : Type u} [L.Structure M] [IsZF M] {a r s t : M} :
    opair r (opair s t) ∈ φ.triples a ↔ (r ∈ FinSeq (omega : M) ∧ s ∈ FinSeq (omega : M) ∧
      t ∈ FinSeq (omega : M)) ∧
        ¬ φ.matrix.Realize Empty.elim ![Vs omega, r, rst a (dom r), s, t] := by
  rw [triples, mem_sep (h := φ.dp_triples a), opair_mem_prod, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]

/-- The set `φ.set a` is the `Σ¹₂` set that is given by the triples. -/
theorem set_eq {M : Type u} [L.Structure M] [IsZF M] (a : M) :
    φ.set a = sig12 omega (φ.triples a) := SetModel.ext fun x => by
  rw [mem_set, mem_sig12]
  refine and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy =>
    forall_congr' fun z => ⟨fun h hz => ?_, fun h hz => ?_⟩
  all_goals
    have hr : ∀ {w n : M}, w ∈ Rl M → n ∈ (omega : M) → rst w n ∈ FinSeq omega := fun hw hn =>
      mem_FinSeq.2 ⟨_, hn, (mem_Rl.1 hw).rst (mem_omega_subset hn)⟩
    have hd : ∀ {n : M}, n ∈ (omega : M) → dom (rst x n) = n := fun hn =>
      ((mem_Rl.1 hx).rst (mem_omega_subset hn)).dom_eq
  · obtain ⟨n, hn, h1⟩ := h (mem_Rl.2 hz)
    refine ⟨n, hn, fun h2 => (φ.mem_triples.1 h2).2 ?_⟩
    rw [hd hn]; exact h1
  · obtain ⟨n, hn, h1⟩ := h (mem_Rl.1 hz)
    refine ⟨n, hn, by_contra fun h2 => h1 (φ.mem_triples.2 ⟨⟨hr hx hn, hr hy hn, hr hz hn⟩, ?_⟩)⟩
    rw [hd hn]; exact h2

/-- The set of the triples is the same in all outer models. -/
theorem _root_.SetModel.EndEmb.map_triples {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) (a : W) : e (φ.triples a) = φ.triples (e a) := by
  unfold triples
  rw [e.map_sep (P' := fun p => ¬ φ.matrix.Realize Empty.elim
    ![Vs omega, pfst p, rst (e a) (dom (pfst p)), pfst (psnd p), psnd (psnd p)]) (fun w _ => ?_)
      (φ.dp_triples a) (φ.dp_triples (e a))]
  · simp only [e.map_prod, e.map_FinSeq, e.map_omega]
  · refine not_congr (Iff.trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
      (e.realize_delta0 φ.bounded _))
    fin_cases i
    · exact e.map_Vs_omega.symm
    · exact (e.map_pfst w).symm
    · change rst (e a) (dom (pfst (e w))) = e (rst a (dom (pfst w)))
      rw [e.map_rst, e.map_dom, e.map_pfst]
    · change pfst (psnd (e w)) = e (pfst (psnd w))
      rw [e.map_pfst, e.map_psnd]
    · change psnd (psnd (e w)) = e (psnd (psnd w))
      rw [e.map_psnd, e.map_psnd]

end Sigma12

/-- The formulas `φ` and `ψ` define complementary sets of reals, provably in ZFC: in every model of
ZFC, for each real `a`, a real satisfies exactly one of `φ(x, a)` and `ψ(x, a)`. -/
def ProvablyCompl (φ ψ : Sigma12) : Prop :=
  ∀ (M : Type u) [L.Structure M] [IsZFC M] (x a : M), x ∈ Rl M → a ∈ Rl M →
    (φ.Holds x a ↔ ¬ ψ.Holds x a)

/-- Every provably-in-ZFC `Δ¹₂` set of reals is `κ`-universally Baire for all `κ`: if the `Σ¹₂`
formulas `φ` and `ψ` define complementary sets, provably in ZFC, then `{x : φ(x, a)}` is
`κ`-universally Baire for every real `a` and every cardinal `κ`. (`text:provably-delta12`) -/
theorem provablyDelta12_isUBk {φ ψ : Sigma12} (h : ProvablyCompl.{u} φ ψ) {V : Type u}
    [L.Structure V] [IsZFC V] {a κ : V} (ha : a ∈ Rl V) (hκ : IsCard κ) :
    IsUBk κ omega (φ.set a) := by
  -- an uncountable cardinal that is at least `κ`
  obtain ⟨μ, hμ, hω, hκμ⟩ : ∃ μ, IsCard μ ∧ omega ∈ μ ∧ κ ⊆ μ := by
    rcases isOrd_omega.mem_or_subset hκ.1 with h1 | h1
    · exact ⟨κ, hκ, h1, Subset.refl κ⟩
    · obtain ⟨μ, hμ⟩ := exists_omega1 (V := V)
      have h2 : omega ∈ μ := (hμ.2 _).2 ⟨isOrd_omega, LeC.refl _⟩
      exact ⟨μ, hμ.isCard, h2, fun x hx => hμ.1.trans (h1 x hx) h2⟩
  obtain ⟨T, hT, hTV, hTG⟩ := exists_shoenfieldTree hμ hω (LeC.refl omega) (φ.triples a)
  obtain ⟨U, hU, -, hUG⟩ := exists_shoenfieldTree hμ hω (LeC.refl omega) (ψ.triples a)
  refine ⟨_, T, ⟨_, U, hT, hU, fun ℙ hP G => ?_⟩, by rw [hTV, φ.set_eq]⟩
  have hP' : SizeLt ℙ.P μ := let ⟨α, hα, h1⟩ := hP; ⟨α, hκμ α hα, h1⟩
  have ha' : G.chkEmb a ∈ Rl G.Ext := G.chkEmb.mem_Rl_iff.2 ha
  rw [G.chkEmb.map_omega, hTG ℙ hP' G, hUG ℙ hP' G, G.chkEmb.map_omega, G.chkEmb.map_triples,
    G.chkEmb.map_triples, ← φ.set_eq, ← ψ.set_eq]
  refine SetModel.ext fun x => ?_
  rw [mem_sdiff, φ.mem_set, ψ.mem_set]
  exact ⟨fun h1 => ⟨h1.1, fun h2 => (h G.Ext x _ h1.1 ha').1 h1.2 h2.2⟩,
    fun h1 => ⟨h1.1, (h G.Ext x _ h1.1 ha').2 fun h2 => h1.2 ⟨h1.1, h2⟩⟩⟩

end DerivedModel
