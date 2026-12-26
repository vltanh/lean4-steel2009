module

public import DerivedModel.Section8.Theorem8_5Codes

/-!
# The game for the homogeneity measures

The game of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is homogeneous*, Theorem 1.1, for
the direction from right to left of Theorem 8.5 of J. R. Steel, *The derived model theorem*.

Let `A` be a set of reals with a semiscale `φ` whose later norms refine the earlier ones, and let `S` be a
tree on `ω × κ` that projects to the complement of `A`.

* `stA A`: the set `A*` of the codes of the Lipschitz functions into `A`.
* `Gle φ m σ τ`: the second player wins the game `G(u, σ, τ)`, where `m` is the code of `u`. The first player
  chooses an extension `x` of `u`, the second player an extension `y`, and the second player wins if
  `φ_m(σ*(x)) ≤ φ_m(τ*(y))`.
* `Wtn S κ σ P`: the sequence `P` of pairs is a witness that `σ ∉ A*`. `Lle κ P Q`: the lexicographic order of
  witnesses. `Tle κ N P Q`: this order up to the exit of `P` from the domain of a finite code of length `N`.
  `exists_leftmost_wtn`: the leftmost witness.
* `GmHyp A φ Θ l S κ`: the hypotheses. `Θ` is the sequence of the norms on `A*` that the relations `Gle φ m`
  give, with values below the ordinal `l`.
* `Win A Θ S κ N X σ τ`: the second player wins the run with the codes `σ` of the first player and `τ` of the
  second player in the game `G_ρ(X)`, for a finite code `ρ` of length `N`. `SrcWin`: the same condition as it is
  printed in the source.
* `gmM A Θ l S κ ρ`: the set `μ_ρ` of the sets `X` for which the second player has a winning strategy, and
  `gmS A Θ l S κ`, the system `ρ ↦ μ_ρ`.
* `thT A Θ l`: the tree of the norms `Θ` on `A*`.

Departures from the source, in form only:

* The game `G(u, σ, τ)` on p. 3 of the preprint has the norm `φ_{dom(u)}`, and `Gle φ m` has the norm `φ_m` for the
  code `m` of `u`. The later norms refine the earlier ones, and the proof uses only that the norm at an extension
  of `u` refines the norm at `u`.
* Condition (2) of the payoff on p. 4 compares the leftmost witnesses for `σ ∉ A*` and `τ ∉ A*`. Here the
  condition is that for each witness for `τ` there is a witness for `σ` that is not larger up to the exit. The
  two forms are equivalent (`win_iff_src` in `Theorem8_5Witness`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A φ Θ l S κ N N' X Y P P' Q R x y f h i j k m p q r ρ σ τ : V}

/-! ### Codes of functions into a set -/

/-- The set `A*` of the codes of the Lipschitz functions into `A`. -/
noncomputable def stA (A : V) : V := sep (Rl V) fun σ => ∀ x, x ∈ Rl V → lpa σ x ∈ A

@[defn] protected theorem DT.stA {f : (Fin n → V) → V} (hf : DT f) : DT fun c => stA (f c) := by
  unfold DerivedModel.stA; prove_def

theorem mem_stA : σ ∈ stA A ↔ σ ∈ Rl V ∧ ∀ x, x ∈ Rl V → lpa σ x ∈ A := mem_sep

/-- The second player wins the game `G(u, σ, τ)` at the finite sequence `u` with the code `m`. The strategy
is a Lipschitz function that sends the extensions of `u` to extensions of `u`. -/
def Gle (φ m σ τ : V) : Prop := ∃ f, IsLip f ∧ ∀ x k, x ∈ Rl V → k ∈ (omega : V) → encn x k = m →
  encn (app f x) k = m ∧ app (app φ m) (lpa σ x) ⊆ app (app φ m) (lpa τ (app f x))

@[defn] protected theorem DP.gle {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DP fun c => Gle (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.Gle; prove_def

/-! ### Witnesses -/

/-- The sequence `P = ⟨(x_i, f_i)⟩` is a witness that `σ` is not in `A*`: the pair of `σ*(x)` and `f` is a
branch of the tree `S`. -/
def Wtn (S κ σ P : V) : Prop := IsFunc P omega (prod omega κ) ∧
  ∀ n, n ∈ (omega : V) → opair (rst (lpa σ (fsq P)) n) (rst (snq P) n) ∈ S

@[defn] protected theorem DP.wtn {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DP fun c => Wtn (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.Wtn; prove_def

/-- The lexicographic order of `ω × κ`. -/
def Ple (κ p q : V) : Prop := p = q ∨ opair p q ∈ lexR (memR omega) omega (memR κ) κ

@[defn] protected theorem DP.ple {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => Ple (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.Ple; prove_def

/-- The lexicographic order of sequences of pairs. -/
def Lle (κ P Q : V) : Prop :=
  ∀ i, i ∈ (omega : V) → rst P i = rst Q i → Ple κ (app P i) (app Q i)

@[defn] protected theorem DP.lle {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => Lle (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.Lle; prove_def

/-- The lexicographic order up to the digit at which the first component of `P` leaves the domain of a finite
code of length `N`. -/
def Tle (κ N P Q : V) : Prop :=
  ∀ i, i ∈ (omega : V) → InDm N (encn (fsq P) i) → rst P i = rst Q i → Ple κ (app P i) (app Q i)

@[defn] protected theorem DP.tle {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DP fun c => Tle (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.Tle; prove_def

/-! ### The game -/

/-- The sequence `⟨Θ_m(σ) : m < N⟩`. -/
noncomputable def thS (Θ N σ : V) : V := lam N fun m => app (app Θ m) σ

@[defn] protected theorem DT.thS {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => thS (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.thS; prove_def

/-- The second player wins the run `(σ, τ)` of the game `G_ρ(X)`, for a finite code `ρ` of length `N`. For each
witness that `τ ∉ A*` there is a witness that `σ ∉ A*` that is not larger up to the exit from the domain. If
`σ ∈ A*`, the norms at the elements of the domain do not drop, and the sequence of the norms of `τ` is in `X`. This is
the condition `SrcWin` of the source (`win_iff_src`). -/
def Win (A Θ S κ N X σ τ : V) : Prop :=
  (∀ P, Wtn S κ τ P → ∃ Q, Wtn S κ σ Q ∧ Tle κ N Q P) ∧
    (σ ∈ stA A → (∀ m, m ∈ (omega : V) → InDm N m → app (app Θ m) σ ⊆ app (app Θ m) τ) ∧ thS Θ N τ ∈ X)

@[defn] protected theorem DP.win {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DP fun c => Win (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  unfold DerivedModel.Win; prove_def

/-- The sequence `P` is the leftmost witness that `σ` is not in `A*`. -/
def IsLmWtn (S κ σ P : V) : Prop := Wtn S κ σ P ∧ ∀ Q, Wtn S κ σ Q → Lle κ P Q

/-- The lexicographic order of the finite sequences `P ↾ (e + 1)` and `Q ↾ (e' + 1)`: they are equal, or the first is
smaller at the first place at which they differ. -/
def ExLex (κ P e Q e' : V) : Prop := (e = e' ∧ rst P (succ e) = rst Q (succ e')) ∨
  ∃ i, i ∈ succ e ∧ i ∈ succ e' ∧ rst P i = rst Q i ∧
    opair (app P i) (app Q i) ∈ lexR (memR omega) omega (memR κ) κ

/-- The winning condition of the second player in the game `G_ρ(X)` as on p. 4 of the preprint. (1) Only the code
`σ` is outside of `A*`. (2) Both codes are outside of `A*`, and the leftmost witness for `σ` is not larger than the
one for `τ`, both cut after the digit at which they leave the domain. (3) Both codes are in `A*`, the norms do not
drop, and the norms of `τ` are in `X`. -/
def SrcWin (A Θ S κ N X σ τ : V) : Prop :=
  (σ ∉ stA A ∧ τ ∈ stA A) ∨
  (σ ∉ stA A ∧ τ ∉ stA A ∧ ∃ P Q e e', IsLmWtn S κ σ P ∧ IsLmWtn S κ τ Q ∧ IsEx N (fsq P) e ∧
    IsEx N (fsq Q) e' ∧ ExLex κ P e Q e') ∨
  (σ ∈ stA A ∧ τ ∈ stA A ∧ (∀ m, m ∈ (omega : V) → InDm N m → app (app Θ m) σ ⊆ app (app Θ m) τ) ∧
    thS Θ N τ ∈ X)

/-- The Lipschitz function `f` is a winning strategy of the second player in the game `G_ρ(X)`. The players
choose codes that extend `ρ`. -/
def Str (A Θ S κ ρ X f : V) : Prop := IsLip f ∧ ∀ σ, σ ∈ Rl V → rst σ (dom ρ) = ρ →
  rst (app f σ) (dom ρ) = ρ ∧ Win A Θ S κ (dom ρ) X σ (app f σ)

@[defn] protected theorem DP.str {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => Str (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by
  unfold DerivedModel.Str; prove_def

/-- The homogeneity measure `μ_ρ`: the sets `X` for which the second player wins `G_ρ(X)`. -/
noncomputable def gmM (A Θ l S κ ρ : V) : V :=
  sep (power (FinSeq l)) fun X => ∃ f, Str A Θ S κ ρ X f

@[defn] protected theorem DT.gmM {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => gmM (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold DerivedModel.gmM; prove_def

theorem mem_gmM : X ∈ gmM A Θ l S κ ρ ↔ X ⊆ FinSeq l ∧ ∃ f, Str A Θ S κ ρ X f := by
  rw [gmM, mem_sep, mem_power]

/-- The system `ρ ↦ μ_ρ`. -/
noncomputable def gmS (A Θ l S κ : V) : V := lam (FinSeq omega) (gmM A Θ l S κ)

@[defn] protected theorem DT.gmS {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => gmS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.gmS; prove_def

theorem app_gmS (hρ : ρ ∈ FinSeq (omega : V)) : app (gmS A Θ l S κ) ρ = gmM A Θ l S κ ρ := app_lam hρ

/-- The tree of the norms `Θ` on `A*`. -/
noncomputable def thT (A Θ l : V) : V := sep (prod (FinSeq omega) (FinSeq l)) fun z =>
  ∃ σ n, σ ∈ stA A ∧ n ∈ (omega : V) ∧ z = opair (rst σ n) (thS Θ n σ)

@[defn] protected theorem DT.thT {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => thT (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.thT; prove_def

/-- **The hypotheses of the construction.** The semiscale `φ` on `A` refines itself, `S` projects to the
complement of `A`, every finite code has an extension in `A*`, and `Θ` is a semiscale on `A*` that consists
of norms for the relations `Gle φ m`, with values below `l`. -/
structure GmHyp (A φ Θ l S κ : V) : Prop where
  ad : AD V
  dc : DCon (Rl V)
  semi : IsSemiscale φ A
  mono : ∀ m k u v, m ∈ (omega : V) → k ∈ (omega : V) → m ⊆ k → u ∈ A → v ∈ A →
    app (app φ k) u ⊆ app (app φ k) v → app (app φ m) u ⊆ app (app φ m) v
  ordS : IsOrd κ
  tree : IsTreeOn S κ
  compl : Rl V \ A = proj S κ
  ext : ∀ z k, z ∈ Rl V → k ∈ (omega : V) → ∃ σ, σ ∈ stA A ∧ rst σ k = rst z k
  ord : IsOrd l
  norm : IsSemiscale Θ (stA A)
  mem : ∀ m σ, m ∈ (omega : V) → σ ∈ stA A → app (app Θ m) σ ∈ l
  le_iff : ∀ m σ τ, m ∈ (omega : V) → σ ∈ stA A → τ ∈ stA A →
    (app (app Θ m) σ ⊆ app (app Θ m) τ ↔ Gle φ m σ τ)

end DerivedModel
