module

public import SetModel

/-!
# Homogeneity systems and trees

The definitions of Section 2 of J. R. Steel, *The derived model theorem*, inside a model `V` of ZF.
`Y^ω` is `funcs omega Y`, `Y^{<ω}` is `FinSeq Y`, and `x ↾ n` is `rst x n`. The pairs `(s, t)` of a
tree on `Y × Z` are pairs of two finite sequences of the same length.

* `IsMeasOn κ I μ`: `μ` is a `κ`-additive measure on the set `I`, that is, a `κ`-complete
  ultrafilter. `meas κ Z` is the set of the `κ`-additive measures on `Z^{<ω}`.
* `IsDim Z μ n`: the measure `μ` on `Z^{<ω}` has dimension `n`. `Projects Z μ ν`: the measure `μ`
  projects to `ν`.
* `IsMeasTower Z k μ`: `μ` is a tower of measures on `Z` of length `k`. `CtblComplete μ`: the sequence
  `⟨μ_n⟩` is countably complete.
* `IsHomog κ Y Z μ` (Definition 2.2): `μ` is a `κ`-complete homogeneity system over `Y` with support
  `Z`. `homS Y μ` (Definition 2.3) is the set `S_μ`. `HomK κ Y` (Definition 2.4) is the set of the
  `κ`-homogeneous subsets of `Y^ω`, `HomLt l Y` is `Hom^Y_{<λ}`, and `IsHomInf Y A` says that `A`
  belongs to `Hom^Y_∞`.
* `IsTr Y Z T`, `sect Z T s`, `sectB Z T x`, `projM T Y Z`: the trees on `Y × Z`, the sections `T_s` and
  `T_x`, and the projection `p[T]`.
* `IsWHomog κ Y Z μ` (Definition 2.8), `whomS Y Z μ` (Definition 2.9), `IsWHVia κ Y Z T μ`
  (Definition 2.11), `IsWHTree κ Y Z T`: weak homogeneity.
* `AbsCompl κ X Y Z T U` (Definition 2.15), `IsUBk κ X A` (Definition 2.16): `κ`-absolute
  complements and `κ`-universally Baire sets.
* `uord I μ β f` is the ordinal `[f]_μ`, `PiMap Z ν μ α α'` says that `π_{ν,μ}(α) = α'`, and `msTree` and
  `wmsTree` (Definitions 2.17 and 2.18) are the Martin-Solovay trees of a homogeneity system and of a
  weak homogeneity system. `ustar I μ` is the measure `μ*` of a generic extension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-! ### Measures on finite sequences -/

/-- `μ` is a `κ`-additive measure on `I`: an ultrafilter on `I` that contains the intersection of
every family of fewer than `κ` of its members. -/
structure IsMeasOn (κ I μ : V) : Prop where
  ult : IsUltOn I μ
  add : ∀ F, F ⊆ μ → SizeLt F κ → sep I (fun u => ∀ A, A ∈ F → u ∈ A) ∈ μ

/-- `μ` is a countably additive measure on `I`. -/
structure IsMeasOn₁ (I μ : V) : Prop where
  ult : IsUltOn I μ
  add : ∀ F, F ⊆ μ → F ≼ᶜ omega → sep I (fun u => ∀ A, A ∈ F → u ∈ A) ∈ μ

/-- The set `meas_κ(Z)` of the `κ`-additive measures on `Z^{<ω}`. -/
noncomputable def meas (κ Z : V) : V := sep (power (power (FinSeq Z))) (IsMeasOn κ (FinSeq Z))

/-- `Z^n`, as the set of the elements of `Z^{<ω}` with domain `n`. -/
noncomputable def pw (Z n : V) : V := sep (FinSeq Z) fun u => dom u = n

/-- The measure `μ` on `Z^{<ω}` has dimension `n`: `μ(Z^n) = 1`. -/
def IsDim (Z μ n : V) : Prop := n ∈ (omega : V) ∧ pw Z n ∈ μ

/-- The measure `μ` projects to `ν`: for some `m ≤ n`, `μ` has dimension `n`, `ν` has dimension `m`,
and `ν(A) = μ({u : u ↾ m ∈ A})` for all `A ⊆ Z^m`. -/
def Projects (Z μ ν : V) : Prop := ∃ m n, m ⊆ n ∧ IsDim Z μ n ∧ IsDim Z ν m ∧
  ∀ A, A ⊆ pw Z m → (A ∈ ν ↔ sep (pw Z n) (fun u => rst u m ∈ A) ∈ μ)

/-- `⟨μ_n : n < k⟩` is a tower of measures on `Z`, for `k ≤ ω`: `μ_n` is a countably additive measure
on `Z^{<ω}` of dimension `n`, and it projects to `μ_m` for `m ≤ n`. -/
def IsMeasTower (Z k μ : V) : Prop := k ⊆ omega ∧ ∀ n, n ∈ k →
  IsMeasOn₁ (FinSeq Z) (app μ n) ∧ IsDim Z (app μ n) n ∧
    ∀ m, m ⊆ n → m ∈ (omega : V) → Projects Z (app μ n) (app μ m)

/-- The sequence `⟨μ_n : n < ω⟩` is countably complete: whenever `μ_n(A_n) = 1` for all `n`, there is
a function `f` on `ω` with `f ↾ n ∈ A_n` for all `n`. -/
def CtblComplete (μ : V) : Prop := ∀ A, (∀ n, n ∈ (omega : V) → app A n ∈ app μ n) →
  ∃ f, IsFn f omega ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app A n

/-! ### Homogeneity systems -/

/-- The set `meas(Z)` of the countably additive measures on `Z^{<ω}`. -/
noncomputable def meas₁ (Z : V) : V := sep (power (power (FinSeq Z))) (IsMeasOn₁ (FinSeq Z))

/-- **Definition 2.2** (`def:2.2`). `μ` is a `κ`-complete homogeneity system over `Y` with support
`Z`: a function from `Y^{<ω}` to `meas(Z)` with values in `meas_κ(Z)`, such that `μ_t` has dimension
`dom t` and `μ_t` projects to `μ_s` if `s ⊆ t`. -/
structure IsHomog (κ Y Z μ : V) : Prop where
  func : IsFunc μ (FinSeq Y) (meas₁ Z)
  compl : ∀ s, s ∈ FinSeq Y → app μ s ∈ meas κ Z
  dim : ∀ t, t ∈ FinSeq Y → IsDim Z (app μ t) (dom t)
  proj : ∀ s t, s ∈ FinSeq Y → t ∈ FinSeq Y → s ⊆ t → Projects Z (app μ t) (app μ s)

/-- The tower `μ_x = ⟨μ_{x ↾ n} : n < ω⟩` for `x ∈ Y^ω`. -/
noncomputable def twr (μ x : V) : V := lam omega fun n => app μ (rst x n)

/-- **Definition 2.3** (`def:2.3`). The set `S_μ` of the `x ∈ Y^ω` for which the tower `μ_x` is
countably complete. -/
noncomputable def homS (Y μ : V) : V := sep (funcs omega Y) fun x => CtblComplete (twr μ x)

/-- **Definition 2.4** (`def:2.4`). The set `A ⊆ Y^ω` is `κ`-homogeneous: `A = S_μ` for a
`κ`-complete homogeneity system `μ` over `Y`. -/
def IsHomK (κ Y A : V) : Prop := ∃ Z μ, IsHomog κ Y Z μ ∧ A = homS Y μ

/-- The set `Hom^Y_κ` of the `κ`-homogeneous subsets of `Y^ω`. -/
noncomputable def HomK (κ Y : V) : V := sep (power (funcs omega Y)) (IsHomK κ Y)

/-- The set `Hom^Y_{<λ}`, the intersection of the `Hom^Y_κ` for the ordinals `κ < λ`. For a
limit cardinal `λ` the cardinals `κ < λ` give the same set. -/
noncomputable def HomLt (l Y : V) : V :=
  sep (power (funcs omega Y)) fun A => ∀ κ, κ ∈ l → IsHomK κ Y A

/-- The set `A` belongs to `Hom^Y_∞`: it is `κ`-homogeneous for every ordinal `κ`. -/
def IsHomInf (Y A : V) : Prop := ∀ κ, IsOrd κ → IsHomK κ Y A

/-! ### Trees -/

/-- `T` is a tree on `Y × Z`: a set of pairs `(s, t)` of finite sequences of the same length, of
elements of `Y` and of `Z`, that contains `(s ↾ k, t ↾ k)` with `(s, t)`. -/
def IsTr (Y Z T : V) : Prop :=
  (∀ z, z ∈ T → ∃ n, n ∈ (omega : V) ∧ ∃ s t, IsFunc s n Y ∧ IsFunc t n Z ∧ z = opair s t) ∧
    ∀ s t k, opair s t ∈ T → k ∈ (omega : V) → opair (rst s k) (rst t k) ∈ T

/-- The section `T_s = {t : (s, t) ∈ T}` of a tree on `Y × Z` at `s ∈ Y^{<ω}`. -/
noncomputable def sect (Z T s : V) : V := sep (FinSeq Z) fun t => opair s t ∈ T

/-- The tree `T_x`, the union of the sections `T_{x ↾ n}`, for `x ∈ Y^ω`. -/
noncomputable def sectB (Z T x : V) : V := bigU omega fun n => sect Z T (rst x n)

/-- `μ` is a `κ`-complete homogeneity system for the tree `T` on `Y × Z`, in which case `T` is a
`κ`-homogeneous tree: `p[T] = S_μ`, and `μ_s(T_s) = 1` for all `s`. -/
structure IsHomogFor (κ Y Z T μ : V) : Prop where
  tree : IsTr Y Z T
  sys : IsHomog κ Y Z μ
  proj_eq : projM T Y Z = homS Y μ
  large : ∀ s, s ∈ FinSeq Y → sect Z T s ∈ app μ s

/-- `T` is a `κ`-homogeneous tree on `Y × Z`. -/
def IsHomTree (κ Y Z T : V) : Prop := ∃ μ, IsHomogFor κ Y Z T μ

/-! ### Weak homogeneity -/

/-- **Definition 2.8** (`def:2.8`). `μ` is a `κ`-complete weak homogeneity system over `Y` with
support `Z`: an injective function from `Y^{<ω}` to `meas(Z)`, with values in `meas_κ(Z)`, such that
the dimension of `μ_s` is at most `dom s`, and each measure to which `μ_s` projects is `μ_{s ↾ i}`
for some `i`. -/
structure IsWHomog (κ Y Z μ : V) : Prop where
  inj : IsInj μ (FinSeq Y) (meas₁ Z)
  compl : ∀ s, s ∈ FinSeq Y → app μ s ∈ meas κ Z
  dim : ∀ s, s ∈ FinSeq Y → ∃ n, n ⊆ dom s ∧ IsDim Z (app μ s) n
  proj : ∀ s ν, s ∈ FinSeq Y → ν ∈ meas₁ Z → Projects Z (app μ s) ν →
    ∃ i, i ∈ (omega : V) ∧ app μ (rst s i) = ν

/-- The sequence `⟨μ_{x ↾ i_k} : k < ω⟩` for a sequence `i` of natural numbers. -/
noncomputable def subTwr (μ x i : V) : V := lam omega fun k => app μ (rst x (app i k))

/-- **Definition 2.9** (`def:2.9`). The set `W_μ` of the `x ∈ Y^ω` for which `⟨μ_{x ↾ i_k} : k < ω⟩`
is a countably complete tower for some sequence `⟨i_k⟩` of natural numbers. -/
noncomputable def whomS (Y Z μ : V) : V := sep (funcs omega Y) fun x =>
  ∃ i, i ∈ Rl V ∧ IsMeasTower Z omega (subTwr μ x i) ∧ CtblComplete (subTwr μ x i)

/-- The set `A ⊆ Y^ω` is `κ`-weakly homogeneous: `A = W_μ` for a `κ`-complete weak homogeneity
system `μ` over `Y`. -/
def IsWHomK (κ Y A : V) : Prop := ∃ Z μ, IsWHomog κ Y Z μ ∧ A = whomS Y Z μ

/-- **Definition 2.11** (`def:2.11`). The tree `T` on `Y × Z` is `κ`-weakly homogeneous via `μ`: `μ`
is a `κ`-complete weak homogeneity system over `Y` with `p[T] = W_μ`, and for every `s ∈ Y^{<ω}`
there is `k` with `μ_s(T_{s ↾ k}) = 1`. -/
structure IsWHVia (κ Y Z T μ : V) : Prop where
  tree : IsTr Y Z T
  sys : IsWHomog κ Y Z μ
  proj_eq : projM T Y Z = whomS Y Z μ
  large : ∀ s, s ∈ FinSeq Y → ∃ k, k ∈ (omega : V) ∧ sect Z T (rst s k) ∈ app μ s

/-- The tree `T` on `Y × Z` is `κ`-weakly homogeneous: there is a function `μ` from `Y^{<ω}` to the
`κ`-additive measures such that `x ∈ p[T]` if and only if for some sequence `⟨i_k⟩` the measures
`μ_{x ↾ i_k}` form a countably complete tower with `μ_{x ↾ i_k}(T_{x ↾ k}) = 1` for all `k`.

For `Y = ω` this is the condition of Proposition 2.13 (`isWHTree_omega_iff`). It follows from
Definition 2.11 (`IsWHVia.isWHTree`). The converse fails, because a tree with small sections has
too few measures for an injective system. -/
def IsWHTree (κ Y Z T : V) : Prop := IsTr Y Z T ∧ ∃ μ, IsFunc μ (FinSeq Y) (meas₁ Z) ∧
  (∀ s, s ∈ FinSeq Y → app μ s ∈ meas κ Z) ∧ ∀ x, IsFunc x omega Y → (x ∈ projM T Y Z ↔
    ∃ i, i ∈ Rl V ∧ IsMeasTower Z omega (subTwr μ x i) ∧ CtblComplete (subTwr μ x i) ∧
      ∀ k, k ∈ (omega : V) → sect Z T (rst x k) ∈ app μ (rst x (app i k)))

/-! ### Absolute complements -/

/-- **Definitions 2.14 and 2.15** (`def:2.15`). The trees `T` on `X × Y` and `U` on `X × Z` are
`κ`-absolute complements: `p[T] = X^ω \ p[U]` holds in `V[G]` whenever `G` is `V`-generic for a poset
of size less than `κ`. -/
structure AbsCompl (κ X Y Z T U : V) : Prop where
  left : IsTr X Y T
  right : IsTr X Z U
  generic : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ → ∀ G : Generic ℙ,
    projM (G.chkEmb T) (G.chkEmb X) (G.chkEmb Y) =
      funcs omega (G.chkEmb X) \ projM (G.chkEmb U) (G.chkEmb X) (G.chkEmb Z)

/-- The tree `T` on `X × Y` is `κ`-absolutely complemented. -/
def IsAbsCompl (κ X Y T : V) : Prop := ∃ Z U, AbsCompl κ X Y Z T U

/-- **Definition 2.16** (`def:2.16`). The set `A ⊆ X^ω` is `κ`-universally Baire: `A = p[T]` for a
`κ`-absolutely complemented tree `T`. -/
def IsUBk (κ X A : V) : Prop := ∃ Y T, IsAbsCompl κ X Y T ∧ A = projM T X Y

/-- The set `UB_κ` of the `κ`-universally Baire sets of reals. -/
noncomputable def UBk (κ : V) : V := sep (power (Rl V)) (IsUBk κ omega)

/-! ### Ordinals of an ultrapower, and the Martin-Solovay trees -/

/-- The relation `f(i) ∈ g(i)` for `μ`-almost all `i ∈ I`, on the functions from `I` to `β`. -/
noncomputable def ltU (I μ β : V) : V := sep (prod (funcs I β) (funcs I β)) fun p =>
  sep I (fun i => app (pfst p) i ∈ app (psnd p) i) ∈ μ

/-- The ordinal `[f]_μ` that the function `f` from `I` to the ordinal `β` represents in the
transitive collapse of `Ult(V, μ)`: the rank of `f` in the relation `ltU I μ β`. -/
noncomputable def uord (I μ β f : V) : V := app (wrk (ltU I μ β) (funcs I β)) f

/-- `α' = π_{ν,μ}(α)` for ordinals: `α = [f]_ν` and `α' = [f*]_μ` for a function `f` from `Z^{<ω}` to
an ordinal, where `f*(u) = f(u ↾ m)` for the dimension `m` of `ν`. -/
def PiMap (Z ν μ α α' : V) : Prop := ∃ m β f, IsDim Z ν m ∧ IsOrd β ∧ IsFunc f (FinSeq Z) β ∧
  α = uord (FinSeq Z) ν β f ∧ α' = uord (FinSeq Z) μ β (lam (FinSeq Z) fun u => app f (rst u m))

/-- An ordinal above `θ` and above the images of `θ` in the ultrapowers by the measures `μ_s`. -/
noncomputable def msB (Y Z μ θ : V) : V := θ ∪ bigU (FinSeq Y) fun s =>
  uord (FinSeq Z) (app μ s) (succ θ) (lam (FinSeq Z) fun _ => θ)

/-- **Definition 2.17** (`def:2.17`). The Martin-Solovay tree `ms(μ, θ)` of the homogeneity system
`μ` over `Y` with support `Z`: the pairs `(s, ⟨α_n : n < e⟩)` with `s ∈ Y^e`, `α_0 < θ`, and
`π(α_n) > α_{n+1}` for `n + 1 < e`, where `π` is the embedding from the ultrapower by `μ_{s ↾ n}` to
the one by `μ_{s ↾ (n+1)}`. The ordinals `α_n` are elements of `msB Y Z μ θ`. -/
noncomputable def msTree (Y Z μ θ : V) : V := sep (prod (FinSeq Y) (FinSeq (msB Y Z μ θ))) fun p =>
  dom (psnd p) = dom (pfst p) ∧ (∅ ∈ dom (pfst p) → app (psnd p) ∅ ∈ θ) ∧
    ∀ n, succ n ∈ dom (pfst p) → ∃ α, app (psnd p) (succ n) ∈ α ∧
      PiMap Z (app μ (rst (pfst p) n)) (app μ (rst (pfst p) (succ n))) (app (psnd p) n) α

/-- **Definition 2.18** (`def:2.18`). The Martin-Solovay tree `ms(μ, θ)` of the weak homogeneity
system `μ` over `Y` with support `Z`: the pairs `(s, ⟨α_e : e < n⟩)` with `s ∈ Y^n`, `α_0 < θ`, and
`π(α_e) > α_k` for all `e < k < n` for which `μ_{s ↾ k}` projects to `μ_{s ↾ e}`, where `π` is the
embedding between the ultrapowers by these measures. -/
noncomputable def wmsTree (Y Z μ θ : V) : V := sep (prod (FinSeq Y) (FinSeq (msB Y Z μ θ))) fun p =>
  dom (psnd p) = dom (pfst p) ∧ (∅ ∈ dom (pfst p) → app (psnd p) ∅ ∈ θ) ∧
    ∀ e k, e ∈ k → k ∈ dom (pfst p) →
      Projects Z (app μ (rst (pfst p) k)) (app μ (rst (pfst p) e)) →
        ∃ α, app (psnd p) k ∈ α ∧
          PiMap Z (app μ (rst (pfst p) e)) (app μ (rst (pfst p) k)) (app (psnd p) e) α

/-- The extension `μ*` of an ultrafilter `μ ∈ V` on `I ∈ V` to an extension `V[G]`, as the filter
that is generated by the elements of `μ`: `μ*(A) = 1` if and only if `B ⊆ A` for some `B` with
`μ(B) = 1`. Here `I` and `μ` are given as elements of the larger model. -/
noncomputable def ustar (I μ : V) : V := sep (power I) fun A => ∃ B, B ∈ μ ∧ B ⊆ A

/-- The system `μ*` with the values `(μ_s)*`, for a system `μ` with support `Z`. -/
noncomputable def sysStar (Z μ : V) : V := lam (dom μ) fun s => ustar (FinSeq Z) (app μ s)

end Defs

end DerivedModel
