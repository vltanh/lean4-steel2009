module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability

/-!
# The derived model theorem: statements

J. R. Steel, *The derived model theorem*, Logic Colloquium '06, Lecture Notes in Logic 32 (2009),
280-327.

**Setting.** `V` is an arbitrary countable model of ZFC: a structure for the language `L` with one
binary relation symbol `∈` that satisfies `IsZFC`, which lists the axioms of ZFC as statements about
`V`. Separation and replacement range over the predicates that first-order formulas with parameters
in `V` define (`DP`). `V` is countable, so that generic filters exist. A theorem about all countable
models of ZFC is a theorem of ZFC, by the completeness theorem.

Every notion of set theory is defined inside the model: `x ∈ y`, `x ⊆ y`, `opair x y`, `power x`,
`omega` and so on are the pair, the power set and the natural numbers of the model, not of Lean.

**Conventions.**

* `IsGen P R J`: `J` is a `V`-generic filter on the poset `(P, R)` of `V`. `IsGenExt J W i`: the
  model `W`, with the embedding `i : V → W`, is the generic extension `V[J]`, the least transitive
  model of ZFC that contains `V` and `J`. `exists_genExt` and `genExt_unique` say that it exists and
  is unique.
* `colP l` is the set of the conditions of the Levy collapse `Col(ω, <l)`, with the order `colR l`.
  `IsLimWoodin l`: `l` is a limit of Woodin cardinals.
* `IsRStar l J i r`: `r` is the set `ℝ*` of the reals that belong to `V[J ↾ α]` for some `α < l`.
  `IsHomStar l J i r h`: `h` is the set `Hom*` of the sets `p[T] ∩ ℝ*`, for the trees
  `T ∈ V[J ↾ α]`, `α < l`, that are `l`-absolutely complemented in `V[J ↾ α]`. `exists_star` says
  that these sets exist in `V[J]` and are unique. `DM r h` is the derived model `L(ℝ*, Hom*)`.
* `ADPlus W` is the theory `AD⁺`: the axiom of determinacy, dependent choice for the reals, Ordinal
  Determinacy, and the statement that every set of reals has an `∞`-Borel code. `ADR W` is `AD_ℝ`,
  the determinacy of all games on the reals. `SCS A`: the set `A` of reals is Suslin and co-Suslin.
* `HomLt l omega` is the set `Hom_{<l}` of the sets of reals that are `κ`-homogeneous for all
  `κ < l`.

**Theorems.**

* `theorem7_1`: the paper's Theorem 7.1, the derived model theorem.
* `theorem9_3`: the paper's Theorem 9.3. If `l` is also a limit of `<l`-strong cardinals, then the
  derived model satisfies `AD_ℝ`.
* `theorem5_3`: the paper's Theorem 5.3. Every set in `Hom_{<l}` has a scale in `Hom_{<l}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

/-! ### Definitions -/

namespace SetModel

section

open FirstOrder FirstOrder.Language

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- `P` is definable over `V`, with parameters. -/
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}

/-- The graph of `f` is definable over `V`, with parameters. -/
def DT {n : ℕ} (f : (Fin n → V) → V) : Prop :=
  (Set.univ : Set V).DefinableFun L f

/-- The laws of Zermelo set theory with foundation, as statements about `V`. -/
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

/-- The laws of Zermelo-Fraenkel set theory, as statements about `V`. -/
class IsZF (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y

/-- The laws of Zermelo-Fraenkel set theory with choice, as statements about `V`. -/
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZF V where
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V]

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩

noncomputable instance instSDiff : SDiff V := ⟨fun x y => sep x (· ∉ y)⟩

/-- A set is transitive when it contains the elements of its elements. -/
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t

/-- The ordered pair of Kuratowski. -/
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)

/-- The product of two sets. -/
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b

/-- The domain of a relation. -/
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r

/-- The range of a relation. -/
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r

/-- The value at `x` of the function `f`: the union of all `y` with `⟨x, y⟩ ∈ f`. -/
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)

/-- `f` is a function from `x` to `y`. -/
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b

end

section

variable {V : Type u} [L.Structure V]
variable [IsZ V]

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

/-- The function `y ↦ F y` on `x`. -/
noncomputable def lam (x : V) (F : V → V) : V := repl x fun y => opair y (F y)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
variable (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The operation defined by recursion on membership from `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `f` is an injection from `x` to `y`. -/
def IsInj (f x y : V) : Prop :=
  IsFunc f x y ∧ ∀ a b, a ∈ x → b ∈ x → app f a = app f b → a = b

/-- `x` injects into `y`. -/
def LeC (x y : V) : Prop := ∃ f, IsInj f x y

@[inherit_doc] scoped infix:50 " ≼ᶜ " => LeC

/-- `x` injects into an element of `κ`. -/
def SizeLt (x κ : V) : Prop := ∃ α, α ∈ κ ∧ x ≼ᶜ α

/-- `κ` is a cardinal: an ordinal that injects into none of its elements. -/
def IsCard (κ : V) : Prop := IsOrd κ ∧ ∀ α, α ∈ κ → ¬ κ ≼ᶜ α

/-- `κ` is an infinite regular cardinal: a limit ordinal in which every function from a smaller
ordinal is bounded. -/
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

/-- `κ` is an uncountable strong limit regular cardinal. -/
def IsInacc (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ α, α ∈ κ → SizeLt (power α) κ

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

end

section

variable {V : Type u} [L.Structure V] [IsZ V]

/-- `q ≤ p` for the relation `R` on `P`. -/
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R

/-- `(P, R)` is a forcing notion: `R` is reflexive and transitive on the nonempty set `P`. -/
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The proper transitive closure: the members of `x`, their members, and so on. -/
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x

/-- The set of the pairs of an element of `tc x` and its value. -/
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g =>
    bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))

/-- The operation defined by recursion along the transitive closure from `H`. -/
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)

/-- The set of the finite sequences of elements of `M`. -/
noncomputable def FinSeq (M : V) : V :=
  sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M

/-- The sequence `s` followed by `x`. -/
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)

/-- `s` satisfies the formula coded by `c` in `(M, ∈)`; `g` gives the assignments that satisfy the
parts of the formula. -/
def SatStep (M c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in
`(M, ∈)`. -/
noncomputable def Sat (M c : V) : V := recT (fun c g => sep (FinSeq M) (SatStep M c g)) c

/-- The composition of the function `j` with the finite sequence `s`. -/
noncomputable def cmp (j s : V) : V := lam (dom s) fun i => app j (app s i)

/-- `j` is an elementary embedding of `(M, ∈)` in `(N, ∈)`. -/
def IsElemEmb (j M N : V) : Prop :=
  IsFunc j M N ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ cmp j s ∈ Sat N c)

/-- `κ` is the critical point of `j`. -/
def IsCrit (j κ : V) : Prop := (∀ α, α ∈ κ → app j α = α) ∧ κ ∈ app j κ

/-- `δ` is a **Woodin cardinal**: it is inaccessible, and for every `A ⊆ V_δ` there is `κ < δ` that
is `l`-strong for `A` for all `l < δ`. This is witnessed by elementary embeddings `j : V_θ → N` with
critical point `κ`, where `N` is transitive, `κ⁺ ≤ θ < δ`, `l < j(κ)`, `V_l ⊆ N` and
`j(A ∩ V_κ) ∩ V_l = A ∩ V_l`. The domain `V_θ` contains the subsets of `V_κ` and the ordinals below
`κ⁺`, so the extender derived from `j` gives an embedding of the universe with the same properties.
-/
def IsWoodin (δ : V) : Prop :=
  IsInacc δ ∧ ∀ A, A ⊆ Vs δ →
    ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ →
      ∃ θ, θ ∈ δ ∧ ¬ θ ≼ᶜ κ ∧
        ∃ N, ∃ j, IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧ Vs l ⊆ N ∧
          app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- The structure whose elements are the elements of the class `N`. -/
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩

/-- `G` is a `V`-generic filter on the set `P` of conditions with the order `R`. -/
structure IsGen [IsZF V] (P R : V) (G : Set V) : Prop where
  subset : ∀ p, p ∈ G → p ∈ P
  up : ∀ p q, p ∈ G → Le P R p q → q ∈ G
  dir : ∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D : V, (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ G

/-- The model `W`, with the embedding `i` of `V`, is the generic extension `V[G]`: `V` is a
transitive class of `W`, the image of `G` is a set `g` of `W`, and `W` is the only transitive class
of `W` that contains `V` and `g` and satisfies ZFC. -/
structure IsGenExt [IsZFC V] (G : Set V) (W : Type u) [L.Structure W] (i : V → W) : Prop where
  mem_iff : ∀ x y, i x ∈ i y ↔ x ∈ y
  trans : ∀ x w, w ∈ i x → ∃ y, w = i y
  minimal : ∃ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) ∧
    ∀ N : W → Prop, (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N g →
      IsZFC (classSub N) → ∀ w, N w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The restriction of the function `f` to `a`. -/
noncomputable def rst (f a : V) : V := sep f fun p => ∃ x, x ∈ a ∧ ∃ y, p = opair x y

/-- The set of the functions from `x` to `y`. -/
noncomputable def funcs (x y : V) : V := sep (power (prod x y)) fun f => IsFunc f x y

variable (V) in
/-- The set of the reals: the functions from `ω` to `ω`. -/
noncomputable def Rl : V := funcs omega omega

/-- `T` is a tree on `ω × Y`: a set of pairs of finite sequences of the same length, closed under
restriction. -/
def IsTreeOn (T Y : V) : Prop :=
  (∀ z, z ∈ T → ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t, IsFunc s n omega ∧ IsFunc t n Y ∧ z = opair s t) ∧
    ∀ s t n, opair s t ∈ T → n ∈ (omega : V) → opair (rst s n) (rst t n) ∈ T

/-- `y` is a branch of `T` over the real `x`. -/
def IsBranch (T Y x y : V) : Prop :=
  IsFunc y omega Y ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst y n) ∈ T

/-- The projection of a tree on `ω × Y`: the reals `x` with a branch over `x`. -/
noncomputable def proj (T Y : V) : V := sep (Rl V) fun x => ∃ y, IsBranch T Y x y

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- Recursion on the natural numbers. -/
noncomputable def natRec (a : V) (H : V → V → V) (n : V) : V :=
  recV (fun n g => if n = ∅ then a else H (sUnion n) (app g (sUnion n))) n

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The sequence `x` follows `σ` at the moves of `E`. -/
def Follows (σ E x : V) : Prop := ∀ n, n ∈ (omega : V) → n ∈ E → app x n = app σ (rst x n)

/-- `σ` is a winning strategy for the player who moves at the elements of `E`, in the game on `M`
with the payoff set `A` for this player. -/
def Wins (M σ E A : V) : Prop :=
  IsFunc σ (FinSeq M) M ∧ ∀ x, IsFunc x omega M → Follows σ E x → x ∈ A

/-- The game on `M` with the payoff set `A` for the player who moves at the elements of `E` is
determined. -/
def IsDet (M E A : V) : Prop := (∃ σ, Wins M σ E A) ∨ ∃ σ, Wins M σ (omega \ E) (funcs omega M \ A)

/-- The projection of a tree on `M × Y`. -/
noncomputable def projM (T M Y : V) : V :=
  sep (funcs omega M) fun x =>
    ∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → opair (rst x k) (rst y k) ∈ T

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The double of a number. -/
noncomputable def dbl (k : V) : V := natRec ∅ (fun _ r => succ (succ r)) k

/-- The set of the subsets of `M` that are definable with parameters in `(M, ∈)`. -/
noncomputable def PDef (M : V) : V :=
  sep (power M) fun y =>
    ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq M ∧ ∀ x, x ∈ M → (x ∈ y ↔ snoc s x ∈ Sat M c)

/-- The level `L_α(X)` of the constructible hierarchy over `X`. -/
noncomputable def Lv (X α : V) : V :=
  recV (fun α g => tc (upair X X) ∪ bigU α fun β => PDef (app g β)) α

/-- The class `L(X)`. -/
def InL (X x : V) : Prop := ∃ α, IsOrd α ∧ x ∈ Lv X α

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set of the conditions of `Col(ω, <δ)`. -/
noncomputable def colP (δ : V) : V := sep (fins (prod (prod δ omega) δ)) fun p =>
  (∀ z β γ, opair z β ∈ p → opair z γ ∈ p → β = γ) ∧ ∀ α n β, opair (opair α n) β ∈ p → β ∈ α

/-- The order of `Col(ω, <δ)`. -/
noncomputable def colR (δ : V) : V :=
  sep (prod (colP δ) (colP δ)) fun z => ∃ q p, z = opair q p ∧ p ⊆ q

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The even part of a real: `k ↦ w(2k)`. -/
noncomputable def evn (w : V) : V := lam omega fun k => app w (dbl k)

/-- The odd part of a real: `k ↦ w(2k + 1)`. -/
noncomputable def odd (w : V) : V := lam omega fun k => app w (succ (dbl k))

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The even numbers. -/
noncomputable def evs : V := sep omega fun n => ∃ k, k ∈ (omega : V) ∧ n = dbl k

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The number `2^m (2n + 1)`, a code of the pair of `m` and `n`. -/
noncomputable def pr (m n : V) : V := natRec (succ (dbl n)) (fun _ r => dbl r) m

end

section


/-- The axiom of determinacy: games on `ω` are determined, where the first player moves at the even
numbers. -/
def AD (V : Type u) [L.Structure V] [IsZF V] : Prop := ∀ A : V, A ⊆ Rl V → IsDet omega evs A

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Dependent choice for relations on the set `S`. -/
def DCon (S : V) : Prop := ∀ R x₀ : V, x₀ ∈ S → (∀ x, x ∈ S → ∃ y, y ∈ S ∧ opair x y ∈ R) →
  ∃ f, IsFunc f omega S ∧ app f ∅ = x₀ ∧ ∀ n, n ∈ (omega : V) → opair (app f n) (app f (succ n)) ∈ R

end

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `S` is an image of the reals. -/
def IsImR (S : V) : Prop := ∃ g, IsFunc g (Rl V) S ∧ ∀ s, s ∈ S → ∃ x, x ∈ Rl V ∧ app g x = s

/-- `θ` is the set of the ordinals that are empty or an image of the reals. -/
def IsTheta (θ : V) : Prop := IsOrd θ ∧ ∀ α, α ∈ θ ↔ IsOrd α ∧ (α = ∅ ∨ IsImR α)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `U` is an ultrafilter on the set `X`. -/
structure IsUltOn (X U : V) : Prop where
  sub : ∀ Z, Z ∈ U → Z ⊆ X
  up : ∀ Z Z', Z ∈ U → Z ⊆ Z' → Z' ⊆ X → Z' ∈ U
  inter : ∀ Z Z', Z ∈ U → Z' ∈ U → Z ∩ Z' ∈ U
  dich : ∀ Z, Z ⊆ X → Z ∈ U ∨ X \ Z ∈ U
  ne : ∅ ∉ U

end

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- Suslin sets of reals: the projections of the trees on `ω × α` for ordinals `α`. -/
def IsSuslin (E : V) : Prop := ∃ T α, IsOrd α ∧ IsTreeOn T α ∧ E = proj T α

/-- Suslin and co-Suslin sets of reals. -/
def SCS (E : V) : Prop := IsSuslin E ∧ IsSuslin (Rl V \ E)

/-- The sequence `a` of reals converges to `x`. -/
def ConvR (a x : V) : Prop :=
  ∀ k, k ∈ (omega : V) →
    ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app a i) k = app x k

/-- The values of the function `f` at the members of the sequence `s` are eventually equal. -/
def EvConst (f s : V) : Prop :=
  ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app f (app s i) = app f (app s N)

/-- `ψ` is a semiscale on the set `A` of reals: a sequence of functions from `A` to the ordinals
such that a real `x` belongs to `A` if it is the limit of a sequence in `A` for which the values of
each of the functions are eventually constant. -/
structure IsSemiscale (ψ A : V) : Prop where
  sub : A ⊆ Rl V
  isFn : ∀ m, m ∈ (omega : V) → IsFn (app ψ m) A
  isOrd : ∀ m x, m ∈ (omega : V) → x ∈ A → IsOrd (app (app ψ m) x)
  lim : ∀ s x, IsFunc s omega A → x ∈ Rl V → ConvR s x →
      (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) → x ∈ A

/-- The set `S` is a code on the ordinal `l`: the natural numbers are elements of `l`, and `S` is a
function on `l` that sends each `i` to a subset of `i`. -/
structure IsCode (S l : V) : Prop where
  isOrd : IsOrd l
  omega_subset : omega ⊆ l
  isFn : IsFn S l
  sub : ∀ i, i ∈ l → app S i ⊆ i

/-- The atom `k` is true at the real `x`: `k` codes a pair of a number `n` and the value of `x` at
`n`. -/
def Atm (x k : V) : Prop := ∃ n, n ∈ (omega : V) ∧ k = pr n (app x n)

open Classical in
/-- The truth value of the node `i` of the code `S` at the real `x`. -/
noncomputable def evc (S x i : V) : V :=
  recV (fun i g => if (i ∈ (omega : V) ∧ Atm x i) ∨
    (i ∉ (omega : V) ∧ ∀ j, j ∈ i → j ∈ app S i → app g j = ∅) then succ ∅ else ∅) i

/-- The node `i` of the code `S` is true at the real `x`. -/
def Tru (S x i : V) : Prop := evc S x i ≠ ∅

end

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
variable {S S' l l' x y i j k : V}

/-- The set of the reals at which the node `i` of the code `S` is true. -/
noncomputable def cdA (S i : V) : V := sep (Rl V) fun x => Tru S x i

end

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The function `f` sends the sequences `ω → M` to reals, and each digit of `f(p)` depends on
finitely many elements of `p`. -/
def IsCtsM (M f : V) : Prop := IsFunc f (funcs omega M) (Rl V) ∧
  ∀ p k, p ∈ funcs omega M → k ∈ (omega : V) →
    ∃ m, m ∈ (omega : V) ∧
      ∀ q, q ∈ funcs omega M → rst q m = rst p m → app (app f q) k = app (app f p) k

end

end SetModel

namespace DerivedModel

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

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

/-- The sequence `⟨μ_n : n < ω⟩` is countably complete: whenever `μ_n(A_n) = 1` for all `n`, there
is a function `f` on `ω` with `f ↾ n ∈ A_n` for all `n`. -/
def CtblComplete (μ : V) : Prop := ∀ A, (∀ n, n ∈ (omega : V) → app A n ∈ app μ n) →
  ∃ f, IsFn f omega ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app A n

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

/-- The set `Hom^Y_{<λ}`, the intersection of the `Hom^Y_κ` for the ordinals `κ < λ`. For a
limit cardinal `λ` the cardinals `κ < λ` give the same set. -/
noncomputable def HomLt (l Y : V) : V :=
  sep (power (funcs omega Y)) fun A => ∀ κ, κ ∈ l → IsHomK κ Y A

/-- `T` is a tree on `Y × Z`: a set of pairs `(s, t)` of finite sequences of the same length, of
elements of `Y` and of `Z`, that contains `(s ↾ k, t ↾ k)` with `(s, t)`. -/
def IsTr (Y Z T : V) : Prop :=
  (∀ z, z ∈ T → ∃ n, n ∈ (omega : V) ∧ ∃ s t, IsFunc s n Y ∧ IsFunc t n Z ∧ z = opair s t) ∧
    ∀ s t k, opair s t ∈ T → k ∈ (omega : V) → opair (rst s k) (rst t k) ∈ T

end

section

open FirstOrder FirstOrder.Language SetModel
variable {W : Type u} [L.Structure W] [IsZF W]

/-- The set `A` of reals is `∞`-Borel. -/
def IsInfBorel (A : W) : Prop := ∃ S l i, IsCode S l ∧ i ∈ l ∧ cdA S i = A

variable (W) in
/-- **Ordinal Determinacy.** For every nonzero `l < Θ`, every continuous `f : l^ω → ω^ω` and every
set `A` of reals, the game on `l` with the payoff set `f⁻¹(A)` is determined. -/
def OrdDet : Prop := ∀ θ l f A : W, IsTheta θ → l ∈ θ → l ≠ ∅ → IsCtsM l f → A ⊆ Rl W →
  IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)

variable (W) in
/-- The theory `AD⁺`: the axiom of determinacy, dependent choice for relations on the reals, Ordinal
Determinacy, and the statement that every set of reals is `∞`-Borel. -/
structure ADPlus : Prop where
  ad : AD W
  dc : DCon (Rl W)
  ordDet : OrdDet W
  infBorel : ∀ A : W, A ⊆ Rl W → IsInfBorel A

end

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V]

/-- The ordinal `l` is a limit of Woodin cardinals. -/
def IsLimWoodin [IsZF V] (l : V) : Prop :=
  IsLim l ∧ ∀ α, α ∈ l → ∃ δ, δ ∈ l ∧ α ∈ δ ∧ IsWoodin δ

end

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The sequence `ψ` of norms is a scale on the set `A` of reals: it is a semiscale, and its norms
are lower semicontinuous. -/
structure IsScale (ψ A : V) : Prop extends IsSemiscale ψ A where
  lsc : ∀ s x, IsFunc s omega A → x ∈ Rl V → ConvR s x →
    (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) → ∀ m, m ∈ (omega : V) →
      ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i →
        app (app ψ m) x ⊆ app (app ψ m) (app s i)

/-- The relation `ψ_n(x) ≤ ψ_n(y)` for `x, y ∈ A`, as a set of reals: the code of `(n, x, y)` is any
real `jn z (jn x y)` with `z(0) = n`. -/
noncomputable def scaleRel (ψ A : V) : V := sep (Rl V) fun w =>
  evn (odd w) ∈ A ∧ odd (odd w) ∈ A ∧
    app (app ψ (app (evn w) ∅)) (evn (odd w)) ⊆ app (app ψ (app (evn w) ∅)) (odd (odd w))

end

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V]
variable [IsZF V]

/-- The operation `J`, definable from parameters, is an elementary embedding of the universe in the
transitive class `M`, definable from parameters. -/
structure ClassEmb (M : V → Prop) (J : V → V) : Prop where
  dp : DP fun c : Fin 1 → V => M (c 0)
  dt : DT fun c : Fin 1 → V => J (c 0)
  trans : ∀ x y, M x → y ∈ x → M y
  map : ∀ x, M (J x)
  elem : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V),
    φ.Realize Empty.elim c ↔
      φ.Realize (M := classSub M) Empty.elim fun i => ⟨J (c i), map (c i)⟩

/-- The embedding `J : V → M` witnesses that `κ` is `l`-strong. -/
structure WitnessesStrong (κ l : V) (M : V → Prop) (J : V → V) : Prop extends ClassEmb M J where
  crit : ∀ α, α ∈ κ → J α = α
  moved : κ ∈ J κ
  isOrd : IsOrd κ
  l_mem : l ∈ J κ
  sub : ∀ x, x ∈ Vs l → M x

end

section

open FirstOrder FirstOrder.Language SetModel
variable (W : Type u) [L.Structure W] [IsZF W]

/-- The axiom `AD_ℝ`: all games on the reals are determined. -/
def ADR : Prop := ∀ A : W, A ⊆ funcs omega (Rl W) → IsDet (Rl W) evs A

end

section

open FirstOrder FirstOrder.Language SetModel
variable (W : Type u) [L.Structure W] [IsZF W]
variable {W}

/-- The cardinal `κ < l` is `<l`-strong: it is `η`-strong for all `η < l`.

As in `WitnessesStrong`, the embedding `j` for `η` satisfies `η < j(κ)`, and it is definable from
parameters. For all `η < l` together these clauses are no restriction, if `l` is a limit of
inaccessible cardinals: an iterate of `j` satisfies the first one by Kunen's theorem, and the
ultrapower by an extender satisfies the second one (`StrongAt.exists_witnessesStrong` in
`DerivedModel/Section9/Theorem9_3Extender.lean`). -/
def IsLtStrong (l κ : W) : Prop := κ ∈ l ∧ IsCard κ ∧ ∀ η, η ∈ l →
  ∃ (M : W → Prop) (J : W → W), WitnessesStrong κ η M J

end

section

open FirstOrder FirstOrder.Language SetModel
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The model `U`, with the embedding `k` of `V`, is the generic extension of `V` by the filter
`J ∩ Col(ω, <α)`, and `e` embeds it over `V` as a transitive class in the extension `W` of `V`. -/
structure IsInterm {W : Type u} [L.Structure W] (J : Set V) (i : V → W) (α : V) {U : Type u}
    [L.Structure U] (k : V → U) (e : U → W) : Prop where
  ext : IsGenExt {p | p ∈ J ∧ p ∈ colP α} U k
  mem_iff : ∀ x y, e x ∈ e y ↔ x ∈ y
  trans : ∀ x w, w ∈ e x → ∃ y, w = e y
  over : ∀ x, e (k x) = i x

/-- The set `r` of `W = V[J]` is `ℝ*`: its elements are the reals that belong to `V[J ↾ α]` for some
`α < l`. -/
def IsRStar {W : Type u} [L.Structure W] [IsZFC W] (l : V) (J : Set V) (i : V → W) (r : W) : Prop :=
  ∀ x, x ∈ r ↔ x ∈ Rl W ∧ ∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (k : V → U)
    (e : U → W), IsInterm J i α k e ∧ ∃ y, x = e y

/-- The trees `T` on `X × Y` and `U` on `X × Z` are `κ`-absolute complements: `p[T] = X^ω \ p[U]`
holds in every generic extension of `V` by a poset of size less than `κ`. The definition is meant
for countable `V`, for which there are generic filters for every poset. -/
def AbsComplE (κ X Y Z T U : V) : Prop := IsTr X Y T ∧ IsTr X Z U ∧
  ∀ P R, IsPoset P R → SizeLt P κ → ∀ G, IsGen P R G →
    ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
      projM (i T) (i X) (i Y) = funcs omega (i X) \ projM (i U) (i X) (i Z)

/-- The set `h` of `W = V[J]` is `Hom*`: its elements are the sets `p[T] ∩ ℝ*`, where `T` is a tree
on some `ω × Y` that belongs to `V[J ↾ α]` for some `α < l` and is `l`-absolutely complemented
there. -/
def IsHomStar {W : Type u} [L.Structure W] [IsZFC W] (l : V) (J : Set V) (i : V → W) (r h : W) :
    Prop :=
  ∀ A, A ∈ h ↔ ∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (k : V → U) (e : U → W),
    IsInterm J i α k e ∧ ∃ Y T Z S, AbsComplE (k l) omega Y Z T S ∧
      A = projM (e T) omega (e Y) ∩ r

/-- The derived model `L(ℝ*, Hom*)`. -/
def DM {W : Type u} [L.Structure W] [IsZF W] (r h : W) : L.Substructure W :=
  classSub (InL (opair r h))

end
end DerivedModel

/-! ### Theorems -/

namespace DerivedModelChallenge

open SetModel DerivedModel

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the
extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V} (hP : IsPoset P R) (hp : p ∈ P) :
    ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧ ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i := by
  sorry

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G)
    {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x := by
  sorry

/-- The sets `ℝ*` and `Hom*` exist in `V[J]` and are unique. -/
theorem exists_star {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) :
    ∃ r h, IsRStar l J i r ∧ IsHomStar l J i r h ∧ (∀ r', IsRStar l J i r' → r' = r) ∧ ∀ h', IsHomStar l J i r h' → h' = h := by
  sorry

/-- **Theorem 7.1** (Woodin, the derived model theorem). Let `l` be a limit of Woodin cardinals, and
let `L(ℝ*, Hom*)` be a derived model at `l`. Then `L(ℝ*, Hom*)` satisfies `AD⁺`, and `Hom*` is the
set of the sets `A ⊆ ℝ*` that are Suslin and co-Suslin in `L(ℝ*, Hom*)`. -/
theorem theorem7_1 {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) {r h : W} (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) :
    ∃ _ : IsZF (DM r h), ADPlus (DM r h) ∧ ∀ A : W, A ∈ h ↔ ∃ B : DM r h, (B : W) = A ∧ B ⊆ Rl (DM r h) ∧ SCS B := by
  sorry

/-- **Theorem 9.3** (Woodin). Let `l` be a limit of Woodin cardinals and of cardinals that are
`<l`-strong. In a derived model at `l` the sets of reals are the elements of `Hom*`, and the derived
model satisfies `AD_ℝ`. -/
theorem theorem9_3 {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (hl : IsLimWoodin l) (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) {r h : W}
    (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) :
    ∃ _ : IsZF (DM r h), (∀ A : DM r h, A ⊆ Rl (DM r h) ↔ (A : W) ∈ h) ∧ ADR (DM r h) := by
  sorry

/-- **Theorem 5.3** (Steel). If `l` is a limit of Woodin cardinals, then every set in `Hom_{<l}` has
a scale whose relation is in `Hom_{<l}`. -/
theorem theorem5_3 {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} (hl : IsLimWoodin l) {A : V} (hA : A ∈ HomLt l omega) :
    ∃ ψ, IsScale ψ A ∧ scaleRel ψ A ∈ HomLt l omega := by
  sorry

end DerivedModelChallenge
