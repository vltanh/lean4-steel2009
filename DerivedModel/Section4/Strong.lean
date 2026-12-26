module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section3.Defs

/-!
# Trees from strong cardinals

Theorem 4.5 and Corollary 4.6 of J. R. Steel, *The derived model theorem*.

* `ClassEmb M J`: the definable operation `J` is an elementary embedding of the universe `V` in the
  definable transitive class `M`.
* `WitnessesStrong κ l M J`: the embedding `J : V → M` witnesses that `κ` is `l`-strong: it has the
  critical point `κ`, `l < J(κ)` and `V_l ⊆ M`.
* `IsStrongTo κ l`: the cardinal `κ` is `l`-strong. `IsStrongCard κ`: it is `l`-strong for all `l`.
* `IsCardOf x μ`: the cardinal `μ` is the cardinality of the set `x`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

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

/-- The class `M` is closed under sequences of length `ω`. -/
def OmegaClosed (M : V → Prop) : Prop :=
  ∀ f, IsFn f omega → (∀ n, n ∈ (omega : V) → M (app f n)) → M f

/-- The cardinal `μ` is the cardinality of `x`. -/
def IsCardOf (x μ : V) : Prop := IsCard μ ∧ x ≼ᶜ μ ∧ μ ≼ᶜ x

end Defs

variable [IsZFC V] {κ l μ Y Z T U : V} {M : V → Prop} {J : V → V}

/-- **Theorem 4.5** (`thm:4.5`) (Woodin). Let `κ < l = |V_l|`, let `J : V → M` witness that `κ` is `l`-strong, with `M`
closed under `ω`-sequences, and let `T` be a tree on `ω × Z`. If `G` is generic for `Col(ω, 2^(2^κ))`,
then `J(T)` has an `l`-absolute complement in `V[G]`. -/
theorem theorem4_5 [Countable V] (hl : IsCardOf (Vs l) l) (hκ : κ ∈ l) (hJ : WitnessesStrong κ l M J)
    (hM : OmegaClosed M) (hT : IsTr omega Z T) (hμ : IsCardOf (power (power κ)) μ)
    (G : Generic (colOm μ)) :
    IsAbsCompl (G.chkEmb l) omega (G.chkEmb (J Z)) (G.chkEmb (J T)) := by
  sorry

/-- **Corollary 4.6** (`cor:4.6`). Let `κ` be `l`-strong, `κ < l = |V_l|`, and let `T` and `U` be `l`-absolute
complements, where `p[T]` is regarded as a set of pairs of reals. If `G` is generic for
`Col(ω, 2^(2^κ))`, then there are in `V[G]` `l`-absolute complements `S` and `R` such that
`p[S] = ∃^ℝ p[T]` in all generic extensions of `V[G]`. -/
theorem corollary4_6 [Countable V] (hl : IsCardOf (Vs l) l) (hκ : κ ∈ l) (hJ : WitnessesStrong κ l M J)
    (hM : OmegaClosed M) {Z' : V} (h : AbsCompl l omega Z Z' T U)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) :
    ∃ Y Y' S R : G.Ext, AbsCompl (G.chkEmb l) omega Y Y' S R ∧
      ∀ (ℙ : ForcingNotion G.Ext) (H : Generic ℙ),
        projM (H.chkEmb S) omega (H.chkEmb Y) =
          exR (projM (H.chkEmb (G.chkEmb T)) omega (H.chkEmb (G.chkEmb Z))) := by
  sorry

end DerivedModel
