module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section3.Defs
public import DerivedModel.Section4.StrongCol
public import DerivedModel.Section4.StrongPairs

/-!
# Trees from strong cardinals

Theorem 4.5 and Corollary 4.6 of J. R. Steel, *The derived model theorem*.

* `ClassEmb M J`: the definable operation `J` is an elementary embedding of the universe `V` in the
  definable transitive class `M`.
* `WitnessesStrong κ l M J`: the embedding `J : V → M` witnesses that `κ` is `l`-strong: it has the
  critical point `κ`, `l < J(κ)` and `V_l ⊆ M`.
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

/-- The cardinal `μ` is the cardinality of `x`. -/
def IsCardOf (x μ : V) : Prop := IsCard μ ∧ x ≼ᶜ μ ∧ μ ≼ᶜ x

end Defs

namespace WitnessesStrong

variable [IsZF V] {κ l : V} {M : V → Prop} {J : V → V} (h : WitnessesStrong κ l M J)

/-- The embedding of the universe in the class `M`. -/
noncomputable def emb : V ↪ₑ[L] classSub M :=
  elemOf (fun x => ⟨J x, h.map x⟩) fun _ φ c => (h.elem φ c).symm

theorem strongAt : StrongAt κ l (classEmb h.trans) h.emb where
  isOrd := h.isOrd
  crit := h.crit
  moved := h.moved
  l_mem := h.l_mem
  sub _ hx := ⟨⟨_, h.sub _ hx⟩, rfl⟩
  amen X := ⟨lam X J, fun _ hx => app_lam (F := J) (hF := h.dt) hx⟩

end WitnessesStrong

variable [IsZFC V] {κ l μ Y Z T U : V} {M : V → Prop} {J : V → V}

/-- **Theorem 4.5** (`thm:4.5`) (Woodin). Let `κ < l = |V_l|`, let `J : V → M` witness that `κ` is
`l`-strong, and let `T` be a tree on `ω × Z`. If `G` is generic for `Col(ω, 2^(2^κ))`, then `J(T)`
has an `l`-absolute complement in `V[G]`.

That `J` witnesses that `κ` is `l`-strong includes `l < J(κ)`. The proof uses this for the extension
of the measures in `J''meas_κ` to `M[G][H]`: they are `J(κ)`-complete in `M`, and the forcing
notions of `G` and `H` belong to `V_l`.

The paper also asks that `M` is closed under `ω`-sequences. The proof does not use this: a sequence
of ordinals that descends along a tower of measures is moved to `V` and to `M` by the absoluteness
of well-foundedness.

Departure from the paper: all ordinals `α_e` in the nodes of the complement `S` are bounded by one
ordinal. The paper bounds only `α_0`, and `α_e` is free if `m(e)` does not have measure one on the
section of the tree, so the printed `S` is a proper class. -/
theorem theorem4_5 [Countable V] (hl : IsCardOf (Vs l) l) (hκ : κ ∈ l)
    (hJ : WitnessesStrong κ l M J) (hT : IsTr omega Z T) (hμ : IsCardOf (power (power κ)) μ)
    (G : Generic (colOm μ)) :
    IsAbsCompl (G.chkEmb l) omega (G.chkEmb (J Z)) (G.chkEmb (J T)) := by
  have : IsZFC (classSub M) := isZFC_of_emb hJ.emb
  have hJ' := hJ.strongAt
  have hω : omega ∈ l := hl.1.1.trans hJ'.isInacc.2.1 hκ
  have hl' : IsLim l := isLim_of_isCard hl.1 hω
  have hPP : power (power κ) ∈ Vs l :=
    power_mem_Vs hl' (power_mem_Vs hl' (ord_mem_Vs hl' hκ))
  have hμl : μ ∈ l := mem_of_leC_Vs hl' hl.2.1 hPP hμ.1 hμ.2.2
  obtain ⟨S, θ, hS, h⟩ := hJ'.exists_compl hl' hω (omP_mem_Vs hl' hω hμl) G
    ((G.chkEmb.leC hμ.2.1).trans (countable_of_colOm G)) hT
  refine ⟨θ, S, G.chkEmb.isTreeOn ((classEmb hJ.trans).isTreeOn (StrongAt.isTreeOn_emb hJ.emb hT)),
    hS, fun 𝕊 h𝕊 H => SetModel.ext fun x => ?_⟩
  rw [H.chkEmb.map_omega, projM_omega, projM_omega, mem_sdiff, mem_funcs]
  by_cases hx : IsFunc x omega omega
  · rw [and_iff_right hx, h 𝕊 h𝕊 H x hx]
    exact not_not.symm
  · exact iff_of_false (fun h => hx (mem_proj.1 h).1) fun h => hx h.1

/-- **Corollary 4.6** (`cor:4.6`). Let `κ` be `l`-strong, `κ < l = |V_l|`, and let `T` and `U` be
`l`-absolute complements, where `p[T]` is regarded as a set of pairs of reals. If `G` is generic for
`Col(ω, 2^(2^κ))`, then there are in `V[G]` `l`-absolute complements `S` and `R` such that
`p[S] = ∃^ℝ p[T]` in all generic extensions of `V[G]`. -/
theorem corollary4_6 [Countable V] (hl : IsCardOf (Vs l) l) (hκ : κ ∈ l)
    (hJ : WitnessesStrong κ l M J) {Z' : V} (h : AbsCompl l omega Z Z' T U)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) :
    ∃ Y Y' S R : G.Ext, AbsCompl (G.chkEmb l) omega Y Y' S R ∧
      ∀ (ℙ : ForcingNotion G.Ext) (H : Generic ℙ),
        projM (H.chkEmb S) omega (H.chkEmb Y) =
          exRl (projM (H.chkEmb (G.chkEmb T)) omega (H.chkEmb (G.chkEmb Z))) := by
  have : IsZFC (classSub M) := isZFC_of_emb hJ.emb
  have hJ' := hJ.strongAt
  have hω : omega ∈ l := hl.1.1.trans hJ'.isInacc.2.1 hκ
  have hl' : IsLim l := isLim_of_isCard hl.1 hω
  have hPP : power (power κ) ∈ Vs l :=
    power_mem_Vs hl' (power_mem_Vs hl' (ord_mem_Vs hl' hκ))
  have hμl : μ ∈ l := mem_of_leC_Vs hl' hl.2.1 hPP hμ.1 hμ.2.2
  obtain ⟨θ, R, hR⟩ := hJ'.exists_exTree_compl hl' hκ (hl'.1.1 _ hκ)
    (fun X hX => sizeLt_of_mem_Vs hl' hl.2.1 hX) (omP_mem_Vs hl' hω hμl) G
    ((G.chkEmb.leC hμ.2.1).trans (countable_of_colOm G)) h
  refine ⟨_, θ, _, R, hR, fun ℙ H => SetModel.ext fun x => ?_⟩
  rw [projM_omega, projM_omega, exRl, mem_sep]
  exact (H.chkEmb.comp G.chkEmb).mem_proj_exTree h.left

end DerivedModel
