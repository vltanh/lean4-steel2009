module

public import DerivedModel.Basic.SharpHC
public import DerivedModel.Section8.Remark8_4SReduction

/-!
# A minimal counterexample to the reflection theorem

If a countable model is a counterexample, then there is a countable counterexample `W` such that no
class `L(P)`, for `P` hereditarily countable in `W`, is a counterexample.

* `IsHC.exists_real_HD`: if `P` is hereditarily countable, then the elements of `L(P)` are
  hereditarily ordinal definable from a real `z`, a code of `P`.
* `countable_omega1_inL`: under AD the first uncountable ordinal of `L(P)` is then countable. It is
  at most `ω₁`. If it were `ω₁`, then every ordinal below `ω₁` would be countable in the class of
  the sets that are hereditarily ordinal definable from `z`. But `ω₁` is inaccessible in this class
  (`AD.isInacc_omega1`), so the power set of `ω` in the class injects into such an ordinal.
* `exists_minimal_rflCtr_of`: the minimal counterexample. Among the hereditarily countable sets `P`
  such that `L(P)` is a counterexample, take one with the least first uncountable ordinal of `L(P)`,
  and let `W = L(P)`. If `P'` is hereditarily countable in `W`, then the first uncountable ordinal
  of `L(P')` is countable in `W`, so it is smaller. The class of these ordinals is definable, so it
  has a least element in ill-founded models too.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, the end of the proof of Theorem 1.
  The induction there is on `Θ` of the models; here it is on `ω₁` of the classes `L(P)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- If `P` is hereditarily countable, then the elements of `L(P)` are hereditarily ordinal definable
from a real. -/
theorem IsHC.exists_real_HD {V : Type u} [L.Structure V] [IsZF V] {P : V} (hP : IsHC P) :
    ∃ z, z ∈ Rl V ∧ ∀ x, InL P x → HD z x := by
  obtain ⟨z, hz⟩ := hP.exists_nodeCode
  have hzz : HD z z := .of_subset_prod isOrd_omega isOrd_omega (mem_Rl.1 hz.1).1 (.self z)
  obtain ⟨P', -, h1⟩ := (HM.emb z).exists_of_nodeCode (z := ⟨z, hzz⟩) hz
  refine ⟨z, hz.1, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := InL.exists_of_emb (HM.emb z) (fun _ hα => HM.exists_ord z hα) ⟨P', h1⟩ hx
  exact y.property

/-- **The first uncountable ordinal of `L(P)` is countable** under AD, if `P` is hereditarily
countable. -/
theorem countable_omega1_inL {V : Type u} [L.Structure V] [IsZF V] (h : AD V) {P : V} (hP : IsHC P)
    {k : classSub (InL P)} (hk : IsOmega1 k) : (k : V) ≼ᶜ omega := by
  obtain ⟨z, -, hz⟩ := hP.exists_real_HD
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  have hkO : IsOrd (k : V) := (InL.emb P).isOrd_iff.2 hk.1
  refine (hkO.mem_or_subset hκ.1).elim (fun h1 => ((hκ.2 _).1 h1).2) fun h1 => ?_
  exfalso
  -- the power set of `ω` injects into an ordinal `α ∈ ω₁` in the class of the definable sets
  obtain ⟨-, hω, h2⟩ := h.isInacc_omega1 hκ z
  obtain ⟨α, hα, h3⟩ := h2 omega hω
  -- this ordinal is countable in `L(P)`
  have hα' : (α : V) ∈ (k : V) := h1 _ (SetModel.coe_mem_coe.2 hα)
  let a : classSub (InL P) := ⟨α, k.property.mem hα'⟩
  have h4 : a ≼ᶜ omega := ((hk.2 a).1 (SetModel.coe_mem_coe.1 hα')).2
  let e : EndEmb (classSub (InL P)) (HM z) := clsEmb hz fun _ _ hx hy => hx.mem hy
  have h5 : α ≼ᶜ omega := by
    have h6 := e.leC h4
    rwa [e.map_omega] at h6
  exact not_power_leC _ (h3.trans h5)

/-- **A minimal counterexample.** If there is a countable counterexample, then there is one, `W`, such
that for no hereditarily countable set `P` of `W` the class `L(P)` is a counterexample. One takes
`W = V`, or `W = L(P)` for a `P` such that `ω₁` of `L(P)` is least. -/
theorem exists_minimal_rflCtr_of {φ : L.BoundedFormula Empty 2} {V : Type u} [L.Structure V] [IsZF V]
    [Countable V] (h : RflCtr φ V) : ∃ (W : Type u) (_ : L.Structure W) (_ : IsZF W) (_ : Countable W),
      RflCtr φ W ∧ ∀ P : W, IsHC P → ¬ RflCtr φ (classSub (InL P)) := by
  by_cases h0 : ∀ P : V, IsHC P → ¬ RflCtr φ (classSub (InL P))
  · exact ⟨V, _, _, ‹_›, h, h0⟩
  push Not at h0
  obtain ⟨P₀, hP₀, hc₀⟩ := h0
  -- the least `ω₁` of a class `L(P)` that is a counterexample
  let Φ : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop := fun A c => RflCtr φ A ∧ IsOmega1 (c 0)
  have hΦ : UP Φ := ((UP.rflCtr φ).subst (m := 1) (t := fun i => i.elim0) fun i => i.elim0).and
    (by unfold IsOmega1; prove_up)
  obtain ⟨k₀, hk₀⟩ := exists_omega1 (V := classSub (InL P₀))
  obtain ⟨κ, -, ⟨P, hP, hκ⟩, hmin⟩ := IsOrd.exists_least (α := (k₀ : V))
    (P := fun κ => ∃ P : V, IsHC P ∧ relP (InL P) Φ ![κ]) ((InL.emb P₀).isOrd_iff.2 hk₀.1)
    ⟨P₀, hP₀, (relP_iff ![k₀] fun i => by fin_cases i; rfl).2 ⟨hc₀, hk₀⟩⟩
    (DP.ex (.and (by prove_def) (.relP_InL hΦ (.var 1) fun i => by fin_cases i; exact .var 0)))
  obtain ⟨hN, hc, hk⟩ := hκ
  refine ⟨classSub (InL P), _, _, inferInstance, hc, fun P' hP' hc' => ?_⟩
  obtain ⟨k₁, hk₁⟩ := exists_omega1 (V := classSub (InL P'))
  let i : EndEmb V V := ⟨id, fun _ _ => .rfl, fun _ _ h => h, fun _ u _ => ⟨u, rfl⟩⟩
  obtain ⟨F, hF⟩ := exists_outer_equiv (InL.emb P) i (fun _ hα => InL.exists_ord P hα) (fun α _ => ⟨α, rfl⟩)
    (X := P') (Y := (P' : V)) rfl
  have h1 : ((k₁ : classSub (InL P)) : V) ∈ κ := SetModel.coe_mem_coe.2 <|
    (hk.2 _).2 ⟨(InL.emb P').isOrd_iff.2 hk₁.1, countable_omega1_inL hc.adPlus.ad hP' hk₁⟩
  refine hmin _ h1 ⟨P', (InL.emb P).isHC hP', (relP_iff ![F k₁] fun i => ?_).2 ⟨hc'.of_equiv F, ?_⟩⟩
  · fin_cases i
    exact (hF k₁).symm
  · have h2 : UP.{u} fun A (c : Fin 1 → A) => IsOmega1 (c 0) := by unfold IsOmega1; prove_up
    exact (h2.map_iff F.toElementaryEmbedding ![k₁]).2 hk₁

end DerivedModel
