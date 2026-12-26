module

public import DerivedModel.Section6.DefinableReals
public import SetModel.OrdinalDefinability.HOD

/-!
# A failure of generic absoluteness for the theory of `L(ℝ)`

Remark 6.6 of J. R. Steel, *The derived model theorem*, says about the generic absoluteness of the theory of `L(ℝ)`:
"This much generic absoluteness fails in `M_ω`". Here `M_ω` is the minimal mouse with infinitely many Woodin cardinals.

* `exists_sentence_not_absolute`: if every real is ordinal definable in `L(ℝ)`, then the theory of `L(ℝ)` changes in
  every extension by a homogeneous poset that has a new real.
* `remark6_6_fails`: the case of the posets `Col(ω, κ)`.

The sentence that changes its truth value is "every real is ordinal definable".
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- One sentence `φ` has the following property. If every real is ordinal definable in `L(ℝ)`, then `φ` is true in
`L(ℝ)`, and it is false in the `L(ℝ)` of every extension by a homogeneous poset that has a new real. -/
theorem exists_sentence_not_absolute : ∃ φ : L.BoundedFormula Empty 0,
    ∀ {V : Type u} [L.Structure V] [IsZFC V] [Countable V],
      (∀ x : classSub (InL (Rl V)), x ∈ Rl (classSub (InL (Rl V))) → IsOD ∅ x) →
      ∀ {ℙ : ForcingNotion V}, IsHomogP ℙ → ∀ G : Generic ℙ, (∃ x, x ∈ Rl G.Ext ∧ ∀ y, x ≠ G.chkEmb y) →
        φ.Realize Empty.elim (![] : Fin 0 → classSub (InL (Rl V))) ∧
          ¬ φ.Realize Empty.elim (![] : Fin 0 → classSub (InL (Rl G.Ext))) := by
  obtain ⟨φ, hφ⟩ : UP.{u} fun A (_ : Fin 0 → A) => ∀ x, x ∈ Rl A → IsOD ∅ x := by prove_up
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 4 → A) => IsDefAt (c 0) (c 1) (c 2) ∅ (c 3) := by prove_up
  refine ⟨φ, fun {V} _ _ _ hV {ℙ} hh G ⟨x, hx, hx'⟩ => ⟨(hφ ⟨_⟩ ![]).1 hV, fun h => ?_⟩⟩
  have h1 := (hφ ⟨classSub (InL (Rl G.Ext))⟩ ![]).2 h
  let e := InL.emb (Rl G.Ext)
  have hxL : InL (Rl G.Ext) x := (inL_self (Rl G.Ext)).mem hx
  let x₀ : classSub (InL (Rl G.Ext)) := ⟨x, hxL⟩
  obtain ⟨α, β, n, hα, hβ, hn, h2⟩ := h1 x₀ (e.mem_Rl_iff.1 hx)
  obtain ⟨α', hα'⟩ := G.exists_eq_chk_of_isOrd (e.isOrd_iff.2 hα)
  obtain ⟨β', hβ'⟩ := G.exists_eq_chk_of_isOrd (e.isOrd_iff.2 hβ)
  obtain ⟨n', hn'⟩ := G.exists_eq_chk_of_isOrd (e.isOrd_iff.2 (isOrd_of_mem_omega hn))
  have hQ : UP.{u} fun A (c : Fin 4 → A) => ∃ y, InL (Rl A) y ∧ RC (InL (Rl A)) χ ![c 1, c 2, c 3, y] ∧ c 0 ∈ y := by
    refine .ex (.and (by prove_up) (.and ?_ (by prove_up)))
    refine (UP.rC (N := fun A X z => InL X z) (by prove_up) χ (p := fun A _ => Rl A)
      (w := ![fun _ c => c 1, fun _ c => c 2, fun _ c => c 3, fun _ c => c 4]) (by prove_up) fun i => ?_).congr
        fun A c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
    fin_cases i <;> exact .var _
  have key : ∀ y : classSub (InL (Rl G.Ext)),
      RC (InL (Rl G.Ext)) χ ![G.chkEmb α', G.chkEmb β', G.chkEmb n', (y : G.Ext)] ↔ IsDefAt α β n ∅ y := fun y => by
    rw [hα', hβ', hn']
    have h3 := rC_iff χ ![α, β, n, y]
    rw [show (fun i => ((![α, β, n, y] : Fin 4 → classSub (InL (Rl G.Ext))) i : G.Ext)) =
      ![e α, e β, e n, (y : G.Ext)] from funext fun i => by fin_cases i <;> rfl] at h3
    exact h3.trans (hχ ⟨_⟩ ![α, β, n, y]).symm
  obtain ⟨y, hy⟩ := hh.exists_ground G hQ ![α', β', n'] (prod omega omega) (x := x) (fun z hz => by
      rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact (mem_Rl.1 hx).1 z hz) fun w _ => by
    change _ ↔ ∃ y, InL (Rl G.Ext) y ∧ RC (InL (Rl G.Ext)) χ ![G.chkEmb α', G.chkEmb β', G.chkEmb n', y] ∧
      G.chkEmb w ∈ y
    constructor
    · exact fun h3 => ⟨x, hxL, (key x₀).2 h2, h3⟩
    · rintro ⟨y, hy, h3, h4⟩
      have h5 := ((key ⟨y, hy⟩).1 h3).unique h2
      rwa [show y = x from congrArg Subtype.val h5] at h4
  exact hx' y hy

/-- **Remark 6.6** (`rem:6.6-fails`): "This much generic absoluteness fails in `M_ω`". The theorem takes one property of
`M_ω` as a hypothesis: every real is ordinal definable in `L(ℝ)`. This is a fact of inner model theory. The paper gives
no reason for its remark and does not name this property, and the property is not proved here. For every countable model
with it there is a sentence that is true in `L(ℝ)` and false in the `L(ℝ)` of the extensions by `Col(ω, κ)`, for all `κ`
with at least two elements. One sentence serves for all models. For countable `κ` the extension is the one by a Cohen
real.

The property `RealsSigHom l` of Remark 6.2 cannot replace the hypothesis. It does not exclude that there is a measurable
cardinal above `l`: by Remark 6.5 it is expected for mice in general. With such a cardinal the theory of `L(ℝ)` is
generically absolute (`remark6_6`). -/
theorem remark6_6_fails : ∃ φ : L.BoundedFormula Empty 0,
    ∀ {V : Type u} [L.Structure V] [IsZFC V] [Countable V],
      (∀ x : classSub (InL (Rl V)), x ∈ Rl (classSub (InL (Rl V))) → IsOD ∅ x) →
      ∀ {κ : V}, (∃ a b, a ∈ κ ∧ b ∈ κ ∧ a ≠ b) → ∀ G : Generic (colOm κ),
        φ.Realize Empty.elim (![] : Fin 0 → classSub (InL (Rl V))) ∧
          ¬ φ.Realize Empty.elim (![] : Fin 0 → classSub (InL (Rl G.Ext))) := by
  obtain ⟨φ, h⟩ := exists_sentence_not_absolute.{u}
  exact ⟨φ, fun hV κ h1 G => h hV (isHomogP_colOm κ) G (exists_new_real_colOm h1 G)⟩

end DerivedModel
