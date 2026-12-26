module

public import DerivedModel.Section9.Theorem9_1Measure
public import DerivedModel.Section8.Remark8_4SDegrees

/-!
# The ultrafilters for the entries of the generic sequence

An entry is a pair `(u, D)` of a countable set `u` of ordinals below `Θ` and an `ω`-sequence `D` of
sets of reals. For a function `E` that gives an ordinal `E(s) < Θ` for each finite sequence `s` of
entries, and for a finite sequence `s`, a set `A` of entries is large if for almost all countable
`u ⊆ E(s)`, for almost all sequences `D` of degrees relative to `Y = ⟨E, ⟨s, u⟩⟩`, the pair `(u, D)`
is in `A`. The first quantifier is by the measure `Lg`, the second one by the ultrafilter `trf`.

* `entS θ`: the set of the entries.
* `entY E s u`: the set `⟨E, ⟨s, u⟩⟩`.
* `entU θ E`: the function that gives the ultrafilter for each finite sequence of entries.
* `IsStemFn θ E`: the ordinals `E(s)` admit the measure `Lg`, and for each `β < Θ`, for all
  sufficiently long `s`, almost all entries `e` satisfy `β < E(s ⌢ e)`.
* `isNodeUlt_entU`, `isOD_entU`: the sets `entU θ E s` are ultrafilters, and the function is ordinal
  definable from `E`.
* `exists_isStemFn`: there is such a function `E`, if a function from the reals to `Θ` is unbounded.

For `cof(Θ) = ω` the function depends on the length of `s` only. Otherwise `E(s)` is above the
values of the given function at the odd parts of the elements of the first degrees `D(0)` of the
entries of `s`: these are countably many reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {θ E s v A e f : V}

/-- The set of the entries. -/
noncomputable def entS (θ : V) : V := prod (power θ) (funcs omega (power (Rl V)))

@[defn] protected theorem DT.entS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => entS (f c) := by
  unfold DerivedModel.entS; prove_def

@[defnu] protected theorem UT.entS {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => entS (f A c) := by unfold DerivedModel.entS; prove_up

/-- The set from which the degrees of the entry after `s` are defined. -/
noncomputable def entY (E s v : V) : V := opair E (opair s v)

@[defn] protected theorem DT.entY {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => entY (f c) (g c) (h c) := by unfold DerivedModel.entY; prove_def

@[defnu] protected theorem UT.entY {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UT fun A c => entY (f A c) (g A c) (h A c) := by unfold DerivedModel.entY; prove_up

/-- The ultrafilters for the entries. -/
noncomputable def entU (θ E : V) : V := lam (FinSeq (entS θ)) fun s => sep (power (entS θ)) fun A =>
  Lg (app E s) fun v => sep (funcs omega (𝔻 (entY E s v))) (fun D => opair v D ∈ A) ∈
    trf (𝔻 (entY E s v)) (cnU (entY E s v))

@[defn] protected theorem DT.entU {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => entU (f c) (g c) := by unfold DerivedModel.entU; prove_def

theorem mem_app_entU (hs : s ∈ FinSeq (entS θ)) : A ∈ app (entU θ E) s ↔ A ⊆ entS θ ∧
    Lg (app E s) fun v => sep (funcs omega (𝔻 (entY E s v))) (fun D => opair v D ∈ A) ∈
      trf (𝔻 (entY E s v)) (cnU (entY E s v)) := by
  rw [entU, app_lam hs, mem_sep, mem_power]

/-- The ordinals `E(s)` for the finite sequences of entries. -/
structure IsStemFn (θ E : V) : Prop where
  func : IsFunc E (FinSeq (entS θ)) θ
  ne : ∀ s, s ∈ FinSeq (entS θ) → ∃ a, a ∈ app E s
  lms : ∀ s, s ∈ FinSeq (entS θ) → ∃ b, IsLms (app E s) b
  unbdd : ∀ β, β ∈ θ → ∃ m, m ∈ (omega : V) ∧ ∀ s, s ∈ FinSeq (entS θ) → m ⊆ dom s → ∀ v, v ⊆ θ → ∀ Y,
    sep (funcs omega (𝔻 Y)) (fun D => β ∈ app E (snoc s (opair v D))) ∈ trf (𝔻 Y) (cnU Y)

/-- The sets `entU θ E s` are ultrafilters on the set of the entries. -/
theorem isNodeUlt_entU (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E)
    (hθ : IsTheta θ) (hE : IsStemFn θ E) : IsNodeUlt (entS θ) (entU θ E) := by
  sorry

/-- The function that gives the ultrafilters is ordinal definable from `E`. -/
theorem isOD_entU (hθ : IsTheta θ) : IsOD E (entU θ E) := by
  sorry

/-- **The function `E` exists**, if `Θ` is singular in the sense that a function from the reals to
`Θ` is unbounded. -/
theorem exists_isStemFn (h : AD V) (hdc : DCon (Rl V)) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E)
    (hθ : IsTheta θ) (hf : IsFunc f (Rl V) θ) (hfu : ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β) :
    ∃ E, IsStemFn θ E := by
  sorry

end DerivedModel
