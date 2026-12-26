module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section7.Lemma7_4Star
public import DerivedModel.Section8.Remark8_4Inner

/-!
# The singular case of the reflection theorem: definitions

The case of Remark 8.4 in which all sets of reals are Suslin and `Θ` is singular is proved by a minimal
counterexample `V` and a model `N` of ZFC such that `V` is a derived model of `N`.

* `RflCtr φ V`: the model `V` is a counterexample for the `Σ₁` formula `φ`.
* `exists_minimal_rflCtr`: a counterexample such that no hereditarily countable set `P` gives a
  counterexample `L(P)`.
* `IsLimLimWoodin l`: `l` is a limit of limits of Woodin cardinals.
* `HomModel V`: a model `N` of ZFC with a limit `l` of limits of Woodin cardinals and a generic filter `H` on
  `Col(ω, <l)`, such that the elements of `ℝ*` are the reals of `V` and each set of reals of `V` is in `Hom*`.
* `wlow C`: the set of the sets of reals that are strictly below `C` in the Wadge order.
* `LeastFor φ X A`: some level `L_ζ(X)` satisfies `φ` at `A`, `X`, and no level over the sets below some `C ∈ X` does.
* `SealedLt l`: in all small extensions, the embeddings by the countable towers at the Woodin cardinals below `l` send
  `Hom_{<l}` to `Hom_{<l}` of the extension by the tower.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 15 to 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Counterexamples -/

/-- The model `V` of `AD⁺` and `V = L(P(ℝ))` in which every set of reals is Suslin is a counterexample to the
reflection theorem for the formula `φ`. -/
structure RflCtr (φ : L.BoundedFormula Empty 2) (V : Type u) [L.Structure V] [IsZF V] : Prop where
  adPlus : ADPlus V
  inL : ∀ x : V, InL (power (Rl V)) x
  sus : ∀ E : V, E ⊆ Rl V → IsSuslin E
  ctr : ∃ A : V, A ⊆ Rl V ∧ φ.Realize Empty.elim ![A, power (Rl V)] ∧ ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ

/-- **A minimal counterexample.** If there is a countable counterexample, then there is one, `W`, such that for no
hereditarily countable set `P` of `W` the class `L(P)` is a counterexample. One takes `P` such that `ω₁` of `L(P)` is
least. -/
theorem exists_minimal_rflCtr {φ : L.BoundedFormula Empty 2} {V : Type u} [L.Structure V] [IsZF V] [Countable V]
    (h : RflCtr φ V) : ∃ (W : Type u) (_ : L.Structure W) (_ : IsZF W) (_ : Countable W),
      RflCtr φ W ∧ ∀ P : W, IsHC P → ¬ RflCtr φ (classSub (InL P)) := by
  sorry

/-! ### The model with Woodin cardinals -/

/-- The ordinal `l` is a limit of limits of Woodin cardinals. -/
def IsLimLimWoodin {V : Type u} [L.Structure V] [IsZF V] (l : V) : Prop :=
  IsLim l ∧ ∀ α, α ∈ l → ∃ κ, κ ∈ l ∧ α ∈ κ ∧ IsLimWoodin κ

theorem IsLimLimWoodin.lim {V : Type u} [L.Structure V] [IsZF V] {l : V} (h : IsLimLimWoodin l) : IsLimWoodin l :=
  ⟨h.1, fun α hα =>
    let ⟨_, hκ, hακ, hκ'⟩ := h.2 α hα
    let ⟨δ, hδ, hαδ, hδ'⟩ := hκ'.2 α hακ
    ⟨δ, h.1.1.trans hδ hκ, hαδ, hδ'⟩⟩

/-- A symmetric collapse over a model `N` of ZFC such that `ℝ*` is the set of the reals of `V` and every set of reals
of `V` is in `Hom*`. The models `N[H]` and `V` are submodels of a model `U` with the same ordinals, and `U` is an
extension of `V` by a set forcing. -/
structure HomModel (V : Type u) [L.Structure V] [IsZF V] [Countable V] where
  /-- The model with Woodin cardinals. -/
  N : Type u
  [str : L.Structure N]
  [zfc : IsZFC N]
  [ctbl : Countable N]
  /-- The forcing notion for the outer model. -/
  ℙ : ForcingNotion V
  /-- The generic filter for the outer model. -/
  G : Generic ℙ
  /-- The limit of limits of Woodin cardinals. -/
  l : N
  limlim : IsLimLimWoodin l
  /-- The generic filter on the collapse. -/
  H : Generic (levyCol l)
  /-- The embedding of `N[H]`. -/
  f : EndEmb H.Ext G.Ext
  ord_f : ∀ α : G.Ext, IsOrd α → ∃ β, f β = α
  real_eq : f (Rstar H) = G.chkEmb (Rl V)
  level : CtblLevels (f.comp H.chkEmb) G.chkEmb l
  hom : ∀ B : V, B ⊆ Rl V → ∃ A, A ∈ Homstar H ∧ f A = G.chkEmb B

attribute [instance] HomModel.str HomModel.zfc HomModel.ctbl

theorem HomModel.lim {V : Type u} [L.Structure V] [IsZF V] [Countable V] (M : HomModel V) : IsLimWoodin M.l :=
  M.limlim.lim

/-! ### Initial segments of the Wadge order -/

section Low

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set of the sets of reals that are Wadge reducible to `C`, and to which `C` is not Wadge reducible. -/
noncomputable def wlow (C : V) : V := sep (power (Rl V)) fun B => WLe B C ∧ ¬ WLe C B

@[defn] protected theorem DT.wlow {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => wlow (f c) := by
  unfold DerivedModel.wlow; prove_def

theorem mem_wlow {B C : V} : B ∈ wlow C ↔ B ⊆ Rl V ∧ WLe B C ∧ ¬ WLe C B := by
  rw [wlow, mem_sep, mem_power]

end Low

/-! ### Levels over `Hom_{<l}`, and sealing -/

/-- Some level `L_ζ(X)` satisfies `φ` at `A` and `X`, and for no `C ∈ X` above `A` does a level over the set of the sets
below `C` satisfy `φ` at `A` and this set. -/
def LeastFor {V : Type u} [L.Structure V] [IsZF V] (φ : L.BoundedFormula Empty 2) (X A : V) : Prop :=
  A ∈ X ∧ (∃ ζ, IsOrd ζ ∧ RIn (Lv X ζ) φ ![A, X]) ∧
    ∀ C, C ∈ X → A ∈ wlow C → ∀ ζ, IsOrd ζ → ¬ RIn (Lv (wlow C) ζ) φ ![A, wlow C]

section Sealed

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N]

/-- In all extensions of `N` by forcing notions in `V_l`, the embedding by the countable tower at a Woodin cardinal
below `l` sends `Hom_{<l}` to `Hom_{<l}` of the extension by the tower. -/
def SealedLt (l : N) : Prop :=
  ∀ ℙ : ForcingNotion N, ℙ.P ∈ Vs l → ∀ (G : Generic ℙ) (δ : G.Ext) (hδ : IsLim δ), IsWoodin δ → δ ∈ G.chkEmb l →
    ∀ (J : Generic (towerQ δ hδ)) (π : (J.uf (.countable hδ)).Ult → J.Ext), J.IsCollapse (.countable hδ) π →
      towJ J π (HomLt (G.chkEmb l) omega) = HomLt (J.chkEmb (G.chkEmb l)) omega

end Sealed

end DerivedModel
