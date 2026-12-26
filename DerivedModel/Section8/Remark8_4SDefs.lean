module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section7.Lemma7_4Sharp
public import DerivedModel.Section8.Remark8_4Inner

/-!
# The singular case of the reflection theorem: definitions

The case of Remark 8.4 in which all sets of reals are Suslin and `Θ` is singular is proved by a minimal
counterexample `V` and a model `N` of ZFC such that `V` is a derived model of `N`.

* `RflCtr φ V`: the model `V` is a counterexample for the `Σ₁` formula `φ`.
* `IsLimLimWoodin l`: `l` is a limit of limits of Woodin cardinals.
* `HomModel V`: a model `N` of ZFC with a limit `l` of limits of Woodin cardinals and a generic filter `H` on
  `Col(ω, <l)`, such that the elements of `ℝ*` are the reals of `V` and each set of reals of `V` is in `Hom*`.
* `LeastFor φ X A`: some level `L_ζ(X)` satisfies `φ` at `A`, `X`, and no level over the sets below some `C ∈ X` does.
* `SealedLt l`: in all small extensions, the embeddings by the countable towers at the Woodin cardinals below `l` send
  `Hom_{<l}` to `Hom_{<l}` of the extension by the tower.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 15 to 32 and Definition 30.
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

/-! ### The model with Woodin cardinals -/

/-- The ordinal `l` is a limit of limits of Woodin cardinals. -/
def IsLimLimWoodin {V : Type u} [L.Structure V] [IsZF V] (l : V) : Prop :=
  IsLim l ∧ ∀ α, α ∈ l → ∃ κ, κ ∈ l ∧ α ∈ κ ∧ IsLimWoodin κ

theorem IsLimLimWoodin.lim {V : Type u} [L.Structure V] [IsZF V] {l : V} (h : IsLimLimWoodin l) : IsLimWoodin l :=
  ⟨h.1, fun α hα =>
    let ⟨_, hκ, hακ, hκ'⟩ := h.2 α hα
    let ⟨δ, hδ, hαδ, hδ'⟩ := hκ'.2 α hακ
    ⟨δ, h.1.1.trans hδ hκ, hαδ, hδ'⟩⟩

/-- A limit of limits of Woodin cardinals remains one in the extensions by smaller posets. -/
theorem IsLimLimWoodin.chkEmb {V : Type u} [L.Structure V] [IsZFC V] {l : V} (hl : IsLimLimWoodin l)
    {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) : IsLimLimWoodin (G.chkEmb l) := by
  refine ⟨G.chkEmb.isLim_iff.2 hl.1, fun α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
  obtain ⟨β, hβ, h1⟩ := hℙ
  have hO := hl.1.1
  obtain ⟨κ, hκ, h2, h3⟩ := hl.2 _ (hO.union_mem hα hβ)
  have hsub : ∀ {γ}, γ ∈ l → γ ⊆ α ∪ β → γ ∈ κ := fun hγ h =>
    (hO.mem hγ).mem_of_subset_of_mem h3.1.1 h h2
  exact ⟨_, G.chkEmb.mem_iff.2 hκ, G.chkEmb.mem_iff.2 (hsub hα fun x hx => mem_union.2 (.inl hx)),
    h3.ext ⟨β, hsub hβ fun x hx => mem_union.2 (.inr hx), h1⟩ G⟩

/-- The elements of `V_l` have size less than `l`. -/
theorem sizeLt_of_mem_Vs_lim {V : Type u} [L.Structure V] [IsZFC V] {l X : V} (hl : IsLimWoodin l) (hX : X ∈ Vs l) :
    SizeLt X l := by
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hX
  obtain ⟨α, hα, h2⟩ := IsBeth.sizeLt_Vs hl.isBeth hξ
  exact ⟨α, hα, (leC_of_subset h1).trans h2⟩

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
  hom : ∀ B : V, B ⊆ Rl V → ∃ A, A ∈ Homstar H ∧ f A = G.chkEmb B

attribute [instance] HomModel.str HomModel.zfc HomModel.ctbl

theorem HomModel.lim {V : Type u} [L.Structure V] [IsZF V] [Countable V] (M : HomModel V) : IsLimWoodin M.l :=
  M.limlim.lim

/-- The levels of `N` below `l` are countable sets of `V`. Such a level is countable in an extension of `N` by a
restriction of the filter, where it has a code by reals, and these reals are elements of `V`. -/
theorem HomModel.level {V : Type u} [L.Structure V] [IsZF V] [Countable V] (M : HomModel V) :
    CtblLevels (M.f.comp M.H.chkEmb) M.G.chkEmb M.l := by
  have hl := M.lim
  refine ⟨hl.1, hl.omega_mem, fun ξ hξ => ?_⟩
  obtain ⟨β₀, hβ₀, h1⟩ := exists_isHC_levy hl (Vs_mem_Vs hl.1 hξ)
  obtain ⟨β, hβ, hβ₀β, -, K₁, h2⟩ := exists_later M.H hl.1.1 (hl.1.2.2 _ hβ₀) hξ
  obtain ⟨z, p, q, h4⟩ := exists_hCode (h1 β (hl.1.1.mem hβ) (hβ₀β _ (mem_succ.2 (.inr rfl))) K₁)
  have h5 := (h4.map h2.emb).map M.f
  have h6 : ∀ {z}, z ∈ Rl K₁.Ext → ∃ z', M.f (h2.emb z) = M.G.chkEmb z' := fun hz =>
    let ⟨z', _, hz'⟩ := M.G.chkEmb.mem_map.1 (M.real_eq ▸ M.f.mem_iff.2 ((h2.emb_mem_Rstar hl.1.1 hβ).2 hz))
    ⟨z', hz'⟩
  obtain ⟨z', hz⟩ := h6 h4.1.1
  obtain ⟨p', hp⟩ := h6 h4.1.2.1
  obtain ⟨q', hq⟩ := h6 h4.1.2.2
  rw [hz, hp, hq, h2.emb_chk] at h5
  obtain ⟨s, hs, h7⟩ := h5.exists_eq M.G.chkEmb
  exact ⟨s, (leC_of_subset (subset_tc _)).trans h7.isHC, hs⟩

/-! ### Initial segments of the Wadge order

The set `segW C` of the sets of reals strictly below `C` is one term in all models. -/

section Segment

variable {n : ℕ}

@[defn] protected theorem DT.segW {V : Type u} [L.Structure V] [IsZF V] {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => segW (f c) := by unfold DerivedModel.segW; prove_def

@[defnu] protected theorem UT.segW {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => segW (f A c) := by unfold DerivedModel.segW; prove_up

end Segment

/-! ### Levels over `Hom_{<l}`, and sealing -/

/-- Some level `L_ζ(X)` satisfies `φ` at `A` and `X`, and for no `C ∈ X` above `A` does a level over the set of the sets
below `C` satisfy `φ` at `A` and this set. -/
def LeastFor {V : Type u} [L.Structure V] [IsZF V] (φ : L.BoundedFormula Empty 2) (X A : V) : Prop :=
  A ∈ X ∧ (∃ ζ, IsOrd ζ ∧ RIn (Lv X ζ) φ ![A, X]) ∧
    ∀ C, C ∈ X → A ∈ segW C → ∀ ζ, IsOrd ζ → ¬ RIn (Lv (segW C) ζ) φ ![A, segW C]

section Sealed

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N]

/-- The set `Hom_{<l}` is **weakly sealed** (Steel, Trang, Definition 30): in all extensions of `N` by forcing notions
in `V_l`, the embedding by the countable tower at a Woodin cardinal below `l` sends `Hom_{<l}` to `Hom_{<l}` of the
extension by the tower. The case of the model `N` itself, which is clause (1) of the definition, is the case of a
trivial forcing notion (`SealedLt.tow`). -/
def SealedLt (l : N) : Prop :=
  ∀ ℙ : ForcingNotion N, ℙ.P ∈ Vs l → ∀ (G : Generic ℙ) (δ : G.Ext) (hδ : IsLim δ), IsWoodin δ → δ ∈ G.chkEmb l →
    ∀ (J : Generic (towerQ δ hδ)) (π : (J.uf (.countable hδ)).Ult → J.Ext), J.IsCollapse (.countable hδ) π →
      towJ J π (HomLt (G.chkEmb l) omega) = HomLt (J.chkEmb (G.chkEmb l)) omega

end Sealed

end DerivedModel
