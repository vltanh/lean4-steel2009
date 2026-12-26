module

public import DerivedModel.Basic.SharpWadgeClosedCollapse
public import DerivedModel.Section8.Remark8_4Level
public import SetModel.OrdinalDefinability.NoMeasure
public import SetModel.Forcing.BoxExtension

/-!
# Ultrafilters that are complete over `L(P)`

* `Sharp.IsCplUlt κ P u`: `u` is an ultrafilter on the ordinal `κ` for the subsets in `L(P)`, it contains no
  singleton, it is complete for the functions in `L(P)` and families indexed by `P` or by an ordinal below `κ`, and
  the ultrapower by the functions in `L(P)` is well-founded.
* `Sharp.IsCplUlt.map`: a transitive class with all ordinals gives such an ultrafilter to the larger model.
* `Sharp.IsCplUlt.false_of_definable`: let every set of `V` be in `L(P(ℝ))`, and let a larger model with the same
  ordinals contain such an ultrafilter on `κ` for `P(ℝ)`. Then `κ` is not definable in `V` without parameters. The
  ultrapower is isomorphic to `V`, so it gives an elementary embedding of `V` in `V` with critical point `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- **An ultrafilter that is complete over `L(P)`.** -/
def IsCplUlt (κ P u : V) : Prop :=
  IsOrd κ ∧ (∀ X Y : V, X ∈ u → Y ∈ u → X ∩ Y ∈ u) ∧
  (∀ X Y : V, X ∈ u → X ⊆ Y → Y ⊆ κ → InL P Y → Y ∈ u) ∧
  (∀ X : V, X ⊆ κ → InL P X → X ∈ u ∨ κ \ X ∈ u) ∧ (∅ : V) ∉ u ∧
  (∀ ξ : V, ξ ∈ κ → sep κ (fun α => α = ξ) ∉ u) ∧
  (∀ ρ f : V, ρ ∈ κ → InL P f → (∀ α, α ∈ κ → app f α ∈ ρ) → ∃ ξ, ξ ∈ ρ ∧ sep κ (fun α => app f α = ξ) ∈ u) ∧
  (∀ S : V, InL P S → (∀ α, α ∈ κ → ∃ B, B ∈ P ∧ B ∈ app S α) →
    ∃ B, B ∈ P ∧ sep κ (fun α => B ∈ app S α) ∈ u) ∧
  ∀ F : V, (∀ f, f ∈ F → InL P f) → ∃ r : V, ∀ f g, f ∈ F → g ∈ F → URel κ u f g → app r f ∈ app r g

@[defnu] protected theorem _root_.SetModel.UP.sharpURel {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => URel (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold URel; prove_up

@[defnu] protected theorem _root_.SetModel.UP.sharpIsCplUlt {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => IsCplUlt (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold IsCplUlt; prove_up

end Defs

variable {V M : Type u} [L.Structure V] [L.Structure M] [IsZF V] [IsZF M] {κ P u : V}

/-- A complete ultrafilter of a transitive class with all ordinals is one in the larger model. -/
theorem IsCplUlt.map (h : IsCplUlt κ P u) (e : EndEmb V M) (hO : ∀ α : M, IsOrd α → ∃ β, e β = α) :
    IsCplUlt (e κ) (e P) (e u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hL : ∀ {x : M}, InL (e P) x → ∃ y, InL P y ∧ x = e y := fun {x} hx => by
    obtain ⟨y, rfl⟩ := e.exists_of_inL hO hx
    exact ⟨y, (e.inL_iff hO).1 hx, rfl⟩
  refine ⟨e.isOrd_iff.2 h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX₀ hY₀
    obtain ⟨X, hX, rfl⟩ := e.mem_map.1 hX₀
    obtain ⟨Y, hY, rfl⟩ := e.mem_map.1 hY₀
    rw [← e.map_inter]; exact e.mem_iff.2 (h2 X Y hX hY)
  · intro X Y hX₀ hXY hY hY₀
    obtain ⟨X, hX, rfl⟩ := e.mem_map.1 hX₀
    obtain ⟨Y, hYL, rfl⟩ := hL hY₀
    exact e.mem_iff.2 (h3 X Y hX (e.subset_iff.1 hXY) (e.subset_iff.1 hY) hYL)
  · intro X hX hX₀
    obtain ⟨X, hXL, rfl⟩ := hL hX₀
    rw [← e.map_sdiff, e.mem_iff, e.mem_iff]
    exact h4 X (e.subset_iff.1 hX) hXL
  · rw [← e.map_empty, e.mem_iff]; exact h5
  · intro ξ hξ₀
    obtain ⟨ξ, hξ, rfl⟩ := e.mem_map.1 hξ₀
    rw [← e.map_sep (P := fun α => α = ξ) (P' := fun α => α = e ξ) fun w _ => e.eq_iff, e.mem_iff]
    exact h6 ξ hξ
  · intro ρ f hρ₀ hf₀ hfρ
    obtain ⟨ρ, hρ, rfl⟩ := e.mem_map.1 hρ₀
    obtain ⟨f, hf, rfl⟩ := hL hf₀
    obtain ⟨ξ, hξ, h10⟩ := h7 ρ f hρ hf fun α hα => by
      have := hfρ _ (e.mem_iff.2 hα)
      rwa [← e.map_app, e.mem_iff] at this
    refine ⟨e ξ, e.mem_iff.2 hξ, ?_⟩
    rw [← e.map_sep (P := fun α => app f α = ξ) (P' := fun α => app (e f) α = e ξ) fun w _ => by
      rw [← e.map_app, e.eq_iff], e.mem_iff]
    exact h10
  · intro S hS₀ hSP
    obtain ⟨S, hS, rfl⟩ := hL hS₀
    obtain ⟨B, hB, h10⟩ := h8 S hS fun α hα => by
      obtain ⟨B, hB₀, h10⟩ := hSP _ (e.mem_iff.2 hα)
      obtain ⟨B, hB, rfl⟩ := e.mem_map.1 hB₀
      rw [← e.map_app, e.mem_iff] at h10
      exact ⟨B, hB, h10⟩
    refine ⟨e B, e.mem_iff.2 hB, ?_⟩
    rw [← e.map_sep (P := fun α => B ∈ app S α) (P' := fun α => e B ∈ app (e S) α) fun w _ => by
      rw [← e.map_app, e.mem_iff], e.mem_iff]
    exact h10
  · intro F hF
    obtain ⟨β, hβ, h10⟩ := InL.exists_bound (X := e P) F
    obtain ⟨β, rfl⟩ := hO β hβ
    obtain ⟨r, hr⟩ := h9 (Lv P β) fun f hf => ⟨β, e.isOrd_iff.1 hβ, hf⟩
    have hF' : ∀ f, f ∈ F → ∃ g, g ∈ Lv P β ∧ f = e g := fun f hf => by
      have := h10 f hf (hF f hf)
      rw [← e.map_Lv] at this
      exact e.mem_map.1 this
    refine ⟨e r, fun f g hf₀ hg₀ hfg => ?_⟩
    obtain ⟨f, hf, rfl⟩ := hF' f hf₀
    obtain ⟨g, hg, rfl⟩ := hF' g hg₀
    rw [← e.map_app, ← e.map_app, e.mem_iff]
    exact hr f g hf hg ((map_uRel e).1 hfg)

namespace ChUlt

variable {J : ChUlt κ} {i : EndEmb V M} {v : M}

variable (J) in
/-- Every function that has its values in `T` almost everywhere is constant almost everywhere. -/
def Cst (T : V) : Prop := ∀ f, (J.Al fun α => app f α ∈ T) → ∃ t, t ∈ T ∧ J.Al fun α => app f α = t

theorem Cst.singleton (t : V) : J.Cst (upair t t) := fun _ hf => ⟨t, by simp, hf.mono fun _ _ h => by simpa using h⟩

theorem Cst.union {S T : V} (hS : J.Cst S) (hT : J.Cst T) : J.Cst (S ∪ T) := fun f hf => by
  rcases J.al_or (P := fun α => app f α ∈ S) with h | h
  · obtain ⟨t, ht, h1⟩ := hS f h
    exact ⟨t, mem_union.2 (.inl ht), h1⟩
  · obtain ⟨t, ht, h1⟩ := hT f ((hf.and h).mono fun _ _ h => (mem_union.1 h.1).resolve_left h.2)
    exact ⟨t, mem_union.2 (.inr ht), h1⟩

theorem j_mem {x y : V} : J.j x ∈ J.j y ↔ x ∈ y := by
  refine (cls_mem_j (f := lam κ fun _ => x)).trans ?_
  exact ⟨fun h => let ⟨α, hα, h1⟩ := h.exists; by rwa [app_lam hα] at h1, fun h => J.al_of fun α hα => by
    rwa [app_lam hα]⟩

variable {π : EndEmb J.Ult M} (hπ : ∀ T : V, ∃ c : M, ∀ x, x ∈ T → app c (i x) = π (J.j x))

include hπ in
/-- If the functions with values in the transitive set `T` are constant, then the embedding fixes the elements of
`T`. -/
theorem Cst.eq {T t : V} (hT : IsTrans T) (h : J.Cst T) (ht : t ∈ T) : π (J.j t) = i t := by
  obtain ⟨c, hc⟩ := hπ T
  by_contra hcon
  obtain ⟨y, hy, h1, h2⟩ := exists_minimal (x := i T) (P := fun x => app c x ≠ x)
    ⟨i t, i.mem_iff.2 ht, by rw [hc t ht]; exact hcon⟩
  obtain ⟨s, hs, rfl⟩ := i.mem_map.1 hy
  have ih : ∀ r, r ∈ s → π (J.j r) = i r := fun r hr => by
    have hrT := hT s hs r hr
    rw [← hc r hrT]
    exact not_not.1 (h2 (i r) (i.mem_iff.2 hr) (i.mem_iff.2 hrT))
  rw [hc s hs] at h1
  refine h1 (SetModel.ext fun z => ?_)
  rw [π.mem_map, i.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨f, rfl⟩ := J.cls_surjective w
    have h3 := cls_mem_j.1 hw
    obtain ⟨r, hr, h4⟩ := h f (h3.mono fun _ _ h => hT s hs _ h)
    have h5 : r ∈ s := let ⟨_, _, h5, h6⟩ := (h3.and h4).exists; h6 ▸ h5
    exact ⟨r, h5, by rw [cls_eq_j.2 h4, ih r h5]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨J.j r, j_mem.2 hr, (ih r hr).symm⟩

include hπ in
/-- The collapse of the ultrapower contains all ordinals. -/
theorem exists_ord (hO : ∀ α : M, IsOrd α → ∃ β, i β = α) {α : M} (hα : IsOrd α) : ∃ β, π β = α := by
  obtain ⟨β, rfl⟩ := hO α hα
  have hβ := i.isOrd_iff.1 hα
  have hj : ∀ {γ : V}, IsOrd γ → IsOrd (π (J.j γ)) := fun {γ} hγ =>
    π.isOrd_iff.2 ((J.up_j (p := fun _ c => IsOrd (c 0)) (by prove_up) ![γ]).2 hγ)
  obtain ⟨c, hc⟩ := hπ (succ β)
  have h1 : π (J.j β) ∉ i β := fun h => by
    have hβs := mem_succ.2 (.inr rfl : β ∈ β ∨ β = β)
    obtain ⟨y, hy, h1, h2⟩ := exists_minimal (x := i (succ β)) (P := fun x => app c x ∈ x)
      ⟨i β, i.mem_iff.2 hβs, by rwa [hc β hβs]⟩
    obtain ⟨γ, hγ, rfl⟩ := i.mem_map.1 hy
    rw [hc γ hγ] at h1
    obtain ⟨δ, hδ, h3⟩ := i.mem_map.1 h1
    have hδ' : δ ∈ succ β := hβ.succ.1 γ hγ δ hδ
    refine h2 (i δ) (i.mem_iff.2 hδ) (i.mem_iff.2 hδ') ?_
    rw [hc δ hδ', ← h3, π.mem_iff, j_mem]; exact hδ
  rcases (hj hβ).trichotomy hα with h2 | h2 | h2
  · exact (h1 h2).elim
  · exact ⟨_, h2⟩
  · obtain ⟨w, -, h3⟩ := π.mem_map.1 h2
    exact ⟨w, h3.symm⟩

end ChUlt

open ChUlt in
/-- An ultrafilter that is complete over `V = L(P(ℝ))` has choice functions, and the functions into `P(ℝ)` and into
the ordinals below `κ` are constant. -/
theorem IsCplUlt.exists_chUlt {i : EndEmb V M} (hO : ∀ α : M, IsOrd α → ∃ β, i β = α)
    (hL : ∀ x : V, InL (power (Rl V)) x) {v : M} (h : IsCplUlt (i κ) (i (power (Rl V))) v) :
    ∃ J : ChUlt κ, J.IsIn i v ∧ (∀ ξ, ξ ∈ κ → ¬ J.Al fun α => α = ξ) ∧ (∀ ρ, ρ ∈ κ → J.Cst ρ) ∧
      J.Cst (power (Rl V)) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hLi : ∀ x, InL (i (power (Rl V))) (i x) := fun x => (i.inL_iff hO).2 (hL x)
  -- completeness for the families indexed by the sets of reals
  have hP : ∀ S : V, (∀ α, α ∈ κ → ∃ B, B ∈ power (Rl V) ∧ B ∈ app S α) →
      ∃ B, B ∈ power (Rl V) ∧ i (sep κ fun α => B ∈ app S α) ∈ v := fun S hS => by
    obtain ⟨B, hB₀, h10⟩ := h8 (i S) (hLi S) fun α hα₀ => by
      obtain ⟨α, hα, rfl⟩ := i.mem_map.1 hα₀
      obtain ⟨B, hB, h10⟩ := hS α hα
      exact ⟨i B, i.mem_iff.2 hB, by rw [← i.map_app]; exact i.mem_iff.2 h10⟩
    obtain ⟨B, hB, rfl⟩ := i.mem_map.1 hB₀
    refine ⟨B, hB, ?_⟩
    rw [i.map_sep (P := fun α => B ∈ app S α) (P' := fun α => i B ∈ app (i S) α) fun w _ => by
      rw [← i.map_app, i.mem_iff] ]
    exact h10
  have hU : ∀ X Y, i X ∈ v → X ⊆ Y → Y ⊆ κ → i Y ∈ v := fun X Y hX hXY hY =>
    h3 _ _ hX (i.subset_iff.2 hXY) (i.subset_iff.2 hY) (hLi Y)
  let J : ChUlt κ :=
    { U := {X | X ⊆ κ ∧ i X ∈ v}
      sub := fun X hX => hX.1
      up := fun X Y hX hXY hY => ⟨hY, hU X Y hX.2 hXY hY⟩
      inter := fun X Y hX hY => ⟨fun z hz => hX.1 z (mem_inter.1 hz).1, by
        rw [i.map_inter]; exact h2 _ _ hX.2 hY.2⟩
      dich := fun X hX => (h4 (i X) (i.subset_iff.2 hX) (hLi X)).imp (fun h => ⟨hX, h⟩) fun h =>
        ⟨fun z hz => (mem_sdiff.1 hz).1, by rw [i.map_sdiff]; exact h⟩
      ne := fun h => h5 (by rw [← i.map_empty]; exact h.2)
      choice := fun S hS => by
        have hm : ∀ α B, B ∈ sep (power (Rl V)) (fun B => ∃ y, IsOD B y ∧ y ∈ app S α) ↔
            B ∈ power (Rl V) ∧ ∃ y, IsOD B y ∧ y ∈ app S α := fun α B => mem_sep
        obtain ⟨B, -, h10⟩ := hP (lam κ fun α => sep (power (Rl V)) fun B => ∃ y, IsOD B y ∧ y ∈ app S α)
          fun α hα => by
            obtain ⟨y, hy⟩ := hS α hα
            obtain ⟨B, hB, h11⟩ := exists_isOD_of_inL_power (hL y)
            exact ⟨B, mem_power.2 hB, by rw [app_lam hα]; exact (hm α B).2 ⟨mem_power.2 hB, y, h11, hy⟩⟩
        refine ⟨lam κ fun α => pick B fun y => y ∈ app S α, _, ⟨fun α hα => ((mem_sep).1 hα).1, h10⟩,
          fun α hα => ?_⟩
        obtain ⟨hα, h11⟩ := (mem_sep).1 hα
        rw [app_lam hα] at h11 ⊢
        exact (pick_spec (𝒜 := fun y => y ∈ app S α) ((hm α B).1 h11).2).1 }
  have hal : ∀ {Q : V → Prop}, (DP fun c : Fin 1 → V => Q (c 0)) → i (sep κ Q) ∈ v → J.Al Q := fun {Q} hQ h =>
    ⟨_, ⟨fun α hα => ((mem_sep hQ).1 hα).1, h⟩, fun α hα => ((mem_sep hQ).1 hα).2⟩
  refine ⟨J, ⟨fun X hX => ⟨fun h => h.2, fun h => ⟨hX, h⟩⟩, fun F => ?_⟩, fun ξ hξ h10 => ?_, fun ρ hρ f hf => ?_,
    fun f hf => ?_⟩
  · obtain ⟨r, hr⟩ := h9 (i F) fun f hf₀ => by
      obtain ⟨f, -, rfl⟩ := i.mem_map.1 hf₀
      exact hLi f
    exact ⟨r, fun f g hf hg => hr _ _ (i.mem_iff.2 hf) (i.mem_iff.2 hg)⟩
  · have h11 := (J.al_iff_sep.1 h10).2
    rw [i.map_sep (P := fun α => α = ξ) (P' := fun α => α = i ξ) fun w _ => i.eq_iff] at h11
    exact h6 _ (i.mem_iff.2 hξ) h11
  · obtain ⟨α₀, -, h10⟩ := hf.exists
    have hd : DT fun c : Fin 1 → V => if app f (c 0) ∈ ρ then app f (c 0) else app f α₀ :=
      .ite (by prove_def) (by prove_def) (by prove_def)
    let f' : V := lam κ fun α => if app f α ∈ ρ then app f α else app f α₀
    have hf' : ∀ α, α ∈ κ → app f' α = if app f α ∈ ρ then app f α else app f α₀ := fun α hα => app_lam hα hd
    obtain ⟨ξ, hξ₀, h11⟩ := h7 (i ρ) (i f') (i.mem_iff.2 hρ) (hLi f') fun α hα₀ => by
      obtain ⟨α, hα, rfl⟩ := i.mem_map.1 hα₀
      rw [← i.map_app, i.mem_iff, hf' α hα]
      split
      · assumption
      · exact h10
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hξ₀
    rw [← i.map_sep (P := fun α => app f' α = ξ) (P' := fun α => app (i f') α = i ξ) fun w _ => by
      rw [← i.map_app, i.eq_iff] ] at h11
    refine ⟨ξ, hξ, ((hal (by prove_def) h11).and hf).mono fun α hα h12 => ?_⟩
    have h13 := h12.1
    rwa [hf' α hα, ite_eq_left h12.2] at h13
  · have hd : DT fun c : Fin 1 → V => if app f (c 0) ∈ power (Rl V) then upair (app f (c 0)) (app f (c 0))
        else power (Rl V) := .ite (by prove_def) (by prove_def) (by prove_def)
    let S : V := lam κ fun α => if app f α ∈ power (Rl V) then upair (app f α) (app f α) else power (Rl V)
    have hS : ∀ α, α ∈ κ → app S α = if app f α ∈ power (Rl V) then upair (app f α) (app f α) else power (Rl V) :=
      fun α hα => app_lam hα hd
    obtain ⟨B, hB, h10⟩ := hP S fun α hα => by
      rw [hS α hα]
      split
      · exact ⟨_, ‹_›, by simp⟩
      · exact ⟨Rl V, mem_power.2 (Subset.refl _), mem_power.2 (Subset.refl _)⟩
    refine ⟨B, hB, ((hal (by prove_def) h10).and hf).mono fun α hα h11 => ?_⟩
    have h12 := h11.1
    rw [hS α hα, ite_eq_left h11.2, mem_upair, or_self] at h12
    exact h12.symm

open ChUlt in
/-- **The least element of the argument of A. Suzuki.** Let every set of `V` be in `L(P(ℝ))`, and let a larger model
with the same ordinals contain an ultrafilter on `κ` that is complete over `V`. Then `κ` is not definable in `V` by a
formula without parameters. -/
theorem IsCplUlt.false_of_definable {i : EndEmb V M} (hO : ∀ α : M, IsOrd α → ∃ β, i β = α)
    (hL : ∀ x : V, InL (power (Rl V)) x) {v : M} (h : IsCplUlt (i κ) (i (power (Rl V))) v)
    {Φ : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop} (hΦ : UP Φ) (h1 : Φ ⟨V⟩ ![κ])
    (h2 : ∀ x : V, Φ ⟨V⟩ ![x] → x = κ) : False := by
  have hκ : IsOrd κ := i.isOrd_iff.1 h.1
  obtain ⟨J, hJ, hne, hρ, hP⟩ := h.exists_chUlt hO hL
  obtain ⟨π, hπ⟩ := hJ.exists_endEmb
  have hO' : ∀ α : M, IsOrd α → ∃ β, π β = α := fun α hα => exists_ord hπ hO hα
  -- the embedding fixes the power set of the reals
  have hPπ : π (J.j (power (Rl V))) = i (power (Rl V)) := by
    obtain ⟨T, hT, hRT, g, hg, hg'⟩ := exists_trans_isImR (A := (∅ : V)) fun z hz => (notMem_empty z hz).elim
    have hRT' : Rl V ⊆ T := by
      have h3 : upair ∅ (Rl V) ∈ T := hT _ hRT _ (by unfold opair; simp)
      exact hT _ (hT _ h3 _ (by simp))
    have hTc : J.Cst T := fun f hf => by
      have hm : ∀ α x, x ∈ sep (Rl V) (fun x => app g x = app f α) ↔ x ∈ Rl V ∧ app g x = app f α :=
        fun α x => mem_sep
      obtain ⟨B, hB, h3⟩ := hP (lam κ fun α => sep (Rl V) fun x => app g x = app f α) (J.al_of fun α hα => by
        rw [app_lam hα]; exact mem_power.2 fun x hx => ((hm α x).1 hx).1)
      have h4 : J.Al fun α => ∃ x, x ∈ B ∧ x ∈ Rl V ∧ app g x = app f α := (hf.and h3).mono fun α hα h4 => by
        obtain ⟨x, hx, h5⟩ := hg' _ h4.1
        have h6 := h4.2
        rw [app_lam hα] at h6
        exact ⟨x, h6 ▸ (hm α x).2 ⟨hx, h5⟩, hx, h5⟩
      obtain ⟨α₀, -, x, hxB, hx, -⟩ := h4.exists
      refine ⟨app g x, hg.app_mem hx, h3.mono fun α hα h5 => ?_⟩
      rw [app_lam hα] at h5
      exact (((hm α x).1 (h5 ▸ hxB)).2).symm
    refine Cst.eq hπ (T := upair (power (Rl V)) (power (Rl V)) ∪ (power (Rl V) ∪ T)) (fun y hy w hw => ?_)
      ((Cst.singleton _).union (hP.union hTc)) (mem_union.2 (.inl (by simp)))
    rcases mem_union.1 hy with hy | hy
    · rw [mem_upair, or_self] at hy
      exact mem_union.2 (.inr (mem_union.2 (.inl (hy ▸ hw))))
    · refine mem_union.2 (.inr (mem_union.2 (.inr ?_)))
      rcases mem_union.1 hy with hy | hy
      · exact hRT' _ (mem_power.1 hy w hw)
      · exact hT y hy w hw
  -- the ultrapower is isomorphic to `V`
  have hLU : ∀ x : J.Ult, InL (J.j (power (Rl V))) x := by
    have h3 := (J.up_j (p := fun A c => ∀ x : A, InL (c 0) x) (by prove_up) ![power (Rl V)]).2 hL
    exact h3
  have hex : ∀ x : J.Ult, ∃ y : V, i y = π x := fun x => by
    obtain ⟨y, hy⟩ := i.exists_of_inL hO (X := power (Rl V)) (u := π x) (by
      rw [← hPπ]; exact (π.inL_iff hO').2 (hLU x))
    exact ⟨y, hy.symm⟩
  choose s hs using hex
  have hsm : ∀ x y, s x ∈ s y ↔ x ∈ y := fun x y => by rw [← i.mem_iff, hs, hs, π.mem_iff]
  let e : J.Ult ≃[L] V := equivOfMem (Equiv.ofBijective s ⟨fun x y hxy => π.inj (by rw [← hs, ← hs, hxy]),
    fun y => by
      obtain ⟨x, hx⟩ := π.exists_of_inL hO' (X := J.j (power (Rl V))) (u := i y) (by
        rw [hPπ]; exact (i.inL_iff hO).2 (hL y))
      exact ⟨x, i.inj (by rw [hs, hx])⟩⟩) hsm
  have hκπ : π (J.j κ) = i κ := by
    obtain ⟨φ, hφ⟩ := id hΦ
    have h3 : Φ ⟨V⟩ ![s (J.j κ)] := (hφ ⟨V⟩ _).2 (by
      have h4 := (hφ ⟨J.Ult⟩ _).1 ((J.up_j hΦ ![κ]).2 h1)
      have h5 := (realize_equiv e φ _).2 h4
      convert h5 using 2 with k
      fin_cases k; rfl)
    rw [← hs, h2 _ h3]
  -- the class of the identity is an ordinal below `κ`
  have h3 : π (J.cls (lam κ fun α => α)) ∈ i κ := by
    rw [← hκπ, π.mem_iff, cls_mem_j]
    exact J.al_of fun α hα => by rwa [app_lam hα]
  obtain ⟨η, hη, h4⟩ := i.mem_map.1 h3
  have h5 : π (J.j η) = i η := Cst.eq hπ (T := succ η) (hκ.mem hη).succ.1 ((hρ η hη).union (Cst.singleton η))
    (mem_succ.2 (.inr rfl))
  rw [← h5, π.eq_iff, cls_eq_j] at h4
  exact hne η hη (h4.mono fun α hα h6 => by rwa [app_lam hα] at h6)

end Sharp

end DerivedModel
