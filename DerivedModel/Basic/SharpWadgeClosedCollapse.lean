module

public import DerivedModel.Basic.SharpWadgeClosedLos
public import SetModel.UniversallyBaire.Trees

/-!
# The collapse of an ultrapower in a larger model

Let `J` be an ultrafilter on `κ ∈ V` with choice functions (`Sharp.ChUlt`) that is a set of the larger model `M`,
and let the ultrapower be well-founded in the sense of `M`: for each set `F` of functions in `V`, a function in `M`
is a rank function for the membership of the ultrapower on `F`. Then the ultrapower is isomorphic to a transitive
class of `M` (`Sharp.ChUlt.exists_endEmb`), and the restriction to each set of `V` of the map `x ↦ π(j(x))` is in
`M`. The models can be ill-founded.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V M : Type u} [L.Structure V] [L.Structure M] [IsZF V] [IsZF M] {κ : V}

/-- The relation `{α < κ : f(α) ∈ g(α)} ∈ u`. -/
def URel (κ u f g : V) : Prop := sep κ (fun α => app f α ∈ app g α) ∈ u

@[defn] protected theorem _root_.SetModel.DP.sharpURel {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => URel (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold URel; prove_def

/-- The relation `{α < κ : f(α) = g(α)} ∈ u`. -/
def UEq (κ u f g : V) : Prop := sep κ (fun α => app f α = app g α) ∈ u

@[defn] protected theorem _root_.SetModel.DP.sharpUEq {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => UEq (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold UEq; prove_def

theorem map_uRel (i : EndEmb V M) {u : V} {f g : V} : URel (i κ) (i u) (i f) (i g) ↔ URel κ u f g := by
  rw [URel, URel, ← i.mem_iff, i.map_sep (P := fun α => app f α ∈ app g α)
    (P' := fun α => app (i f) α ∈ app (i g) α) fun w _ => by rw [← i.map_app, ← i.map_app, i.mem_iff] ]

namespace ChUlt

variable (J : ChUlt κ) (i : EndEmb V M) {u : M} {F F' f f' g : V} {c c' : M}

/-- The ultrafilter is the trace of the set `u` of the larger model, and the ultrapower is well-founded there. -/
structure IsIn (u : M) : Prop where
  mem_iff : ∀ X, X ⊆ κ → (X ∈ J.U ↔ i X ∈ u)
  rank : ∀ F : V, ∃ r : M, ∀ f g, f ∈ F → g ∈ F → URel (i κ) u (i f) (i g) → app r (i f) ∈ app r (i g)

variable {J i}

theorem IsIn.uRel_iff (h : J.IsIn i u) : URel (i κ) u (i f) (i g) ↔ J.Al fun α => app f α ∈ app g α := by
  rw [J.al_iff_sep, h.mem_iff _ fun α hα => ((mem_sep).1 hα).1, URel,
    i.map_sep (P := fun α => app f α ∈ app g α) (P' := fun α => app (i f) α ∈ app (i g) α) fun w _ => by
      rw [← i.map_app, ← i.map_app, i.mem_iff] ]

theorem IsIn.uEq_iff (h : J.IsIn i u) : UEq (i κ) u (i f) (i g) ↔ J.Al fun α => app f α = app g α := by
  rw [J.al_iff_sep, h.mem_iff _ fun α hα => ((mem_sep).1 hα).1, UEq,
    i.map_sep (P := fun α => app f α = app g α) (P' := fun α => app (i f) α = app (i g) α) fun w _ => by
      rw [← i.map_app, ← i.map_app, i.eq_iff] ]

/-- A nonempty definable set of functions has a minimal element. -/
theorem IsIn.exists_min (h : J.IsIn i u) {Q : M → Prop} (hf : f ∈ F) (hQ : Q (i f))
    (hQd : DP fun c : Fin 1 → M => Q (c 0) := by prove_def) :
    ∃ g, g ∈ F ∧ Q (i g) ∧ ∀ k, k ∈ F → (J.Al fun α => app k α ∈ app g α) → ¬ Q (i k) := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → M) → M}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQd hf
  obtain ⟨r, hr⟩ := h.rank F
  obtain ⟨y, hy, ⟨x, hx, h1, rfl⟩, h2⟩ := exists_minimal (x := repl (i F) fun x => app r x)
    (P := fun y => ∃ x, x ∈ i F ∧ Q x ∧ y = app r x) ⟨app r (i f), mem_repl_of_mem (i.mem_iff.2 hf), _,
      i.mem_iff.2 hf, hQ, rfl⟩
  obtain ⟨g, hg, rfl⟩ := i.mem_map.1 hx
  exact ⟨g, hg, h1, fun k hk hkg hQk => h2 _ (hr k g hk hg (h.uRel_iff.2 hkg))
    (mem_repl_of_mem (i.mem_iff.2 hk)) ⟨_, i.mem_iff.2 hk, hQk, rfl⟩⟩

variable (J) in
/-- Every function that is almost everywhere an element of a function in `F` is equal to one in `F` almost
everywhere. -/
def Cl (F : V) : Prop := ∀ f g, f ∈ F → (J.Al fun α => app g α ∈ app f α) →
  ∃ g', g' ∈ F ∧ J.Al fun α => app g α = app g' α

variable (J i) in
/-- The function `c` is the collapse of the membership of the ultrapower on `F`. -/
def IsCo (F : V) (c : M) : Prop := ∀ f, f ∈ F → ∀ z, z ∈ app c (i f) ↔
  ∃ g, g ∈ F ∧ (J.Al fun α => app g α ∈ app f α) ∧ z = app c (i g)

theorem IsIn.exists_isCo (h : J.IsIn i u) (F : V) : ∃ c, J.IsCo i F c := by
  obtain ⟨c, hc⟩ := exists_collapse (S := i F) (R := fun y x => URel (i κ) u y x) (by prove_def)
    fun B hB ⟨x, hx⟩ => by
      obtain ⟨f, hf, rfl⟩ := i.mem_map.1 (hB x hx)
      obtain ⟨g, hg, h1, h2⟩ := h.exists_min (Q := fun x => x ∈ B) hf hx
      refine ⟨_, h1, fun y hy hyg => ?_⟩
      obtain ⟨k, hk, rfl⟩ := i.mem_map.1 (hB y hy)
      exact h2 k hk (h.uRel_iff.1 hyg) hy
  refine ⟨c, fun f hf z => ?_⟩
  rw [hc _ (i.mem_iff.2 hf)]
  constructor
  · rintro ⟨y, hy, h1, rfl⟩
    obtain ⟨g, hg, rfl⟩ := i.mem_map.1 hy
    exact ⟨g, hg, h.uRel_iff.1 h1, rfl⟩
  · rintro ⟨g, hg, h1, rfl⟩
    exact ⟨_, i.mem_iff.2 hg, h.uRel_iff.2 h1, rfl⟩

/-- Two collapses agree at functions that are equal almost everywhere. -/
theorem IsIn.co_eq (h : J.IsIn i u) (hF : J.Cl F) (hF' : J.Cl F') (hc : J.IsCo i F c) (hc' : J.IsCo i F' c')
    (hf : f ∈ F) (hf' : f' ∈ F') (he : J.Al fun α => app f α = app f' α) : app c (i f) = app c' (i f') := by
  by_contra hcon
  obtain ⟨g, hg, ⟨y, hy, h1, h2⟩, h3⟩ := h.exists_min
    (Q := fun x => ∃ y, y ∈ i F' ∧ UEq (i κ) u x y ∧ app c x ≠ app c' y) hf
    ⟨_, i.mem_iff.2 hf', h.uEq_iff.2 he, hcon⟩
  obtain ⟨g', hg', rfl⟩ := i.mem_map.1 hy
  rw [h.uEq_iff] at h1
  have key : ∀ k k', k ∈ F → k' ∈ F' → (J.Al fun α => app k α ∈ app g α) →
      (J.Al fun α => app k α = app k' α) → app c (i k) = app c' (i k') := fun k k' hk hk' h4 h5 =>
    by_contra fun h6 => h3 k hk h4 ⟨_, i.mem_iff.2 hk', h.uEq_iff.2 h5, h6⟩
  refine h2 (SetModel.ext fun z => ?_)
  rw [hc g hg, hc' g' hg']
  constructor
  · rintro ⟨k, hk, h4, rfl⟩
    have h5 : J.Al fun α => app k α ∈ app g' α := (h4.and h1).mono fun _ _ h => h.2 ▸ h.1
    obtain ⟨k', hk', h6⟩ := hF' g' k hg' h5
    exact ⟨k', hk', (h5.and h6).mono fun _ _ h => h.2 ▸ h.1, key k k' hk hk' h4 h6⟩
  · rintro ⟨k', hk', h4, rfl⟩
    have h5 : J.Al fun α => app k' α ∈ app g α := (h4.and h1).mono fun _ _ h => h.2.symm ▸ h.1
    obtain ⟨k, hk, h6⟩ := hF g k' hg h5
    have h7 : J.Al fun α => app k α ∈ app g α := (h5.and h6).mono fun _ _ h => h.2 ▸ h.1
    exact ⟨k, hk, h7, (key k k' hk hk' h7 (h6.mono fun _ _ h => h.symm)).symm⟩

/-- Functions with the same value under collapses are equal almost everywhere. -/
theorem IsIn.eq_of_co (h : J.IsIn i u) (hF : J.Cl F) (hF' : J.Cl F') (hc : J.IsCo i F c) (hc' : J.IsCo i F' c')
    (hf : f ∈ F) (hf' : f' ∈ F') (he : app c (i f) = app c' (i f')) : J.Al fun α => app f α = app f' α := by
  by_contra hcon
  obtain ⟨g, hg, ⟨y, hy, h1, h2⟩, h3⟩ := h.exists_min
    (Q := fun x => ∃ y, y ∈ i F' ∧ app c x = app c' y ∧ ¬ UEq (i κ) u x y) hf
    ⟨_, i.mem_iff.2 hf', he, fun h1 => hcon (h.uEq_iff.1 h1)⟩
  obtain ⟨g', hg', rfl⟩ := i.mem_map.1 hy
  rw [h.uEq_iff] at h2
  have key : ∀ k k', k ∈ F → k' ∈ F' → (J.Al fun α => app k α ∈ app g α) →
      app c (i k) = app c' (i k') → J.Al fun α => app k α = app k' α := fun k k' hk hk' h4 h5 =>
    by_contra fun h6 => h3 k hk h4 ⟨_, i.mem_iff.2 hk', h5, fun h7 => h6 (h.uEq_iff.1 h7)⟩
  have h4 := (J.al_or (P := fun α => app g α = app g' α)).resolve_left h2
  have h5 : (J.Al fun α => ∃ z, z ∈ app g α ∧ z ∉ app g' α) ∨ J.Al fun α => ∃ z, z ∈ app g' α ∧ z ∉ app g α := by
    refine J.al_or.imp_right fun h5 => (h4.and h5).mono fun α _ h6 => ?_
    by_contra h7
    push Not at h7
    have h8 := h6.2
    push Not at h8
    exact h6.1 (SetModel.ext fun z => ⟨h8 z, h7 z⟩)
  rcases h5 with h5 | h5
  · obtain ⟨k₀, h6⟩ := J.exists_choice h5
    obtain ⟨k, hk, h7⟩ := hF g k₀ hg (h6.mono fun _ _ h => h.1)
    have h8 : J.Al fun α => app k α ∈ app g α := (h6.and h7).mono fun _ _ h => h.2 ▸ h.1.1
    have h9 := (hc g hg _).2 ⟨k, hk, h8, rfl⟩
    rw [h1, hc' g' hg'] at h9
    obtain ⟨k', hk', h10, h11⟩ := h9
    obtain ⟨α, -, h12⟩ := (((key k k' hk hk' h8 h11).and h10).and (h6.and h7)).exists
    exact h12.2.1.2 (h12.2.2.symm ▸ h12.1.1.symm ▸ h12.1.2)
  · obtain ⟨k₀, h6⟩ := J.exists_choice h5
    obtain ⟨k', hk', h7⟩ := hF' g' k₀ hg' (h6.mono fun _ _ h => h.1)
    have h8 : J.Al fun α => app k' α ∈ app g' α := (h6.and h7).mono fun _ _ h => h.2 ▸ h.1.1
    have h9 := (hc' g' hg' _).2 ⟨k', hk', h8, rfl⟩
    rw [← h1, hc g hg] at h9
    obtain ⟨k, hk, h10, h11⟩ := h9
    obtain ⟨α, -, h12⟩ := (((key k k' hk hk' h10 h11.symm).and h10).and (h6.and h7)).exists
    exact h12.2.1.2 (h12.2.2.symm ▸ h12.1.1 ▸ h12.1.2)

/-! ### The collapse of the ultrapower -/

variable (J) in
/-- The functions with values in a transitive set that contains `∅` are closed. -/
theorem cl_funcs {T : V} (hT : IsTrans T) (h0 : ∅ ∈ T) : J.Cl (funcs κ T) := fun f g hf hg => by
  classical
  obtain ⟨X, hX, h1⟩ := hg
  have hf' := mem_funcs.1 hf
  have hd : DT fun c : Fin 1 → V => if c 0 ∈ X then app g (c 0) else ∅ :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  refine ⟨lam κ fun α => if α ∈ X then app g α else ∅, mem_funcs.2 ((isFn_lam _ hd).isFunc fun α hα => ?_),
    X, hX, fun α hα => ?_⟩
  · rw [app_lam hα hd]
    split
    · exact hT _ (hf'.app_mem hα) _ (h1 α ‹_›)
    · exact h0
  · beta_reduce
    rw [app_lam (F := fun α => if α ∈ X then app g α else ∅) (J.sub X hX α hα) hd, ite_eq_left hα]

/-- The values of a function belong to a transitive set that contains a given set. -/
theorem exists_trans (f T : V) : ∃ S, IsTrans S ∧ ∅ ∈ S ∧ T ⊆ S ∧
    ∀ α, α ∈ κ → app f α ∈ S := by
  let S := tc (T ∪ (upair ∅ ∅ ∪ repl κ fun α => app f α))
  have h1 := subset_tc (T ∪ (upair ∅ ∅ ∪ repl κ fun α => app f α))
  exact ⟨S, isTrans_tc _, h1 _ (mem_union.2 (.inr (mem_union.2 (.inl (by simp))))),
    fun z hz => h1 z (mem_union.2 (.inl hz)),
    fun α hα => h1 _ (mem_union.2 (.inr (mem_union.2 (.inr (mem_repl_of_mem hα)))))⟩

/-- **The collapse of the ultrapower.** -/
theorem IsIn.exists_endEmb (h : J.IsIn i u) : ∃ π : EndEmb J.Ult M,
    ∀ T : V, ∃ c : M, ∀ x, x ∈ T → app c (i x) = π (J.j x) := by
  have hex : ∀ f : V, ∃ F c f', J.Cl F ∧ J.IsCo i F c ∧ f' ∈ F ∧ J.Al fun α => app f α = app f' α := fun f => by
    obtain ⟨S, hS, h0, -, h1⟩ := exists_trans (κ := κ) f ∅
    obtain ⟨c, hc⟩ := h.exists_isCo (funcs κ S)
    exact ⟨_, c, lam κ fun α => app f α, J.cl_funcs hS h0, hc,
      mem_funcs.2 ((isFn_lam _).isFunc fun α hα => by rw [app_lam hα]; exact h1 α hα),
      J.al_of fun α hα => by rw [app_lam hα]⟩
  choose F c r hF hc hr hre using hex
  have huniq : ∀ {F' f' c'} (f : V), J.Cl F' → J.IsCo i F' c' → f' ∈ F' → (J.Al fun α => app f α = app f' α) →
      app (c f) (i (r f)) = app c' (i f') := fun f hF' hc' hf' he =>
    h.co_eq (hF f) hF' (hc f) hc' (hr f) hf' (((hre f).and he).mono fun _ _ h => h.1.symm.trans h.2)
  let p : J.Ult → M := Quotient.lift (fun f => app (c f) (i (r f))) fun f g hfg =>
    huniq f (hF g) (hc g) (hr g) ((Al.and hfg (hre g)).mono fun _ _ h => h.1.trans h.2)
  have hp : ∀ f, p (J.cls f) = app (c f) (i (r f)) := fun _ => rfl
  have hmem : ∀ x y, p x ∈ p y ↔ x ∈ y := fun x y => by
    obtain ⟨f, rfl⟩ := J.cls_surjective x
    obtain ⟨g, rfl⟩ := J.cls_surjective y
    rw [cls_mem, hp, hp, hc g _ (hr g)]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      have h3 := h.eq_of_co (hF f) (hF g) (hc f) (hc g) (hr f) hk h2
      refine (((hre f).and (hre g)).and (h3.and h1)).mono fun α _ h => ?_
      rw [h.1.1, h.1.2, h.2.1]; exact h.2.2
    · intro h1
      obtain ⟨k, hk, h2⟩ := hF g _ f (hr g) (((hre g).and h1).mono fun _ _ h => h.1 ▸ h.2)
      refine ⟨k, hk, (((hre g).and h1).and h2).mono fun α _ h => ?_, huniq f (hF g) (hc g) hk h2⟩
      rw [← h.2, ← h.1.1]; exact h.1.2
  let π : EndEmb J.Ult M := ⟨p, hmem, fun x y hxy => SetModel.ext fun z => by rw [← hmem, ← hmem z y, hxy],
    fun x z hz => by
      obtain ⟨g, rfl⟩ := J.cls_surjective x
      rw [hp, hc g _ (hr g)] at hz
      obtain ⟨k, hk, -, rfl⟩ := hz
      exact ⟨J.cls k, (huniq k (hF g) (hc g) hk (J.al_of fun _ _ => rfl)).symm⟩⟩
  refine ⟨π, fun T => ?_⟩
  obtain ⟨S, hS, h0, hTS, -⟩ := exists_trans (κ := κ) ∅ T
  obtain ⟨d, hd⟩ := h.exists_isCo (funcs κ S)
  have hcst : ∀ x : V, i (prod κ (upair x x)) = prod (i κ) (upair (i x) (i x)) := fun x => by simp
  have hcst' : ∀ {x : V}, x ∈ S → (prod κ (upair x x)) ∈ funcs κ S ∧ ∀ α, α ∈ κ → app (prod κ (upair x x)) α = x := by
    intro x hx
    have h1 : prod κ (upair x x) = lam κ fun _ => x := SetModel.ext fun z => by
      rw [mem_lam, mem_prod]
      constructor
      · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, ha, by rw [show b = x by simpa using hb]⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, x, ha, by simp, rfl⟩
    rw [h1]
    exact ⟨mem_funcs.2 ((isFn_lam _).isFunc fun α hα => by rw [app_lam hα]; exact hx), fun α hα => app_lam hα⟩
  refine ⟨lam (i T) fun x => app d (prod (i κ) (upair x x)), fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hcst' (hTS x hx)
  rw [app_lam (i.mem_iff.2 hx), ← hcst]
  exact (huniq (lam κ fun _ => x) (J.cl_funcs hS h0) hd h1 (J.al_of fun α hα => by rw [app_lam hα, h2 α hα])).symm

end ChUlt

end Sharp

end DerivedModel
