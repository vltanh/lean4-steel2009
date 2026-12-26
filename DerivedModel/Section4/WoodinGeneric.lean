module

public import DerivedModel.Section4.WoodinMeasures
public import DerivedModel.Section4.WoodinReduction

/-!
# The generic ultrapower in the proof of Woodin's theorem

Let `J` be generic for the countable stationary tower at a Woodin cardinal `δ`, and let
`j : V → N = Ult(V, J)` be the generic embedding. The proof of Theorem 4.1 of J. R. Steel, *The
derived model theorem*, compares sequences of `V[J]` with values in `V` with the sequences of `N`
that are their pointwise images.

* `PIm x₀ X`: the sequence `X ∈ N` is the pointwise image `n ↦ j(x₀(n))` of the sequence
  `x₀ ∈ V[J]`. `exists_pim`: it exists for all `x₀`, since `N` is closed under `ω`-sequences.
  `exists_pim_of`: a sequence of `N` with values in the range of `j` is a pointwise image.
  `PIm.rst`: finite restrictions.
* `preT α δ b e T`: the tree of the pairs `(s, t)` on `α × δ` with `(b ∘ s, e ∘ t) ∈ T`.
* `GoodT κ α δ S T a`: each `x ∈ p[T]` with values in `a` has a countably complete tower of elements
  of `S ∩ a` that concentrates on `T_x`.
* `goodT_image`: the claim in the proof of Theorem 4.1. The set `j''(α ∪ meas_κ(κ))` has this
  property in `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.Generic

namespace DerivedModel

universe u

/-! ### Pointwise images of sequences -/

section Images

variable {V : Type u} [L.Structure V] [IsZFC V] {δ A B W : V} {hl : IsLim δ}
  {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- The sequence `X` of the ultrapower is the pointwise image under `j` of the sequence `x₀` of
`V[J]`. -/
def PIm (π : (J.uf (.countable hl)).Ult → J.Ext) (x₀ : J.Ext) (X : (J.uf (.countable hl)).Ult) :
    Prop :=
  ∀ k v, k ∈ (omega : V) → app x₀ (J.chkEmb k) = J.chkEmb v →
    app (π X) (J.chkEmb k) = π ((J.uf (.countable hl)).j v)

/-- The natural numbers of the ultrapower are the `j(k)`. -/
theorem exists_nat_ult (hπ : J.IsCollapse (.countable hl) π) {n : (J.uf (.countable hl)).Ult}
    (hn : n ∈ (omega : (J.uf (.countable hl)).Ult)) :
    ∃ k, k ∈ (omega : V) ∧ n = (J.uf (.countable hl)).j k := by
  obtain ⟨k, hk, h1⟩ := J.chkEmb.exists_omega (hπ.emb.mem_omega_iff.2 hn)
  exact ⟨k, hk, hπ.emb.eq_iff.1 (h1.trans (hπ.j_omega hk).symm)⟩

/-- A sequence of `V[J]` with values in `A ∈ V` has a pointwise image in the ultrapower. -/
theorem exists_pim (hδ : HasStrongEmb δ) (hπ : J.IsCollapse (.countable hl) π) {x₀ : J.Ext}
    (hx : IsFunc x₀ omega (J.chkEmb A)) :
    ∃ X, IsFunc X omega ((J.uf (.countable hl)).j A) ∧ PIm π x₀ X := by
  obtain ⟨c, hc, hc'⟩ := hπ.exists_jmap A
  have h1 : IsFn (cmp c x₀) omega := isFn_cmpS hx
  have h2 : ∀ n, n ∈ (omega : J.Ext) → ∃ y, y ∈ A ∧
      app (cmp c x₀) n = π ((J.uf (.countable hl)).j y) := fun n hn => by
    obtain ⟨y, hy, h3⟩ := J.chkEmb.mem_map.1 (hx.app_mem hn)
    exact ⟨y, hy, by rw [app_cmpS hx hn, h3, hc' y hy]⟩
  obtain ⟨X, hX⟩ := hπ.exists_eq_of_isFn hl hδ h1 fun n hn => by
    obtain ⟨y, -, h3⟩ := h2 n hn; exact ⟨_, h3.symm⟩
  refine ⟨X, ?_, fun k v hk hv => ?_⟩
  · rw [← hπ.emb.isFunc_iff, hπ.emb.map_omega, hπ.emb_apply, hX]
    refine h1.isFunc fun n hn => ?_
    obtain ⟨y, hy, h4⟩ := h2 n hn
    rw [h4]; exact hπ.mem_j.2 hy
  · have hk' := J.chkEmb.mem_omega_iff.2 hk
    have hv' := hx.app_mem hk'
    rw [hv, J.chkEmb.mem_iff] at hv'
    rw [hX, app_cmpS hx hk', hv, hc' v hv']

/-- A sequence of the ultrapower with values `j(y)`, `y ∈ A`, is a pointwise image. -/
theorem exists_pim_of (hπ : J.IsCollapse (.countable hl) π) {X : (J.uf (.countable hl)).Ult}
    (h : ∀ k, k ∈ (omega : V) → ∃ y, y ∈ A ∧ app X ((J.uf (.countable hl)).j k) =
      (J.uf (.countable hl)).j y) : ∃ x₀, IsFunc x₀ omega (J.chkEmb A) ∧ PIm π x₀ X := by
  obtain ⟨c, hc, hc'⟩ := hπ.exists_jmap A
  have hv : ∀ k, k ∈ (omega : V) → ∃ y, y ∈ A ∧
      app (π X) (J.chkEmb k) = π ((J.uf (.countable hl)).j y) := fun k hk => by
    obtain ⟨y, hy, h1⟩ := h k hk
    exact ⟨y, hy, by rw [← h1, ← hπ.emb_apply (app X _), hπ.emb.map_app, hπ.emb_apply,
      hπ.emb_apply, hπ.j_omega hk]⟩
  obtain ⟨x₀, hx, h1⟩ := exists_fn (R := fun n y => y ∈ J.chkEmb A ∧ app (π X) n = app c y) omega
    fun n hn => by
      obtain ⟨k, hk, rfl⟩ := J.chkEmb.exists_omega hn
      obtain ⟨y, hy, h2⟩ := hv k hk
      exact ⟨_, J.chkEmb.mem_iff.2 hy, by rw [h2, hc' y hy]⟩
  refine ⟨x₀, hx.isFunc fun n hn => (h1 n hn).1, fun k v hk h2 => ?_⟩
  obtain ⟨h3, h4⟩ := h1 _ (J.chkEmb.mem_omega_iff.2 hk)
  rw [h2, J.chkEmb.mem_iff] at h3
  rw [h4, h2, hc' v h3]

/-- Finite restrictions of a sequence of `V[J]` and of its pointwise image. -/
theorem PIm.rst (hπ : J.IsCollapse (.countable hl) π) {x₀ : J.Ext}
    {X : (J.uf (.countable hl)).Ult} {B' : (J.uf (.countable hl)).Ult} (h : PIm π x₀ X)
    (hx : IsFunc x₀ omega (J.chkEmb A)) (hX : IsFunc X omega B') {k : V} (hk : k ∈ (omega : V)) :
    ∃ s, IsFunc s k A ∧ SetModel.rst x₀ (J.chkEmb k) = J.chkEmb s ∧
      SetModel.rst X ((J.uf (.countable hl)).j k) = (J.uf (.countable hl)).j s := by
  have hk' := J.chkEmb.mem_omega_iff.2 hk
  have hns := mem_omega_subset hk'
  have h1 := hx.rst hns
  obtain ⟨s, hs⟩ : ∃ s, SetModel.rst x₀ (J.chkEmb k) = J.chkEmb s := by
    have h2 : SetModel.rst x₀ (J.chkEmb k) ∈ J.chkEmb (FinSeq A) := by
      rw [J.chkEmb.map_FinSeq]; exact mem_FinSeq.2 ⟨_, hk', h1⟩
    obtain ⟨s, -, hs⟩ := J.chkEmb.mem_map.1 h2
    exact ⟨s, hs⟩
  have hs' : IsFunc s k A := J.chkEmb.isFunc_iff.1 (hs ▸ h1)
  refine ⟨s, hs', hs, ?_⟩
  have hπX : IsFunc (π X) omega (π B') := by
    have := hπ.emb.isFunc_iff.2 hX; rwa [hπ.emb.map_omega] at this
  have h3 : π ((J.uf (.countable hl)).j s) = SetModel.rst (π X) (J.chkEmb k) :=
    hπ.j_fin hk hs' (hπX.rst hns).isFn fun i hi => by
      have hi' := J.chkEmb.mem_iff.2 hi
      rw [hπX.app_rst hns hi']
      refine h i _ (isOrd_omega.trans hi hk) ?_
      rw [J.chkEmb.map_app, ← hs, hx.app_rst hns hi']
  refine hπ.emb.eq_iff.1 ?_
  rw [hπ.emb.map_rst, hπ.emb_apply, hπ.emb_apply, hπ.emb_apply, hπ.j_omega hk, h3]

end Images

/-! ### The tree on ordinals -/

/-- The tree of the pairs `(s, t) ∈ α^n × δ^n` with `(b ∘ s, e ∘ t) ∈ T`. -/
noncomputable def preT {V : Type u} [L.Structure V] [IsZF V] (α δ b e T : V) : V :=
  sep (prod (FinSeq α) (FinSeq δ)) fun p => dom (pfst p) = dom (psnd p) ∧
    opair (cmp b (pfst p)) (cmp e (psnd p)) ∈ T

/-- Each `x ∈ p[T]` with values in `a` has a countably complete tower of elements of `S ∩ a` that
concentrates on `T_x`. -/
def GoodT {V : Type u} [L.Structure V] [IsZF V] (κ α δ S T a : V) : Prop :=
  ∀ x, IsFunc x omega α → (∀ n, n ∈ (omega : V) → app x n ∈ a) → x ∈ projM T α δ →
    ∃ t, CTw κ T S x t ∧ ∀ n, n ∈ (omega : V) → app t n ∈ a

theorem UP.goodT : UP.{u} fun M (c : Fin 6 → M) =>
    GoodT (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by unfold GoodT; prove_up

section Tree

variable {V : Type u} [L.Structure V] [IsZF V] {α δ b e T Y Z s t : V}

theorem opair_mem_preT : opair s t ∈ preT α δ b e T ↔ (s ∈ FinSeq α ∧ t ∈ FinSeq δ) ∧
    dom s = dom t ∧ opair (cmp b s) (cmp e t) ∈ T := by
  rw [preT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem isTr_preT (hT : IsTr Y Z T) : IsTr α δ (preT α δ b e T) := by
  refine ⟨fun z hz => ?_, fun s t k h hk => ?_⟩
  · obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := opair_mem_preT.1 hz
    exact ⟨dom s, dom_mem_omega h1, s, t, isFunc_of_mem_FinSeq h1, h3 ▸ isFunc_of_mem_FinSeq h2,
      rfl⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := opair_mem_preT.1 h
    refine opair_mem_preT.2 ⟨⟨rst_mem_FinSeq_of_mem_omega h1 hk, rst_mem_FinSeq_of_mem_omega h2 hk⟩,
      ?_, ?_⟩
    · have key : ∀ {X u : V}, u ∈ FinSeq X → dom (rst u k) = dom u ∩ k := fun {X u} hu => by
        have hf := isFunc_of_mem_FinSeq hu
        have h5 : rst u k = rst u (dom u ∩ k) := by
          rw [← rst_rst_inter, hf.rst_self]
        rw [h5]; exact (hf.rst fun i hi => (mem_inter.1 hi).1).isFn.dom_eq
      rw [key h1, key h2, h3]
    · rw [← WT.rst_cmp_FinSeq h1 hk, ← WT.rst_cmp_FinSeq h2 hk]; exact hT.rst_mem h4 hk

end Tree

/-! ### Limit ordinals below a cardinal -/

theorem WT.exists_sup {V : Type u} [L.Structure V] [IsZF V] {δ α β : V} (hδ : IsOrd δ)
    (hα : α ∈ δ) (hβ : β ∈ δ) : ∃ m, m ∈ δ ∧ α ⊆ m ∧ β ⊆ m := by
  rcases (hδ.mem hα).mem_or_subset (hδ.mem hβ) with h | h
  · exact ⟨β, hβ, (hδ.mem hβ).1 α h, Subset.refl _⟩
  · exact ⟨α, hα, Subset.refl _, h⟩

/-- Below a cardinal `δ` with the properties `SmallCard` there are limit ordinals above two given
ordinals and above `ω`. -/
theorem WT.exists_lim {V : Type u} [L.Structure V] [IsZFC V] {δ α β : V} (hδ : SmallCard δ)
    (hω : omega ∈ δ) (hα : α ∈ δ) (hβ : β ∈ δ) :
    ∃ l, l ∈ δ ∧ IsLim l ∧ α ∈ l ∧ β ∈ l ∧ omega ∈ l := by
  obtain ⟨m, hm, h1, h2⟩ := WT.exists_sup hδ.isOrd hα hβ
  obtain ⟨m', hm', h3, h4⟩ := WT.exists_sup hδ.isOrd hm hω
  obtain ⟨l, hl, hlim, hml, -⟩ := hδ.exists_isLim hm'
  have key : ∀ γ, γ ∈ δ → γ ⊆ m' → γ ∈ l := fun γ hγ h =>
    ((hδ.isOrd.mem hγ).mem_or_subset hlim.1).resolve_right fun h' =>
      mem_irrefl m' (h _ (h' _ hml))
  exact ⟨l, hl, hlim, key α hα (Subset.trans h1 h3), key β hβ (Subset.trans h2 h3), key _ hω h4⟩

section Claim

variable {V : Type u} [L.Structure V] [IsZFC V] {δ α κ T U Z : V} {hl : IsLim δ}
  {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- Branches of a tree on `α × B` are sent to branches of the image of the tree. -/
theorem PIm.opair_rst_mem {B : V} (hπ : J.IsCollapse (.countable hl) π) {x₀ f₀ : J.Ext}
    {X F A' B' : (J.uf (.countable hl)).Ult} (hx : PIm π x₀ X) (hf : PIm π f₀ F)
    (hx₀ : IsFunc x₀ omega (J.chkEmb α)) (hf₀ : IsFunc f₀ omega (J.chkEmb B))
    (hX : IsFunc X omega A') (hF : IsFunc F omega B')
    (h : ∀ n, n ∈ (omega : J.Ext) → opair (SetModel.rst x₀ n) (SetModel.rst f₀ n) ∈ J.chkEmb T)
    {n : (J.uf (.countable hl)).Ult} (hn : n ∈ (omega : (J.uf (.countable hl)).Ult)) :
    opair (SetModel.rst X n) (SetModel.rst F n) ∈ (J.uf (.countable hl)).j T := by
  obtain ⟨k, hk, rfl⟩ := exists_nat_ult hπ hn
  obtain ⟨s, -, h1, h2⟩ := hx.rst hπ hx₀ hX hk
  obtain ⟨t, -, h3, h4⟩ := hf.rst hπ hf₀ hF hk
  have h5 := h _ (J.chkEmb.mem_omega_iff.2 hk)
  rw [h1, h3, ← J.chkEmb.map_opair, J.chkEmb.mem_iff] at h5
  rw [h2, h4]
  exact (up_j_iff (P := fun _ c => opair (c 0) (c 1) ∈ c 2) (by prove_up) (J.uf (.countable hl))
    ![s, t, T]).2 h5

/-- **The claim in the proof of Theorem 4.1.** Let `T` and `U` be trees on `α × δ` and `α × Z` with
disjoint projections in `V`, whose projections cover `α^ω` in `V[J]`. Let `κ` be `T`-reflecting in
`δ`, and let `a` be the set `j''D`, where `D` contains the `κ`-additive measures on `κ^{<ω}`. Then
in the generic ultrapower each `x ∈ p[j(T)]` with values in `a` has a countably complete tower of
elements of `a` that concentrates on `j(T)_x`. -/
theorem goodT_image (hδ : HasStrongEmb δ) (hπ : J.IsCollapse (.countable hl) π)
    (hT : IsTr α δ T) (hκ : κ ∈ δ) (hακ : α ⊆ κ)
    (hr : ∀ l, l ∈ δ → ∃ μ N j, StrongEmb T κ l μ N j)
    (hd : ∀ x, x ∈ projM T α δ → x ∉ projM U α Z)
    (hc : ∀ x, IsFunc x omega (J.chkEmb α) →
      x ∈ projM (J.chkEmb T) (J.chkEmb α) (J.chkEmb δ) ∨
        x ∈ projM (J.chkEmb U) (J.chkEmb α) (J.chkEmb Z))
    {D : V} (hD : meas κ κ ⊆ D) {a : (J.uf (.countable hl)).Ult}
    (ha : ∀ z, z ∈ π a ↔ ∃ y, y ∈ D ∧ z = π ((J.uf (.countable hl)).j y)) :
    GoodT ((J.uf (.countable hl)).j κ) ((J.uf (.countable hl)).j α) ((J.uf (.countable hl)).j δ)
      ((J.uf (.countable hl)).j (meas κ κ)) ((J.uf (.countable hl)).j T) a := by
  let K := J.uf (.countable hl)
  intro X hX hXa hXT
  obtain ⟨x₀, hx₀, hx⟩ := exists_pim_of (A := α) hπ (X := X) fun k hk => by
    have hk' : K.j k ∈ (omega : K.Ult) :=
      (up_j_iff (P := fun _ c => c 0 ∈ (omega : _)) (by prove_up) K ![k]).2 hk
    obtain ⟨y, -, h2⟩ := (ha _).1 (hπ.emb.mem_iff.2 (hXa _ hk'))
    have h3 : app X (K.j k) = K.j y := hπ.emb.eq_iff.1 h2
    have h4 := hX.app_mem hk'
    rw [h3] at h4
    exact ⟨y, (up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) K ![y, α]).1 h4, h3⟩
  rcases hc x₀ hx₀ with h | h
  · -- a branch of `T`
    obtain ⟨-, f₀, hf₀, h1⟩ := mem_projM.1 h
    obtain ⟨β, hβ, h2⟩ := J.exists_bound hδ hf₀
    have hf₁ : IsFunc f₀ omega (J.chkEmb β) := hf₀.isFn.isFunc h2
    obtain ⟨F, hF, hf⟩ := exists_pim hδ hπ hf₁
    -- the system of measures on `β`
    obtain ⟨l', hl', hlim, hβl, hκl, hω⟩ := WT.exists_lim hδ.1.smallCard hδ.1.2.1 hβ hκ
    obtain ⟨μ, N, j₀, hj⟩ := hr l' hl'
    have hE := sigSys_sig hj hlim (l := β) hω hβl (hlim.1.1 κ hκl) hT hακ
    set E := sig j₀ κ β
    have hE' : SigSys (K.j κ) (K.j β) (K.j κ) (K.j T) (K.j T) (K.j E) :=
      (up_j_iff (P := fun _ c => SigSys (c 0) (c 1) (c 0) (c 2) (c 2) (c 3)) (by prove_up) K
        ![κ, β, T, E]).2 hE
    have hES : ∀ u, u ∈ FinSeq (K.j β) → app (K.j E) u ∈ K.j (meas κ κ) :=
      (up_j_iff (P := fun _ c => ∀ u, u ∈ FinSeq (c 0) → app (c 1) u ∈ c 2) (by prove_up) K
        ![β, E, meas κ κ]).2 hE.1.compl
    refine ⟨twr (K.j E) F, hE'.cTw hF (fun n hn => hx.opair_rst_mem hπ hf hx₀ hf₁ hX hF h1 hn) hES,
      fun n hn => ?_⟩
    rw [app_twr hn]
    obtain ⟨k, hk, rfl⟩ := exists_nat_ult hπ hn
    obtain ⟨u, hu, -, h3⟩ := hf.rst hπ hf₁ hF hk
    rw [h3]
    have h4 : K.j (app E u) = app (K.j E) (K.j u) :=
      (up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) K ![app E u, E, u]).2 rfl
    rw [← hπ.emb.mem_iff]
    exact (ha _).2 ⟨app E u, hD _ (hE.1.compl u (mem_FinSeq.2 ⟨k, hk, hu⟩)), by rw [h4]; rfl⟩
  · -- a branch of `U`
    obtain ⟨-, g₀, hg₀, h1⟩ := mem_projM.1 h
    obtain ⟨G, hG, hg⟩ := exists_pim hδ hπ hg₀
    refine ((up_j_iff (P := fun _ c => ∀ x, x ∈ projM (c 0) (c 1) (c 2) →
      x ∉ projM (c 3) (c 1) (c 4)) (by prove_up) K ![T, α, δ, U, Z]).2 hd X hXT ?_).elim
    exact mem_projM.2 ⟨hX, G, hG, fun n hn => hx.opair_rst_mem hπ hg hx₀ hg₀ hX hG h1 hn⟩

end Claim
end DerivedModel
