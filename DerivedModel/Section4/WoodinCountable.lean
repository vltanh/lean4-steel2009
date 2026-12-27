module

public import DerivedModel.Section3.ClosureExt
public import DerivedModel.Section4.WoodinGeneric
public import SetModel.UniversallyBaire.MissedSets

/-!
# Countable sets of measures for the points of a projection

The proof of Theorem 4.1 of J. R. Steel, *The derived model theorem*, from the claim on the generic
ultrapower, for trees on `Y × Z` with `|Y| < δ`.

* `WC.exists_code`: an enumeration of the pairs of natural numbers in which each pair has
  arbitrarily large indices. `WC.cl D E x`: the closure of `x ⊆ D` under a function `E` on the
  finite subsets of `D`; `WC.cl_mono`, `WC.cl_closed`, `WC.cl_leC`.
* `WT.oneT x`: a tree whose projection is `{x}`. `EndEmb.mem_projM_iff`: membership in the
  projection of a tree is absolute between a model of ZFC and an end extension.
* `map_preT`, `opair_rst_mem_preT`, `mem_projM_of_preT`: the trees `preT α δ b e T`.
* `WoodinData δ α Y Z Z' T U b e κ`: the data of the proof. `woodinData_of`, `exists_woodinData`:
  they exist for absolute complements `T` and `U`.
* `WoodinData.exists_countable`: for `α = ω` a countable set of `κ`-additive measures contains
  towers for all points of the projection. `WoodinData.exists_closure`: for arbitrary `α < δ` there
  is a function on the finite subsets of `α ∪ meas_κ(κ)` such that its countable closure points `a`
  contain towers for the points with values in `a`.
* `WoodinData.isWHTree`: weak homogeneity of `T`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.Generic

namespace DerivedModel

universe u

/-! ### Closures under functions on finite sets -/

namespace WC

variable {V : Type u} [L.Structure V] [IsZFC V] {δ D E x y z Y Z X : V}

/-- An enumeration of the pairs of natural numbers in which each pair has arbitrarily large
indices. -/
theorem exists_code : ∃ q : V, IsFunc q omega (prod omega omega) ∧ ∀ m k, m ∈ (omega : V) →
    k ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ m ⊆ i ∧ app q i = opair m k := by
  obtain ⟨j, hj, hj'⟩ : prod (prod omega omega) omega ≼ᶜ (omega : V) :=
    (prod_leC omega_prod_leC (.refl _)).trans omega_prod_leC
  obtain ⟨q, hq, h1⟩ := exists_fn (R := fun i v => v ∈ prod omega omega ∧
      ∀ v', v' ∈ prod omega omega → ∀ n, n ∈ (omega : V) → app j (opair v' n) = i → v = v') omega
    fun i _ => by
      by_cases h : ∃ v, v ∈ prod (omega : V) omega ∧ ∃ n, n ∈ (omega : V) ∧ app j (opair v n) = i
      · obtain ⟨v, hv, n, hn, rfl⟩ := h
        exact ⟨v, hv, fun v' hv' n' hn' h => (opair_inj.1 (hj' _ _ (opair_mem_prod.2 ⟨hv, hn⟩)
          (opair_mem_prod.2 ⟨hv', hn'⟩) h.symm)).1⟩
      · exact ⟨opair ∅ ∅, opair_mem_prod.2 ⟨empty_mem_omega, empty_mem_omega⟩,
          fun v hv n hn h' => (h ⟨v, hv, n, hn, h'⟩).elim⟩
  refine ⟨q, hq.isFunc fun i hi => (h1 i hi).1, fun m k hm hk => ?_⟩
  have hv : opair m k ∈ prod (omega : V) omega := opair_mem_prod.2 ⟨hm, hk⟩
  have hi : ∀ n, n ∈ (omega : V) → app j (opair (opair m k) n) ∈ (omega : V) := fun n hn =>
    hj.app_mem (opair_mem_prod.2 ⟨hv, hn⟩)
  by_contra hcon
  refine not_omega_leC_of_mem_fins (self_mem_fins hm) (leC_of
    (F := fun n => app j (opair (opair m k) n)) (fun n hn => ?_) fun n n' hn hn' h => ?_)
  · refine ((isOrd_of_mem_omega (hi n hn)).mem_or_subset (isOrd_of_mem_omega hm)).resolve_right
      fun h => hcon ⟨_, hi n hn, h, ((h1 _ (hi n hn)).2 _ hv n hn rfl)⟩
  · exact (opair_inj.1 (hj' _ _ (opair_mem_prod.2 ⟨hv, hn⟩) (opair_mem_prod.2 ⟨hv, hn'⟩) h)).2

/-- The closure of a subset `x` of `D` under a function `E` on the finite subsets of `D`. -/
noncomputable def cl (D E x : V) : V :=
  sep D fun z => ∀ a, a ⊆ D → ClosedUnder E a → x ⊆ a → z ∈ a

@[defn] protected theorem DT.cl {n : ℕ} {f₁ f₂ f₃ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => cl (f₁ c) (f₂ c) (f₃ c) := by
  unfold cl; prove_def

theorem mem_cl : z ∈ cl D E x ↔ z ∈ D ∧ ∀ a, a ⊆ D → ClosedUnder E a → x ⊆ a → z ∈ a := mem_sep

theorem cl_subset : cl D E x ⊆ D := fun _ hz => (mem_cl.1 hz).1

theorem subset_cl (hx : x ⊆ D) : x ⊆ cl D E x := fun z hz =>
  mem_cl.2 ⟨hx z hz, fun _ _ _ h => h z hz⟩

theorem cl_mono (h : x ⊆ y) : cl D E x ⊆ cl D E y := fun _ hz =>
  mem_cl.2 ⟨(mem_cl.1 hz).1, fun a ha hE hy => (mem_cl.1 hz).2 a ha hE (Subset.trans h hy)⟩

theorem cl_closed (hE : IsFunc E (fins D) (fins D)) : ClosedUnder E (cl D E x) := fun s hs z hz =>
  mem_cl.2 ⟨fins_subset (hE.app_mem (fins_mono cl_subset s hs)) z hz, fun a ha haE hxa =>
    haE s (fins_mono (fun _ hw => (mem_cl.1 hw).2 a ha haE hxa) s hs) z hz⟩

/-- The closure of a finite set is countable. -/
theorem cl_leC (hl : IsLim δ) (hD : D ∈ Vs δ) (hE : IsFunc E (fins D) (fins D))
    (hx : x ∈ fins D) : cl D E x ≼ᶜ omega := by
  obtain ⟨h1, h2⟩ := countable_subsets_mem_condQ hl hD
  have h3 := (mem_condQ.1 h1).2.1
  have hE' : IsFunc (lam (fins D) fun s => app E s ∪ x) (fins D) (fins D) :=
    isFunc_lam fun s hs => union_mem_fins (hE.app_mem hs) hx
  obtain ⟨a, ha, h4⟩ := h3 _ (by rw [h2]; exact hE')
  obtain ⟨h5, h6⟩ := (mem_sep).1 ha
  have h5 := mem_power.1 h5
  have h7 : ∀ s, s ∈ fins a → app E s ∪ x ⊆ a := fun s hs => by
    have := h4 s hs; rwa [app_lam (fins_mono h5 s hs)] at this
  refine (leC_of_subset fun z hz => (mem_cl.1 hz).2 a h5 (fun s hs z hz =>
    h7 s hs z (mem_union.2 (.inl hz))) fun z hz => ?_).trans h6
  exact h7 ∅ (empty_mem_fins a) z (mem_union.2 (.inr hz))

end WC
/-! ### The data of the proof -/

section Data

theorem WT.funcs_leC {V : Type u} [L.Structure V] [IsZF V] {X A B : V} (h : A ≼ᶜ B) :
    funcs X A ≼ᶜ funcs X B := by
  obtain ⟨f, hf, hf'⟩ := h
  refine leC_of (F := fun x => cmp f x) (fun x hx => mem_funcs.2
    (WT.isFunc_cmp (fun y hy => hf.app_mem hy) (mem_funcs.1 hx))) fun x y hx hy h => ?_
  have hx := mem_funcs.1 hx
  have hy := mem_funcs.1 hy
  refine hx.isFn.ext hy.isFn fun k hk => hf' _ _ (hx.app_mem hk) (hy.app_mem hk) ?_
  rw [← app_cmp_of_isFunc hx hk, ← app_cmp_of_isFunc hy hk]
  exact congrArg (fun z => app z k) h

/-- The tree `preT` in an end extension. -/
theorem map_preT {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (i : EndEmb W U)
    (α δ b e T : W) : i (preT α δ b e T) = preT (i α) (i δ) (i b) (i e) (i T) := by
  have key : ∀ s t : W, opair s t ∈ preT α δ b e T ↔
      opair (i s) (i t) ∈ preT (i α) (i δ) (i b) (i e) (i T) := fun s t => by
    rw [opair_mem_preT, opair_mem_preT, ← i.map_FinSeq, ← i.map_FinSeq, i.mem_iff, i.mem_iff,
      ← i.map_cmp, ← i.map_cmp, ← i.map_opair, i.mem_iff, ← i.map_dom, ← i.map_dom, i.eq_iff]
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := i.mem_map.1 hz
    obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
    rw [i.map_opair]; exact (key s t).1 hp
  · obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    rw [← i.map_FinSeq] at hs ht
    obtain ⟨s, -, rfl⟩ := i.mem_map.1 hs
    obtain ⟨t, -, rfl⟩ := i.mem_map.1 ht
    rw [← i.map_opair, i.mem_iff]; exact (key s t).2 hz

section Proj

variable {V : Type u} [L.Structure V] [IsZF V] {α δ b e T Y Z x f : V}

/-- The branches of `preT` are the pairs `(x, f)` for which `(b ∘ x, e ∘ f)` is a branch of `T`. -/
theorem opair_rst_mem_preT (hx : IsFunc x omega α) (hf : IsFunc f omega δ) {n : V}
    (hn : n ∈ (omega : V)) : opair (rst x n) (rst f n) ∈ preT α δ b e T ↔
      opair (rst (cmp b x) n) (rst (cmp e f) n) ∈ T := by
  have hns := mem_omega_subset hn
  rw [opair_mem_preT, rst_cmpS hx hns, rst_cmpS hf hns, dom_rst_branch hx hn, dom_rst_branch hf hn]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨hx.rst_mem_FinSeq hn, hf.rst_mem_FinSeq hn⟩, rfl, h⟩⟩

theorem mem_projM_of_preT (hb : ∀ ξ, ξ ∈ α → app b ξ ∈ Y) (he : ∀ ξ, ξ ∈ δ → app e ξ ∈ Z)
    (h : x ∈ projM (preT α δ b e T) α δ) : cmp b x ∈ projM T Y Z := by
  obtain ⟨hx, f, hf, h1⟩ := mem_projM.1 h
  exact mem_projM.2 ⟨WT.isFunc_cmp hb hx, cmp e f, WT.isFunc_cmp he hf, fun n hn =>
    (opair_rst_mem_preT hx hf hn).1 (h1 n hn)⟩

end Proj

/-- A tree on `X × X` whose only branch is `(x, x)`. -/
noncomputable def WT.oneT {V : Type u} [L.Structure V] [IsZF V] (x : V) : V :=
  repl omega fun n => opair (rst x n) (rst x n)

theorem WT.isTr_oneT {V : Type u} [L.Structure V] [IsZF V] {X x : V} (hx : IsFunc x omega X) :
    IsTr X X (WT.oneT x) := by
  refine ⟨fun z hz => ?_, fun s t k h hk => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hz
    have h1 := hx.rst (mem_omega_subset hn)
    exact ⟨n, hn, _, _, h1, h1, rfl⟩
  · obtain ⟨n, hn, h1⟩ := (mem_repl).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    rcases omega_total hk hn with h2 | h2
    · rw [rst_rst h2]; exact (mem_repl).2 ⟨k, hk, rfl⟩
    · rw [show rst (rst x n) k = rst x n from SetModel.ext fun p => by
        rw [mem_rst_iff, mem_rst_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, let ⟨_, a, ha, b, hb⟩ := h; ⟨a, h2 a ha, b, hb⟩⟩⟩]
      exact h

theorem WT.mem_projM_oneT {V : Type u} [L.Structure V] [IsZF V] {X x y : V}
    (hx : IsFunc x omega X) :
    y ∈ projM (WT.oneT x) X X ↔ y = x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hy, z, -, h1⟩ := mem_projM.1 h
    refine hy.isFn.ext hx.isFn fun k hk => ?_
    have hks : k ∈ succ k := mem_succ.2 (.inr rfl)
    obtain ⟨n, hn, h2⟩ := (mem_repl).1 (h1 _ (succ_mem_omega hk))
    have h3 := (opair_inj.1 h2).1
    have h4 : succ k = n := by
      rw [← dom_rst_branch hy (succ_mem_omega hk), h3, dom_rst_branch hx hn]
    rw [← h4] at h3
    have h5 := mem_omega_subset (succ_mem_omega hk)
    rw [← hy.app_rst h5 hks, h3, hx.app_rst h5 hks]
  · subst h
    exact mem_projM.2 ⟨hx, y, hx, fun n hn => (mem_repl).2 ⟨n, hn, rfl⟩⟩

/-- **Membership in the projection of a tree is absolute** between a model of ZFC and an end
extension. -/
theorem _root_.SetModel.EndEmb.mem_projM_iff {W U : Type u} [L.Structure W] [L.Structure U]
    [IsZFC W] [IsZF U]
    (i : EndEmb W U) {X Z T x : W} (hT : IsTr X Z T) :
    i x ∈ projM (i T) (i X) (i Z) ↔ x ∈ projM T X Z := by
  refine ⟨fun h => ?_, mem_projM_map i⟩
  have hx : IsFunc x omega X := by
    have := (mem_projM.1 h).1; rw [← i.map_omega] at this; exact i.isFunc_iff.1 this
  obtain ⟨y, h1, h2⟩ := (MS.exists_mem_projM_iff i hT (WT.isTr_oneT hx)).1
    ⟨_, h, mem_projM_map i ((WT.mem_projM_oneT hx).2 rfl)⟩
  rwa [(WT.mem_projM_oneT hx).1 h2] at h1

/-- The data for the proofs of Theorem 4.1 and Remark 4.3. The set `Y` is replaced by an ordinal
`α < δ`, by functions `b₀ : Y → α` and `b : α → Y` with `b ∘ b₀ = id`. The tree `T` on `Y × Z` is
replaced by a tree `T'` on `α × δ`, through a function `e : δ → Z`. -/
structure WoodinData {V : Type u} [L.Structure V] [IsZFC V]
    (δ α Y Z Z' T U b e κ : V) : Prop where
  strong : HasStrongEmb δ
  tree : IsTr Y Z T
  func_e : ∀ ξ, ξ ∈ δ → app e ξ ∈ Z
  κ_mem : κ ∈ δ
  sub : α ⊆ κ
  refl : ∀ l, l ∈ δ → ∃ μ N j, StrongEmb (preT α δ b e T) κ l μ N j
  disj : ∀ x, x ∈ projM (preT α δ b e T) α δ → x ∉ projM (preT α Z' b (lam Z' fun z => z) U) α Z'
  compl : ∀ x, IsFunc x omega α → cmp b x ∈ projM T Y Z → x ∈ projM (preT α δ b e T) α δ
  cov : ∀ {hl : IsLim δ} (J : Generic (towerQ δ hl)) x, IsFunc x omega (J.chkEmb α) →
    x ∈ projM (J.chkEmb (preT α δ b e T)) (J.chkEmb α) (J.chkEmb δ) ∨
      x ∈ projM (J.chkEmb (preT α Z' b (lam Z' fun z => z) U)) (J.chkEmb α) (J.chkEmb Z')

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' α Y Z Z' T U b e κ κ₀ z₀ y₀ : V}

theorem condQ_leC (hS : HasStrongEmb δ) : condQ δ ≼ᶜ δ :=
  (leC_of_subset fun _ ha => (mem_condQ.1 ha).1).trans hS.1.Vs_leC

/-- The data for a given `T'`-reflecting cardinal `κ` and a given function `e` whose range contains
the values of branches in the extensions by the stationary tower. -/
theorem woodinData_of [Countable V] (hS : HasStrongEmb δ) (hδ' : IsPlus δ δ')
    (h : AbsCompl δ' Y Z Z' T U) (hb : ∀ ξ, ξ ∈ α → app b ξ ∈ Y) (he : ∀ ξ, ξ ∈ δ → app e ξ ∈ Z)
    (h1 : ∀ {hl : IsLim δ} (J : Generic (towerQ δ hl)),
      SmallT (J.chkEmb Y) (J.chkEmb Z) (J.chkEmb T) (J.chkEmb δ) (J.chkEmb e))
    (hκ : κ ∈ δ) (hακ : α ⊆ κ)
    (hr : ∀ l, l ∈ δ → ∃ μ N j, StrongEmb (preT α δ b e T) κ l μ N j) :
    WoodinData δ α Y Z Z' T U b e κ := by
  have hl : IsLim δ := hS.1.1.1
  have hP' : SizeLt (towerQ δ hl).P δ' := ⟨δ, hδ'.2.1, condQ_leC hS⟩
  have hg := h.ground (sizeLt_one hP')
  have hid : ∀ z, z ∈ Z' → app (lam Z' fun z => z) z ∈ Z' := fun z hz => by rwa [app_lam hz]
  have hT' : IsTr α δ (preT α δ b e T) := isTr_preT h.left
  have hU' : IsTr α Z' (preT α Z' b (lam Z' fun z => z) U) := isTr_preT h.right
  have hc : ∀ (J : Generic (towerQ δ hl)) x, IsFunc x omega (J.chkEmb α) →
      x ∈ projM (J.chkEmb (preT α δ b e T)) (J.chkEmb α) (J.chkEmb δ) ∨
        x ∈ projM (J.chkEmb (preT α Z' b (lam Z' fun z => z) U)) (J.chkEmb α) (J.chkEmb Z') :=
      fun J x hx => by
    let i := J.chkEmb
    have hb' : ∀ ξ, ξ ∈ i α → app (i b) ξ ∈ i Y := i.forall_mem.2 fun ξ hξ => by
      rw [← i.map_app, i.mem_iff]; exact hb ξ hξ
    have hy : IsFunc (cmp (i b) x) omega (i Y) := WT.isFunc_cmp hb' hx
    by_cases h2 : cmp (i b) x ∈ projM (i T) (i Y) (i Z)
    · left
      obtain ⟨f, hf, h3⟩ := h1 J _ h2
      rw [map_preT]
      refine mem_projM.2 ⟨hx, f, hf, fun n hn => (opair_rst_mem_preT hx hf hn).2 ?_⟩
      rw [rst_cmpS hf (mem_omega_subset hn)]
      exact h3 n hn
    · right
      rw [h.generic _ hP' J, mem_sdiff, not_and, not_not] at h2
      obtain ⟨-, g, hg, h3⟩ := mem_projM.1 (h2 (mem_funcs.2 hy))
      rw [map_preT]
      refine mem_projM.2 ⟨hx, g, hg, fun n hn => (opair_rst_mem_preT hx hg hn).2 ?_⟩
      rw [show cmp (i (lam Z' fun z => z)) g = g from
        (isFn_cmpS hg).ext hg.isFn fun k hk => by
          rw [app_cmp_of_isFunc hg hk]
          obtain ⟨z, hz, h4⟩ := i.mem_map.1 (hg.app_mem hk)
          rw [h4, ← i.map_app, app_lam hz] ]
      exact h3 n hn
  refine ⟨hS, h.left, he, hκ, hακ, hr, fun x hx hx' => ?_, fun x hx hxT => ?_,
    fun J x hx => hc J x hx⟩
  · have h2 := mem_projM_of_preT hb he hx
    rw [hg] at h2
    exact (mem_sdiff.1 h2).2 (mem_projM_of_preT hb hid hx')
  · obtain ⟨p, hp⟩ := (towerQ δ hl).isPoset.1
    obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) hp
    rcases hc J (J.chkEmb x) (by rw [← J.chkEmb.map_omega]; exact J.chkEmb.isFunc_iff.2 hx)
      with h2 | h2
    · exact (EndEmb.mem_projM_iff J.chkEmb hT').1 h2
    · rw [hg] at hxT
      exact ((mem_sdiff.1 hxT).2 (mem_projM_of_preT hb hid
        ((EndEmb.mem_projM_iff J.chkEmb hU').1 h2))).elim

/-- The data exist for absolute complements `T` and `U`, with `κ` above a given ordinal `κ₀ < δ`. -/
theorem exists_woodinData [Countable V] (hδ : IsWoodin δ) (hδ' : IsPlus δ δ')
    (h : AbsCompl δ' Y Z Z' T U) (hα : α ∈ δ) (hb : ∀ ξ, ξ ∈ α → app b ξ ∈ Y) (hY : Y ≼ᶜ α)
    (hz : z₀ ∈ Z) (hκ₀ : κ₀ ∈ δ) : ∃ e κ, κ₀ ∈ κ ∧ WoodinData δ α Y Z Z' T U b e κ := by
  have hS : HasStrongEmb δ := hδ.hasStrongEmb
  have hl : IsLim δ := hS.1.1.1
  obtain ⟨e, he, h1⟩ := exists_smallT_all (ℙ := towerQ δ hl) (T := T) hl.1
    (hl.1.1 _ hS.1.2.1) (condQ_leC hS) hz fun J => (WT.funcs_leC
      (J.chkEmb.leC hY)).trans (funcs_chk_leC_tower hS (ord_mem_Vs hl hα) J)
  obtain ⟨m, hm, hm1, hm2⟩ := WT.exists_sup hl.1 hα hκ₀
  obtain ⟨κ, hκ, hmκ, hr⟩ := hS.2 (preT α δ b e T) (succ m) (hl.2.2 m hm)
  have hκO := hl.1.mem hκ
  have hmκ' : m ∈ κ := hκO.1 _ hmκ m (mem_succ.2 (.inr rfl))
  have hκ₀κ : κ₀ ∈ κ := ((hl.1.mem hκ₀).mem_or_subset hκO).resolve_right fun h' =>
    mem_irrefl m (hm2 _ (h' m hmκ'))
  exact ⟨e, κ, hκ₀κ, woodinData_of hS hδ' h hb he (fun J => h1 J) hκ
    (Subset.trans hm1 (hκO.1 m hmκ')) hr⟩

namespace WoodinData

variable (h : WoodinData δ α Y Z Z' T U b e κ)
include h

theorem isLim : IsLim δ := h.strong.1.1.1

theorem lim_κ : IsLim κ ∧ omega ∈ κ := by
  obtain ⟨_, _, _, hj⟩ := h.refl κ h.κ_mem
  exact ⟨hj.lim, hj.omega_mem⟩

/-- The set `α ∪ meas_κ(κ)` belongs to `V_δ`. -/
theorem D_mem : α ∪ meas κ κ ∈ Vs δ := by
  have hl := h.isLim
  have h1 := FinSeq_mem_Vs hl h.strong.1.2.1 (ord_mem_Vs hl h.κ_mem)
  refine isTrans_mem_Vs hl (fun z hz => ?_) (union_mem_Vs hl (ord_mem_Vs hl h.κ_mem)
    (power_mem_Vs hl (power_mem_Vs hl h1)))
  rcases mem_union.1 hz with hz | hz
  · exact mem_union.2 (.inl (h.sub z hz))
  · unfold meas at hz
    obtain ⟨h2, -⟩ := (mem_sep).1 hz
    exact mem_union.2 (.inr h2)

variable [Countable V]

/-- **The countable set in the proof of Theorem 4.1.** The set `j''D`, for `D = ω ∪ meas_κ(κ)`, is a
countable subset of `j(D)` in the generic ultrapower. So in `V` there is a countable subset of `D`
that contains `ω` and towers for all `x ∈ p[T']`. -/
theorem exists_countable (hαω : α = omega) : ∃ a, a ⊆ omega ∪ meas κ κ ∧ a ≼ᶜ omega ∧
    omega ⊆ a ∧ GoodT κ omega δ (meas κ κ) (preT omega δ b e T) a := by
  subst hαω
  have hl := h.isLim
  obtain ⟨p, hp⟩ := (towerQ δ hl).isPoset.1
  obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) hp
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl h.strong
  let K := J.uf (.countable hl)
  set D : V := omega ∪ meas κ κ with hD
  obtain ⟨a, ha, h1⟩ := hπ.exists_image (J.countable_mem h.D_mem)
  rw [(countable_subsets_mem_condQ hl h.D_mem).2] at h1
  have h2 := goodT_image h.strong hπ (isTr_preT h.tree) h.κ_mem h.sub h.refl h.disj (h.cov J)
    (D := D) (fun z hz => mem_union.2 (.inr hz)) h1
  have hω : omega ⊆ a := fun n hn => by
    obtain ⟨k, hk, rfl⟩ := exists_nat_ult hπ hn
    rw [← hπ.emb.mem_iff]
    exact (h1 _).2 ⟨k, mem_union.2 (.inl hk), rfl⟩
  obtain ⟨a₀, ha₀, h3, h4⟩ := (up_j_iff (P := fun _ c => ∃ a, a ∈ c 0 ∧ omega ⊆ a ∧
    GoodT (c 1) (c 2) (c 3) (c 4) (c 5) a) (by prove_up) K
      ![sep (power D) fun x => x ≼ᶜ omega, κ, omega, δ, meas κ κ, preT omega δ b e T]).1
        ⟨a, ha, hω, h2⟩
  change a₀ ∈ sep (power D) (fun x => x ≼ᶜ omega) at ha₀
  obtain ⟨h5, h6⟩ := (mem_sep).1 ha₀
  exact ⟨a₀, mem_power.1 h5, h6, h3, h4⟩

/-- **The closure function.** There is a function `E` on the finite subsets of `D = α ∪ meas_κ(κ)`
such that all countable subsets of `D` that are closed under `E` contain towers for the points of
`p[T']` with values in them. -/
theorem exists_closure : ∃ E, IsFunc E (fins (α ∪ meas κ κ)) (fins (α ∪ meas κ κ)) ∧
    ∀ a, a ⊆ α ∪ meas κ κ → a ≼ᶜ omega → ClosedUnder E a →
      GoodT κ α δ (meas κ κ) (preT α δ b e T) a := by
  have hl := h.isLim
  set D : V := α ∪ meas κ κ with hD
  obtain ⟨E, hE, h1⟩ := exists_avoid_countable (T := D)
    (fun a => ¬ GoodT κ α δ (meas κ κ) (preT α δ b e T) a) (by prove_def) (by
      rintro ⟨hst, hU⟩
      set A := sep (power D) fun x => x ≼ᶜ omega ∧ ¬ GoodT κ α δ (meas κ κ) (preT α δ b e T) x
        with hA
      have hAm : ∀ x, x ∈ A → x ∈ power D ∧ x ≼ᶜ omega ∧
          ¬ GoodT κ α δ (meas κ κ) (preT α δ b e T) x := fun x hx => (mem_sep).1 hx
      have hAQ : A ∈ condQ δ := mem_condQ.2 ⟨isTrans_mem_Vs hl (fun x hx => (hAm x hx).1)
        (power_mem_Vs hl h.D_mem), hst, fun x hx => (hAm x hx).2.1⟩
      obtain ⟨J, hJ⟩ := exists_generic (towerQ δ hl) hAQ
      obtain ⟨π, hπ⟩ := J.exists_isCollapse hl h.strong
      obtain ⟨a, ha, h1⟩ := hπ.exists_image hJ
      rw [hU] at h1
      refine (up_j_iff (P := fun _ c => ∀ x, x ∈ c 0 → ¬ GoodT (c 1) (c 2) (c 3) (c 4) (c 5) x)
        (by prove_up) (J.uf (.countable hl)) ![A, κ, α, δ, meas κ κ, preT α δ b e T]).2
          (fun x hx => (hAm x hx).2.2) a ha ?_
      exact goodT_image h.strong hπ (isTr_preT h.tree) h.κ_mem h.sub h.refl h.disj (h.cov J)
        (fun z hz => mem_union.2 (.inr hz)) h1)
  exact ⟨E, hE, fun a ha haω hcl => by_contra fun hb => h1 a ha haω hb hcl⟩

end WoodinData

namespace WoodinData

variable (h : WoodinData δ α Y Z Z' T U b e κ)
include h

/-- The image under `e` of a tower that concentrates on `T'_w`. -/
theorem cTw_image {S S' w t : V} (hw : IsFunc w omega α) (ht : CTw κ (preT α δ b e T) S w t)
    (hS : ∀ n, n ∈ (omega : V) → cimg κ Z e (app t n) ∈ S') :
    CTw Z T S' (cmp b w) (lam omega fun n => cimg κ Z e (app t n)) :=
  CTw.cimg (fun ξ hξ => h.func_e ξ (h.isLim.1.1 _ h.κ_mem _ hξ)) ht (fun n u hn _ hsu => by
    rw [rst_cmpS hw (mem_omega_subset hn)]
    exact (opair_mem_preT.1 hsu).2.2) hS

theorem isMeasOn_cimg {μ : V} (hμ : μ ∈ meas κ κ) :
    IsMeasOn κ (FinSeq Z) (cimg κ Z e μ) ∧ IsMeasOn₁ (FinSeq Z) (cimg κ Z e μ) := by
  have he : ∀ ξ, ξ ∈ κ → app e ξ ∈ Z := fun ξ hξ => h.func_e ξ (h.isLim.1.1 _ h.κ_mem _ hξ)
  exact ⟨(mem_meas.1 hμ).cimg he, ((mem_meas.1 hμ).isMeasOn₁ h.lim_κ.2).cimg he⟩

/-- **Weak homogeneity from the closure function.** For `s ∈ Y^{<ω}` let `μ_s` be the element with
number `k` of the closure of `s ↾ m`, where `dom s` is a code of `(m, k)`. If `x ∈ p[T]`, then the
closures of the sequences `x ↾ m` have a countable union, which is closed. So it contains a tower
for `x`, and the elements of the tower are measures `μ_{x ↾ i}`. -/
theorem isWHTree [Countable V] {b₀ : V} (hb₀ : IsFunc b₀ Y α)
    (hbb : ∀ y, y ∈ Y → app b (app b₀ y) = y) : IsWHTree κ Y Z T := by
  have hl := h.isLim
  set S : V := meas κ κ with hS
  set D : V := α ∪ S with hD
  obtain ⟨E, hE, hgood⟩ := h.exists_closure
  obtain ⟨q, hq, hq'⟩ := WC.exists_code (V := V)
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun x g => ∀ z, z ∈ WC.cl D E x →
      ∃ k, k ∈ (omega : V) ∧ app g k = z) (fins D) fun x hx => by
    obtain ⟨g, -, -, hg⟩ := exists_enum_omega ∅ (WC.cl_leC hl h.D_mem hE hx)
    exact ⟨g, hg⟩
  -- the finite set and the measure for `s`
  let r : V → V := fun s => ran (cmp b₀ (rst s (pfst (app q (dom s)))))
  let v : V → V := fun s => app (app G (r s)) (psnd (app q (dom s)))
  obtain ⟨M, -, hM⟩ := exists_fn (R := fun s μ => (IsMeasOn κ (FinSeq Z) μ ∧
    IsMeasOn₁ (FinSeq Z) μ) ∧
      (app (app G (ran (cmp b₀ (rst s (pfst (app q (dom s))))))) (psnd (app q (dom s))) ∈ S →
        μ = cimg κ Z e (app (app G (ran (cmp b₀ (rst s (pfst (app q (dom s)))))))
          (psnd (app q (dom s)))))) (FinSeq Y) fun s _ => by
    by_cases h1 : v s ∈ S
    · exact ⟨_, h.isMeasOn_cimg h1, fun _ => rfl⟩
    · exact ⟨prin (FinSeq Z) ∅, ⟨isMeasOn_prin (empty_mem_FinSeq _) κ,
        isMeasOn₁_prin (empty_mem_FinSeq _)⟩, fun h2 => (h1 h2).elim⟩
  refine isWHTree_of h.tree (M := app M) (fun s hs => (hM s hs).1) fun x hx => ?_
  have hxf := (mem_projM.1 hx).1
  let w : V := cmp b₀ x
  have hw : IsFunc w omega α := WT.isFunc_cmp (fun y hy => hb₀.app_mem hy) hxf
  have hbw : cmp b w = x := (isFn_cmpS hw).ext hxf.isFn fun n hn => by
    rw [app_cmp_of_isFunc hw hn, app_cmp_of_isFunc hxf hn, hbb _ (hxf.app_mem hn)]
  have hwT := h.compl w hw (hbw.symm ▸ hx)
  -- the union of the closures of the finite parts of `w`
  let A : V := lam omega fun m => WC.cl D E (ran (rst w m))
  have hA : ∀ m, m ∈ (omega : V) → app A m = WC.cl D E (ran (rst w m)) := fun m hm => app_lam hm
  have hfin : ∀ m, m ∈ (omega : V) → ran (rst w m) ∈ fins D := fun m hm =>
    ran_mem_fins hm ((hw.rst (mem_omega_subset hm)).isFn.isFunc fun i hi => mem_union.2 (.inl
      ((hw.rst (mem_omega_subset hm)).app_mem hi)))
  let a : V := bigU omega (app A)
  have haD : a ⊆ D := fun z hz => by
    obtain ⟨m, hm, hz⟩ := (mem_bigU).1 hz
    rw [hA m hm] at hz; exact WC.cl_subset z hz
  have haω : a ≼ᶜ omega := (bigU_leC (l := omega) (by prove_def) fun m hm => by
    rw [hA m hm]; exact WC.cl_leC hl h.D_mem hE (hfin m hm)).trans omega_prod_leC
  have hacl : ClosedUnder E a := fun s hs z hz => by
    obtain ⟨m, hm, h1⟩ := exists_mem_fins_app (fun m hm => by
      rw [hA m hm, hA _ (succ_mem_omega hm)]
      refine WC.cl_mono fun z hz => ?_
      obtain ⟨i, hi⟩ := mem_ran.1 hz
      obtain ⟨h1, h2⟩ := opair_mem_rst.1 hi
      exact mem_ran.2 ⟨i, opair_mem_rst.2 ⟨h1, mem_succ.2 (.inl h2)⟩⟩) hs
    refine (mem_bigU).2 ⟨m, hm, ?_⟩
    rw [hA m hm] at h1 ⊢
    exact WC.cl_closed hE s h1 z hz
  have hwa : ∀ n, n ∈ (omega : V) → app w n ∈ a := fun n hn => by
    have hn' := succ_mem_omega hn
    refine (mem_bigU).2 ⟨succ n, hn', ?_⟩
    rw [hA _ hn']
    refine WC.subset_cl (fins_subset (hfin _ hn')) _ (mem_ran.2 ⟨n, opair_mem_rst.2
      ⟨hw.opair_app_mem hn, mem_succ.2 (.inr rfl)⟩⟩)
  obtain ⟨t, ht, hta⟩ := hgood a haD haω hacl w hw hwa hwT
  have h2 := h.cTw_image (S' := ran (lam omega fun n => cimg κ Z e (app t n))) hw ht fun n hn =>
    mem_ran.2 ⟨n, by
      have := (isFn_lam (F := fun n => cimg κ Z e (app t n)) omega).opair_app_mem hn
      rwa [app_lam hn] at this⟩
  rw [hbw] at h2
  refine ⟨_, h2.2.1, h2.2.2.1, h2.2.2.2, fun n hn => ?_⟩
  rw [app_lam hn]
  obtain ⟨m, hm, h3⟩ := (mem_bigU).1 (hta n hn)
  rw [hA m hm] at h3
  obtain ⟨k, hk, h4⟩ := hG _ (hfin m hm) _ h3
  obtain ⟨i, hi, hmi, h5⟩ := hq' m k hm hk
  refine ⟨i, hi, ((hM _ (hxf.rst_mem_FinSeq hi)).2 ?_).trans ?_ |>.symm⟩ <;>
    rw [dom_rst_branch hxf hi, h5, pfst_opair, psnd_opair, rst_rst hmi,
      ← rst_cmpS hxf (mem_omega_subset hm), h4]
  exact ht.1.app_mem hn

end WoodinData

end Data

end DerivedModel
