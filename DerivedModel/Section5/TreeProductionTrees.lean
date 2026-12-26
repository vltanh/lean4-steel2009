module

public import DerivedModel.Section2.MartinSolovayTrees
public import DerivedModel.Section5.Defs
public import SetModel.UniversallyBaire.MissedNames
public import SetModel.StationaryTower.WoodinCapturing

/-!
# The tree of the hulls for a set of posets

The construction of `SetModel.UniversallyBaire.MissedNames` for the posets in a given set `K`,
instead of all posets in `V_ρ`.

* `missK φ c K ρ`: the set of the countable `x ⊆ V_{ρ+1}` that are not generically correct for `φ`
  and a poset of `K`: a filter that is generic over the collapse of `x` contains a condition that
  forces `φ(τ, c)`, and the value `y` of the name `τ` is a real with `¬ φ(y, c)`.
* `exists_tree_missK`: if `missK φ c K ρ` is not stationary, then there is a tree `S` such that `φ`
  holds at the reals in `p[S]`, and `p[S]` contains each real of an extension by a poset of `K` at
  which `φ` holds. The tree searches for a hull and a generic filter over its collapse.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {φ : L.BoundedFormula Empty 2} {c K ρ x : V}

/-- The countable subsets of `V_{ρ+1}` that are not generically correct for `φ`, the parameter `c`
and a poset in `K`. -/
noncomputable def missK (φ : L.BoundedFormula Empty 2) (c K ρ : V) : V :=
  sep (power (Vs (succ ρ))) fun x => x ≼ᶜ omega ∧
    ∃ P R τ s y, opair P R ∈ K ∧ IsMissN φ c ρ x P R τ s y

theorem mem_missK : x ∈ missK φ c K ρ ↔ x ⊆ Vs (succ ρ) ∧ x ≼ᶜ omega ∧
    ∃ P R τ s y, opair P R ∈ K ∧ IsMissN φ c ρ x P R τ s y := by
  rw [missK, mem_sep, mem_power]

/-- One formula defines the set `missK` in all models of ZF. -/
@[defnu] theorem UT.missK (φ : L.BoundedFormula Empty 2)
    {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A d => missK φ (f A d) (g A d) (h A d) := by unfold DerivedModel.missK; prove_up

/-- The condition on a node of the tree, with the digit `m` at `k`. -/
def KLoc (φ : L.BoundedFormula Empty 2) (c K ρ₀ k m z : V) : Prop :=
  ∃ ρ P R τ a s, z = nd ρ P R τ a s ∧ opair P R ∈ K ∧ NNode φ c (upair ρ₀ ρ₀) ρ P R τ a s ∧
    Dec P R τ k m s

@[defn] theorem DP.kLoc (φ : L.BoundedFormula Empty 2) {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun d => KLoc φ (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) (f₆ d) := by
  unfold DerivedModel.KLoc; prove_def

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {φ : L.BoundedFormula Empty 2} {c K Φ ρ₀ : V}

/-- The sets of a branch have a union that is not generically correct and that is closed under the
operation. -/
theorem exists_missK_of_branch {x z : V} (hx : x ∈ Rl V ∧ ¬ HoldsAt φ x c)
    (h1 : ∀ k, k ∈ (omega : V) → KLoc φ c K ρ₀ k (app x k) (app z k))
    (h2 : ∀ k, k ∈ (omega : V) → MStp Φ (app z k) (app z (succ k))) :
    ∃ w, w ∈ missK φ c K ρ₀ ∧ ClosedUnder (app Φ ρ₀) w := by
  obtain ⟨ρ, P, R, τ, a₀, s₀, h0, hK, hn, -⟩ := h1 ∅ empty_mem_omega
  have key : ∀ k, k ∈ (omega : V) → ∃ a s, app z k = nd ρ P R τ a s := fun k hk =>
    omega_induction (P := fun k => ∃ a s, app z k = nd ρ P R τ a s) (by prove_def) ⟨a₀, s₀, h0⟩
      (fun k hk ⟨a, s, ih⟩ => by
      obtain ⟨ρ', P', R', τ', a', s', a'', s'', h3, h4, -⟩ := h2 k hk
      obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := nd_inj (ih.symm.trans h3)
      exact ⟨a'', s'', h4⟩) hk
  let A : V := lam omega fun k => pfst (psnd (app z k))
  let s : V := lam omega fun k => psnd (psnd (app z k))
  have hz : ∀ k, k ∈ (omega : V) → app z k = nd ρ P R τ (app A k) (app s k) := fun k hk => by
    obtain ⟨a, b, h⟩ := key k hk
    rw [show app A k = _ from app_lam hk, show app s k = _ from app_lam hk, h]
    simp only [nd, pfst_opair, psnd_opair]
  have h3 : ∀ k, k ∈ (omega : V) → NNode φ c (upair ρ₀ ρ₀) ρ P R τ (app A k) (app s k) ∧
      Dec P R τ k (app x k) (app s k) := fun k hk => by
    obtain ⟨ρ', P', R', τ', a', s', h3, -, h4, h5⟩ := h1 k hk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := nd_inj ((hz k hk).symm.trans h3)
    exact ⟨h4, h5⟩
  have h4 : ∀ k, k ∈ (omega : V) → MStep (app Φ ρ) P R (app A k) (app s k) (app A (succ k))
      (app s (succ k)) := fun k hk => by
    obtain ⟨ρ', P', R', τ', a', s', a'', s'', h5, h6, h7⟩ := h2 k hk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := nd_inj ((hz k hk).symm.trans h5)
    obtain ⟨-, -, -, -, rfl, rfl⟩ := nd_inj ((hz _ (succ_mem_omega hk)).symm.trans h6)
    exact h7
  have hw : ∀ k, k ∈ (omega : V) → app A k ⊆ bigU omega (app A) :=
    fun k hk d hd => (mem_bigU).2 ⟨k, hk, hd⟩
  have hw0 := hw ∅ empty_mem_omega
  obtain ⟨h5, h6, h7, h8, h9, h10, -, -, h11⟩ := (h3 ∅ empty_mem_omega).1
  rw [mem_upair, or_self] at h5
  subst h5
  refine ⟨bigU omega (app A),
    mem_missK.2 ⟨fun d hd => ?_, ?_, P, R, τ, s, x, hK, h6, ⟨hw0 _ h7.1, h7.2⟩, ⟨hw0 _ h8.1, h8.2⟩,
      hw0 _ h9, h10, h11, (isFn_lam _).isFunc fun k hk => ?_, fun k hk => (h4 k hk).2.1,
      fun D hD hDd => ?_, fun k hk => ⟨k, hk, (h3 k hk).2⟩, hx⟩, fun t ht => ?_⟩
  · obtain ⟨k, hk, hd⟩ := (mem_bigU).1 hd
    exact fins_subset (h3 k hk).1.2.2.2.2.2.2.1 d hd
  · exact (bigU_leC (by prove_def) fun k hk => fins_leC_omega (h3 k hk).1.2.2.2.2.2.2.1).trans
      omega_prod_leC
  · have h := hw k hk _ (h3 k hk).1.2.2.2.2.2.2.2.1
    exact (app_lam hk : app s k = _) ▸ h
  · obtain ⟨k, hk, hD⟩ := (mem_bigU).1 hD
    obtain ⟨d, hd, hd', h⟩ := (h4 k hk).2.2.2 D hD hDd
    exact ⟨succ k, succ_mem_omega hk, d, hd, hw _ (succ_mem_omega hk) d hd', h⟩
  · obtain ⟨k, hk, ht⟩ := exists_mem_fins_app (fun k hk => (h4 k hk).1) ht
    exact fun d hd => hw _ (succ_mem_omega hk) d ((h4 k hk).2.2.1 t ht d hd)

/-- In an extension by a poset in `K`, each real at which `φ` holds is in the projection of the
tree of the nodes, for an enumeration `e` of a set that contains the nodes. -/
theorem mem_proj_kNodes [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) {ρ β e : V}
    (hK : opair ℙ.P ℙ.R ∈ K) (hρ : IsLim ρ) (hF : IsFunc (app Φ ρ) (fins (Vs (succ ρ))) (fins (Vs (succ ρ))))
    (hPρ : ℙ.P ∈ Vs ρ) (hRρ : ℙ.R ∈ Vs ρ) (he : IsFn e β)
    (hran : ∀ P R τ a s, NNode φ c (upair ρ ρ) ρ P R τ a s → nd ρ P R τ a s ∈ ran e) {x : G.Ext}
    (hx : x ∈ Rl G.Ext) (hxφ : HoldsAt φ x (G.chkEmb c)) :
    x ∈ proj (G.chkEmb (mkTree β (fun k m ξ => KLoc φ c K ρ k m (app e ξ)) fun ξ ξ' =>
    MStp Φ (app e ξ) (app e ξ'))) (G.chkEmb β) := by
  have hP := ℙ.isPoset
  let i := G.chkEmb
  have hx' : IsFunc x omega omega := mem_Rl.1 hx
  obtain ⟨τ, hτ, hτx, hτ'⟩ := exists_coh_rdn G hx'
  rw [← hτx] at hxφ
  obtain ⟨p₀, hp₀, h1⟩ := (holdsAt_rdn_iff G).1 hxφ
  have hsub : Vs ρ ⊆ Vs (succ ρ) := Vs_mono hρ.1 hρ.1.succ fun w hw => mem_succ.2 (.inl hw)
  -- the first node
  have h0 : NNode φ c (upair ρ ρ) ρ ℙ.P ℙ.R τ ((((∅ ∪ upair ℙ.P ℙ.P) ∪ upair ℙ.R ℙ.R) ∪ upair τ τ) ∪
      upair p₀ p₀) p₀ :=
    ⟨by simp, hP, ⟨by simp, hPρ⟩, ⟨by simp, hRρ⟩, by simp, hτ,
      insert_mem_fins (insert_mem_fins
        (insert_mem_fins (insert_mem_fins (empty_mem_fins _) (hsub _ hPρ)) (hsub _ hRρ))
          (hτ.mem_Vs hρ hPρ)) (hsub _ (isTrans_Vs hρ.1 _ hPρ _ (G.mem_P hp₀))), by simp, h1⟩
  -- the nodes for the given poset and name
  let N : V := sep (ran e) fun z => ∃ a s, z = nd ρ ℙ.P ℙ.R τ a s ∧ NNode φ c (upair ρ ρ) ρ ℙ.P ℙ.R τ a s
  have hN : ∀ z, z ∈ N ↔ ∃ a s, z = nd ρ ℙ.P ℙ.R τ a s ∧ NNode φ c (upair ρ ρ) ρ ℙ.P ℙ.R τ a s := fun z => by
    rw [mem_sep]
    refine and_iff_right_of_imp ?_
    rintro ⟨a, s, rfl, h⟩
    exact hran _ _ _ _ _ h
  let E₁ : V := sep (prod N N) fun z => MStp Φ (pfst z) (psnd z)
  let E₂ : V := sep (prod (prod omega omega) N) fun z =>
    KLoc φ c K ρ (pfst (pfst z)) (psnd (pfst z)) (psnd z)
  have hE₁ : ∀ z z', opair z z' ∈ E₁ ↔ (z ∈ N ∧ z' ∈ N) ∧ MStp Φ z z' := fun z z' => by
    rw [mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
  have hE₂ : ∀ k m z, opair (opair k m) z ∈ E₂ ↔ ((k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ z ∈ N) ∧
      KLoc φ c K ρ k m z := fun k m z => by
    rw [mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
  let S : G.Ext := sep (i N) fun w => psnd (psnd w) ∈ G.gen
  have hpsnd : ∀ a s, psnd (psnd (i (nd ρ ℙ.P ℙ.R τ a s))) = i s := fun a s => by
    simp only [nd, i.map_opair, psnd_opair]
  have hS : ∀ w, w ∈ S ↔ ∃ a s, w = i (nd ρ ℙ.P ℙ.R τ a s) ∧ NNode φ c (upair ρ ρ) ρ ℙ.P ℙ.R τ a s ∧ s ∈ G :=
      fun w => by
    rw [mem_sep]
    constructor
    · rintro ⟨hw, hw'⟩
      obtain ⟨z, hz, rfl⟩ := i.mem_map.1 hw
      obtain ⟨a, s, rfl, h⟩ := (hN z).1 hz
      rw [hpsnd] at hw'
      exact ⟨a, s, rfl, h, G.chk_mem_gen.1 hw'⟩
    · rintro ⟨a, s, rfl, h, hs⟩
      exact ⟨i.mem_iff.2 ((hN _).2 ⟨a, s, rfl, h⟩), by rw [hpsnd]; exact G.chk_mem_gen.2 hs⟩
  obtain ⟨f, hf, -, hf'⟩ :=
    exists_dc (S := S) (R := fun k w w' => opair w w' ∈ i E₁ ∧ opair (opair k (app x k)) w' ∈ i E₂)
      (by prove_def) ((hS _).2 ⟨_, _, rfl, h0, hp₀⟩) fun k hk w hw => by
      obtain ⟨a, s, rfl, h2, hs⟩ := (hS w).1 hw
      obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
      have hkω := i.mem_omega_iff.1 hk
      obtain ⟨m, hm, hkm⟩ := i.exists_omega (hx'.app_mem hk)
      obtain ⟨q, hq, h3⟩ := hτ' k m hkω hkm
      obtain ⟨a', s', h4, hs', h5, h6⟩ := exists_nStep G hρ hF h2 hs hq
      refine ⟨i (nd ρ ℙ.P ℙ.R τ a' s'), (hS _).2 ⟨a', s', rfl, h4, hs'⟩, ?_, ?_⟩
      · rw [← i.map_opair, i.mem_iff]
        exact (hE₁ _ _).2 ⟨⟨(hN _).2 ⟨a, s, rfl, h2⟩, (hN _).2 ⟨a', s', rfl, h4⟩⟩, ρ, ℙ.P, ℙ.R, τ,
          a, s, a', s', rfl, rfl, h6⟩
      · rw [hkm, ← i.map_opair, ← i.map_opair, i.mem_iff]
        exact (hE₂ _ _ _).2 ⟨⟨⟨hkω, hm⟩, (hN _).2 ⟨a', s', rfl, h4⟩⟩, ρ, ℙ.P, ℙ.R, τ, a', s', rfl,
          hK, h4, q, h5, h3⟩
  -- the branch
  obtain ⟨j, -, hj⟩ := exists_fn (R := fun z ξ => ξ ∈ β ∧ app e ξ = z) (ran e) fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 hz
    have hξβ : ξ ∈ β := he.dom_eq ▸ mem_dom.2 ⟨z, hξ⟩
    exact ⟨ξ, hξβ, ((he.opair_mem_iff hξβ).1 hξ).symm⟩
  let y : G.Ext := lam omega fun k => app (i j) (app f (succ k))
  have key : ∀ k, k ∈ (omega : V) →
      ∃ z ξ, ξ ∈ β ∧ app f (succ (i k)) = i z ∧ app y (i k) = i ξ ∧ app e ξ = z := fun k hk => by
    have hk' := i.mem_omega_iff.2 hk
    obtain ⟨a, s, h2, h3, -⟩ := (hS _).1 (hf.app_mem (succ_mem_omega hk'))
    obtain ⟨h4, h5⟩ := hj _ (hran _ _ _ _ _ h3)
    refine ⟨_, _, h4, h2, ?_, h5⟩
    rw [show app y (i k) = _ from app_lam hk', h2, i.map_app]
  refine i.mem_proj_mkTree (y := y) (by prove_def) (by prove_def) hx'
    ((isFn_lam _).isFunc fun k hk => ?_) (fun k m ξ hk hkm hξ => ?_) fun k ξ ξ' hk hξ hξ' => ?_
  · obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
    obtain ⟨z, ξ, h2, -, h3, -⟩ := key k (by assumption)
    exact h3 ▸ i.mem_iff.2 h2
  · obtain ⟨z, ξ₁, -, h2, h3, rfl⟩ := key k hk
    obtain rfl := i.eq_iff.1 (hξ.symm.trans h3)
    obtain ⟨-, h4⟩ := hf' (i k) (i.mem_omega_iff.2 hk)
    rw [h2, hkm, ← i.map_opair, ← i.map_opair, i.mem_iff] at h4
    exact ((hE₂ _ _ _).1 h4).2
  · obtain ⟨z, ξ₁, -, h2, h3, rfl⟩ := key k hk
    obtain rfl := i.eq_iff.1 (hξ.symm.trans h3)
    obtain ⟨z', ξ₂, -, h4, h5, rfl⟩ := key (succ k) (succ_mem_omega hk)
    obtain rfl := i.eq_iff.1 (hξ'.symm.trans h5)
    obtain ⟨h6, -⟩ := hf' (i (succ k)) (i.mem_omega_iff.2 (succ_mem_omega hk))
    rw [h4, i.map_succ, h2, ← i.map_opair, i.mem_iff] at h6
    exact ((hE₁ _ _).1 h6).2

/-- **The tree of the hulls.** If the countable sets that are not generically correct for the posets
in `K` are not stationary, then there is a tree such that `φ` holds at the reals in its projection,
and that contains each real at which `φ` holds of each extension by a poset in `K`. -/
theorem exists_tree_missK [Countable V] {ρ : V} (hρ : IsLim ρ)
    (hK : ∀ P R, opair P R ∈ K → P ∈ Vs ρ ∧ R ∈ Vs ρ)
    (h : ¬ (IsStat (missK φ c K ρ) ∧ sUnion (missK φ c K ρ) = Vs (succ ρ))) :
    ∃ S β, IsOrd β ∧ IsTreeOn S β ∧ (∀ x, x ∈ proj S β → HoldsAt φ x c) ∧
      ∀ ℙ : ForcingNotion V, opair ℙ.P ℙ.R ∈ K → ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        HoldsAt φ x (G.chkEmb c) → x ∈ proj (G.chkEmb S) (G.chkEmb β) := by
  obtain ⟨F, hF, hFx⟩ := exists_avoid_countable (T := Vs (succ ρ))
    (fun x => ∃ P R τ s y, opair P R ∈ K ∧ IsMissN φ c ρ x P R τ s y) (by prove_def) h
  let Φ : V := lam (upair ρ ρ) fun _ => F
  have hΦ : app Φ ρ = F := app_lam (by simp)
  let B : V := Vs (succ ρ)
  obtain ⟨β, e, hβ, he, hran, -⟩ :=
    exists_ordinal_enum (prod (prod (upair ρ ρ) (prod B (prod B B))) (prod (fins B) B))
  have hran' : ∀ P R τ a s, NNode φ c (upair ρ ρ) ρ P R τ a s → nd ρ P R τ a s ∈ ran e :=
      fun P R τ a s ⟨h1, _, h3, h4, h5, _, h7, h8, _⟩ => by
    have h9 : a ⊆ B := fun z hz => fins_subset h7 z hz
    rw [hran, nd]; simp only [opair_mem_prod]
    exact ⟨⟨h1, h9 _ h3.1, h9 _ h4.1, h9 _ h5⟩, h7, h9 _ h8⟩
  refine ⟨mkTree β (fun k m ξ => KLoc φ c K ρ k m (app e ξ)) fun ξ ξ' => MStp Φ (app e ξ) (app e ξ'),
    β, hβ, isTreeOn_mkTree (by prove_def) (by prove_def), fun x hx => by_contra fun hxφ => ?_,
    fun ℙ hℙ G x hx hxφ => mem_proj_kNodes G hℙ hρ (hΦ ▸ hF) (hK _ _ hℙ).1 (hK _ _ hℙ).2 he hran'
      hx hxφ⟩
  obtain ⟨y, -, h1, h2⟩ := exists_of_mem_proj_mkTree (by prove_def) (by prove_def) hx
  have hz : ∀ k, k ∈ (omega : V) → app (lam omega fun k => app e (app y k)) k = app e (app y k) :=
    fun k hk => app_lam hk
  obtain ⟨w, hw, hw'⟩ :=
      exists_missK_of_branch (z := lam omega fun k => app e (app y k)) ⟨mem_Rl.2 (mem_proj.1 hx).1,
        hxφ⟩ (fun k hk => (hz k hk).symm ▸ h1 k hk) fun k hk => by
    rw [hz k hk, hz _ (succ_mem_omega hk)]; exact h2 k hk
  obtain ⟨h3, h4, h5⟩ := mem_missK.1 hw
  exact hFx w h3 h4 h5 (hΦ ▸ hw')

/-- The trees for a formula and for its negation project to complementary sets of reals in the
extensions by the posets in `K`. -/
theorem exists_trees_missK [Countable V] {ρ : V} (hρ : IsLim ρ)
    (hK : ∀ P R, opair P R ∈ K → P ∈ Vs ρ ∧ R ∈ Vs ρ)
    (h : ¬ (IsStat (missK φ c K ρ) ∧ sUnion (missK φ c K ρ) = Vs (succ ρ)))
    (h' : ¬ (IsStat (missK (∼φ) c K ρ) ∧ sUnion (missK (∼φ) c K ρ) = Vs (succ ρ))) :
    ∃ Y Z T U, IsTreeOn T Y ∧ IsTreeOn U Z ∧ ∀ ℙ : ForcingNotion V, opair ℙ.P ℙ.R ∈ K →
      ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        (x ∈ proj (G.chkEmb T) (G.chkEmb Y) ↔ HoldsAt φ x (G.chkEmb c)) ∧
          (x ∈ proj (G.chkEmb U) (G.chkEmb Z) ↔ ¬ HoldsAt φ x (G.chkEmb c)) := by
  obtain ⟨T, Y, -, hT, h1, h2⟩ := exists_tree_missK hρ hK h
  obtain ⟨U, Z, -, hU, h3, h4⟩ := exists_tree_missK hρ hK h'
  refine ⟨Y, Z, T, U, hT, hU, fun ℙ hℙ G x hx => ?_⟩
  have h5 : ∀ y, y ∈ proj (G.chkEmb T) (G.chkEmb Y) → y ∉ proj (G.chkEmb U) (G.chkEmb Z) :=
      fun y hy hy' => by
    obtain ⟨z, hz, hz'⟩ := (MS.exists_mem_proj_iff G.chkEmb hT hU).1 ⟨y, hy, hy'⟩
    exact holdsAt_not.1 (h3 z hz') (h1 z hz)
  constructor
  · exact ⟨fun h => by_contra fun h' => h5 x h (h4 ℙ hℙ G x hx (holdsAt_not.2 h')), h2 ℙ hℙ G x hx⟩
  · exact ⟨fun h h' => h5 x (h2 ℙ hℙ G x hx h') h, fun h => h4 ℙ hℙ G x hx (holdsAt_not.2 h)⟩

end ZFC

end DerivedModel
