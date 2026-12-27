module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section4.WoodinTowers

/-!
# Subtrees of size `δ` that keep the projection in generic extensions

In the proofs of Theorems 4.1 and 4.4 of J. R. Steel, *The derived model theorem*, the tree `T` may
be taken to be on `ω × δ`, because the reals of the extension have names in `V_δ`. This file proves
the reduction. For a tree `T` on `Y × Z` it gives a function `e : δ → Z` in `V` such that in all
generic extensions by the given posets each `x ∈ p[T]` has a branch of `T` whose values are in the
range of `e`.

* `exists_cov`: a function on an ordinal that covers the values of a function of two variables.
* `SmallT Y Z T δ e`: each `x ∈ p[T]` has a branch `e ∘ f` with `f : ω → δ`; `SmallT.mono`.
* `exists_smallT`: the function `e` for one generic extension in which `Y^ω` injects into `δ`.
* `exists_formula_smallT`: the statement is a statement about the forcing relation.
  `exists_smallT_all`, `exists_smallT_colOm`: one function `e` for all generic extensions by one
  poset, and for those by the posets `Col(ω, κ)` for all `κ < δ`.
* `funcs_chk_leC_small`, `funcs_chk_leC_tower`: the set `Y^ω` injects into `δ` in the extensions by
  posets in `V_δ` and in those by the countable stationary tower at `δ`, for `Y ∈ V_δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.Generic

namespace DerivedModel

universe u

/-- Each `x ∈ p[T]` has a branch `e ∘ f` of `T` with `f : ω → δ`. -/
def SmallT {V : Type u} [L.Structure V] [IsZF V] (Y Z T δ e : V) : Prop :=
  ∀ x, x ∈ projM T Y Z → ∃ f, IsFunc f omega δ ∧
    ∀ n, n ∈ (omega : V) → opair (rst x n) (cmp e (rst f n)) ∈ T

theorem UP.smallT : UP.{u} fun M (c : Fin 5 → M) => SmallT (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold SmallT; prove_up

section Cov

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A function on an ordinal `δ` that takes all values `F a ξ`, for `a ∈ I` and `ξ ∈ J`, if `I × J`
injects into `δ`. -/
theorem exists_cov {I J Z δ z₀ : V} (hIJ : prod I J ≼ᶜ δ) (hz : z₀ ∈ Z) {F : V → V → V}
    (hFZ : ∀ a, a ∈ I → ∀ ξ, ξ ∈ J → F a ξ ∈ Z)
    (hF : DT fun c : Fin 2 → V => F (c 0) (c 1) := by prove_def) :
    ∃ e, (∀ ξ, ξ ∈ δ → app e ξ ∈ Z) ∧
      ∀ a, a ∈ I → ∀ ξ, ξ ∈ J → ∃ ζ, ζ ∈ δ ∧ app e ζ = F a ξ := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨c, hc, hci⟩ := hIJ
  obtain ⟨e, -, he⟩ := exists_fn (R := fun ζ v => v ∈ Z ∧ ∀ a, a ∈ I → ∀ ξ, ξ ∈ J →
      app c (opair a ξ) = ζ → v = F a ξ) δ fun ζ _ => by
    by_cases h : ∃ a, a ∈ I ∧ ∃ ξ, ξ ∈ J ∧ app c (opair a ξ) = ζ
    · obtain ⟨a, ha, ξ, hξ, rfl⟩ := h
      refine ⟨F a ξ, hFZ a ha ξ hξ, fun a' ha' ξ' hξ' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1
        (hci _ _ (opair_mem_prod.2 ⟨ha', hξ'⟩) (opair_mem_prod.2 ⟨ha, hξ⟩) h)
      rfl
    · exact ⟨z₀, hz, fun a ha ξ hξ h' => (h ⟨a, ha, ξ, hξ, h'⟩).elim⟩
  exact ⟨e, fun ξ hξ => (he ξ hξ).1, fun a ha ξ hξ =>
    ⟨_, hc.app_mem (opair_mem_prod.2 ⟨ha, hξ⟩), (he _ (hc.app_mem (opair_mem_prod.2 ⟨ha, hξ⟩))).2
      a ha ξ hξ rfl⟩⟩

/-- `SmallT` holds for each function that takes more values. -/
theorem SmallT.mono {Y Z T δ δ' e e' : V} (h : SmallT Y Z T δ e)
    (he : ∀ ξ, ξ ∈ δ → ∃ ζ, ζ ∈ δ' ∧ app e' ζ = app e ξ) : SmallT Y Z T δ' e' := fun x hx => by
  obtain ⟨f, hf, h1⟩ := h x hx
  obtain ⟨g, hg, h2⟩ := exists_fn (R := fun n ζ => ζ ∈ δ' ∧ app e' ζ = app e (app f n)) omega
    fun n hn => he _ (hf.app_mem hn)
  have hg' : IsFunc g omega δ' := hg.isFunc fun n hn => (h2 n hn).1
  refine ⟨g, hg', fun n hn => ?_⟩
  have hnω := mem_omega_subset hn
  rw [show cmp e' (rst g n) = cmp e (rst f n) from
    (isFn_cmpS (hg'.rst hnω)).ext (isFn_cmpS (hf.rst hnω)) fun i hi => by
      rw [app_cmp_of_isFunc (hg'.rst hnω) hi, app_cmp_of_isFunc (hf.rst hnω) hi, hg'.app_rst hnω hi,
        hf.app_rst hnω hi, (h2 i (hnω i hi)).2] ]
  exact h1 n hn

end Cov

section Generic

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} {Y Z T δ z₀ : V}

/-- **The function `e` for one generic extension.** Let the poset have at most `|δ|` conditions, and
let `Y^ω` inject into `δ` in `V[G]`. The branches that are chosen in `V[G]` for the elements of
`p[T]` have at most `|δ|` values, and these are among the at most `|δ|` values that conditions
decide. -/
theorem exists_smallT (G : Generic ℙ) (hδ : IsOrd δ) (hω : omega ⊆ δ) (hP : ℙ.P ≼ᶜ δ)
    (hz : z₀ ∈ Z) (hY : funcs omega (G.chkEmb Y) ≼ᶜ G.chkEmb δ) :
    ∃ e, (∀ ξ, ξ ∈ δ → app e ξ ∈ Z) ∧
      SmallT (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb δ) (G.chkEmb e) := by
  let i := G.chkEmb
  have hδ' : IsOrd (i δ) := i.isOrd_iff.2 hδ
  have hω' : omega ⊆ i δ := by rw [← i.map_omega, i.subset_iff]; exact hω
  let R : G.Ext := projM (i T) (i Y) (i Z)
  obtain ⟨h, -, hh⟩ := exists_fn (R := fun x y => IsFunc y omega (i Z) ∧
    ∀ k, k ∈ (omega : G.Ext) → opair (rst x k) (rst y k) ∈ i T) R fun x hx => (mem_projM.1 hx).2
  have hR : R ≼ᶜ i δ := (leC_of_subset fun x hx => mem_funcs.2 (mem_projM.1 hx).1).trans hY
  have hRω : prod R omega ≼ᶜ i δ :=
    (prod_leC hR (leC_of_subset hω')).trans (square_leC_ord hδ' hω')
  obtain ⟨g, hg, hg'⟩ := exists_cov hRω (z₀ := i z₀) (Z := i Z) (i.mem_iff.2 hz)
    (F := fun x n => app (app h x) n) fun x hx n hn => (hh x hx).1.app_mem hn
  obtain ⟨Q, hQ, hQ1, -⟩ := G.exists_decides g
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => DP.comp₃ hQ hf hg hh
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun a v => v ∈ Z ∧ ((∃ v', v' ∈ Z ∧ Q (pfst a) (psnd a) v') →
      Q (pfst a) (psnd a) v)) (prod ℙ.P δ) fun a _ => by
    by_cases h1 : ∃ v', v' ∈ Z ∧ Q (pfst a) (psnd a) v'
    · obtain ⟨v, hv, h2⟩ := h1; exact ⟨v, hv, fun _ => h2⟩
    · exact ⟨z₀, hz, fun h2 => (h1 h2).elim⟩
  have hPδ : prod ℙ.P δ ≼ᶜ δ := (prod_leC hP (.refl δ)).trans (square_leC_ord hδ hω)
  obtain ⟨e, he, he'⟩ := exists_cov hPδ hz (F := fun p ξ => app E (opair p ξ))
    fun p hp ξ hξ => (hE _ (opair_mem_prod.2 ⟨hp, hξ⟩)).1
  refine ⟨e, he, ?_⟩
  -- the values of `g` are values of `e`
  have key : ∀ ξ, ξ ∈ i δ → ∃ ζ, ζ ∈ i δ ∧ app (i e) ζ = app g ξ := i.forall_mem.2 fun ξ hξ => by
    obtain ⟨v, hv, h1⟩ := i.mem_map.1 (hg _ (i.mem_iff.2 hξ))
    obtain ⟨p, hp, h2⟩ := (hQ1 ξ v).2 h1
    have h3 := (hE _ (opair_mem_prod.2 ⟨G.mem_P hp, hξ⟩)).2 ⟨v, hv, by
      rwa [pfst_opair, psnd_opair]⟩
    rw [pfst_opair, psnd_opair] at h3
    have h4 := (hQ1 ξ _).1 ⟨p, hp, h3⟩
    obtain ⟨ζ, hζ, h5⟩ := he' p (G.mem_P hp) ξ hξ
    exact ⟨i ζ, i.mem_iff.2 hζ, by rw [← i.map_app, h5]; exact h4.symm⟩
  have h0 : SmallT (i Y) (i Z) (i T) (i δ) g := fun x hx => by
    obtain ⟨hy, h1⟩ := hh x hx
    obtain ⟨f, hf, h2⟩ := exists_fn (R := fun n ζ => ζ ∈ i δ ∧ app g ζ = app (app h x) n) omega
      fun n hn => hg' x hx n hn
    have hf' : IsFunc f omega (i δ) := hf.isFunc fun n hn => (h2 n hn).1
    refine ⟨f, hf', fun n hn => ?_⟩
    have hnω := mem_omega_subset hn
    rw [show cmp g (rst f n) = rst (app h x) n from
      (isFn_cmpS (hf'.rst hnω)).ext (hy.rst hnω).isFn fun k hk => by
        rw [app_cmp_of_isFunc (hf'.rst hnω) hk, hf'.app_rst hnω hk, hy.app_rst hnω hk,
          (h2 k (hnω k hk)).2] ]
    exact h1 n hn
  exact h0.mono key

/-- The forcing statement of `SmallT` for one poset. -/
theorem exists_formula_smallT : ∃ ψ : L.BoundedFormula Empty 5, ∀ (V : Type u) [L.Structure V]
    [IsZF V] [Countable V] (ℙ : ForcingNotion V) (Y Z T δ e : V),
    ((∀ G : Generic ℙ, SmallT (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb δ) (G.chkEmb e)) ↔
      ∀ p, p ∈ ℙ.P → Forces ℙ.P ℙ.R ψ p ![chk Y, chk Z, chk T, chk δ, chk e]) ∧
    ∀ G : Generic ℙ,
      (SmallT (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb δ) (G.chkEmb e) ↔
        ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R ψ p ![chk Y, chk Z, chk T, chk δ, chk e]) := by
  obtain ⟨ψ, hψ⟩ := UP.smallT.{u}
  refine ⟨ψ, fun V _ _ _ ℙ Y Z T δ e => ?_⟩
  have key : ∀ G : Generic ℙ,
      SmallT (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb δ) (G.chkEmb e) ↔
        ψ.Realize Empty.elim fun i =>
          G.val ((![chk Y, chk Z, chk T, chk δ, chk e] : Fin 5 → V) i) := fun G => by
      rw [show (fun i => G.val ((![chk Y, chk Z, chk T, chk δ, chk e] : Fin 5 → V) i)) =
          ![G.chkEmb Y, G.chkEmb Z, G.chkEmb T, G.chkEmb δ, G.chkEmb e] from by
        funext i; fin_cases i <;> rfl]
      exact hψ ⟨G.Ext⟩ ![G.chkEmb Y, G.chkEmb Z, G.chkEmb T, G.chkEmb δ, G.chkEmb e]
  refine ⟨⟨fun h p hp => forces_iff.2 ⟨hp, fun G _ => (key G).1 (h G)⟩, fun h G => ?_⟩, fun G =>
    (key G).trans (G.realize_iff ψ _)⟩
  obtain ⟨p, hp⟩ := G.exists_mem
  exact (key G).2 ((forces_iff.1 (h p (G.mem_P hp))).2 G hp)

/-- **One function `e` for all generic extensions by one poset.** Each condition `p` gets a function
`e_p` for which it forces the statement, if there is one, and `e` takes all values of these
functions. -/
theorem exists_smallT_all [Countable V] (hδ : IsOrd δ) (hω : omega ⊆ δ) (hP : ℙ.P ≼ᶜ δ)
    (hz : z₀ ∈ Z) (hY : ∀ G : Generic ℙ, funcs omega (G.chkEmb Y) ≼ᶜ G.chkEmb δ) :
    ∃ e, (∀ ξ, ξ ∈ δ → app e ξ ∈ Z) ∧ ∀ G : Generic ℙ,
      SmallT (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb δ) (G.chkEmb e) := by
  obtain ⟨ψ, hψ⟩ := exists_formula_smallT.{u}
  have hF : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c =>
      Forces ℙ.P ℙ.R ψ (f c) ![chk Y, chk Z, chk T, chk δ, chk (g c)] := fun hf hg =>
    DP.forces ψ (.const _) (.const _) hf fun i => by
      fin_cases i
      exacts [.const _, .const _, .const _, .const _, DT.chk hg]
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun p e => (∀ ξ, ξ ∈ δ → app e ξ ∈ Z) ∧
      ((∃ e', (∀ ξ, ξ ∈ δ → app e' ξ ∈ Z) ∧
        Forces ℙ.P ℙ.R ψ p ![chk Y, chk Z, chk T, chk δ, chk e']) →
          Forces ℙ.P ℙ.R ψ p ![chk Y, chk Z, chk T, chk δ, chk e])) ℙ.P fun p _ => by
    by_cases h1 : ∃ e', (∀ ξ, ξ ∈ δ → app e' ξ ∈ Z) ∧
        Forces ℙ.P ℙ.R ψ p ![chk Y, chk Z, chk T, chk δ, chk e']
    · obtain ⟨e, he, h2⟩ := h1; exact ⟨e, he, fun _ => h2⟩
    · exact ⟨lam δ fun _ => z₀, fun ξ hξ => by rw [app_lam hξ]; exact hz, fun h2 => (h1 h2).elim⟩
  obtain ⟨e, he, he'⟩ := exists_cov ((prod_leC hP (.refl δ)).trans (square_leC_ord hδ hω)) hz
    (F := fun p ξ => app (app E p) ξ) fun p hp ξ hξ => (hE p hp).1 ξ hξ
  refine ⟨e, he, fun G => ?_⟩
  obtain ⟨e₀, he₀, h1⟩ := exists_smallT (T := T) G hδ hω hP hz (hY G)
  obtain ⟨p, hp, h2⟩ := ((hψ V ℙ Y Z T δ e₀).2 G).1 h1
  have h3 := (hE p (G.mem_P hp)).2 ⟨e₀, he₀, h2⟩
  refine (((hψ V ℙ Y Z T δ _).2 G).2 ⟨p, hp, h3⟩).mono (G.chkEmb.forall_mem.2 fun ξ hξ => ?_)
  obtain ⟨ζ, hζ, h4⟩ := he' p (G.mem_P hp) ξ hξ
  exact ⟨_, G.chkEmb.mem_iff.2 hζ, by rw [← G.chkEmb.map_app, h4, G.chkEmb.map_app]⟩

/-- **One function `e` for the generic extensions by the posets `Col(ω, κ)`, `κ < δ`.** -/
theorem exists_smallT_colOm [Countable V] (hδ : IsOrd δ) (hω : omega ⊆ δ)
    (hP : ∀ κ, κ ∈ δ → omP κ ≼ᶜ δ) (hz : z₀ ∈ Z)
    (hY : ∀ κ, κ ∈ δ → ∀ G : Generic (colOm κ), funcs omega (G.chkEmb Y) ≼ᶜ G.chkEmb δ) :
    ∃ e, (∀ ξ, ξ ∈ δ → app e ξ ∈ Z) ∧ ∀ κ, κ ∈ δ → ∀ G : Generic (colOm κ),
      SmallT (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb δ) (G.chkEmb e) := by
  obtain ⟨ψ, hψ⟩ := exists_formula_smallT.{u}
  have hF : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c =>
      Forces (omP (h c)) (omR (h c)) ψ (f c) ![chk Y, chk Z, chk T, chk δ, chk (g c)] :=
    fun hf hg hh => DP.forces ψ (DT.omP hh) (DT.omR hh) hf fun i => by
      fin_cases i
      exacts [.const _, .const _, .const _, .const _, DT.chk hg]
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun κ e => (∀ ξ, ξ ∈ δ → app e ξ ∈ Z) ∧ ∀ p, p ∈ omP κ →
      Forces (omP κ) (omR κ) ψ p ![chk Y, chk Z, chk T, chk δ, chk e]) δ fun κ hκ => by
    obtain ⟨e, he, h1⟩ := exists_smallT_all (ℙ := colOm κ) (T := T) hδ hω (hP κ hκ) hz (hY κ hκ)
    exact ⟨e, he, ((hψ V (colOm κ) Y Z T δ e).1).1 h1⟩
  obtain ⟨e, he, he'⟩ := exists_cov (square_leC_ord hδ hω) hz
    (F := fun κ ξ => app (app E κ) ξ) fun κ hκ ξ hξ => (hE κ hκ).1 ξ hξ
  refine ⟨e, he, fun κ hκ G => ?_⟩
  refine ((((hψ V (colOm κ) Y Z T δ _).1).2 (hE κ hκ).2) G).mono
    (G.chkEmb.forall_mem.2 fun ξ hξ => ?_)
  obtain ⟨ζ, hζ, h4⟩ := he' κ hκ ξ hξ
  exact ⟨_, G.chkEmb.mem_iff.2 hζ, by rw [← G.chkEmb.map_app, h4, G.chkEmb.map_app]⟩

end Generic

/-! ### The number of the functions on `ω` in the extensions -/

section Bounds

variable {V : Type u} [L.Structure V] [IsZFC V] {Y S δ : V}

/-- In an extension by a poset in `V_δ`, `δ` inaccessible, the set `Y^ω` injects into `δ` for
`Y ∈ V_δ`. -/
theorem funcs_chk_leC_small (hδ : IsInacc δ) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs δ)
    (hY : Y ∈ Vs δ) (G : Generic ℙ) : funcs omega (G.chkEmb Y) ≼ᶜ G.chkEmb δ := by
  have h1 : IsInacc (G.chkEmb δ) := G.isInacc_chk hδ hP
  refine (leC_of_subset fun x hx => ?_).trans h1.Vs_leC
  have hl : IsLim (G.chkEmb δ) := h1.1.1
  exact isTrans_mem_Vs hl (mem_funcs.1 hx).1
    (prod_mem_Vs hl (ord_mem_Vs hl h1.2.1) (Generic.chkEmb_mem_Vs G hδ.1.1.1 hY))

/-- The functions with domain in the countable tower and values in `V_l`, `l < δ`, are elements of
`V_δ`. -/
theorem fnS_condQ_subset (hl : IsLim δ) {l : V} (hlδ : l ∈ δ) : fnS (condQ δ) (Vs l) ⊆ Vs δ :=
    fun f hf => by
  obtain ⟨h1, h2, h3⟩ := mem_fnS.1 hf
  exact isTrans_mem_Vs hl (h2.isFunc h3).1
    (prod_mem_Vs hl (mem_condQ.1 h1).1 (Vs_mem_Vs hl hlδ))

/-- In an extension by the countable stationary tower at a Woodin cardinal `δ` the set `Y^ω` injects
into `δ` for `Y ∈ V_δ`: each `x ∈ Y^ω` is represented in the generic ultrapower by a function in
`V_δ`. -/
theorem funcs_chk_leC_tower {hl : IsLim δ} (hδ : HasStrongEmb δ) (hY : Y ∈ Vs δ)
    (J : Generic (towerQ δ hl)) : funcs omega (J.chkEmb Y) ≼ᶜ J.chkEmb δ := by
  let i := J.chkEmb
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl hδ
  let K := J.uf (.countable hl)
  -- a level that contains the functions from `ω` to `Y`
  have hFV : funcs omega Y ∈ Vs δ := isTrans_mem_Vs hl (fun f hf => mem_power.2 (mem_funcs.1 hf).1)
    (power_mem_Vs hl (prod_mem_Vs hl (ord_mem_Vs hl hδ.1.2.1) hY))
  let F₀ : K.Fnc := J.cstFnc (.countable hl) (funcs omega Y)
  have hF₀V : F₀.val ∈ Vs δ := by
    have h1 := isFunc_cstF (N := upair (funcs omega Y) (funcs omega Y)) (x := funcs omega Y)
      (by simp)
    exact isTrans_mem_Vs hl h1.1 (prod_mem_Vs hl (one_mem_Vs hl) (upair_mem_Vs hl hFV hFV))
  obtain ⟨l, hlδ, hlim, hF₀l, -⟩ := hδ.1.smallCard.exists_isLim ((mem_Vs hl.1).1 hF₀V)
  have hF₀ : F₀.val ∈ Vs l := (mem_Vs hlim.1).2 hF₀l
  let S : V := fnS (condQ δ) (Vs l)
  obtain ⟨g, hg⟩ := hπ.amenable S
  obtain ⟨c, hc, hc'⟩ := hπ.exists_jmap Y
  have hcinj : ∀ y y', y ∈ i Y → y' ∈ i Y → app c y = app c y' → y = y' := fun y y' hy hy' h => by
    obtain ⟨y, hyY, rfl⟩ := i.mem_map.1 hy
    obtain ⟨y', hyY', rfl⟩ := i.mem_map.1 hy'
    rw [hc' y hyY, hc' y' hyY'] at h
    have h4 : K.j y = K.j y' := hπ.emb.eq_iff.1 h
    exact congrArg i ((up_j_iff (P := fun _ c => c 0 = c 1) (by prove_up) K ![y, y']).1 h4)
  -- the function of `V_δ` that represents an element of `Y^ω`
  have key : ∀ x, x ∈ funcs omega (i Y) → ∃ f : K.Fnc, f.val ∈ S ∧ π (K.cls f) = cmp c x :=
      fun x hx => by
    have hx := mem_funcs.1 hx
    have h1 : IsFn (cmp c x) omega := isFn_cmpS hx
    have h2 : ∀ n, n ∈ (omega : J.Ext) → ∃ y, y ∈ Y ∧ app (cmp c x) n = π (K.j y) := fun n hn => by
      obtain ⟨y, hy, h3⟩ := i.mem_map.1 (hx.app_mem hn)
      exact ⟨y, hy, by rw [app_cmp_of_isFunc hx hn, h3, hc' y hy]⟩
    obtain ⟨a, ha⟩ := hπ.exists_eq_of_isFn hl hδ h1 fun n hn => by
      obtain ⟨y, -, h3⟩ := h2 n hn; exact ⟨_, h3.symm⟩
    have h3 : IsFunc a omega (K.j Y) := by
      rw [← hπ.emb.isFunc_iff, hπ.emb.map_omega, hπ.emb_apply, ha]
      refine h1.isFunc fun n hn => ?_
      obtain ⟨y, hy, h4⟩ := h2 n hn
      rw [h4]; exact hπ.mem_j.2 hy
    have h4 : a ∈ K.j (funcs omega Y) := by
      have h5 : K.j (funcs omega Y) = funcs omega (K.j Y) :=
        (up_j_iff (P := fun _ c => c 0 = funcs omega (c 1)) (by prove_up) K
          ![funcs omega Y, Y]).2 rfl
      rw [h5]; exact mem_funcs.2 h3
    obtain ⟨f₁, rfl⟩ := K.cls_surjective a
    obtain ⟨f₂, h5, h6⟩ := exists_fnS_of_mem (isTrans_Vs hlim.1)
      ⟨∅, ord_mem_Vs hlim (empty_mem_lim hlim)⟩ (mem_fnS_of F₀ hlim hF₀) (f₁ := f₁) (by
        rw [cls_cstFnc]; exact h4)
    exact ⟨f₂, h5, by rw [h6, ha]⟩
  obtain ⟨m, hm, hm'⟩ := exists_fn (R := fun x φ => φ ∈ i S ∧ dom φ ∈ J.gen ∧
      opair φ (cmp c x) ∈ g) (funcs omega (i Y)) fun x hx => by
    obtain ⟨f, hf, h1⟩ := key x hx
    exact ⟨i f.val, i.mem_iff.2 hf, dom_mem_gen.2 f.dm_mem, (hg f hf _).2 h1.symm⟩
  have h1 : funcs omega (i Y) ≼ᶜ i S := by
    refine ⟨m, hm.isFunc fun x hx => (hm' x hx).1, fun x x' hx hx' h => ?_⟩
    obtain ⟨h2, h3, h4⟩ := hm' x hx
    obtain ⟨-, -, h5⟩ := hm' x' hx'
    rw [← h] at h5
    obtain ⟨φ, hφ, h6⟩ := i.mem_map.1 h2
    rw [h6] at h3 h4 h5
    have hφJ : dom φ ∈ J := dom_mem_gen.1 h3
    let f : K.Fnc := J.toFnc (.countable hl) hφ hφJ
    have h7 : cmp c x = cmp c x' := ((hg f hφ _).1 h4).trans ((hg f hφ _).1 h5).symm
    have hx := mem_funcs.1 hx
    have hx' := mem_funcs.1 hx'
    refine hx.isFn.ext hx'.isFn fun n hn => hcinj _ _ (hx.app_mem hn) (hx'.app_mem hn) ?_
    rw [← app_cmp_of_isFunc hx hn, h7, app_cmp_of_isFunc hx' hn]
  exact h1.trans (i.leC ((leC_of_subset (fnS_condQ_subset hl hlδ)).trans hδ.1.Vs_leC))

end Bounds

end DerivedModel
