module

public import DerivedModel.Section7.Defs

/-!
# Submodels that capture the antichains of all towers at successor Woodin cardinals

The construction in the proof of Sublemma 7.7 of J. R. Steel, *The derived model theorem*. Let `l`
be a limit of Woodin cardinals and `b` a condition of the countable tower `ℚ_{<l}`.

* `TowerAlg l Λ g c σ u t w d J`: the structure `(V_Λ, ∈, g, c)` has parameters for all the towers
  `ℚ_{<δ}` at Woodin cardinals `δ < l`. In particular `d(δ)` is a bound below `δ` of the Woodin
  cardinals below a successor Woodin cardinal `δ` (`exists_towerAlg`).
* `TowerAlg.exists_capture_one`: one predense set `A ∈ X` of `ℚ_{<δ}`, `δ ∈ X`, is captured by a
  larger submodel with the same trace on `V_γ`, for a given `γ ∈ X ∩ δ`.
* `TowerAlg.exists_capture_tower`: all the predense sets of `ℚ_{<δ}` are captured, again without a
  change of the trace on `V_γ`.
* `Untreated l b X δ`: the submodel `X` does not capture all the predense sets of `ℚ_{<δ}` that it
  contains, where `δ ∈ X` is a successor Woodin cardinal below `l` with `⋃b ∈ V_δ`.
  `Before l b d X Y`: the relation of an earlier member `X` to a later member `Y` of the chain.
* `exists_captureAll`: a countable elementary submodel of `V_Λ` with a given parameter whose trace
  on `⋃b` belongs to `b`, and that captures all the predense sets of `ℚ_{<δ}` in it, for every
  successor Woodin cardinal `δ` in it with `⋃b ∈ V_δ`.

The submodel is a member of a continuous chain of length `ω₁`. At a successor stage the least tower
that is not treated yet is treated, and Fodor's lemma shows that no tower is left at some stage.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-! ### The parameters of the algebra -/

section Alg

variable [IsZFC V] {l Λ g c c₀ σ u t w d J X A δ γ η b : V}

/-- An algebra on `V_Λ` with the parameters for the towers at the Woodin cardinals below `l`: `σ` is
the successor of the rank, `u` adds a point to a finite set, `t` is the successor on `ω`, `w` is the
function `α ↦ V_α`, `d` bounds the Woodin cardinals below a successor Woodin cardinal, and `J`
chooses a good `κ` for a predense set of the tower at `δ` and an ordinal below `δ`. -/
structure TowerAlg (l Λ g c σ u t w d J : V) : Prop where
  lim : IsLim Λ
  alg : IsAlg (Vs Λ) g c
  l_mem : l ∈ Λ
  l_lim : IsLim l
  par : ∀ X, IsElem (Vs Λ) g c X → ∅ ∈ X ∧ (σ ∈ X ∧ u ∈ X) ∧ (t ∈ X ∧ w ∈ X) ∧ d ∈ X ∧ J ∈ X
  σ_app : ∀ z, z ∈ Vs l → app σ z = succ (rk z)
  u_app : ∀ s x, s ∈ fins (Vs l) → x ∈ Vs l → app u (opair s x) = s ∪ upair x x
  t_app : ∀ k, k ∈ (omega : V) → app t k = succ k
  w_app : ∀ α, α ∈ l → app w α = Vs α
  d_app : ∀ δ, δ ∈ l → IsWoodin δ → ¬ IsLimWoodin δ →
    app d δ ∈ δ ∧ ∀ η, η ∈ δ → IsWoodin η → η ∈ app d δ
  J_app : ∀ δ A γ, δ ∈ l → IsWoodin δ → Predense (condQ δ) A → γ ∈ δ →
    ∃ κ h, app J (opair δ (opair A γ)) = opair κ h ∧ κ ∈ δ ∧ γ ∈ κ ∧ GoodAt A κ h

/-- The Woodin cardinals below a successor Woodin cardinal are bounded below it. -/
theorem exists_woodin_bound (hδ : IsWoodin δ) (h : ¬ IsLimWoodin δ) :
    ∃ α, α ∈ δ ∧ ∀ η, η ∈ δ → IsWoodin η → η ∈ α := by
  have hl : IsLim δ := hδ.1.1.1
  by_contra hcon
  push Not at hcon
  refine h ⟨hl, fun α hα => ?_⟩
  obtain ⟨η, h1, h2, h3⟩ := hcon _ (hl.2.2 α hα)
  have hη := hl.1.mem h1
  have hαO := hl.1.mem hα
  exact ⟨η, h1, (hη.trichotomy hαO).elim (fun h4 => (h3 (mem_succ.2 (.inl h4))).elim) fun h4 =>
    h4.elim (fun h5 => (h3 (mem_succ.2 (.inr h5))).elim) id, h2⟩

/-- The algebra on `V_Λ` exists, with any additional parameter `c₀ ∈ V_Λ`. -/
theorem exists_towerAlg (hlim : IsLim l) (hωl : omega ∈ l) (hΛ : IsLim Λ) (hlΛ : l ∈ Λ)
    (hc : c₀ ∈ Vs Λ) : ∃ g c σ u t w d J, TowerAlg l Λ g c σ u t w d J ∧
      ∀ X, IsElem (Vs Λ) g c X → c₀ ∈ X := by
  have hlO := hlim.1
  have hlV : l ∈ Vs Λ := ord_mem_Vs hΛ hlΛ
  have hVl : Vs l ∈ Vs Λ := Vs_mem_Vs hΛ hlΛ
  have hωΛ : omega ∈ Vs Λ := ord_mem_Vs hΛ (hΛ.1.trans hωl hlΛ)
  -- the choice of `κ` and `h`
  let W : V := prod l (power (prod (prod (power (Vs l)) omega) (Vs l)))
  have hW : W ∈ Vs Λ :=
    prod_mem_Vs hΛ hlV (power_mem_Vs hΛ
      (prod_mem_Vs hΛ (prod_mem_Vs hΛ (power_mem_Vs hΛ hVl) hωΛ) hVl))
  let a : V := prod l (prod (power (Vs l)) l)
  have ha : a ∈ Vs Λ := prod_mem_Vs hΛ hlV (prod_mem_Vs hΛ (power_mem_Vs hΛ hVl) hlV)
  obtain ⟨J, hJ, hJ'⟩ :=
    exists_fn (R := fun z y =>
      y ∈ W ∧ (IsWoodin (pfst z) → Predense (condQ (pfst z)) (pfst (psnd z)) →
        psnd (psnd z) ∈ pfst z → pfst y ∈ pfst z ∧ psnd (psnd z) ∈ pfst y ∧
          GoodAt (pfst (psnd z)) (pfst y) (psnd y))) a fun z hz => by
      obtain ⟨δ, q, hδ, -, rfl⟩ := mem_prod.1 hz
      by_cases h : IsWoodin δ ∧ Predense (condQ δ) (pfst q) ∧ psnd q ∈ δ
      · obtain ⟨κ, h, h1, h2, h3, h4⟩ := h.1.hasStrongEmb.exists_goodAt h.2.1 h.2.2
        have h5 : Vs (succ κ) ⊆ Vs l :=
          Vs_mono h3.1.1.succ hlO (hlO.1 _ (hlim.2.2 _ (hlO.trans h1 hδ)))
        refine ⟨opair κ h, opair_mem_prod.2 ⟨hlO.trans h1 hδ, mem_power.2 fun p hp => ?_⟩,
          fun _ _ _ => by simpa using ⟨h1, h2, h3⟩⟩
        obtain ⟨q, z, hq, hz, rfl⟩ := mem_prod.1 (h4.1 p hp)
        obtain ⟨s, k, hs, hk, rfl⟩ := mem_prod.1 hq
        exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨mem_power.2 (Subset.trans (fins_subset hs) h5),
          hk⟩, h5 z hz⟩
      · exact ⟨opair ∅ ∅, opair_mem_prod.2 ⟨empty_mem_lim hlim,
            mem_power.2 fun z hz => (notMem_empty z hz).elim⟩, fun h1 h2 h3 => by
          simp only [pfst_opair, psnd_opair] at h1 h2 h3; exact (h ⟨h1, h2, h3⟩).elim⟩
  have hJΛ : J ∈ Vs Λ :=
    isTrans_mem_Vs hΛ (hJ.isFunc fun z hz => (hJ' z hz).1).1 (prod_mem_Vs hΛ ha hW)
  -- the bounds of the Woodin cardinals
  obtain ⟨d, hd, hd'⟩ :=
    exists_fn (R := fun δ α => α ∈ l ∧ (IsWoodin δ → ¬ IsLimWoodin δ →
      α ∈ δ ∧ ∀ η, η ∈ δ → IsWoodin η → η ∈ α)) l fun δ hδ => by
      by_cases h : IsWoodin δ ∧ ¬ IsLimWoodin δ
      · obtain ⟨α, h1, h2⟩ := exists_woodin_bound h.1 h.2
        exact ⟨α, hlO.trans h1 hδ, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, empty_mem_lim hlim, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  have hdΛ : d ∈ Vs Λ :=
    isTrans_mem_Vs hΛ (hd.isFunc fun z hz => (hd' z hz).1).1 (prod_mem_Vs hΛ hlV hlV)
  -- the other functions
  have hfn : ∀ {x y : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)),
      x ∈ Vs Λ → y ∈ Vs Λ → (∀ z, z ∈ x → F z ∈ y) → lam x F ∈ Vs Λ := fun {x y F} hF hx hy h =>
    isTrans_mem_Vs hΛ
      (((isFn_lam x hF).isFunc (y := y) fun z hz => by rw [app_lam hz hF]; exact h z hz).1)
      (prod_mem_Vs hΛ hx hy)
  let σ : V := lam (Vs l) fun z => succ (rk z)
  let u : V := lam (prod (power (Vs l)) (Vs l)) fun q => pfst q ∪ upair (psnd q) (psnd q)
  let t : V := lam omega succ
  let w : V := lam l Vs
  have hσ : σ ∈ Vs Λ := hfn (by prove_def) hVl hlV fun z hz => hlim.2.2 _ ((mem_Vs hlO).1 hz)
  have hu : u ∈ Vs Λ :=
      hfn (by prove_def) (prod_mem_Vs hΛ (power_mem_Vs hΛ hVl) hVl) (power_mem_Vs hΛ hVl)
        fun q hq => by
    obtain ⟨s, x, hs, hx, rfl⟩ := mem_prod.1 hq
    rw [pfst_opair, psnd_opair]
    refine mem_power.2 fun z hz => (mem_union.1 hz).elim (mem_power.1 hs z) fun h => ?_
    rw [mem_upair, or_self] at h; exact h ▸ hx
  have ht : t ∈ Vs Λ := hfn (by prove_def) hωΛ hωΛ fun k hk => succ_mem_omega hk
  have hw : w ∈ Vs Λ := hfn (by prove_def) hlV hVl fun α hα => Vs_mem_Vs hlim hα
  have h0 : ∅ ∈ Vs Λ := ord_mem_Vs hΛ (empty_mem_lim hΛ)
  have hp : ∀ {x y : V}, x ∈ Vs Λ → y ∈ Vs Λ → opair x y ∈ Vs Λ := opair_mem_Vs hΛ
  let c : V := opair c₀ (opair ∅ (opair (opair σ u) (opair (opair t w) (opair d J))))
  obtain ⟨g, hg⟩ := exists_isAlg hΛ
  have hB : IsAlg (Vs Λ) g c := hg c (hp hc (hp h0 (hp (hp hσ hu) (hp (hp ht hw) (hp hdΛ hJΛ)))))
  have hpar : ∀ X, IsElem (Vs Λ) g c X → c₀ ∈ X ∧ ∅ ∈ X ∧ (σ ∈ X ∧ u ∈ X) ∧ (t ∈ X ∧ w ∈ X) ∧
      d ∈ X ∧ J ∈ X := fun X hX => by
    have hsk := isElem_iff.1 hX
    have h1 : ∀ {x y : V}, opair x y ∈ X → x ∈ X ∧ y ∈ X :=
      fun h => ⟨by simpa using hsk.fst hB h, by simpa using hsk.snd hB h⟩
    obtain ⟨h2, h3⟩ := h1 hsk.const
    obtain ⟨h4, h5⟩ := h1 h3
    obtain ⟨h6, h7⟩ := h1 h5
    obtain ⟨h8, h9⟩ := h1 h7
    exact ⟨h2, h4, h1 h6, h1 h8, h1 h9⟩
  refine ⟨g, c, σ, u, t, w, d, J, ⟨hΛ, hB, hlΛ, hlim, fun X hX => (hpar X hX).2,
    fun z hz => app_lam hz, fun s x hs hx => ?_, fun k hk => app_lam hk, fun α hα => app_lam hα,
    fun δ hδ => (hd' δ hδ).2, fun δ A γ hδ hW hA hγ => ?_⟩, fun X hX => (hpar X hX).1⟩
  · rw [app_lam (opair_mem_prod.2 ⟨mem_power.2 (fins_subset hs), hx⟩), pfst_opair, psnd_opair]
  · have hz : opair δ (opair A γ) ∈ a :=
        opair_mem_prod.2 ⟨hδ, opair_mem_prod.2 ⟨mem_power.2 fun z hz =>
      Vs_mono (hlO.mem hδ) hlO (hlO.1 _ hδ) z (mem_condQ.1 (hA.1 z hz)).1, hlO.trans hγ hδ⟩⟩
    obtain ⟨h1, h2⟩ := hJ' _ hz
    obtain ⟨κ, h, -, -, h3⟩ := mem_prod.1 h1
    rw [h3] at h2
    simp only [pfst_opair, psnd_opair] at h2
    exact ⟨κ, h, h3, h2 hW hA hγ⟩

namespace TowerAlg

variable (T : TowerAlg l Λ g c σ u t w d J)
include T

theorem omega_subset (hX : IsElem (Vs Λ) g c X) : omega ⊆ X := fun k hk => by
  obtain ⟨h0, -, ⟨ht, -⟩, -⟩ := T.par X hX
  exact omega_induction (P := fun k => k ∈ X) (by prove_def) h0 (fun k hk ih => by
    rw [← T.t_app k hk]; exact (isElem_iff.1 hX).app_mem T.lim T.alg ht ih) hk

/-- The finite subsets of `X ∩ V_l` belong to `X`. -/
theorem fins_subset (hX : IsElem (Vs Λ) g c X) : fins (X ∩ Vs l) ⊆ X := fun s hs => by
  obtain ⟨h0, ⟨-, hu⟩, -⟩ := T.par X hX
  have hsk := isElem_iff.1 hX
  have h1 : X ∩ Vs l ⊆ Vs l := fun z hz => (mem_inter.1 hz).2
  refine (fins_induction (P := fun s => s ∈ X ∧ s ∈ fins (Vs l)) ⟨h0, empty_mem_fins _⟩
    (fun s x _ hx ih => ?_) hs (by prove_def)).1
  obtain ⟨hx, hx'⟩ := mem_inter.1 hx
  refine ⟨?_, insert_mem_fins ih.2 hx'⟩
  rw [← T.u_app s x ih.2 hx']
  exact hsk.app_mem T.lim T.alg hu (hsk.opair _ _ ih.1 hx)

/-- The parameters for the end-extensions at `κ ∈ X`. -/
theorem tools (hX : IsElem (Vs Λ) g c X) {κ : V} (hκ : κ ∈ X) (hκl : κ ∈ l) : Tools κ X σ u t := by
  obtain ⟨h0, ⟨hσ, hu⟩, ⟨ht, hw⟩, -⟩ := T.par X hX
  have hlO := T.l_lim.1
  have h1 : Vs (succ κ) ⊆ Vs l := Vs_mono (hlO.mem hκl).succ hlO (hlO.1 _ (T.l_lim.2.2 κ hκl))
  exact ⟨h0, by rw [← T.w_app κ hκl]; exact (isElem_iff.1 hX).app_mem T.lim T.alg hw hκ,
    hσ, fun z hz => T.σ_app z (Vs_mono (hlO.mem hκl) hlO (hlO.1 κ hκl) z hz),
    hu, fun s x hs hx => T.u_app s x (fins_mono h1 s hs) (h1 x hx), ht, T.t_app⟩

/-- **One predense set.** The submodel `X` has a countable extension with the same trace on `V_γ`
that captures a given predense set `A ∈ X` of the tower at the Woodin cardinal `δ ∈ X`. The captured
element belongs to `V_κ` for some `κ ∈ X` between `γ` and `δ`. -/
theorem exists_capture_one (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hδl : δ ∈ l)
    (hδ : IsWoodin δ) (hδX : δ ∈ X) (hA : A ∈ X) (hAp : Predense (condQ δ) A) (hγ : γ ∈ X)
    (hγδ : γ ∈ δ) :
    ∃ Y κ, IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega ∧ X ⊆ Y ∧ Y ∩ Vs γ = X ∩ Vs γ ∧ κ ∈ X ∧ κ ∈ δ ∧
      γ ∈ κ ∧ ∃ a, a ∈ A ∧ a ∈ Y ∧ a ∈ Vs κ ∧ Y ∩ sUnion a ∈ a := by
  have hsk := isElem_iff.1 hX
  have hB := T.alg
  have hΛ := T.lim
  obtain ⟨κ, h, hJ, hκδ, hγκ, hκl, hG⟩ := T.J_app δ A γ hδl hδ hAp hγδ
  have hκh : opair κ h ∈ X := by
    rw [← hJ]
    exact hsk.app_mem hΛ hB (T.par X hX).2.2.2.2 (hsk.opair _ _ hδX (hsk.opair _ _ hA hγ))
  have hκX : κ ∈ X := by simpa using hsk.fst hB hκh
  have hhX : h ∈ X := by simpa using hsk.snd hB hκh
  have hκl' : κ ∈ l := T.l_lim.1.trans hκδ hδl
  have hT := T.tools hX hκX hκl'
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have h1 : X ∩ Vs (succ κ) ⊆ X := fun z hz => (mem_inter.1 hz).1
  have h2 : X ∩ Vs (succ κ) ⊆ Vs (succ κ) := fun z hz => (mem_inter.1 hz).2
  obtain ⟨Y, hY, hYX, b, hb, hbD, hbY⟩ :=
    hT.exists_capture hΛ hB hX hκl (hΛ.1.trans hκl' T.l_mem) hω₁ (hω₁.sizeLt_iff.2 hXω)
      (hG _ h2 ((leC_of_subset h1).trans hXω) fun s hs k hk hkT =>
        mem_inter.2 ⟨hsk.app_mem hΛ hB hhX
          (hsk.opair _ _ (hT.fins_mem hΛ hB hX h1 h2 hs) (T.omega_subset hX k hk)), hkT⟩)
  obtain ⟨hYe, hYω⟩ := mem_xP.1 hY
  refine ⟨Y, κ, hYe, hω₁.sizeLt_iff.1 hYω, hYX.1, ext fun z => ?_, hκX, hκδ, hγκ, b,
    (opair_mem_prod.1 (mem_inter.1 hbD).1).2, hb,
    ((isTrans_Vs hκl.1).of_opair_mem (mem_inter.1 hbD).2).2, hbY⟩
  simp only [mem_inter]
  refine and_congr_left fun hz => (hYX.mem_iff ?_).symm
  exact Vs_mono (hκl.1.mem hγκ) (isOrd_dl hκl.1 X)
    (fun β hβ => mem_sUnion.2 ⟨γ, mem_inter.2 ⟨hγ, hγκ⟩, hβ⟩) z hz

/-- **One tower.** The submodel `X` has a countable extension with the same trace on `V_η` that
captures all the predense sets of the tower at the Woodin cardinal `δ ∈ X` that it contains. -/
theorem exists_capture_tower (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hδl : δ ∈ l)
    (hδ : IsWoodin δ) (hδX : δ ∈ X) (hη : η ∈ X) (hηδ : η ∈ δ) :
    ∃ Y, IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega ∧ X ⊆ Y ∧ Y ∩ Vs η = X ∩ Vs η ∧
      CapturesAll (condQ δ) Y := by
  have hδO : IsOrd δ := hδ.1.1.1.1
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  let S : V := sep (prod (xP ω₁ (Vs Λ) g c) δ) fun x => psnd x ∈ pfst x ∧ δ ∈ pfst x
  have hS : ∀ {Y γ}, opair Y γ ∈ S ↔ (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ γ ∈ δ ∧ γ ∈ Y ∧ δ ∈ Y :=
      fun {Y γ} => by
    rw [show opair Y γ ∈ S ↔ _ from mem_sep, opair_mem_prod, mem_xP, hω₁.sizeLt_iff, pfst_opair,
      psnd_opair, and_assoc]
  have hS' : ∀ x, x ∈ S → ∃ Y γ, x = opair Y γ := fun x hx => by
    obtain ⟨Y, γ, -, -, h⟩ := mem_prod.1 ((mem_sep).1 hx).1; exact ⟨Y, γ, h⟩
  -- the steps
  let R : V → V → V → Prop :=
    fun A x y => pfst x ⊆ pfst y ∧ psnd x ⊆ psnd y ∧ pfst y ∩ Vs (psnd x) = pfst x ∩ Vs (psnd x) ∧
      (Predense (condQ δ) A →
        ∃ a, a ∈ A ∧ a ∈ pfst y ∧ a ∈ Vs (psnd y) ∧ pfst y ∩ sUnion a ∈ a)
  obtain ⟨f, hf, hf0, hf1, hf2⟩ :=
    exists_dc_tasks (S := S) (s₀ := opair X η) (Z := pfst) (R := R) (by prove_def) (by prove_def)
      (hS.2 ⟨⟨hX, hXω⟩, hηδ, hη, hδX⟩)
      (fun x hx => by obtain ⟨Y, γ, rfl⟩ := hS' x hx; rw [pfst_opair]; exact (hS.1 hx).1.2)
      (fun x hx => by obtain ⟨Y, γ, rfl⟩ := hS' x hx; rw [pfst_opair]; exact ⟨γ, (hS.1 hx).2.2.1⟩)
      fun A x hx hA => by
      obtain ⟨Y, γ, rfl⟩ := hS' x hx
      obtain ⟨⟨h1, h2⟩, h3, h4, h4'⟩ := hS.1 hx
      simp only [R, pfst_opair, psnd_opair] at hA ⊢
      by_cases hAp : Predense (condQ δ) A
      · obtain ⟨Y', κ, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
          T.exists_capture_one h1 h2 hδl hδ h4' hA hAp h4 h3
        exact ⟨opair Y' κ, hS.2 ⟨⟨h5, h6⟩, h10, h7 κ h9, h7 δ h4'⟩, by simpa using h7, by
            simpa using ⟨h7, (hδO.mem h10).1 γ h11, h8, fun _ => h12⟩⟩
      · exact ⟨opair Y γ, hx, by simpa using Subset.refl Y, by
            simpa using ⟨Subset.refl Y, Subset.refl γ, fun h => (hAp h).elim⟩⟩
  have hfS : ∀ i, i ∈ (omega : V) → (IsElem (Vs Λ) g c (pfst (app f i)) ∧ pfst (app f i) ≼ᶜ omega) ∧
      psnd (app f i) ∈ δ ∧ psnd (app f i) ∈ pfst (app f i) := fun i hi => by
    have h1 := hf.app_mem hi
    obtain ⟨Y, γ, h2⟩ := hS' _ h1
    rw [h2] at h1 ⊢
    rw [pfst_opair, psnd_opair]
    obtain ⟨h3, h4, h5, -⟩ := hS.1 h1
    exact ⟨h3, h4, h5⟩
  let F : V → V := fun i => pfst (app f i)
  let E : V → V := fun i => psnd (app f i)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hE : DT fun c : Fin 1 → V => E (c 0) := by prove_def
  have hF1 : ∀ i, i ∈ (omega : V) → F i ⊆ F (succ i) := fun i hi => let ⟨_, h⟩ := hf1 i hi; h.1
  have hE1 : ∀ i, i ∈ (omega : V) → E i ⊆ E (succ i) := fun i hi => let ⟨_, h⟩ := hf1 i hi; h.2.1
  have hEO : ∀ i, i ∈ (omega : V) → IsOrd (E i) := fun i hi => hδO.mem (hfS i hi).2.1
  have hU : ∀ {j}, j ∈ (omega : V) → bigU omega F ∩ Vs (E j) = F j ∩ Vs (E j) :=
    bigU_inter_Vs hF hE hEO hE1 hF1 fun i hi => let ⟨_, h⟩ := hf1 i hi; h.2.2.1
  have h0 : F ∅ = X ∧ E ∅ = η := by simp only [F, E, hf0, pfst_opair, psnd_opair, and_self]
  have hsub : ∀ {j}, j ∈ (omega : V) → F j ⊆ bigU omega F :=
    fun hj z hz => (mem_bigU hF).2 ⟨_, hj, hz⟩
  refine ⟨bigU omega F, isElem_bigU hF hF1 fun i hi => (hfS i hi).1.1,
      hω₁.sizeLt_iff.1 (hω₁.smallCard.bigU hω₁.smallCard.omega_lt hF fun i hi =>
    hω₁.sizeLt_iff.2 (hfS i hi).1.2), ?_, ?_, fun A hA hAp => ?_⟩
  · have := hsub empty_mem_omega; rwa [h0.1] at this
  · have := hU empty_mem_omega; rwa [h0.1, h0.2] at this
  · obtain ⟨j, hj, hA⟩ := (mem_bigU hF).1 hA
    obtain ⟨i, hi, -, -, -, -, h3⟩ := hf2 j A hj hA
    obtain ⟨a, haA, haF, haV, h4⟩ := h3 hAp
    have hi' := succ_mem_omega hi
    refine ⟨a, haA, hsub hi' a haF, ?_⟩
    rwa [show bigU omega F ∩ sUnion a = F (succ i) ∩ sUnion a from ext fun z => ?_]
    simp only [mem_inter]
    refine and_congr_left fun hz => ?_
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    have htr := isTrans_Vs (hEO _ hi')
    have h5 : z ∈ bigU omega F ∩ Vs (E (succ i)) ↔ z ∈ F (succ i) ∩ Vs (E (succ i)) := by
      rw [hU hi']
    simpa only [mem_inter, htr y (htr a haV y hy) z hz, and_true] using h5

end TowerAlg

end Alg

/-! ### The chain -/

section Chain

section ZF

variable [IsZF V] {n : ℕ} {l b d X Y δ δ' ζ : V}

/-- The successor Woodin cardinals `δ < l` with `⋃b ∈ V_δ`. -/
def SuccAbove (l b δ : V) : Prop := δ ∈ l ∧ IsWoodin δ ∧ ¬ IsLimWoodin δ ∧ sUnion b ∈ Vs δ

/-- The submodel `X` contains a predense set of the tower at the successor Woodin cardinal `δ ∈ X`
that it does not capture. -/
def Untreated (l b X δ : V) : Prop := δ ∈ X ∧ SuccAbove l b δ ∧ ¬ CapturesAll (condQ δ) X

/-- The least untreated successor Woodin cardinal of `X`. -/
def LeastUntreated (l b X δ : V) : Prop :=
  Untreated l b X δ ∧ ∀ δ', δ' ∈ δ → ¬ Untreated l b X δ'

/-- An ordinal below `δ` that is above the rank of `b` and the Woodin cardinals below `δ`. The step
of the chain that treats `δ` keeps the trace on `V_{lev(δ)}`: then the trace on `⋃b` is the same,
and no new predense set of a tower at a smaller Woodin cardinal appears. The supremum of the Woodin
cardinals below `δ`, which is the level of the paper, is not enough for either (see `sublemma7_7`).
-/
noncomputable def lev (b d δ : V) : V := app d δ ∪ succ (rk b)

/-- The relation of an earlier member `X` to a later member `Y` of the chain: if `δ` is the least
untreated successor Woodin cardinal of `X`, then those of `Y` are larger than `δ`, and `X` and `Y`
have the same trace on `V_{lev(δ)}`. -/
def Before (l b d X Y : V) : Prop := X ⊆ Y ∧ ∀ δ, LeastUntreated l b X δ →
  (∀ δ', Untreated l b Y δ' → δ ∈ δ') ∧ Y ∩ Vs (lev b d δ) = X ∩ Vs (lev b d δ)

@[defn] protected theorem DP.untreated {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => Untreated (f c) (g c) (h c) (k c) := by
  unfold Untreated SuccAbove IsLimWoodin; prove_def

@[defn] protected theorem DP.leastUntreated {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => LeastUntreated (f c) (g c) (h c) (k c) := by
  unfold LeastUntreated; prove_def

@[defn] protected theorem DP.before {f g h k m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hm : DT m) : DP fun c => Before (f c) (g c) (h c) (k c) (m c) := by
  unfold Before lev; prove_def

theorem SuccAbove.isLim (h : SuccAbove l b δ) : IsLim δ := h.2.1.1.1.1

/-- An untreated cardinal exists if and only if there is a least one. -/
theorem Untreated.exists_least (h : Untreated l b X δ) : ∃ δ, LeastUntreated l b X δ :=
  let ⟨δ', _, h1, h2⟩ := h.2.1.isLim.1.exists_least (P := fun δ => Untreated l b X δ) h (by prove_def)
  ⟨δ', h1, h2⟩

theorem LeastUntreated.unique (h : LeastUntreated l b X δ) (h' : LeastUntreated l b X δ') : δ = δ' :=
  (h.1.2.1.isLim.1.trichotomy h'.1.2.1.isLim.1).elim (fun h1 => (h'.2 _ h1 h.1).elim) fun h1 =>
    h1.elim id fun h2 => (h.2 _ h2 h'.1).elim

/-- If `X ⊆ Y` have the same trace on `V_ζ`, `δ < ζ`, and `X` captures all the predense sets of
`ℚ_{<δ}` in it, then so does `Y`. -/
theorem capturesAll_of_trace (hζ : IsOrd ζ) (hδ : IsLim δ) (hδζ : δ ∈ ζ) (hXY : X ⊆ Y)
    (htr : Y ∩ Vs ζ = X ∩ Vs ζ) (h : CapturesAll (condQ δ) X) : CapturesAll (condQ δ) Y := by
  have hmem : ∀ z, z ∈ Vs ζ → (z ∈ Y ↔ z ∈ X) := fun z hz => by
    have h1 : z ∈ Y ∩ Vs ζ ↔ z ∈ X ∩ Vs ζ := by rw [htr]
    simpa only [mem_inter, hz, and_true] using h1
  intro D hD hDp
  have hDV : D ∈ Vs ζ := by
    refine Vs_mono hδ.1.succ hζ (fun z hz => ?_) D ?_
    · rcases mem_succ.1 hz with h1 | rfl
      · exact hζ.trans h1 hδζ
      · exact hδζ
    · rw [Vs_succ hδ.1, mem_power]; exact fun a ha => (mem_condQ.1 (hDp.1 a ha)).1
  obtain ⟨a, haD, haX, ha⟩ := h D ((hmem D hDV).1 hD) hDp
  refine ⟨a, haD, hXY a haX, ?_⟩
  rwa [show Y ∩ sUnion a = X ∩ sUnion a from ext fun z => ?_]
  simp only [mem_inter]
  refine and_congr_left fun hz => hmem z ?_
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact isTrans_Vs hζ y (isTrans_Vs hζ a (isTrans_Vs hζ D hDV a haD) y hy) z hz

theorem mem_Vs_of_sUnion (hδ : IsLim δ) (h : sUnion b ∈ Vs δ) : b ∈ Vs δ :=
  isTrans_mem_Vs hδ (fun x hx => mem_power.2 fun _ hz => mem_sUnion.2 ⟨x, hx, hz⟩)
    (power_mem_Vs hδ h)

end ZF

namespace TowerAlg

variable [IsZFC V] {l Λ g c σ u t w d J X Y Z δ δ' b : V}
variable (T : TowerAlg l Λ g c σ u t w d J)
include T

theorem lev_mem (h : SuccAbove l b δ) : lev b d δ ∈ δ :=
  h.isLim.1.union_mem (T.d_app δ h.1 h.2.1 h.2.2.1).1
    (h.isLim.2.2 _ ((mem_Vs h.isLim.1).1 (mem_Vs_of_sUnion h.isLim h.2.2.2)))

theorem isOrd_lev (h : SuccAbove l b δ) : IsOrd (lev b d δ) := h.isLim.1.mem (T.lev_mem h)

/-- A successor Woodin cardinal `δ' < δ` is below the ordinal `lev(δ)`. -/
theorem mem_lev (h : SuccAbove l b δ) (h' : SuccAbove l b δ') (hδ : δ' ∈ δ) : δ' ∈ lev b d δ :=
  mem_union.2 (.inl ((T.d_app δ h.1 h.2.1 h.2.2.1).2 δ' hδ h'.2.1))

theorem lev_subset (h : SuccAbove l b δ) (h' : SuccAbove l b δ') (hδ : δ' ∈ δ) :
    lev b d δ' ⊆ lev b d δ := fun _ hz =>
  (T.isOrd_lev h).trans hz ((T.isOrd_lev h).trans (T.lev_mem h') (T.mem_lev h h' hδ))

omit T in
theorem mem_iff_of_trace {ζ z : V} (h : Y ∩ Vs ζ = X ∩ Vs ζ) (hz : z ∈ Vs ζ) : z ∈ Y ↔ z ∈ X := by
  have h1 : z ∈ Y ∩ Vs ζ ↔ z ∈ X ∩ Vs ζ := by rw [h]
  simpa only [mem_inter, hz, and_true] using h1

/-- **The successor stage.** If `X` has an untreated successor Woodin cardinal, the least one can be
treated. -/
theorem exists_before (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hbl : b ∈ Vs l) (hbX : b ∈ X)
    (hδ : LeastUntreated l b X δ) :
    ∃ Y, IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega ∧ Before l b d X Y := by
  have hδ' := hδ
  obtain ⟨⟨hδX, hδs, -⟩, hmin⟩ := hδ
  have hsk := isElem_iff.1 hX
  have hlev := T.lev_mem hδs
  have h1 : app d δ ∈ X := hsk.app_mem T.lim T.alg (T.par X hX).2.2.2.1 hδX
  have h2 : succ (rk b) ∈ X := by
    rw [← T.σ_app b hbl]; exact hsk.app_mem T.lim T.alg (T.par X hX).2.1.1 hbX
  have hO1 := hδs.isLim.1.mem (T.d_app δ hδs.1 hδs.2.1 hδs.2.2.1).1
  have hO2 : IsOrd (succ (rk b)) := (isOrd_rk b).succ
  have h3 : lev b d δ ∈ X := by
    rcases hO1.mem_or_subset hO2 with h | h
    · rwa [lev, show app d δ ∪ succ (rk b) = succ (rk b) from ext fun z => by
        rw [mem_union]; exact ⟨fun h4 => h4.elim (fun h5 => hO2.trans h5 h) id, .inr⟩]
    · rwa [lev, show app d δ ∪ succ (rk b) = app d δ from ext fun z => by
        rw [mem_union]; exact ⟨fun h4 => h4.elim id (h z), .inl⟩]
  obtain ⟨Y, hY, hYω, hXY, htr, hcap⟩ :=
    T.exists_capture_tower hX hXω hδs.1 hδs.2.1 hδX h3 hlev
  refine ⟨Y, hY, hYω, hXY, fun δ₁ h₁ => ?_⟩
  obtain rfl := hδ'.unique h₁
  refine ⟨fun δ' h' => ?_, htr⟩
  rcases h'.2.1.isLim.1.trichotomy hδs.isLim.1 with h | rfl | h
  · have h4 := T.mem_lev hδs h'.2.1 h
    have h5 := (mem_iff_of_trace htr
      ((mem_Vs (T.isOrd_lev hδs)).2 (by rwa [rk_ord h'.2.1.isLim.1]))).1 h'.1
    have h6 : CapturesAll (condQ δ') X := by_contra fun h7 => hmin δ' h ⟨h5, h'.2.1, h7⟩
    exact (h'.2.2 (capturesAll_of_trace (T.isOrd_lev hδs) h'.2.1.isLim h4 hXY htr h6)).elim
  · exact (h'.2.2 hcap).elim
  · exact h

omit T in
theorem Before.trace_sUnion {b d X Y δ : V} (hδ : IsOrd (lev b d δ)) (h : Before l b d X Y)
    (hX : LeastUntreated l b X δ) : Y ∩ sUnion b = X ∩ sUnion b := ext fun z => by
  simp only [mem_inter]
  refine and_congr_left fun hz => mem_iff_of_trace (h.2 δ hX).2 ?_
  have h1 : b ∈ Vs (lev b d δ) :=
    Vs_mono (isOrd_rk b).succ hδ (fun _ hz => mem_union.2 (.inr hz)) b (mem_Vs_succ_rk b)
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact isTrans_Vs hδ y (isTrans_Vs hδ b h1 y hy) z hz

theorem before_trans (h : Before l b d X Y) (h' : Before l b d Y Z) (hY : LeastUntreated l b Y δ) :
    Before l b d X Z := by
  refine ⟨Subset.trans h.1 h'.1, fun δ₀ h₀ => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 δ₀ h₀
  obtain ⟨h3, h4⟩ := h'.2 δ hY
  have h5 := h1 δ hY.1
  refine ⟨fun δ' hδ' => hδ'.2.1.isLim.1.trans h5 (h3 δ' hδ'), ?_⟩
  rw [← h2]
  refine ext fun z => ?_
  simp only [mem_inter]
  exact and_congr_left fun hz => mem_iff_of_trace h4
    (Vs_mono (T.isOrd_lev h₀.1.2.1) (T.isOrd_lev hY.1.2.1)
      (T.lev_subset hY.1.2.1 h₀.1.2.1 h5) z hz)

/-- **The limit stage.** The union of the members of the chain before a limit stage is after all of
them. -/
theorem before_bigU {α : V} (hα : IsLim α) {s m : V → V} (hs : DT fun c : Fin 1 → V => s (c 0))
    (hm : ∀ β, β ∈ α → LeastUntreated l b (s β) (m β))
    (h : ∀ β, β ∈ α → ∀ γ, γ ∈ β → Before l b d (s γ) (s β)) {β : V} (hβ : β ∈ α) :
    Before l b d (s β) (bigU α s) := by
  have hsub : ∀ {γ}, γ ∈ α → s γ ⊆ bigU α s := fun hγ z hz => (mem_bigU hs).2 ⟨_, hγ, hz⟩
  have htr : ∀ {γ}, γ ∈ α →
      bigU α s ∩ Vs (lev b d (m γ)) = s γ ∩ Vs (lev b d (m γ)) := fun {γ} hγ => ext fun z => by
    simp only [mem_inter]
    refine and_congr_left fun hz => ⟨fun h1 => ?_, hsub hγ z⟩
    obtain ⟨ξ, hξ, h1⟩ := (mem_bigU hs).1 h1
    rcases (hα.1.mem hξ).trichotomy (hα.1.mem hγ) with h2 | rfl | h2
    · exact (h γ hγ ξ h2).1 z h1
    · exact h1
    · exact (mem_iff_of_trace ((h ξ hξ γ h2).2 _ (hm γ hγ)).2 hz).1 h1
  refine ⟨hsub hβ, fun δ hδ => ?_⟩
  obtain rfl := (hm β hβ).unique hδ
  refine ⟨fun δ' h' => ?_, htr hβ⟩
  have hO := h'.2.1.isLim.1
  refine (hδ.1.2.1.isLim.1.mem_or_subset hO).resolve_right fun h1 => ?_
  -- the next member of the chain has treated `δ'`
  have hβ' := hα.2.2 β hβ
  have h2 := hm _ hβ'
  have h3 : δ' ∈ m (succ β) := hO.mem_of_subset_of_mem h2.1.2.1.isLim.1 h1
    (((h _ hβ' β (mem_succ.2 (.inr rfl))).2 _ hδ).1 _ h2.1)
  have h4 := T.mem_lev h2.1.2.1 h'.2.1 h3
  have h5 := T.isOrd_lev h2.1.2.1
  have h6 := (mem_iff_of_trace (htr hβ') ((mem_Vs h5).2 (by rwa [rk_ord hO]))).1 h'.1
  have h7 : CapturesAll (condQ δ') (s (succ β)) :=
    by_contra fun h7 => h2.2 δ' h3 ⟨h6, h'.2.1, h7⟩
  exact h'.2.2 (capturesAll_of_trace h5 h'.2.1.isLim h4 (hsub hβ') (htr hβ') h7)

end TowerAlg

variable [IsZFC V] {l Λ c₀ b : V}

/-- **The chain of length `ω₁`.** Let `l` be a limit of Woodin cardinals and `b ∈ ℚ_{<l}`. There is
a countable elementary submodel `X` of `V_Λ`, with a given parameter `c₀`, such that `X ∩ ⋃b ∈ b`
and `X` captures all the predense sets of `ℚ_{<δ}` in it, for every successor Woodin cardinal
`δ ∈ X` below `l` with `⋃b ∈ V_δ`. The natural numbers and the finite subsets of `X ∩ V_l` belong to
`X`. The paper takes a submodel of `V_{l+ω}`. The other differences from the paper are described at
`sublemma7_7`. -/
theorem exists_captureAll (hl : IsLimWoodin l) (hb : b ∈ condQ l) (hΛ : IsLim Λ) (hlΛ : l ∈ Λ)
    (hc : c₀ ∈ Vs Λ) : ∃ g c X, IsAlg (Vs Λ) g c ∧ IsElem (Vs Λ) g c X ∧ c₀ ∈ X ∧ omega ⊆ X ∧
      fins (X ∩ Vs l) ⊆ X ∧ X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b ∧
      ∀ δ, δ ∈ X → SuccAbove l b δ → CapturesAll (condQ δ) X := by
  classical
  have hlO := hl.1.1
  obtain ⟨hbV, hbst, hbω⟩ := mem_condQ.1 hb
  have hωl : omega ∈ l := by
    obtain ⟨δ, h1, -, h2⟩ := hl.2 ∅ (empty_mem_lim hl.1)
    exact hlO.trans h2.1.2.1 h1
  have hbΛ : b ∈ Vs Λ := Vs_mono hlO hΛ.1 (hΛ.1.1 _ hlΛ) b hbV
  obtain ⟨g, c, σ, u, t, w, d, J, T, hpar⟩ :=
    exists_towerAlg hl.1 hωl hΛ hlΛ (opair_mem_Vs hΛ hc hbΛ)
  have hB := T.alg
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have hμ := hω₁.smallCard
  have hbX : ∀ {X}, IsElem (Vs Λ) g c X → c₀ ∈ X ∧ b ∈ X := fun {X} hX => by
    have hsk := isElem_iff.1 hX
    exact ⟨by simpa using hsk.fst hB (hpar X hX), by simpa using hsk.snd hB (hpar X hX)⟩
  -- the first submodel
  obtain ⟨X₀, hX₀, -, hX₀ω, hX₀b⟩ :=
    hbst.exists_isElem hB hω₁.smallCard (fun x hx => hω₁.sizeLt_iff.2 (hbω x hx))
      (hB.trans _ (sUnion_mem_Vs hΛ hbΛ)) (S := upair c c)
      (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hB.const_mem) ⟨c, by simp⟩
      (fins_leC_omega (singleton_mem_fins (X := upair c c) (by simp)))
  -- the members of the chain
  let S : V := sep (xP ω₁ (Vs Λ) g c) fun X => X ∩ sUnion b ∈ b
  have hS : ∀ {X}, X ∈ S ↔ (IsElem (Vs Λ) g c X ∧ X ≼ᶜ omega) ∧ X ∩ sUnion b ∈ b := fun {X} => by
    rw [show X ∈ S ↔ _ from mem_sep, mem_xP, hω₁.sizeLt_iff]
  have hX₀S : X₀ ∈ S := hS.2 ⟨⟨hX₀, hω₁.sizeLt_iff.1 hX₀ω⟩, hX₀b⟩
  by_contra hcon
  have hun : ∀ X, X ∈ S → ∃ δ, LeastUntreated l b X δ := fun X hX => by
    by_contra h1
    obtain ⟨⟨h2, h3⟩, h4⟩ := hS.1 hX
    exact hcon ⟨g, c, X, hB, h2, (hbX h2).1, T.omega_subset h2, T.fins_subset h2, h3, h4, fun δ h5 h6 => by_contra fun h7 =>
      h1 (Untreated.exists_least ⟨h5, h6, h7⟩)⟩
  obtain ⟨M, -, hM⟩ := exists_fn (R := fun X δ => LeastUntreated l b X δ) S hun
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun X Y => Y ∈ S ∧ Before l b d X Y) S fun X hX => by
    obtain ⟨⟨h2, h3⟩, h4⟩ := hS.1 hX
    obtain ⟨Y, h5, h6, h7⟩ := T.exists_before h2 h3 hbV (hbX h2).2 (hM X hX)
    refine ⟨Y, hS.2 ⟨⟨h5, h6⟩, ?_⟩, h7⟩
    rwa [TowerAlg.Before.trace_sUnion (T.isOrd_lev (hM X hX).1.2.1) h7 (hM X hX)]
  let H : V → V → V := fun α h => if α = ∅ then X₀ else if α = succ (sUnion α) then
    app C (app h (sUnion α)) else bigU α fun β => app h β
  let s : V → V := recV H
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def
  have hs : DT fun c : Fin 1 → V => s (c 0) := by prove_def
  have hs' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => s (f c) :=
    fun hf => hs.subst (t := fun _ => _) fun _ => hf
  have hs0 : s ∅ = X₀ := by
    change recV H _ = _
    rw [recV_eq]; simp only [H, ite_true]
  have hss : ∀ β, IsOrd β → s (succ β) = app C (s β) := fun β hβ => by
    change recV H _ = _
    have h1 : sUnion (succ β) = β := ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨y, hy, hz⟩
        rcases mem_succ.1 hy with h | rfl
        · exact hβ.trans hz h
        · exact hz
      · exact fun hz => ⟨β, by simp, hz⟩
    rw [recV_eq]
    simp only [H, succ_ne_empty, ite_false, h1, ite_true]
    rw [app_lam (mem_succ.2 (.inr rfl)) hs]
  have hsl : ∀ α, IsLim α → s α = bigU α s := fun α hα => by
    change recV H _ = _
    rw [recV_eq]
    have h1 : α ≠ ∅ := fun h => by
      obtain ⟨β, hβ⟩ := hα.2.1; exact notMem_empty β (h ▸ hβ)
    have h2 : α ≠ succ (sUnion α) := fun h => by
      have h3 : sUnion α ∈ α := by
        have : sUnion α ∈ succ (sUnion α) := mem_succ.2 (.inr rfl)
        rwa [← h] at this
      have h4 := hα.2.2 _ h3
      rw [← h] at h4
      exact mem_irrefl _ h4
    simp only [H, h1, h2, ite_false]
    exact bigU_congr (fun β hβ => app_lam hβ hs) (by prove_def) (by prove_def)
  -- the properties of the chain
  have key : ∀ α, α ∈ ω₁ → s α ∈ S ∧ ∀ β, β ∈ α → Before l b d (s β) (s α) := fun α hα => by
    refine IsOrd.induction
      (P := fun α => α ∈ ω₁ → s α ∈ S ∧ ∀ β, β ∈ α → Before l b d (s β) (s α))
      (fun α hαO ih hα => ?_) (hμ.isOrd.mem hα) (by prove_def) hα
    have ih' : ∀ β, β ∈ α → s β ∈ S ∧ ∀ γ, γ ∈ β → Before l b d (s γ) (s β) :=
      fun β hβ => ih β hβ (hμ.isOrd.trans hβ hα)
    rcases hαO.cases with rfl | ⟨β, hβ, rfl⟩ | hlim
    · exact ⟨hs0 ▸ hX₀S, fun β hβ => (notMem_empty β hβ).elim⟩
    · obtain ⟨h1, h2⟩ := ih' β (mem_succ.2 (.inr rfl))
      obtain ⟨h3, h4⟩ := hC _ h1
      rw [hss β hβ]
      refine ⟨h3, fun γ hγ => ?_⟩
      rcases mem_succ.1 hγ with hγ | rfl
      · exact T.before_trans (h2 γ hγ) h4 (hM _ h1)
      · exact h4
    · have h1 : ∀ β, β ∈ α → Before l b d (s β) (bigU α s) := fun β hβ =>
        T.before_bigU hlim (m := fun β => app M (s β)) hs (fun β hβ => hM _ (ih' β hβ).1)
          (fun β hβ => (ih' β hβ).2) hβ
      have h0 := empty_mem_lim hlim
      rw [hsl α hlim]
      refine ⟨hS.2 ⟨⟨isElem_sUnion ⟨s ∅, mem_repl_of_mem (F := s) h0 hs⟩ (fun X hX => ?_)
        fun X Y hX hY => ?_, ?_⟩, ?_⟩, h1⟩
      · obtain ⟨β, hβ, rfl⟩ := (mem_repl hs).1 hX; exact (hS.1 (ih' β hβ).1).1.1
      · obtain ⟨β, hβ, rfl⟩ := (mem_repl hs).1 hX
        obtain ⟨γ, hγ, rfl⟩ := (mem_repl hs).1 hY
        rcases (hαO.mem hβ).trichotomy (hαO.mem hγ) with h2 | rfl | h2
        · exact ⟨_, hY, ((ih' γ hγ).2 β h2).1, Subset.refl _⟩
        · exact ⟨_, hX, Subset.refl _, Subset.refl _⟩
        · exact ⟨_, hX, Subset.refl _, ((ih' β hβ).2 γ h2).1⟩
      · exact hω₁.sizeLt_iff.1 (hμ.bigU ⟨α, hα, .refl α⟩ hs fun β hβ =>
          hω₁.sizeLt_iff.2 (hS.1 (ih' β hβ).1).1.2)
      · have h2 := hM _ (ih' ∅ h0).1
        rw [TowerAlg.Before.trace_sUnion (T.isOrd_lev h2.1.2.1) (h1 ∅ h0) h2]
        exact (hS.1 (ih' ∅ h0).1).2
  -- the least untreated cardinal of a limit stage belongs to an earlier member
  let h : V → V := fun α => lst fun β => app M (s α) ∈ s β
  have hh : DT fun c : Fin 1 → V => h (c 0) := by prove_def
  have hMs : ∀ α, α ∈ ω₁ → app M (s α) ∈ s α := fun α hα => (hM _ (key α hα).1).1.1
  obtain ⟨γ, hγ, hγS⟩ := (statO_cof hμ).fodor hμ (l := succ ∅)
      (hμ.succ_mem (hμ.isOrd.trans empty_mem_omega hμ.2.1)) hh fun α hα => by
    obtain ⟨hα, a, -, ha, ha'⟩ := mem_cofw.1 hα
    have hαO := hμ.isOrd.mem hα
    rcases eq_or_ne α ∅ with rfl | hne
    · refine .inr (((isOrd_lst _).mem_succ_iff isOrd_empty).2 (lst_subset isOrd_empty (hMs _ hα)))
    · have hlim : IsLim α := ⟨hαO, by
          by_contra h1; exact hne (eq_empty_iff.2 fun z hz => h1 ⟨z, hz⟩), fun β hβ => by
        obtain ⟨η, hη, hβη⟩ := ha' β hβ
        have hηα := ha η hη
        exact (hαO.mem hβ).succ.mem_of_subset_of_mem hαO (fun z hz => by
          rcases mem_succ.1 hz with h1 | rfl
          · exact (hαO.mem hηα).trans h1 hβη
          · exact hβη) hηα⟩
      have h0 : ∀ z, z ∈ s α → z ∈ bigU α s := fun z hz => hsl α hlim ▸ hz
      obtain ⟨β, hβ, h1⟩ := (mem_bigU hs).1 (h0 _ (hMs α hα))
      exact .inl ((isOrd_lst _).mem_of_subset_of_mem hαO (lst_subset (hαO.mem hβ) h1) hβ)
  -- so countably many stages are left
  set U : V := sep (cofw ω₁) fun α => h α = γ with hU
  have hUm : ∀ α, α ∈ U → α ∈ ω₁ ∧ app M (s α) ∈ s γ := fun α hα => by
    obtain ⟨h1, h2⟩ := (mem_sep).1 hα
    have h3 := (mem_cofw.1 h1).1
    have h4 := lst_spec (P := fun β => app M (s α) ∈ s β) (hμ.isOrd.mem h3) (hMs α h3)
      (by prove_def)
    refine ⟨h3, ?_⟩
    rw [← h2]; exact h4.2.1
  have hUω : U ≼ᶜ omega := by
    refine (leC_of (y := s γ) (F := fun α => app M (s α)) (fun α hα => (hUm α hα).2) ?_
      (by prove_def)).trans (hS.1 (key γ hγ).1).1.2
    have h1 : ∀ α β, α ∈ U → β ∈ U → α ∈ β → app M (s α) ∈ app M (s β) := fun α β hα hβ hαβ =>
      (((key β (hUm β hβ).1).2 α hαβ).2 _ (hM _ (key α (hUm α hα).1).1)).1 _
        (hM _ (key β (hUm β hβ).1).1).1
    intro α β hα hβ h2
    rcases (hμ.isOrd.mem (hUm α hα).1).trichotomy (hμ.isOrd.mem (hUm β hβ).1) with h3 | h3 | h3
    · exact (mem_irrefl _ (h2 ▸ h1 α β hα hβ h3)).elim
    · exact h3
    · exact (mem_irrefl _ (h2 ▸ h1 β α hβ hα h3)).elim
  have hsup := hμ.sup_mem (hω₁.sizeLt_iff.2 hUω) (F := fun α => α) (by prove_def)
    fun α hα => (hUm α hα).1
  obtain ⟨α, hα, hαω, -, -⟩ := hγS.tail hμ hsup (lam ω₁ fun α => α)
    ((isFn_lam _).isFunc fun α hα => by rwa [app_lam hα])
  obtain ⟨h1, h2⟩ := (mem_sep).1 hα
  exact mem_irrefl α ((hμ.isOrd.mem hαω).trans
    ((mem_bigU (by prove_def)).2 ⟨α, h1, mem_succ.2 (.inr rfl)⟩) h2)

/-- **Capturing in `V_l`.** Every function on the finite subsets of `V_l` has a countable closure
point that contains a given element of `V_l`, whose trace on `⋃b` belongs to `b`, and that captures
all the predense sets of `ℚ_{<δ}` in it, for every successor Woodin cardinal `δ` in it with
`⋃b ∈ V_δ`. -/
theorem exists_closed_captureAll (hl : IsLimWoodin l) (hb : b ∈ condQ l) {E z : V}
    (hE : IsFunc E (fins (Vs l)) (fins (Vs l))) (hz : z ∈ Vs l) :
    ∃ X, X ⊆ Vs l ∧ X ≼ᶜ omega ∧ ClosedUnder E X ∧ z ∈ X ∧ X ∩ sUnion b ∈ b ∧
      ∀ δ, δ ∈ X → SuccAbove l b δ → CapturesAll (condQ δ) X := by
  have hlO := hl.1.1
  obtain ⟨h, hh⟩ := exists_fins_enum hE
  obtain ⟨Λ, -, hΛ, hΛa, -⟩ := exists_isAlg_mem (opair l (opair h z))
  have htr := isTrans_Vs hΛ.1
  obtain ⟨hlΛ, hhΛ⟩ := htr.of_opair_mem hΛa
  have hlΛ' : l ∈ Λ := by have := (mem_Vs hΛ.1).1 hlΛ; rwa [rk_ord hlO] at this
  obtain ⟨g, c, X, hB, hX, hc, hω, hfin, hXω, hXb, hcap⟩ := exists_captureAll hl hb hΛ hlΛ' hhΛ
  have hsk := isElem_iff.1 hX
  have hhX : h ∈ X := by simpa using hsk.fst hB hc
  have hzX : z ∈ X := by simpa using hsk.snd hB hc
  have hsub : X ∩ Vs l ⊆ Vs l := fun z hz => (mem_inter.1 hz).2
  have hun : ∀ {a}, a ∈ Vs l → X ∩ Vs l ∩ sUnion a = X ∩ sUnion a := fun {a} ha => ext fun z => by
    simp only [mem_inter]
    refine and_congr_left fun hz => and_iff_left ?_
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact isTrans_Vs hlO y (isTrans_Vs hlO a ha y hy) z hz
  refine ⟨X ∩ Vs l, hsub, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hXω,
    fun s hs y hy => ?_, mem_inter.2 ⟨hzX, hz⟩, by rwa [hun (mem_condQ.1 hb).1],
    fun δ hδ hδs D hD hDp => ?_⟩
  · have hs' := fins_mono hsub s hs
    obtain ⟨k, hk, rfl⟩ := (hh s hs').2 y hy
    exact mem_inter.2 ⟨hsk.app_mem hΛ hB (hsk.app_mem hΛ hB hhX (hfin s hs)) (hω k hk),
      fins_subset (hE.app_mem hs') _ hy⟩
  · obtain ⟨a, haD, haX, ha⟩ := hcap δ (mem_inter.1 hδ).1 hδs D (mem_inter.1 hD).1 hDp
    have haV : a ∈ Vs l := Vs_mono hδs.isLim.1 hlO (hlO.1 _ hδs.1) a (mem_condQ.1 (hDp.1 a haD)).1
    exact ⟨a, haD, mem_inter.2 ⟨haX, haV⟩, by rwa [hun haV]⟩

end Chain

end DerivedModel
