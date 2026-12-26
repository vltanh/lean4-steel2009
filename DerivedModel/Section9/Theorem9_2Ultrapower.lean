module

public import SetModel

/-!
# Uniformization and the ultrapower of `ω₁` by the cone measure

Auxiliary results for Theorem 9.2 of J. R. Steel, *The derived model theorem*, in a model `V` of ZF.

* `UnifRl V`: every total relation on the reals contains the graph of a function.
* `unifRl_of_isDet`: uniformization follows from the determinacy of the games on the reals, since
  the first player cannot win the game in which his first move `x` is answered by some `y` with
  `R(x, y)`.
* `UnifRl.exists_isOmNm`: a function from the reals to the nonzero countable ordinals has codes,
  chosen by a function on the reals.
* `UnifRl.exists_isUltRk`: under AD, uniformization and dependent choice for the reals, the order of
  the functions from the degrees to `ω₁` modulo the cone filter is well-founded, so it has a rank
  function. The functions below a given one have codes in the reals by the bounding lemma, and
  dependent choice is used only for these codes.
* `ndC κ F`: the set of the functions that are coded by elements of `bndC F`. It is an image of the
  reals, and under AD every function below `γ` is equal on a cone to one of its elements, if `F(x)`
  codes `γ(x)` (`exists_mem_ndC`).

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Remark 6.25 for uniformization. The
  codes of the functions below a given one have the role of the models `L(B, ℝ)` in the proof of
  Theorem 11.11 there.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

variable (V) in
/-- Uniformization: every total relation on the reals, given as a set of codes of pairs, contains
the graph of a function. -/
def UnifRl : Prop := ∀ E : V, (∀ x, x ∈ Rl V → ∃ y, y ∈ Rl V ∧ jn x y ∈ E) →
  ∃ f, IsFunc f (Rl V) (Rl V) ∧ ∀ x, x ∈ Rl V → jn x (app f x) ∈ E

/-- Uniformization for a definable relation. -/
theorem UnifRl.exists_fn (h : UnifRl V) {R : V → V → Prop}
    (hR : ∀ x, x ∈ Rl V → ∃ y, y ∈ Rl V ∧ R x y)
    (hd : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ f, IsFunc f (Rl V) (Rl V) ∧ ∀ x, x ∈ Rl V → R x (app f x) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  have hm : ∀ x y, x ∈ Rl V → y ∈ Rl V → (jn x y ∈ sep (Rl V) (fun w => R (evn w) (odd w)) ↔ R x y) :=
    fun x y hx hy => by rw [(mem_sep), evn_jn hx hy, odd_jn hx hy, and_iff_right (jn_mem hx hy)]
  obtain ⟨f, hf, h1⟩ := h (sep (Rl V) fun w => R (evn w) (odd w)) fun x hx =>
    let ⟨y, hy, h2⟩ := hR x hx; ⟨y, hy, (hm x y hx hy).2 h2⟩
  exact ⟨f, hf, fun x hx => (hm x _ hx (hf.app_mem hx)).1 (h1 x hx)⟩

/-- **Uniformization from the determinacy of the games on the reals.** -/
theorem unifRl_of_isDet (h : ∀ A : V, A ⊆ funcs omega (Rl V) → IsDet (Rl V) evs A) : UnifRl V := by
  classical
  intro E hE
  have ho := empty_mem_omega (V := V)
  have h1o := succ_mem_omega ho
  have h01 : succ (∅ : V) = succ (dbl ∅) := by rw [dbl_empty]
  have h0E : (∅ : V) ∈ (evs : V) := by have := dbl_mem_evs ho; rwa [dbl_empty] at this
  have h1E : succ (∅ : V) ∉ (evs : V) := by rw [h01]; exact succ_dbl_notMem_evs ho
  let A : V := sep (funcs omega (Rl V)) fun p => jn (app p ∅) (app p (succ ∅)) ∉ E
  have hA : ∀ p, p ∈ A ↔ IsFunc p omega (Rl V) ∧ jn (app p ∅) (app p (succ ∅)) ∉ E := fun p => by
    rw [(mem_sep), mem_funcs]
  have hr0 : ∀ {σ E' p : V}, Follows σ E' p → ∅ ∈ E' → app p ∅ = app σ ∅ := fun hp h2 => by
    rw [hp ∅ ho h2, rst_empty]
  rcases h A (fun p hp => mem_funcs.2 ((hA p).1 hp).1) with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · -- the first player does not win: the second one answers the first move
    have hx := hσ.app_mem (empty_mem_FinSeq (Rl V))
    obtain ⟨y, hy, h2⟩ := hE _ hx
    obtain ⟨p, hp, h3⟩ := exists_play (M := Rl V) (fun s => if dom s ∈ (evs : V) then app σ s else y)
      (.ite (by prove_def) (by prove_def) (by prove_def)) fun s hs => by
        split
        · exact hσ.app_mem hs
        · exact hy
    have hd : ∀ n, n ∈ (omega : V) → dom (rst p n) = n :=
      fun n hn => (hp.rst (mem_omega_subset hn)).dom_eq
    have h4 : Follows σ evs p := fun n hn hnE => by rw [h3 n hn, hd n hn, ite_eq_left hnE]
    have h5 := ((hA p).1 (h1 p hp h4)).2
    rw [hr0 h4 h0E, h3 _ h1o, hd _ h1o, ite_eq_right h1E] at h5
    exact (h5 h2).elim
  · have hs : ∀ x, x ∈ Rl V → snoc ∅ x ∈ FinSeq (Rl V) :=
      fun x hx => snoc_mem_FinSeq (empty_mem_FinSeq _) hx
    refine ⟨lam (Rl V) fun x => app σ (snoc ∅ x), (isFn_lam _).isFunc fun x hx => by
      rw [app_lam hx]; exact hσ.app_mem (hs x hx), fun x hx => ?_⟩
    rw [app_lam hx]
    obtain ⟨p, hp, h3⟩ := exists_play (M := Rl V) (fun s => if dom s ∈ (evs : V) then x else app σ s)
      (.ite (by prove_def) (by prove_def) (by prove_def)) fun s hs => by
        split
        · exact hx
        · exact hσ.app_mem hs
    have hd : ∀ n, n ∈ (omega : V) → dom (rst p n) = n :=
      fun n hn => (hp.rst (mem_omega_subset hn)).dom_eq
    have h4 : Follows σ (omega \ evs) p := fun n hn hnE => by
      rw [h3 n hn, hd n hn, ite_eq_right (mem_sdiff.1 hnE).2]
    have h5 : app p ∅ = x := by rw [h3 _ ho, hd _ ho, ite_eq_left h0E]
    have h6 : app p (succ ∅) = app σ (snoc ∅ x) := by
      rw [h4 _ h1o (mem_sdiff.2 ⟨h1o, h1E⟩), ← hp.snoc_rst ho, rst_empty, h5]
    by_contra h7
    exact (mem_sdiff.1 (h1 p hp h4)).2 ((hA p).2 ⟨hp, by rwa [h5, h6]⟩)

/-! ### Codes of functions on the degrees -/

variable {κ γ F c f g : V}

/-- Codes for the values of a function to the nonzero countable ordinals. -/
theorem UnifRl.exists_isOmNm (h : UnifRl V) (hκ : IsOmega1 κ) (hγ : IsFunc γ (Rl V) κ)
    (h0 : ∀ x, x ∈ Rl V → ∃ β, β ∈ app γ x) :
    ∃ F, IsFunc F (Rl V) (Rl V) ∧ ∀ x, x ∈ Rl V → ∃ g, IsOmNm (app F x) g (app γ x) :=
  h.exists_fn (R := fun x y => ∃ g, IsOmNm y g (app γ x)) fun x hx =>
    let ⟨h1, h2⟩ := (hκ.2 _).1 (hγ.app_mem hx)
    SetModel.exists_isOmNm h1 (h0 x hx) h2

/-- The set of the functions that are coded by the elements of `bndC F`. -/
noncomputable def ndC (κ F : V) : V := repl (bndC F) (bndF κ F)

@[defn] protected theorem DT.ndC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ndC (f c) (g c) := by unfold DerivedModel.ndC; prove_def

theorem dcon_ndC (hD : DCon (Rl V)) (κ F : V) : DCon (ndC κ F) :=
  (hD.sub bndC_subset).image (g := lam (bndC F) (bndF κ F))
    ((isFn_lam _).isFunc fun w hw => by rw [app_lam hw]; exact mem_repl_of_mem hw) fun t ht => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 ht
    exact ⟨w, hw, app_lam hw⟩

theorem isImR_ndC (h0 : ∃ f, f ∈ ndC κ F) : IsImR (ndC κ F) := by
  refine isImR_Rl.of_cover (F := bndF κ F) h0 fun t ht => ?_
  obtain ⟨w, hw, rfl⟩ := (mem_repl).1 ht
  exact ⟨w, bndC_subset w hw, rfl⟩

section

variable (hκ : IsOrd κ) (hγ : γ ∈ Fnd κ) (hF : ∀ x, x ∈ Rl V → ∃ g, IsOmNm (app F x) g (app γ x))

include hκ hγ hF

theorem ndC_mem (hf : f ∈ ndC κ F) : f ∈ Fnd κ ∧ CLt f γ := by
  obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hf
  exact bndF_mem hκ hγ hF hw

/-- Every function below `γ` is equal on a cone to a coded one. -/
theorem exists_mem_ndC (h : AD V) (hg : g ∈ Fnd κ) (hgγ : CLt g γ) : ∃ f, f ∈ ndC κ F ∧ CEq f g :=
  let ⟨_, hw, h1⟩ := AD.exists_bndC hκ hγ hF h hg hgγ
  ⟨_, mem_repl_of_mem hw, h1⟩

end

/-- A nonempty set of functions with dependent choice has a minimal element in the order modulo the
cone filter. -/
theorem cone_wf_of_dcon (h : AD V) {B : V} (hD : DCon B) (h0 : ∃ g, g ∈ B) :
    ∃ g, g ∈ B ∧ ∀ f, f ∈ B → ¬ CLt f g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g₀, hg₀⟩ := h0
  obtain ⟨G, hG, -, h1⟩ := hD.exists_seq (R := fun g f => CLt f g) hg₀ hcon
  obtain ⟨z, hz, h2⟩ := Cn.exists isDegree_Dg
    (Cn.all h isDegree_Dg (P := fun k z => app (app G (succ k)) z ∈ app (app G k) z) h1)
  refine not_descending (c := lam B fun g => app g z) (f := G) fun k hk => ?_
  rw [app_lam (hG.app_mem (succ_mem_omega hk)), app_lam (hG.app_mem hk)]
  exact h2 k hk

/-- **The order of the functions from the degrees to `ω₁` modulo the cone filter is well-founded**
under AD, uniformization and dependent choice for the reals. -/
theorem UnifRl.cone_wf (hU : UnifRl V) (h : AD V) (hD : DCon (Rl V)) (hκ : IsOmega1 κ) {B : V}
    (hB : B ⊆ Fnd κ) (h0 : ∃ g, g ∈ B) : ∃ g, g ∈ B ∧ ∀ f, f ∈ B → ¬ CLt f g := by
  have hdg := isDegree_Dg (V := V)
  obtain ⟨g₀, hg₀⟩ := h0
  obtain ⟨hgf, hgi⟩ := mem_Fnd.1 (hB _ hg₀)
  -- the function `γ = g₀ + 1`
  have hsucc : ∀ β, β ∈ κ → succ β ∈ κ := fun β hβ =>
    let ⟨h1, h2⟩ := (hκ.2 β).1 hβ
    (hκ.2 _).2 ⟨h1.succ, succ_leC_omega h2⟩
  have ha : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => succ (app g₀ x)) x = succ (app g₀ x) :=
    fun x hx => app_lam hx
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = lam (Rl V) fun x => succ (app g₀ x) := ⟨_, rfl⟩
  rw [← hγd] at ha
  have hγ : γ ∈ Fnd κ := mem_Fnd.2 ⟨hγd ▸ (isFn_lam _).isFunc fun x hx => by
    rw [app_lam hx]; exact hsucc _ (hgf.app_mem hx),
    fun x hx y hy h1 h2 => by rw [ha x hx, ha y hy, hgi x hx y hy h1 h2]⟩
  obtain ⟨F, -, hF⟩ := hU.exists_isOmNm hκ (mem_Fnd.1 hγ).1
    fun x hx => ⟨app g₀ x, by rw [ha x hx]; exact mem_succ.2 (.inr rfl)⟩
  have hlt : CLt g₀ γ := Cn.of_forall fun x hx => by
    rw [ha x hx]; exact mem_succ.2 (.inr rfl)
  -- the codes of the elements of `B` below `γ`
  have hm : ∀ f, f ∈ sep (ndC κ F) (fun f => ∃ g, g ∈ B ∧ CEq f g) ↔
      f ∈ ndC κ F ∧ ∃ g, g ∈ B ∧ CEq f g := fun f => (mem_sep)
  obtain ⟨f₀, hf₀, h1⟩ := exists_mem_ndC hκ.1 hγ hF h (hB _ hg₀) hlt
  obtain ⟨f, hf, hmin⟩ := cone_wf_of_dcon h
    ((dcon_ndC hD κ F).sub (S' := sep (ndC κ F) fun f => ∃ g, g ∈ B ∧ CEq f g)
      fun f hf => ((hm f).1 hf).1) ⟨f₀, (hm _).2 ⟨hf₀, g₀, hg₀, h1⟩⟩
  obtain ⟨hf, g, hg, h2⟩ := (hm f).1 hf
  refine ⟨g, hg, fun e he heg => ?_⟩
  have h3 : CLt e f := (heg.and hdg h2).mono fun _ _ h4 => h4.2.symm ▸ h4.1
  obtain ⟨hfF, hfγ⟩ := ndC_mem hκ.1 hγ hF hf
  obtain ⟨e', he', h4⟩ := exists_mem_ndC hκ.1 hγ hF h (hB _ he) (h3.trans hκ.1 hγ hfγ)
  exact hmin e' ((hm _).2 ⟨he', e, he, h4⟩) ((h3.and hdg h4).mono fun _ _ h5 => h5.2.symm ▸ h5.1)

/-- **The rank function of the ultrapower of `ω₁` by the cone measure** exists under AD,
uniformization and dependent choice for the reals. -/
theorem UnifRl.exists_isUltRk (hU : UnifRl V) (h : AD V) (hD : DCon (Rl V)) (hκ : IsOmega1 κ) :
    ∃ c, IsUltRk κ c := by
  obtain ⟨c, hc⟩ := exists_collapse (S := Fnd κ) (R := fun f g => CLt f g)
    (by prove_def) fun B hB h0 => hU.cone_wf h hD hκ hB h0
  refine ⟨lam (Fnd κ) fun g => app c g, isFn_lam _, fun g hg => SetModel.ext fun z => ?_⟩
  rw [app_lam hg, hc g hg, mem_repl]
  refine exists_congr fun f => ?_
  rw [mem_sep, and_assoc]
  exact and_congr_right fun hf => and_congr_right fun _ => by rw [app_lam hf]

end DerivedModel
