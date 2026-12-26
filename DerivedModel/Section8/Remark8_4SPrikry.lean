module

public import SetModel.Forcing.Prikry

/-!
# Prikry forcing with an ultrafilter for each finite sequence

Let `D` be a set, and let `U` be a function that gives an ultrafilter `U_s` on `D` for each finite
sequence `s` of elements of `D`. The conditions are the pairs `(p, Φ)` of a finite sequence `p` and
a function `Φ` with `Φ(s) ∈ U_s` for all `s`. A condition is extended by adding elements `d ∈ Φ(p)`
to `p` and by making the sets `Φ(s)` smaller. If `U_s` is the same ultrafilter for all `s`, this is
the forcing of `SetModel.Forcing.Prikry`.

* `IsNodeUlt D U`, `CtblNode D U`: all `U_s` are ultrafilters, and they are closed under countable
  intersections.
* `npk hU`: the forcing notion. `IsNodeFn D U Φ`: the condition on the function `Φ`.
* `npkD D U φ v`: a function `Φ`, defined from `D`, `U` and `v`, such that all conditions `(p, Φ)`
  decide `φ(v)` (`npk_decide`). `npk_decide_prkF`: one function for countably many statements.
* `npk_decide_family`: countably many statements are decided without an extension of the finite
  sequence. The proof needs no choice, because the new function is defined from the statements and
  the old function.
* `NPrikry.isFunc_seq`, `NPrikry.app_seq_mem`, `NPrikry.exists_segment`: the generic sequence.
  `NPrikry.mem_of_segment`: conditions that belong to the generic filter.
* `NPrikry.exists_segment_of_ae`: the generic sequence has an initial segment from which on a
  property holds that holds for almost all one-point extensions of every finite sequence.

The library proves these facts for one ultrafilter, with the closure operator `prkZ`, and the proofs
carry over.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {D U I p q Φ Ψ k : V}

/-- For each finite sequence `s` of elements of `D` the set `U(s)` is an ultrafilter on `D`. -/
def IsNodeUlt (D U : V) : Prop := ∀ s, s ∈ FinSeq D → IsUltOn D (app U s)

@[defn] protected theorem DP.isNodeUlt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsNodeUlt (f c) (g c) := by
  have h : ∀ D U : V, IsNodeUlt D U ↔ ∀ s, s ∈ FinSeq D →
      (∀ Z, Z ∈ app U s → Z ⊆ D) ∧ (∀ Z Z', Z ∈ app U s → Z ⊆ Z' → Z' ⊆ D → Z' ∈ app U s) ∧
        (∀ Z Z', Z ∈ app U s → Z' ∈ app U s → Z ∩ Z' ∈ app U s) ∧
          (∀ Z, Z ⊆ D → Z ∈ app U s ∨ D \ Z ∈ app U s) ∧ ∅ ∉ app U s := fun D U =>
    forall₂_congr fun s _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  simp only [h]
  prove_def

/-- The ultrafilters `U(s)` are closed under countable intersections. -/
def CtblNode (D U : V) : Prop := ∀ s, s ∈ FinSeq D → CtblCompl D (app U s)

/-- The conditions of the Prikry forcing with the ultrafilters `U(s)`. -/
noncomputable def npkP (D U : V) : V :=
  sep (prkP D (power D)) fun x => ∀ s, s ∈ FinSeq D → app (psnd x) s ∈ app U s

@[defn] protected theorem DT.npkP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => npkP (f c) (g c) := by unfold DerivedModel.npkP; prove_def

/-- The order of the forcing. -/
noncomputable def npkR (D U : V) : V :=
  sep (prod (npkP D U) (npkP D U)) fun z => PrkLe D (pfst z) (psnd z)

@[defn] protected theorem DT.npkR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => npkR (f c) (g c) := by unfold DerivedModel.npkR; prove_def

theorem mem_npkP {x : V} :
    x ∈ npkP D U ↔ x ∈ prkP D (power D) ∧ ∀ s, s ∈ FinSeq D → app (psnd x) s ∈ app U s := mem_sep

theorem le_npkR {x y : V} : Le (npkP D U) (npkR D U) x y ↔
    x ∈ npkP D U ∧ y ∈ npkP D U ∧ Le (prkP D (power D)) (prkR D (power D)) x y := by
  unfold Le
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  have h1 := (mem_npkP.1 hx).1
  have h2 := (mem_npkP.1 hy).1
  rw [npkR, prkR, mem_sep, mem_sep, opair_mem_prod, opair_mem_prod, and_iff_right h1, and_iff_right h2,
    and_iff_right (⟨hx, hy⟩ : _ ∧ _), and_iff_right (⟨h1, h2⟩ : _ ∧ _)]

theorem isPoset_npk (hU : IsNodeUlt D U) : IsPoset (npkP D U) (npkR D U) := by
  have h := isPoset_prk (D := D) (μ := power D) ⟨D, mem_power.2 (Subset.refl _)⟩
  refine ⟨⟨opair ∅ (lam (FinSeq D) fun _ => D), mem_npkP.2 ⟨opair_mem_prkP.2 ⟨empty_mem_FinSeq D,
    (isFn_lam _).isFunc fun s hs => by rw [app_lam (F := fun _ => D) hs]; exact mem_power.2 (Subset.refl _)⟩,
      fun s hs => by rw [psnd_opair, app_lam (F := fun _ => D) hs]; exact (hU s hs).top_mem⟩⟩,
    fun x hx => le_npkR.2 ⟨hx, hx, h.2.1 x (mem_npkP.1 hx).1⟩, fun x y z hxy hyz => ?_⟩
  obtain ⟨hx, -, h1⟩ := le_npkR.1 hxy
  obtain ⟨-, hz, h2⟩ := le_npkR.1 hyz
  exact le_npkR.2 ⟨hx, hz, h.2.2 x y z h1 h2⟩

/-- The Prikry forcing with the ultrafilters `U(s)`. -/
noncomputable def npk (hU : IsNodeUlt D U) : ForcingNotion V where
  P := npkP D U
  R := npkR D U
  isPoset := isPoset_npk hU

/-! ### Conditions -/

/-- The function `Φ` gives an element of `U(s)` for each finite sequence `s`. -/
def IsNodeFn (D U Φ : V) : Prop :=
  IsFunc Φ (FinSeq D) (power D) ∧ ∀ s, s ∈ FinSeq D → app Φ s ∈ app U s

@[defn] protected theorem DP.isNodeFn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsNodeFn (f c) (g c) (h c) := by unfold IsNodeFn; prove_def

theorem opair_mem_npkP : opair p Φ ∈ npkP D U ↔ p ∈ FinSeq D ∧ IsNodeFn D U Φ := by
  rw [mem_npkP, opair_mem_prkP, psnd_opair, IsNodeFn, and_assoc]

theorem le_npk : Le (npkP D U) (npkR D U) (opair q Ψ) (opair p Φ) ↔
    (q ∈ FinSeq D ∧ IsNodeFn D U Ψ) ∧ (p ∈ FinSeq D ∧ IsNodeFn D U Φ) ∧ p ⊆ q ∧
    (∀ i, i ∈ dom q → i ∉ dom p → app q i ∈ app Φ (rst q i)) ∧
    ∀ s, s ∈ FinSeq D → app Ψ s ⊆ app Φ s := by
  rw [le_npkR, opair_mem_npkP, opair_mem_npkP, le_prkR]
  exact ⟨fun ⟨h1, h2, _, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩, h3⟩⟩

theorem exists_of_mem_npkP {x : V} (h : x ∈ npkP D U) :
    ∃ p Φ, p ∈ FinSeq D ∧ IsNodeFn D U Φ ∧ x = opair p Φ := by
  obtain ⟨p, Φ, -, -, rfl⟩ := mem_prod.1 (mem_npkP.1 h).1
  exact ⟨p, Φ, (opair_mem_npkP.1 h).1, (opair_mem_npkP.1 h).2, rfl⟩

section Conditions

variable {d s Z S S' : V} (hU : IsNodeUlt D U)

include hU

/-- A function on the finite sequences whose values are in the ultrafilters. -/
theorem isNodeFn_lam {F : V → V} (h : ∀ s, s ∈ FinSeq D → F s ∈ app U s)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsNodeFn D U (lam (FinSeq D) F) :=
  ⟨(isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact mem_power.2 ((hU s hs).sub _ (h s hs)),
    fun s hs => by rw [app_lam hs]; exact h s hs⟩

theorem isNodeFn_top : IsNodeFn D U (lam (FinSeq D) fun _ => D) :=
  isNodeFn_lam hU fun s hs => (hU s hs).top_mem

theorem IsNodeFn.prkI (hΦ : IsNodeFn D U Φ) (hΨ : IsNodeFn D U Ψ) : IsNodeFn D U (prkI D Φ Ψ) :=
  isNodeFn_lam hU fun s hs => (hU s hs).inter _ _ (hΦ.2 s hs) (hΨ.2 s hs)

/-- Two conditions with the same finite sequence have a common extension with this sequence. -/
theorem le_npkI (hp : p ∈ FinSeq D) (hΦ : IsNodeFn D U Φ) (hΨ : IsNodeFn D U Ψ) :
    Le (npkP D U) (npkR D U) (opair p (prkI D Φ Ψ)) (opair p Φ) ∧
    Le (npkP D U) (npkR D U) (opair p (prkI D Φ Ψ)) (opair p Ψ) := by
  have h := hΦ.prkI hU hΨ
  exact ⟨le_npk.2 ⟨⟨hp, h⟩, ⟨hp, hΦ⟩, Subset.refl _, fun i hi hi' => (hi' hi).elim,
    fun s hs z hz => by rw [app_prkI hs] at hz; exact (mem_inter.1 hz).1⟩,
    le_npk.2 ⟨⟨hp, h⟩, ⟨hp, hΨ⟩, Subset.refl _, fun i hi hi' => (hi' hi).elim, fun s hs z hz => by
      rw [app_prkI hs] at hz; exact (mem_inter.1 hz).2⟩⟩

/-- The finite sequence of a condition can be extended by each element of the set that the condition
gives. -/
theorem le_npk_snoc (hp : p ∈ FinSeq D) (hΦ : IsNodeFn D U Φ) (hd : d ∈ app Φ p) :
    Le (npkP D U) (npkR D U) (opair (snoc p d) Φ) (opair p Φ) := by
  have hdD := (hU p hp).sub _ (hΦ.2 p hp) d hd
  obtain ⟨hdp, hp'⟩ := mem_FinSeq_dom hp
  refine le_npk.2 ⟨⟨snoc_mem_FinSeq hp hdD, hΦ⟩, ⟨hp, hΦ⟩, subset_snoc p d, fun i hi hi' => ?_,
    fun _ _ => Subset.refl _⟩
  rw [dom_snoc hp hdD] at hi
  obtain rfl := (mem_succ.1 hi).resolve_left hi'
  rwa [app_snoc_last hp' hdD, rst_snoc_of_subset hp hdD (Subset.refl _), hp'.rst_self]

end Conditions

/-! ### Closure under almost all extensions -/

/-- The set `Z` contains each finite sequence `q` such that almost all one-point extensions, in the
sense of `U(q)`, are in `Z`. -/
def NodeCl (D U Z : V) : Prop := ∀ q, q ∈ FinSeq D → sep D (fun d => snoc q d ∈ Z) ∈ app U q → q ∈ Z

@[defn] protected theorem DP.nodeCl {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => NodeCl (f c) (g c) (h c) := by unfold NodeCl; prove_def

@[defnu] protected theorem UP.nodeCl {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UP fun A c => NodeCl (f A c) (g A c) (h A c) := by unfold NodeCl; prove_up

/-- The least set of finite sequences that contains `S` and is closed in the sense of `NodeCl`. -/
noncomputable def npkZ (D U S : V) : V := sep (FinSeq D) fun q => ∀ Z, S ⊆ Z → NodeCl D U Z → q ∈ Z

@[defn] protected theorem DT.npkZ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => npkZ (f c) (g c) (h c) := by unfold DerivedModel.npkZ; prove_def

@[defnu] protected theorem UT.npkZ {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UT fun A c => npkZ (f A c) (g A c) (h A c) := by unfold DerivedModel.npkZ; prove_up

/-- The set `S` contains almost all one-point extensions of each of its elements. -/
def NodeUp (D U S : V) : Prop := ∀ q, q ∈ S → sep D (fun d => snoc q d ∈ S) ∈ app U q

section Closure

variable {S S' Z : V}

theorem mem_npkZ : q ∈ npkZ D U S ↔ q ∈ FinSeq D ∧ ∀ Z, S ⊆ Z → NodeCl D U Z → q ∈ Z := mem_sep

theorem subset_npkZ (hS : S ⊆ FinSeq D) : S ⊆ npkZ D U S :=
  fun q hq => mem_npkZ.2 ⟨hS q hq, fun _ h _ => h q hq⟩

theorem npkZ_min (hSZ : S ⊆ Z) (hZ : NodeCl D U Z) : npkZ D U S ⊆ Z :=
  fun _ hq => (mem_npkZ.1 hq).2 Z hSZ hZ

variable (hU : IsNodeUlt D U)

include hU

theorem node_mono {A B : V} (hq : q ∈ FinSeq D) (h : sep D (fun d => snoc q d ∈ A) ∈ app U q)
    (h' : ∀ d, d ∈ D → snoc q d ∈ A → snoc q d ∈ B) : sep D (fun d => snoc q d ∈ B) ∈ app U q :=
  (hU q hq).up _ _ h (fun d hd => by obtain ⟨h1, h2⟩ := (mem_sep).1 hd; exact (mem_sep).2 ⟨h1, h' d h1 h2⟩)
    fun d hd => ((mem_sep).1 hd).1

theorem nodeCl_npkZ : NodeCl D U (npkZ D U S) := fun q hq h =>
  mem_npkZ.2 ⟨hq, fun _ hS hZ => hZ q hq (node_mono hU hq h fun _ _ hd => (mem_npkZ.1 hd).2 _ hS hZ)⟩

theorem nodeUp_npkZ (hS : S ⊆ FinSeq D) (hup : NodeUp D U S) : NodeUp D U (npkZ D U S) := fun q hq => by
  by_contra hcon
  have hqF := (mem_npkZ.1 hq).1
  have hqS : q ∉ S := fun h => hcon (node_mono hU hqF (hup q h) fun d _ hd => subset_npkZ hS _ hd)
  have h1 : q ∈ npkZ D U S \ upair q q :=
    npkZ_min (fun s hs => mem_sdiff.2 ⟨subset_npkZ hS s hs,
      fun h => hqS (by rw [mem_upair, or_self] at h; exact h ▸ hs)⟩) (fun r hr h => by
        have h2 := node_mono (B := npkZ D U S) hU hr h fun d _ hd => (mem_sdiff.1 hd).1
        refine mem_sdiff.2 ⟨nodeCl_npkZ hU r hr h2, fun h3 => hcon ?_⟩
        rw [mem_upair, or_self] at h3
        rwa [h3] at h2) q hq
  exact (mem_sdiff.1 h1).2 (by simp)

/-- The closures of two disjoint sets of this kind are disjoint. -/
theorem npkZ_disjoint (hS : S ⊆ FinSeq D) (hS' : S' ⊆ FinSeq D) (hup : NodeUp D U S) (hup' : NodeUp D U S')
    (hd : ∀ q, q ∈ S → q ∉ S') : ∀ q, q ∈ npkZ D U S → q ∉ npkZ D U S' := by
  have h0 : ∀ {B : V}, NodeUp D U B → NodeCl D U (FinSeq D \ B) := fun {B} hB q hq h =>
    mem_sdiff.2 ⟨hq, fun h1 => (hU q hq).disjoint h (hB q h1) fun d hd hd' =>
      (mem_sdiff.1 ((mem_sep).1 hd).2).2 ((mem_sep).1 hd').2⟩
  have h1 : npkZ D U S' ⊆ FinSeq D \ S :=
    npkZ_min (fun s hs => mem_sdiff.2 ⟨hS' s hs, fun h => hd s h hs⟩) (h0 hup)
  have h2 : npkZ D U S ⊆ FinSeq D \ npkZ D U S' :=
    npkZ_min (fun s hs => mem_sdiff.2 ⟨hS s hs, fun h => (mem_sdiff.1 (h1 s h)).2 hs⟩)
      (h0 (nodeUp_npkZ hU hS' hup'))
  exact fun q hq => (mem_sdiff.1 (h2 q hq)).2

/-- Almost no one-point extension of a finite sequence outside the closure is in the closure. -/
theorem sep_notMem_npkZ (hq : q ∈ FinSeq D) :
    sep D (fun d => q ∉ npkZ D U S → snoc q d ∉ npkZ D U S) ∈ app U q := by
  have hμ := hU q hq
  have h0 : ∀ d, d ∈ sep D (fun d => q ∉ npkZ D U S → snoc q d ∉ npkZ D U S) ↔
      d ∈ D ∧ (q ∉ npkZ D U S → snoc q d ∉ npkZ D U S) := fun d => mem_sep
  by_cases h : q ∈ npkZ D U S
  · exact hμ.up _ _ hμ.top_mem (fun d hd => (h0 d).2 ⟨hd, fun h' => (h' h).elim⟩) fun d hd => ((h0 d).1 hd).1
  · refine hμ.up _ _ ((hμ.sdiff_mem_iff (Z := sep D fun d => snoc q d ∈ npkZ D U S) fun d hd =>
      ((mem_sep).1 hd).1).2 fun h1 => h (nodeCl_npkZ hU q hq h1)) (fun d hd => ?_) fun d hd => ((h0 d).1 hd).1
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hd
    exact (h0 d).2 ⟨h1, fun _ h3 => h2 ((mem_sep).2 ⟨h1, h3⟩)⟩

end Closure

/-! ### Decisions with a fixed finite sequence -/

/-- The finite sequences `q` such that a condition `(q, Ψ)` forces `φ`. -/
noncomputable def npkS (D U : V) {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V) : V :=
  sep (FinSeq D) fun q => ∃ Ψ, Forces (npkP D U) (npkR D U) φ (opair q Ψ) v

theorem DT.npkS {m : ℕ} {f g : (Fin m → V) → V} (hf : DT f) (hg : DT g)
    (φ : L.BoundedFormula Empty n) {v : Fin n → (Fin m → V) → V} (hv : ∀ i, DT (v i)) :
    DT fun c => DerivedModel.npkS (f c) (g c) φ fun i => v i c := by
  unfold DerivedModel.npkS
  refine DT.sep (by prove_def) (DP.ex ?_)
  exact DP.forces φ (DT.npkP hf.comp_init.comp_init hg.comp_init.comp_init)
    (DT.npkR hf.comp_init.comp_init hg.comp_init.comp_init) (.opair (.init_var _) (.var _)) fun i =>
      (hv i).comp_init.comp_init

/-- The function that gives for `q` the set of the `d` such that the step from `q` to `q ⌢ d` does
not enter the closure of `S` or of `S'`. -/
noncomputable def npkE (D U S S' : V) : V :=
  lam (FinSeq D) fun q => sep D (fun d => q ∉ npkZ D U S → snoc q d ∉ npkZ D U S) ∩
    sep D fun d => q ∉ npkZ D U S' → snoc q d ∉ npkZ D U S'

@[defn] protected theorem DT.npkE {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => npkE (f c) (g c) (h c) (k c) := by unfold DerivedModel.npkE; prove_def

/-- A function `Φ` that is defined from `φ` and `v` such that the conditions `(p, Φ)` decide `φ(v)`.
-/
noncomputable def npkD (D U : V) {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V) : V :=
  npkE D U (npkS D U φ v) (npkS D U ∼φ v)

theorem DT.npkD {m : ℕ} {f g : (Fin m → V) → V} (hf : DT f) (hg : DT g)
    (φ : L.BoundedFormula Empty n) {v : Fin n → (Fin m → V) → V} (hv : ∀ i, DT (v i)) :
    DT fun c => DerivedModel.npkD (f c) (g c) φ fun i => v i c :=
  DT.npkE hf hg (DT.npkS hf hg φ hv) (DT.npkS hf hg ∼φ hv)

section Decide

variable (hU : IsNodeUlt D U) (φ : L.BoundedFormula Empty n) (v : Fin n → V)

theorem mem_npkS {φ : L.BoundedFormula Empty n} {v : Fin n → V} :
    q ∈ npkS D U φ v ↔ ∃ Ψ, Forces (npkP D U) (npkR D U) φ (opair q Ψ) v := by
  rw [npkS, mem_sep (DP.ex (DP.forces φ (.const _) (.const _) (.opair (.init_var _) (.var _))
    fun i => .const _))]
  exact and_iff_right_of_imp fun ⟨Ψ, h⟩ => (opair_mem_npkP.1 h.mem).1

theorem npkS_subset : npkS D U φ v ⊆ FinSeq D := fun _ hq => by
  obtain ⟨Ψ, h⟩ := mem_npkS.1 hq
  exact (opair_mem_npkP.1 h.mem).1

include hU

theorem nodeUp_npkS : NodeUp D U (npkS D U φ v) := fun q hq => by
  obtain ⟨Ψ, h⟩ := mem_npkS.1 hq
  obtain ⟨hq', hΨ⟩ := opair_mem_npkP.1 h.mem
  exact (hU q hq').up _ _ (hΨ.2 q hq')
    (fun d hd => (mem_sep).2 ⟨(hU q hq').sub _ (hΨ.2 q hq') d hd,
      mem_npkS.2 ⟨Ψ, h.mono (npk hU).isPoset (le_npk_snoc hU hq' hΨ hd)⟩⟩) fun d hd => ((mem_sep).1 hd).1

theorem npkS_disjoint : ∀ q, q ∈ npkS D U φ v → q ∉ npkS D U ∼φ v := fun q hq hq' => by
  obtain ⟨Ψ, h⟩ := mem_npkS.1 hq
  obtain ⟨Ψ', h'⟩ := mem_npkS.1 hq'
  obtain ⟨h1, hΨ⟩ := opair_mem_npkP.1 h.mem
  obtain ⟨-, hΨ'⟩ := opair_mem_npkP.1 h'.mem
  obtain ⟨h2, h3⟩ := le_npkI hU h1 hΨ hΨ'
  exact (forces_not.1 h').2 _ h3 (h.mono (npk hU).isPoset h2)

theorem isNodeFn_npkD : IsNodeFn D U (npkD D U φ v) :=
  isNodeFn_lam hU fun q hq => (hU q hq).inter _ _ (sep_notMem_npkZ hU hq) (sep_notMem_npkZ hU hq)

/-- **A fixed finite sequence decides.** If `Φ` is below `npkD D U φ v` at the finite sequences that
extend `p`, then the condition `(p, Φ)` decides `φ(v)`. -/
theorem npk_decide (hp : p ∈ FinSeq D) (hΦ : IsNodeFn D U Φ)
    (h : ∀ s, s ∈ FinSeq D → p ⊆ s → app Φ s ⊆ app (npkD D U φ v) s) :
    Forces (npkP D U) (npkR D U) φ (opair p Φ) v ∨ Forces (npkP D U) (npkR D U) ∼φ (opair p Φ) v := by
  have hP := (npk hU).isPoset
  have hpP : opair p Φ ∈ npkP D U := opair_mem_npkP.2 ⟨hp, hΦ⟩
  have key : ∀ χ : L.BoundedFormula Empty n,
      (∀ s, s ∈ FinSeq D → ∀ d, d ∈ app (npkD D U φ v) s → s ∉ npkZ D U (npkS D U χ v) →
        snoc s d ∉ npkZ D U (npkS D U χ v)) → p ∉ npkZ D U (npkS D U χ v) →
          Forces (npkP D U) (npkR D U) ∼χ (opair p Φ) v := fun χ hχ hpZ => by
    refine forces_not.2 ⟨hpP, fun y hy hf => ?_⟩
    obtain ⟨q, Ψ, -, -, rfl⟩ := exists_of_mem_npkP hy.1
    obtain ⟨⟨hq, -⟩, -, hpq, h1, -⟩ := le_npk.1 hy
    have h2 : ∀ r, r ∈ FinSeq D → p ⊆ r → r ⊆ q → r ∉ npkZ D U (npkS D U χ v) := fun r hr hpr => by
      refine FinSeq_induction_above (P := fun r => r ⊆ q → r ∉ npkZ D U (npkS D U χ v)) hp
        (fun _ => hpZ) (fun s d hs hps hd ih hsq => ?_) hr hpr
      obtain ⟨hds, hs'⟩ := mem_FinSeq_dom hs
      have hsq' : s ⊆ q := fun z hz => hsq z (subset_snoc s d z hz)
      have h3 := rst_dom_of_subset (snoc_mem_FinSeq hs hd) hq hsq
      have h4 : dom s ∈ dom q := dom_subset hsq _ (by rw [dom_snoc hs hd]; simp)
      have h5 : app q (dom s) = d := by
        rw [← app_snoc_last hs' hd, ← h3,
          (mem_FinSeq_dom hq).2.app_rst (dom_subset hsq) (by rw [dom_snoc hs hd]; simp)]
      have h6 := h1 _ h4 fun h7 => mem_irrefl _ (dom_subset hps _ h7)
      rw [h5, rst_dom_of_subset hs hq hsq'] at h6
      exact hχ s hs d (h s hs hps d h6) (ih hsq')
    exact h2 q hq hpq (Subset.refl _) (subset_npkZ (npkS_subset χ v) _ (mem_npkS.2 ⟨Ψ, hf⟩))
  have hm : ∀ s, s ∈ FinSeq D → ∀ d, d ∈ app (npkD D U φ v) s →
      (s ∉ npkZ D U (npkS D U φ v) → snoc s d ∉ npkZ D U (npkS D U φ v)) ∧
        (s ∉ npkZ D U (npkS D U ∼φ v) → snoc s d ∉ npkZ D U (npkS D U ∼φ v)) := fun s hs d hd => by
    rw [npkD, npkE, app_lam hs] at hd
    obtain ⟨h1, h2⟩ := mem_inter.1 hd
    exact ⟨((mem_sep).1 h1).2, ((mem_sep).1 h2).2⟩
  by_cases h1 : p ∈ npkZ D U (npkS D U φ v)
  · have h2 := key ∼φ (fun s hs d hd => (hm s hs d hd).2)
      (npkZ_disjoint hU (npkS_subset _ _) (npkS_subset _ _) (nodeUp_npkS hU _ _) (nodeUp_npkS hU _ _)
        (npkS_disjoint hU φ v) p h1)
    refine .inl (Forces.of_dense hP hpP fun q hq => ?_)
    obtain ⟨r, hr, h3 | h3⟩ := exists_decides hP φ v hq.1
    · exact ⟨r, hr, h3⟩
    · exact ((forces_not.1 h2).2 r (hP.trans hr hq) h3).elim
  · exact .inr (key φ (fun s hs d hd => (hm s hs d hd).1) h1)

end Decide

section Family

variable (hU : IsNodeUlt D U) (hc : CtblNode D U)

include hU hc

/-- The intersection of countably many functions with values in the ultrafilters. -/
theorem isNodeFn_prkF (hI : I ≼ᶜ omega) {F : V → V} (hF : ∀ i, i ∈ I → IsNodeFn D U (F i))
    (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsNodeFn D U (prkF D I F) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) :=
    fun hf => hd.subst (t := fun _ => _) fun _ => hf
  exact isNodeFn_lam hU fun s hs => (hc s hs).inter (hU s hs) hI fun i hi => (hF i hi).2 s hs

/-- **A fixed finite sequence decides a countable family.** The function depends only on `D`, `U`,
the formula and the names, not on the finite sequence. -/
theorem npk_decide_prkF (hI : I ≼ᶜ omega) (φ : L.BoundedFormula Empty n) {v : Fin n → V → V}
    (hv : ∀ j, DT fun c : Fin 1 → V => v j (c 0)) :
    IsNodeFn D U (prkF D I fun i => npkD D U φ fun j => v j i) ∧ ∀ p Φ, p ∈ FinSeq D → IsNodeFn D U Φ →
      (∀ s, s ∈ FinSeq D → p ⊆ s → app Φ s ⊆ app (prkF D I fun i => npkD D U φ fun j => v j i) s) →
        ∀ i, i ∈ I → Forces (npkP D U) (npkR D U) φ (opair p Φ) (fun j => v j i) ∨
          Forces (npkP D U) (npkR D U) ∼φ (opair p Φ) fun j => v j i := by
  have hd : DT fun c : Fin 1 → V => npkD D U φ fun j => v j (c 0) := DT.npkD (.const _) (.const _) φ hv
  generalize hF : (fun i => npkD D U φ fun j => v j i) = F
  have hF' : ∀ i, F i = npkD D U φ fun j => v j i := fun i => by rw [← hF]
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by rw [← hF]; exact hd
  refine ⟨isNodeFn_prkF hU hc hI (fun i _ => by rw [hF']; exact isNodeFn_npkD hU φ _) hFd,
    fun p Φ hp hΦ h i hi => ?_⟩
  exact npk_decide hU φ (fun j => v j i) hp hΦ fun s hs hps d hds =>
    hF' i ▸ app_prkF_subset hi hs hFd d (h s hs hps d hds)

/-- **Countably many statements are decided without an extension of the finite sequence.** -/
theorem npk_decide_family (hI : I ≼ᶜ omega) (φ : L.BoundedFormula Empty n)
    {v : Fin n → V → V} (hv : ∀ j, DT fun c : Fin 1 → V => v j (c 0)) (hp : opair p Φ ∈ npkP D U) :
    ∃ Ψ, Le (npkP D U) (npkR D U) (opair p Ψ) (opair p Φ) ∧ ∀ i, i ∈ I →
      Forces (npkP D U) (npkR D U) φ (opair p Ψ) (fun j => v j i) ∨
        Forces (npkP D U) (npkR D U) ∼φ (opair p Ψ) fun j => v j i := by
  obtain ⟨hp, hΦ⟩ := opair_mem_npkP.1 hp
  obtain ⟨h1, h2⟩ := npk_decide_prkF hU hc hI φ hv
  obtain ⟨h3, h4⟩ := le_npkI hU hp hΦ h1
  exact ⟨_, h3, h2 p _ hp (hΦ.prkI hU h1) fun s hs _ => (le_npk.1 h4).2.2.2.2 s hs⟩

end Family

/-! ### The generic sequence -/

namespace NPrikry

variable {hU : IsNodeUlt D U} (G : Generic (npk hU)) {i : V}

theorem mem_seq {x : G.Ext} : x ∈ prkSeq G.gen ↔ ∃ q Ψ, opair q Ψ ∈ G ∧ x ∈ G.chkEmb q := by
  rw [prkSeq, mem_bigU]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨c, hc, rfl⟩ := G.mem_gen.1 hy
    obtain ⟨q, Ψ, -, -, rfl⟩ := exists_of_mem_npkP (G.mem_P hc)
    refine ⟨q, Ψ, hc, ?_⟩
    rwa [← G.chkEmb_apply, ← G.chkEmb.map_pfst, pfst_opair] at hx
  · rintro ⟨q, Ψ, hc, hx⟩
    exact ⟨G.chkEmb (opair q Ψ), G.chk_mem_gen.2 hc, by rwa [← G.chkEmb.map_pfst, pfst_opair]⟩

variable {G}

theorem mem_FinSeq_of_mem (h : opair q Ψ ∈ G) : q ∈ FinSeq D ∧ IsNodeFn D U Ψ := opair_mem_npkP.1 (G.mem_P h)

/-- The finite sequences of two conditions in the generic filter have the same values. -/
theorem rst_eq (h : opair p Φ ∈ G) (h' : opair q Ψ ∈ G) (hp : k ⊆ dom p) (hq : k ⊆ dom q) :
    rst p k = rst q k := by
  obtain ⟨r, -, h1, h2⟩ := G.dir h h'
  obtain ⟨r, Χ, -, -, rfl⟩ := exists_of_mem_npkP h1.1
  obtain ⟨⟨hr, -⟩, ⟨hp', -⟩, h1, -⟩ := le_npk.1 h1
  obtain ⟨-, ⟨hq', -⟩, h2, -⟩ := le_npk.1 h2
  rw [← rst_dom_of_subset hp' hr h1, ← rst_dom_of_subset hq' hr h2, rst_rst hp, rst_rst hq]

/-- Every natural number is in the domain of the finite sequence of a condition in the generic
filter. -/
theorem exists_dom (G : Generic (npk hU)) (hk : k ∈ (omega : V)) : ∃ q Ψ, opair q Ψ ∈ G ∧ k ∈ dom q := by
  have hsnoc : ∀ {p Φ : V}, p ∈ FinSeq D → IsNodeFn D U Φ →
      ∃ d, d ∈ D ∧ Le (npkP D U) (npkR D U) (opair (snoc p d) Φ) (opair p Φ) := fun {p Φ} hp hΦ => by
    obtain ⟨d, hd⟩ := (hU p hp).nonempty (hΦ.2 p hp)
    exact ⟨d, (hU p hp).sub _ (hΦ.2 p hp) d hd, le_npk_snoc hU hp hΦ hd⟩
  have h : ∀ x, x ∈ npkP D U → ∃ y, Le (npkP D U) (npkR D U) y x ∧ k ∈ dom (pfst y) := fun x hx => by
    refine omega_induction (P := fun k => ∃ y, Le (npkP D U) (npkR D U) y x ∧ k ∈ dom (pfst y))
      (by prove_def) ?_ (fun k hk ih => ?_) hk
    · obtain ⟨p, Φ, hp, hΦ, rfl⟩ := exists_of_mem_npkP hx
      by_cases h0 : ∅ ∈ dom p
      · exact ⟨_, (npk hU).isPoset.refl hx, by rwa [pfst_opair]⟩
      · obtain ⟨d, hdD, hd⟩ := hsnoc hp hΦ
        refine ⟨_, hd, ?_⟩
        rw [pfst_opair, dom_snoc hp hdD]
        rcases (isOrd_of_mem_omega (mem_FinSeq_dom hp).1).mem_or_subset isOrd_empty with h1 | h1
        · exact (notMem_empty _ h1).elim
        · rcases (isOrd_empty.subset_iff (isOrd_of_mem_omega (mem_FinSeq_dom hp).1)).1 h1 with h2 | h2
          · exact (h0 h2).elim
          · rw [← h2]; simp
    · obtain ⟨y, hy, hky⟩ := ih
      obtain ⟨p, Φ, hp, hΦ, rfl⟩ := exists_of_mem_npkP hy.1
      rw [pfst_opair] at hky
      obtain ⟨hdp, -⟩ := mem_FinSeq_dom hp
      obtain ⟨d, hdD, hd⟩ := hsnoc hp hΦ
      refine ⟨_, (npk hU).isPoset.trans hd hy, ?_⟩
      rw [pfst_opair, dom_snoc hp hdD]
      refine ((isOrd_of_mem_omega (succ_mem_omega hk)).mem_succ_iff (isOrd_of_mem_omega hdp)).2
        fun z hz => ?_
      rcases mem_succ.1 hz with hz | rfl
      · exact (isOrd_of_mem_omega hdp).trans hz hky
      · exact hky
  obtain ⟨y, hy, hk'⟩ := G.meets' (D := fun y => k ∈ dom (pfst y)) (by prove_def) h
  obtain ⟨q, Ψ, -, -, rfl⟩ := exists_of_mem_npkP (G.mem_P hy)
  exact ⟨q, Ψ, hy, by rwa [pfst_opair] at hk'⟩

/-- The generic sequence is a function on `ω` with values in `D`. -/
theorem isFunc_seq (G : Generic (npk hU)) : IsFunc (prkSeq G.gen) omega (G.chkEmb D) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · obtain ⟨q, Ψ, hq, hx⟩ := (mem_seq G).1 hx
    obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨hd, hq'⟩ := mem_FinSeq_dom (mem_FinSeq_of_mem hq).1
    obtain ⟨i, d, hi, hd', rfl⟩ := mem_prod.1 (hq'.1 _ hx')
    rw [G.chkEmb.map_opair]
    exact opair_mem_prod.2 ⟨G.chkEmb.mem_omega_iff.2 (isOrd_omega.trans hi hd), G.chkEmb.mem_iff.2 hd'⟩
  · obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    obtain ⟨q, Ψ, hq, hkq⟩ := exists_dom G hk'
    have hq' := (mem_FinSeq_dom (mem_FinSeq_of_mem hq).1).2
    refine ⟨G.chkEmb (app q k), (mem_seq G).2 ⟨q, Ψ, hq, by
      rw [← G.chkEmb.map_opair, G.chkEmb.mem_iff]; exact hq'.opair_app_mem hkq⟩, fun y hy => ?_⟩
    obtain ⟨r, Χ, hr, hy⟩ := (mem_seq G).1 hy
    obtain ⟨z, hz, h1⟩ := G.chkEmb.mem_map.1 hy
    have hr' := (mem_FinSeq_dom (mem_FinSeq_of_mem hr).1).2
    obtain ⟨i, d, hi, hd, rfl⟩ := mem_prod.1 (hr'.1 _ hz)
    rw [G.chkEmb.map_opair] at h1
    obtain ⟨h2, rfl⟩ := opair_inj.1 h1
    obtain rfl := G.chkEmb.inj h2
    have hs : ∀ {s : V}, s ∈ FinSeq D → k ∈ dom s → succ k ⊆ dom s := fun hs hk z hz => by
      rcases mem_succ.1 hz with hz | rfl
      · exact (isOrd_of_mem_omega (mem_FinSeq_dom hs).1).trans hz hk
      · exact hk
    have hrk := hs (mem_FinSeq_of_mem hr).1 hi
    have hqk := hs (mem_FinSeq_of_mem hq).1 hkq
    rw [(hr'.opair_mem_iff hi).1 hz, ← hr'.app_rst hrk (mem_succ.2 (.inr rfl)),
      rst_eq hr hq hrk hqk, hq'.app_rst hqk (mem_succ.2 (.inr rfl))]

/-- The initial segments of the generic sequence are those of the finite sequences in the generic
filter. -/
theorem rst_seq (h : opair q Ψ ∈ G) (hk : k ⊆ dom q) :
    rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb (rst q k) := by
  obtain ⟨hd, hq⟩ := mem_FinSeq_dom (mem_FinSeq_of_mem h).1
  have h1 : G.chkEmb q ⊆ prkSeq G.gen := fun x hx => (mem_seq G).2 ⟨q, Ψ, h, hx⟩
  have hkω : k ⊆ (omega : V) := fun z hz => isOrd_omega.trans (hk z hz) hd
  have h2 : G.chkEmb k ⊆ (omega : G.Ext) := by
    rw [← G.chkEmb.map_omega]; exact G.chkEmb.subset_iff.2 hkω
  refine ((isFunc_seq G).rst h2).ext (G.chkEmb.isFunc_iff.2 (hq.rst hk)) fun i hi => ?_
  obtain ⟨i, hi', rfl⟩ := G.chkEmb.mem_map.1 hi
  rw [(isFunc_seq G).app_rst h2 hi, ← G.chkEmb.map_app, hq.app_rst hk hi']
  refine (((isFunc_seq G).opair_mem_iff (h2 _ hi)).1 (h1 _ ?_)).symm
  rw [← G.chkEmb.map_opair, G.chkEmb.mem_iff]; exact hq.opair_app_mem (hk i hi')

theorem app_seq (h : opair q Ψ ∈ G) (hk : k ∈ dom q) :
    app (prkSeq G.gen) (G.chkEmb k) = G.chkEmb (app q k) := by
  obtain ⟨hd, hq⟩ := mem_FinSeq_dom (mem_FinSeq_of_mem h).1
  have h1 : G.chkEmb (opair k (app q k)) ∈ prkSeq G.gen :=
    (mem_seq G).2 ⟨q, Ψ, h, G.chkEmb.mem_iff.2 (hq.opair_app_mem hk)⟩
  rw [G.chkEmb.map_opair] at h1
  exact (((isFunc_seq G).opair_mem_iff (G.chkEmb.mem_omega_iff.2 (isOrd_omega.trans hk hd))).1 h1).symm

/-- Each initial segment of the generic sequence is the finite sequence of a condition below a given
one. -/
theorem exists_segment (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) :
    ∃ q Ψ, opair q Ψ ∈ G ∧ Le (npkP D U) (npkR D U) (opair q Ψ) (opair p Φ) ∧ k ⊆ dom q ∧
      rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb (rst q k) := by
  obtain ⟨r, Χ, hr, hkr⟩ := exists_dom G hk
  obtain ⟨x, hx, h1, h2⟩ := G.dir h hr
  obtain ⟨q, Ψ, -, -, rfl⟩ := exists_of_mem_npkP h1.1
  obtain ⟨⟨hq, -⟩, -, h3, -⟩ := le_npk.1 h2
  have hkq : k ⊆ dom q := (isOrd_of_mem_omega (mem_FinSeq_dom hq).1).1 k (dom_subset h3 k hkr)
  exact ⟨q, Ψ, hx, h1, hkq, rst_seq hx hkq⟩

/-- After the finite sequence of a condition the terms of the generic sequence are in the sets of
the condition. -/
theorem app_seq_mem (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) (hkp : k ∉ dom p) :
    app (prkSeq G.gen) (G.chkEmb k) ∈ app (G.chkEmb Φ) (rst (prkSeq G.gen) (G.chkEmb k)) := by
  obtain ⟨q, Ψ, hq, h1, h2, -⟩ := exists_segment h (succ_mem_omega hk)
  have hkq : k ∈ dom q := h2 k (by simp)
  obtain ⟨-, -, -, h3, -⟩ := le_npk.1 h1
  rw [app_seq hq hkq, rst_seq hq fun z hz => h2 z (mem_succ.2 (.inl hz)), ← G.chkEmb.map_app,
    G.chkEmb.mem_iff]
  exact h3 k hkq hkp

/-- **Conditions in the generic filter.** Let `(p, Φ)` be in the filter, and let `r` be an initial
segment of the generic sequence that extends `p`. If `Φ(s) ⊆ Φ'(s)` or `Φ'(s) = D` for each finite
sequence `s`, then `(r, Φ')` is in the filter. -/
theorem mem_of_segment {r Φ' : V} (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k)
    (hr : rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb r) (hΦ' : IsNodeFn D U Φ')
    (h1 : ∀ s, s ∈ FinSeq D → (app Φ s ⊆ app Φ' s ∨ app Φ' s = D)) : opair r Φ' ∈ G := by
  obtain ⟨q, Ψ, hq, h2, h3, h4⟩ := exists_segment h hk
  obtain rfl : r = rst q k := G.chkEmb.inj (hr.symm.trans h4)
  obtain ⟨⟨hq', hΨ⟩, ⟨hp, -⟩, h5, h6, h7⟩ := le_npk.1 h2
  obtain ⟨hdq, hqf⟩ := mem_FinSeq_dom hq'
  obtain ⟨hrF, hrd⟩ := rst_mem_FinSeq_of_subset hq' hk h3
  have h8 : ∀ s, s ∈ FinSeq D → ∀ d, d ∈ app Φ s → d ∈ D → d ∈ app Φ' s :=
    fun s hs d hd hdD => (h1 s hs).elim (fun h => h d hd) fun h => h ▸ hdD
  refine G.up hq (le_npk.2 ⟨⟨hq', hΨ⟩, ⟨hrF, hΦ'⟩, rst_subset_self q k, fun i hi hi' => ?_,
    fun s hs d hd => h8 s hs d (h7 s hs d hd) ((hU s hs).sub _ (hΨ.2 s hs) d hd)⟩)
  rw [hrd] at hi'
  exact h8 _ (rst_mem_FinSeq_of_subset hq' (isOrd_omega.trans hi hdq)
    ((isOrd_of_mem_omega hdq).1 i hi)).1 _ (h6 i hi fun h => hi' (hpk i h)) (hqf.app_mem hi)

/-- For a function `Φ` with values in the ultrafilters, some condition `(p, Ψ)` with `Ψ ≤ Φ` is in
the generic filter. -/
theorem exists_mem_le (G : Generic (npk hU)) (hΦ : IsNodeFn D U Φ) :
    ∃ p Ψ, opair p Ψ ∈ G ∧ ∀ s, s ∈ FinSeq D → app Ψ s ⊆ app Φ s := by
  obtain ⟨y, hy, h⟩ := G.meets' (D := fun y => ∀ s, s ∈ FinSeq D → app (psnd y) s ⊆ app Φ s) (by prove_def)
    fun x hx => by
      obtain ⟨p, Ψ, hp, hΨ, rfl⟩ := exists_of_mem_npkP hx
      obtain ⟨h1, h2⟩ := le_npkI hU hp hΨ hΦ
      exact ⟨_, h1, by rw [psnd_opair]; exact (le_npk.1 h2).2.2.2.2⟩
  obtain ⟨p, Ψ, -, -, rfl⟩ := exists_of_mem_npkP (G.mem_P hy)
  exact ⟨p, Ψ, hy, by rwa [psnd_opair] at h⟩

/-- Let `Q` be a set of finite sequences such that almost all one-point extensions of each finite
sequence belong to `Q`. Then all sufficiently long initial segments of the generic sequence belong
to `Q`. -/
theorem exists_segment_of_ae (G : Generic (npk hU)) {Q : V}
    (hQ : ∀ s, s ∈ FinSeq D → sep D (fun d => snoc s d ∈ Q) ∈ app U s) :
    ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ∈ k → ∃ q, q ∈ Q ∧
      rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb q := by
  obtain ⟨p, Ψ, hG, h1⟩ := exists_mem_le G (isNodeFn_lam hU (F := fun s => sep D fun d => snoc s d ∈ Q) hQ)
  have hp := (mem_FinSeq_of_mem hG).1
  refine ⟨dom p, (mem_FinSeq_dom hp).1, fun k hk hpk => ?_⟩
  obtain ⟨q, Χ, hq, h2, hkq, h3⟩ := exists_segment hG hk
  refine ⟨_, ?_, h3⟩
  obtain ⟨⟨hqF, -⟩, -, -, h4, -⟩ := le_npk.1 h2
  obtain ⟨hdq, hqf⟩ := mem_FinSeq_dom hqF
  obtain ⟨j, hj, rfl⟩ : ∃ j, j ∈ (omega : V) ∧ k = succ j := by
    rcases omega_cases hk with rfl | h
    · exact (notMem_empty _ hpk).elim
    · exact h
  have hjq : j ∈ dom q := hkq j (by simp)
  have hjp : j ∉ dom p := fun h => by
    rcases mem_succ.1 hpk with h6 | h6
    · exact mem_irrefl _ ((isOrd_of_mem_omega hj).trans h h6)
    · exact mem_irrefl _ (h6 ▸ h)
  have hjF := (rst_mem_FinSeq_of_subset hqF hj fun z hz => hkq z (mem_succ.2 (.inl hz))).1
  have h5 := h1 _ hjF _ (h4 j hjq hjp)
  rw [app_lam (F := fun s => sep D fun d => snoc s d ∈ Q) hjF] at h5
  have h6 := ((mem_sep).1 h5).2
  rwa [snoc_rst_of_mem hqF hjq] at h6

end NPrikry

end DerivedModel
