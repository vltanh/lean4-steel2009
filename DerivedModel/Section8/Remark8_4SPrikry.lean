module

public import SetModel.Forcing.Prikry

/-!
# Prikry forcing with an ultrafilter for each finite sequence

Let `D` be a set, and let `U` be a function that gives an ultrafilter `U_s` on `D` for each finite sequence `s` of
elements of `D`. The conditions are the pairs `(p, Φ)` of a finite sequence `p` and a function `Φ` with `Φ(s) ∈ U_s`
for all `s`. A condition is extended by adding elements `d ∈ Φ(p)` to `p` and by making the sets `Φ(s)` smaller. If
`U_s` is the same ultrafilter for all `s`, this is the forcing of `SetModel.Forcing.Prikry`.

* `IsNodeUlt D U`, `CtblNode D U`: all `U_s` are ultrafilters, and they are closed under countable intersections.
* `npk hU`: the forcing notion.
* `npk_decide_family`: countably many statements are decided without an extension of the finite sequence. The proof
  needs no choice, because the new function is defined from the statements and the old function.
* `NPrikry.isFunc_seq`, `NPrikry.app_seq_mem`, `NPrikry.exists_segment`: the generic sequence.
* `NPrikry.exists_segment_of_ae`: the generic sequence has an initial segment from which on a property holds that
  holds for almost all one-point extensions of every finite sequence.

The library proves these facts for one ultrafilter, with the closure operator `prkZ`, and the proofs carry over.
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
    forall₂_congr fun s _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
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

/-- **Countably many statements are decided without an extension of the finite sequence.** -/
theorem npk_decide_family (hU : IsNodeUlt D U) (hc : CtblNode D U) (hI : I ≼ᶜ omega) (φ : L.BoundedFormula Empty n)
    {v : Fin n → V → V} (hv : ∀ j, DT fun c : Fin 1 → V => v j (c 0)) (hp : opair p Φ ∈ npkP D U) :
    ∃ Ψ, Le (npkP D U) (npkR D U) (opair p Ψ) (opair p Φ) ∧ ∀ i, i ∈ I →
      Forces (npkP D U) (npkR D U) φ (opair p Ψ) (fun j => v j i) ∨
        Forces (npkP D U) (npkR D U) ∼φ (opair p Ψ) fun j => v j i := by
  sorry

namespace NPrikry

variable {hU : IsNodeUlt D U} (G : Generic (npk hU))

/-- The generic sequence is a function on `ω` with values in `D`. -/
theorem isFunc_seq : IsFunc (prkSeq G.gen) omega (G.chkEmb D) := by
  sorry

/-- Each initial segment of the generic sequence is the finite sequence of a condition below a given one. -/
theorem exists_segment (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) :
    ∃ q Ψ, opair q Ψ ∈ G ∧ Le (npkP D U) (npkR D U) (opair q Ψ) (opair p Φ) ∧ k ⊆ dom q ∧
      rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb (rst q k) := by
  sorry

/-- After the finite sequence of a condition the terms of the generic sequence are in the sets of the condition. -/
theorem app_seq_mem (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) (hkp : k ∉ dom p) :
    app (prkSeq G.gen) (G.chkEmb k) ∈ app (G.chkEmb Φ) (rst (prkSeq G.gen) (G.chkEmb k)) := by
  sorry

/-- Let `Q` be a set of finite sequences such that almost all one-point extensions of each finite sequence belong to
`Q`. Then all sufficiently long initial segments of the generic sequence belong to `Q`. -/
theorem exists_segment_of_ae {Q : V} (hQ : ∀ s, s ∈ FinSeq D → sep D (fun d => snoc s d ∈ Q) ∈ app U s) :
    ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ∈ k → ∃ q, q ∈ Q ∧
      rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb q := by
  sorry

end NPrikry

end DerivedModel
