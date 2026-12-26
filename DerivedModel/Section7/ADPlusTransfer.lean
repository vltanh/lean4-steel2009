module

public import DerivedModel.Section7.Theorem7_1Borel

/-!
# `AD⁺` as a property of the single sets of reals

The failures of `AD⁺` in a model `W` of ZF are coded by sets of reals, through statements that have
only quantifiers over the reals (`SDet`, `CDcn`, `CtrOD`, `CtrBo`).

* `NoCtr E`: the set `E` of reals does not code a failure of `AD⁺`. `UR.noCtr`: this is expressed by
  one formula with quantifiers over the reals.
* `adPlus_of_noCtr`: if no set of reals codes a failure, then `AD⁺` holds.
* `noCtr_iff_of_emb`: the property is the same in two models with the same reals.
* `ADPlus.noCtr`: in a model of `AD⁺`, a Suslin and co-Suslin set does not code a failure.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The set `E` of reals does not code a failure of `AD⁺`: the game with the payoff `E` is
determined, dependent choice holds for the relation that `E` codes, and `E` codes neither a
counterexample to Ordinal Determinacy nor a set of reals that is not `∞`-Borel. -/
def NoCtr {W : Type u} [L.Structure W] [IsZF W] (E : W) : Prop :=
  SDet E ∧ CDcn E ∧ ¬ CtrOD E ∧ ¬ CtrBo E

theorem UR.noCtr {n : ℕ} : UR fun A E (_ : Fin n → A) => NoCtr E :=
  .and UR.sDet (.and UR.cDcn (.and UR.ctrOD.not UR.ctrBo.not))

section

variable {W N : Type u} [L.Structure W] [L.Structure N] [IsZF W] [IsZF N]

/-- **`AD⁺` from the single sets of reals.** -/
theorem adPlus_of_noCtr (h : ∀ E : W, E ⊆ Rl W → NoCtr E) : ADPlus W := by
  have hW : AD W := fun A hA => isDet_iff_sDet.2 (h A hA).1
  have hD : DCon (Rl W) := dcon_iff_cDcn.2 fun E hE => (h E hE).2.1
  refine ⟨hW, hD, fun θ l f A hθ hl h0 hf hA => ?_, fun A hA => ?_⟩
  · by_contra hdet
    obtain ⟨E, hE, h1⟩ := hW.exists_ctrOD (hθ.isOrd.mem hl) (hθ.isImR hl h0) h0 hf hA hdet
    exact (h E hE).2.2.1 h1
  · by_contra hn
    obtain ⟨E, hE, h1⟩ := hW.exists_ctrBo hD hA hn
    exact (h E hE).2.2.2 h1

/-- Two models with the same reals agree on the sets that code a failure of `AD⁺`. -/
theorem noCtr_iff_of_emb (e : EndEmb W N) (hR : e (Rl W) = Rl N) {E : W} : NoCtr (e E) ↔ NoCtr E := by
  obtain ⟨φ, hφ⟩ := UR.noCtr.{u} (n := 0)
  have h1 := RF.real_endEmb e (fun y hy => by rw [← hR] at hy; exact (e.mem_map.1 hy).imp fun _ h => h.2)
    (E := E) φ ![]
  rw [show (fun i => e ((![] : Fin 0 → W) i)) = ![] from funext fun i => i.elim0] at h1
  exact (hφ ⟨N⟩ (e E) ![] fun i => i.elim0).trans (h1.trans (hφ ⟨W⟩ E ![] fun i => i.elim0).symm)

/-- In a model of `AD⁺`, a Suslin and co-Suslin set does not code a failure of `AD⁺`. -/
theorem ADPlus.noCtr (h : ADPlus W) {E : W} (hE : E ⊆ Rl W) (hS : SCS E) : NoCtr E :=
  ⟨isDet_iff_sDet.1 (h.ad E hE), dcon_iff_cDcn.1 h.dc E hE, h.ad.not_ctrOD h.dc hS, h.ad.not_ctrBo h.dc hS⟩

end

end DerivedModel
