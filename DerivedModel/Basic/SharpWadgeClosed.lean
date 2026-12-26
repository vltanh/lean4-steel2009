module

public import DerivedModel.Basic.SharpWadgeClosedUltrafilter
public import SetModel.Forcing.UniformRelation

/-!
# Forcing extensions of `L(P(ℝ))` and larger models of determinacy

Let `V` be a countable model of ZF, not necessarily well-founded, with `V = L(P(ℝ))`. No extension of `V` by a set
forcing contains a transitive class `W` with all ordinals and the reals of `V` that satisfies AD and dependent choice
for the reals, has `P(ℝ)^V` as an element and has a further set of reals (`not_genericExt_of_wadgeClosed`). This is
used for the theorem that a model of AD⁺ in which all sets of reals are Suslin is a derived model.

The proof takes one ultrapower. In `W` there is an ultrafilter on an ordinal that is complete over `V`
(`Sharp.PropCl.exists_isCplUlt`), and it stays complete over `V` in the extension (`Sharp.IsCplUlt.map`). Let `κ` be
the least ordinal such that some condition of some forcing of `V` forces an ultrafilter of this kind on `κ` to exist.
Then `κ` is definable in `V` without parameters. In an extension by this forcing, the ultrapower of `V` gives an
elementary embedding of `V` in `V` with critical point `κ`. The embedding fixes `κ`, because `κ` is definable: a
contradiction (`Sharp.IsCplUlt.false_of_definable`). This is the argument by which A. Suzuki shows that no elementary
embedding of `V` in `V` is definable from parameters, applied to extensions by forcing. It takes the place of the
sharp for `V` to which J. Steel and N. Trang refer in *AD⁺, derived models, and `Σ₁`-reflection*.

The parts of the proof:

* `SharpWadgeClosedLos`: the ultrapower of a model by an ultrafilter with choice functions (`Sharp.ChUlt`), the
  theorem of Łoś (`Sharp.ChUlt.los`), the embedding `Sharp.ChUlt.j` and its elementarity.
* `SharpWadgeClosedCollapse`: the collapse of the ultrapower inside a larger model that has the ultrafilter as an
  element (`Sharp.ChUlt.IsIn.exists_endEmb`).
* `SharpWadgeClosedEmbedding`: ultrafilters complete over `L(P)` (`Sharp.IsCplUlt`), their ultrapowers and the fixed
  point argument.
* `SharpWadgeClosedUltrafilter`: a Wadge closed `P` with a set of reals outside it (`Sharp.PropCl`), and the
  ultrafilter complete over `L(P)` that AD and dependent choice for the reals give.

## References

* A. Suzuki, *No elementary embedding from V into V is definable from parameters*, J. Symbolic Logic 64 (1999).
* J. Steel, N. Trang, *AD⁺, derived models, and `Σ₁`-reflection*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **No extension of `L(P(ℝ))` by a set forcing contains a larger model of determinacy.** Let `V` be a countable
model of ZF in which every set is in `L(P(ℝ))`. Let `W` be a transitive class of `V[G]` that has all ordinals and
the same reals as `V`, satisfies AD and dependent choice for the reals, and has the set `P` of the sets of reals of
`V` as an element. Then every set of reals of `W` is in `P`. -/
theorem not_genericExt_of_wadgeClosed [Countable V] (hL : ∀ x : V, InL (power (Rl V)) x) {ℙ : ForcingNotion V}
    (G : Generic ℙ) {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb W G.Ext)
    (hO : ∀ α : G.Ext, IsOrd α → ∃ β, e β = α) (hAD : AD W) (hdc : DCon (Rl W)) {P D : W}
    (hR : e (Rl W) = G.chkEmb (Rl V)) (hP : e P = G.chkEmb (power (Rl V))) (hD : D ⊆ Rl W) (hDP : D ∉ P) :
    False := by
  have hOV : ∀ {ℙ : ForcingNotion V} (H : Generic ℙ) (α : H.Ext), IsOrd α → ∃ β, H.chkEmb β = α :=
    fun H α hα => H.exists_eq_chk_of_isOrd hα
  have hPm : ∀ B : W, B ∈ P ↔ ∃ B', B' ⊆ Rl V ∧ e B = G.chkEmb B' := fun B => by
    rw [← e.mem_iff, hP, G.chkEmb.mem_map]
    exact exists_congr fun B' => by rw [mem_power]
  have hc : Sharp.PropCl P D :=
    { sub := fun B hB => by
        obtain ⟨B', hB', h1⟩ := (hPm B).1 hB
        rw [← e.subset_iff, h1, hR]; exact G.chkEmb.subset_iff.2 hB'
      mem := fun B hB hBL => by
        obtain ⟨B', h1⟩ := G.chkEmb.exists_of_inL (hOV G) (X := power (Rl V)) (u := e B) (by
          rw [← hP]; exact (e.inL_iff hO).2 hBL)
        refine (hPm B).2 ⟨B', ?_, h1⟩
        rw [← G.chkEmb.subset_iff, ← h1, ← hR]; exact e.subset_iff.2 hB
      real := (hPm _).2 ⟨_, Subset.refl _, hR⟩
      sub_right := hD
      notMem := hDP }
  obtain ⟨κ, μ, h⟩ := hc.exists_isCplUlt hAD hdc
  -- the ordinals for which some condition forces the existence of an ultrafilter
  obtain ⟨χ, hχ⟩ := (by prove_up : UP.{u} fun A (c : Fin 2 → A) => ∃ v, Sharp.IsCplUlt (c 0) (c 1) v)
  let Q : ∀ A : ZModel.{u}, A → Prop := fun A κ => ∃ C R p, IsPoset C R ∧ p ∈ C ∧
    Forces C R χ p fun i => ![chk κ, chk (power (Rl A))] i
  have hQ : ∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UP fun A c => Q A (f A c) := fun {n f} hf => by
    refine .ex (.ex (.ex (.and (by prove_up) (.and (by prove_up) (UP.forces χ (by prove_up) (by prove_up)
      (by prove_up) fun i => ?_)))))
    fin_cases i
    · exact .chk (by prove_up)
    · exact .chk (.power (by prove_up))
  have hval : ∀ {ℙ : ForcingNotion V} (H : Generic ℙ) (κ : V),
      (χ.Realize Empty.elim fun i => H.val (![chk κ, chk (power (Rl V))] i)) ↔
        ∃ v, Sharp.IsCplUlt (H.chkEmb κ) (H.chkEmb (power (Rl V))) v := fun H κ => by
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) (hχ ⟨H.Ext⟩ ![H.chkEmb κ, H.chkEmb (power (Rl V))]).symm
    funext i; fin_cases i <;> rfl
  obtain ⟨κ₁, hκ₁⟩ := hOV G (e κ) (e.isOrd_iff.2 h.1)
  have h1 : Q ⟨V⟩ κ₁ := by
    obtain ⟨p, hp, h2⟩ := (G.realize_iff χ _).1 ((hval G κ₁).2 ⟨e μ, by rw [hκ₁, ← hP]; exact h.map e hO⟩)
    exact ⟨ℙ.P, ℙ.R, p, ℙ.isPoset, G.mem_P hp, h2⟩
  have hκ₁O : IsOrd κ₁ := G.chkEmb.isOrd_iff.1 (hκ₁ ▸ e.isOrd_iff.2 h.1)
  obtain ⟨κ₀, hκ₀, ⟨C, R, p, hCR, hp, h2⟩, h3⟩ := hκ₁O.exists_least (P := Q ⟨V⟩) h1 ((hQ (.var 0)).dp ⟨V⟩)
  obtain ⟨H, hpH⟩ := exists_generic (⟨C, R, hCR⟩ : ForcingNotion V) hp
  obtain ⟨v, hv⟩ := (hval H κ₀).1 ((H.realize_iff χ _).2 ⟨p, hpH, h2⟩)
  refine hv.false_of_definable (hOV H) hL (Φ := fun A c => IsOrd (c 0) ∧ Q A (c 0) ∧ ∀ γ, γ ∈ c 0 → ¬ Q A γ)
    (.and (by prove_up) (.and (hQ (.var 0)) (.all (.imp (by prove_up) (.not (hQ (.var _)))))))
    ⟨hκ₀, ⟨C, R, p, hCR, hp, h2⟩, h3⟩ fun x hx => ?_
  obtain ⟨hx, h4, h5⟩ := hx
  rcases hx.trichotomy hκ₀ with h6 | h6 | h6
  · exact (h3 x h6 h4).elim
  · exact h6
  · exact (h5 κ₀ h6 ⟨C, R, p, hCR, hp, h2⟩).elim

end DerivedModel
