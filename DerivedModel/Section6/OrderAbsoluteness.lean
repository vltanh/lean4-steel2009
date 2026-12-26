module

public import DerivedModel.Section6.BaireOrder
public import DerivedModel.Section6.RealCorrectness
public import DerivedModel.Section6.RealOrder

/-!
# Generic absoluteness of the definable wellorder of the reals

Remark 6.4 of J. R. Steel, *The derived model theorem*. Let `l` be a limit of Woodin cardinals.

* `UP.realLt`: one formula defines the order `RealLt Hom_{<l}` in all models.
* `realLt_iff_ext`: for reals of a model, the order is the same in the model and in its extensions
  by posets of size less than `l`.
* `not_isUBk_realLt`: if all reals are `(Σ²₁)^{Hom_{<l}}` in countable ordinals, then the order is
  not `δ`-universally Baire, for `δ > ω`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Up

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem _root_.SetModel.UP.idxLt (hf : UT f) (hg : UT g) :
    UP fun A c => IdxLt (f A c) (g A c) := by unfold DerivedModel.IdxLt Bis NodeRel; prove_up

@[defnu] protected theorem _root_.SetModel.UP.bddIdx (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => BddIdx (f A c) (g A c) (h A c) := by unfold DerivedModel.BddIdx; prove_up

@[defnu] protected theorem _root_.SetModel.UP.hasBdd (hf : UT f) (hg : UT g) :
    UP fun A c => HasBdd (f A c) (g A c) := by unfold DerivedModel.HasBdd; prove_up

@[defnu] protected theorem _root_.SetModel.UP.wLeR (hf : UT f) (hg : UT g) :
    UP fun A c => WLeR (f A c) (g A c) := by unfold DerivedModel.WLeR; prove_up

@[defnu] protected theorem _root_.SetModel.UP.realLt (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => RealLt (f A c) (g A c) (h A c) := by unfold DerivedModel.RealLt RealLtBy; prove_up

end Up

/-- The order `RealLt Hom_{<l}` of the reals of `V` is the same in the extensions by posets of size
less than `l`. -/
theorem realLt_iff_ext {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l x y : V} {ℙ : ForcingNotion V}
    (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    RealLt (HomLt l omega) x y ↔ RealLt (HomLt (G.chkEmb l) omega) (G.chkEmb x) (G.chkEmb y) :=
  exists_UR_iff_ext hl hℙ G (P := fun _ E c => RealLtBy E (c 0) (c 1)) UR.realLtBy (c := ![x, y])
    fun i => by fin_cases i <;> assumption

/-- The second claim of Remark 6.4 (`rem:6.4`) for universally Baire sets: the order
`RealLt Hom_{<l}`, as a set of reals, is not `δ`-universally Baire for `δ > ω`, since it does not
have the property of Baire. -/
theorem not_isUBk_realLt {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l δ : V}
    (hl : IsLimWoodin l) (h : RealsSigHom l) (hδ : omega ∈ δ) :
    ¬ IsUBk δ omega (sep (Rl V) fun z => RealLt (HomLt l omega) (evn z) (odd z)) := by
  have hB : ∀ x y, x ∈ Rl V → y ∈ Rl V →
      (jn x y ∈ sep (Rl V) (fun z => RealLt (HomLt l omega) (evn z) (odd z)) ↔
        RealLt (HomLt l omega) x y) := fun x y hx hy => by
    rw [mem_sep, evn_jn hx hy, odd_jn hx hy, and_iff_right (jn_mem hx hy)]
  refine not_isUBk_of_min hδ (fun S hS h0 => ?_) fun x y hx hy => ?_
  · obtain ⟨m, hm, h1⟩ := exists_realLt_min hl h hS h0
    exact ⟨m, hm, fun y hy h2 => h1 y hy ((hB y m (hS y hy) (hS m hm)).1 h2)⟩
  · rw [hB x y hx hy, hB y x hy hx]
    exact realLt_total hl h hx hy

end DerivedModel
