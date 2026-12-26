module

public import DerivedModel.Section7.Lemma7_4Claim3
public import DerivedModel.Section8.Remark8_4SDerived
public import DerivedModel.Section8.Remark8_4SExtension

/-!
# The ultrapower of Lemma 7.6 and the model `V`

Let `N` be the model of a `HomModel` for `V`. Lemma 7.6 gives an elementary embedding `j` of `N` into an ultrapower
whose reals are the reals of `V`. The ultrapower and `V` are not submodels of one model, and the ultrapower can be
ill-founded. The structure `UltComp M γ` lists what they have in common.

* `UltComp.R d x`: the real `d` of the ultrapower is the real `x` of `V`.
* `UltComp.S D A`: the set `D` of the ultrapower and the set `A` of `V` have the same reals as elements.
* `UltComp.star`, `UltComp.hom`, `UltComp.initial`: `j(p[T])` is the set given by the tree `T`. Each set of reals of `V`
  belongs to `j(Hom_{<l})`, and these sets are an initial segment of `j(Hom_{<l})` in the Wadge order.
* `UltComp.hcSatR_iff`: the ultrapower and `V` satisfy the same formulas over `(HC, ∈, A, B)` with real parameters.
* `UltComp.level`: the ultrapower computes the level `L_γ(P(ℝ))` of `V`.
* `UltComp.eq_or_wlow`: the sets of reals of `V` are `j(Hom_{<l})` or the sets below one of its elements.
* `HomModel.exists_ultComp`: such an ultrapower exists for each ordinal `γ` of `V`.

## References

* J. R. Steel, *The derived model theorem*, Lemma 7.6 and Claim 3 in the proof of Lemma 7.4.
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 26.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V]

/-- An ultrapower of the model `N` of `M` as in Lemma 7.6, compared with `V`. The level `L_γ(P(ℝ))` of `V` is in the
well-founded part of the ultrapower. -/
structure UltComp (M : HomModel V) (γ : V) where
  /-- The ultrafilter on the tower. -/
  G : TowerUF M.N
  /-- The equality of reals. -/
  R : G.Ult → V → Prop
  /-- The equality of sets of reals. -/
  S : G.Ult → V → Prop
  mem_Rl : ∀ {d x}, R d x → d ∈ Rl G.Ult ∧ x ∈ Rl V
  exists_real : ∀ {d}, d ∈ Rl G.Ult → ∃ x, R d x
  exists_of_real : ∀ {x}, x ∈ Rl V → ∃ d, R d x
  subset : ∀ {D A}, S D A → D ⊆ Rl G.Ult ∧ A ⊆ Rl V
  mem_iff : ∀ {D A d x}, S D A → R d x → (d ∈ D ↔ x ∈ A)
  rd : ∀ {D A d x}, S D A → R d x → S (rd D d) (rd A x)
  star : ∀ {Y T A}, M.Star Y T A → S (G.j (proj T Y)) A
  hom : ∀ {B}, B ⊆ Rl V → ∃ D, D ∈ G.j (HomLt M.l omega) ∧ S D B
  initial : ∀ {D A D'}, S D A → D' ∈ G.j (HomLt M.l omega) → WLe D' D → ∃ A', S D' A'
  wLe_iff : ∀ {D₁ D₂ A₁ A₂}, S D₁ A₁ → S D₂ A₂ → (WLe D₁ D₂ ↔ WLe A₁ A₂)
  hcSatR_iff : ∀ {n} (φ : (LP 2).BoundedFormula Empty n) {D₁ D₂ A₁ A₂} {d : Fin n → G.Ult} {x : Fin n → V},
    S D₁ A₁ → S D₂ A₂ → (∀ i, R (d i) (x i)) → (HCSatR ![D₁, D₂] φ d ↔ HCSatR ![A₁, A₂] φ x)
  level : ∀ (φ : L.BoundedFormula Empty 2) {Q D A}, (∀ D, D ∈ Q ↔ ∃ B, S D B) → S D A →
    RIn (Lv (power (Rl V)) γ) φ ![A, power (Rl V)] → ∃ ζ, IsOrd ζ ∧ RIn (Lv Q ζ) φ ![D, Q]
  eq_or_wlow : (∀ D, D ∈ G.j (HomLt M.l omega) ↔ ∃ B, S D B) ∨
    ∃ C, C ∈ G.j (HomLt M.l omega) ∧ ∀ D, D ∈ wlow C ↔ ∃ B, S D B

/-- **The ultrapower of Lemma 7.6 and `V`.** The model `N[H]` of the symmetric collapse is a submodel of a model with
the ultrapower and a submodel of a model with `V`. By `HomModel.homstar_eq` the elements of `Hom*` are the sets of reals of
`V`. -/
theorem HomModel.exists_ultComp (M : HomModel V) (hL : ∀ x : V, InL (power (Rl V)) x) {γ : V} (hγ : IsOrd γ) :
    Nonempty (UltComp M γ) := by
  sorry

namespace UltComp

variable {M : HomModel V} {γ : V} (U : UltComp M γ) {D D' : U.G.Ult} {A A' : V}

include U

theorem eq_right (h : U.S D A) (h' : U.S D A') : A = A' := SetModel.ext fun x => by
  constructor <;> intro hx
  · obtain ⟨d, hd⟩ := U.exists_of_real ((U.subset h).2 x hx)
    exact (U.mem_iff h' hd).1 ((U.mem_iff h hd).2 hx)
  · obtain ⟨d, hd⟩ := U.exists_of_real ((U.subset h').2 x hx)
    exact (U.mem_iff h hd).1 ((U.mem_iff h' hd).2 hx)

theorem eq_left (h : U.S D A) (h' : U.S D' A) : D = D' := SetModel.ext fun x => by
  constructor <;> intro hx
  · obtain ⟨d, hd⟩ := U.exists_real ((U.subset h).1 x hx)
    exact (U.mem_iff h' hd).2 ((U.mem_iff h hd).1 hx)
  · obtain ⟨d, hd⟩ := U.exists_real ((U.subset h').1 x hx)
    exact (U.mem_iff h hd).2 ((U.mem_iff h' hd).1 hx)

/-- The sets of reals of `V` belong to `j(Hom_{<l})`. -/
theorem mem_of_S (h : U.S D A) : D ∈ U.G.j (HomLt M.l omega) := by
  obtain ⟨D', h1, h2⟩ := U.hom (U.subset h).2
  rwa [U.eq_left h h2]

theorem mem_wlow_iff {C : U.G.Ult} {C' : V} (h : U.S D A) (h' : U.S C C') : D ∈ wlow C ↔ A ∈ wlow C' := by
  rw [mem_wlow, mem_wlow, U.wLe_iff h h', U.wLe_iff h' h, and_iff_right (U.subset h).1, and_iff_right (U.subset h).2]

end UltComp

end DerivedModel
