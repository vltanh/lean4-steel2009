module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section2.Closure
public import DerivedModel.Section3.Defs
public import DerivedModel.Section5.Defs
public import DerivedModel.Section6.AbsolutenessFails
public import DerivedModel.Section6.BaireOrder
public import DerivedModel.Section6.Correctness
public import DerivedModel.Section6.DefinableReals
public import DerivedModel.Section6.InnerOrder
public import DerivedModel.Section6.OrderAbsoluteness
public import DerivedModel.Section6.Sharp
public import DerivedModel.Section6.TowerHom
public import DerivedModel.Section7.Defs

/-!
# Absoluteness of `(Σ²₁)^{Hom_{<λ}}` statements

Section 6 of J. R. Steel, *The derived model theorem*.

The definitions of `SigHom` and `RealsSigHom` are in the module `Defs` of this section. By Remark
6.2 the minimal mouse `M_ω` with infinitely many Woodin cardinals has the property `RealsSigHom`.
Remarks 6.3 and 6.4 are proved for every model with it. The part of Remark 6.2 on generic extensions
is proved for all models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l A : V}

/-- **Theorem 6.1** (`thm:6.1`) (Woodin). Let `l` be a limit of Woodin cardinals, `A ∈ Hom_{<l}`,
and `G` a `<l`-generic filter. For every sentence `φ` with two additional predicate symbols, there
is a `B ∈ Hom_{<l}` with `(HC, ∈, A, B) ⊨ φ` in `V` if and only if there is one for `A^{V[G]}` in
`V[G]`. -/
theorem theorem6_1 (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {A' : G.Ext} (hA' : Continues l G A A')
    (φ : (LP 2).BoundedFormula Empty 0) :
    (∃ B, B ∈ HomLt l omega ∧ HCSat ![A, B] φ ![]) ↔
      ∃ B, B ∈ HomLt (G.chkEmb l) omega ∧ HCSat ![A', B] φ ![] :=
  sigHom_iff_ext hl hA hℙ G hA' φ

/-- **Remark 6.2** (`rem:6.2`). Let `l` be a limit of Woodin cardinals and let `κ < l` have at least
two elements. In every generic extension by `Col(ω, κ)` the statement "every real is
`(Σ²₁)^{Hom_{<l}}` in a countable ordinal" fails. For countable `κ` this is the extension by a Cohen
real. The remark takes from `M_ω` that the statement holds there. So for a model with
`RealsSigHom l` the statements of the form that the paper describes, `∀ x ∈ ℝ, ψ(x)` where `ψ` "is"
`(Σ²₁)^{Hom_{<l}}`, are not absolute for `<l`-generic extensions. The quotation marks are the
paper's: in `RealsSigHom` the words "the unique real" add a universal clause to `ψ`. The second
statement of the remark, on iteration strategies for the mice that contain a given real, is not
formalized. -/
theorem remark6_2 (hl : IsLimWoodin l) {κ : V} (hκ : κ ∈ l)
    (h1 : ∃ a b, a ∈ κ ∧ b ∈ κ ∧ a ≠ b) (G : Generic (colOm κ)) :
    ¬ RealsSigHom (G.chkEmb l) :=
  not_realsSigHom_of_isHomogP (isHomogP_colOm κ) G l (exists_new_real_colOm h1 G)

/-- The general form of Remark 6.2: in every extension by a weakly homogeneous poset that has a new
real, the statement "every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal" fails, for every set
`l` of `V`. (`rem:6.2-homogeneous`) -/
theorem remark6_2_homogeneous {ℙ : ForcingNotion V} (hℙ : IsWkHomog ℙ) (G : Generic ℙ) (l : V)
    (hnew : ∃ x, x ∈ Rl G.Ext ∧ ∀ y, x ≠ G.chkEmb y) : ¬ RealsSigHom (G.chkEmb l) :=
  not_realsSigHom_of_isHomogP hℙ.isHomogP G l hnew

/-- **Remark 6.3** (`rem:6.3`). In a model as in Remark 6.2, let `J` be generic for `ℚ_{<δ}`,
`δ < l` a Woodin cardinal, with the generic embedding `j : V → N`. Then `Hom_{<l}` of `V[J]` is not
`j(Hom_{<l})`. -/
theorem remark6_3 (hl : IsLimWoodin l) (h : RealsSigHom l) {δ : V} (hδ : IsWoodin δ) (hδl : δ ∈ l)
    {hlim : IsLim δ} (J : Generic (towerQ δ hlim))
    {π : (J.uf (.countable hlim)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hlim) π) :
    HomLt (J.chkEmb l) omega ≠ towJ J π (HomLt l omega) :=
  homLt_ne_towJ hl h hδ hδl hπ

/-- **Remark 6.4** (`rem:6.4`). In a model as in Remark 6.2 there is a wellorder of the reals that
is `(Σ²₁)^{Hom_{<l}}`. It does not belong to `Hom_{<l}`, since it does not have the property of
Baire. -/
theorem remark6_4 (hl : IsLimWoodin l) (h : RealsSigHom l) :
    ∃ φ : (LP 1).BoundedFormula Empty 2,
      let R : HC V → HC V → Prop := fun x y => x.1 ∈ Rl V ∧ y.1 ∈ Rl V ∧ SigHom l φ ![x, y]
      (∀ x y, x.1 ∈ Rl V → y.1 ∈ Rl V → R x y ∨ x = y ∨ R y x) ∧ (∀ x, ¬ R x x) ∧
        (∀ x y z, R x y → R y z → R x z) ∧
        (∀ S : V, S ⊆ Rl V → (∃ x, x ∈ S) → ∃ m : HC V, m.1 ∈ S ∧ ∀ y : HC V, y.1 ∈ S → ¬ R y m) ∧
        ∀ B : V, B ∈ HomLt l omega →
          ¬ ∀ x y : HC V, x.1 ∈ Rl V → y.1 ∈ Rl V → (jn x.1 y.1 ∈ B ↔ R x y) := by
  obtain ⟨φ, hφ⟩ := exists_sigHom_of_UR UR.realLtBy.{u}
  have key : ∀ x y : HC V, (x.1 ∈ Rl V ∧ y.1 ∈ Rl V ∧ SigHom l φ ![x, y]) ↔
      x.1 ∈ Rl V ∧ y.1 ∈ Rl V ∧ RealLt (HomLt l omega) x.1 y.1 := fun x y =>
    and_congr_right fun hx => and_congr_right fun hy => hφ l ![x, y] fun i => by
      fin_cases i <;> assumption
  refine ⟨φ, ?_⟩
  simp only [key]
  refine ⟨fun x y hx hy => ?_, fun x h1 => realLt_irrefl h1.2.2, fun x y z h1 h2 =>
    ⟨h1.1, h2.2.1, realLt_trans hl h h1.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2⟩, fun S hS h0 => ?_,
    fun B hB h1 => ?_⟩
  · exact (realLt_total hl h hx hy).imp (fun h1 => ⟨hx, hy, h1⟩) (.imp Subtype.ext fun h1 => ⟨hy, hx, h1⟩)
  · obtain ⟨m, hm, h1⟩ := exists_realLt_min hl h hS h0
    exact ⟨⟨m, isHC_real (hS m hm)⟩, hm, fun y hy h2 => h1 y.1 hy h2.2.2⟩
  · have h2 : ∀ x y, x ∈ Rl V → y ∈ Rl V → (jn x y ∈ B ↔ RealLt (HomLt l omega) x y) := fun x y hx hy =>
      (h1 ⟨x, isHC_real hx⟩ ⟨y, isHC_real hy⟩ hx hy).trans ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩
    refine not_mem_homLt_of_min hl (fun S hS h0 => ?_) (fun x y hx hy => ?_) hB
    · obtain ⟨m, hm, h3⟩ := exists_realLt_min hl h hS h0
      exact ⟨m, hm, fun y hy h4 => h3 y hy ((h2 y m (hS y hy) (hS m hm)).1 h4)⟩
    · rw [h2 x y hx hy, h2 y x hy hx]
      exact realLt_total hl h hx hy

/-- The consequence of Remark 6.4 for Theorem 5.2: the stationary tower correctness is necessary
there. In a model as in Remark 6.2 there is a formula that satisfies the hypothesis of generic
absoluteness at every Woodin cardinal `δ < l`, with the parameter `l`, and defines a set of reals
that is not `δ`-universally Baire. (`rem:6.4-necessary`) -/
theorem remark6_4_necessary (hl : IsLimWoodin l) (h : RealsSigHom l) :
    ∃ φ : L.BoundedFormula Empty 2, ∀ δ, δ ∈ l → IsWoodin δ →
      (∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
        ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
          (φ.Realize Empty.elim ![x, G.chkEmb l] ↔
            φ.Realize Empty.elim ![H.chkEmb x, H.chkEmb (G.chkEmb l)])) ∧
      ¬ IsUBk δ omega (sep (Rl V) fun x => φ.Realize Empty.elim ![x, l]) := by
  obtain ⟨φ, hφ⟩ : UP.{u} fun A (c : Fin 2 → A) => RealLt (HomLt (c 1) omega) (evn (c 0)) (odd (c 0)) := by
    prove_up
  refine ⟨φ, fun δ hδl hδ => ⟨fun ℙ hℙ G ℚ hℚ H x hx => ?_, ?_⟩⟩
  · obtain ⟨α, hα, h1⟩ := hℙ
    have hl' := hl.ext ⟨α, hl.isOrd.1 _ hδl _ hα, h1⟩ G
    have h2 := realLt_iff_ext hl' ⟨_, G.chkEmb.mem_iff.2 hδl, hℚ⟩ H (evn_mem hx) (odd_mem hx)
    rw [H.chkEmb.map_evn, H.chkEmb.map_odd] at h2
    have h3 := hφ ⟨G.Ext⟩ ![x, G.chkEmb l]
    have h4 := hφ ⟨H.Ext⟩ ![H.chkEmb x, H.chkEmb (G.chkEmb l)]
    exact h3.symm.trans (h2.trans h4)
  · have h1 := not_isUBk_realLt hl h hδ.1.2.1
    rwa [show (fun z => RealLt (HomLt l omega) (evn z) (odd z)) = fun z : V => φ.Realize Empty.elim ![z, l] from
      funext fun z => propext (hφ ⟨V⟩ ![z, l])] at h1

/-- The model `L(ℝ, Hom_{<l})` has a wellorder of its reals, if every real of `V` is
`(Σ²₁)^{Hom_{<l}}` in a countable ordinal. (`text:no-ad-wellorder`) -/
theorem exists_wellorder_of_realsSigHom (hl : IsLimWoodin l) (h : RealsSigHom l) :
    ∃ R : classSub (InL (opair (Rl V) (HomLt l omega))), IsWellOn R (Rl _) :=
  exists_isWellOn_inner hl h

/-- The remark at the beginning of Section 7: the model `L(ℝ, Hom_{<l})` does not satisfy `AD`, if
every real of `V` is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal. (`text:no-ad`) -/
theorem not_ad_of_realsSigHom (hl : IsLimWoodin l) (h : RealsSigHom l) :
    ¬ AD (classSub (InL (opair (Rl V) (HomLt l omega)))) :=
  let ⟨_, hR⟩ := exists_wellorder_of_realsSigHom hl h
  not_ad_of_isWellOn hR

/-- **Remark 6.6** (`rem:6.6`). If `l` is a limit of Woodin cardinals and there is a measurable
cardinal above `l`, then the first order theory of `L(ℝ)`, with real parameters, is `<l`-generically
absolute. The proof is the one of the paper: the sharp of `ℝ` is in `Hom_{<l}` (`remark6_6_sharp`), and
this implies the absoluteness (`remark6_6_implication`). -/
theorem remark6_6 (hl : IsLimWoodin l) {κ : V} (hκ : l ∈ κ) (hm : IsMeasurable κ)
    {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (x : Fin n → classSub (InL (Rl V)))
    (y : Fin n → classSub (InL (Rl G.Ext))) (hx : ∀ i, (x i : V) ∈ Rl V)
    (hxy : ∀ i, (y i : G.Ext) = G.chkEmb (x i)) :
    φ.Realize Empty.elim x ↔ φ.Realize Empty.elim y :=
  remark6_6_implication hl (remark6_6_sharp hl hκ hm) hℙ G φ x y hx hxy

end DerivedModel
