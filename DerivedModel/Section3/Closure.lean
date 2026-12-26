module

public import DerivedModel.Section3.ClosureHom
public import DerivedModel.Section3.ClosureWoodin
public import DerivedModel.Section3.ClosureRemark
public import DerivedModel.Section3.ClosureTransfer
public import DerivedModel.Section3.ClosureWadge

/-!
# The sets of `Hom_{<λ}` for a limit `λ` of Woodin cardinals

Remark 3.2, Corollary 3.4, Lemma 3.5 and Theorems 3.6 and 3.7 of J. R. Steel, *The derived model
theorem*, with projective determinacy in small generic extensions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ l γ κ Y Z A B : V}

/-- **Remark 3.2** (`rem:3.2`) (Woodin). Let `δ < γ` with `δ` a Woodin cardinal, and let `Y ⊆ meas_γ(Z)`,
`|Y| < δ`. The set of the ill-founded towers in `Y^ω` is `κ`-homogeneous for all `κ < δ`.

Departure from the paper: the paper uses the continuity of the construction of Theorem 3.1. The statement
of the theorem is enough. The measures `s(|s| - 1)` form a weak homogeneity system in the sense of
footnote 2, for which the well-founded towers in `Y^ω` are the towers in `W_μ`, and the set of all
towers is closed (footnote 4), so it is `κ`-homogeneous too. -/
theorem remark3_2 (hδ : IsWoodin δ) (hγ : IsCard γ) (h : δ ∈ γ) (hY : Y ⊆ meas γ Z)
    (hY' : SizeLt Y δ) : ∀ κ, κ ∈ δ →
      IsHomK κ Y (sep (funcs omega Y) fun t => IsTower Z omega t ∧ ¬ CtblComplete t) := fun _ hκ =>
  isHomK_illfounded hδ hγ h hY hY' hκ

/-- **Corollary 3.4** (`cor:3.4`). If `l` is a limit of Woodin cardinals, then `Hom_{<l}` is closed under `∃^ℝ`,
negation and continuous reducibility. -/
theorem corollary3_4 (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) :
    exR A ∈ HomLt l omega ∧ Rl V \ A ∈ HomLt l omega ∧
      ∀ f, IsCts f → pre (Rl V) f A ∈ HomLt l omega :=
  ⟨HomLt.exR hl hA, HomLt.sdiff hl hA, fun _ hf => HomLt.pre hA hf⟩

/-- If there is a limit of Woodin cardinals, then projective determinacy holds. (`text:pd`) -/
theorem pd_of_isLimWoodin (hl : IsLimWoodin l) : PD V :=
  fun _ hA => HomLt.isDet hl (hA.mem_HomLt hl)

/-- If `l` is a limit of Woodin cardinals, then projective determinacy holds in all `<l`-generic
extensions. (`text:pd-extensions`) -/
theorem pd_ext [Countable V] (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l)
    (G : Generic ℙ) : PD G.Ext :=
  pd_of_isLimWoodin (hl.ext hℙ G)

/-- A limit of Woodin cardinals remains one in every `<l`-generic extension. (`text:woodin-limits`) -/
theorem IsLimWoodin.chkEmb [Countable V] (hl : IsLimWoodin l) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) : IsLimWoodin (G.chkEmb l) := hl.ext hℙ G

/-- For every real `x` the set `{x}` is in `Hom_{<l}`. (`text:singletons`) -/
theorem singleton_mem_HomLt (hl : IsLimWoodin l) {x : V} (hx : x ∈ Rl V) :
    upair x x ∈ HomLt l omega := HomLt.singleton hl hx

/-- Every sequence `⟨F_n : n < ω⟩` of sets in `Hom_{<l}` is coded by a single one: `x ∈ F_n` if and only
if `(n, x) ∈ B`, where the constant sequence with value `n` stands for `n`. (`text:sequences`) -/
theorem exists_code_HomLt (hl : IsLimWoodin l) {F : V} (hF : IsFunc F omega (HomLt l omega)) :
    ∃ B, B ∈ HomLt l omega ∧ ∀ n x, n ∈ (omega : V) → x ∈ Rl V →
      (x ∈ app F n ↔ jn (lam omega fun _ => n) x ∈ B) :=
  HomLt.exists_code hl hF

/-- **Lemma 3.5** (`lem:3.5`). If `(T, U)` and `(R, S)` are pairs of `κ`-absolute complements and `p[T] = p[R]` in
`V`, then `p[T] = p[R]` in every `<κ`-generic extension. -/
theorem lemma3_5 {X Z₁ Z₂ Z₃ Z₄ T U R S : V} (h : AbsCompl κ X Z₁ Z₂ T U)
    (h' : AbsCompl κ X Z₃ Z₄ R S) (hp : projM T X Z₁ = projM R X Z₃) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P κ) (G : Generic ℙ) :
    projM (G.chkEmb T) (G.chkEmb X) (G.chkEmb Z₁) =
      projM (G.chkEmb R) (G.chkEmb X) (G.chkEmb Z₃) :=
  projM_eq_ext h h' hp hℙ G

/-- The trees `T_{φ,κ}` in the proof of Theorem 3.6: for a formula `φ` over the reals and `κ < l` there
is a `κ`-homogeneous tree that projects to `{y : φ(y, A^{V[G]})}` in every `<κ`-generic extension `V[G]`.
(`text:3.6-trees`)

Departure from the paper: the paper attaches a homogeneous tree to every formula in the induction, and
starts with the `Σ¹₁` formulas, for which it takes the given trees for `A`. These trees only settle the
formula `y ∈ A`. Here the induction runs over the real formulas from the atomic ones (`isExtn_real`):
the set that `φ` defines from `A` belongs to `Hom_{<l}` and extends to the set that `φ` defines from
`A^{V[G]}`. The homogeneous tree is chosen at the end, which Lemma 3.5 allows. -/
theorem theorem3_6_trees [Countable V] (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (φ : RF 1)
    (hκ : κ ∈ l) : ∃ Z T, IsHomTree κ omega Z T ∧ ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ →
      ∀ (G : Generic ℙ) (B : G.Ext), Continues l G A B →
        projM (G.chkEmb T) omega (G.chkEmb Z) = sep (Rl G.Ext) fun y => φ.Real B ![y] :=
  exists_homTree_real hl hA φ hκ

/-- **Theorem 3.6** (`thm:3.6`) (Woodin). Let `l` be a limit of Woodin cardinals, `A ∈ Hom_{<l}`, and `G` a
`<l`-generic filter. Then `(HC^V, ∈, A) ≡ (HC^{V[G]}, ∈, A^{V[G]})`. -/
theorem theorem3_6 [Countable V] (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega)
    {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {B : G.Ext}
    (hB : Continues l G A B) (φ : (LP 1).BoundedFormula Empty 0) :
    HCSat ![A] φ ![] ↔ HCSat ![B] φ ![] :=
  hcSatR_zero.symm.trans ((hcSatR_iff_ext hl hℙ (A := ![A]) (B := ![B])
    (fun i => by
      have h : i = 0 := Subsingleton.elim _ _
      subst h; exact .of_continues hl hℙ hA hB) φ (x := ![]) fun i => i.elim0).trans hcSatR_zero)

/-- The stronger form of Theorem 3.6 that the paper derives from it: finitely many sets of `Hom_{<l}`
and real parameters are allowed. (`text:3.6-parameters`) -/
theorem theorem3_6_params [Countable V] (hl : IsLimWoodin l) {k n : ℕ} {A : Fin k → V}
    (hA : ∀ i, A i ∈ HomLt l omega) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ)
    {B : Fin k → G.Ext} (hB : ∀ i, Continues l G (A i) (B i))
    (φ : (LP k).BoundedFormula Empty n) (x : Fin n → V) (hx : ∀ i, x i ∈ Rl V) :
    HCSatR A φ x ↔ HCSatR B φ fun i => G.chkEmb (x i) :=
  hcSatR_iff_ext hl hℙ (fun i => .of_continues hl hℙ (hA i) (hB i)) φ hx

/-- **Theorem 3.7** (`thm:3.7`) (Woodin, Steel). If `l` is a limit of Woodin cardinals, then
`Hom_κ = Hom_{<l}` for some `κ < l`.

Departure from the paper: the paper uses the determinacy of all sets projective in the first set `A_0` of
a descending sequence. The set `A_0` is `κ_0`-homogeneous for some `κ_0 < l`, which gives as many levels
of the projective hierarchy over `A_0` as there are Woodin cardinals below `κ_0`, and these may be
finitely many. Here `κ_0` is chosen large enough for the games of the argument
(`IsLimWoodin.exists_wadge`). -/
theorem theorem3_7 (hl : IsLimWoodin l) : ∃ κ, κ ∈ l ∧ Hom κ omega = HomLt l omega :=
  exists_hom_eq_homLt hl

end DerivedModel
