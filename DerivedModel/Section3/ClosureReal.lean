module

public import DerivedModel.Section3.ClosureExt

/-!
# The trees `T_{φ,κ}`

The induction in the proof of Theorem 3.6 of J. R. Steel, *The derived model theorem*. Let `λ` be a
limit of Woodin cardinals and `A ∈ Hom_{<λ}`.

* `exists_homTree_compl_exT`: the step from the tree of `ψ` at `δ⁺` to the tree `ms(μ, θ)` of
  `¬∃w ψ` at `κ < δ`, for a Woodin cardinal `δ`, by Theorems 2.20 and 3.1.
* `HasTrees l A D E`: for every `κ < λ` there is a `κ`-homogeneous tree that projects to `D` in `V`
  and to the set `E G A^{V[G]}` in every `<κ`-generic extension `V[G]`. `HasTrees.compl_exRl`,
  `HasTrees.compl`, `HasTrees.inter`, `HasTrees.allRl`, `HasTrees.cps`: the operations of formulas.
  `HasTrees.of_isExtn`, `HasTrees.isExtn`: the relation to `IsExtn`.
* `hasTrees_real`, `hasTrees_real₁`: the trees for the real formulas, and for those with one free
  variable. `isExtn_real`, `isExtn_real₁`: the operation `A ↦ A^{V[G]}` commutes with real formulas.
* `exists_real_of_trees`, `real_iff_of_trees`, `IsExtn.real_iff`: by the absoluteness of
  well-foundedness and the criterion of Tarski and Vaught, real formulas are elementary for `(V, A)`
  and `(V[G], A^{V[G]})`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l κ δ δ' A D D₁ D₂ Z T U μ : V}

/-! ### Homogeneous trees for the sets defined from `A^{V[G]}` -/

/-- **The step `φ = ¬∃w ψ` in the proof of Theorem 3.6.** Let `T` be the tree of `ψ` at `δ⁺`, for a
Woodin cardinal `δ > κ`. The tree `S = exT Z T`, which projects to `∃^ℝ p[T]`, is `δ⁺`-weakly
homogeneous. Let `μ` be a `δ⁺`-complete weak homogeneity system with `W_μ = p[S]`, and let `θ` be
sufficiently large. The tree `ms(μ, θ)` is `κ`-homogeneous by Theorem 3.1. By Theorem 2.20 it
projects to the complement of `p[S]` in every `<κ`-generic extension.

The tree `S` has the condition of Proposition 2.13, and `μ` is a system for the set `p[S]`. So
Theorem 2.20 is applied to a tree `S₁` that is weakly homogeneous via `μ` (Proposition 2.12). The
trees `S` and `S₁` have absolute complements and the same projection in `V`, hence the same
projection in the extension (Lemma 3.5). -/
theorem exists_homTree_compl_exT (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hκ : κ ∈ δ)
    (h : IsHomogFor δ' omega Z T μ) : ∃ Z' T', IsHomTree κ omega Z' T' ∧
      projM T' omega Z' = Rl V \ exRl (projM T omega Z) ∧
        ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ → ∀ G : Generic ℙ,
          projM (G.chkEmb T') omega (G.chkEmb Z') =
            Rl G.Ext \ exRl (projM (G.chkEmb T) omega (G.chkEmb Z)) := by
  have hκδ : κ ⊆ δ' := hδ'.1.1.1 _ (hδ'.subset _ hκ)
  have hS := isWHTree_exT hδ'.1.1 h
  obtain ⟨Z₁, μ₁, hμ₁, hW⟩ := hS.isWHomK
  have hω : SizeLt omega δ := ⟨omega, hδ.1.2.1, .refl _⟩
  have hωδ : omega ∈ δ' := hδ'.subset _ hδ.1.2.1
  -- a tree `S₁` that is weakly homogeneous via `μ₁`
  obtain ⟨κ', hκ', hsub⟩ := exists_isPlusOf_subset hδ'.1 ⟨omega, hωδ, .refl _⟩
  obtain ⟨S₁, -, h1⟩ := proposition2_12 hκ' (hμ₁.mono hsub)
  have hS₁ := h1 δ' hμ₁
  -- the ordinal `θ` is large enough for Theorem 2.20 and for Theorem 3.1
  obtain ⟨θ₀, hθ₀, h2⟩ := theorem3_1 hδ hδ' hω hμ₁
  obtain ⟨θ, hθ, h01, -, hθS⟩ := MS.exists_ord_not_leC (hθ₀.union hδ'.1.1) S₁
  have hν := h2 θ hθ (fun x hx => h01 x (mem_union.2 (.inl hx))) κ hκ
  have hU₁ := theorem2_20 hδ'.1 hS₁ hθ hθS fun x hx => h01 x (mem_union.2 (.inr hx))
  have hp : projM S₁ omega Z₁ = projM (exT Z T) omega (prod omega Z) := by rw [hS₁.proj_eq, hW]
  have h1δ : SizeLt (upair (∅ : V) ∅) δ' := ⟨omega, hωδ, leC_of_subset fun z hz => by
    obtain rfl : z = ∅ := by simpa using hz
    exact empty_mem_omega⟩
  refine ⟨_, _, hν, by rw [hU₁.symm.ground h1δ, hp, projM_exT]; rfl, fun ℙ hℙ G => ?_⟩
  obtain ⟨Z₂, U, hU⟩ := hS.isAbsCompl hδ'.1
  have h3 := (hU₁.mono hκδ).symm.generic ℙ hℙ G
  have h4 := projM_eq_ext (hU₁.mono hκδ) (hU.mono hκδ) hp hℙ G
  rw [G.chkEmb.map_omega] at h3 h4
  rw [h3, h4, map_exT, G.chkEmb.map_prod, G.chkEmb.map_omega, projM_exT]; rfl

/-- **The induction hypothesis in the proof of Theorem 3.6**, for the set `D` that a formula defines
from `A` in `V` and the sets `E G A^{V[G]}` that it defines from `A^{V[G]}` in `V[G]`: for every
`κ < l` there is a `κ`-homogeneous tree that projects to `D` in `V` and to `E G A^{V[G]}` in every
`<κ`-generic extension `V[G]`. -/
def HasTrees (l A D : V) (E : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ), G.Ext → G.Ext) : Prop :=
  ∀ κ, κ ∈ l → ∃ Z T, IsHomTree κ omega Z T ∧ projM T omega Z = D ∧
    ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ → ∀ (G : Generic ℙ) (B : G.Ext), IsExtn l G A B →
      projM (G.chkEmb T) omega (G.chkEmb Z) = E G B

namespace HasTrees

variable {E E₁ E₂ : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ), G.Ext → G.Ext}

theorem congr (h : HasTrees l A D₁ E₁) (hD : D₁ = D₂)
    (hE : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ) (B : G.Ext), E₁ G B = E₂ G B) :
    HasTrees l A D₂ E₂ := fun κ hκ =>
  let ⟨Z, T, h1, h2, h3⟩ := h κ hκ
  ⟨Z, T, h1, h2.trans hD, fun ℙ hℙ G B hB => (h3 ℙ hℙ G B hB).trans (hE G B)⟩

theorem subset (h : HasTrees l A D E) (hl : IsLimWoodin l) : D ⊆ Rl V := by
  obtain ⟨Z, T, -, rfl, -⟩ := h _ hl.omega_mem
  exact projM_subset

theorem mem_homLt (h : HasTrees l A D E) (hl : IsLimWoodin l) : D ∈ HomLt l omega :=
  mem_HomLt.2 ⟨h.subset hl, fun κ hκ => by
    obtain ⟨Z, T, ⟨μ, h1⟩, h2, -⟩ := h κ hκ
    exact ⟨Z, μ, h1.sys, h2.symm.trans h1.proj_eq⟩⟩

/-- The trees show that `D` belongs to `Hom_{<l}` and that `D^{V[G]}` is the set `E G A^{V[G]}`. -/
theorem isExtn (h : HasTrees l A D E) (hl : IsLimWoodin l) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P l) {G : Generic ℙ} {B : G.Ext} (hB : IsExtn l G A B) :
    IsExtn l G D (E G B) := by
  obtain ⟨κ, hκ, α, hα, h1⟩ := exists_sizeLt hl hℙ
  obtain ⟨δ, δ', h2, -, h3, h4⟩ := hl.exists_isPlus hκ
  obtain ⟨Z, T, ⟨μ, h5⟩, h6, h7⟩ := h δ' h4
  have h8 : SizeLt ℙ.P δ' := ⟨α, h3.1.1.1 _ (h3.subset _ h2) _ hα, h1⟩
  exact ⟨h.mem_homLt hl, δ', h4, h8, Z, T, h5.isAbsCompl h3.1, h6.symm, (h7 ℙ h8 G B hB).symm⟩

/-- By Lemma 3.5 every homogeneous tree that projects to `D` in `V` serves, if `E G A^{V[G]}` is
`D^{V[G]}`. -/
theorem of_isExtn (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega)
    (h : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P l → ∀ (G : Generic ℙ) (B : G.Ext), IsExtn l G A B →
      IsExtn l G D (E G B)) : HasTrees l A D E := fun κ hκ => by
  have h1 : D ∈ HomLt l omega := by
    obtain ⟨ℙ, G, -, h1, -⟩ := exists_trivial_generic (V := V)
    have h2 : SizeLt ℙ.P l := ⟨omega, hl.omega_mem, by
      rw [h1]
      exact leC_of_subset fun z hz => by
        obtain rfl : z = ∅ := by simpa using hz
        exact empty_mem_omega⟩
    obtain ⟨B, hB⟩ := exists_isExtn hl h2 G hA
    exact (h ℙ h2 G B hB).1
  obtain ⟨κ', Z, T, μ, h2, h3, h4, h5, h6⟩ := HomLt.exists_tree hl h1 hκ
  refine ⟨Z, T, ⟨μ, h5.mono (h4.1.1 _ h3)⟩, h6.symm, fun ℙ hℙ G B hB => ?_⟩
  obtain ⟨α, hα, h7⟩ := hℙ
  exact ((h ℙ ⟨α, hl.isOrd.1 _ hκ _ hα, h7⟩ G B hB).eq_projM hl h2
    ⟨α, h4.1.1 _ h3 _ hα, h7⟩ (h5.isAbsCompl h4) h6).symm

/-- The formula `¬∃w ψ`: the trees `ms(μ, θ)` of `exists_homTree_compl_exT`. -/
theorem compl_exRl (hl : IsLimWoodin l) (h : HasTrees l A D E) :
    HasTrees l A (Rl V \ exRl D) fun G B => Rl G.Ext \ exRl (E G B) := fun κ hκ => by
  obtain ⟨κ', h1, h2, h3⟩ := hl.2 κ hκ
  obtain ⟨δ, δ', h4, h5, h6, h7⟩ := hl.exists_isPlus h1
  obtain ⟨Z, T, ⟨μ, h8⟩, rfl, h9⟩ := h δ' h7
  obtain ⟨Z', T', ⟨ν, h10⟩, h11, h12⟩ := exists_homTree_compl_exT h5 h6 h4 h8
  refine ⟨Z', T', ⟨ν, h10.mono (h3.isCard.1.1 _ h2)⟩, h11, fun ℙ hℙ G B hB => ?_⟩
  obtain ⟨α, hα, h13⟩ := hℙ
  have h14 := h3.isCard.1.1 _ h2 _ hα
  rw [h12 ℙ ⟨α, h14, h13⟩ G, h9 ℙ ⟨α, h6.1.1.1 _ (h6.subset _ h4) _ h14, h13⟩ G B hB]

/-- A change of the free variable. -/
theorem cps (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (h : HasTrees l A D E) {a : V}
    (ha : IsFunc a omega omega) : HasTrees l A (sep (Rl V) fun x => cps x a ∈ D)
      fun G B => sep (Rl G.Ext) fun x => DerivedModel.cps x (G.chkEmb a) ∈ E G B :=
  of_isExtn hl hA fun _ hℙ _ _ hB => (h.isExtn hl hℙ hB).cps hl hℙ ha

/-- The formula `¬ψ` is `¬∃w ψ` for a variable `w` that does not occur in `ψ`. -/
theorem compl (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (h : HasTrees l A D E) :
    HasTrees l A (Rl V \ D) fun G B => Rl G.Ext \ E G B := by
  have hd : ∀ {W : Type u} [L.Structure W] [IsZF W],
      IsFunc (lam (omega : W) fun k => dbl k) omega omega := fun {W} _ _ =>
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact dbl_mem hk
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {D : W}, D ⊆ Rl W →
      exRl (sep (Rl W) fun x => DerivedModel.cps x (lam omega fun k => dbl k) ∈ D) = D :=
      fun {W} _ _ {D} hD => SetModel.ext fun x => by
    simp only [cps_dbl]
    rw [exRl, mem_sep]
    refine ⟨fun ⟨hx, y, hy, h2⟩ => ?_, fun hx => ⟨hD x hx, x, hD x hx, (mem_sep).2
      ⟨jn_mem (hD x hx) (hD x hx), by rwa [evn_jn (hD x hx) (hD x hx)]⟩⟩⟩
    rw [mem_sep, evn_jn hx hy] at h2
    exact h2.2
  intro κ hκ
  obtain ⟨Z, T, h1, h2, h3⟩ := (h.cps hl hA hd).compl_exRl hl κ hκ
  refine ⟨Z, T, h1, by rw [h2, key (h.subset hl)], fun ℙ hℙ G B hB => ?_⟩
  have h4 : SizeLt ℙ.P l := let ⟨α, hα, h5⟩ := hℙ; ⟨α, hl.isOrd.1 _ hκ _ hα, h5⟩
  have h5 : G.chkEmb (lam omega fun k => dbl k) = lam omega fun k => dbl k := by
    rw [G.chkEmb.map_lam (F' := fun k => dbl k) fun k _ => G.chkEmb.map_dbl k, G.chkEmb.map_omega]
  refine (h3 ℙ hℙ G B hB).trans ?_
  change Rl G.Ext \ exRl (sep (Rl G.Ext) fun x => DerivedModel.cps x (G.chkEmb _) ∈ E G B) = _
  rw [h5, key (h.isExtn hl h4 hB).subset]

/-- Conjunctions. -/
theorem inter (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (h₁ : HasTrees l A D₁ E₁)
    (h₂ : HasTrees l A D₂ E₂) : HasTrees l A (D₁ ∩ D₂) fun G B => E₁ G B ∩ E₂ G B :=
  of_isExtn hl hA fun _ hℙ _ _ hB => (h₁.isExtn hl hℙ hB).inter hl hℙ (h₂.isExtn hl hℙ hB)

/-- The formula `∀w ψ` is `¬∃w ¬ψ`. -/
theorem allRl (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (h : HasTrees l A D E) :
    HasTrees l A (allRl D) fun G B => DerivedModel.allRl (E G B) := by
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
      Rl W \ exRl (Rl W \ A) = DerivedModel.allRl A := fun {W} _ _ {A} =>
    SetModel.ext fun x => by
      rw [mem_sdiff, exRl, DerivedModel.allRl, mem_sep, mem_sep]
      refine and_congr_right fun hx => ⟨fun h1 y hy => ?_, fun h1 h2 => ?_⟩
      · by_contra h2
        exact h1 ⟨hx, y, hy, mem_sdiff.2 ⟨jn_mem hx hy, h2⟩⟩
      · obtain ⟨-, y, hy, h3⟩ := h2
        exact (mem_sdiff.1 h3).2 (h1 y hy)
  have h1 := (h.compl hl hA).compl_exRl hl
  simp only [key] at h1
  exact h1

end HasTrees

/-! ### Real formulas -/

/-- A quantifier over the reals in front of a locally constant condition on the code `w` of the
parameters `evn w` and the bound variable `odd w`. -/
theorem LCP.hasTrees_all (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) {P : V → V → Prop}
    {Q : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ), G.Ext → G.Ext → Prop}
    (hP : LCP fun w => P (evn w) (odd w))
    (hQ : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ), LCP fun w => Q G (evn w) (odd w))
    (h : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ) (z y : V), z ∈ Rl V → y ∈ Rl V →
      (Q G (G.chkEmb z) (G.chkEmb y) ↔ P z y))
    (hP' : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def)
    (hQ' : ∀ {ℙ : ForcingNotion V} (G : Generic ℙ),
      DP fun c : Fin 2 → G.Ext => Q G (c 0) (c 1) := by intros; prove_def) :
    HasTrees l A (sep (Rl V) fun z => ∀ y, y ∈ Rl V → P z y)
      fun G _ => sep (Rl G.Ext) fun z => ∀ y, y ∈ Rl G.Ext → Q G z y := by
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {P : W → W → Prop},
      (DP fun c : Fin 2 → W => P (c 0) (c 1)) →
      allRl (sep (Rl W) fun w => P (evn w) (odd w)) =
        sep (Rl W) fun z => ∀ y, y ∈ Rl W → P z y := fun {W} _ _ {P} hP => SetModel.ext fun x => by
    have hd : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DP fun c => P (f c) (g c) :=
      fun hf hg => DP.comp₂ hP hf hg
    rw [allRl, mem_sep, mem_sep]
    refine and_congr_right fun hx => forall_congr' fun y => imp_congr_right fun hy => ?_
    rw [mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]
  have h1 : HasTrees l A (sep (Rl V) fun w => P (evn w) (odd w))
      fun G _ => sep (Rl G.Ext) fun w => Q G (evn w) (odd w) :=
    .of_isExtn hl hA fun ℙ hℙ G B _ => LCP.isExtn hl hℙ hP (hQ G) (fun z hz => by
      rw [← G.chkEmb.map_evn, ← G.chkEmb.map_odd]; exact h G _ _ (evn_mem hz) (odd_mem hz))
      (DP.comp₂ hP' (by prove_def) (by prove_def)) (DP.comp₂ (hQ' G) (by prove_def) (by prove_def))
  intro κ hκ
  obtain ⟨Z, T, h2, h3, h4⟩ := h1.allRl hl hA κ hκ
  exact ⟨Z, T, h2, h3.trans (key hP'), fun ℙ hℙ G B hB =>
    (h4 ℙ hℙ G B hB).trans (key (hQ' G))⟩

/-- **The trees `T_{φ,κ}`** (`text:3.6-trees`). Let `D` be the set of the codes of the finite
sequences at which the real formula `φ` holds for `A`. For every `κ < l` there is a `κ`-homogeneous
tree that projects to `D` in `V` and to the set defined by `φ` from `A^{V[G]}` in every `<κ`-generic
extension `V[G]`. The induction starts from the atomic formulas. The formula `∀w ψ` is `¬∃w ¬ψ`,
with the trees `ms(μ, θ)` of `exists_homTree_compl_exT`. The departure from the paper is described
at `theorem3_6_trees`. -/
theorem hasTrees_real (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) : ∀ {n : ℕ} (φ : RF n),
    HasTrees l A (rfS φ A) fun _ B => rfS φ B
  | n, .falsum => .of_isExtn hl hA fun ℙ hℙ G B _ => LCP.isExtn hl hℙ (P := fun _ => False)
      (Q := fun _ => False) (.const _) (.const _) (fun _ _ => Iff.rfl) (.const _) (.const _)
  | n, .mem i => .of_isExtn hl hA fun ℙ hℙ G B hB => by
    have h1 := hB.cps hl hℙ (isFunc_vd (V := V) i)
    rw [map_vd] at h1
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
        (sep (Rl W) fun x => cps x (vd n i) ∈ A) = rfS (.mem i) A := fun {W} _ _ {A} =>
      SetModel.ext fun x => by
        rw [mem_rfS, mem_sep]
        exact and_congr_right fun hx => by rw [cps_vd i hx]; rfl
    rwa [key, key] at h1
  | n, .jn i j k => by
    have hN : ∀ {W : Type u} [L.Structure W] [IsZF W], LCN fun w : W => app (odd w) ∅ :=
      LCR.id.odd.app (.const empty_mem_omega)
    have hv : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n),
        LCR fun w : W => vals n (evn w) i := fun i => LCR.id.evn.vals i
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n (evn w) i) (dbl (app (odd w) ∅)) = app (vals n (evn w) j) (app (odd w) ∅) ∧
          app (vals n (evn w) i) (succ (dbl (app (odd w) ∅))) =
            app (vals n (evn w) k) (app (odd w) ∅) :=
      (((hv i).app hN.dbl).eq ((hv j).app hN)).and (((hv i).app hN.dbl.succ).eq ((hv k).app hN))
    have h1 := LCP.hasTrees_all hl hA (P := fun z y =>
        app (vals n z i) (dbl (app y ∅)) = app (vals n z j) (app y ∅) ∧
          app (vals n z i) (succ (dbl (app y ∅))) = app (vals n z k) (app y ∅))
      (Q := fun _ z y => app (vals n z i) (dbl (app y ∅)) = app (vals n z j) (app y ∅) ∧
          app (vals n z i) (succ (dbl (app y ∅))) = app (vals n z k) (app y ∅)) hP (fun _ => hP)
      fun G z y _ _ => by
        simp only [← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_dbl,
          ← G.chkEmb.map_succ, G.chkEmb.eq_iff]
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W}, (sep (Rl W) fun z => ∀ y,
        y ∈ Rl W → app (vals n z i) (dbl (app y ∅)) = app (vals n z j) (app y ∅) ∧
          app (vals n z i) (succ (dbl (app y ∅))) = app (vals n z k) (app y ∅)) =
        rfS (.jn i j k) A := fun {W} _ _ {A} => SetModel.ext fun z => by
      rw [mem_rfS, mem_sep]
      refine and_congr_right fun hz => ⟨fun h => ?_, fun h y hy => ?_⟩
      · have h2 : ∀ m, m ∈ (omega : W) → _ := fun m hm => h _ (cstR_mem hm)
        simp only [app_cstR empty_mem_omega] at h2
        refine ⟨(mem_Rl.1 (evn_mem (vals_mem hz i))).ext (mem_Rl.1 (vals_mem hz j)) fun m hm => ?_,
          (mem_Rl.1 (odd_mem (vals_mem hz i))).ext (mem_Rl.1 (vals_mem hz k)) fun m hm => ?_⟩
        · rw [evn, app_lam hm]; exact (h2 m hm).1
        · rw [odd, app_lam hm]; exact (h2 m hm).2
      · have hm := (mem_Rl.1 hy).app_mem empty_mem_omega
        obtain ⟨h2, h3⟩ : evn (vals n z i) = vals n z j ∧ odd (vals n z i) = vals n z k := h
        rw [← h2, ← h3, evn, odd, app_lam hm, app_lam hm]
        exact ⟨rfl, rfl⟩
    exact h1.congr (key (A := A)) fun G B => key (A := B)
  | n, .sec i j k => by
    have hN : ∀ {W : Type u} [L.Structure W] [IsZF W], LCN fun w : W => app (odd w) ∅ :=
      LCR.id.odd.app (.const empty_mem_omega)
    have hv : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n),
        LCR fun w : W => vals n (evn w) i := fun i => LCR.id.evn.vals i
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n (evn w) i) (app (odd w) ∅) =
          app (sc (vals n (evn w) j) (app (vals n (evn w) k) ∅)) (app (odd w) ∅) :=
      ((hv i).app hN).eq (((hv j).sc ((hv k).app (.const empty_mem_omega))).app hN)
    have h1 := LCP.hasTrees_all hl hA (P := fun z y =>
        app (vals n z i) (app y ∅) = app (sc (vals n z j) (app (vals n z k) ∅)) (app y ∅))
      (Q := fun _ z y =>
        app (vals n z i) (app y ∅) = app (sc (vals n z j) (app (vals n z k) ∅)) (app y ∅))
      hP (fun _ => hP) fun G z y _ _ => by
        simp only [sc, ← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_row,
          G.chkEmb.eq_iff]
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W}, (sep (Rl W) fun z => ∀ y,
        y ∈ Rl W →
          app (vals n z i) (app y ∅) = app (sc (vals n z j) (app (vals n z k) ∅)) (app y ∅)) =
        rfS (.sec i j k) A := fun {W} _ _ {A} => SetModel.ext fun z => by
      rw [mem_rfS, mem_sep]
      refine and_congr_right fun hz => ⟨fun h => ?_, fun h y hy => ?_⟩
      · have h2 := (mem_Rl.1 (vals_mem hz k)).app_mem empty_mem_omega
        refine (mem_Rl.1 (vals_mem hz i)).ext (mem_Rl.1 (sc_mem (vals_mem hz j) h2)) fun m hm => ?_
        have h3 := h _ (cstR_mem hm)
        rwa [app_cstR empty_mem_omega] at h3
      · have h2 : vals n z i = sc (vals n z j) (app (vals n z k) ∅) := h
        rw [h2]
    exact h1.congr (key (A := A)) fun G B => key (A := B)
  | n, .val i j k => .of_isExtn hl hA fun ℙ hℙ G B _ => by
    have h0 : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n),
        LCN fun w : W => app (vals n w i) ∅ := fun i => (LCR.id.vals i).app (.const empty_mem_omega)
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n w i) (app (vals n w j) ∅) = app (vals n w k) ∅ :=
      ((LCR.id.vals i).app (h0 j)).eq (h0 k)
    exact LCP.isExtn (G := G) hl hℙ
      (P := fun w => app (vals n w i) (app (vals n w j) ∅) = app (vals n w k) ∅)
      (Q := fun w => app (vals n w i) (app (vals n w j) ∅) = app (vals n w k) ∅) hP hP
      (fun z _ => by
        simp only [← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, G.chkEmb.eq_iff])
      (DP.realVals (.val i j k) A) (DP.realVals (.val i j k) B)
  | n, .suc i j => .of_isExtn hl hA fun ℙ hℙ G B _ => by
    have h0 : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n),
        LCN fun w : W => app (vals n w i) ∅ := fun i => (LCR.id.vals i).app (.const empty_mem_omega)
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n w j) ∅ = succ (app (vals n w i) ∅) := (h0 j).eq (h0 i).succ
    exact LCP.isExtn (G := G) hl hℙ (P := fun w => app (vals n w j) ∅ = succ (app (vals n w i) ∅))
      (Q := fun w => app (vals n w j) ∅ = succ (app (vals n w i) ∅)) hP hP (fun z _ => by
      simp only [← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_succ,
        G.chkEmb.eq_iff])
      (DP.realVals (.suc i j) A) (DP.realVals (.suc i j) B)
  | n, .imp φ ψ => by
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
        Rl W \ (rfS φ A ∩ (Rl W \ rfS ψ A)) = rfS (.imp φ ψ) A := fun {W} _ _ {A} =>
      SetModel.ext fun x => by
        rw [mem_sdiff, mem_inter, mem_sdiff, mem_rfS, mem_rfS, mem_rfS]
        change _ ↔ x ∈ Rl W ∧ (φ.Real A (vals n x) → ψ.Real A (vals n x))
        tauto
    exact (((hasTrees_real hl hA φ).inter hl hA ((hasTrees_real hl hA ψ).compl hl hA)).compl
      hl hA).congr key fun G B => key
  | n, .all φ => by
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
        allRl (rfS φ A) = rfS (.all φ) A := fun {W} _ _ {A} => SetModel.ext fun x => by
      rw [mem_rfS, allRl, mem_sep]
      refine and_congr_right fun hx => forall_congr' fun y => imp_congr_right fun hy => ?_
      rw [mem_rfS, and_iff_right (jn_mem hx hy), vals_jn hx hy]
    exact ((hasTrees_real hl hA φ).allRl hl hA).congr key fun G B => key

variable {ℙ : ForcingNotion V} {G : Generic ℙ} {B : G.Ext}

/-- **The operation `A ↦ A^{V[G]}` commutes with real formulas**, by the trees of
`hasTrees_real`. -/
theorem isExtn_real (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (h : IsExtn l G A B) {n : ℕ}
    (φ : RF n) : IsExtn l G (rfS φ A) (rfS φ B) :=
  (hasTrees_real hl h.1 φ).isExtn hl hℙ h

/-! ### Formulas with one free variable -/

theorem DP.real₁ {W : Type u} [L.Structure W] [IsZF W] (φ : RF 1) (A : W) :
    DP fun c : Fin 1 → W => φ.Real A ![c 0] :=
  DP.real φ (t := fun i c => (![c 0] : Fin 1 → W) i) (.const A) fun i => by
    have h : i = 0 := Subsingleton.elim _ _
    subst h; exact .var 0

theorem mem_real₁ {W : Type u} [L.Structure W] [IsZF W] {φ : RF 1} {A y : W} :
    y ∈ sep (Rl W) (fun y => φ.Real A ![y]) ↔ y ∈ Rl W ∧ φ.Real A ![y] := mem_sep (DP.real₁ φ A)

/-- The trees `T_{φ,κ}` for a real formula `φ` with one free variable. -/
theorem hasTrees_real₁ (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (φ : RF 1) :
    HasTrees l A (sep (Rl V) fun y => φ.Real A ![y])
      fun G B => sep (Rl G.Ext) fun y => φ.Real B ![y] := by
  have hid : ∀ {W : Type u} [L.Structure W] [IsZF W], (lam omega fun k => k : W) ∈ Rl W :=
    fun {W} _ _ => mem_Rl.2 isFunc_idω
  have ha : ∀ {W : Type u} [L.Structure W] [IsZF W],
      (jn (cstR ∅) (lam omega fun k => k) : W) ∈ Rl W := jn_mem (cstR_mem empty_mem_omega) hid
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
      (sep (Rl W) fun y => cps y (jn (cstR ∅) (lam omega fun k => k)) ∈ rfS φ A) =
        sep (Rl W) fun y => φ.Real A ![y] := fun {W} _ _ {A} => SetModel.ext fun y => by
    rw [mem_real₁, mem_sep]
    refine and_congr_right fun hy => ?_
    have h1 : cps y (jn (cstR ∅) (lam omega fun k => k)) ∈ Rl W :=
      mem_Rl.2 (isFunc_cps (mem_Rl.1 hy) (mem_Rl.1 ha))
    have h2 : vals 1 (cps y (jn (cstR ∅) (lam omega fun k => k))) = ![y] := by
      funext i
      have h : i = Fin.last 0 := Subsingleton.elim _ _
      subst h
      rw [vals_last]
      refine (mem_Rl.1 (odd_mem h1)).ext (mem_Rl.1 hy) fun k hk => ?_
      have h3 := app_odd (w := jn (cstR ∅) (lam omega fun k => k : W)) hk
      rw [odd_jn (cstR_mem empty_mem_omega) hid, app_lam hk (.var 0)] at h3
      rw [app_odd hk, app_cps (succ_mem_omega (dbl_mem hk)), ← h3]
      rfl
    rw [mem_rfS, h2]
    exact and_iff_right h1
  refine ((hasTrees_real hl hA φ).cps hl hA (mem_Rl.1 (ha (W := V)))).congr key fun G B => ?_
  rw [G.chkEmb.map_jn (cstR_mem empty_mem_omega) hid, G.chkEmb.map_cstR, G.chkEmb.map_empty,
    chkEmb_idω]
  exact key

/-- The set of reals defined by a real formula from `A` extends to the set defined from the
extension of `A`. -/
theorem isExtn_real₁ (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (h : IsExtn l G A B) (φ : RF 1) :
    IsExtn l G (sep (Rl V) fun y => φ.Real A ![y]) (sep (Rl G.Ext) fun y => φ.Real B ![y]) :=
  (hasTrees_real₁ hl h.1 φ).isExtn hl hℙ h

/-- The real formula `φ` at the reals that one real codes. -/
theorem exists_real_vals {n : ℕ} (φ : RF n) : ∃ ψ : RF 1, ∀ (W : ZModel.{u}) (A w : W),
    w ∈ Rl W → (ψ.Real A ![w] ↔ φ.Real A (vals n w)) := by
  have hv : ∀ {n : ℕ} (i : Fin n) {f : ∀ W : ZModel.{u}, W → (Fin 1 → W) → W}, URT f →
      URT fun W E c => vals n (f W E c) i := by
    intro n
    induction n with
    | zero => exact fun i => i.elim0
    | succ n ih =>
      intro i f hf
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hf.odd
      · simpa using ih i hf.evn
  obtain ⟨ψ, h⟩ := UR.comp (P := fun W E c => φ.Real E c) ⟨φ, fun _ _ _ _ => Iff.rfl⟩
    fun i => hv i (.var (0 : Fin 1))
  exact ⟨ψ, fun W A w hw => (h W A ![w] fun i => by
    have h1 : i = 0 := Subsingleton.elim _ _
    subst h1; exact hw).symm⟩

/-! ### Elementarity -/

/-- **The Tarski-Vaught step.** Let `B` be a set of reals of `V[G]`, and suppose that `V` has a tree
that projects to `{y : ψ(y, B)}` in `V[G]`, for every formula `ψ` with one free variable. If a real
`y` of `V[G]` satisfies `φ(c, y)` for reals `c` of `V`, then a real of `V` does. The branches of the
tree of `φ` whose first half is the code of `c` are the branches of a tree of `V`. It has a branch
in `V[G]`, hence in `V` by the absoluteness of well-foundedness. -/
theorem exists_real_of_trees (H : ∀ ψ : RF 1, ∃ Z T : V,
      projM (G.chkEmb T) omega (G.chkEmb Z) = sep (Rl G.Ext) fun y => ψ.Real B ![y]) {n : ℕ}
    (φ : RF (n + 1)) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) {y : G.Ext} (hy : y ∈ Rl G.Ext)
    (hφ : φ.Real B (Fin.snoc (fun i => G.chkEmb (c i)) y)) :
    ∃ y, y ∈ Rl V ∧ φ.Real B (Fin.snoc (fun i => G.chkEmb (c i)) (G.chkEmb y)) := by
  obtain ⟨ψ, hψ⟩ := exists_real_vals.{u} φ
  obtain ⟨Z, T, hT⟩ := H ψ
  have hT : ∀ w, w ∈ projM (G.chkEmb T) omega (G.chkEmb Z) ↔
      w ∈ Rl G.Ext ∧ φ.Real B (vals (n + 1) w) := fun w => by
    rw [hT, mem_real₁]; exact and_congr_right fun hw => hψ ⟨G.Ext⟩ B w hw
  obtain ⟨z, hz, rfl⟩ := exists_vals c hc
  have hzG := G.chkEmb.mem_Rl_iff.2 hz
  have hv : vals n (G.chkEmb z) = fun i => G.chkEmb (vals n z i) :=
    funext fun i => (map_vals G.chkEmb z i).symm
  have hyG := jn_mem hzG hy
  -- the first half of the code is `z`, and the code is on the tree of `φ`
  have h1 : DerivedModel.cps (jn (G.chkEmb z) y) (G.chkEmb (lam omega fun k => dbl k)) ∈
      projM (G.chkEmb (closedTree (repl omega fun m => rst z m))) omega (G.chkEmb omega) := by
    have h1 : z ∈ projM (closedTree (repl omega fun m => rst z m)) omega omega := by
      rw [projM_closedTree, closedRl_rst hz]; simp
    have h2 := mem_projM_map G.chkEmb h1
    rw [G.chkEmb.map_omega] at h2
    rwa [G.chkEmb.map_lam (F' := fun k => dbl k) fun k _ => G.chkEmb.map_dbl k,
      G.chkEmb.map_omega, cps_dbl, evn_jn hzG hy]
  have h2 : DerivedModel.cps (jn (G.chkEmb z) y) (G.chkEmb (lam omega fun k => k)) ∈
      projM (G.chkEmb T) omega (G.chkEmb Z) := by
    rw [chkEmb_idω, cps_idω hyG, hT, vals_jn hzG hy, hv]
    exact ⟨hyG, hφ⟩
  have ha : IsFunc (lam (omega : V) fun k => dbl k) omega omega :=
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact dbl_mem hk
  obtain ⟨Z', T', h3, h4, h5⟩ := exists_comb ha isFunc_idω hyG h1 h2
  -- the tree has a branch in `V[G]`, hence in `V`
  obtain ⟨w, hw⟩ : ∃ w, w ∈ projM T' omega Z' := by
    by_contra h6
    have h7 := projM_disjoint_ext h3 h3 (fun w hw _ => h6 ⟨w, hw⟩) G
    rw [G.chkEmb.map_omega] at h7
    exact h7 _ h5 h5
  obtain ⟨hwR, h6, h7⟩ := h4 w hw
  rw [cps_dbl, projM_closedTree, closedRl_rst hz, mem_upair, or_self] at h6
  rw [cps_idω hwR] at h7
  have h8 := mem_projM_map G.chkEmb h7
  rw [G.chkEmb.map_omega, hT, vals, ← G.chkEmb.map_evn, ← G.chkEmb.map_odd, h6, hv] at h8
  exact ⟨_, odd_mem hwR, h8.2⟩

/-- **The criterion of Tarski and Vaught.** Let `B` be a set of reals of `V[G]` with `B ∩ V = A`,
and suppose that `V` has a tree that projects to `{y : ψ(y, B)}` in `V[G]`, for every formula `ψ`
with one free variable. Then real formulas are elementary for `(V, A)` and `(V[G], B)`. -/
theorem real_iff_of_trees (H : ∀ ψ : RF 1, ∃ Z T : V,
      projM (G.chkEmb T) omega (G.chkEmb Z) = sep (Rl G.Ext) fun y => ψ.Real B ![y])
    (hA : ∀ x, x ∈ Rl V → (G.chkEmb x ∈ B ↔ x ∈ A)) : ∀ {n : ℕ} (φ : RF n) {c : Fin n → V},
      (∀ i, c i ∈ Rl V) → (φ.Real B (fun i => G.chkEmb (c i)) ↔ φ.Real A c)
  | _, .falsum, _, _ => Iff.rfl
  | _, .mem i, _, hc => hA _ (hc i)
  | _, .jn i j k, c, _ => by
    change evn (G.chkEmb (c i)) = G.chkEmb (c j) ∧ odd (G.chkEmb (c i)) = G.chkEmb (c k) ↔
      evn (c i) = c j ∧ odd (c i) = c k
    rw [← G.chkEmb.map_evn, ← G.chkEmb.map_odd, G.chkEmb.eq_iff, G.chkEmb.eq_iff]
  | _, .sec i j k, c, _ => by
    change G.chkEmb (c i) = sc (G.chkEmb (c j)) (app (G.chkEmb (c k)) ∅) ↔
      c i = sc (c j) (app (c k) ∅)
    rw [sc, sc, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_row, G.chkEmb.eq_iff]
  | _, .val i j k, c, _ => by
    change app (G.chkEmb (c i)) (app (G.chkEmb (c j)) ∅) = app (G.chkEmb (c k)) ∅ ↔
      app (c i) (app (c j) ∅) = app (c k) ∅
    simp only [← G.chkEmb.map_empty, ← G.chkEmb.map_app, G.chkEmb.eq_iff]
  | _, .suc i j, c, _ => by
    change app (G.chkEmb (c j)) ∅ = succ (app (G.chkEmb (c i)) ∅) ↔
      app (c j) ∅ = succ (app (c i) ∅)
    simp only [← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_succ, G.chkEmb.eq_iff]
  | _, .imp φ ψ, _, hc =>
    imp_congr (real_iff_of_trees H hA φ hc) (real_iff_of_trees H hA ψ hc)
  | n, .all φ, c, hc => by
    have key : ∀ y, y ∈ Rl V → (φ.Real B (Fin.snoc (fun i => G.chkEmb (c i)) (G.chkEmb y)) ↔
        φ.Real A (Fin.snoc c y)) := fun y hy => by
      rw [← real_iff_of_trees H hA φ (c := Fin.snoc c y) (Fin.lastCases (by simpa using hy)
        fun i => by simpa using hc i)]
      refine iff_of_eq (congrArg _ (funext (Fin.lastCases ?_ fun i => ?_))) <;> simp
    refine ⟨fun h1 y hy => (key y hy).1 (h1 _ (G.chkEmb.mem_Rl_iff.2 hy)), fun h1 y hy => ?_⟩
    by_contra h2
    obtain ⟨y', hy', h3⟩ := exists_real_of_trees H (φ.imp .falsum) hc hy h2
    exact h3 ((key y' hy').2 (h1 y' hy'))

/-- Real formulas are elementary for `(V, A)` and `(V[G], A^{V[G]})`, by the trees of
`hasTrees_real₁`. -/
theorem IsExtn.real_iff (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (h : IsExtn l G A B) {n : ℕ}
    (φ : RF n) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) :
    φ.Real B (fun i => G.chkEmb (c i)) ↔ φ.Real A c := by
  obtain ⟨κ, hκ, hℙ'⟩ := exists_sizeLt hl hℙ
  refine real_iff_of_trees (fun ψ => ?_) (fun x hx => h.mem_iff hx) φ hc
  obtain ⟨Z, T, -, -, h1⟩ := hasTrees_real₁ hl h.1 ψ κ hκ
  exact ⟨Z, T, h1 ℙ hℙ' G B h⟩

end DerivedModel
