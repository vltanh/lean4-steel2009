module

public import DerivedModel.Section7.SymmetricHull
public import DerivedModel.Section8.Theorem8_1Stage

/-!
# The reflection theorem for models `L(A, ℝ)`

Let `W = L(A, ℝ)` be a model of AD and DC with a good tree for the largest Suslin cardinal. If a real sentence
holds for a Suslin and co-Suslin set `B` and some set of reals, then it holds for `B` and some Suslin and
co-Suslin set (`exists_scs_of_countable` for countable models, `exists_scs` for all models). In comparison with
`SetModel.reflectsGood_SCS` there is a set `B` in place of a real parameter, and no inaccessible cardinals are
needed outside `W`.

* `symCt_of_counterexample`: a counterexample gives `SymCt` in `W` for the reals of `W`.
* `not_symCt_Rl`: `SymCt` does not hold for the reals of `W`. A model with Woodin cardinals below `ω₁` of `W`
  (`SetModel.WoodinModel`) that contains the trees has a symmetric extension whose reals are the reals of `W`, and
  this contradicts `not_symCt_symR`.

The argument is not the one of Steel and Trang, who refer to unpublished notes for the case of a largest Suslin
cardinal. It is that of the reflection theorem of the library, with the comparison of Wilson's thesis, in which types
over a tree take the place of the envelope.

## References

* J. R. Steel, *The derived model theorem*, Sections 6 and 7.
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 1.
* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of California,
  Berkeley, 2012, Theorems 3.6.5 and 3.7.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The class of a counterexample in `L(A, ℝ)` -/

/-- A class that contains all sets is isomorphic to the universe. -/
noncomputable def classTop {W : Type u} [L.Structure W] [IsZF W] {X : W} (h : ∀ w, InL X w) :
    classSub (InL X) ≃[L] W :=
  equivOfMem ⟨fun x => x, fun x => ⟨x, h x⟩, fun _ => rfl, fun _ => rfl⟩ fun _ _ => SetModel.coe_mem_coe

/-- Every Suslin set is the section of the projection of a good tree for the largest Suslin cardinal at a real. -/
theorem exists_parA {W : Type u} [L.Structure W] [IsZF W] {e : Fin 5 → ℕ} {κ T Ξ : W} (hG : IsGT e κ T Ξ)
    (hL : Last κ T) {E : W} (hE : IsSuslin E) : ∃ y, y ∈ Rl W ∧ E = parA κ T y := by
  obtain ⟨i, w, hi, hw, h⟩ := hG.univ E (hL.1 E hE)
  refine ⟨SetModel.mk i w, mk_mem hi hw, SetModel.ext fun z => ?_⟩
  rw [parA, mem_gsc, tg_mk hi hw, odd_mk hi hw]
  exact ⟨fun hz => ⟨hE.subset z hz, (h z (hE.subset z hz)).1 hz⟩, fun ⟨hz, h1⟩ => (h z hz).2 h1⟩

/-- **A counterexample to reflection gives `SymCt`.** -/
theorem symCt_of_counterexample {W : Type u} [L.Structure W] [IsZF W] [Countable W] (hAD : AD W) (hDC : DC W)
    {A : W} (hA : A ⊆ Rl W) (hgen : ∀ x, InL (opair A (Rl W)) x) {e : Fin 5 → ℕ} {κ T x₀ : W}
    (hG : IsGT e κ T (trS T κ)) (hL : Last κ T) (hx₀ : x₀ ∈ Rl W) {ψ : RF 0} {E : W} (hE : E ⊆ Rl W)
    (hψ : ψ.Real (jn2 (parA κ T (evn x₀)) E) ![])
    (hn : ∀ E, SCS E → ¬ ψ.Real (jn2 (parA κ T (evn x₀)) E) ![]) :
    SymCt e ψ κ T (ulO κ) (ulT κ T) x₀ (Rl W) := by
  obtain ⟨p, hp⟩ : ∃ p, p = opair (opair κ T) (opair (opair (ulO κ) (ulT κ T)) x₀) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = opair p (Rl W) := ⟨_, rfl⟩
  have hXR : InL X (Rl W) := hX ▸ inL_right _ _
  have h1 : InL X p := hX ▸ inL_left _ _
  rw [hp] at h1
  have h2 := h1.of_opair.2.of_opair.1.of_opair
  have hall : ∀ w : W, InL X w := by
    obtain ⟨A', hA'⟩ := (InL.emb X).exists_eq_of_last
      ((InL.emb X).map_Rl_eq fun x hx => ⟨⟨x, hXR.mem hx⟩, rfl⟩) (fun β hβ => InL.exists_ord X hβ)
        hAD hDC hG hL (S := ⟨_, h2.2⟩) (κ₁ := ⟨_, h2.1⟩) rfl rfl hA
    have h3 : InL X A := hA' ▸ A'.property
    exact fun w => InL.trans (InL.opair_mem h3 hXR) (hgen w)
  have hc : Ctx e ψ κ T (ulO κ) (ulT κ T) x₀ :=
    ⟨hAD, hDC, ⟨_, hG, fun E hE => hG.capBy_trS hL hAD (hDC _) hE⟩, hL, rfl, rfl, hx₀, ⟨A, hA, hgen⟩,
      ⟨E, hE, hψ⟩, fun x hx r hr _ => hn _ ((hG.scs_gsc hx).of_code hr)⟩
  have hXe : ctxX κ T (ulO κ) (ulT κ T) x₀ (Rl W) = X := by rw [hX, hp]; rfl
  refine ⟨Subset.refl _, fun _ _ hy => hy, ?_⟩
  simp only [hXe]
  refine ⟨fun i => hall _, ?_⟩
  refine (UP.map_iff (UP.ctx e ψ) (classTop hall).toElementaryEmbedding fun i =>
    ⟨![κ, T, ulO κ, ulT κ T, x₀] i, hall _⟩).1 ?_
  exact hc

/-! ### The model with Woodin cardinals -/

/-- Let the reals and the levels below `l` of a model `W` be given by a submodel `A` of an extension of `W`. If the
two halves of a real `x₀` code complementary sections of the projection of a tree in `W`, then `ParHyp` holds in
`A` for the tree. -/
theorem parHyp_of_realLevels {A W U : Type u} [L.Structure A] [L.Structure W] [L.Structure U] [IsZFC A]
    [IsZF W] [IsZF U] [Countable A] [Countable U] {f : EndEmb A U} {i : EndEmb W U} {l₀ : A}
    (hrl : RealLevels f i l₀) {κ T x₀ : W} (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx₀ : x₀ ∈ Rl W)
    (hc : ∀ v, v ∈ Rl W → (v ∈ parA κ T (odd x₀) ↔ v ∉ parA κ T (evn x₀))) {κ₀ T₀ y₀ : A}
    (h1 : f κ₀ = i κ) (h2 : f T₀ = i T) (h5 : f y₀ = i x₀) : ParHyp l₀ κ₀ T₀ y₀ := by
  have hκ₀ : IsOrd κ₀ := f.isOrd_iff.1 (h1 ▸ i.isOrd_iff.2 hκ)
  have hT₀ : IsTreeOn T₀ κ₀ := f.isTreeOn_iff.1 (by rw [h1, h2]; exact i.isTreeOn hT)
  have hy₀ : y₀ ∈ Rl A := f.mem_Rl_iff.1 (h5 ▸ i.mem_Rl_iff.2 hx₀)
  have hcode : ∀ {y : A} {x : W}, y ∈ Rl A → x ∈ Rl W → f y = i x → ∀ z, z ∈ Rl W →
      (i z ∈ proj (f (sctT (tg y) (odd y) T₀ κ₀)) (f κ₀) ↔ z ∈ parA κ T x) := fun {y x} hy hx h z hz => by
    rw [f.mem_proj_sctT (tg_mem hy) (odd_mem hy) (i.mem_Rl_iff.2 hz), f.map_tg, f.map_odd, h, h2, h1,
      ← i.map_tg, ← i.map_odd, ← i.map_jn (odd_mem hx) hz, ← i.map_mk (tg_mem hx) (jn_mem (odd_mem hx) hz),
      i.mem_proj_iff_of_ord hT (.of_ord hκ), parA, mem_gsc, and_iff_right hz]
  have he : f (evn y₀) = i (evn x₀) := by rw [f.map_evn, h5, i.map_evn]
  have ho : f (odd y₀) = i (odd x₀) := by rw [f.map_odd, h5, i.map_odd]
  have hmem : ∀ {y : A} {x : W}, y ∈ Rl A → x ∈ Rl W → f y = i x → ∀ (v : A) (z : W), v ∈ Rl A → z ∈ Rl W →
      i z = f v → (v ∈ parA κ₀ T₀ y ↔ z ∈ parA κ T x) := fun {y x} hy hx h v z hv hz hvz => by
    rw [← hcode hy hx h z hz, hvz, f.mem_proj_iff_of_ord (isTreeOn_sctT (tg_mem hy) (odd_mem hy) hT₀)
      (.of_ord hκ₀), SetModel.mem_proj_sctT (tg_mem hy) (odd_mem hy)]
    rfl
  have hcA : ∀ v, v ∈ Rl A → (v ∈ parA κ₀ T₀ (odd y₀) ↔ v ∉ parA κ₀ T₀ (evn y₀)) := fun v hv => by
    obtain ⟨z, hz, hzv⟩ := hrl.exists_real hv
    rw [hmem (odd_mem hy₀) (odd_mem hx₀) ho v z hv hz hzv, hmem (evn_mem hy₀) (evn_mem hx₀) he v z hv hz hzv]
    exact hc z hz
  refine ⟨hcA, cmBelow_iff.2 fun ℚ hP _ => ?_⟩
  refine (hrl.toCtblLevels.isCompl hκ₀ (isTreeOn_sctT (tg_mem (evn_mem hy₀)) (odd_mem (evn_mem hy₀)) hT₀)
    (isTreeOn_sctT (tg_mem (odd_mem hy₀)) (odd_mem (odd_mem hy₀)) hT₀) (fun v hv hv' => ?_)
    (fun z hz => ?_) hP).generic
  · rw [SetModel.mem_proj_sctT (tg_mem (evn_mem hy₀)) (odd_mem (evn_mem hy₀))] at hv
    rw [SetModel.mem_proj_sctT (tg_mem (odd_mem hy₀)) (odd_mem (odd_mem hy₀))] at hv'
    exact (hcA v (gsc_subset v hv)).1 hv' hv
  · rw [hcode (evn_mem hy₀) (evn_mem hx₀) he z hz, hcode (odd_mem hy₀) (odd_mem hx₀) ho z hz, hc z hz]
    exact em _

/-- **`SymCt` does not hold for the reals of a model of AD and DC**, if the trees are given by a good tree for
which the complement of the projection is not Suslin. -/
theorem not_symCt_Rl {W : Type u} [L.Structure W] [IsZF W] [Countable W] (hAD : AD W) (hDC : DC W)
    {e : Fin 5 → ℕ} {ψ : RF 0} {κ T Ξ κ' S x₀ : W} (hG : IsGT e κ T Ξ) (hns : ¬ IsSuslin (Rl W \ proj T κ))
    (hκ' : IsOrd κ') (hS : IsTreeOn S κ') (hx₀ : x₀ ∈ Rl W)
    (hc : ∀ v, v ∈ Rl W → (v ∈ parA κ T (odd x₀) ↔ v ∉ parA κ T (evn x₀))) :
    ¬ SymCt e ψ κ T κ' S x₀ (Rl W) := fun h => by
  obtain ⟨l, hl⟩ := exists_omega1 (V := W)
  obtain ⟨ν, Y, hν, hY, c1, c2, c3, c4, c5⟩ := exists_code_trees hG.ord hG.tree hκ' hS hx₀
  obtain ⟨M⟩ := hAD.exists_woodinModel hν hY hl
  have := M.zfc
  have hlO : IsOrd l := (hAD.isReg_omega1 hl).1.1
  have : Countable (classSub (InL M.X)) := inferInstanceAs (Countable {x // x ∈ classSub (InL M.X)})
  obtain ⟨i, hi⟩ : ∃ i, i = InL.emb M.X := ⟨_, rfl⟩
  have hi' : ∀ a, i a = (a : M.G.Ext) := fun a => by rw [hi]; rfl
  have htr : ∀ {a : W}, InL Y a → ∃ a₀ : classSub (InL M.X), (a₀ : M.G.Ext) = M.G.chkEmb a := fun {a} ha =>
    ⟨⟨_, InL.trans M.Y_mem ((M.G.chkEmb.inL_iff fun α hα => M.G.exists_eq_chk_of_isOrd hα).2 ha)⟩, rfl⟩
  obtain ⟨κ₀, h1⟩ := htr c1
  obtain ⟨T₀, h2⟩ := htr c2
  obtain ⟨κ₀', h3⟩ := htr c3
  obtain ⟨S₀, h4⟩ := htr c4
  obtain ⟨y₀, h5⟩ := htr c5
  obtain ⟨l₀, h6⟩ := htr (InL.ord Y hlO)
  obtain ⟨s, hs⟩ : ∃ s, s = EndEmb.id (classSub (InL M.X)) := ⟨_, rfl⟩
  have hs' : ∀ a, s a = a := fun a => by rw [hs]; rfl
  have hsF : s.Full := fun x y _ => ⟨y, (hs' y).symm⟩
  have hV : ∀ x, x ∈ Vs (s l₀) → ∃ y, s y = x := fun x _ => ⟨x, hs' x⟩
  rw [← hs' κ₀] at h1
  rw [← hs' T₀] at h2
  rw [← hs' κ₀'] at h3
  rw [← hs' S₀] at h4
  rw [← hs' y₀] at h5
  rw [← hs' l₀] at h6
  obtain ⟨ρ, hρ⟩ := M.exists_hullHyp s hl hDC hsF h6 hV hG hns hκ' hS hx₀ h1 h2 h3 h4 h5
  have hrl := M.realLevels_comp s hl hsF h6 hV
  have hpar := parHyp_of_realLevels hrl hG.ord hG.tree hx₀ hc h1 h2 h5
  have hOf : ∀ α : M.G.Ext, IsOrd α → ∃ β, (InL.emb M.X).comp s β = α := fun α hα => by
    obtain ⟨β, hβ⟩ := InL.exists_ord M.X hα
    exact ⟨β, by rw [EndEmb.comp_apply, hs']; exact hβ⟩
  have hOi : ∀ α : M.G.Ext, IsOrd α → ∃ β, M.G.chkEmb β = α := fun α hα => by
    obtain ⟨β, hβ⟩ := M.G.exists_eq_chk_of_isOrd hα
    exact ⟨β, hβ⟩
  obtain ⟨H, hH⟩ := exists_symCt_of_realLevels hrl hOf hOi h6.symm h h1 h2 h3 h4 h5
  -- the sequence of the Woodin cardinals
  obtain ⟨d, hd⟩ : ∃ d : classSub (InL M.X), i d = M.d := ⟨⟨_, M.d_mem⟩, hi' _⟩
  rw [hs'] at h6
  have hW : ∀ n, n ∈ (omega : classSub (InL M.X)) → app d n ∈ l₀ ∧ IsWoodin (app d n) := fun n hn => by
    obtain ⟨m, hm, hmn⟩ := M.G.chkEmb.exists_omega (i.mem_omega_iff.2 hn)
    obtain ⟨η, hη, h8, h9, h10⟩ := M.woodin m hm
    have h11 : i (app d n) = M.G.chkEmb η := by rw [i.map_app, hd, hmn]; exact h8
    refine ⟨by rw [← i.mem_iff, h11, hi', h6, M.G.chkEmb.mem_iff]; exact hη, ?_⟩
    rw [show app d n = ⟨_, h9⟩ from i.inj (h11.trans (hi' ⟨_, h9⟩).symm)]
    exact h10.isWoodin
  refine not_symCt_symR (δ := d) (fun n hn => (hW n hn).2) (fun n hn => ?_) (fun ξ => ?_) hρ hpar H hH
  · rw [← i.mem_iff, i.map_app, i.map_app, i.map_succ, hd]
    exact M.mono _ (i.mem_omega_iff.2 hn)
  · constructor
    · intro hξ
      have h8 : i ξ ∈ M.G.chkEmb l := by rw [← h6, ← hi', i.mem_iff]; exact hξ
      obtain ⟨β, hβ, h9⟩ := M.G.chkEmb.mem_map.1 h8
      obtain ⟨n, hn, h10⟩ := M.cofinal β hβ
      obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
      rw [← h9, ← hd, ← i.map_app, i.mem_iff] at h10
      exact ⟨n, hn', h10⟩
    · rintro ⟨n, hn, hξ⟩
      have hl₀ : IsOrd l₀ := by rw [← i.isOrd_iff, hi', h6, M.G.chkEmb.isOrd_iff]; exact hlO
      exact hl₀.trans hξ (hW n hn).1

/-! ### The reflection theorem -/

/-- **The reflection theorem with a parameter, for countable models.** Let `W = L(A, ℝ)` be a countable model of AD
and DC with a good tree for the largest Suslin cardinal. If a real sentence holds for a Suslin and co-Suslin set
`B` and some set of reals, then it holds for `B` and some Suslin and co-Suslin set. -/
theorem exists_scs_of_countable {W : Type u} [L.Structure W] [IsZF W] [Countable W] (hAD : AD W) (hDC : DC W)
    {A : W} (hA : A ⊆ Rl W) (hgen : ∀ x, InL (opair A (Rl W)) x)
    (hT : ∃ (e : Fin 5 → ℕ) (κ T : W), IsGT e κ T (trS T κ) ∧ Last κ T) (ψ : RF 0) {B E : W} (hB : SCS B)
    (hE : E ⊆ Rl W) (h : ψ.Real (jn2 B E) ![]) : ∃ E, SCS E ∧ ψ.Real (jn2 B E) ![] := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, κ, T, hG, hL⟩ := hT
  obtain ⟨y, hy, hBy⟩ := exists_parA hG hL hB.1
  obtain ⟨z, hz, hBz⟩ := exists_parA hG hL hB.2
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = jn y z := ⟨_, rfl⟩
  have hx₀R : x₀ ∈ Rl W := hx₀ ▸ jn_mem hy hz
  have h1 : evn x₀ = y := hx₀ ▸ evn_jn hy hz
  have h2 : odd x₀ = z := hx₀ ▸ odd_jn hy hz
  refine not_symCt_Rl (e := e) (ψ := ψ) hAD hDC hG hL.2 (isOrd_ulO κ) (isTreeOn_ulT hG.tree) hx₀R (fun v hv => ?_)
    (symCt_of_counterexample hAD hDC hA hgen hG hL hx₀R hE (by rw [h1, ← hBy]; exact h)
      (by rw [h1, ← hBy]; exact hcon))
  rw [h1, h2, ← hBy, ← hBz, mem_sdiff, and_iff_right hv]

/-- **The reflection theorem with a parameter.** Let `W = L(A, ℝ)` be a model of AD and DC with a good tree for the
largest Suslin cardinal. If a real sentence holds for a Suslin and co-Suslin set `B` and some set of reals, then it
holds for `B` and some Suslin and co-Suslin set. -/
theorem exists_scs {W : Type u} [L.Structure W] [IsZF W] (hAD : AD W) (hDC : DC W) {A : W} (hA : A ⊆ Rl W)
    (hgen : ∀ x, InL (opair A (Rl W)) x)
    (hT : ∃ (e : Fin 5 → ℕ) (κ T : W), IsGT e κ T (trS T κ) ∧ Last κ T) (ψ : RF 0) {B E : W} (hB : SCS B)
    (hE : E ⊆ Rl W) (h : ψ.Real (jn2 B E) ![]) : ∃ E, SCS E ∧ ψ.Real (jn2 B E) ![] := by
  obtain ⟨e, κ, T, hG, hL⟩ := hT
  obtain ⟨M, hM, hs⟩ := exists_countable_sub (s := {A, κ, T, B, E}) (by simp)
  have hAM : A ∈ M := hs (by simp)
  have hκM : κ ∈ M := hs (by simp)
  have hTM : T ∈ M := hs (by simp)
  have hBM : B ∈ M := hs (by simp)
  have hEM : E ∈ M := hs (by simp)
  -- the hypotheses hold in the submodel
  have h1 : AD M ∧ DC M := (UP.map_iff (P := fun B (_ : Fin 0 → B) => AD B ∧ DC B) (by unfold AD DC; prove_up)
    M.subtype ![]).1 ⟨hAD, hDC⟩
  have h2 : (⟨A, hAM⟩ : M) ⊆ Rl M ∧ ∀ x : M, InL (opair ⟨A, hAM⟩ (Rl M)) x :=
    (UP.map_iff (P := fun B (c : Fin 1 → B) => c 0 ⊆ Rl B ∧ ∀ x, InL (opair (c 0) (Rl B)) x)
      (by unfold InL; prove_up) M.subtype ![⟨A, hAM⟩]).1 ⟨hA, hgen⟩
  have h3 : IsGT e (⟨κ, hκM⟩ : M) ⟨T, hTM⟩ (trS ⟨T, hTM⟩ ⟨κ, hκM⟩) ∧ Last (⟨κ, hκM⟩ : M) ⟨T, hTM⟩ :=
    (UP.map_iff (P := fun B (c : Fin 2 → B) => IsGT e (c 0) (c 1) (trS (c 1) (c 0)) ∧ Last (c 0) (c 1))
      (by prove_up) M.subtype ![⟨κ, hκM⟩, ⟨T, hTM⟩]).1 ⟨hG, hL⟩
  have h4 : SCS (⟨B, hBM⟩ : M) ∧ (⟨E, hEM⟩ : M) ⊆ Rl M ∧ ψ.Real (jn2 (⟨B, hBM⟩ : M) ⟨E, hEM⟩) ![] :=
    (UP.map_iff (P := fun B (c : Fin 2 → B) => SCS (c 0) ∧ c 1 ⊆ Rl B ∧ ψ.Real (jn2 (c 0) (c 1)) ![])
      (by prove_up) M.subtype ![⟨B, hBM⟩, ⟨E, hEM⟩]).1 ⟨hB, hE, h⟩
  exact (UP.map_iff (P := fun B (c : Fin 1 → B) => ∃ E, SCS E ∧ ψ.Real (jn2 (c 0) E) ![]) (by prove_up)
    M.subtype ![⟨B, hBM⟩]).2 (exists_scs_of_countable h1.1 h1.2 h2.1 h2.2 ⟨e, _, _, h3⟩ ψ h4.1 h4.2.1 h4.2.2)

end DerivedModel
