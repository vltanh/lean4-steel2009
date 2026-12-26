module

public import DerivedModel.Section2.MeasureLemmas
public import DerivedModel.Section5.Defs

/-!
# The scale of the leftmost branches of a tree

Let `T` be a tree on `ω × l`, `l` an ordinal. For `x ∈ p[T]` let `ℓ_x` be the leftmost branch of
`T_x`: `ℓ_x(n)` is the least `α` such that some `g ∈ [T_x]` has `g ↾ n = ℓ_x ↾ n` and `g(n) = α`.
The proof of Theorem 5.3 of J. R. Steel, *The derived model theorem*, uses the norms `θ_n` on `p[T]`
with `θ_n(x) ≤ θ_n(y)` if and only if `ℓ_x ↾ n ≤_lex ℓ_y ↾ n`.

* `lmb T l x` (from the library) is `ℓ_x`; `app_lmb_eq_lst` is its definition in the paper.
* `LexLe s t`: the lexicographic order of sequences of ordinals of the same length.
* `leftN T l`: the sequence of the norms `θ_n`.
* `isScale_leftmost`: the norms `θ_n` form a scale on `p[T]`. `isScale_of_lexLe`: so do all norms
  with the same prewellorders.
* `Leftmost.map_lmb`, `mem_scaleRel_leftN_emb`: leftmost branches and the relation of the scale are
  absolute between a model and an end extension of it, by the absoluteness of well-foundedness.
* `leftR T`: the relation of the scale, defined from the parameter `T` alone (`up_leftR`), and its
  absoluteness (`mem_leftR_emb`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {T l ψ s t x y m w : V}

/-! ### The norms -/

/-- The lexicographic order `s ≤_lex t` of sequences of ordinals of the same length: they are equal,
or `s` has the smaller value at the first difference. -/
def LexLe (s t : V) : Prop :=
  s = t ∨ ∃ k, k ∈ dom s ∧ rst s k = rst t k ∧ app s k ∈ app t k

@[defn] protected theorem DP.lexLe {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => LexLe (f c) (g c) := by unfold DerivedModel.LexLe; prove_def

@[defnu] protected theorem UP.lexLe {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UP fun A c => LexLe (f A c) (g A c) := by
  unfold DerivedModel.LexLe; prove_up

/-- The value `ℓ_x(n)` is the least `α` such that some branch `g` of `T_x` has `g ↾ n = ℓ_x ↾ n` and
`g(n) = α`. -/
theorem app_lmb_eq_lst (hl : IsOrd l) (hx : x ∈ projM T omega l) (hm : m ∈ (omega : V)) :
    app (lmb T l x) m = lst fun α => ∃ g, IsBranch T l x g ∧ rst g m = rst (lmb T l x) m ∧
      app g m = α := by
  rw [projM_omega] at hx
  have h := isLeftmost_lmb hl hx
  have ho := hl.mem (h.1.1.app_mem hm)
  obtain ⟨h1, ⟨g, hg, h2, h3⟩, h4⟩ := lst_spec (P := fun α => ∃ g, IsBranch T l x g ∧
    rst g m = rst (lmb T l x) m ∧ app g m = α) ho ⟨_, h.1, rfl, rfl⟩
  refine Subset.antisymm ?_ ?_
  · conv_rhs => rw [← h3]
    exact h.2 g hg m hm h2.symm
  · exact (ho.not_mem_iff h1).1 fun h5 => h4 _ h5 ⟨_, h.1, rfl, rfl⟩

/-- The sequence of the norms `θ_n` of the leftmost branches: `θ_n(x)` is the rank of `ℓ_x ↾ n` in
the lexicographic order of the functions from `n` to `l`. -/
noncomputable def leftN (T l : V) : V :=
  lam omega fun m => lam (projM T omega l) fun x =>
    app (wrk (kbR (memR l) l) (funcs m l)) (rst (lmb T l x) m)

@[defn] protected theorem DT.leftN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => leftN (f c) (g c) := by unfold DerivedModel.leftN; prove_def

@[defnu] protected theorem UT.leftN {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => leftN (f A c) (g A c) := by
  unfold DerivedModel.leftN SetModel.projM; prove_up

theorem app_leftN (hm : m ∈ (omega : V)) (hx : x ∈ projM T omega l) :
    app (app (leftN T l) m) x =
      app (wrk (kbR (memR l) l) (funcs m l)) (rst (lmb T l x) m) := by
  rw [leftN, app_lam hm, app_lam hx]

theorem isOrd_leftN (hl : IsOrd l) (hm : m ∈ (omega : V)) (hx : x ∈ projM T omega l) :
    IsOrd (app (app (leftN T l) m) x) := by
  rw [app_leftN hm hx]
  exact (isWellOn_kbR_funcs hl hm).isOrd_wrk (rst_lmb_mem hl hm (projM_omega T l ▸ hx))

/-- The order `θ_n(x) ≤ θ_n(y)` is the lexicographic order of `ℓ_x ↾ n` and `ℓ_y ↾ n`. -/
theorem leftN_subset_iff (hl : IsOrd l) (hm : m ∈ (omega : V)) (hx : x ∈ projM T omega l)
    (hy : y ∈ projM T omega l) : app (app (leftN T l) m) x ⊆ app (app (leftN T l) m) y ↔
      LexLe (rst (lmb T l x) m) (rst (lmb T l y) m) := by
  have hW := isWellOn_kbR_funcs hl hm
  rw [projM_omega] at hx hy
  have hbx := (isLeftmost_lmb hl hx).1.1
  have hby := (isLeftmost_lmb hl hy).1.1
  have h1 := rst_lmb_mem (T := T) hl hm hx
  have h2 := rst_lmb_mem (T := T) hl hm hy
  have hs := mem_omega_subset hm
  have key : LexLe (rst (lmb T l x) m) (rst (lmb T l y) m) ↔
      rst (lmb T l x) m = rst (lmb T l y) m ∨
        opair (rst (lmb T l x) m) (rst (lmb T l y) m) ∈ kbR (memR l) l := by
    rw [rst_kbR_iff hm hbx hby, LexLe, (hbx.rst hs).dom_eq]
    refine or_congr_right (exists_congr fun k => and_congr_right fun hk => ?_)
    have hkm := (isOrd_of_mem_omega hm).1 _ hk
    rw [rst_rst hkm, rst_rst hkm, hbx.app_rst hs hk, hby.app_rst hs hk]
  rw [key, app_leftN hm (projM_omega T l ▸ hx), app_leftN hm (projM_omega T l ▸ hy),
    (hW.isOrd_wrk h1).subset_iff (hW.isOrd_wrk h2), hW.wrk_mem_iff h1 h2, or_comm]
  exact or_congr_left ⟨fun h => hW.wrk_inj h1 h2 h, fun h => by rw [h]⟩

/-! ### The scale -/

/-- Norms `ψ_n` on `p[T]` with `ψ_n(x) ≤ ψ_n(y)` if and only if `ℓ_x ↾ n ≤_lex ℓ_y ↾ n` form a
scale. -/
theorem isScale_of_lexLe (hl : IsOrd l)
    (hf : ∀ m, m ∈ (omega : V) → IsFn (app ψ m) (projM T omega l))
    (ho : ∀ m x, m ∈ (omega : V) → x ∈ projM T omega l → IsOrd (app (app ψ m) x))
    (h : ∀ m x y, m ∈ (omega : V) → x ∈ projM T omega l → y ∈ projM T omega l →
      (app (app ψ m) x ⊆ app (app ψ m) y ↔ LexLe (rst (lmb T l x) m) (rst (lmb T l y) m))) :
    IsScale ψ (projM T omega l) := by
  -- the norm with index `m + 1` has the order of the `m`-th norm of the library
  have key : ∀ {m x y}, m ∈ (omega : V) → x ∈ projM T omega l → y ∈ projM T omega l →
      (app (app ψ (succ m)) x ⊆ app (app ψ (succ m)) y ↔
        app (app (tsc T l) m) x ⊆ app (app (tsc T l) m) y) := fun {m x y} hm hx hy => by
    rw [h _ _ _ (succ_mem_omega hm) hx hy, ← leftN_subset_iff hl (succ_mem_omega hm) hx hy,
      app_leftN (succ_mem_omega hm) hx, app_leftN (succ_mem_omega hm) hy,
      app_tsc hm (projM_omega T l ▸ hx), app_tsc hm (projM_omega T l ▸ hy)]
  have hev : ∀ {s : V}, IsFunc s omega (projM T omega l) →
      (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) →
        ∀ m, m ∈ (omega : V) → EvConst (app (tsc T l) m) s := fun {s} hs hc m hm => by
    obtain ⟨N, hN, h1⟩ := hc _ (succ_mem_omega hm)
    refine ⟨N, hN, fun i hi hNi => Subset.antisymm ?_ ?_⟩
    · exact (key hm (hs.app_mem hi) (hs.app_mem hN)).1 (h1 i hi hNi ▸ Subset.refl _)
    · exact (key hm (hs.app_mem hN) (hs.app_mem hi)).1 (h1 i hi hNi ▸ Subset.refl _)
  have hS := isSemiscale_tsc (T := T) hl
  rw [← projM_omega] at hS
  refine ⟨⟨hS.sub, hf, ho, fun s x hs hx hsx hc => hS.lim s x hs hx hsx (hev hs hc)⟩,
    fun s x hs hx hsx hc m hm => ?_⟩
  have hxp := hS.lim s x hs hx hsx (hev hs hc)
  rcases omega_cases hm with rfl | ⟨k, hk, rfl⟩
  · refine ⟨∅, empty_mem_omega, fun i hi _ => (h _ _ _ hm hxp (hs.app_mem hi)).2 (.inl ?_)⟩
    rw [rst_empty, rst_empty]
  · obtain ⟨N, hN, h1⟩ := tsc_lsc hl hk (projM_omega T l ▸ hs) hx hsx (hev hs hc)
    exact ⟨N, hN, fun i hi hNi => (key hk hxp (hs.app_mem hi)).2 (h1 i hi hNi)⟩

/-- **The scale of the leftmost branches** (`text:leftmost-scale`). For a tree `T` on `ω × l`, `l`
an ordinal, the norms `θ_n` with `θ_n(x) ≤ θ_n(y)` if and only if `ℓ_x ↾ n ≤_lex ℓ_y ↾ n`, where
`ℓ_x` is the leftmost branch of `T_x`, form a scale on `p[T]`. The proof does not use that `T` is
closed under initial segments. -/
theorem isScale_leftmost (hl : IsOrd l) : IsScale (leftN T l) (projM T omega l) ∧
    ∀ m x y, m ∈ (omega : V) → x ∈ projM T omega l → y ∈ projM T omega l →
      (app (app (leftN T l) m) x ⊆ app (app (leftN T l) m) y ↔
        LexLe (rst (lmb T l x) m) (rst (lmb T l y) m)) := by
  have h : ∀ m x y, m ∈ (omega : V) → x ∈ projM T omega l → y ∈ projM T omega l →
      (app (app (leftN T l) m) x ⊆ app (app (leftN T l) m) y ↔
        LexLe (rst (lmb T l x) m) (rst (lmb T l y) m)) :=
    fun m x y hm hx hy => leftN_subset_iff hl hm hx hy
  refine ⟨isScale_of_lexLe hl (fun m hm => ?_) (fun m x hm hx => isOrd_leftN hl hm hx) h, h⟩
  rw [leftN, app_lam hm]; exact isFn_lam _

/-! ### The relation of the scale -/

@[defn] theorem Leftmost.dt_scaleRel {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => scaleRel (f c) (g c) := by unfold DerivedModel.scaleRel; prove_def

@[defnu] theorem Leftmost.ut_scaleRel {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => scaleRel (f A c) (g A c) := by
  unfold DerivedModel.scaleRel; prove_up

theorem Leftmost.mem_scaleRel {A : V} : w ∈ scaleRel ψ A ↔
    w ∈ Rl V ∧ evn (odd w) ∈ A ∧ odd (odd w) ∈ A ∧
      app (app ψ (app (evn w) ∅)) (evn (odd w)) ⊆ app (app ψ (app (evn w) ∅)) (odd (odd w)) := by
  rw [scaleRel, mem_sep]

/-- The relation of the scale of the leftmost branches. -/
theorem mem_scaleRel_leftN (hl : IsOrd l) : w ∈ scaleRel (leftN T l) (projM T omega l) ↔
    w ∈ Rl V ∧ evn (odd w) ∈ projM T omega l ∧ odd (odd w) ∈ projM T omega l ∧
      LexLe (rst (lmb T l (evn (odd w))) (app (evn w) ∅))
        (rst (lmb T l (odd (odd w))) (app (evn w) ∅)) := by
  rw [Leftmost.mem_scaleRel]
  refine and_congr_right fun hw => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  exact leftN_subset_iff hl ((mem_Rl.1 (evn_mem hw)).app_mem empty_mem_omega) h1 h2

/-- The relation of the scale of the leftmost branches of `T`, defined from the parameter `T`: the
rank of the set `T` is an ordinal above the ordinals that occur in `T`. -/
noncomputable def leftR (T : V) : V := scaleRel (leftN T (rk T)) (projM T omega (rk T))

/-- One formula with the parameter `T` defines the relation of the scale in all models. -/
theorem up_leftR : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ leftR (c 1) := by
  unfold leftR SetModel.projM; prove_up

theorem Leftmost.app_mem_rk {a i : V} (h : opair s a ∈ T) (hi : i ∈ dom a) (hf : IsFn a (dom a)) :
    rk (app a i) ∈ rk T := by
  have h1 : ∀ {a b : V}, rk b ∈ rk (opair a b) := fun {a b} =>
    (isOrd_rk _).trans (rk_mem (show b ∈ upair a b by simp))
      (rk_mem (show upair a b ∈ opair a b by simp [opair]))
  exact (isOrd_rk _).trans ((isOrd_rk _).trans h1 (rk_mem (hf.opair_app_mem hi)))
    ((isOrd_rk _).trans h1 (rk_mem h))

/-- A tree on `ω × l` is a tree on `ω × rk T`. -/
theorem Leftmost.isTr_rk (hl : IsOrd l) (hT : IsTr omega l T) : IsTr omega (rk T) T := by
  refine ⟨fun z hz => ?_, hT.2⟩
  obtain ⟨k, hk, s, t, hs, ht, rfl⟩ := hT.1 z hz
  refine ⟨k, hk, s, t, hs, ht.isFn.isFunc fun i hi => ?_, rfl⟩
  have h1 := Leftmost.app_mem_rk hz (ht.dom_eq.symm ▸ hi) (by rw [ht.dom_eq]; exact ht.isFn)
  rwa [rk_ord (hl.mem (ht.app_mem hi))] at h1

/-- The projection of a tree does not depend on the set of which the second components are
sequences. -/
theorem Leftmost.projM_subset_of_isTr {Y Y' : V} (hT : IsTr omega Y' T) :
    projM T omega Y ⊆ projM T omega Y' := fun x hx => by
  obtain ⟨hx, b, hb, h⟩ := mem_projM.1 hx
  refine mem_projM.2 ⟨hx, b, hb.isFn.isFunc fun i hi => ?_, h⟩
  have hi' := succ_mem_omega hi
  obtain ⟨k, -, s, t, -, ht, e⟩ := hT.1 _ (h _ hi')
  obtain ⟨-, rfl⟩ := opair_inj.1 e
  have h1 := hb.rst (mem_omega_subset hi')
  obtain rfl : succ i = k := h1.dom_eq.symm.trans ht.dom_eq
  rw [← hb.app_rst (mem_omega_subset hi') (mem_succ.2 (.inr rfl))]
  exact ht.app_mem (mem_succ.2 (.inr rfl))

theorem Leftmost.projM_rk (hl : IsOrd l) (hT : IsTr omega l T) :
    projM T omega (rk T) = projM T omega l :=
  Subset.antisymm (Leftmost.projM_subset_of_isTr hT)
    (Leftmost.projM_subset_of_isTr (Leftmost.isTr_rk hl hT))

end ZF

/-! ### Absoluteness -/

section Absoluteness

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
  {T l x s t w : W}

theorem Leftmost.lexLe_emb : LexLe (e s) (e t) ↔ LexLe s t := by
  unfold LexLe
  rw [e.eq_iff, ← e.map_dom, e.exists_mem]
  simp only [← e.map_rst, ← e.map_app, e.eq_iff, e.mem_iff]

theorem Leftmost.isBranch_emb {y : W} (h : IsBranch T l x y) :
    IsBranch (e T) (e l) (e x) (e y) := by
  refine ⟨by rw [← e.map_omega]; exact e.isFunc_iff.2 h.1, fun n hn => ?_⟩
  obtain ⟨k, hk, rfl⟩ := e.exists_omega hn
  rw [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff]
  exact h.2 k hk

/-- **Leftmost branches are absolute.** If a branch of `T_x` in the larger model were to the left of
the leftmost branch `ℓ_x` of the smaller model, then the tree of the sequences in `T_x` that are
compatible with an initial segment of it would have a branch in the smaller model. -/
theorem Leftmost.map_lmb (hl : IsOrd l) (hT : IsTreeOn T l) (hx : x ∈ proj T l) :
    e (lmb T l x) = lmb (e T) (e l) (e x) := by
  have h := isLeftmost_lmb hl hx
  refine IsLeftmost.eq_lmb ⟨Leftmost.isBranch_emb e h.1, fun y' hy' n' hn' heq => ?_⟩
  obtain ⟨n, hn, rfl⟩ := e.exists_omega hn'
  clear hn'
  have hn' := succ_mem_omega hn
  have hsn : n ∈ succ n := mem_succ.2 (.inr rfl)
  have hns : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  have hS := mem_omega_subset (e.mem_omega_iff.2 hn')
  -- the initial segment of `y'` with the first difference belongs to the smaller model
  obtain ⟨t, ht, hte⟩ := e.exists_fin_func hn' (hy'.1.rst hS)
  -- the subtree of the sequences that are compatible with it
  let S : W := sep T fun z => ∀ i, i ∈ dom (psnd z) → i ∈ dom t → app (psnd z) i = app t i
  have hSm : ∀ a b, opair a b ∈ S ↔ opair a b ∈ T ∧
      ∀ i, i ∈ dom b → i ∈ dom t → app b i = app t i := fun a b => by
    rw [mem_sep, psnd_opair]
  have hST : IsTreeOn S l := by
    refine ⟨fun z hz => hT.1 z ((mem_sep).1 hz).1, fun a b k hab hk => ?_⟩
    obtain ⟨h1, h2⟩ := (hSm a b).1 hab
    obtain ⟨m, hm, -, hb⟩ := hT.exists_of_mem h1
    refine (hSm _ _).2 ⟨hT.2 a b k h1 hk, fun i hi hit => ?_⟩
    obtain ⟨z, hz⟩ := mem_dom.1 hi
    obtain ⟨h3, h4⟩ := opair_mem_rst.1 hz
    have h5 : i ∈ dom b := mem_dom.2 ⟨z, h3⟩
    rw [← h2 i h5 hit]
    have h6 : IsFunc (rst b k) (dom (rst b k)) l := by
      obtain ⟨m', -, -, h7⟩ := hT.exists_of_mem (hT.2 a b k h1 hk)
      rw [h7.dom_eq]; exact h7
    exact ((h6.opair_mem_iff hi).1 hz).symm.trans ((hb.opair_mem_iff (hb.dom_eq ▸ h5)).1 h3)
  have h1 : e x ∈ proj (e S) (e l) := by
    refine mem_proj.2 ⟨e.isReal_iff.2 (mem_proj.1 hx).1, y', hy'.1, fun k' hk' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := e.exists_omega hk'
    have hks := mem_omega_subset (e.mem_omega_iff.2 hk)
    obtain ⟨r, hr, hre⟩ := e.exists_fin_func hk (hy'.1.rst hks)
    have h2 := hy'.2 _ (e.mem_omega_iff.2 hk)
    rw [hre, ← e.map_rst, ← e.map_opair, e.mem_iff] at h2 ⊢
    refine (hSm _ _).2 ⟨h2, fun i hi hit => e.inj ?_⟩
    rw [hr.dom_eq] at hi
    rw [ht.dom_eq] at hit
    rw [e.map_app, e.map_app, ← hre, ← hte, hy'.1.app_rst hks (e.mem_iff.2 hi),
      hy'.1.app_rst hS (e.mem_iff.2 hit)]
  rw [e.mem_proj_iff_of_ord hST (.of_ord hl)] at h1
  obtain ⟨-, g, hg, hgS⟩ := mem_proj.1 h1
  have hgT : IsBranch T l x g := ⟨hg, fun k hk => ((hSm _ _).1 (hgS k hk)).1⟩
  have hgt : rst g (succ n) = t := (hg.rst (mem_omega_subset hn')).ext ht fun i hi =>
    ((hSm _ _).1 (hgS _ hn')).2 i ((hg.rst (mem_omega_subset hn')).dom_eq.symm ▸ hi)
      (ht.dom_eq.symm ▸ hi)
  have h2 : rst (lmb T l x) n = rst g n := e.inj <| by
    rw [e.map_rst, heq, ← rst_rst hns, hgt, e.map_rst, ← hte, rst_rst (e.subset_iff.2 hns)]
  have h3 := h.2 g hgT n hn h2
  rw [← hg.app_rst (mem_omega_subset hn') hsn, hgt] at h3
  rw [← hy'.1.app_rst hS (e.mem_iff.2 hsn), hte, ← e.map_app, ← e.map_app]
  exact e.subset_iff.2 h3

/-- **The relation of the scale is absolute** between a model and an end extension of it. -/
theorem mem_scaleRel_leftN_emb (hl : IsOrd l) (hT : IsTr omega l T) :
    e w ∈ scaleRel (leftN (e T) (e l)) (projM (e T) omega (e l)) ↔
      w ∈ scaleRel (leftN T l) (projM T omega l) := by
  rw [mem_scaleRel_leftN (e.isOrd_iff.2 hl), mem_scaleRel_leftN hl]
  simp only [projM_omega]
  rw [e.mem_Rl_iff, ← e.map_odd, ← e.map_evn, ← e.map_odd, ← e.map_evn,
    e.mem_proj_iff_of_ord hT (.of_ord hl), e.mem_proj_iff_of_ord hT (.of_ord hl)]
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [← Leftmost.map_lmb e hl hT h1, ← Leftmost.map_lmb e hl hT h2, ← e.map_empty, ← e.map_app,
    ← e.map_rst, ← e.map_rst, Leftmost.lexLe_emb]

/-- The relation of the scale, defined from the parameter `T`, is absolute. -/
theorem mem_leftR_emb (hl : IsOrd l) (hT : IsTr omega l T) : e w ∈ leftR (e T) ↔ w ∈ leftR T := by
  unfold leftR
  rw [← e.map_rk]
  exact mem_scaleRel_leftN_emb e (isOrd_rk T) (Leftmost.isTr_rk hl hT)

end Absoluteness

end DerivedModel
