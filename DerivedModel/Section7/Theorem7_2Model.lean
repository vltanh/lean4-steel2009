module

public import DerivedModel.Section7.Theorem7_2Homstar
public import SetModel.Reflection.StationaryMissedSets

/-!
# A symmetric collapse with the reals of a model of determinacy

Let `W` be a countable model of `AD` and `DC`, and let `T` be a tree on `ω × κ` in `W`, `κ` an
ordinal. The library gives a model `N` of ZFC that contains `T`, in an extension of `W` by the
Prikry forcing for the degrees relative to `T`, such that `l = ω₁` of `W` is a limit of Woodin
cardinals in `N` (`AD.exists_woodinModel`), and a generic filter `H` on `Col(ω, <l)` over `N` such
that the reals of `W` are the elements of `ℝ*` (`RealLevels.exists_symmetric`).

* `SymModel T κ`: such a model `N` and such a filter `H`, with an outer model `U` that contains
  `N[H]` and `W`.
* `exists_tree_outer`: the models `N[H ↾ α]`, `α < l`, are submodels of the Prikry extension,
  because `H ↾ α` is coded by elements of `ℝ*`, which are reals of `W`.
* `AD.exists_symModel`: the existence of a `SymModel`. A tree of `N[H ↾ α]` gives a Suslin set in
  `W`, because every tree on an ordinal in the Prikry extension does (`isSuslin_of_prikP`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Codes for the restrictions of the filter -/

section Codes

variable {V : Type u} [L.Structure V] [IsZFC V] {l α : V}

/-- The filter `H ↾ α`, `α < l`, has a code that consists of elements of `ℝ*`. -/
theorem exists_hCode_gRestr (hl : IsLimWoodin l) (H : Generic (levyCol l)) (hα : α ∈ l) :
    ∃ z p q, z ∈ Rstar H ∧ p ∈ Rstar H ∧ q ∈ Rstar H ∧ HCode z p q (gRestr H α) := by
  obtain ⟨β₀, hβ₀, h1⟩ := exists_isHC_levy hl (colP_mem_Vs hl.1 hl.omega_mem hα)
  obtain ⟨β, hβ, hβ₀β, hαβ, K₁, h2⟩ := exists_later H hl.1.1 (hl.1.2.2 _ hβ₀) hα
  have h3 := (h1 β (hl.1.1.mem hβ) (hβ₀β _ (mem_succ.2 (.inr rfl))) K₁).subset
    (y := K₁.gen ∩ K₁.chkEmb (colP α)) fun x hx => (mem_inter.1 hx).2
  obtain ⟨z, p, q, h4⟩ := exists_hCode h3
  have h5 := h4.map h2.emb
  have h6 : h2.emb (K₁.gen ∩ K₁.chkEmb (colP α)) = gRestr H α := by
    refine SetModel.ext fun u => ?_
    rw [h2.emb.map_inter, h2.emb_gen, h2.emb_chk, gRestr, gRestr, mem_inter, mem_inter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, H.chkEmb.subset_iff.2 (colP_mono hαβ) _ h.2⟩, h.2⟩⟩
  rw [h6] at h5
  exact ⟨_, _, _, (h2.emb_mem_Rstar hl.1.1 hβ).2 h4.1.1, (h2.emb_mem_Rstar hl.1.1 hβ).2 h4.1.2.1,
    (h2.emb_mem_Rstar hl.1.1 hβ).2 h4.1.2.2, h5⟩

end Codes

/-! ### Submodels of an outer model -/

section Outer

variable {N W U₀ U : Type u} [L.Structure N] [L.Structure W] [L.Structure U₀] [L.Structure U] [IsZFC N] [IsZF W]
  [IsZF U₀] [IsZF U] {l : N} {H : Generic (levyCol l)} (e : EndEmb N U₀) (j : EndEmb W U₀) (k : EndEmb U₀ U)
  (f : EndEmb H.Ext U) (h1 : ∀ a, f (H.chkEmb a) = k (e a)) (hl : IsLimWoodin l)

include h1 hl

omit [IsZF U₀] in
/-- The set `ℝ*` in the outer model, from the description of its elements by names. -/
theorem map_Rstar_eq (h2 : ∀ y : U, (∃ z, z ∈ Rl W ∧ y = k (j z)) ↔ y ∈ Rl U ∧
      ∃ α, α ∈ l ∧ ∃ a, y = ev (f H.gen ∩ k (e (colP α))) (k (e a))) :
    f (Rstar H) = k (j (Rl W)) := by
  refine SetModel.ext fun y => ?_
  have h3 : y ∈ k (j (Rl W)) ↔ ∃ z, z ∈ Rl W ∧ y = k (j z) := (k.comp j).mem_map
  have h4 : ∀ α a, f (ev (gRestr H α) (H.chkEmb a)) = ev (f H.gen ∩ k (e (colP α))) (k (e a)) := fun α a => by
    rw [f.map_ev, gRestr, f.map_inter, h1, h1]
  rw [h3, h2, f.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx1, α, hα, a, rfl⟩ := (mem_Rstar hl.1.1 H).1 hx
    exact ⟨f.mem_Rl_iff.2 hx1, α, hα, a, h4 α a⟩
  · rintro ⟨hy, α, hα, a, rfl⟩
    rw [← h4] at hy ⊢
    exact ⟨_, (mem_Rstar hl.1.1 H).2 ⟨f.mem_Rl_iff.1 hy, α, hα, a, rfl⟩, rfl⟩

/-- **The models `N[H ↾ α]` are submodels of `U₀`**, if `ℝ*` is the set of the reals of a submodel
`W` of `U₀`: the filter `H ↾ α` is coded by reals of `ℝ*`. So a set of reals of `W` that is given by
a tree of `N[H ↾ α]` is given by a tree of `U₀` on an ordinal. -/
theorem exists_tree_outer (hR : f (Rstar H) = k (j (Rl W))) (hO : ∀ α : U₀, IsOrd α → ∃ β, j β = α) {α : N}
    (hα : α ∈ l) {K : Generic (levyCol α)} (h : IsRestr H K) {S Y : K.Ext} {B : W} (hS : IsTreeOn S Y)
    (hx : ∀ x, x ∈ Rl W → (x ∈ B ↔ k (j x) ∈ proj (f (h.emb S)) (f (h.emb Y)))) :
    ∃ S' θ, IsOrd θ ∧ IsTreeOn S' (j θ) ∧ ∀ x, x ∈ Rl W → (x ∈ B ↔ j x ∈ proj S' (j θ)) := by
  -- the filter `H ↾ α` belongs to `W`
  obtain ⟨z, p, q, hz, hp, hq, h3⟩ := exists_hCode_gRestr hl H hα
  have h2 : ∀ {z}, z ∈ Rstar H → ∃ z', f z = k (j z') := fun hz =>
    let ⟨z', _, hz'⟩ := (k.comp j).mem_map.1 (show _ ∈ k (j (Rl W)) from hR ▸ f.mem_iff.2 hz)
    ⟨z', hz'⟩
  obtain ⟨z', hz'⟩ := h2 hz
  obtain ⟨p', hp'⟩ := h2 hp
  obtain ⟨q', hq'⟩ := h2 hq
  have h4 := h3.map f
  rw [hz', hp', hq'] at h4
  obtain ⟨s, hs, -⟩ := h4.exists_eq (k.comp j)
  have hs' : f (gRestr H α) = k (j s) := hs.symm
  -- the model `N[H ↾ α]` is a submodel of `U₀`
  have h5 : IsImg e K (j s) := fun u => by
    have h6 := isImg_comp h f (k u)
    rw [hs', k.mem_iff] at h6
    refine h6.trans (exists_congr fun q => and_congr_right fun _ => ?_)
    rw [← k.eq_iff, ← h1]
    exact Iff.rfl
  obtain ⟨E, hE⟩ : ∃ E, E = IsImg.emb h5 := ⟨_, rfl⟩
  have h6 : ∀ w, k (E w) = f (h.emb w) := fun w => by
    obtain ⟨a, rfl⟩ := K.val_surjective w
    have h7 : h.emb (K.val a) = ev (gRestr H α) (H.chkEmb a) := IsImg.emb_val h a
    rw [h7, hE, IsImg.emb_val, k.map_ev, f.map_ev, h1, hs']
  -- a tree on an ordinal
  obtain ⟨β, hβ, ⟨g, hg⟩, -⟩ := exists_card Y
  have hβO := E.isOrd_iff.2 hβ.1
  obtain ⟨θ, hθ⟩ := hO _ hβO
  have hS' := E.isTreeOn (isTreeOn_ordTree g S Y β)
  refine ⟨E (ordTree g S Y β), θ, j.isOrd_iff.1 (hθ ▸ hβO), hθ ▸ hS', fun x hxR => ?_⟩
  have h7 : proj (f (h.emb (ordTree g S Y β))) (f (h.emb β)) = proj (f (h.emb S)) (f (h.emb Y)) :=
    (f.comp h.emb).proj_ordTree hS hg
  rw [hx x hxR, ← h7, ← h6, ← h6, hθ]
  exact k.mem_proj_iff_of_ord hS' (.of_ord hβO)

end Outer

/-! ### The model -/

section Model

/-- A symmetric collapse over a model `N` of ZFC at a limit `l` of Woodin cardinals such that `ℝ*`
is the set of the reals of `W`. The models `N[H]` and `W` are submodels of a model `U` with the same
ordinals. The tree `T` on `ω × κ` of `W` belongs to `N`. The field `sus` says that a tree of some
`N[H ↾ α]`, `α < l`, gives a Suslin set in `W`. -/
structure SymModel {W : Type u} [L.Structure W] [IsZF W] (T κ : W) where
  /-- The model with Woodin cardinals. -/
  N : Type u
  [str : L.Structure N]
  [zfc : IsZFC N]
  [ctbl : Countable N]
  /-- The outer model. -/
  U : Type u
  [strU : L.Structure U]
  [zfU : IsZF U]
  /-- The limit of Woodin cardinals. -/
  l : N
  /-- The tree. -/
  T' : N
  /-- The ordinal of the tree. -/
  κ' : N
  lim : IsLimWoodin l
  /-- The generic filter. -/
  H : Generic (levyCol l)
  /-- The embedding of `W`. -/
  i : EndEmb W U
  /-- The embedding of `N[H]`. -/
  f : EndEmb H.Ext U
  tree_eq : f (H.chkEmb T') = i T
  ord_eq : f (H.chkEmb κ') = i κ
  real_eq : f (Rstar H) = i (Rl W)
  ord_i : ∀ α : U, IsOrd α → ∃ β, i β = α
  ord_f : ∀ α : U, IsOrd α → ∃ β, f β = α
  sus : ∀ {α : N}, α ∈ l → ∀ {K : Generic (levyCol α)} (h : IsRestr H K) (S Y : K.Ext) (B : W),
    IsTreeOn S Y → B ⊆ Rl W →
      (∀ x, x ∈ Rl W → (x ∈ B ↔ i x ∈ proj (f (h.emb S)) (f (h.emb Y)))) → IsSuslin B

attribute [instance] SymModel.str SymModel.zfc SymModel.ctbl SymModel.strU SymModel.zfU

variable {W : Type u} [L.Structure W] [IsZF W] [Countable W] {T κ : W}

/-- **The symmetric collapse of a model with Woodin cardinals.** Let `W` be a countable model of
`AD` and `DC`, and let `T` be a tree on `ω × κ` in `W`, `κ` an ordinal. The Prikry forcing for the
degrees relative to `T` gives a model `N` of ZFC that contains `T`, in which `ω₁` of `W` is a limit
of Woodin cardinals, and `ℝ` of `W` is the set of the reals of a symmetric collapse over `N`. Every
tree on an ordinal in the Prikry extension gives a Suslin set in `W`. -/
theorem _root_.SetModel.AD.exists_symModel (hA : AD W) (hD : DC W) (hT : IsTreeOn T κ) (hκ : IsOrd κ) :
    Nonempty (SymModel T κ) := by
  obtain ⟨l, hl⟩ := exists_omega1 (V := W)
  obtain ⟨ν, Y, hν, hY, -, hYT, -⟩ := exists_code_trees hκ hT hκ hT (cstR_mem empty_mem_omega)
  obtain ⟨M⟩ := hA.exists_woodinModel hν hY hl
  have hzfc := M.zfc
  obtain ⟨e, he⟩ : ∃ e, e = InL.emb M.X := ⟨_, rfl⟩
  have he' : ∀ a, e a = (a : M.G.Ext) := fun a => by rw [he]; rfl
  have hO₀ : ∀ α : M.G.Ext, IsOrd α → ∃ β, M.G.chkEmb β = α := fun α hα => M.G.exists_eq_chk_of_isOrd hα
  obtain ⟨T', hT'⟩ : ∃ T', e T' = M.G.chkEmb T :=
    ⟨⟨_, InL.trans M.Y_mem ((M.G.chkEmb.inL_iff hO₀).2 hYT)⟩, he' _⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ', e κ' = M.G.chkEmb κ := ⟨⟨_, InL.ord _ (M.G.chkEmb.isOrd_iff.2 hκ)⟩, he' _⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, e l₀ = M.G.chkEmb l := ⟨⟨_, InL.ord _ (M.G.chkEmb.isOrd_iff.2 hl.1)⟩, he' _⟩
  have hlev : RealLevels e M.G.chkEmb l₀ := by
    rw [he]
    exact M.realLevels (M.isLim hl) ((hl.2 _).2 ⟨isOrd_omega, .refl _⟩) ((he' _).symm.trans hl₀)
  have hlim : IsLimWoodin l₀ := by
    refine ⟨hlev.isLim, fun α hα => ?_⟩
    obtain ⟨β, hβ, h1⟩ := M.G.chkEmb.mem_map.1 (hl₀ ▸ e.mem_iff.2 hα : e α ∈ M.G.chkEmb l)
    obtain ⟨n', hn', h2⟩ := M.cofinal β hβ
    obtain ⟨n, hn, rfl⟩ := M.G.chkEmb.exists_omega hn'
    obtain ⟨η, hη, h3, h4, h5⟩ := M.woodin n hn
    obtain ⟨η', h6, h7⟩ : ∃ η', e η' = M.G.chkEmb η ∧ IsWoodin η' := ⟨⟨_, h4⟩, he' _, h5.isWoodin⟩
    refine ⟨η', ?_, ?_, h7⟩
    · rw [← e.mem_iff, h6, hl₀]; exact M.G.chkEmb.mem_iff.2 hη
    · rw [← e.mem_iff, h6, h1, ← h3]; exact h2
  obtain ⟨ℍ, K, H, f, -, h1, h2⟩ := hlev.exists_symmetric hl₀.symm (empty_mem_colP l₀)
  have hR := map_Rstar_eq e M.G.chkEmb K.chkEmb f h1 hlim h2
  refine ⟨⟨classSub (InL M.X), K.Ext, l₀, T', κ', hlim, H, K.chkEmb.comp M.G.chkEmb, f,
    (h1 _).trans (congrArg K.chkEmb hT'), (h1 _).trans (congrArg K.chkEmb hκ'), hR, fun α hα => ?_,
    fun α hα => ?_, fun {α} hα {K₁} h S Y B hS hB hx => ?_⟩⟩
  · obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨γ, rfl⟩ := hO₀ β (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨γ, rfl⟩
  · obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨β', h3⟩ : ∃ β', e β' = β := ⟨⟨β, InL.ord _ (K.chkEmb.isOrd_iff.1 hα)⟩, he' _⟩
    exact ⟨H.chkEmb β', by rw [h1, h3]⟩
  · obtain ⟨S', θ, hθ, hS', h3⟩ := exists_tree_outer e M.G.chkEmb K.chkEmb f h1 hlim hR hO₀ hα h hS hx
    exact isSuslin_of_prikP hD M.prikry M.G hθ hB hS' h3

end Model

end DerivedModel
