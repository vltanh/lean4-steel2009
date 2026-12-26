module

public import DerivedModel.Section7.Theorem7_2Homstar
public import DerivedModel.Section7.Theorem7_2Omega1
public import SetModel.Reflection.StationaryMissedSets

/-!
# A symmetric collapse with the reals of a model of determinacy

Let `W` be a countable model of `AD` and `DC`, and let `T` be a tree on `ω × κ` in `W`, `κ` an
ordinal. The library gives a model `N` of ZFC that contains `T`, in an extension of `W` by the
Prikry forcing for the degrees relative to `T`, such that `l = ω₁` of `W` is a limit of Woodin
cardinals in `N` (`WoodinModel`), and a generic filter `H` on `Col(ω, <l)` over `N` such that the
reals of `W` are the elements of `ℝ*` (`RealLevels.exists_symmetric`).

* `SymModel T κ`: such a model `N` and such a filter `H`, with an outer model `U` that contains
  `N[H]` and `W`.
* `exists_tree_outer`: the models `N[H ↾ α]`, `α < l`, are submodels of the Prikry extension,
  because `H ↾ α` is coded by elements of `ℝ*`, which are reals of `W`.
* `StG.exists_woodinModel`: the model `N` for a given generic filter of the Prikry forcing.
* `WoodinModel.exists_symModel`: the filter `H`. A tree of `N[H ↾ α]` gives a Suslin set in `W`,
  because every tree on an ordinal in the Prikry extension does (`isSuslin_of_prikP`).
* `AD.exists_symModel_outer`: if `W` is an inner model of a countable model `M`, then `N` is a class
  `L(X)` of a generic extension of `M`.

The step from trees to Suslin sets is the theorem `isSuslin_of_prikry` of the library, with the
following argument. A branch of the tree over a real of `W` is approximated by functions on the
finite sequences of degrees, one for each length of the initial segment of the branch, which are
taken modulo the iterates of the cone measure. By dependent choice these classes of functions are
well-ordered, so ordinals stand for them, and the approximations are the branches of a tree of `W`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Isomorphisms of constructible classes -/

section Iso

variable {A B U : Type u} [L.Structure A] [L.Structure B] [L.Structure U] [IsZF A] [IsZF B] [IsZF U]

/-- The classes `L(X)` of `A` and `L(Y)` of `B` are isomorphic, if `X` and `Y` are the same set of
an outer model with the same ordinals. Each set and its image are the same set of the outer model.
-/
theorem exists_outer_equiv (e : EndEmb A U) (f : EndEmb B U) (he : ∀ α : U, IsOrd α → ∃ β, e β = α)
    (hf : ∀ α : U, IsOrd α → ∃ β, f β = α) {X : A} {Y : B} (h : e X = f Y) :
    ∃ F : classSub (InL X) ≃[L] classSub (InL Y), ∀ x, f (F x : classSub (InL Y)) = e x := by
  have h1 : ∀ x : classSub (InL X), ∃ y : classSub (InL Y), f y = e x := fun x => by
    have h2 : InL (f Y) (e x) := h ▸ (e.inL_iff he).2 x.property
    obtain ⟨y, hy⟩ := f.exists_of_inL hf h2
    exact ⟨⟨y, (f.inL_iff hf).1 (hy ▸ h2)⟩, hy.symm⟩
  have h1' : ∀ y : classSub (InL Y), ∃ x : classSub (InL X), e x = f y := fun y => by
    have h2 : InL (e X) (f y) := h ▸ (f.inL_iff hf).2 y.property
    obtain ⟨x, hx⟩ := e.exists_of_inL he h2
    exact ⟨⟨x, (e.inL_iff he).1 (hx ▸ h2)⟩, hx.symm⟩
  choose F hF using h1
  refine ⟨equivOfMem (Equiv.ofBijective F ⟨fun x y hxy => ?_, fun y => ?_⟩) fun x y => ?_, hF⟩
  · exact Subtype.ext (e.inj ((hF x).symm.trans ((congrArg (fun z : classSub (InL Y) => f z) hxy).trans (hF y))))
  · obtain ⟨x, hx⟩ := h1' y
    exact ⟨x, Subtype.ext (f.inj ((hF x).trans hx))⟩
  · change F x ∈ F y ↔ x ∈ y
    rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe, ← f.mem_iff, hF, hF, e.mem_iff]

end Iso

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

omit [Countable W] in
/-- The construction of `AD.exists_woodinModel` for a given generic filter `G` on the Prikry forcing
for the `Y`-degrees that contains the condition of `StG`. -/
theorem _root_.SetModel.StG.exists_woodinModel {hA : AD W} {Y l : W} {G : Generic (prikP hA Y)} (hG : StG G l) :
    ∃ M : WoodinModel hA Y l, (⟨M.ℙ, M.G⟩ : (ℙ : ForcingNotion W) × Generic ℙ) = ⟨prikP hA Y, G⟩ := by
  obtain ⟨ν, hν, hY⟩ := hG.rel
  have hl := hG.om1
  obtain ⟨d, hd, h1⟩ := exists_seq_dlP hl G
  have hω : ∀ {n : G.Ext}, n ∈ (omega : G.Ext) → ∃ i p, IsSeg G i p ∧ n = G.chkEmb i := fun {n} hn => by
    obtain ⟨i, hi, rfl⟩ := G.chkEmb.exists_omega hn
    obtain ⟨p, hp⟩ := exists_isSeg G hi
    exact ⟨i, p, hp, rfl⟩
  have h2 : ∀ β z, β ∈ l → z ∈ Rl W → ∃ i p, IsSeg G i p ∧ β ∈ dlP Y p ∧ z ∈ Rd Y (lstE p) := fun β z hβ hz => by
    obtain ⟨k, hk, h3⟩ := DegPrikry.exists_ThD G (hl.1.mem hβ) ((hl.2 _).1 hβ).2 hz
    obtain ⟨p, hp⟩ := exists_isSeg G hk
    exact ⟨k, p, hp, h3 k _ hk (fun _ h => h) hp.app_eq⟩
  refine ⟨⟨prikP hA Y, rfl, G, XG Y l G, d, isZFC_inL (isRelPair_XG hν hY hl.1 G), inL_XG_Y l G, hd,
    fun n hn => ?_, fun n hn => ?_, fun β hβ => ?_, fun ξ hξ => ?_, fun z hz => ?_⟩, rfl⟩
  · obtain ⟨p, hp⟩ := exists_isSeg G hn
    exact ⟨dlP Y p, hA.dlP_mem hl Y p, h1 n p hp, _, hG.isWoodinB hp⟩
  · obtain ⟨i, p, hp, rfl⟩ := hω hn
    obtain ⟨c, hc, -, hp'⟩ := hp.exists_succ
    rw [← G.chkEmb.map_succ, h1 _ _ hp, h1 _ _ hp', G.chkEmb.mem_iff]
    exact (hA.dlP_mem hl Y _ |> hl.1.mem).trans (hA.etP_spec hl Y p).1.2.2.1 (hp.etP_mem hG.mem hc hp')
  · obtain ⟨i, p, hp, h3, -⟩ := h2 β _ hβ (cstR_mem empty_mem_omega)
    exact ⟨_, G.chkEmb.mem_omega_iff.2 hp.om, by rw [h1 _ _ hp]; exact G.chkEmb.mem_iff.2 h3⟩
  · obtain ⟨i, p, hp, h3, -⟩ := h2 ξ _ hξ (cstR_mem empty_mem_omega)
    obtain ⟨⟨hη, -, hδ, -⟩, hηl⟩ := hA.etP_spec hl Y p
    obtain ⟨hθ, -, hθl, hb, -⟩ := hA.thP_spec hl Y p
    exact ⟨etP Y p, hηl, hη.1.trans h3 hδ, RP Y p,
      (leC_of_surj_ord hθ (F := app (bP Y p)) hb.2).trans ((hl.2 _).1 hθl).2, fun u => hG.mem_RP_iff hp⟩
  · obtain ⟨i, p, hp, -, h3⟩ :=
      h2 ∅ z ((hl.2 _).2 ⟨isOrd_empty, leC_of_subset fun _ h => (notMem_empty _ h).elim⟩) hz
    exact hG.generic hp h3

/-- **The symmetric collapse of a model with Woodin cardinals.** Let `W` be a countable model of
`AD` and `DC`, and let `T` be a tree on `ω × κ` in `W`, `κ` an ordinal, that belongs to `L(Y)`. Then
a model as in `WoodinModel`, for the ordinal `l = ω₁`, is the model `N` of a `SymModel` for `T`, and
`l` is the limit of Woodin cardinals. -/
theorem _root_.SetModel.WoodinModel.exists_symModel {hA : AD W} {Y l : W} (M : WoodinModel hA Y l) (hD : DC W)
    (hκ : IsOrd κ) (hYT : InL Y T) (hl : IsOmega1 l) :
    ∃ (S : SymModel T κ) (i : S.N ≃[L] classSub (InL M.X)), (i S.l : M.G.Ext) = M.G.chkEmb l := by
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
    fun α hα => ?_, fun {α} hα {K₁} h S Y B hS hB hx => ?_⟩, .refl L _, (he' _).symm.trans hl₀⟩
  · obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨γ, rfl⟩ := hO₀ β (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨γ, rfl⟩
  · obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨β', h3⟩ : ∃ β', e β' = β := ⟨⟨β, InL.ord _ (K.chkEmb.isOrd_iff.1 hα)⟩, he' _⟩
    exact ⟨H.chkEmb β', by rw [h1, h3]⟩
  · obtain ⟨S', θ, hθ, hS', h3⟩ := exists_tree_outer e M.G.chkEmb K.chkEmb f h1 hlim hR hO₀ hα h hS hx
    exact isSuslin_of_prikP hD M.prikry M.G hθ hB hS' h3

/-- **The model `N` in a generic extension of an outer model.** Let `W` be a submodel, with the same
ordinals, of a countable model `U`, let `W` satisfy `AD` and `DC`, and let `T` be a tree on `ω × κ`
in `W`, `κ` an ordinal. The Prikry forcing of `W` for the degrees relative to `T` is a forcing
notion of `U`, and a filter that is generic over `U` is generic over `W`. So it gives a model `N` of
ZFC that contains `T`, in which `ω₁` of `W` is a limit of Woodin cardinals, and `ℝ` of `W` is the
set of the reals of a symmetric collapse over `N`. The model `N` is a class `L(X)` of the extension
of `U`. -/
theorem _root_.SetModel.AD.exists_symModel_outer {U : Type u} [L.Structure U] [IsZF U] [Countable U] (hA : AD W)
    (hD : DC W) (hT : IsTreeOn T κ) (hκ : IsOrd κ) (j : EndEmb W U) (hj : ∀ α : U, IsOrd α → ∃ β, j β = α) :
    ∃ (S : SymModel T κ) (ℙ : ForcingNotion U) (K : Generic ℙ) (X : K.Ext) (i : S.N ≃[L] classSub (InL X)),
      ∀ l, IsOmega1 l → (i S.l : K.Ext) = K.chkEmb (j l) := by
  obtain ⟨l, hl⟩ := exists_omega1 (V := W)
  obtain ⟨ν, Y, hν, hY, -, hYT, -⟩ := exists_code_trees hκ hT hκ hT (cstR_mem empty_mem_omega)
  obtain ⟨K, hK⟩ := exists_generic (j.mapF (prikP hA Y))
    (j.mem_iff.2 (opair_mem_prkP.2 ⟨empty_mem_FinSeq _, isFunc_stQ hA hl⟩))
  obtain ⟨M, hM⟩ := StG.exists_woodinModel (G := K.pull j) ⟨hK, hl, ν, hν, hY⟩
  obtain ⟨S, i, hi⟩ := M.exists_symModel hD hκ hYT hl
  obtain ⟨E, hE⟩ := K.exists_pullEmb j
  -- the class `L(X)` in the extension of `W` by the given filter
  obtain ⟨X, i, hi⟩ : ∃ (X : (K.pull j).Ext) (i : S.N ≃[L] classSub (InL X)),
      (i S.l : (K.pull j).Ext) = (K.pull j).chkEmb l := by
    have h1 : ∀ G : (ℙ : ForcingNotion W) × Generic ℙ, ⟨M.ℙ, M.G⟩ = G →
        ∃ (X : G.2.Ext) (i : S.N ≃[L] classSub (InL X)), (i S.l : G.2.Ext) = G.2.chkEmb l := by
      rintro _ rfl; exact ⟨M.X, i, hi⟩
    exact h1 _ hM
  -- the same class in the extension of `U`
  obtain ⟨F, hF⟩ := exists_outer_equiv E (EndEmb.id K.Ext) (X := X) (Y := E X) (fun α hα => by
    obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨β, rfl⟩ := hj β (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨_, hE β⟩) (fun α _ => ⟨α, rfl⟩) rfl
  refine ⟨S, _, K, E X, F.comp i, fun l' hl' => (hF (i S.l)).trans ?_⟩
  rw [hi, hE, hl.eq hl']

end Model

end DerivedModel
