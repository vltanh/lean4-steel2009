module

public import DerivedModel.Section7.Theorem7_2Model
public import DerivedModel.Section8.Remark8_4SDefs
public import SetModel.Reflection.SymmetricExtension

/-!
# Construction of the models of a `HomModel`, and their small extensions

Let `N` and `V` be submodels of a model `U`, with end embeddings `e` and `i`, and let `l` be a limit of limits of Woodin
cardinals of `N`. The property `HomLevels e i l` describes a `HomModel` for `V` without the symmetric collapse: the
levels of `N` below `l` are countable in `V`, each real of `V` belongs to an extension of `N` by a small generic filter in
`V`, and each set of reals of `V` is given by an absolutely complemented tree of such an extension.

* `TreeOf e i l Y T A`: the tree `T` of `N` is `l`-absolutely complemented and gives the set `A` of reals of `V`.
* `exists_quotient_img`: if `N[k] ⊆ N[k']`, then `N[k']` is a generic extension of `N[k]`, as submodels of `U`.
* `HomLevels.ext`: the property holds for each small extension `N[k]` by a filter `k` in `V`.
* `HomModel.homLevels`: the model of a `HomModel` has the property.
* `HomLevels.exists_homModel`: if `U` is a generic extension of `V`, then a model with the property is the model of a
  `HomModel`. The filter on the collapse is given by `RealLevels.exists_symmetric`.
* `HomModel.Star M Y T A`: the tree `T` of the model of `M` gives the set `A` of reals of `V`.
* `HomModel.exists_ext`: a small generic extension of the model of a `HomModel` for `V` is again the model of a
  `HomModel` for `V`.
* `HomModel.exists_star`: after a small extension of the model every set of reals of `V` is given by a tree of the model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Limits of limits of Woodin cardinals -/

/-- A limit of limits of Woodin cardinals remains one in every extension by a smaller poset. -/
theorem IsLimLimWoodin.chkEmb {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l : V} (hl : IsLimLimWoodin l)
    {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) : IsLimLimWoodin (G.chkEmb l) := by
  refine ⟨G.chkEmb.isLim_iff.2 hl.1, fun α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
  obtain ⟨β, hβ, h1⟩ := hℙ
  have hO := hl.1.1
  obtain ⟨δ, h2, h3, h4⟩ := hl.2 _ (hO.union_mem hα hβ)
  have hδ := h4.1.1
  have hsub : ∀ {γ}, γ ∈ l → γ ⊆ α ∪ β → γ ∈ δ := fun hγ h =>
    (((hO.mem hγ).subset_iff (hO.mem (hO.union_mem hα hβ))).1 h).elim (fun h => hδ.trans h h3)
      fun h => h ▸ h3
  exact ⟨_, G.chkEmb.mem_iff.2 h2, G.chkEmb.mem_iff.2 (hsub hα fun x hx => mem_union.2 (.inl hx)),
    h4.ext ⟨β, hsub hβ fun x hx => mem_union.2 (.inr hx), h1⟩ G⟩

/-- The sets in `V_l` have size less than `l`. -/
theorem IsLimLimWoodin.sizeLt {V : Type u} [L.Structure V] [IsZFC V] {l X : V} (hl : IsLimLimWoodin l)
    (hX : X ∈ Vs l) : SizeLt X l := by
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hX
  obtain ⟨α, hα, h2⟩ := IsBeth.sizeLt_Vs hl.lim.isBeth hξ
  exact ⟨α, hα, (leC_of_subset h1).trans h2⟩

/-! ### Extensions in an outer model -/

section Outer

variable {N U : Type u} [L.Structure N] [L.Structure U] [IsZFC N] [IsZF U] {e : EndEmb N U}
  {ℙ ℚ : ForcingNotion N} {k : Generic ℙ} {k' : Generic ℚ} {x y : U}

/-- The embeddings of `N[k] ⊆ N[k']` in the outer model agree. -/
theorem IsImg.emb_emb {s : k'.Ext} (h' : IsImg e k' y) (hs : IsImg k'.chkEmb k s) (h : IsImg e k (h'.emb s))
    (w : k.Ext) : h'.emb (hs.emb w) = h.emb w := by
  obtain ⟨a, rfl⟩ := k.val_surjective w
  rw [hs.emb_val, h.emb_val, h'.emb.map_ev, h'.emb_chk]

/-- **The quotient in an outer model.** If `N[k] ⊆ N[k']`, then `N[k']` is a generic extension of `N[k]` by a set of
conditions for `k'`, and the generic filter is given by the same set of the outer model. -/
theorem exists_quotient_img [Countable N] (h : IsImg e k x) (h' : IsImg e k' y) (hxy : InExt e y x) :
    ∃ 𝕋 : ForcingNotion k.Ext, 𝕋.P ⊆ k.chkEmb ℚ.P ∧ ∃ (J : Generic 𝕋) (hJ : IsImg h.emb J y)
      (F : k'.Ext ≃[L] J.Ext), ∀ z, hJ.emb (F z) = h'.emb z := by
  obtain ⟨s, rfl⟩ := h'.inExt_iff.1 hxy
  have hs : IsImg k'.chkEmb k s := h'.pull h
  obtain ⟨𝕋, h𝕋, J, hJ⟩ := k'.exists_quotient k hs
  have hJ' : IsImg h.emb J y := fun u => by
    rw [h' u]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (hJ _).2 ⟨p, hp, rfl⟩, (h.emb_chk p).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hJ q).1 hq
      exact ⟨p, hp, h.emb_chk p⟩
  have h1 : ∀ z : k'.Ext, ∃ w : J.Ext, hJ'.emb w = h'.emb z := fun z => by
    obtain ⟨a, rfl⟩ := k'.val_surjective z
    exact ⟨J.val (k.chkEmb a), by rw [hJ'.emb_val, h.emb_chk, h'.emb_val]⟩
  have h2 : ∀ w : J.Ext, ∃ z : k'.Ext, h'.emb z = hJ'.emb w := fun w => by
    obtain ⟨b, rfl⟩ := J.val_surjective w
    refine ⟨ev k'.gen (hs.emb b), ?_⟩
    rw [h'.emb.map_ev, h'.emb_gen, IsImg.emb_emb h' hs h, hJ'.emb_val]
  choose F hF using h1
  refine ⟨𝕋, h𝕋, J, hJ', equivOfMem (Equiv.ofBijective F ⟨fun a b hab => ?_, fun w => ?_⟩) fun a b => ?_, hF⟩
  · exact h'.emb.inj ((hF a).symm.trans ((congrArg hJ'.emb hab).trans (hF b)))
  · obtain ⟨z, hz⟩ := h2 w
    exact ⟨z, hJ'.emb.inj ((hF z).trans hz)⟩
  · change F a ∈ F b ↔ a ∈ b
    rw [← hJ'.emb.mem_iff, hF, hF, h'.emb.mem_iff]

end Outer

/-! ### Trees for sets of reals -/

section Trees

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZFC N] [Countable N] [IsZF W] [IsZF U]

/-- The tree `T` on `ω × Y` of `N` is `l`-absolutely complemented and gives the set `A` of reals of `W`. -/
def TreeOf (e : EndEmb N U) (i : EndEmb W U) (l Y T : N) (A : W) : Prop :=
  IsAbsCompl l omega Y T ∧ ∀ x, x ∈ Rl W → (x ∈ A ↔ i x ∈ proj (e T) (e Y))

variable {e : EndEmb N U} {i : EndEmb W U} {l Y T : N} {A : W}

theorem TreeOf.ext (h : TreeOf e i l Y T A) (hl : IsLimWoodin l) {ℙ : ForcingNotion N} (hP : SizeLt ℙ.P l)
    {k : Generic ℙ} {x : U} (hk : IsImg e k x) :
    TreeOf hk.emb i (k.chkEmb l) (k.chkEmb Y) (k.chkEmb T) A := by
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 := h.1.ext hl hP k
    rwa [k.chkEmb.map_omega] at h1
  · rw [hk.emb_chk, hk.emb_chk]; exact h.2 x hx

theorem TreeOf.push {ℙ ℚ : ForcingNotion N} {k : Generic ℙ} {k' : Generic ℚ} {x y : U} {h : IsImg e k x}
    {Y T : k.Ext} (hT : TreeOf h.emb i (k.chkEmb l) Y T A) (hl : IsLimWoodin l) (hP : SizeLt ℙ.P l)
    (hQ : SizeLt ℚ.P l) (h' : IsImg e k' y) (hxy : InExt e y x) :
    ∃ Y' T' : k'.Ext, h'.emb Y' = h.emb Y ∧ h'.emb T' = h.emb T ∧ TreeOf h'.emb i (k'.chkEmb l) Y' T' A := by
  obtain ⟨s, rfl⟩ := h'.inExt_iff.1 hxy
  have hs : IsImg k'.chkEmb k s := h'.pull h
  have h1 := IsImg.emb_emb h' hs h
  exact ⟨_, _, h1 Y, h1 T, hT.1.push hl hP hQ hs, fun x hx => by rw [h1, h1]; exact hT.2 x hx⟩

theorem TreeOf.equiv {N' : Type u} [L.Structure N'] [IsZFC N'] [Countable N'] {e' : EndEmb N' U} (F : N ≃[L] N')
    (hF : ∀ z, e' (F z) = e z) (h : TreeOf e i l Y T A) : TreeOf e' i (F l) (F Y) (F T) A := by
  refine ⟨?_, fun x hx => by rw [hF, hF]; exact h.2 x hx⟩
  have h1 := (IsAbsCompl.equiv F).2 h.1
  rwa [show F (omega : N) = omega from (equivEmb F).map_omega] at h1

end Trees

/-! ### The property of the model -/

section Levels

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZFC N] [Countable N] [IsZF W] [IsZF U]

/-- The property of the model of a `HomModel` without the symmetric collapse: `l` is a limit of limits of Woodin
cardinals, each real of `W` belongs to a small extension of `N` by a filter in `W`, and each set of reals of `W` is given by
an absolutely complemented tree of a small extension of `N` by a filter in `W`. -/
structure HomLevels (e : EndEmb N U) (i : EndEmb W U) (l : N) : Prop extends RealLevels e i l where
  limlim : IsLimLimWoodin l
  hom : ∀ B : W, B ⊆ Rl W → ∃ ℚ : ForcingNotion N, ℚ.P ∈ Vs l ∧ ∃ (k : Generic ℚ) (s : W) (h : IsImg e k (i s))
    (Y T : k.Ext), TreeOf h.emb i (k.chkEmb l) Y T B

namespace HomLevels

variable {e : EndEmb N U} {i : EndEmb W U} {l : N} (h : HomLevels e i l)

include h

omit [Countable N] in
/-- A filter in `W` that is generic for a small forcing notion is given by a real. -/
theorem exists_yields_img {ℚ : ForcingNotion N} (hQ : ℚ.P ∈ Vs l) {k : Generic ℚ} {s : W} (hk : IsImg e k (i s)) :
    ∃ r, r ∈ Rl W ∧ Yields e (i r) (i s) :=
  h.toCtblLevels.exists_yields h.sizeLt hQ fun u hu => by
    obtain ⟨q, hq, rfl⟩ := (hk u).1 hu
    exact e.mem_iff.2 (k.mem_P hq)

omit [Countable N] in
/-- Two sets of `W` that are given by reals belong to one small extension of `N`. -/
theorem exists_common {r r' : W} (hr : r ∈ Rl W) (hr' : r' ∈ Rl W) {y y' : U} (hy : Yields e (i r) y)
    (hy' : Yields e (i r') y') : ∃ ℚ : ForcingNotion N, ℚ.P ∈ Vs l ∧ ∃ (k : Generic ℚ) (s : W), IsImg e k (i s) ∧
      InExt e (i s) y ∧ InExt e (i s) y' := by
  obtain ⟨h1, h2⟩ := yields_jn (e := e) (i := i) hr hr'
  obtain ⟨ℚ, hQ, k, s, hk, h3⟩ := h.real _ (jn_mem hr hr')
  exact ⟨ℚ, hQ, k, s, hk, (h1.trans hy) _ k _ hk h3, (h2.trans hy') _ k _ hk h3⟩

/-- **Small extensions of the model.** If the filter `k` belongs to `W` and is generic over `N` for a forcing notion in
`V_l`, then `N[k]` has the property as well. -/
theorem ext {ℚ : ForcingNotion N} (hQ : ℚ.P ∈ Vs l) {k : Generic ℚ} {s : W} (hk : IsImg e k (i s)) :
    HomLevels hk.emb i (k.chkEmb l) := by
  have hlim := h.limlim.chkEmb (h.limlim.sizeLt hQ) k
  have hlO := h.isLim.1
  obtain ⟨r, hr, hrs⟩ := h.exists_yields_img hQ hk
  -- an extension that contains `N[k]` is an extension of `N[k]`
  have key : ∀ {ℙ : ForcingNotion N} (hP : ℙ.P ∈ Vs l) {k' : Generic ℙ} {s' : W} (hk' : IsImg e k' (i s'))
      (hss : InExt e (i s') (i s)), ∃ 𝕋 : ForcingNotion k.Ext, 𝕋.P ∈ Vs (k.chkEmb l) ∧
        ∃ (J : Generic 𝕋) (hJ : IsImg hk.emb J (i s')) (F : k'.Ext ≃[L] J.Ext), ∀ z, hJ.emb (F z) = hk'.emb z :=
    fun {ℙ} hP {k' s'} hk' hss => by
      obtain ⟨𝕋, h𝕋, h1⟩ := exists_quotient_img hk hk' hss
      exact ⟨𝕋, isTrans_mem_Vs hlim.1 h𝕋 ((k.chkEmb.mem_Vs_iff hlO).2 hP), h1⟩
  refine ⟨⟨⟨hlim.1, ?_, fun ξ' hξ' => ?_⟩, fun α hα => IsBeth.sizeLt_Vs hlim.lim.isBeth hα, fun z hz => ?_⟩, hlim,
    fun B hB => ?_⟩
  · rw [← k.chkEmb.map_omega]; exact k.chkEmb.mem_iff.2 h.omega_mem
  · obtain ⟨ξ, hξ, rfl⟩ := k.chkEmb.mem_map.1 hξ'
    have hξO := hlO.mem hξ
    -- the values of the names in a set of `V_l`
    obtain ⟨D, hD, hDe⟩ := h.toCtblLevels.exists_eq (IsBeth.nmL_mem h.limlim.lim.isBeth hQ hξ)
    obtain ⟨η, -, hη⟩ := h.toCtblLevels.exists_eq (ord_mem_Vs h.isLim hξ)
    refine ⟨sep (repl D (ev s)) fun z => rk z ∈ η, (leC_of_subset fun z hz => ((mem_sep).1 hz).1).trans
      ((repl_leC_of_leC_ord isOrd_omega hD).trans hD), SetModel.ext fun u => ?_⟩
    have h1 : ∀ a, a ∈ nmL ℚ.P ξ → ∃ a', a' ∈ D ∧ i a' = e a := fun a ha =>
      i.mem_map.1 (hDe ▸ e.mem_iff.2 ha) |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    rw [i.mem_map, hk.emb.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, hrk⟩ := (mem_sep).1 hz
      obtain ⟨a', ha', rfl⟩ := (mem_repl).1 hz
      obtain ⟨a, ha, h2⟩ := e.mem_map.1 (hDe ▸ i.mem_iff.2 ha')
      have h3 : i (ev s a') = hk.emb (k.val a) := by rw [i.map_ev, h2, hk.emb_val]
      refine ⟨_, (mem_Vs (k.chkEmb.isOrd_iff.2 hξO)).2 (hk.emb.mem_iff.1 ?_), h3⟩
      rw [hk.emb.map_rk, ← h3, ← i.map_rk, hk.emb_chk, ← hη]
      exact i.mem_iff.2 hrk
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, rfl⟩ := k.exists_mem_nmL hξO hw
      obtain ⟨a', ha', h2⟩ := h1 a ha
      have h3 : i (ev s a') = hk.emb (k.val a) := by rw [i.map_ev, h2, hk.emb_val]
      refine ⟨_, (mem_sep).2 ⟨(mem_repl).2 ⟨a', ha', rfl⟩, i.mem_iff.1 ?_⟩, h3.symm⟩
      rw [i.map_rk, h3, ← hk.emb.map_rk, hη, ← hk.emb_chk, hk.emb.mem_iff]
      exact (mem_Vs (k.chkEmb.isOrd_iff.2 hξO)).1 hw
  · obtain ⟨ℙ, hP, k', s', hk', h1, h2⟩ := h.exists_common hr hz hrs (y' := i z) fun _ _ _ _ h3 => h3
    obtain ⟨𝕋, h𝕋, J, hJ, F, hF⟩ := key hP hk' h1
    refine ⟨𝕋, h𝕋, J, s', hJ, ?_⟩
    obtain ⟨a, ha⟩ := h2
    exact ⟨k.chkEmb a, by rw [hk.emb_chk]; exact ha⟩
  · obtain ⟨ℚ₁, hQ₁, k₁, s₁, hk₁, Y, T, hT⟩ := h.hom B hB
    obtain ⟨r₁, hr₁, hrs₁⟩ := h.exists_yields_img hQ₁ hk₁
    obtain ⟨ℙ, hP, k', s', hk', h1, h2⟩ := h.exists_common hr hr₁ hrs hrs₁
    obtain ⟨𝕋, h𝕋, J, hJ, F, hF⟩ := key hP hk' h1
    obtain ⟨Y', T', -, -, h3⟩ := hT.push h.limlim.lim (h.limlim.sizeLt hQ₁) (h.limlim.sizeLt hP) hk' h2
    have h4 := h3.equiv F hF
    have h5 : F (k'.chkEmb l) = J.chkEmb (k.chkEmb l) := hJ.emb.inj (by
      rw [hF, hk'.emb_chk, hJ.emb_chk, hk.emb_chk])
    rw [h5] at h4
    exact ⟨𝕋, h𝕋, J, s', hJ, _, _, h4⟩

end HomLevels

end Levels

/-! ### Models with a symmetric collapse -/

/-- The projection of a tree of a model `N` of ZFC is the same in two outer models of `N`. -/
theorem mem_proj_outer_iff {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZFC N] [IsZF W] [IsZF U]
    (e : EndEmb N W) (j : EndEmb W U) {x : W} {Y T : N} (hT : IsTr omega Y T) :
    j x ∈ proj (j (e T)) (j (e Y)) ↔ x ∈ proj (e T) (e Y) := by
  obtain ⟨κ, hκ, h1, -⟩ := exists_card Y
  have h2 := e.isTr hT
  rw [e.map_omega] at h2
  exact j.mem_proj_iff_of_ord h2 ⟨e κ, e.isOrd_iff.2 hκ.1, e.leC h1⟩

/-- If the elements of `ℝ*` are the reals of `V`, then the restrictions of the filter on the collapse belong to `V`,
because they are coded by elements of `ℝ*`. -/
theorem exists_eq_gRestr {N V U : Type u} [L.Structure N] [L.Structure V] [L.Structure U] [IsZFC N] [IsZF V] [IsZF U]
    {l α : N} {H : Generic (levyCol l)} (hl : IsLimWoodin l) (f : EndEmb H.Ext U) (i : EndEmb V U)
    (hR : f (Rstar H) = i (Rl V)) (hα : α ∈ l) : ∃ s : V, i s = f (gRestr H α) := by
  obtain ⟨z, p, q, hz, hp, hq, h3⟩ := exists_hCode_gRestr hl H hα
  have h2 : ∀ {z}, z ∈ Rstar H → ∃ z', f z = i z' := fun hz =>
    let ⟨z', _, hz'⟩ := i.mem_map.1 (hR ▸ f.mem_iff.2 hz)
    ⟨z', hz'⟩
  obtain ⟨z', hz'⟩ := h2 hz
  obtain ⟨p', hp'⟩ := h2 hp
  obtain ⟨q', hq'⟩ := h2 hq
  have h4 := h3.map f
  rw [hz', hp', hq'] at h4
  obtain ⟨s, hs, -⟩ := h4.exists_eq i
  exact ⟨s, hs⟩

namespace HomModel

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V] (M : HomModel V)

/-- The embedding of `N` in the outer model. -/
noncomputable def emb : EndEmb M.N M.G.Ext := M.f.comp M.H.chkEmb

/-- The restrictions of the filter on the collapse belong to `V`. -/
theorem exists_restr {α : M.N} (hα : α ∈ M.l) {K : Generic (levyCol α)} (h : IsRestr M.H K) :
    ∃ (s : V) (hK : IsImg M.emb K (M.G.chkEmb s)), M.f (gRestr M.H α) = M.G.chkEmb s ∧
      ∀ w, hK.emb w = M.f (h.emb w) := by
  obtain ⟨s, hs⟩ := exists_eq_gRestr M.lim M.f M.G.chkEmb M.real_eq hα
  have hK : IsImg M.emb K (M.G.chkEmb s) := hs ▸ isImg_comp h M.f
  refine ⟨s, hK, hs.symm, fun w => ?_⟩
  obtain ⟨a, rfl⟩ := K.val_surjective w
  rw [hK.emb_val, show h.emb (K.val a) = _ from IsImg.emb_val h a, M.f.map_ev, hs]
  rfl

theorem homLevels : HomLevels M.emb M.G.chkEmb M.l := by
  have hlO := M.lim.1.1
  have h1 : ∀ {α}, α ∈ M.l → colP α ∈ Vs M.l := fun hα => colP_mem_Vs M.lim.1 M.lim.omega_mem hα
  refine ⟨⟨M.level, fun α hα => IsBeth.sizeLt_Vs M.lim.isBeth hα, fun z hz => ?_⟩, M.limlim, fun B hB => ?_⟩
  · obtain ⟨x, hx, h2⟩ := M.f.mem_map.1 (M.real_eq ▸ M.G.chkEmb.mem_iff.2 hz)
    obtain ⟨-, α, hα, a, rfl⟩ := (mem_Rstar hlO M.H).1 hx
    obtain ⟨K, hK⟩ := exists_isRestr M.H (hlO.mem hα) (hlO.1 _ hα)
    obtain ⟨s, hs, hs', -⟩ := M.exists_restr hα hK
    refine ⟨levyCol α, h1 hα, K, s, hs, a, ?_⟩
    rw [h2, M.f.map_ev, hs']; rfl
  · obtain ⟨A, hA, h2⟩ := M.hom B hB
    obtain ⟨α, hα, K, hK, Y, T, hT, rfl⟩ := (mem_Homstar hlO M.H).1 hA
    obtain ⟨s, hs, -, h3⟩ := M.exists_restr hα hK
    refine ⟨levyCol α, h1 hα, K, s, hs, Y, T, hT, fun x hx => ?_⟩
    obtain ⟨x', hx', h4⟩ := M.f.mem_map.1 (M.real_eq ▸ M.G.chkEmb.mem_iff.2 hx)
    have h5 : IsTr omega Y T := let ⟨_, _, h⟩ := hT; h.left
    rw [← M.G.chkEmb.mem_iff, ← h2, h4, h3, h3, M.f.mem_iff, mem_proj_outer_iff hK.emb M.f h5, mem_inter,
      and_iff_left hx']

end HomModel

/-- **The symmetric collapse of a model with the property.** Let `V` be countable and `U = V[G]`. A model `N` with the
property `HomLevels` is the model of a `HomModel` for `V`, and its trees give the same sets of reals of `V`. -/
theorem HomLevels.exists_homModel {V N : Type u} [L.Structure V] [IsZF V] [Countable V] [L.Structure N] [IsZFC N]
    [Countable N] {ℙ : ForcingNotion V} {G : Generic ℙ} {e : EndEmb N G.Ext} {l : N} (h : HomLevels e G.chkEmb l)
    (hO : ∀ α : G.Ext, IsOrd α → ∃ β, e β = α) :
    ∃ (M : HomModel V) (F : N ≃[L] M.N), F l = M.l ∧ ∀ Y T A, TreeOf e G.chkEmb l Y T A →
      TreeOf M.emb M.G.chkEmb M.l (F Y) (F T) A := by
  have hlim := h.limlim.lim
  have hlO := hlim.1.1
  obtain ⟨l', hl'⟩ := G.exists_eq_chk_of_isOrd (e.isOrd_iff.2 hlO)
  obtain ⟨ℍ, K, H, f, -, h1, h2⟩ := h.exists_symmetric hl' (empty_mem_colP l)
  have hR := map_Rstar_eq e G.chkEmb K.chkEmb f h1 hlim h2
  obtain ⟨ℙ', h3⟩ := G.exists_iteration ℍ
  obtain ⟨G', E, hE⟩ := h3 K
  let f' : EndEmb H.Ext G'.Ext := E.comp f
  have hR' : f' (Rstar H) = G'.chkEmb (Rl V) := (congrArg E hR).trans (hE _)
  have h4 : ∀ a, f' (H.chkEmb a) = E (K.chkEmb (e a)) := fun a => congrArg E (h1 a)
  -- a tree of a small extension gives a set in `Hom*`
  have h5 : ∀ B : V, B ⊆ Rl V → ∃ A, A ∈ Homstar H ∧ f' A = G'.chkEmb B := fun B hB => by
    let j : EndEmb G.Ext G'.Ext := E.comp K.chkEmb
    obtain ⟨ℚ, hQ, k, s, hk, Y, T, hT⟩ := h.hom B hB
    obtain ⟨r, hr, hrs⟩ := h.exists_yields_img hQ hk
    -- the filter `k` belongs to some `N[H ↾ α]`
    obtain ⟨r', hr', hrr⟩ := f'.mem_map.1 (hR' ▸ G'.chkEmb.mem_iff.2 hr)
    obtain ⟨-, α, hα, a, rfl⟩ := (mem_Rstar hlO H).1 hr'
    obtain ⟨K₁, hK₁⟩ := exists_isRestr H (hlO.mem hα) (hlO.1 _ hα)
    obtain ⟨s₁, hs₁⟩ := exists_eq_gRestr hlim f' G'.chkEmb hR' hα
    have h6 : j (G.chkEmb s₁) = f' (gRestr H α) := (hE s₁).trans hs₁
    have hk₁ : IsImg e K₁ (G.chkEmb s₁) := fun u => by
      rw [← j.mem_iff, h6]
      refine (isImg_comp hK₁ f' (j u)).trans (exists_congr fun q => and_congr_right fun _ => ?_)
      rw [← j.eq_iff]
      exact iff_of_eq (congrArg _ (h4 q))
    have h7 : InExt e (G.chkEmb s₁) (G.chkEmb r) := ⟨a, j.inj (by
      rw [j.map_ev, h6, show j (G.chkEmb r) = G'.chkEmb r from hE r, hrr, f'.map_ev, h4]; rfl)⟩
    obtain ⟨Y', T', -, -, hT'⟩ := hT.push hlim (h.limlim.sizeLt hQ)
      (h.limlim.sizeLt (colP_mem_Vs hlim.1 h.omega_mem hα)) hk₁ (hrs _ K₁ _ hk₁ h7)
    have h8 : ∀ w, j (hk₁.emb w) = f' (hK₁.emb w) := fun w => by
      obtain ⟨b, rfl⟩ := K₁.val_surjective w
      rw [hk₁.emb_val, show hK₁.emb (K₁.val b) = _ from IsImg.emb_val hK₁ b, j.map_ev, h6, f'.map_ev, h4]; rfl
    have h9 : IsTr omega Y' T' := let ⟨_, _, h⟩ := hT'.1; h.left
    have key : ∀ x x', x ∈ Rl V → G'.chkEmb x = f' x' → (x ∈ B ↔ x' ∈ proj (hK₁.emb T') (hK₁.emb Y')) :=
      fun x x' hx hxx => by
        rw [hT'.2 x hx, ← mem_proj_outer_iff hk₁.emb j h9, h8, h8, show j (G.chkEmb x) = G'.chkEmb x from hE x, hxx,
          mem_proj_outer_iff hK₁.emb f' h9]
    refine ⟨_, (mem_Homstar hlO H).2 ⟨α, hα, K₁, hK₁, Y', T', hT'.1, rfl⟩, SetModel.ext fun u => ?_⟩
    rw [f'.mem_map, G'.chkEmb.mem_map]
    constructor
    · rintro ⟨x', hx', rfl⟩
      obtain ⟨h10, h11⟩ := mem_inter.1 hx'
      obtain ⟨x, hx, hxx⟩ := G'.chkEmb.mem_map.1 (hR' ▸ f'.mem_iff.2 h11)
      exact ⟨x, (key x x' hx hxx.symm).2 h10, hxx⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x', hx', hxx⟩ := f'.mem_map.1 (hR' ▸ G'.chkEmb.mem_iff.2 (hB x hx))
      exact ⟨x', mem_inter.2 ⟨(key x x' (hB x hx) hxx).1 hx, hx'⟩, hxx⟩
  let M : HomModel V :=
    { N := N, ℙ := ℙ', G := G', l := l, limlim := h.limlim, H := H, f := f', real_eq := hR', hom := h5
      ord_f := fun α hα => by
        obtain ⟨β, rfl⟩ := G'.exists_eq_chk_of_isOrd hα
        obtain ⟨γ, hγ⟩ := hO (G.chkEmb β) (G.chkEmb.isOrd_iff.2 (G'.chkEmb.isOrd_iff.1 hα))
        exact ⟨H.chkEmb γ, by rw [h4, hγ, hE]⟩
      level := ⟨h.isLim, h.omega_mem, fun ξ hξ => by
        obtain ⟨R, hR, h6⟩ := h.level ξ hξ
        exact ⟨R, hR, by rw [← hE, h6]; exact (h4 _).symm⟩⟩ }
  refine ⟨M, .refl L N, rfl, fun Y T A hT => ⟨hT.1, fun x hx => ?_⟩⟩
  have h6 : IsTr omega Y T := let ⟨_, _, h⟩ := hT.1; h.left
  have h8 : ∀ a : N, M.emb a = E (K.chkEmb (e a)) := h4
  rw [hT.2 x hx, ← mem_proj_outer_iff e (E.comp K.chkEmb) h6]
  change _ ↔ G'.chkEmb x ∈ proj (M.emb T) (M.emb Y)
  rw [h8, h8, ← hE]
  rfl

namespace HomModel

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V] (M : HomModel V)

/-- The tree `T` on `ω × Y` of `N` is `l`-absolutely complemented, and its projection to `ℝ*` is the set `A` of reals
of `V`. -/
def Star (Y T : M.N) (A : V) : Prop :=
  IsAbsCompl M.l omega Y T ∧
    M.f (proj (M.H.chkEmb T) (M.H.chkEmb Y) ∩ Rstar M.H) = M.G.chkEmb A

variable {M : HomModel V} in
theorem star_iff {Y T : M.N} {A : V} : M.Star Y T A ↔ TreeOf M.emb M.G.chkEmb M.l Y T A ∧ A ⊆ Rl V := by
  have key : ∀ {x x'}, M.G.chkEmb x = M.f x' → IsAbsCompl M.l omega Y T →
      (M.G.chkEmb x ∈ proj (M.emb T) (M.emb Y) ↔ x' ∈ proj (M.H.chkEmb T) (M.H.chkEmb Y)) := fun hxx hT => by
    rw [hxx]
    exact mem_proj_outer_iff M.H.chkEmb M.f (let ⟨_, _, h⟩ := hT; h.left)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun x hx => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨x', hx', hxx⟩ := M.f.mem_map.1 (M.real_eq ▸ M.G.chkEmb.mem_iff.2 hx)
      rw [key hxx h1, ← M.G.chkEmb.mem_iff, ← h2, hxx, M.f.mem_iff, mem_inter, and_iff_left hx']
    · obtain ⟨x', hx', hxx⟩ := M.f.mem_map.1 (h2 ▸ M.G.chkEmb.mem_iff.2 hx)
      rw [← M.G.chkEmb.mem_iff, ← M.real_eq, hxx, M.f.mem_iff]
      exact (mem_inter.1 hx').2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, SetModel.ext fun u => ?_⟩
    rw [M.f.mem_map, M.G.chkEmb.mem_map]
    constructor
    · rintro ⟨x', hx', rfl⟩
      obtain ⟨h4, h5⟩ := mem_inter.1 hx'
      obtain ⟨x, hx, hxx⟩ := M.G.chkEmb.mem_map.1 (M.real_eq ▸ M.f.mem_iff.2 h5)
      exact ⟨x, (h2 x hx).2 ((key hxx.symm h1).2 h4), hxx⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x', hx', hxx⟩ := M.f.mem_map.1 (M.real_eq ▸ M.G.chkEmb.mem_iff.2 (h3 x hx))
      exact ⟨x', mem_inter.2 ⟨(key hxx h1).1 ((h2 x (h3 x hx)).1 hx), hx'⟩, hxx⟩

theorem exists_emb_eq {α : M.G.Ext} (hα : IsOrd α) : ∃ β, M.emb β = α := by
  obtain ⟨β, rfl⟩ := M.ord_f α hα
  obtain ⟨γ, rfl⟩ := M.H.exists_eq_chk_of_isOrd (M.f.isOrd_iff.1 hα)
  exact ⟨γ, rfl⟩

/-- **Small extensions.** Let `ℙ` be a forcing notion of `N` in `V_l`, and let `p` be a condition. There are a generic
filter `g` that contains `p` and a `HomModel` for `V` with the model `N[g]`, in which the trees of `N` give the same
sets of reals of `V`. -/
theorem exists_ext {ℙ : ForcingNotion M.N} (hℙ : ℙ.P ∈ Vs M.l) {p : M.N} (hp : p ∈ ℙ.P) :
    ∃ (g : Generic ℙ) (M' : HomModel V) (e : g.Ext ≃[L] M'.N), p ∈ g ∧ e (g.chkEmb M.l) = M'.l ∧
      ∀ Y T A, M.Star Y T A → M'.Star (e (g.chkEmb Y)) (e (g.chkEmb T)) A := by
  have h := M.homLevels
  obtain ⟨g, s, hpg, hg⟩ := h.toCtblLevels.exists_generic hℙ hp
  obtain ⟨M', F, hF, h1⟩ := (h.ext hℙ hg).exists_homModel fun α hα => by
    obtain ⟨β, hβ⟩ := M.exists_emb_eq hα
    exact ⟨g.chkEmb β, by rw [hg.emb_chk, hβ]⟩
  refine ⟨g, M', F, hpg, hF, fun Y T A hT => ?_⟩
  obtain ⟨h2, h3⟩ := M.star_iff.1 hT
  exact M'.star_iff.2 ⟨h1 _ _ _ (h2.ext M.lim (M.limlim.sizeLt hℙ) hg), h3⟩

include M in
/-- Every set of reals of `V` is given by a tree of the model of some `HomModel`. -/
theorem exists_star {A : V} (hA : A ⊆ Rl V) : ∃ (M' : HomModel V) (Y T : M'.N), M'.Star Y T A := by
  have h := M.homLevels
  obtain ⟨ℚ, hQ, g, s, hg, Y, T, hT⟩ := h.hom A hA
  obtain ⟨M', F, hF, h1⟩ := (h.ext hQ hg).exists_homModel fun α hα => by
    obtain ⟨β, hβ⟩ := M.exists_emb_eq hα
    exact ⟨g.chkEmb β, by rw [hg.emb_chk, hβ]⟩
  exact ⟨M', _, _, M'.star_iff.2 ⟨h1 _ _ _ hT, hA⟩⟩

end HomModel

end DerivedModel
