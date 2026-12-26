module

public import DerivedModel.Section5.Defs
public import SetModel.Forcing.BethFixed
public import SetModel.Forcing.SymmetricChain
public import SetModel.Reflection.SymmetricLevel
public import SetModel.UniversallyBaire.CollapseReduction

/-!
# The hereditarily countable sets of a symmetric collapse

Let `e` be an end embedding of a countable model `W` of ZFC in a model `U`, `l` a beth fixed point of `W`
(`IsBeth`: the sets in `V_l` have size less than `l`), and `S ∈ U` the image of a `W`-generic filter on
`Col(ω, <l)`. The sets of `U` that belong to `W[S ↾ α]` are given by `InExt e (S ∩ e (colP α))`.

* `chkEmb_leC_omega`: the generic extension by `Col(ω, <β)` makes the ordinals below `β` countable.
* `HCExt e x y`: the set `y` is hereditarily countable in `W[x]`.
* `HCExt.mem_Vs`: if `x` is generic for a poset in `V_l`, then the hereditarily countable sets of `W[x]`
  belong to `V_l`.
* `exists_hcExt`: a set in `V_l ∩ W[S ↾ α]`, `α < l`, is hereditarily countable in `W[S ↾ β]` for some
  `β < l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The Levy collapse -/

section Levy

variable {W : Type u} [L.Structure W] [IsZF W] {β γ : W}

/-- The generic extension by `Col(ω, <β)` makes the ordinals below `β` countable. -/
theorem chkEmb_leC_omega (hβ : IsOrd β) (hγ : γ ∈ β) (K : Generic (levyCol β)) :
    K.chkEmb γ ≼ᶜ omega := by
  let i := K.chkEmb
  -- the union of the filter is a function
  have hu : ∀ {z v v' : W}, (∃ q, q ∈ K ∧ opair z v ∈ q) → (∃ q, q ∈ K ∧ opair z v' ∈ q) → v = v' := by
    rintro z v v' ⟨q, hq, h1⟩ ⟨q', hq', h2⟩
    obtain ⟨r, hr, h3, h4⟩ := K.dir hq hq'
    exact (mem_colP.1 (K.mem_P hr)).2.1 z v v' ((le_colR.1 h3).2.2 _ h1) ((le_colR.1 h4).2.2 _ h2)
  have hU : ∀ {a b : K.Ext}, opair a b ∈ sUnion K.gen ↔
      ∃ z v, a = i z ∧ b = i v ∧ ∃ q, q ∈ K ∧ opair z v ∈ q := fun {a b} => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨q', hq', h⟩
      obtain ⟨q, hq, rfl⟩ := K.mem_gen.1 hq'
      obtain ⟨z, v, h1, h2, h3⟩ := i.opair_mem.1 h
      exact ⟨z, v, h2, h3, q, hq, h1⟩
    · rintro ⟨z, v, rfl, rfl, q, hq, h⟩
      exact ⟨i q, K.chk_mem_gen.2 hq, i.opair_mem.2 ⟨z, v, h, rfl, rfl⟩⟩
  refine leC_of_surj_ord isOrd_omega (F := fun n => app (sUnion K.gen) (opair (i γ) n))
    fun b hb => ?_
  obtain ⟨v, hv, rfl⟩ := i.mem_map.1 hb
  obtain ⟨q, hq, n, hn, hqn⟩ :=
    K.meets' (D := fun q => ∃ n, n ∈ (omega : W) ∧ opair (opair γ n) v ∈ q) (by prove_def) fun q hq => by
      obtain ⟨m, hm⟩ := Descent.exists_isGap hq γ
      have h1 := insert_mem_colP hq hγ hm.1 hv (hβ.trans hv hγ) hm.2.1
      exact ⟨_, le_colR.2 ⟨h1, hq, fun z hz => mem_union.2 (.inl hz)⟩, m, hm.1,
        mem_union.2 (.inr (by simp))⟩
  refine ⟨i n, by rw [← i.map_omega]; exact i.mem_iff.2 hn, ext fun z => ?_⟩
  rw [mem_app]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨w, v', h1, rfl, h2⟩ := hU.1 hy
    rw [← i.map_opair, i.eq_iff] at h1
    obtain rfl := hu (h1 ▸ h2) ⟨q, hq, hqn⟩
    exact hz
  · exact fun hz => ⟨i v, hU.2 ⟨_, v, (i.map_opair _ _).symm, rfl, q, hq, hqn⟩, hz⟩

end Levy

/-! ### Beth fixed points -/

section Beth

variable {W : Type u} [L.Structure W]

/-- The ordinals below the rank of `b` are the ranks of the elements of its transitive closure. -/
theorem exists_rk_eq [IsZF W] (b : W) : ∀ ρ, ρ ∈ rk b → ∃ z, z ∈ tc b ∧ rk z = ρ := by
  refine mem_induction (P := fun b => ∀ ρ, ρ ∈ rk b → ∃ z, z ∈ tc b ∧ rk z = ρ) (by prove_def)
    (fun b ih ρ hρ => ?_) b
  obtain ⟨y, hy, h⟩ := mem_rk.1 hρ
  rcases mem_succ.1 h with h | rfl
  · obtain ⟨z, hz, h1⟩ := ih y hy ρ h
    exact ⟨z, mem_tc.2 (.inr ⟨y, hy, hz⟩), h1⟩
  · exact ⟨y, subset_tc b y hy, rfl⟩

variable [IsZFC W] {l α P a : W}

/-- For a beth fixed point `l` and `α < l`, the set `V_α` has size less than `l`. -/
theorem IsBeth.sizeLt_Vs (hb : IsBeth l) (hα : α ∈ l) : SizeLt (Vs α) l := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card (Vs α)
  refine (hκ.1.mem_or_subset hb.1.1).elim (fun h => ⟨κ, h, h1⟩) fun h => ?_
  exact (hb.2.2 _ (Vs_mem_Vs hb.1 hα) ((leC_of_subset h).trans h2)).elim

/-- An infinite cardinal `l > ω` such that `V_α` has size less than `l` for all `α < l` is a beth fixed
point. -/
theorem isBeth_of_sizeLt (hl : IsCard l) (hω : omega ∈ l) (h : ∀ α, α ∈ l → SizeLt (Vs α) l) :
    IsBeth l := by
  have hlO := hl.1
  have hlim : IsLim l := ⟨hlO, ⟨_, hω⟩, fun β hβ => by
    have hβO := hlO.mem hβ
    refine (hβO.succ.mem_or_subset hlO).resolve_right fun h1 => ?_
    -- `l = β + 1` injects into an infinite ordinal below `l`
    have hωβ : omega ⊆ β := (isOrd_omega.mem_succ_iff hβO).1 (h1 _ hω)
    have h2 : ∅ ∈ β := hωβ _ empty_mem_omega
    have h3 : succ ∅ ∈ β := hωβ _ (succ_mem_omega empty_mem_omega)
    exact hl.2 β hβ ((leC_of_subset h1).trans ((succ_leC_square h2 h3).trans
      (square_leC_ord hβO hωβ)))⟩
  refine ⟨hlim, hω, fun a ha h1 => ?_⟩
  obtain ⟨β, hβ, h2⟩ := mem_Vs'.1 ha
  obtain ⟨α, hα, h3⟩ := h β hβ
  exact hl.2 α hα ((h1.trans (leC_of_subset h2)).trans h3)

/-- The names for the sets of rank less than `α < l` form a set in `V_l`. -/
theorem IsBeth.nmL_mem (hb : IsBeth l) (hP : P ∈ Vs l) (hα : α ∈ l) : nmL P α ∈ Vs l := by
  have hlO := hb.1.1
  have hξ := hlO.union_mem ((mem_Vs hlO).1 hP) hα
  obtain ⟨κ, hκ, h1, h2⟩ := hb.exists_smallCard (Vs_mem_Vs hb.1 (hb.1.2.2 _ hξ))
  have hξO := hlO.mem hξ
  have h3 : rk P ∪ α ∈ κ := by
    refine (hξO.mem_or_subset hκ.isOrd).resolve_right fun h => ?_
    obtain ⟨γ, hγ, h4⟩ := h1
    refine hκ.1.isCard.2 γ hγ ((leC_of_subset fun z hz => ?_).trans h4)
    exact (mem_Vs hξO.succ).2 (by
      rw [rk_ord (hκ.isOrd.mem hz)]; exact mem_succ.2 (.inl (h z hz)))
  have h4 : ∀ {β}, IsOrd β → β ⊆ rk P ∪ α → β ∈ κ := fun hβ h =>
    hβ.mem_of_subset_of_mem hκ.isOrd h h3
  exact Vs_mono hκ.isOrd hlO h2 _ (SetModel.nmL_mem hκ.1
    ((mem_Vs hκ.isOrd).2 (h4 (isOrd_rk P) fun z hz => mem_union.2 (.inl hz)))
    (h4 (hlO.mem hα) fun z hz => mem_union.2 (.inr hz)))

end Beth

/-! ### Extensions as subsets of a model -/

section Ext

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {e : EndEmb W U}
  {ℚ : ForcingNotion W} {k : Generic ℚ} {x y f z : U} {N : U}

/-- The set `y` of `U` is hereditarily countable in the extension `W[x]`. -/
def HCExt (e : EndEmb W U) (x y : U) : Prop := InExt e x y ∧ ∃ f, InExt e x f ∧ IsInj f (tc y) omega

/-- Hereditary countability in `W[x]`, for the image `x` of a generic filter `k`, as a property of the
elements of the generic extension by `k`. -/
theorem hcExt_iff (h : IsImg e k x) : HCExt e x y ↔ ∃ b : k.Ext, y = h.emb b ∧ tc b ≼ᶜ omega := by
  constructor
  · rintro ⟨h1, f, h2, h3⟩
    obtain ⟨b, rfl⟩ := h.inExt_iff.1 h1
    obtain ⟨f, rfl⟩ := h.inExt_iff.1 h2
    exact ⟨b, rfl, f, h.emb.isInj_iff.1 (by rwa [h.emb.map_tc, h.emb.map_omega])⟩
  · rintro ⟨b, rfl, f, hf⟩
    refine ⟨h.inExt_iff.2 ⟨b, rfl⟩, h.emb f, h.inExt_iff.2 ⟨f, rfl⟩, ?_⟩
    rw [← h.emb.map_tc, ← h.emb.map_omega]; exact h.emb.isInj_iff.2 hf

/-- An extension is transitive. -/
theorem inExt_mem (h : IsImg e k x) (h1 : InExt e x y) (hz : z ∈ y) : InExt e x z := by
  obtain ⟨b, rfl⟩ := h.inExt_iff.1 h1
  obtain ⟨c, -, rfl⟩ := h.emb.mem_map.1 hz
  exact h.inExt_iff.2 ⟨c, rfl⟩

/-- An extension contains the transitive closures of its elements. -/
theorem inExt_tc (h : IsImg e k x) (h1 : InExt e x y) : InExt e x (tc y) := by
  obtain ⟨b, rfl⟩ := h.inExt_iff.1 h1
  exact h.inExt_iff.2 ⟨SetModel.tc b, (h.emb.map_tc b).symm⟩

/-- The generic filters over a transitive set `N` are the images of the external generic filters. -/
theorem isGenOver_iff (hN : ∀ x, x ∈ N ↔ ∃ w, x = e w) :
    IsGenOver N (e ℚ.P) (e ℚ.R) x ↔ ∃ k : Generic ℚ, IsImg e k x := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine e.genIn_iff.1 ⟨h1, fun p hp q hq => h2 p q hp hq, fun p hp q hq => h3 p q hp hq,
      fun D hD hd => ?_⟩
    obtain ⟨D, -, rfl⟩ := e.mem_map.1 hD
    exact h4 _ ((hN _).2 ⟨D, rfl⟩) hd
  · rintro ⟨k, hk⟩
    have h := e.genIn_iff.2 ⟨k, hk⟩
    refine ⟨h.1, fun p q hp hq => h.2.1 p hp q hq, fun p q hp hq => h.2.2.1 p hp q hq,
      fun D hD hd => ?_⟩
    obtain ⟨D, rfl⟩ := (hN _).1 hD
    obtain ⟨d, hd, h1⟩ := k.meets D fun p hp => by
      obtain ⟨d, hd, h1⟩ := hd (e p) (e.mem_iff.2 hp)
      obtain ⟨d, hd', rfl⟩ := e.mem_map.1 hd
      exact ⟨d, hd', e.le_iff.1 h1⟩
    exact ⟨e d, e.mem_iff.2 hd, (hk _).2 ⟨d, h1, rfl⟩⟩

omit [IsZF W] in
/-- The set `N[x]` of the values at `x` of the names in `N`, for the range `N` of `e`. -/
theorem mem_repl_ev (hN : ∀ x, x ∈ N ↔ ∃ w, x = e w) : y ∈ repl N (ev x) ↔ InExt e x y := by
  rw [mem_repl]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨w, rfl⟩ := (hN _).1 ht
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨e w, (hN _).2 ⟨w, rfl⟩, rfl⟩

end Ext

/-! ### Hereditarily countable sets -/

section Countable

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {e : EndEmb W U}
  {ℚ : ForcingNotion W} {k : Generic ℚ} {x y f z : U} {l α : W}

/-- If `x` is generic for a poset in `V_l`, then the hereditarily countable sets of `W[x]` belong to
`V_l`: the cardinal `l` is uncountable in `W[x]`. -/
theorem HCExt.mem_Vs [Countable W] (hl : IsBeth l) (hP : ℚ.P ∈ Vs l) (h : IsImg e k x)
    (hy : HCExt e x y) : y ∈ Vs (e l) := by
  obtain ⟨b, rfl, hb⟩ := (hcExt_iff h).1 hy
  have h1 := k.isBeth_chk hl hP fun α hα => IsBeth.nmL_mem hl hP hα
  rw [mem_Vs (e.isOrd_iff.2 hl.1.1), ← h.emb.map_rk, ← h.emb_chk, h.emb.mem_iff]
  refine ((isOrd_rk b).mem_or_subset h1.1.1).resolve_right fun h2 => ?_
  refine h1.2.2 omega (ord_mem_Vs h1.1 h1.2.1) (LeC.trans ?_ hb)
  refine leC_of_surj (F := rk) (fun ρ hρ => ?_) (by prove_def)
  exact exists_rk_eq b ρ (h2 ρ hρ)

variable {H : Generic (levyCol l)} {S : U}

/-- The restriction `S ↾ α` is the image of a generic filter on `Col(ω, <α)`. -/
theorem isImg_restrict (hl : IsOrd l) (hα : α ∈ l) (h : IsImg e H S) :
    ∃ k : Generic (levyCol α), IsImg e k (S ∩ e (colP α)) := by
  obtain ⟨k, hk⟩ := H.exists_restrict_levyCol hl hα
  refine ⟨k, fun u => ?_⟩
  rw [mem_inter, h u]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h3⟩; exact ⟨q, (hk q).2 ⟨hq, e.mem_iff.1 h3⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, ((hk q).1 hq).1, rfl⟩, e.mem_iff.2 ((hk q).1 hq).2⟩

/-- A set in `V_l` that belongs to `W[S ↾ α]` for some `α < l` is hereditarily countable in `W[S ↾ β]`
for some `β < l`. -/
theorem exists_hcExt (hl : IsBeth l) (h : IsImg e H S) (hα : α ∈ l)
    (hy : InExt e (S ∩ e (colP α)) y) (hyl : y ∈ Vs (e l)) :
    ∃ β, β ∈ l ∧ HCExt e (S ∩ e (colP β)) y := by
  have hlO := hl.1.1
  obtain ⟨k, hk⟩ := isImg_restrict hlO hα h
  obtain ⟨b, rfl⟩ := hk.inExt_iff.1 hy
  -- the elements of the transitive closure have names in a set in `V_l`
  rw [← hk.emb_chk, mem_Vs (hk.emb.isOrd_iff.2 (k.chkEmb.isOrd_iff.2 hlO)), ← hk.emb.map_rk,
    hk.emb.mem_iff, k.chkEmb.mem_map] at hyl
  obtain ⟨η, hη, hbη⟩ := hyl
  have hηO := hlO.mem hη
  have hP := colP_mem_Vs hl.1 hl.2.1 hα
  obtain ⟨γ, f, hγ, hf⟩ := exists_enum_ord hl.1 (fun _ => IsBeth.sizeLt_Vs hl) (IsBeth.nmL_mem hl hP hη)
  have hu := hlO.union_mem hα hγ
  have hβ := hl.1.2.2 _ hu
  have hβO := hlO.mem hβ
  have hαβ : α ⊆ succ (α ∪ γ) := fun z hz => mem_succ.2 (.inl (mem_union.2 (.inl hz)))
  have hγβ : γ ∈ succ (α ∪ γ) :=
    ((hlO.mem hγ).mem_succ_iff (hlO.mem hu)).2 fun z hz => mem_union.2 (.inr hz)
  obtain ⟨K, hK⟩ := isImg_restrict hlO hβ h
  have hx : InExt e (S ∩ e (colP (succ (α ∪ γ)))) (S ∩ e (colP α)) := by
    have h1 := hK.inExt_inter (colP α)
    rwa [show S ∩ e (colP (succ (α ∪ γ))) ∩ e (colP α) = S ∩ e (colP α) from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, e.subset_iff.2 (colP_mono hαβ) _ h.2⟩, h.2⟩⟩] at h1
  refine ⟨_, hβ, (hcExt_iff hK).2 ?_⟩
  obtain ⟨b', hb'⟩ := hK.inExt_iff.1 (hK.trans hx hy)
  obtain ⟨x', hx'⟩ := hK.inExt_iff.1 hx
  refine ⟨b', hb', LeC.trans ?_ (chkEmb_leC_omega hβO hγβ K)⟩
  refine leC_of_surj_ord (K.chkEmb.isOrd_iff.2 (hlO.mem hγ))
    (F := fun v => ev x' (app (K.chkEmb f) v)) fun z hz => ?_
  have h1 : hK.emb z ∈ hk.emb (SetModel.tc b) := by
    rw [hk.emb.map_tc, hb', ← hK.emb.map_tc]; exact hK.emb.mem_iff.2 hz
  obtain ⟨z₀, hz₀, h2⟩ := hk.emb.mem_map.1 h1
  obtain ⟨c, hc, rfl⟩ := k.exists_mem_nmL hηO (x := z₀) ((mem_Vs (k.chkEmb.isOrd_iff.2 hηO)).2
    (hbη ▸ rk_mem_of_mem_tc hz₀))
  obtain ⟨v, hv, rfl⟩ := hf c hc
  refine ⟨K.chkEmb v, K.chkEmb.mem_iff.2 hv, hK.emb.eq_iff.1 ?_⟩
  rw [h2, hk.emb_val, hx', ← K.chkEmb.map_app, hK.emb.map_ev, hK.emb_chk]

end Countable

end DerivedModel
