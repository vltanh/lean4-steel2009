module

public import DerivedModel.Section3.ClosureHom
public import DerivedModel.Section3.ClosureWoodin
public import DerivedModel.Section6.Absorption
public import DerivedModel.Section7.Rstar

/-!
# The symmetric collapse over a small extension

A step of the claim in Case 1 of the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*: the
reals of a symmetric collapse over a small generic extension `V[g]` are the reals of a symmetric collapse
over `V`.

* `prodF` is the product of two forcing notions of `V`, and `prodGen` the generic filter on it that is
  given by a filter `g` and a filter that is generic over an extension that contains `g`.
* `exists_levy_value`: a generic filter on `Col(ω, <μ)` enumerates each ordinal below `μ`.
* `lemma7_4_case1_claim_collapse`: for `g` generic for a poset of size less than `l` and `J` generic over
  `V[g]` for `Col(ω, <l)`, some `V`-generic filter `H` on `Col(ω, <l)`, in an outer model, has the same
  sets in its models `V[H ↾ α]`, `α < l`, as `J` in the models `V[g][J ↾ α]`.
* `lemma7_4_case1_claim_Rstar`: the filters `H` and `J` have the same set `ℝ*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Products -/

section Product

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The product of two forcing notions. -/
noncomputable def prodF (ℙ ℚ : ForcingNotion V) : ForcingNotion V where
  P := prod ℙ.P ℚ.P
  R := sep (prod (prod ℙ.P ℚ.P) (prod ℙ.P ℚ.P)) fun w =>
    Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧ Le ℚ.P ℚ.R (psnd (pfst w)) (psnd (psnd w))
  isPoset := by
    have hle : ∀ z w, Le (prod ℙ.P ℚ.P) (sep (prod (prod ℙ.P ℚ.P) (prod ℙ.P ℚ.P)) fun w =>
        Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧ Le ℚ.P ℚ.R (psnd (pfst w)) (psnd (psnd w))) z w ↔
        z ∈ prod ℙ.P ℚ.P ∧ w ∈ prod ℙ.P ℚ.P ∧ Le ℙ.P ℙ.R (pfst z) (pfst w) ∧
          Le ℚ.P ℚ.R (psnd z) (psnd w) := fun z w => by
      refine and_congr_right fun hz => and_congr_right fun hw => ?_
      rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
      exact and_iff_right ⟨hz, hw⟩
    refine ⟨?_, fun z hz => (hle _ _).2 ⟨hz, hz, ?_⟩, fun z w v h h' => ?_⟩
    · obtain ⟨p, hp⟩ := ℙ.isPoset.1
      obtain ⟨q, hq⟩ := ℚ.isPoset.1
      exact ⟨_, opair_mem_prod.2 ⟨hp, hq⟩⟩
    · obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 hz
      rw [pfst_opair, psnd_opair]
      exact ⟨ℙ.isPoset.refl hp, ℚ.isPoset.refl hq⟩
    · obtain ⟨h1, -, h2, h3⟩ := (hle _ _).1 h
      obtain ⟨-, h4, h5, h6⟩ := (hle _ _).1 h'
      exact (hle _ _).2 ⟨h1, h4, ℙ.isPoset.trans h2 h5, ℚ.isPoset.trans h3 h6⟩

theorem prodF_R {ℙ ℚ : ForcingNotion V} : (prodF ℙ ℚ).R =
    sep (prod (prod ℙ.P ℚ.P) (prod ℙ.P ℚ.P)) fun w =>
      Le ℙ.P ℙ.R (pfst (pfst w)) (pfst (psnd w)) ∧ Le ℚ.P ℚ.R (psnd (pfst w)) (psnd (psnd w)) := rfl

theorem le_prodF {ℙ ℚ : ForcingNotion V} {p q p' q' : V} :
    Le (prodF ℙ ℚ).P (prodF ℙ ℚ).R (opair p q) (opair p' q') ↔ Le ℙ.P ℙ.R p p' ∧ Le ℚ.P ℚ.R q q' := by
  have h1 : opair (opair p q) (opair p' q') ∈ (prodF ℙ ℚ).R ↔
      (opair p q ∈ prod ℙ.P ℚ.P ∧ opair p' q' ∈ prod ℙ.P ℚ.P) ∧ Le ℙ.P ℙ.R p p' ∧
        Le ℚ.P ℚ.R q q' := by
    rw [prodF_R, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair, pfst_opair, psnd_opair]
  refine ⟨fun h => (h1.1 h.2.2).2, fun h => ?_⟩
  have h2 : opair p q ∈ prod ℙ.P ℚ.P := opair_mem_prod.2 ⟨h.1.1, h.2.1⟩
  have h3 : opair p' q' ∈ prod ℙ.P ℚ.P := opair_mem_prod.2 ⟨h.1.2.1, h.2.2.1⟩
  exact ⟨h2, h3, h1.2 ⟨⟨h2, h3⟩, h⟩⟩

/-- **The product lemma.** Let `s` be the image, in a model `M` that contains `V`, of a `V`-generic filter
`g` for `ℙ`, and let `h` be an `M`-generic filter for the forcing notion `ℚ` of `V`. The pairs of a
condition in `g` and a condition in `h` form a `V`-generic filter on the product. -/
noncomputable def prodGen {M : Type u} [L.Structure M] [IsZF M] {ℙ ℚ : ForcingNotion V}
    (g : Generic ℙ) (i : EndEmb V M) {s : M} (hs : IsImg i g s) {𝕊 : ForcingNotion M}
    (hP : 𝕊.P = i ℚ.P) (hR : 𝕊.R = i ℚ.R) (h : Generic 𝕊) : Generic (prodF ℙ ℚ) where
  carrier := {z | ∃ p q, z = opair p q ∧ p ∈ g ∧ i q ∈ h}
  mem_P := by
    rintro _ ⟨p, q, rfl, hp, hq⟩
    have := h.mem_P hq
    rw [hP, i.mem_iff] at this
    exact opair_mem_prod.2 ⟨g.mem_P hp, this⟩
  up := by
    rintro _ z ⟨p, q, rfl, hp, hq⟩ hle
    obtain ⟨p', q', -, -, rfl⟩ := mem_prod.1 (show z ∈ prod ℙ.P ℚ.P from hle.2.1)
    obtain ⟨h1, h2, h3, h4⟩ := le_prodF.1 hle
    refine ⟨p', q', rfl, g.up hp h1, h.up hq ?_⟩
    refine ⟨hP ▸ i.mem_iff.2 h2, hP ▸ i.mem_iff.2 h3, ?_⟩
    rw [hR, ← i.map_opair, i.mem_iff]
    exact h4
  dir := by
    rintro _ _ ⟨p, q, rfl, hp, hq⟩ ⟨p', q', rfl, hp', hq'⟩
    obtain ⟨r, hr, h1, h2⟩ := g.dir hp hp'
    obtain ⟨t, ht, h3, h4⟩ := h.dir hq hq'
    obtain ⟨t, ht', rfl⟩ := i.mem_map.1 (hP ▸ h.mem_P ht)
    have key : ∀ {w}, Le 𝕊.P 𝕊.R (i t) (i w) → Le ℚ.P ℚ.R t w := fun h5 => by
      obtain ⟨h6, h7, h8⟩ := h5
      rw [hP, i.mem_iff] at h6 h7
      rw [hR, ← i.map_opair, i.mem_iff] at h8
      exact ⟨h6, h7, h8⟩
    exact ⟨_, ⟨r, t, rfl, hr, ht⟩, le_prodF.2 ⟨h1, key h3⟩, le_prodF.2 ⟨h2, key h4⟩⟩
  meets D hD := by
    have hmem : ∀ y, y ∈ sep (i ℚ.P) (fun y => ∃ p, p ∈ s ∧ opair p y ∈ i D) ↔
        ∃ p q, p ∈ g ∧ opair p q ∈ D ∧ q ∈ ℚ.P ∧ y = i q := fun y => by
      rw [mem_sep]
      constructor
      · rintro ⟨h1, p, h2, h3⟩
        obtain ⟨q, hq, rfl⟩ := i.mem_map.1 h1
        obtain ⟨p, hp, rfl⟩ := (hs p).1 h2
        rw [← i.map_opair, i.mem_iff] at h3
        exact ⟨p, q, hp, h3, hq, rfl⟩
      · rintro ⟨p, q, hp, h1, hq, rfl⟩
        refine ⟨i.mem_iff.2 hq, i p, (hs _).2 ⟨p, hp, rfl⟩, ?_⟩
        rw [← i.map_opair, i.mem_iff]
        exact h1
    obtain ⟨y, hy, hyh⟩ := h.meets _ fun y hy => by
      obtain ⟨q, hq, rfl⟩ := i.mem_map.1 (hP ▸ hy)
      obtain ⟨p, hp, q', h1, h2⟩ := g.meets' (D := fun p => ∃ q', opair p q' ∈ D ∧ Le ℚ.P ℚ.R q' q)
        (by prove_def) fun p hp => by
          obtain ⟨d, hd, h1⟩ := hD (opair p q) (opair_mem_prod.2 ⟨hp, hq⟩)
          obtain ⟨p', q', -, -, rfl⟩ := mem_prod.1 (show d ∈ prod ℙ.P ℚ.P from h1.1)
          exact ⟨p', (le_prodF.1 h1).1, q', hd, (le_prodF.1 h1).2⟩
      refine ⟨i q', (hmem _).2 ⟨p, q', hp, h1, h2.1, rfl⟩, hP ▸ i.mem_iff.2 h2.1, hy, ?_⟩
      rw [hR, ← i.map_opair, i.mem_iff]
      exact h2.2.2
    obtain ⟨p, q, hp, h1, -, rfl⟩ := (hmem y).1 hy
    exact ⟨_, h1, p, q, rfl, hp, hyh⟩

/-- The image of the filter on the product, in a model `U` that contains `M`. -/
theorem isImg_prodGen {M U : Type u} [L.Structure M] [IsZF M] [L.Structure U] [IsZF U]
    {ℙ ℚ : ForcingNotion V} (g : Generic ℙ) (i : EndEmb V M) {s : M} (hs : IsImg i g s)
    {𝕊 : ForcingNotion M} (hP : 𝕊.P = i ℚ.P) (hR : 𝕊.R = i ℚ.R) (h : Generic 𝕊) (j : EndEmb M U)
    {t : U} (ht : IsImg j h t) :
    IsImg (j.comp i) (prodGen g i hs hP hR h) (prod (j s) t) := fun u => by
  rw [mem_prod]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨a, ha', rfl⟩ := j.mem_map.1 ha
    obtain ⟨p, hp, rfl⟩ := (hs a).1 ha'
    obtain ⟨b, hb', rfl⟩ := (ht b).1 hb
    obtain ⟨q, -, rfl⟩ := i.mem_map.1 (hP ▸ h.mem_P hb')
    exact ⟨_, ⟨p, q, rfl, hp, hb'⟩, by rw [EndEmb.comp_apply, i.map_opair, j.map_opair]⟩
  · rintro ⟨_, ⟨p, q, rfl, hp, hq⟩, rfl⟩
    exact ⟨_, _, j.mem_iff.2 ((hs _).2 ⟨p, hp, rfl⟩), (ht _).2 ⟨_, hq, rfl⟩,
      by rw [EndEmb.comp_apply, i.map_opair, j.map_opair]⟩

/-! ### The values of a generic filter on a collapse -/

/-- A generic filter on `Col(ω, <μ)` gives an enumeration of each ordinal `β < μ`. -/
theorem exists_levy_value {μ β v : V} (hμ : IsOrd μ) (K : Generic (levyCol μ)) (hβ : β ∈ μ)
    (hv : v ∈ β) : ∃ i p, i ∈ (omega : V) ∧ p ∈ K ∧ opair (opair β i) v ∈ p := by
  obtain ⟨p, hp, i, hi, h⟩ := K.meets'
    (D := fun p => ∃ i, i ∈ (omega : V) ∧ opair (opair β i) v ∈ p) (by prove_def) fun p hp => by
      obtain ⟨m, hm, h1, -⟩ := Descent.exists_isGap (δ := μ) hp β
      have h2 := insert_mem_colP (δ := μ) hp hβ hm hv (hμ.trans hv hβ) h1
      exact ⟨_, le_colR.2 ⟨h2, hp, fun z hz => mem_union.2 (.inl hz)⟩, m, hm,
        mem_union.2 (.inr (by simp))⟩
  exact ⟨i, p, hi, hp, h⟩

/-- The value at `(β, i)` of the union of a generic filter on `Col(ω, <μ)`. -/
theorem app_sUnion_levy {U : Type u} [L.Structure U] [IsZF U] {e : EndEmb V U} {μ β v i p : V}
    {K : Generic (levyCol μ)} {s : U} (hs : IsImg e K s) (hp : p ∈ K)
    (h : opair (opair β i) v ∈ p) : app (sUnion s) (opair (e β) (e i)) = e v := by
  have key : ∀ y, opair (opair (e β) (e i)) y ∈ sUnion s ↔ y = e v := fun y => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨w, hw, h1⟩
      obtain ⟨q, hq, rfl⟩ := (hs w).1 hw
      obtain ⟨z, hz, h2⟩ := e.mem_map.1 h1
      obtain ⟨r, hr, h3, h4⟩ := K.dir hp hq
      rw [← e.map_opair] at h2
      obtain ⟨a, b, -, h5, h6⟩ := e.opair_mem.1 h1
      have h7 : z = opair a b := e.eq_iff.1 (by rw [← h2, e.map_opair a b, ← h5, ← h6, e.map_opair])
      have h8 : a = opair β i := e.eq_iff.1 (by rw [← h5, e.map_opair])
      subst h7 h8
      rw [h6, (mem_colP.1 (le_colR.1 h3).1).2.1 _ _ _ ((le_colR.1 h4).2.2 _ hz)
        ((le_colR.1 h3).2.2 _ h)]
    · rintro rfl
      exact ⟨e p, (hs _).2 ⟨p, hp, rfl⟩, by rw [← e.map_opair, ← e.map_opair]; exact e.mem_iff.2 h⟩
  have hmem : ∀ y, y ∈ sep (ran (sUnion s)) (fun y => opair (opair (e β) (e i)) y ∈ sUnion s) ↔
      y = e v := fun y => by
    rw [mem_sep]
    exact ⟨fun hy => (key y).1 hy.2, fun hy => ⟨mem_ran.2 ⟨_, (key y).2 hy⟩, (key y).2 hy⟩⟩
  refine SetModel.ext fun y => ?_
  rw [app, mem_sUnion]
  exact ⟨fun ⟨w, hw, h1⟩ => (hmem w).1 hw ▸ h1, fun h1 => ⟨_, (hmem _).2 rfl, h1⟩⟩

end Product

/-! ### The collapse -/

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- **The claim in Case 1 of Lemma 7.4: the symmetric collapse over `V[g]`.** Let `g` be `V`-generic for a
poset of size less than `l`, and `J` a `V[g]`-generic filter on `Col(ω, <l)`. In a generic extension of
`V[g][J]` there is a `V`-generic filter `H` on `Col(ω, <l)` such that the sets that belong to some
`V[H ↾ α]`, `α < l`, are the sets that belong to some `V[g][J ↾ α]`, `α < l`. It follows that
`ℝ*_H = ℝ*_J` (`lemma7_4_case1_claim_Rstar`).

Departure from the paper: the paper refers to Lemma 7.5 here. Lemma 7.5 is about a countable transitive
set `N`, and `V[g]` is an extension of the whole universe. So the construction of that lemma is used in
the form for external generic filters, `IsChain.exists_collapse`, with the chain of the filters
`g × (J ↾ α_n)` for a sequence `⟨α_n⟩` that is cofinal in `l`. -/
theorem lemma7_4_case1_claim_collapse (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l)
    (g : Generic ℙ) (J : Generic (levyCol (g.chkEmb l))) :
    ∃ (ℍ : ForcingNotion J.Ext) (K : Generic ℍ) (H : Generic (levyCol l)) (S : K.Ext),
      IsImg (K.chkEmb.comp (J.chkEmb.comp g.chkEmb)) H S ∧ ∀ y : K.Ext,
        (∃ α, α ∈ l ∧ InExt (K.chkEmb.comp (J.chkEmb.comp g.chkEmb))
          (S ∩ K.chkEmb (J.chkEmb (g.chkEmb (colP α)))) y) ↔
        ∃ α, α ∈ l ∧ ∃ x, InExt J.chkEmb (gRestr J (g.chkEmb α)) x ∧ y = K.chkEmb x := by
  have hlO := hl.1.1
  have hω := hl.omega_mem
  have hs : ∀ α, α ∈ l → SizeLt (Vs α) l := fun α hα => by
    obtain ⟨δ, h1, h2, h3⟩ := hl.2 α hα
    obtain ⟨β, hβ, h4⟩ := h3.1.sizeLt_Vs h2
    exact ⟨β, hlO.trans hβ h1, h4⟩
  -- a copy of the poset in `V_l`
  obtain ⟨α₀, hα₀, h0⟩ := hℙ
  obtain ⟨ℙ', g', ε, hP', hR', hε⟩ := exists_small_copy h0 g
  let s : g.Ext := ε g'.gen
  have hsI : IsImg g.chkEmb g' s := fun u => by
    constructor
    · intro hu
      obtain ⟨w, hw, rfl⟩ := (equivEmb ε).mem_map.1 hu
      obtain ⟨p, hp, rfl⟩ := g'.mem_gen.1 hw
      exact ⟨p, hp, hε p⟩
    · rintro ⟨p, hp, rfl⟩
      rw [← hε]
      exact (equivEmb ε).mem_iff.2 (g'.chk_mem_gen.2 hp)
  have hsV : ∀ t : g.Ext, ∃ a, t = ev s (g.chkEmb a) := fun t => by
    obtain ⟨t, rfl⟩ := ε.surjective t
    obtain ⟨a, rfl⟩ := g'.val_surjective t
    refine ⟨a, ?_⟩
    rw [← hε, ← g'.ev_gen a]
    exact (equivEmb ε).map_ev _ _
  let i₁ : EndEmb V J.Ext := J.chkEmb.comp g.chkEmb
  -- an extension in which the dense sets and `l` are countable
  obtain ⟨κ, hκ, hcκ, -⟩ := exists_card (i₁ (power (colP l) ∪ l))
  obtain ⟨K, -⟩ := exists_generic (levyCol (succ κ)) (empty_mem_colP (succ κ))
  let i : EndEmb V K.Ext := K.chkEmb.comp i₁
  have hct : ∀ {a : V}, a ⊆ power (colP l) ∪ l → i a ≼ᶜ omega := fun {a} ha => by
    have h1 : K.chkEmb κ ≼ᶜ omega := by
      refine leC_of_surj_ord isOrd_omega (F := fun j => app (sUnion K.gen) (opair (K.chkEmb κ) j))
        fun b hb => ?_
      obtain ⟨v, hv, rfl⟩ := K.chkEmb.mem_map.1 hb
      obtain ⟨j, p, hj, hp, h2⟩ := exists_levy_value hκ.1.succ K (mem_succ.2 (.inr rfl)) hv
      exact ⟨K.chkEmb j, K.chkEmb.mem_omega_iff.2 hj,
        app_sUnion_levy (fun u => by rw [K.mem_gen]; rfl) hp h2⟩
    exact ((leC_of_subset (i.subset_iff.2 ha)).trans (K.chkEmb.leC hcκ)).trans h1
  -- a cofinal sequence of type `ω`
  have hilim : IsLim (i l) := i.isLim_iff.2 hl.1
  obtain ⟨d, hd, hd'⟩ : ∃ d : K.Ext, (∀ n, n ∈ (omega : K.Ext) → app d n ∈ i l) ∧
      ∀ b, b ∈ i l → ∃ n, n ∈ (omega : K.Ext) ∧ app d n = b := by
    obtain ⟨d, h1, h2⟩ := exists_isEnumOf (hct fun z hz => mem_union.2 (.inr hz)) hilim.2.1
    exact ⟨d, fun n hn => h1.app_mem hn, h2⟩
  obtain ⟨a, -, ha0, haS⟩ := exists_rec_omega (∅ : K.Ext) (T := fun n x => succ (x ∪ app d n))
    (by prove_def)
  have hal : ∀ n, n ∈ (omega : K.Ext) → app a n ∈ i l := fun n hn =>
    omega_induction (P := fun n => app a n ∈ i l) (by prove_def) (by rw [ha0]; exact empty_mem_lim hilim)
      (fun n hn ih => by
        rw [haS n hn]; exact hilim.2.2 _ (hilim.1.union_mem ih (hd n hn))) hn
  have hal' : ∀ n, n ∈ (omega : K.Ext) → ∃ α, α ∈ l ∧ app a n = i α := fun n hn => by
    obtain ⟨α, hα, h⟩ := i.mem_map.1 (hal n hn); exact ⟨α, hα, h⟩
  have hcof : ∀ α, α ∈ l → ∃ n, n ∈ (omega : K.Ext) ∧ ∃ α', α' ∈ l ∧ α ∈ α' ∧ app a n = i α' :=
    fun α hα => by
      obtain ⟨n, hn, h⟩ := hd' _ (i.mem_iff.2 hα)
      obtain ⟨α', hα', h1⟩ := hal' _ (succ_mem_omega hn)
      refine ⟨_, succ_mem_omega hn, α', hα', i.mem_iff.1 ?_, h1⟩
      rw [← h1, haS n hn, h]
      have h2 := hilim.1.mem (hal n hn)
      have h3 : IsOrd (i α) := hilim.1.mem (i.mem_iff.2 hα)
      exact (h3.mem_succ_iff (h2.union h3)).2 fun z hz => mem_union.2 (.inr hz)
  -- the restrictions of `J`
  have hres : ∀ α, α ∈ l → ∃ k : Generic (levyCol (g.chkEmb α)), IsRestr J k := fun α hα =>
    exists_isRestr J (g.chkEmb.isOrd_iff.2 (hlO.mem hα)) (g.chkEmb.subset_iff.2 (hlO.1 _ hα))
  let σ : K.Ext := K.chkEmb (J.chkEmb s)
  let Γ : V → K.Ext := fun α => K.chkEmb (gRestr J (g.chkEmb α))
  let G : K.Ext := lam omega fun n => prod σ (K.chkEmb J.gen ∩ colP (app a n))
  have hG : ∀ n α, n ∈ (omega : K.Ext) → app a n = i α → app G n = prod σ (Γ α) := fun n α hn h => by
    rw [app_lam hn, h]
    change _ = prod σ (K.chkEmb (J.gen ∩ J.chkEmb (colP (g.chkEmb α))))
    rw [K.chkEmb.map_inter, J.chkEmb.map_colP, K.chkEmb.map_colP]; rfl
  have hΓ : ∀ {α} {k : Generic (levyCol (g.chkEmb α))}, IsRestr J k →
      IsImg (K.chkEmb.comp J.chkEmb) k (Γ α) := fun {α k} hk u => by
    constructor
    · intro hu
      obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hu
      obtain ⟨p, hp, rfl⟩ := (hk w).1 hw
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact K.chkEmb.mem_iff.2 ((hk _).2 ⟨p, hp, rfl⟩)
  have himg : ∀ {α} {k : Generic (levyCol (g.chkEmb α))}, IsRestr J k →
      ∃ k' : Generic (prodF ℙ' (levyCol α)), IsImg i k' (prod σ (Γ α)) := fun {α k} hk =>
    ⟨_, isImg_prodGen (ℚ := levyCol α) g' g.chkEmb hsI (g.chkEmb.map_colP α).symm
      (g.chkEmb.map_colR α).symm k (K.chkEmb.comp J.chkEmb) (hΓ hk)⟩
  -- the coordinates of the filters of the chain
  obtain ⟨p₀, hp₀⟩ := g'.exists_mem
  have hdom : ∀ {α}, α ∈ l → dom (prod σ (Γ α)) = σ := fun {α} hα => by
    obtain ⟨k, hk⟩ := hres α hα
    obtain ⟨q, hq⟩ := k.exists_mem
    refine SetModel.ext fun u => ?_
    rw [mem_dom]
    exact ⟨fun ⟨b, h⟩ => (opair_mem_prod.1 h).1, fun h => ⟨_, opair_mem_prod.2 ⟨h, (hΓ hk _).2 ⟨q, hq, rfl⟩⟩⟩⟩
  have hran : ∀ α, ran (prod σ (Γ α)) = Γ α := fun α => by
    refine SetModel.ext fun u => ?_
    rw [mem_ran]
    exact ⟨fun ⟨b, h⟩ => (opair_mem_prod.1 h).2, fun h => ⟨_, opair_mem_prod.2
      ⟨K.chkEmb.mem_iff.2 (J.chkEmb.mem_iff.2 ((hsI _).2 ⟨p₀, hp₀, rfl⟩)), h⟩⟩⟩
  have hchain : IsChain i l G := by
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun η hη => ?_⟩
    · obtain ⟨α, hα, h⟩ := hal' n hn
      obtain ⟨k, hk⟩ := hres α hα
      obtain ⟨k', hk'⟩ := himg hk
      have h1 : (prodF ℙ' (levyCol α)).P ∈ Vs l := prod_mem_Vs hl.1
        (isTrans_mem_Vs hl.1 hP' (ord_mem_Vs hl.1 hα₀)) (colP_mem_Vs hl.1 hω hα)
      refine ⟨prodF ℙ' (levyCol α), h1, isTrans_mem_Vs hl.1 (fun z hz => ?_) (prod_mem_Vs hl.1 h1 h1),
        k', by rw [hG n α hn h]; exact hk'⟩
      rw [prodF_R, mem_sep] at hz
      exact hz.1
    · obtain ⟨α, hα, h⟩ := hal' n hn
      obtain ⟨β, hβ, h'⟩ := hal' _ (succ_mem_omega hn)
      obtain ⟨k, hk⟩ := hres β hβ
      obtain ⟨k', hk'⟩ := himg hk
      have hαβ : α ⊆ β := by
        refine i.subset_iff.1 fun z hz => ?_
        rw [← h', haS n hn, h]
        exact mem_succ.2 (.inl (mem_union.2 (.inl hz)))
      obtain ⟨b, hb⟩ := IsImg.inExt_inter hk' (prod ℙ'.P (colP α))
      refine ⟨b, ?_⟩
      rw [hG n α hn h, hG _ β (succ_mem_omega hn) h', ← hb]
      refine SetModel.ext fun u => ?_
      rw [mem_inter, i.map_prod, mem_prod, mem_prod, mem_prod]
      constructor
      · rintro ⟨x, y, hx, hy, rfl⟩
        refine ⟨⟨x, y, hx, ?_, rfl⟩, x, y, ?_, ?_, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hy
          refine K.chkEmb.mem_iff.2 (mem_inter.2 ⟨(mem_inter.1 hw).1, ?_⟩)
          exact J.chkEmb.subset_iff.2 (colP_mono (g.chkEmb.subset_iff.2 hαβ)) _ (mem_inter.1 hw).2
        · obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hx
          obtain ⟨w', hw', rfl⟩ := J.chkEmb.mem_map.1 hw
          obtain ⟨p, hp, rfl⟩ := (hsI w').1 hw'
          exact i.mem_iff.2 (g'.mem_P hp)
        · obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hy
          have := K.chkEmb.mem_iff.2 (mem_inter.1 hw).2
          rwa [← g.chkEmb.map_colP] at this
      · rintro ⟨⟨x, y, hx, hy, rfl⟩, x', y', -, hy', h1⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
        refine ⟨x, y, hx, ?_, rfl⟩
        obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hy
        refine K.chkEmb.mem_iff.2 (mem_inter.2 ⟨(mem_inter.1 hw).1, ?_⟩)
        rw [← g.chkEmb.map_colP]
        exact K.chkEmb.mem_iff.1 hy'
    · -- a level of `V` is enumerated along an ordinal `β`, and `J` enumerates `β`
      obtain ⟨β, f, hβ, hf⟩ := exists_enum_ord hl.1 hs (Vs_mem_Vs hl.1 hη)
      obtain ⟨n, hn, α, hα, hβα, h⟩ := hcof β hβ
      obtain ⟨k, hk⟩ := hres α hα
      obtain ⟨k', hk'⟩ := himg hk
      let Y : k'.Ext := lam omega fun j => app (k'.chkEmb f) (app (sUnion (ran k'.gen))
        (opair (k'.chkEmb β) j))
      obtain ⟨b, hb⟩ := (IsImg.inExt_iff hk').2 ⟨Y, rfl⟩
      refine ⟨n, hn, b, fun x hx => ?_⟩
      obtain ⟨x', hx', rfl⟩ := i.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := hf x' hx'
      obtain ⟨j, p, hj, hp, h1⟩ := exists_levy_value (g.chkEmb.isOrd_iff.2 (hlO.mem hα)) k (g.chkEmb.mem_iff.2 hβα)
        (g.chkEmb.mem_iff.2 hv)
      have h2 := app_sUnion_levy (hΓ hk) hp h1
      refine ⟨K.chkEmb (J.chkEmb j), K.chkEmb.mem_omega_iff.2 (J.chkEmb.mem_omega_iff.2 hj), ?_⟩
      obtain ⟨j', hj', hjj⟩ := (IsImg.emb hk').exists_omega
        (K.chkEmb.mem_omega_iff.2 (J.chkEmb.mem_omega_iff.2 hj))
      rw [hG n α hn h, ← hb, hjj, ← (IsImg.emb hk').map_app, app_lam hj', (IsImg.emb hk').map_app,
        (IsImg.emb hk').map_app, (IsImg.emb hk').map_sUnion, (IsImg.emb hk').map_ran,
        (IsImg.emb hk').map_opair, IsImg.emb_gen hk', IsImg.emb_chk hk', IsImg.emb_chk hk', hran, ← hjj,
        i.map_app]
      exact congrArg _ h2
  obtain ⟨H, S, hS, -, hHS⟩ := hchain.exists_collapse hl.1 hω hs
    (hct fun z hz => mem_union.2 (.inl hz)) (empty_mem_colP l)
  refine ⟨_, K, H, S, hS, fun y => (hHS y).symm.trans ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn, b, rfl⟩
    obtain ⟨α, hα, h⟩ := hal' n hn
    obtain ⟨k, hk⟩ := hres α hα
    refine ⟨α, hα, ev (prod (J.chkEmb s) (gRestr J (g.chkEmb α))) (i₁ b), (IsImg.inExt_iff hk).2
      ⟨ev (prod (k.chkEmb s) k.gen) (k.chkEmb (g.chkEmb b)), ?_⟩, ?_⟩
    · rw [(IsImg.emb hk).map_ev, (IsImg.emb hk).map_prod, IsImg.emb_gen hk, IsImg.emb_chk hk,
        IsImg.emb_chk hk]; rfl
    · rw [hG n α hn h, K.chkEmb.map_ev, K.chkEmb.map_prod]; rfl
  · rintro ⟨α, hα, x, ⟨t, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := hsV t
    obtain ⟨n, hn, β, hβ, hαβ, h⟩ := hcof α hα
    obtain ⟨k, hk⟩ := hres β hβ
    obtain ⟨k', hk'⟩ := himg hk
    refine ⟨n, hn, ?_⟩
    rw [hG n β hn h]
    refine (IsImg.inExt_iff hk').2 ⟨ev (ran k'.gen ∩ k'.chkEmb (colP α))
      (ev (dom k'.gen) (k'.chkEmb t)), ?_⟩
    rw [(IsImg.emb hk').map_ev, (IsImg.emb hk').map_ev, (IsImg.emb hk').map_inter,
      (IsImg.emb hk').map_ran, (IsImg.emb hk').map_dom, IsImg.emb_gen hk', IsImg.emb_chk hk',
      IsImg.emb_chk hk', hran, hdom hβ, K.chkEmb.map_ev, J.chkEmb.map_ev, K.chkEmb.map_ev]
    refine congrArg₂ ev ?_ rfl
    refine SetModel.ext fun u => ?_
    have h3 : i (colP α) = K.chkEmb (J.chkEmb (colP (g.chkEmb α))) := by
      rw [← g.chkEmb.map_colP]; rfl
    rw [mem_inter, h3]
    constructor
    · intro hu
      obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hu
      refine ⟨K.chkEmb.mem_iff.2 (mem_inter.2 ⟨(mem_inter.1 hw).1, ?_⟩),
        K.chkEmb.mem_iff.2 (mem_inter.1 hw).2⟩
      exact J.chkEmb.subset_iff.2 (colP_mono (g.chkEmb.subset_iff.2 ((hlO.mem hβ).1 _ hαβ))) _
        (mem_inter.1 hw).2
    · rintro ⟨hu, hu'⟩
      obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hu
      exact K.chkEmb.mem_iff.2 (mem_inter.2 ⟨(mem_inter.1 hw).1, K.chkEmb.mem_iff.1 hu'⟩)

omit [Countable V] in
/-- **The claim in Case 1 of Lemma 7.4: the reals.** Filters `H` over `V` and `J` over `V[g]` as in
`lemma7_4_case1_claim_collapse` have the same set `ℝ*`. -/
theorem lemma7_4_case1_claim_Rstar (hl : IsOrd l) {ℙ : ForcingNotion V} {g : Generic ℙ}
    {J : Generic (levyCol (g.chkEmb l))} {ℍ : ForcingNotion J.Ext} {K : Generic ℍ}
    {H : Generic (levyCol l)} {S : K.Ext} (hS : IsImg (K.chkEmb.comp (J.chkEmb.comp g.chkEmb)) H S)
    (h : ∀ y : K.Ext, (∃ α, α ∈ l ∧ InExt (K.chkEmb.comp (J.chkEmb.comp g.chkEmb))
        (S ∩ K.chkEmb (J.chkEmb (g.chkEmb (colP α)))) y) ↔
      ∃ α, α ∈ l ∧ ∃ x, InExt J.chkEmb (gRestr J (g.chkEmb α)) x ∧ y = K.chkEmb x) :
    IsImg.emb hS (Rstar H) = K.chkEmb (Rstar J) := by
  let E := IsImg.emb hS
  have hE : ∀ α x, InExt H.chkEmb (gRestr H α) x ↔ InExt (K.chkEmb.comp (J.chkEmb.comp g.chkEmb))
      (S ∩ K.chkEmb (J.chkEmb (g.chkEmb (colP α)))) (E x) := fun α x => by
    refine exists_congr fun a => ?_
    have h1 : E (gRestr H α) = S ∩ K.chkEmb (J.chkEmb (g.chkEmb (colP α))) := by
      rw [gRestr, E.map_inter, IsImg.emb_gen hS, IsImg.emb_chk hS]; rfl
    rw [← E.eq_iff, E.map_ev, h1, IsImg.emb_chk hS]
  refine SetModel.ext fun u => ?_
  rw [E.mem_map, K.chkEmb.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, α, hα, h2⟩ := (mem_Rstar hl H).1 hx
    obtain ⟨β, hβ, y, h3, h4⟩ := (h _).1 ⟨α, hα, (hE α x).1 h2⟩
    refine ⟨y, (mem_Rstar (g.chkEmb.isOrd_iff.2 hl) J).2 ⟨?_, _, g.chkEmb.mem_iff.2 hβ, h3⟩, h4⟩
    rw [← K.chkEmb.mem_Rl_iff, ← h4]
    exact E.mem_Rl_iff.2 h1
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, β, hβ, h2⟩ := (mem_Rstar (g.chkEmb.isOrd_iff.2 hl) J).1 hy
    obtain ⟨β', hβ', rfl⟩ := g.chkEmb.mem_map.1 hβ
    obtain ⟨α, hα, a, h3⟩ := (h _).2 ⟨β', hβ', y, h2, rfl⟩
    have h4 : E (ev (gRestr H α) (H.chkEmb a)) = K.chkEmb y := by
      rw [E.map_ev, gRestr, E.map_inter, IsImg.emb_gen hS, IsImg.emb_chk hS, IsImg.emb_chk hS, h3]
      rfl
    refine ⟨_, (mem_Rstar hl H).2 ⟨?_, α, hα, a, rfl⟩, h4.symm⟩
    rw [← E.mem_Rl_iff, h4]
    exact K.chkEmb.mem_Rl_iff.2 h1

end DerivedModel
