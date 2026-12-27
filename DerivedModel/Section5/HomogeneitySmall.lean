module

public import DerivedModel.Section2.MeasureLemmas

/-!
# Complete ultrafilters of a small generic extension

Let `V[G]` be an extension by a poset of size less than the cardinal `κ`.

* `IsMeasOn.isCM_self`: a `κ`-additive measure is closed under the intersections of the families that
  are indexed by elements of `V_κ`, for every ordinal `κ`.
* `IsMeasOn.exists_agree`: a function of `V[G]` on `I` with values in `V` agrees with a function of `V`
  on a set of measure one.
* `IsMeasOn.ustar_chk`: the filter `μ*` is a `κ`-additive measure in `V[G]`.
* `not_chk_leC`: the cardinal `κ` does not inject into the poset in `V[G]`.
* `IsMeasOn.exists_ground_subset`, `IsMeasOn.exists_ustar_eq`: every `κ`-additive measure of `V[G]` on a
  set of `V` is `μ*` for a measure `μ ∈ V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ I μ : V}

/-! ### Families indexed by elements of `V_κ` -/

theorem ult_univ_mem (h : IsUltOn I μ) : I ∈ μ := by
  refine (h.dich I (Subset.refl I)).resolve_right fun h1 => h.ne ?_
  rwa [show I \ I = ∅ from eq_empty_iff.2 fun z hz => (mem_sdiff.1 hz).2 (mem_sdiff.1 hz).1] at h1

/-- A `κ`-additive measure is closed under the intersections of the families that are indexed by
`V_α`, for `α < κ`. For a family that is indexed by the subsets of a set `X`, for which the
statement holds, almost all `i` that are missed by some member of the family are missed by the same
one, since `X` has only as many elements as the measure allows. -/
theorem IsMeasOn.inter_Vs (h : IsMeasOn κ I μ) (hκ : IsOrd κ) (α : V) : α ∈ κ →
    ∀ F, (∀ x, x ∈ Vs α → app F x ∈ μ) → sep I (fun u => ∀ x, x ∈ Vs α → u ∈ app F x) ∈ μ := by
  refine mem_induction (P := fun α => α ∈ κ → ∀ F, (∀ x, x ∈ Vs α → app F x ∈ μ) →
    sep I (fun u => ∀ x, x ∈ Vs α → u ∈ app F x) ∈ μ) (by prove_def) (fun α ih hα F hF => ?_) α
  have key : ∀ β, β ∈ α → sep I (fun u => ∀ x, x ⊆ Vs β → u ∈ app F x) ∈ μ := fun β hβ => by
    by_contra hcon
    have h1 := (ae_not_iff h.ult).2 hcon
    obtain ⟨g, -, hg⟩ := exists_fn (R := fun u x => (∃ y, y ⊆ Vs β ∧ u ∉ app F y) →
        x ⊆ Vs β ∧ u ∉ app F x) I fun u _ => by
      by_cases h2 : ∃ y, y ⊆ Vs β ∧ u ∉ app F y
      · obtain ⟨y, hy⟩ := h2; exact ⟨y, fun _ => hy⟩
      · exact ⟨∅, fun h3 => (h2 h3).elim⟩
    let s : V := sep (Vs β) fun ξ => sep I (fun u => ξ ∈ app g u) ∈ μ
    have hs : ∀ ξ, ξ ∈ s ↔ ξ ∈ Vs β ∧ sep I (fun u => ξ ∈ app g u) ∈ μ := fun ξ => mem_sep
    have hsβ : s ⊆ Vs β := fun ξ hξ => ((hs ξ).1 hξ).1
    have h2 := ih β hβ (hκ.trans hβ hα)
      (lam (Vs β) fun ξ => sep I fun u => ξ ∈ app g u ↔ ξ ∈ s) fun ξ hξ => by
        rw [app_lam hξ]
        by_cases h3 : sep I (fun u => ξ ∈ app g u) ∈ μ
        · exact ae_mono h.ult h3 fun u _ hu => iff_of_true hu ((hs ξ).2 ⟨hξ, h3⟩)
        · exact ae_mono h.ult ((ae_not_iff h.ult).2 h3) fun u _ hu =>
            iff_of_false hu fun h4 => h3 ((hs ξ).1 h4).2
    have h3 := hF s (mem_Vs'.2 ⟨β, hβ, hsβ⟩)
    obtain ⟨u, hu, ⟨h4, h5⟩, h6⟩ := ae_exists h.ult
      (ae_and h.ult (ae_and h.ult h1 h2) ((mem_iff_ae (h.ult.sub _ h3)).1 h3))
    push Not at h4
    obtain ⟨h7, h8⟩ := hg u hu h4
    refine h8 ?_
    rwa [show app g u = s from SetModel.ext fun ξ => ?_]
    constructor
    · intro hξ
      have h9 := h5 ξ (h7 ξ hξ)
      rw [app_lam (h7 ξ hξ)] at h9
      exact ((mem_sep).1 h9).2.1 hξ
    · intro hξ
      have h9 := h5 ξ (hsβ ξ hξ)
      rw [app_lam (hsβ ξ hξ)] at h9
      exact ((mem_sep).1 h9).2.2 hξ
  refine ae_mono h.ult (h.ae_ball hκ ⟨α, hα, .refl α⟩
    (P := fun β u => ∀ x, x ⊆ Vs β → u ∈ app F x) key) fun u _ hu x hx => ?_
  obtain ⟨β, hβ, h1⟩ := mem_Vs'.1 hx
  exact hu β hβ x h1

/-- A `κ`-additive measure is closed under the intersections of the families that are indexed by
elements of `V_κ`. -/
theorem IsMeasOn.isCM_self (h : IsMeasOn κ I μ) (hκ : IsOrd κ) : IsCM κ I μ := by
  have hinter : ∀ J F, J ∈ Vs κ → (∀ j, j ∈ J → app F j ∈ μ) →
      sep I (fun u => ∀ j, j ∈ J → u ∈ app F j) ∈ μ := fun J F hJ hF => by
    classical
    obtain ⟨α, hα, h1⟩ := mem_Vs'.1 hJ
    have hI : I ∈ μ := ult_univ_mem h.ult
    refine ae_mono h.ult (h.inter_Vs hκ α hα (lam (Vs α) fun x => if x ∈ J then app F x else I)
      fun x hx => ?_) fun u _ hu j hj => ?_
    · rw [app_lam hx]; split_ifs with h2
      exacts [hF x h2, hI]
    · have h2 := hu j (h1 j hj)
      rwa [app_lam (h1 j hj), ite_eq_left hj] at h2
  refine ⟨h.ult.sub, h.ult.up, hinter, fun J F hJ hF h1 => ?_⟩
  by_contra hcon
  push Not at hcon
  have h2 := hinter J (lam J fun j => I \ app F j) hJ fun j hj => by
    rw [app_lam hj]; exact (h.ult.dich _ (hF j hj)).resolve_left (hcon j hj)
  obtain ⟨u, -, ⟨j, hj, h3⟩, h4⟩ := ae_exists h.ult (ae_and h.ult h1 h2)
  have h5 := h4 j hj
  rw [app_lam hj] at h5
  exact (mem_sdiff.1 h5).2 h3

/-! ### The measures `μ*` -/

variable {ℙ : ForcingNotion V}

/-- A function of `V[G]` on `I` with values in `V` agrees with a function of `V` on a set of
measure one, for a `κ`-additive measure and a poset of size less than `κ`. -/
theorem IsMeasOn.exists_agree (h : IsMeasOn κ I μ) (hκ : IsOrd κ) (hP : SizeLt ℙ.P κ) (G : Generic ℙ)
    {f : G.Ext} (hf : ∀ u, u ∈ I → ∃ v, app f (G.chkEmb u) = G.chkEmb v) :
    ∃ Z f', Z ∈ μ ∧ ∀ u, u ∈ Z → app f (G.chkEmb u) = G.chkEmb (app f' u) := by
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := G.exists_decides f
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => DP.comp₃ hQ hf hg hh
  obtain ⟨p, hp, h1⟩ := G.meets' (D := fun p => sep I (fun u => ∃ v, Q p u v) ∈ μ ∨
      ∃ u, u ∈ I ∧ ∀ r, Le ℙ.P ℙ.R r p → ¬ ∃ v, Q r u v) (by prove_def) fun q hq => by
    by_cases h1 : ∃ u, u ∈ I ∧ ∀ r, Le ℙ.P ℙ.R r q → ¬ ∃ v, Q r u v
    · exact ⟨q, ℙ.isPoset.refl hq, .inr h1⟩
    · push Not at h1
      obtain ⟨r, hr, h2⟩ := h.ae_bex hκ (SizeLt.mono (y := ℙ.P) (leC_of_subset
          (x := sep ℙ.P fun r => Le ℙ.P ℙ.R r q) fun r hr => ((mem_sep).1 hr).1) hP)
        (P := fun r u => ∃ v, Q r u v) (ae_of_forall h.ult fun u hu => by
          obtain ⟨r, hr, h2⟩ := h1 u hu
          exact ⟨r, (mem_sep).2 ⟨hr.1, hr⟩, h2⟩)
      exact ⟨r, ((mem_sep).1 hr).2, .inl h2⟩
  have h2 : sep I (fun u => ∃ v, Q p u v) ∈ μ := h1.resolve_right fun ⟨u, hu, h2⟩ => by
    obtain ⟨v, hv⟩ := hf u hu
    obtain ⟨r, hr, h3⟩ := (hQ1 u v).2 hv
    obtain ⟨t, -, h4, h5⟩ := G.dir hr hp
    exact h2 t h5 ⟨v, hQ2 _ _ _ _ h3 h4⟩
  obtain ⟨f', -, hf'⟩ := exists_fn (R := fun u v => Q p u v) (sep I fun u => ∃ v, Q p u v)
    fun u hu => ((mem_sep).1 hu).2
  exact ⟨_, f', h2, fun u hu => (hQ1 _ _).1 ⟨p, hp, hf' u hu⟩⟩

theorem mem_ustar_chk {G : Generic ℙ} {A : G.Ext} :
    A ∈ ustar (G.chkEmb I) (G.chkEmb μ) ↔ A ⊆ G.chkEmb I ∧ ∃ B, B ∈ μ ∧ G.chkEmb B ⊆ A := by
  rw [mem_ustar]
  exact and_congr_right fun _ => G.chkEmb.exists_mem (P := fun B => B ⊆ A)

/-- The sets of `V` that belong to `μ*` are the elements of `μ`. -/
theorem chk_mem_ustar {G : Generic ℙ} (h : IsUltOn I μ) {A : V} :
    G.chkEmb A ∈ ustar (G.chkEmb I) (G.chkEmb μ) ↔ A ∈ μ := by
  rw [mem_ustar_chk, G.chkEmb.subset_iff]
  constructor
  · rintro ⟨hA, B, hB, hBA⟩; exact h.up B A hB (G.chkEmb.subset_iff.1 hBA) hA
  · exact fun hA => ⟨h.sub A hA, A, hA, Subset.refl _⟩

/-- **The measure `μ*`.** The sets that contain an element of `μ` form a `κ`-additive measure in
`V[G]`. A set `A` of `V[G]` is decided at almost all `i` by one condition, and a family of fewer than
`κ` sets of `V[G]` with elements of `μ` below them has fewer than `κ` candidates for these elements
in `V`. -/
theorem IsMeasOn.ustar_chk (h : IsMeasOn κ I μ) (hκ : IsOrd κ) (hP : SizeLt ℙ.P κ) (G : Generic ℙ) :
    IsMeasOn (G.chkEmb κ) (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) := by
  classical
  let i := G.chkEmb
  have hm : ∀ {A : G.Ext}, A ∈ ustar (i I) (i μ) ↔ A ⊆ i I ∧ ∃ B, B ∈ μ ∧ i B ⊆ A :=
    mem_ustar_chk
  refine ⟨⟨fun A hA => (hm.1 hA).1, fun A A' hA hAA hA' => ?_, fun A A' hA hA' => ?_,
    fun A hA => ?_, fun h0 => ?_⟩, fun F hF hFs => ?_⟩
  · obtain ⟨-, B, hB, hBA⟩ := hm.1 hA
    exact hm.2 ⟨hA', B, hB, Subset.trans hBA hAA⟩
  · obtain ⟨h1, B, hB, hBA⟩ := hm.1 hA
    obtain ⟨-, B', hB', hBA'⟩ := hm.1 hA'
    refine hm.2 ⟨fun z hz => h1 z (mem_inter.1 hz).1, B ∩ B', h.ult.inter _ _ hB hB', ?_⟩
    rw [i.map_inter]
    exact fun z hz => mem_inter.2 ⟨hBA z (mem_inter.1 hz).1, hBA' z (mem_inter.1 hz).2⟩
  · obtain ⟨Z, f, hZ, hf⟩ := h.exists_agree hκ hP G
      (f := lam (i I) fun u => if u ∈ A then succ ∅ else ∅) fun u hu => by
        rw [app_lam (i.mem_iff.2 hu)]
        split_ifs
        exacts [⟨succ ∅, by rw [G.chkEmb.map_succ, G.chkEmb.map_empty]⟩,
          ⟨∅, by rw [G.chkEmb.map_empty]⟩]
    have hf' : ∀ u, u ∈ Z → (i u ∈ A ↔ app f u = succ ∅) := fun u hu => by
      have h1 := hf u hu
      rw [app_lam (i.mem_iff.2 (h.ult.sub Z hZ u hu))] at h1
      rw [← i.eq_iff, show i (app f u) = _ from h1.symm, i.map_succ, i.map_empty]
      split_ifs with h2
      exacts [iff_of_true h2 rfl, iff_of_false h2 fun h3 => succ_ne_empty _ h3.symm]
    rcases em (sep I (fun u => app f u = succ ∅) ∈ μ) with h1 | h1
    · refine .inl (hm.2 ⟨hA, _, h.ult.inter _ _ hZ h1, i.forall_mem.2 fun u hu => ?_⟩)
      exact (hf' u (mem_inter.1 hu).1).2 ((mem_sep).1 (mem_inter.1 hu).2).2
    · refine .inr (hm.2 ⟨fun z hz => (mem_sdiff.1 hz).1, _,
        h.ult.inter _ _ hZ ((ae_not_iff h.ult).2 h1), i.forall_mem.2 fun u hu => ?_⟩)
      obtain ⟨h2, h3⟩ := (mem_sep).1 (mem_inter.1 hu).2
      exact mem_sdiff.2 ⟨i.mem_iff.2 h2, fun h4 => h3 ((hf' u (mem_inter.1 hu).1).1 h4)⟩
  · obtain ⟨-, B, hB, hB0⟩ := hm.1 h0
    rw [← i.map_empty, i.subset_iff] at hB0
    exact h.ult.ne (h.ult.up _ _ hB hB0 fun z hz => (notMem_empty z hz).elim)
  · obtain ⟨α', hα', g, hg, hinj⟩ := hFs
    obtain ⟨α, hα, rfl⟩ := i.mem_map.1 hα'
    -- elements of `μ` below the members of the family
    obtain ⟨b, -, hb⟩ := exists_fn (R := fun ξ B => B ∈ i μ ∧ ∀ A, A ∈ F → app g A = ξ → B ⊆ A)
        (i α) fun ξ _ => by
      by_cases h1 : ∃ A, A ∈ F ∧ app g A = ξ
      · obtain ⟨A, hA, rfl⟩ := h1
        obtain ⟨-, B, hB, hBA⟩ := mem_ustar.1 (hF A hA)
        exact ⟨B, hB, fun A' hA' h2 => hinj A' A hA' hA h2 ▸ hBA⟩
      · exact ⟨i I, i.mem_iff.2 (ult_univ_mem h.ult), fun A hA h2 => (h1 ⟨A, hA, h2⟩).elim⟩
    obtain ⟨Q, hQ, hQ1, -⟩ := G.exists_decides b
    have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
        DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
      fun hf hg hh => DP.comp₃ hQ hf hg hh
    obtain ⟨H, -, hH⟩ := exists_fn (R := fun z B => B ∈ μ ∧
        ((∃ B, B ∈ μ ∧ Q (pfst z) (psnd z) B) → Q (pfst z) (psnd z) B)) (prod ℙ.P α) fun z _ => by
      by_cases h1 : ∃ B, B ∈ μ ∧ Q (pfst z) (psnd z) B
      · obtain ⟨B, hB, h2⟩ := h1; exact ⟨B, hB, fun _ => h2⟩
      · exact ⟨I, ult_univ_mem h.ult, fun h2 => (h1 h2).elim⟩
    have hE := h.ae_ball hκ hP (P := fun p u => ∀ ξ, ξ ∈ α → u ∈ app H (opair p ξ)) fun p hp =>
      h.ae_ball hκ ⟨α, hα, .refl α⟩ (P := fun ξ u => u ∈ app H (opair p ξ)) fun ξ hξ => by
        have h1 := (hH _ (opair_mem_prod.2 ⟨hp, hξ⟩)).1
        exact (mem_iff_ae (h.ult.sub _ h1)).1 h1
    refine hm.2 ⟨fun z hz => ((mem_sep).1 hz).1, _, hE, i.forall_mem.2 fun u hu => ?_⟩
    obtain ⟨huI, hu⟩ := (mem_sep).1 hu
    refine (mem_sep).2 ⟨i.mem_iff.2 huI, fun A hA => ?_⟩
    obtain ⟨ξ, hξ, h1⟩ := i.mem_map.1 (hg.app_mem hA)
    obtain ⟨h2, h3⟩ := hb _ (hg.app_mem hA)
    obtain ⟨B, hB, h4⟩ := i.mem_map.1 h2
    rw [h1] at h4
    obtain ⟨p, hp, h5⟩ := (hQ1 ξ B).2 h4
    have h6 := (hH _ (opair_mem_prod.2 ⟨G.mem_P hp, hξ⟩)).2 (by
      rw [pfst_opair, psnd_opair]; exact ⟨B, hB, h5⟩)
    rw [pfst_opair, psnd_opair] at h6
    have h7 := (hQ1 ξ _).1 ⟨p, hp, h6⟩
    refine h3 A hA rfl _ ?_
    rw [h1, show app b (i ξ) = _ from h7]
    exact i.mem_iff.2 (hu p (G.mem_P hp) ξ hξ)

/-! ### Cardinals above the size of the poset -/

/-- A natural number is a cardinal. -/
theorem not_succ_leC {c : V} (hc : c ∈ (omega : V)) : ¬ succ c ≼ᶜ c := by
  refine omega_induction (P := fun c => ¬ succ c ≼ᶜ c) (by prove_def) ?_ (fun c hc ih h => ih ?_) hc
  · rintro ⟨f, hf, -⟩
    exact notMem_empty _ (hf.app_mem (mem_succ.2 (.inr rfl)))
  · classical
    obtain ⟨f, hf, hinj⟩ := h
    have hl : succ c ∈ succ (succ c) := mem_succ.2 (.inr rfl)
    have hs : ∀ {a}, a ∈ succ c → a ∈ succ (succ c) := fun h => mem_succ.2 (.inl h)
    have hne : ∀ {a}, a ∈ succ c → app f a ≠ app f (succ c) := fun {a} ha h1 =>
      mem_irrefl _ (hinj _ _ (hs ha) hl h1 ▸ ha)
    -- the value `c` is replaced by the value at the last argument
    refine leC_of (F := fun a => if app f a = c then app f (succ c) else app f a)
      (fun a ha => ?_) fun a b ha hb h1 => ?_
    · split_ifs with h1
      · exact (mem_succ.1 (hf.app_mem hl)).resolve_right fun h2 => hne ha (h1.trans h2.symm)
      · exact (mem_succ.1 (hf.app_mem (hs ha))).resolve_right h1
    · split_ifs at h1 with h2 h3 h3
      · exact hinj a b (hs ha) (hs hb) (h2.trans h3.symm)
      · exact (hne hb h1.symm).elim
      · exact (hne ha h1).elim
      · exact hinj a b (hs ha) (hs hb) h1

/-- A cardinal larger than the size of the poset does not inject into the poset in `V[G]`. -/
theorem not_chk_leC (hκ : IsCard κ) (hP : SizeLt ℙ.P κ) (G : Generic ℙ) :
    ¬ G.chkEmb κ ≼ᶜ G.chkEmb ℙ.P := by
  intro h
  let i := G.chkEmb
  obtain ⟨c, hc, h1, h2⟩ := exists_card ℙ.P
  have hcκ : c ∈ κ := by
    obtain ⟨α, hα, h3⟩ := hP
    rcases (hκ.1.mem hα).mem_or_subset hc.1 with h4 | h4
    · exact (hc.2 α h4 (h2.trans h3)).elim
    · exact hc.1.mem_of_subset_of_mem hκ.1 h4 hα
  have h3 : i κ ≼ᶜ i c := h.trans (i.leC h1)
  rcases hc.1.mem_or_subset isOrd_omega with h4 | h4
  · have h5 : succ c ⊆ κ := fun z hz => (mem_succ.1 hz).elim (hκ.1.trans · hcκ) (· ▸ hcκ)
    have h6 := (leC_of_subset (i.subset_iff.2 h5)).trans h3
    rw [i.map_succ] at h6
    exact not_succ_leC (i.mem_omega_iff.2 h4) h6
  · obtain ⟨χ, hχ, h5⟩ := exists_succCard (leC_of_subset h4)
    have hcχ : c ∈ χ := (h5 c).2 ⟨hc.1, .refl c⟩
    have hχκ : χ ⊆ κ := (hκ.1.mem_or_subset hχ.isOrd).resolve_left fun h6 =>
      hκ.2 c hcκ ((h5 κ).1 h6).2
    exact (G.smallCard_chk hχ ⟨c, hcχ, h1⟩).1.isCard.2 _ (i.mem_iff.2 hcχ)
      ((leC_of_subset (i.subset_iff.2 hχκ)).trans h3)

/-! ### The measures of the extension come from the ground model -/

section Ground

variable {G : Generic ℙ} {ν : G.Ext}

/-- Every set of `ν` contains a set of `ν` that belongs to `V`: the set `A` is the union, over the
conditions `p ∈ G`, of the sets `{u : p ⊩ u ∈ A}`. -/
theorem IsMeasOn.exists_ground_subset (h : IsMeasOn (G.chkEmb κ) (G.chkEmb I) ν) (hκ : IsOrd κ)
    (hP : SizeLt ℙ.P κ) {A : G.Ext} (hA : A ∈ ν) :
    ∃ B, B ⊆ I ∧ G.chkEmb B ∈ ν ∧ G.chkEmb B ⊆ A := by
  let i := G.chkEmb
  obtain ⟨Q, hQ, hQ1⟩ := G.exists_decides_mem A
  have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  let T : V := sep (prod ℙ.P I) fun z => Q (pfst z) (psnd z)
  have hT : ∀ p u, opair p u ∈ T ↔ (p ∈ ℙ.P ∧ u ∈ I) ∧ Q p u := fun p u => by
    change opair p u ∈ sep _ _ ↔ _
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have hgen : SizeLt G.gen (i κ) := by
    obtain ⟨α, hα, h1⟩ := hP
    refine ⟨i α, i.mem_iff.2 hα, .trans (leC_of_subset fun p' hp' => ?_) (i.leC h1)⟩
    obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hp'
    exact i.mem_iff.2 (G.mem_P hp)
  obtain ⟨p', hp', h1⟩ := h.ae_bex (i.isOrd_iff.2 hκ) hgen (P := fun p u => opair p u ∈ i T)
    (ae_of_mem h.ult hA fun u hu => by
      obtain ⟨u, hu', rfl⟩ := i.mem_map.1 (h.ult.sub A hA u hu)
      obtain ⟨p, hp, h1⟩ := (hQ1 u).2 hu
      refine ⟨i p, G.chk_mem_gen.2 hp, ?_⟩
      rw [← i.map_opair, i.mem_iff]
      exact (hT p u).2 ⟨⟨G.mem_P hp, hu'⟩, h1⟩)
  obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hp'
  have h2 : i (sep I fun u => opair p u ∈ T) = sep (i I) fun u => opair (i p) u ∈ i T :=
    i.map_sep fun u _ => by rw [← i.map_opair, i.mem_iff]
  refine ⟨sep I fun u => opair p u ∈ T, fun u hu => ((mem_sep).1 hu).1, ?_,
    i.forall_mem.2 fun u hu => ?_⟩
  · rw [show G.chkEmb (sep I fun u => opair p u ∈ T) = _ from h2]; exact h1
  · exact (hQ1 u).1 ⟨p, hp, ((hT p u).1 ((mem_sep).1 hu).2).2⟩

/-- **Proposition 5.4** (`prop:5.4`). Every `κ`-additive measure of `V[G]` on a set `I ∈ V` is `μ*`
for some `κ`-additive measure `μ ∈ V` on `I`.

The Boolean value of the statement `C ∈ ν` is represented by the set `bv C` of the conditions that
force some set `D ⊆ C` to be in `ν`, which increases with `C`. If no set `B ∈ ν ∩ V` is such that
`bv C = bv B` for all `C ⊆ B` in `ν ∩ V`, there is in `V[G]` a sequence of length `κ` of sets in
`ν ∩ V` for which these values strictly decrease, and `κ` injects into the poset. -/
theorem IsMeasOn.exists_ustar_eq (h : IsMeasOn (G.chkEmb κ) (G.chkEmb I) ν) (hκ : IsCard κ)
    (hP : SizeLt ℙ.P κ) :
    ∃ μ, IsMeasOn κ I μ ∧ ν = ustar (G.chkEmb I) (G.chkEmb μ) := by
  let i := G.chkEmb
  have hκ' : IsOrd (i κ) := i.isOrd_iff.2 hκ.1
  obtain ⟨Q, hQ, hQ1⟩ := G.exists_decides_mem ν
  have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  -- the Boolean values
  let bv : V → V := fun C => sep ℙ.P fun p => ∃ D, D ⊆ C ∧ Q p D
  have hbv : ∀ {C p}, p ∈ bv C ↔ p ∈ ℙ.P ∧ ∃ D, D ⊆ C ∧ Q p D := fun {C p} => mem_sep
  have hbvd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => bv (f c) := fun hf => by
    simp only [bv]; prove_def
  have hmono : ∀ {C B}, C ⊆ B → bv C ⊆ bv B := fun hCB p hp => by
    obtain ⟨h1, D, hD, h2⟩ := hbv.1 hp
    exact hbv.2 ⟨h1, D, Subset.trans hD hCB, h2⟩
  have hval : ∀ {C}, C ⊆ I → (i C ∈ ν ↔ ∃ p, p ∈ G ∧ p ∈ bv C) := fun {C} hC => by
    constructor
    · intro h1
      obtain ⟨p, hp, h2⟩ := (hQ1 C).2 h1
      exact ⟨p, hp, hbv.2 ⟨G.mem_P hp, C, Subset.refl C, h2⟩⟩
    · rintro ⟨p, hp, h1⟩
      obtain ⟨-, D, hD, h2⟩ := hbv.1 h1
      exact h.ult.up _ _ ((hQ1 D).1 ⟨p, hp, h2⟩) (i.subset_iff.2 hD) (i.subset_iff.2 hC)
  -- a set below which the Boolean value is constant
  obtain ⟨B, hBI, hB, hB1⟩ : ∃ B, B ⊆ I ∧ i B ∈ ν ∧ ∀ C, C ⊆ B → i C ∈ ν → bv C = bv B := by
    by_contra hcon
    push Not at hcon
    let N : G.Ext := sep ν fun x => x ∈ i (power I)
    have hN : ∀ {x}, x ∈ N ↔ x ∈ ν ∧ x ∈ i (power I) := fun {x} => mem_sep
    have hN' : ∀ {C}, i C ∈ N ↔ i C ∈ ν ∧ C ⊆ I := fun {C} => by
      rw [hN, i.mem_iff, mem_power]
    let bV : V := lam (power I) bv
    have hbV : ∀ {C}, C ⊆ I → app (i bV) (i C) = i (bv C) := fun {C} hC => by
      rw [← i.map_app, show app bV C = bv C from app_lam (mem_power.2 hC) (hbvd (.var 0))]
    obtain ⟨nx, -, hnx⟩ := exists_fn (R := fun B C => C ∈ N ∧ C ⊆ B ∧
        app (i bV) C ≠ app (i bV) B) N fun B hB => by
      obtain ⟨B, -, rfl⟩ := i.mem_map.1 (hN.1 hB).2
      obtain ⟨h1, h2⟩ := hN'.1 hB
      obtain ⟨C, hCB, hC, h3⟩ := hcon B h2 h1
      have hCI := Subset.trans hCB h2
      exact ⟨i C, hN'.2 ⟨hC, hCI⟩, i.subset_iff.2 hCB, by rwa [hbV hCI, hbV h2, ne_eq, i.eq_iff]⟩
    obtain ⟨g, -, hg⟩ := exists_fn (R := fun A B => B ∈ N ∧ B ⊆ A) ν fun A hA => by
      obtain ⟨B, h1, h2, h3⟩ := h.exists_ground_subset hκ.1 hP hA
      exact ⟨i B, hN'.2 ⟨h2, h1⟩, h3⟩
    -- the sequence of length `κ`
    let H : G.Ext → G.Ext → G.Ext := fun ξ s =>
      app g (sep (i I) fun u => ∀ η, η ∈ ξ → u ∈ app nx (app s η))
    let S : G.Ext → G.Ext := recV H
    have hSd : ∀ {n : ℕ} {f : (Fin n → G.Ext) → G.Ext}, DT f → DT fun c => S (f c) := fun hf => by
      simp only [S, H]; prove_def
    have hS : ∀ ξ, S ξ = app g (sep (i I) fun u => ∀ η, η ∈ ξ → u ∈ app nx (S η)) := fun ξ => by
      have h1 : S ξ = H ξ (lam ξ S) := recV_eq (H := H) ξ (by simp only [H]; prove_def)
      rw [h1]
      refine congrArg (app g) (SetModel.ext fun u => ?_)
      rw [mem_sep, mem_sep]
      refine and_congr_right fun _ => forall₂_congr fun η hη => ?_
      rw [show app (lam ξ S) η = S η from app_lam hη (hSd (.var 0))]
    have hSκ : ∀ ξ, ξ ∈ i κ → sep (i I) (fun u => ∀ η, η ∈ ξ → u ∈ app nx (S η)) ∈ ν ∧ S ξ ∈ N := by
      intro ξ
      refine mem_induction (P := fun ξ => ξ ∈ i κ →
        sep (i I) (fun u => ∀ η, η ∈ ξ → u ∈ app nx (S η)) ∈ ν ∧ S ξ ∈ N) (by prove_def)
        (fun ξ ih hξ => ?_) ξ
      have h1 : sep (i I) (fun u => ∀ η, η ∈ ξ → u ∈ app nx (S η)) ∈ ν :=
        h.ae_ball hκ' ⟨ξ, hξ, .refl ξ⟩ (P := fun η u => u ∈ app nx (S η)) fun η hη => by
          have h2 := (hN.1 (hnx _ (ih η hη (hκ'.trans hη hξ)).2).1).1
          exact (mem_iff_ae (h.ult.sub _ h2)).1 h2
      exact ⟨h1, by rw [hS ξ]; exact (hg _ h1).1⟩
    have hdec : ∀ ξ η, ξ ∈ i κ → η ∈ ξ → S ξ ⊆ app nx (S η) := fun ξ η hξ hη u hu => by
      rw [hS ξ] at hu
      exact ((mem_sep).1 ((hg _ (hSκ ξ hξ).1).2 u hu)).2 η hη
    -- the conditions between two successive values
    have hNs : ∀ {A C : G.Ext}, A ∈ N → C ∈ N → C ⊆ A → app (i bV) C ⊆ app (i bV) A := by
      intro A C hA hC hCA
      obtain ⟨A, -, rfl⟩ := i.mem_map.1 (hN.1 hA).2
      obtain ⟨C, -, rfl⟩ := i.mem_map.1 (hN.1 hC).2
      rw [hbV (hN'.1 hA).2, hbV (hN'.1 hC).2, i.subset_iff]
      exact hmono (i.subset_iff.1 hCA)
    obtain ⟨c, hcf, hc⟩ := exists_fn (R := fun ξ p => p ∈ app (i bV) (S ξ) ∧
        p ∉ app (i bV) (app nx (S ξ))) (i κ) fun ξ hξ => by
      have h1 := (hSκ ξ hξ).2
      obtain ⟨h2, h3, h4⟩ := hnx _ h1
      by_contra h5
      push Not at h5
      exact h4 (Subset.antisymm (hNs h1 h2 h3) h5)
    refine not_chk_leC hκ hP G ⟨c, hcf.isFunc fun ξ hξ => ?_, fun ξ η hξ hη he => ?_⟩
    · have h1 := (hc ξ hξ).1
      obtain ⟨C, -, h2⟩ := i.mem_map.1 (hN.1 (hSκ ξ hξ).2).2
      have h3 := (hSκ ξ hξ).2
      rw [h2] at h1 h3
      rw [hbV (hN'.1 h3).2] at h1
      exact i.subset_iff.2 (fun p hp => (hbv.1 hp).1) _ h1
    · have hlt : ∀ {ξ η}, ξ ∈ i κ → η ∈ ξ → app c ξ ≠ app c η := fun {ξ η} hξ hη he => by
        have hη' := hκ'.trans hη hξ
        refine (hc η hη').2 (he ▸ hNs (hnx _ (hSκ η hη').2).1 (hSκ ξ hξ).2 (hdec ξ η hξ hη) _ ?_)
        exact (hc ξ hξ).1
      rcases (hκ'.mem hξ).trichotomy (hκ'.mem hη) with h1 | h1 | h1
      · exact (hlt hη h1 he.symm).elim
      · exact h1
      · exact (hlt hξ h1 he).elim
  -- the measure of the ground model
  let μ : V := sep (power I) fun C => bv B ⊆ bv C
  have hμ : ∀ {C}, C ∈ μ ↔ C ⊆ I ∧ i C ∈ ν := fun {C} => by
    rw [show C ∈ μ ↔ _ from mem_sep, mem_power]
    refine and_congr_right fun hC => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨p, hp, h2⟩ := (hval hBI).1 hB
      exact (hval hC).2 ⟨p, hp, h1 p h2⟩
    · have h2 := h.ult.inter _ _ h1 hB
      rw [← i.map_inter] at h2
      rw [← hB1 _ (fun z hz => (mem_inter.1 hz).2) h2]
      exact hmono fun z hz => (mem_inter.1 hz).1
  refine ⟨μ, ⟨⟨fun C hC => (hμ.1 hC).1, fun C C' hC hCC hC' => ?_, fun C C' hC hC' => ?_,
    fun C hC => ?_, fun h0 => ?_⟩, fun F hF ⟨α, hα, h1⟩ => ?_⟩, SetModel.ext fun A => ?_⟩
  · exact hμ.2 ⟨hC', h.ult.up _ _ (hμ.1 hC).2 (i.subset_iff.2 hCC) (i.subset_iff.2 hC')⟩
  · refine hμ.2 ⟨fun z hz => (hμ.1 hC).1 z (mem_inter.1 hz).1, ?_⟩
    rw [i.map_inter]; exact h.ult.inter _ _ (hμ.1 hC).2 (hμ.1 hC').2
  · refine (h.ult.dich (i C) (i.subset_iff.2 hC)).imp (fun h1 => hμ.2 ⟨hC, h1⟩) fun h1 => ?_
    exact hμ.2 ⟨fun z hz => (mem_sdiff.1 hz).1, by rw [i.map_sdiff]; exact h1⟩
  · have h1 := (hμ.1 h0).2
    rw [i.map_empty] at h1
    exact h.ult.ne h1
  · refine hμ.2 ⟨fun z hz => ((mem_sep).1 hz).1, ?_⟩
    have h2 := h.add (i F) (i.forall_mem.2 fun C hC => (hμ.1 (hF C hC)).2)
      ⟨i α, i.mem_iff.2 hα, i.leC h1⟩
    rwa [i.map_sep (P' := fun u => ∀ A, A ∈ i F → u ∈ A) fun u _ => ?_]
    rw [i.forall_mem]; simp only [i.mem_iff]
  · rw [mem_ustar_chk]
    constructor
    · intro hA
      obtain ⟨C, h1, h2, h3⟩ := h.exists_ground_subset hκ.1 hP hA
      exact ⟨h.ult.sub A hA, C, hμ.2 ⟨h1, h2⟩, h3⟩
    · rintro ⟨hA, C, hC, h1⟩
      exact h.ult.up _ _ (hμ.1 hC).2 h1 hA

end Ground

end DerivedModel
