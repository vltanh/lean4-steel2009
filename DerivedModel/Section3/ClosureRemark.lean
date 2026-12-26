module

public import DerivedModel.Section3.ClosureHom

/-!
# The illfounded towers in `Y^ω`

The proof of Remark 3.2 of J. R. Steel, *The derived model theorem*: for a set `Y ⊆ meas_γ(Z)` with
`|Y| < δ < γ`, `δ` a Woodin cardinal, the set of the illfounded towers in `Y^ω` is `κ`-homogeneous for
all `κ < δ`.

* `clY Y S`: the closed subset of `Y^ω` of the sequences whose finite restrictions belong to `S`.
  `isHomK_clY`: it is `κ`-homogeneous for all `κ < δ`.
* `isTower_iff_rst`: the towers in `Y^ω` form a closed set.
* `isHomK_illfounded`: Remark 3.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y S Z s t x : V}

/-- The closed set of the `x ∈ Y^ω` whose finite restrictions belong to `S`. -/
noncomputable def clY (Y S : V) : V := sep (funcs omega Y) fun x => ∀ n, n ∈ (omega : V) → rst x n ∈ S

theorem mem_clY : x ∈ clY Y S ↔ x ∈ funcs omega Y ∧ ∀ n, n ∈ (omega : V) → rst x n ∈ S := mem_sep

/-- The tree on `Y × ω` of the pairs `(s, t)` such that `s ↾ t(0) ∉ S` if `t(0)` is at most the length
of `s`. It projects to the complement of `clY Y S`. -/
noncomputable def opTY (Y S : V) : V := sep (prod (FinSeq Y) (FinSeq omega)) fun p =>
  dom (pfst p) = dom (psnd p) ∧ (∅ ∈ dom (psnd p) → app (psnd p) ∅ ⊆ dom (pfst p) →
    rst (pfst p) (app (psnd p) ∅) ∉ S)

theorem opair_mem_opTY : opair s t ∈ opTY Y S ↔ (s ∈ FinSeq Y ∧ t ∈ FinSeq (omega : V)) ∧
    dom s = dom t ∧ (∅ ∈ dom t → app t ∅ ⊆ dom s → rst s (app t ∅) ∉ S) := by
  rw [opTY, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem isTr_opTY : IsTr Y omega (opTY Y S) := by
  constructor
  · intro z hz
    obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨⟨hs, ht⟩, hd, -⟩ := opair_mem_opTY.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, t, isFunc_of_mem_FinSeq hs, hd ▸ isFunc_of_mem_FinSeq ht,
      rfl⟩
  · intro s t m h0 hm
    obtain ⟨⟨hs, ht⟩, hd, h⟩ := opair_mem_opTY.1 h0
    rcases rst_cases hs hm with h1 | ⟨h1, h2⟩
    · have hds := dom_rst hs h1
      have hdt := dom_rst ht (hd ▸ h1)
      refine opair_mem_opTY.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hm,
        rst_mem_FinSeq_of_mem_omega ht hm⟩, by rw [hds, hdt], fun h3 h4 => ?_⟩
      rw [hdt] at h3
      rw [hds] at h4
      have h5 : app (rst t m) ∅ = app t ∅ := (isFunc_of_mem_FinSeq ht).app_rst (hd ▸ h1) h3
      rw [h5] at h4 ⊢
      rw [rst_rst h4]
      exact h (hd ▸ h1 _ h3) fun i hi => h1 i (h4 i hi)
    · rcases rst_cases ht hm with h3 | ⟨-, h3⟩
      · have h4 : m = dom t := SetModel.ext fun i => ⟨h3 i, fun hi => h1 i (hd ▸ hi)⟩
        rw [h2, h4, rst_dom_self ht]; exact h0
      · rw [h2, h3]; exact h0

theorem projM_opTY : projM (opTY Y S) Y omega = funcs omega Y \ clY Y S := SetModel.ext fun x => by
  rw [mem_projM, mem_sdiff, mem_clY, mem_funcs]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    refine ⟨hx, fun h1 => ?_⟩
    have h0 := hy.app_mem empty_mem_omega
    have h2 := succ_mem_omega h0
    have h3 : ∅ ∈ succ (app y ∅) := empty_mem_succ h0
    have h4 := (opair_mem_opTY.1 (h _ h2)).2.2
    rw [dom_rst_branch hy h2, dom_rst_branch hx h2, hy.app_rst (mem_omega_subset h2) h3,
      rst_rst (subset_succ _)] at h4
    exact h4 h3 (subset_succ _) (h1.2 _ h0)
  · rintro ⟨hx, h⟩
    have h1 : ∃ m, m ∈ (omega : V) ∧ rst x m ∉ S := by
      by_contra h1
      exact h ⟨hx, fun n hn => by_contra fun h2 => h1 ⟨n, hn, h2⟩⟩
    obtain ⟨m, hm, h1⟩ := h1
    have hy : IsFunc (lam (omega : V) fun _ => m) omega omega :=
      (isFn_lam _).isFunc fun k hk => by rw [app_lam (F := fun _ => m) hk]; exact hm
    refine ⟨hx, _, hy, fun n hn => opair_mem_opTY.2 ⟨⟨hx.rst_mem_FinSeq hn, hy.rst_mem_FinSeq hn⟩,
      by rw [dom_rst_branch hx hn, dom_rst_branch hy hn], fun h2 h3 => ?_⟩⟩
    rw [dom_rst_branch hy hn] at h2
    rw [dom_rst_branch hx hn] at h3
    have h4 := mem_omega_subset hn
    have h5 : app (rst (lam (omega : V) fun _ => m) n) ∅ = m := by
      rw [hy.app_rst h4 h2, app_lam (F := fun _ => m) (h4 _ h2)]
    rw [h5] at h3 ⊢
    rwa [rst_rst h3]

/-- A sequence of measures is a tower if and only if all its finite restrictions are towers. -/
theorem isTower_iff_rst (hx : IsFunc x omega Y) :
    IsTower Z omega x ↔ ∀ n, n ∈ (omega : V) → IsTower Z n (rst x n) := by
  have h1 : ∀ {n j : V}, n ∈ (omega : V) → j ∈ n → app (rst x n) j = app x j := fun hn hj =>
    hx.app_rst (mem_omega_subset hn) hj
  constructor
  · intro h n hn
    refine ⟨mem_omega_subset hn, fun j hj => ?_⟩
    obtain ⟨h2, h3, h4⟩ := h.2 j (mem_omega_subset hn _ hj)
    rw [h1 hn hj]
    refine ⟨h2, h3, fun m hm hm' => ?_⟩
    have h5 : m ∈ n := (isOrd_of_mem_omega hm').mem_of_subset_of_mem (isOrd_of_mem_omega hn) hm hj
    rw [h1 hn h5]
    exact h4 m hm hm'
  · refine fun h => ⟨Subset.refl _, fun j hj => ?_⟩
    have hs := succ_mem_omega hj
    have hj' : j ∈ succ j := mem_succ.2 (.inr rfl)
    obtain ⟨h2, h3, h4⟩ := (h _ hs).2 j hj'
    rw [h1 hs hj'] at h2 h3 h4
    refine ⟨h2, h3, fun m hm hm' => ?_⟩
    have h5 := h4 m hm hm'
    rwa [h1 hs ((isOrd_of_mem_omega hm').mem_of_subset_of_mem (isOrd_of_mem_omega hs) hm hj')] at h5

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' γ κ Y Z S x μ : V}

/-- The closed subsets of `Y^ω`, `|Y| < δ`, are `κ`-homogeneous for all `κ < δ`, if `δ` is a Woodin
cardinal: their complements are projections of trees on `Y × ω`. -/
theorem isHomK_clY (hδ : IsWoodin δ) (hY : SizeLt Y δ) (hκ : κ ∈ δ) : IsHomK κ Y (clY Y S) := by
  obtain ⟨δ', hδ'⟩ := exists_isPlus hδ.isCard.1 (hδ.isCard.1.1 _ hδ.1.2.1)
  have h := (isWHomK_projM (κ := δ') (isTr_opTY (Y := Y) (S := S)) (.refl _)).isHomK_compl hδ hδ' hY hκ
  rwa [projM_opTY, sdiff_sdiff_of_subset fun x hx => (mem_clY.1 hx).1] at h

/-- The weak homogeneity system `s ↦ s(|s| - 1)` over a set `Y` of measures. -/
theorem exists_idSys (Y Z : V) : ∃ μ, IsFn μ (FinSeq Y) ∧ app μ ∅ = prin (FinSeq Z) ∅ ∧
    ∀ s n, s ∈ FinSeq Y → n ∈ (omega : V) → dom s = succ n → app μ s = app s n := by
  obtain ⟨μ, hμ, h⟩ := exists_fn (R := fun s ν => (s = ∅ → ν = prin (FinSeq Z) ∅) ∧
    ∀ n, n ∈ (omega : V) → dom s = succ n → ν = app s n) (FinSeq Y) (fun s hs => by
      by_cases h0 : s = ∅
      · subst h0
        refine ⟨_, fun _ => rfl, fun n hn h => ?_⟩
        rw [dom_empty] at h
        exact absurd h.symm (succ_ne_empty _)
      · by_cases h1 : ∃ n, n ∈ (omega : V) ∧ dom s = succ n
        · obtain ⟨n, hn, h1⟩ := h1
          exact ⟨app s n, fun h => (h0 h).elim, fun m hm h2 => by rw [succ_inj (h1.symm.trans h2)]⟩
        · exact ⟨∅, fun h => (h0 h).elim, fun n hn h2 => (h1 ⟨n, hn, h2⟩).elim⟩)
  exact ⟨μ, hμ, (h _ (empty_mem_FinSeq _)).1 rfl, fun s n hs hn hd => (h s hs).2 n hn hd⟩

/-- **Remark 3.2.** The set of the illfounded towers in `Y^ω` is `κ`-homogeneous for all `κ < δ`.

Departure from the paper: the paper uses the continuity of the construction of Theorem 3.1. The statement
of the theorem is enough. The measures `s(|s| - 1)` form a weak homogeneity system in the sense of
footnote 2, for which the well-founded towers in `Y^ω` are the towers in `W_μ`, and the set of all
towers is closed (footnote 4), so it is `κ`-homogeneous too. -/
theorem isHomK_illfounded (hδ : IsWoodin δ) (hγ : IsCard γ) (h : δ ∈ γ) (hY : Y ⊆ meas γ Z)
    (hY' : SizeLt Y δ) (hκ : κ ∈ δ) :
    IsHomK κ Y (sep (funcs omega Y) fun t => IsTower Z omega t ∧ ¬ CtblComplete t) := by
  obtain ⟨δ', hδ'⟩ := exists_isPlus hδ.isCard.1 (hδ.isCard.1.1 _ hδ.1.2.1)
  have hγ' : δ' ⊆ γ := (hγ.1.mem_or_subset hδ'.1.1).resolve_left fun h1 =>
    hγ.2 δ h (hδ'.2.2 γ h1)
  have hω : omega ∈ δ' := hδ'.subset _ hδ.1.2.1
  have hYm : ∀ {ν}, ν ∈ Y → IsMeas δ' (FinSeq Z) ν := fun hν => (mem_meas.1 (hY _ hν)).mono hγ'
  obtain ⟨μ, hμF, hμ0, hμs⟩ := exists_idSys Y Z
  have hμ : ∀ x n, IsFunc x omega Y → n ∈ (omega : V) → app μ (rst x (succ n)) = app x n :=
    fun x n hx hn => by
      have hs := succ_mem_omega hn
      rw [hμs _ n (hx.rst_mem_FinSeq hs) hn (dom_rst_branch hx hs),
        hx.app_rst (mem_omega_subset hs) (mem_succ.2 (.inr rfl))]
  have hμm : ∀ s, s ∈ FinSeq Y → IsMeas δ' (FinSeq Z) (app μ s) := fun s hs => by
    obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
    rcases omega_cases hd with h1 | ⟨n, hn, h1⟩
    · rw [h1] at hsf
      have h2 := isFunc_of_mem_FinSeq (empty_mem_FinSeq Y)
      rw [dom_empty] at h2
      rw [hsf.ext h2 fun z hz => (notMem_empty z hz).elim, hμ0]
      exact isMeas_prin (empty_mem_FinSeq Z) _
    · rw [hμs s n hs hn h1]
      exact hYm (hsf.app_mem (h1 ▸ mem_succ.2 (.inr rfl)))
  have hW : IsWFun δ' Y Z μ := ⟨hμF.isFunc fun s hs => mem_meas₁.2 ((hμm s hs).isMeas₁ hω),
    fun s hs => mem_meas.2 (hμm s hs)⟩
  have h1 := ((footnote2 hW).isHomK_compl hδ hδ' hY' hκ).inter
    (isHomK_clY (S := sep (FinSeq Y) fun s => IsTower Z (dom s) s) hδ hY' hκ)
  convert h1 using 1
  refine SetModel.ext fun x => ?_
  rw [mem_sep, mem_inter, mem_sdiff, mem_clY, mem_whomS, mem_funcs]
  by_cases hx : IsFunc x omega Y
  swap
  · exact ⟨fun h => (hx h.1).elim, fun h => (hx h.1.1).elim⟩
  have h2 : (∀ n, n ∈ (omega : V) → rst x n ∈ sep (FinSeq Y) fun s => IsTower Z (dom s) s) ↔
      IsTower Z omega x := by
    rw [isTower_iff_rst hx]
    refine forall₂_congr fun n hn => ?_
    rw [mem_sep, dom_rst_branch hx hn]
    exact and_iff_right (hx.rst_mem_FinSeq hn)
  simp only [hx, true_and, h2]
  rw [and_comm (a := ¬ _)]
  refine and_congr_right fun hT => not_congr ⟨fun hC => ?_, ?_⟩
  · have h3 : ∀ k, k ∈ (omega : V) → app x k = app (subTwr μ x (lam omega fun k => succ k)) k :=
      fun k hk => by rw [subTwr, app_lam hk, app_lam hk, hμ x k hx hk]
    refine ⟨_, ?_, hT.congr h3, hC.congr h3⟩
    exact (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact succ_mem_omega hk
  · rintro ⟨i, hi, hT', hC⟩
    refine hC.congr fun k hk => ?_
    have hd := hT'.isDim hk
    have hu := hT'.isUltOn hk
    have h3 : app (subTwr μ x i) k = app μ (rst x (app i k)) := app_lam hk
    have hik := hi.app_mem hk
    have h4 : ∀ {j}, j ∈ (omega : V) → app (subTwr μ x i) k = app x j →
        app (subTwr μ x i) k = app x k := fun hj h4 => by
      have h5 := hd.unique hu (h4 ▸ hT.isDim hj)
      rw [h4, h5]
    rcases omega_cases hik with h5 | ⟨j, hj, h5⟩
    · exact h4 empty_mem_omega (by rw [h3, h5, rst_empty, hμ0, hT.zero empty_mem_omega])
    · exact h4 hj (by rw [h3, h5, hμ x j hx hj])

end ZFC

end DerivedModel
