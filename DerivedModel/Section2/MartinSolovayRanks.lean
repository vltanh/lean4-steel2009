module

public import DerivedModel.Section2.MartinSolovayWeak

/-!
# Branches from the ranks in the trees `T_x`

The part of the proof of Theorem 2.20 of J. R. Steel, *The derived model theorem*, that concerns one
model of ZFC. Let `T` be a tree on `Y × Z`, and let the measures `μ_s` of a weak homogeneity system
concentrate on sections of `T`.

* `MS.exists_ord_not_leC`: large ordinals that do not inject into a given set.
* `MS.mem_sectB_iff`, `MS.exists_rank_sectB`: for `x ∉ p[T]` the tree `T_x` has a rank function with
  values in each ordinal that does not inject into `T`.
* `IsWHomog.whomS_subset_projM`: `W_μ ⊆ p[T]`.
* `IsWHomog.mem_projM_wms_of_notMem_projM`: a point outside of `p[T]` is in the projection of
  `ms(μ, θ)`, if `θ` does not inject into `T`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

open MS

universe u

/-! ### The ranks in the trees `T_x` -/

section Ranks

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z T μ θ x k m n d u : V}

/-- There are arbitrarily large ordinals that do not inject into a given set. -/
theorem MS.exists_ord_not_leC (hκ : IsOrd κ) (S : V) :
    ∃ θ, IsOrd θ ∧ κ ⊆ θ ∧ omega ⊆ θ ∧ ¬ θ ≼ᶜ S := by
  obtain ⟨θ, hθ, h1⟩ := exists_hartogs ((κ ∪ omega) ∪ S)
  have hsub : ∀ {A : V}, A ⊆ (κ ∪ omega) ∪ S → IsOrd A → A ⊆ θ := fun {A} hA hO α hα =>
    (h1 α).2 ⟨hO.mem hα, leC_of_subset fun z hz => hA z ((hO.1 α hα) z hz)⟩
  exact ⟨θ, hθ.1, hsub (fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))) hκ,
    hsub (fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))) isOrd_omega,
    fun h => mem_irrefl θ ((h1 θ).2 ⟨hθ.1, h.trans
      (leC_of_subset fun z hz => mem_union.2 (.inr hz))⟩)⟩

/-- The elements of `T_x` of length `n` are the elements of `T_{x ↾ n}`. -/
theorem MS.mem_sectB_iff (hT : IsTr Y Z T) (hx : IsFunc x omega Y) :
    u ∈ sectB Z T x ↔ u ∈ FinSeq Z ∧ opair (rst x (dom u)) u ∈ T := by
  refine ⟨fun h => ?_, fun ⟨h, h1⟩ => mem_sectB.2 ⟨_, dom_mem_omega h, h, h1⟩⟩
  obtain ⟨n, hn, h1, h2⟩ := mem_sectB.1 h
  have h3 := (hT.of_mem h2).2.2
  rw [dom_rst_branch hx hn] at h3
  exact ⟨h1, h3.symm ▸ h2⟩

/-- **The rank function of `T_x`.** If `x` is not in `p[T]`, then the tree `T_x` is well-founded,
and it has a rank function with values in each ordinal that does not inject into `T`. -/
theorem MS.exists_rank_sectB (hT : IsTr Y Z T) (hx : IsFunc x omega Y) (hxT : x ∉ projM T Y Z)
    (hθ : IsOrd θ) (hS : ¬ θ ≼ᶜ T) : ∃ c, IsFunc c (FinSeq Z) θ ∧
      ∀ u d, u ∈ sectB Z T x → d ∈ dom u → app c u ∈ app c (rst u d) := by
  have h0 : ∅ ∈ θ := by
    rcases isOrd_empty.mem_or_subset hθ with h | h
    · exact h
    · obtain rfl : θ = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)
      exact (hS (leC_of_subset fun z hz => (notMem_empty z hz).elim)).elim
  have hS' : ¬ θ ≼ᶜ sectB Z T x := fun h => hS (h.trans
    ⟨lam (sectB Z T x) fun u => opair (rst x (dom u)) u,
      isFunc_lam fun u hu => ((mem_sectB_iff hT hx).1 hu).2, fun u v hu hv e => by
        rw [app_lam hu, app_lam hv] at e; exact (opair_inj.1 e).2⟩)
  have hno : ¬ ∃ f, IsFunc f omega (sectB Z T x) ∧ ∀ n, n ∈ (omega : V) →
      dom (app f n) ∈ dom (app f (succ n)) ∧
        app f n = rst (app f (succ n)) (dom (app f n)) := by
    rintro ⟨f, hf, h1⟩
    have hf' : ∀ {n}, n ∈ (omega : V) → app f n ∈ FinSeq Z := fun hn =>
      ((mem_sectB_iff hT hx).1 (hf.app_mem hn)).1
    have hd : ∀ n, n ∈ (omega : V) → n ⊆ dom (app f n) := fun n hn =>
      omega_induction (P := fun n => n ⊆ dom (app f n)) (by prove_def) (fun z hz =>
        (notMem_empty z hz).elim) (fun n hn ih z hz => by
          have h2 := (h1 n hn).1
          have h3 := dom_mem_omega (hf' (succ_mem_omega hn))
          rcases mem_succ.1 hz with h4 | rfl
          · exact subset_of_mem_omega h3 h2 z (ih z h4)
          · exact (isOrd_of_mem_omega hn).mem_of_subset_of_mem (isOrd_of_mem_omega h3) ih h2) hn
    obtain ⟨y, hy, h2⟩ := exists_branch_of_chain (Z := Z) (c := lam omega fun n => rst (app f n) n)
      fun n hn => by
        have hn' := succ_mem_omega hn
        rw [app_lam hn, app_lam hn', rst_rst (subset_succ n)]
        refine ⟨rst_mem_pw (mem_pw.2 ⟨hf' hn, rfl⟩) hn (hd n hn), ?_⟩
        conv_lhs => rw [(h1 n hn).2]
        exact rst_rst (hd n hn)
    refine hxT (mem_projM_iff_sect.2 ⟨hx, y, hy, fun n hn => ?_⟩)
    rw [h2 n hn, app_lam hn]
    have h3 := hT.rst_mem ((mem_sectB_iff hT hx).1 (hf.app_mem hn)).2 hn
    rw [rst_rst (hd n hn)] at h3
    exact mem_sect.2 ⟨(hT.of_mem h3).2.1, h3⟩
  obtain ⟨c, hc, h1⟩ := exists_rank_lt (S := sectB Z T x)
    (R := fun v u => dom u ∈ dom v ∧ u = rst v (dom u))
    (fun B hB hne => exists_min_of_no_desc hno (by prove_def) hB hne) hθ hS'
  have hsub : ∀ {u}, u ∈ sectB Z T x → u ∈ FinSeq Z := fun hu => ((mem_sectB_iff hT hx).1 hu).1
  obtain ⟨g, hg, hg1⟩ : ∃ g, IsFunc g (FinSeq Z) θ ∧
      ∀ u, u ∈ sectB Z T x → app g u = app c u := by
    obtain ⟨g, hg, h2⟩ := exists_fn (R := fun u α => α ∈ θ ∧ (u ∈ sectB Z T x → α = app c u))
      (FinSeq Z) fun u _ => by
        by_cases h2 : u ∈ sectB Z T x
        · exact ⟨_, hc.app_mem h2, fun _ => rfl⟩
        · exact ⟨∅, h0, fun h3 => (h2 h3).elim⟩
    exact ⟨g, hg.isFunc fun u hu => (h2 u hu).1, fun u hu => (h2 u (hsub hu)).2 hu⟩
  refine ⟨g, hg, fun u d hu hd => ?_⟩
  have hu' := (mem_sectB_iff hT hx).1 hu
  have hdω := mem_omega_of_mem (dom_mem_omega hu'.1) hd
  have h2 : dom (rst u d) = d := dom_rst hu'.1 (subset_of_mem_omega (dom_mem_omega hu'.1) hd)
  have h3 : rst u d ∈ sectB Z T x := by
    have h4 := hT.rst_mem hu'.2 hdω
    rw [rst_rst (subset_of_mem_omega (dom_mem_omega hu'.1) hd)] at h4
    exact mem_sectB.2 ⟨d, hdω, (hT.of_mem h4).2.1, h4⟩
  rw [hg1 u hu, hg1 _ h3]
  exact h1 _ _ h3 hu (by rw [h2]; exact ⟨hd, rfl⟩)

end Ranks

/-! ### Measures that concentrate on the sections of a tree -/

section Concentration

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y Z T μ θ x k m n d u : V}

/-- If the measures `μ_s` concentrate on sections of `T`, then `W_μ ⊆ p[T]`. -/
theorem IsWHomog.whomS_subset_projM (h : IsWHomog κ Y Z μ) (hT : IsTr Y Z T)
    (hl : ∀ s, s ∈ FinSeq Y → ∃ k, k ∈ (omega : V) ∧ sect Z T (rst s k) ∈ app μ s) :
    whomS Y Z μ ⊆ projM T Y Z := fun x hx => by
  have _ := h
  obtain ⟨hxf, t, ht, h1, h2⟩ := mem_whomS.1 hx
  have h3 : ∀ n, n ∈ (omega : V) → sect Z T (rst x n) ∈ app μ (rst x (app t n)) := fun n hn => by
    obtain ⟨k, hk, h3⟩ := hl _ (hxf.rst_mem_FinSeq (ht.app_mem hn))
    obtain ⟨j, hj, -, h4⟩ := exists_rst_rst hxf (ht.app_mem hn) hk
    rw [h4] at h3
    have h5 := h1.isDim hn
    have h6 := h1.isMeas₁ hn
    rw [app_subTwr hn] at h5 h6
    -- the dimension of the measure is the length of the section
    obtain ⟨u, hu⟩ := nonempty_iff.1 fun e => h6.ult.ne (e ▸ h6.ult.inter _ _ h3 h5.2)
    obtain ⟨h7, h8⟩ := mem_inter.1 hu
    have h9 := (hT.of_mem (mem_sect.1 h7).2).2.2
    rw [dom_rst_branch hxf hj, (mem_pw.1 h8).2] at h9
    exact h9 ▸ h3
  obtain ⟨y, hy, h4⟩ := h1.ctblComplete_iff.1 h2 (lam omega fun n => sect Z T (rst x n))
    fun n hn => by rw [app_lam hn, app_subTwr hn]; exact h3 n hn
  exact mem_projM_iff_sect.2 ⟨hxf, y, hy, fun n hn => by
    have h5 := h4 n hn; rwa [app_lam hn] at h5⟩

/-- **The branch of `ms(μ, θ)` over a point outside of `p[T]`** (the proof of Theorem 2.20), for
measures that concentrate on sections of `T` and an ordinal `θ` that does not inject into `T`. All
ordinals of the branch are represented by the rank function of the well-founded tree `T_x`. -/
theorem IsWHomog.mem_projM_wms_of_notMem_projM (h : IsWHomog κ Y Z μ) (hT : IsTr Y Z T)
    (hl : ∀ s, s ∈ FinSeq Y → ∃ k, k ∈ (omega : V) ∧ sect Z T (rst s k) ∈ app μ s)
    (hθ : IsOrd θ) (hS : ¬ θ ≼ᶜ T) (hx : IsFunc x omega Y) (hxT : x ∉ projM T Y Z) :
    x ∈ projM (wms Y Z μ θ) Y (msB Y Z μ θ) := by
  obtain ⟨c, hc, h1⟩ := exists_rank_sectB hT hx hxT hθ hS
  refine mem_projM_wms_of_fns (fun s hs => h.app_mem hs) h.isDim_zero hθ hx
    (f := lam omega fun _ => c) (fun k hk => by rw [app_lam hk]; exact hc)
    fun m k d hm hk hp hd => ?_
  have hm' := mem_omega_of_mem hk hm
  have hMk := h.isMeas₁_rst hx hk
  obtain ⟨e, he⟩ := hMk.exists_isDim
  have hde := h.dim_mem_dim hx hk hm hp hd he
  obtain ⟨j, hj, h2⟩ := hl _ (hx.rst_mem_FinSeq hk)
  obtain ⟨i, hi, -, h3⟩ := exists_rst_rst hx hk hj
  rw [h3] at h2
  rw [app_lam hk, app_lam hm']
  refine ae_of_mem hMk.ult (hMk.ult.inter _ _ h2 he.2) fun u hu => ?_
  obtain ⟨h4, h5⟩ := mem_inter.1 hu
  exact h1 u d (mem_sectB.2 ⟨i, hi, (mem_sect.1 h4).1, (mem_sect.1 h4).2⟩)
    ((mem_pw.1 h5).2.symm ▸ hde)

end Concentration

end DerivedModel
