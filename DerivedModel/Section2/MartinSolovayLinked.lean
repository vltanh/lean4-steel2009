module

public import DerivedModel.Section2.MartinSolovayRanks

/-!
# A Martin-Solovay tree for the condition of Proposition 2.13

Definition 2.11 of J. R. Steel, *The derived model theorem*, defines weakly homogeneous trees
through a weak homogeneity system. `IsWHTree` is the condition of Proposition 2.13, for trees `T` on
`Y × Z` with an arbitrary set `Y`. It gives a function `μ` from `Y^{<ω}` to the measures that need
not be a system in the sense of Definition 2.8: it need not be injective, and the projections of
`μ_s` need not be among its values. The tree `ms(μ, θ)` of Definition 2.18 compares
the measures `μ_{s ↾ e}` and `μ_{s ↾ k}` for `e < k`, which does not suffice if the sequence `⟨i_n⟩`
of a tower `⟨μ_{x ↾ i_n}⟩` is not increasing, and asks for too much if the measures do not
concentrate on sections of `T`. The tree of this file uses the pairs of measures that matter.

* `MS.Linked Z T μ s e k`: the measures `μ_{s ↾ e}` and `μ_{s ↾ k}` have dimensions `m < n` below
  the length of `s`, they concentrate on `T_{s ↾ m}` and `T_{s ↾ n}`, and the second one projects to
  the first one.
* `MS.linkT Y Z T μ θ`: the pairs `(s, ⟨α_e : e < dom s⟩)` with `π(α_e) > α_k` for all linked pairs.
  `MS.isTr_linkT`, `MS.mem_projM_linkT`.
* `MS.notMem_projM_linkT`, `MS.mem_projM_linkT_of_notMem`: a tower that concentrates on the sections
  of `T` and is countably complete excludes branches, and the ranks in `T_x` give a branch over each
  `x ∉ p[T]`.
* `IsSysFor.linkT_star`: the tree is the same in small generic extensions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

open MS

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The measures `μ_{s ↾ e}` and `μ_{s ↾ k}` have dimensions `m < n`, with `n < dom s`, they
concentrate on `T_{s ↾ m}` and `T_{s ↾ n}`, and `μ_{s ↾ k}` projects to `μ_{s ↾ e}`. -/
def MS.Linked (Z T μ s e k : V) : Prop := ∃ m n, m ∈ n ∧ n ∈ dom s ∧
  (IsDim Z (app μ (rst s e)) m ∧ sect Z T (rst s m) ∈ app μ (rst s e)) ∧
  (IsDim Z (app μ (rst s k)) n ∧ sect Z T (rst s n) ∈ app μ (rst s k)) ∧
  Projects Z (app μ (rst s k)) (app μ (rst s e))

/-- The pairs `(s, ⟨α_e : e < dom s⟩)` with `s ∈ Y^{<ω}` and `π(α_e) > α_k` for all `e` and `k` for
which `μ_{s ↾ e}` and `μ_{s ↾ k}` are linked. -/
noncomputable def MS.linkT (Y Z T μ θ : V) : V :=
  sep (prod (FinSeq Y) (FinSeq (msB Y Z μ θ))) fun p => dom (psnd p) = dom (pfst p) ∧
    ∀ e k, e ∈ dom (pfst p) → k ∈ dom (pfst p) → Linked Z T μ (pfst p) e k →
      ∃ α, app (psnd p) k ∈ α ∧
        PiMap Z (app μ (rst (pfst p) e)) (app μ (rst (pfst p) k)) (app (psnd p) e) α

variable {n : ℕ}

@[defn] protected theorem DP.linked {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => Linked (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold DerivedModel.MS.Linked; prove_def

end Defs

section Trees

variable {V : Type u} [L.Structure V] [IsZFC V] {Y Z T μ θ s a e k j x : V}

theorem MS.opair_mem_linkT : opair s a ∈ linkT Y Z T μ θ ↔
    (s ∈ FinSeq Y ∧ a ∈ FinSeq (msB Y Z μ θ)) ∧ dom a = dom s ∧
      ∀ e k, e ∈ dom s → k ∈ dom s → Linked Z T μ s e k →
        ∃ α, app a k ∈ α ∧ PiMap Z (app μ (rst s e)) (app μ (rst s k)) (app a e) α := by
  rw [linkT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

/-- Measures that are linked at a restriction are linked. -/
theorem MS.Linked.of_rst (h : Linked Z T μ (rst s j) e k) (hj : j ∈ (omega : V)) (he : e ∈ j)
    (hk : k ∈ j) (hd : ∀ n, n ∈ dom (rst s j) → n ∈ dom s ∧ n ∈ j) : Linked Z T μ s e k := by
  obtain ⟨m, n, hmn, hn, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have hr : ∀ {i}, i ∈ j → rst (rst s j) i = rst s i := fun hi =>
    rst_rst (subset_of_mem_omega hj hi)
  have hnj := (hd n hn).2
  have hmj := subset_of_mem_omega hj hnj m hmn
  rw [hr he, hr hmj] at h2
  rw [hr hk, hr hnj] at h4
  rw [hr he] at h1
  rw [hr hk] at h3
  rw [hr he, hr hk] at h5
  exact ⟨m, n, hmn, (hd n hn).1, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩

theorem MS.isTr_linkT : IsTr Y (msB Y Z μ θ) (linkT Y Z T μ θ) := by
  refine ⟨fun z hz => ?_, fun s a j h hj => ?_⟩
  · obtain ⟨s, a, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 (show z ∈ sep _ _ from hz)).1
    obtain ⟨⟨hs, ha⟩, hd, -⟩ := opair_mem_linkT.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, a, isFunc_of_mem_FinSeq hs, hd ▸ isFunc_of_mem_FinSeq ha,
      rfl⟩
  · obtain ⟨⟨hs, ha⟩, hd, h1⟩ := opair_mem_linkT.1 h
    have hd' := dom_rst_congr hs ha hd hj
    refine opair_mem_linkT.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hj,
      rst_mem_FinSeq_of_mem_omega ha hj⟩, hd', fun e k he hk hl => ?_⟩
    obtain ⟨h2, h3, -⟩ := rst_entry hs hj he
    obtain ⟨h4, h5, -⟩ := rst_entry hs hj hk
    have h6 := h1 e k h2 h4 (hl.of_rst hj h3 h5 fun n hn =>
      ⟨(rst_entry hs hj hn).1, (rst_entry hs hj hn).2.1⟩)
    rwa [(rst_entry ha hj (hd' ▸ hk)).2.2, (rst_entry ha hj (hd' ▸ he)).2.2,
      rst_rst (subset_of_mem_omega hj h3), rst_rst (subset_of_mem_omega hj h5)]

/-- The branches of the tree over `x`: sequences of ordinals that descend along all linked pairs. -/
theorem MS.mem_projM_linkT : x ∈ projM (linkT Y Z T μ θ) Y (msB Y Z μ θ) ↔ IsFunc x omega Y ∧
    ∃ a, IsFunc a omega (msB Y Z μ θ) ∧ ∀ e k, e ∈ (omega : V) → k ∈ (omega : V) →
      Linked Z T μ x e k →
        ∃ α, app a k ∈ α ∧ PiMap Z (app μ (rst x e)) (app μ (rst x k)) (app a e) α := by
  rw [mem_projM]
  refine and_congr_right fun hx => exists_congr fun a => and_congr_right fun ha => ?_
  have hda : ∀ {k}, k ∈ (omega : V) → dom (rst a k) = k := fun hk => dom_rst_branch ha hk
  have hdx : ∀ {k}, k ∈ (omega : V) → dom (rst x k) = k := fun hk => dom_rst_branch hx hk
  constructor
  · intro h e k he hk hl
    obtain ⟨m, n, hmn, hn, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hl
    have hn' : n ∈ (omega : V) := h3.1
    -- a length above `e`, `k` and `n`
    obtain ⟨j, hj, hej, hkj, hnj⟩ : ∃ j, j ∈ (omega : V) ∧ e ∈ j ∧ k ∈ j ∧ n ∈ j := by
      have key : ∀ {b c : V}, b ∈ (omega : V) → c ∈ (omega : V) →
          ∃ d, d ∈ (omega : V) ∧ b ⊆ d ∧ c ⊆ d := fun {b c} hb hc => by
        rcases omega_subset_total hb hc with h6 | h6
        · exact ⟨c, hc, h6, Subset.refl _⟩
        · exact ⟨b, hb, Subset.refl _, h6⟩
      obtain ⟨d, hd, h6, h7⟩ := key he hk
      obtain ⟨d', hd', h8, h9⟩ := key hd hn'
      have h10 := succ_mem_omega hd'
      have h11 : ∀ {b}, b ∈ (omega : V) → b ⊆ d' → b ∈ succ d' := fun hb hbd =>
        (isOrd_of_mem_omega hb).mem_of_subset_of_mem (isOrd_of_mem_omega h10) hbd
          (mem_succ.2 (.inr rfl))
      exact ⟨_, h10, h11 he fun z hz => h8 z (h6 z hz), h11 hk fun z hz => h8 z (h7 z hz),
        h11 hn' h9⟩
    have hr : ∀ {i}, i ∈ j → rst (rst x j) i = rst x i := fun hi =>
      rst_rst (subset_of_mem_omega hj hi)
    have hjω := mem_omega_subset hj
    have h6 := (opair_mem_linkT.1 (h _ hj)).2.2 e k (by rwa [hdx hj]) (by rwa [hdx hj])
      ⟨m, n, hmn, by rwa [hdx hj], by
        rw [hr hej, hr (subset_of_mem_omega hj hnj m hmn)]; exact ⟨h1, h2⟩, by
        rw [hr hkj, hr hnj]; exact ⟨h3, h4⟩, by rwa [hr hej, hr hkj]⟩
    rwa [ha.app_rst hjω hkj, ha.app_rst hjω hej, hr hej, hr hkj] at h6
  · intro h j hj
    have hjω := mem_omega_subset hj
    refine opair_mem_linkT.2 ⟨⟨hx.rst_mem_FinSeq hj, ha.rst_mem_FinSeq hj⟩, by rw [hda hj, hdx hj],
      fun e k he hk hl => ?_⟩
    rw [hdx hj] at he hk
    have h1 := h e k (hjω _ he) (hjω _ hk) (hl.of_rst hj he hk fun n hn => by
      rw [hdx hj] at hn; exact ⟨hx.dom_eq.symm ▸ hjω _ hn, hn⟩)
    rwa [ha.app_rst hjω hk, ha.app_rst hjω he, rst_rst (subset_of_mem_omega hj he),
      rst_rst (subset_of_mem_omega hj hk)]

end Trees

section Projection

variable {V : Type u} [L.Structure V] [IsZFC V] {Y Z T μ θ x i : V}

/-- A countably complete tower `⟨μ_{x ↾ i_k}⟩` that concentrates on the sections `T_{x ↾ k}`
excludes branches over `x`. -/
theorem MS.notMem_projM_linkT (hi : IsFunc i omega omega) (ht : IsMeasTower Z omega (subTwr μ x i))
    (hc : CtblComplete (subTwr μ x i))
    (hl : ∀ k, k ∈ (omega : V) → sect Z T (rst x k) ∈ app μ (rst x (app i k))) :
    x ∉ projM (linkT Y Z T μ θ) Y (msB Y Z μ θ) := fun h => by
  obtain ⟨hx, a, -, ha⟩ := mem_projM_linkT.1 h
  refine ht.not_isDescT (a := lam omega fun n => app a (app i n)) hc ⟨isFn_lam _, fun n hn => ?_⟩
  have hn' := succ_mem_omega hn
  have hp := ht.projects hn' (subset_succ n) hn
  have hd := ht.isDim hn
  have hd' := ht.isDim hn'
  rw [app_subTwr hn, app_subTwr hn'] at *
  rw [app_lam hn, app_lam hn']
  exact ha _ _ (hi.app_mem hn) (hi.app_mem hn') ⟨n, succ n, mem_succ.2 (.inr rfl),
    hx.dom_eq.symm ▸ hn', ⟨hd, hl n hn⟩, ⟨hd', hl _ hn'⟩, hp⟩

/-- For `x ∉ p[T]` the rank function of `T_x` represents the ordinals of a branch over `x`, if `θ`
does not inject into `T`. -/
theorem MS.mem_projM_linkT_of_notMem (hT : IsTr Y Z T)
    (hμ : ∀ s, s ∈ FinSeq Y → IsMeasOn₁ (FinSeq Z) (app μ s)) (hθ : IsOrd θ) (hS : ¬ θ ≼ᶜ T)
    (hx : IsFunc x omega Y) (hxT : x ∉ projM T Y Z) :
    x ∈ projM (linkT Y Z T μ θ) Y (msB Y Z μ θ) := by
  obtain ⟨c, hc, h1⟩ := exists_rank_sectB hT hx hxT hθ hS
  have hμx : ∀ {k}, k ∈ (omega : V) → IsMeasOn₁ (FinSeq Z) (app μ (rst x k)) := fun hk =>
    hμ _ (hx.rst_mem_FinSeq hk)
  refine mem_projM_linkT.2 ⟨hx, lam omega fun k => uord (FinSeq Z) (app μ (rst x k)) θ c,
    isFunc_lam fun k hk => ?_, fun e k he hk hl => ?_⟩
  · refine mem_msB.2 (.inr ⟨_, hx.rst_mem_FinSeq hk, ?_⟩)
    rw [uord_mem_iff (hμx hk) hθ hθ.succ hc (isFunc_const (mem_succ.2 (.inr rfl)))]
    exact ae_of_forall (hμx hk).ult fun u hu => by rw [app_lam hu]; exact hc.app_mem hu
  · obtain ⟨m, n, hmn, -, ⟨h2, -⟩, ⟨h3, h4⟩, h5⟩ := hl
    rw [app_lam hk, app_lam he, uord_mem_piMap_iff (hμx hk) (hμx he) h5 h2 hθ hθ hc hc]
    refine ae_of_mem (hμx hk).ult ((hμx hk).ult.inter _ _ h4 h3.2) fun u hu => ?_
    obtain ⟨h6, h7⟩ := mem_inter.1 hu
    exact h1 u m (mem_sectB.2 ⟨n, h3.1, (mem_sect.1 h6).1, (mem_sect.1 h6).2⟩)
      ((mem_pw.1 h7).2.symm ▸ hmn)

end Projection

section Generic

variable {V : Type u} [L.Structure V] [IsZFC V] {Y Z T μ θ s e k : V} {ℙ : ForcingNotion V}
  (G : Generic ℙ) (h : IsSysFor ℙ.P Y Z μ)

include h

/-- Whether two measures are linked is absolute. -/
theorem IsSysFor.linked_star_iff (hs : s ∈ FinSeq Y) (he : e ∈ (omega : V))
    (hk : k ∈ (omega : V)) :
    Linked (G.chkEmb Z) (G.chkEmb T) (sysS G Z μ) (G.chkEmb s) (G.chkEmb e) (G.chkEmb k) ↔
      Linked Z T μ s e k := by
  have hm : ∀ {i}, i ∈ (omega : V) → IsMeasFor ℙ.P (FinSeq Z) (app μ (rst s i)) := fun hi =>
    h.meas _ (rst_mem_FinSeq_of_mem_omega hs hi)
  have h1 : ∀ {i m}, i ∈ (omega : V) →
      ((IsDim (G.chkEmb Z) (app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb i))) (G.chkEmb m) ∧
        sect (G.chkEmb Z) (G.chkEmb T) (rst (G.chkEmb s) (G.chkEmb m)) ∈
          app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb i))) ↔
      IsDim Z (app μ (rst s i)) m ∧ sect Z T (rst s m) ∈ app μ (rst s i)) := fun {i m} hi => by
    rw [h.app_sysS_rst G hs hi, ← G.chkEmb.map_rst, ← map_sect,
      isDim_star_iff G (hm hi).meas.ult, stm_eq, chk_mem_ustar_iff G (hm hi).meas.ult]
  have h2 : Projects (G.chkEmb Z) (app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb k)))
      (app (sysS G Z μ) (rst (G.chkEmb s) (G.chkEmb e))) ↔
        Projects Z (app μ (rst s k)) (app μ (rst s e)) := by
    rw [h.app_sysS_rst G hs hk, h.app_sysS_rst G hs he]
    exact projects_star_iff G (hm hk) (hm he)
  constructor
  · rintro ⟨m, n, hmn, hn, h3, h4, h5⟩
    rw [← G.chkEmb.map_dom] at hn
    obtain ⟨n, hn', rfl⟩ := G.chkEmb.mem_map.1 hn
    obtain ⟨m, hm', rfl⟩ := G.chkEmb.mem_map.1 hmn
    exact ⟨m, n, hm', hn', (h1 he).1 h3, (h1 hk).1 h4, h2.1 h5⟩
  · rintro ⟨m, n, hmn, hn, h3, h4, h5⟩
    exact ⟨_, _, G.chkEmb.mem_iff.2 hmn, by rw [← G.chkEmb.map_dom]; exact G.chkEmb.mem_iff.2 hn,
      (h1 he).2 h3, (h1 hk).2 h4, h2.2 h5⟩

/-- The tree is the same in `V` and, for `μ*`, in a small generic extension. -/
theorem IsSysFor.linkT_star (hθ : IsOrd θ) : G.chkEmb (linkT Y Z T μ θ) =
    linkT (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (sysS G Z μ) (G.chkEmb θ) := by
  rw [linkT, linkT, ← h.msB_star G hθ, ← G.chkEmb.map_FinSeq, ← G.chkEmb.map_FinSeq,
    ← G.chkEmb.map_prod]
  refine G.chkEmb.map_sep fun p hp' => ?_
  obtain ⟨s, a, hs, -, rfl⟩ := mem_prod.1 hp'
  rw [← G.chkEmb.map_pfst, ← G.chkEmb.map_psnd, pfst_opair, psnd_opair]
  have hd := dom_mem_omega hs
  refine and_congr (by rw [← G.chkEmb.map_dom, ← G.chkEmb.map_dom, G.chkEmb.eq_iff]) ?_
  constructor
  · intro h1 e k he hk hl
    have he' := mem_omega_of_mem hd he
    have hk' := mem_omega_of_mem hd hk
    have h2 : ∀ {i}, i ∈ dom s → G.chkEmb i ∈ dom (G.chkEmb s) := fun hi => by
      rw [← G.chkEmb.map_dom]; exact G.chkEmb.mem_iff.2 hi
    obtain ⟨-, -, -, -, -, -, hp⟩ := id hl
    exact (h.cond_star_iff G hs he' hk' hp).1
      (h1 _ _ (h2 he) (h2 hk) ((h.linked_star_iff G hs he' hk').2 hl))
  · intro h1 e k he hk hl
    rw [← G.chkEmb.map_dom] at he hk
    obtain ⟨e, he₀, rfl⟩ := G.chkEmb.mem_map.1 he
    obtain ⟨k, hk₀, rfl⟩ := G.chkEmb.mem_map.1 hk
    have he' := mem_omega_of_mem hd he₀
    have hk' := mem_omega_of_mem hd hk₀
    have hl' := (h.linked_star_iff G hs he' hk').1 hl
    obtain ⟨-, -, -, -, -, -, hp⟩ := id hl'
    exact (h.cond_star_iff G hs he' hk' hp).2 (h1 e k he₀ hk₀ hl')

end Generic

end DerivedModel
