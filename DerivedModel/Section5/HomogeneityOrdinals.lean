module

public import DerivedModel.Section5.HomogeneityTower

/-!
# Ordinals represented in the ultrapowers by `μ`, `μ*` and `j(μ)`

* `wrk_transfer`: the rank functions of two well-founded relations agree at points that correspond to
  each other in a back-and-forth system, for a relation of a transitive class and a relation of the
  universe.
* `uord_transfer`: let `μ₁` be a measure on `I₁`, let `c : I₁ → I₀`, where `I₀` belongs to a
  transitive class `W`, and let `μ₀ = {A ∈ W : c⁻¹(A) ∈ μ₁}`. If each function from `I₁` to an ordinal
  is `h ∘ c` almost everywhere for a function `h ∈ W`, then `[h]_{μ₀}`, computed in `W`, is
  `[h ∘ c]_{μ₁}`.
* `chk_uord`: `[f]_μ`, computed in `V`, is `[f]_{μ*}`, computed in `V[G]`.
* `j_uord`: `[h]_{j(μ)}`, computed in `M`, is the ordinal `[u ↦ h(j(u))]_{μ*}`, computed in `V[J]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

/-! ### Back-and-forth systems -/

section Transfer

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U]

/-- The ranks of corresponding points agree. -/
theorem wrk_transfer [IsZF W] [IsZF U] (e : EndEmb W U) {R₀ S₀ : W} {R S : U}
    (h₀ : IsWfOn R₀ S₀) (h : IsWfOn R S) {C : U → U → Prop}
    (hC : DP fun c : Fin 2 → U => C (c 0) (c 1))
    (forth : ∀ y f f', y ∈ S₀ → f ∈ S → f' ∈ S → C (e y) f → opair f' f ∈ R →
      ∃ y', y' ∈ S₀ ∧ opair y' y ∈ R₀ ∧ C (e y') f')
    (back : ∀ y f y', y ∈ S₀ → f ∈ S → y' ∈ S₀ → C (e y) f → opair y' y ∈ R₀ →
      ∃ f', f' ∈ S ∧ opair f' f ∈ R ∧ C (e y') f') {y : W} {f : U} (hy : y ∈ S₀) (hf : f ∈ S)
    (hyf : C (e y) f) : e (app (wrk R₀ S₀) y) = app (wrk R S) f := by
  have hCd : ∀ {n : ℕ} {f g : (Fin n → U) → U}, DT f → DT g → DP fun c => C (f c) (g c) :=
    fun hf hg => DP.comp₂ hC hf hg
  have key := h.induction
    (P := fun f => ∀ y, y ∈ e S₀ → C y f → app (e (wrk R₀ S₀)) y = app (wrk R S) f)
    (fun f hf ih y' hy' hyf => ?_) hf
  · rw [e.map_app]; exact key _ (e.mem_iff.2 hy) hyf
  · obtain ⟨y, hy, rfl⟩ := e.mem_map.1 hy'
    refine SetModel.ext fun z => ?_
    rw [h.mem_wrk_iff hf, ← e.map_app, e.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y₁, hy₁, h1, rfl⟩ := (h₀.mem_wrk_iff hy).1 hw
      obtain ⟨f₁, hf₁, h2, h3⟩ := back y f y₁ hy hf hy₁ hyf h1
      exact ⟨f₁, hf₁, h2, by rw [e.map_app]; exact ih f₁ hf₁ h2 _ (e.mem_iff.2 hy₁) h3⟩
    · rintro ⟨f₁, hf₁, h1, rfl⟩
      obtain ⟨y₁, hy₁, h2, h3⟩ := forth y f f₁ hy hf hf₁ hyf h1
      exact ⟨_, (h₀.mem_wrk_iff hy).2 ⟨y₁, hy₁, h2, rfl⟩, by
        rw [e.map_app]; exact (ih f₁ hf₁ h1 _ (e.mem_iff.2 hy₁) h3).symm⟩

/-- A function `h ∈ W` with `f = h ∘ c` almost everywhere can be chosen with values in the ordinal
that bounds `f`. -/
theorem exists_isFunc_ae [IsZF W] [IsZF U] (e : EndEmb W U) {I₀ β h : W} {I₁ μ₁ c f : U}
    (hμ₁ : IsUltOn I₁ μ₁) (hβ : IsOrd β) (hc : ∀ x, x ∈ I₁ → app c x ∈ e I₀)
    (hf : IsFunc f I₁ (e β)) (hh : sep I₁ (fun x => app f x = app (e h) (app c x)) ∈ μ₁) :
    ∃ h', IsFunc h' I₀ β ∧ sep I₁ (fun x => app f x = app (e h') (app c x)) ∈ μ₁ := by
  have h0 : ∅ ∈ β := by
    obtain ⟨x, hx, -⟩ := ae_exists hμ₁ hh
    obtain ⟨w, hw, -⟩ := e.mem_map.1 (hf.app_mem hx)
    rcases isOrd_empty.trichotomy hβ with h1 | h1 | h1
    · exact h1
    · exact (notMem_empty _ (h1 ▸ hw)).elim
    · exact (notMem_empty _ h1).elim
  let h' : W := lam I₀ fun i => sUnion (upair (app h i) (app h i) ∩ β)
  have hv : ∀ i, i ∈ I₀ → app h' i = sUnion (upair (app h i) (app h i) ∩ β) := fun i hi => app_lam hi
  refine ⟨h', (isFn_lam _).isFunc fun i hi => ?_, ae_mono hμ₁ hh fun x hx h1 => ?_⟩
  · rw [hv i hi]
    by_cases h2 : app h i ∈ β
    · rwa [sUnion_upair_inter h2]
    · rw [sUnion_upair_inter_of_notMem h2]; exact h0
  · obtain ⟨i, hi, h2⟩ := e.mem_map.1 (hc x hx)
    have h3 := hf.app_mem hx
    rw [h1, h2, ← e.map_app, e.mem_iff] at h3
    rw [h1, h2, ← e.map_app, ← e.map_app, hv i hi, sUnion_upair_inter h3]

/-- The ordinals that are represented by a function of `W` and by its composition with `c` agree. -/
theorem uord_transfer [IsZFC W] [IsZFC U] (e : EndEmb W U) {I₀ μ₀ β : W} {I₁ μ₁ c : U}
    (hμ₀ : IsMeasOn₁ I₀ μ₀) (hμ₁ : IsMeasOn₁ I₁ μ₁) (hβ : IsOrd β)
    (hc : ∀ x, x ∈ I₁ → app c x ∈ e I₀)
    (hM : ∀ d, d ⊆ I₀ → (d ∈ μ₀ ↔ sep I₁ (fun x => app c x ∈ e d) ∈ μ₁))
    (hF : ∀ f, IsFunc f I₁ (e β) →
      ∃ h, sep I₁ (fun x => app f x = app (e h) (app c x)) ∈ μ₁)
    {h : W} {f : U} (hh : IsFunc h I₀ β) (hf : IsFunc f I₁ (e β))
    (hhf : sep I₁ (fun x => app f x = app (e h) (app c x)) ∈ μ₁) :
    e (uord I₀ μ₀ β h) = uord I₁ μ₁ (e β) f := by
  have hu := hμ₁.ult
  -- the comparison of functions of `W` in terms of the measure `μ₁`
  have hR : ∀ {y y' : W}, IsFunc y I₀ β → IsFunc y' I₀ β →
      (sep I₀ (fun i => app y' i ∈ app y i) ∈ μ₀ ↔
        sep I₁ (fun x => app (e y') (app c x) ∈ app (e y) (app c x)) ∈ μ₁) := fun {y y'} _ _ => by
    rw [hM _ fun z hz => ((mem_sep).1 hz).1]
    refine iff_of_eq (congrArg (· ∈ μ₁) (SetModel.ext fun x => ?_))
    rw [mem_sep, mem_sep]
    refine and_congr_right fun hx => ?_
    obtain ⟨w, hw, h1⟩ := e.mem_map.1 (hc x hx)
    rw [h1, e.mem_iff, mem_sep, ← e.map_app, ← e.map_app, e.mem_iff]
    exact and_iff_right hw
  refine wrk_transfer e (hμ₀.isWfOn hβ) (hμ₁.isWfOn (e.isOrd_iff.2 hβ))
    (C := fun y f => sep I₁ (fun x => app f x = app y (app c x)) ∈ μ₁) (by prove_def)
    (fun y f f' hy hf hf' hyf h1 => ?_) (fun y f y' hy hf hy' hyf h1 => ?_) (mem_funcs.2 hh)
    (mem_funcs.2 hf) hhf
  · obtain ⟨h₁, h2⟩ := hF f' (mem_funcs.1 hf')
    obtain ⟨y', hy', h2⟩ := exists_isFunc_ae e hu hβ hc (mem_funcs.1 hf') h2
    refine ⟨y', mem_funcs.2 hy', opair_mem_ltU.2 ⟨⟨hy', mem_funcs.1 hy⟩, ?_⟩, h2⟩
    refine (hR (mem_funcs.1 hy) hy').2 ?_
    refine ae_mono hu (ae_and hu (ae_and hu hyf h2) (opair_mem_ltU.1 h1).2) fun x _ h3 => ?_
    rw [← h3.1.1, ← h3.1.2]; exact h3.2
  · have hy'' := mem_funcs.1 hy'
    let f' : U := lam I₁ fun x => app (e y') (app c x)
    have hf' : ∀ x, x ∈ I₁ → app f' x = app (e y') (app c x) := fun x hx => app_lam hx
    have hf'' : IsFunc f' I₁ (e β) := (isFn_lam _).isFunc fun x hx => by
      rw [hf' x hx]; exact (e.isFunc_iff.2 hy'').app_mem (hc x hx)
    have h2 : sep I₁ (fun x => app f' x = app (e y') (app c x)) ∈ μ₁ := ae_of_forall hu hf'
    refine ⟨f', mem_funcs.2 hf'', opair_mem_ltU.2 ⟨⟨hf'', mem_funcs.1 hf⟩, ?_⟩, h2⟩
    refine ae_mono hu (ae_and hu (ae_and hu hyf h2)
      ((hR (mem_funcs.1 hy) hy'').1 (opair_mem_ltU.1 h1).2)) fun x _ h3 => ?_
    rw [h3.1.1, h3.1.2]; exact h3.2

end Transfer

section Extension

variable {V : Type u} [L.Structure V] [IsZFC V] {κ I μ β : V}

/-- The image `{A ⊆ K : p⁻¹(A) ∈ μ}` of a `κ`-additive measure under a function is a `κ`-additive
measure. -/
theorem isMeasOn_image {K p : V} (hμ : IsMeasOn κ I μ) (hp : IsFunc p I K) :
    IsMeasOn κ K (sep (power K) fun A => pre I p A ∈ μ) := by
  have hu := hμ.ult
  have hm : ∀ {A}, A ∈ sep (power K) (fun A => pre I p A ∈ μ) ↔ A ⊆ K ∧ pre I p A ∈ μ :=
    fun {A} => by rw [mem_sep, mem_power]
  have hsub : ∀ A, pre I p A ⊆ I := fun A z hz => (mem_pre.1 hz).1
  refine ⟨⟨fun Z hZ => (hm.1 hZ).1, fun Z Z' hZ h1 h2 => hm.2 ⟨h2, hu.up _ _ (hm.1 hZ).2
    (fun z hz => mem_pre.2 ⟨(mem_pre.1 hz).1, h1 _ (mem_pre.1 hz).2⟩) (hsub _)⟩,
    fun Z Z' hZ hZ' => hm.2 ⟨fun z hz => (hm.1 hZ).1 z (mem_inter.1 hz).1,
      hu.up _ _ (hu.inter _ _ (hm.1 hZ).2 (hm.1 hZ').2) (fun z hz => mem_pre.2
        ⟨(mem_pre.1 (mem_inter.1 hz).1).1, mem_inter.2 ⟨(mem_pre.1 (mem_inter.1 hz).1).2,
          (mem_pre.1 (mem_inter.1 hz).2).2⟩⟩) (hsub _)⟩,
    fun Z hZ => ?_, fun h => ?_⟩, fun F hF hFκ => ?_⟩
  · refine (hu.dich _ (hsub Z)).imp (fun h => hm.2 ⟨hZ, h⟩) fun h =>
      hm.2 ⟨fun z hz => (mem_sdiff.1 hz).1, hu.up _ _ h (fun z hz => ?_) (hsub _)⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    exact mem_pre.2 ⟨h1, mem_sdiff.2 ⟨hp.app_mem h1, fun h3 => h2 (mem_pre.2 ⟨h1, h3⟩)⟩⟩
  · refine hu.ne (hu.up _ _ (hm.1 h).2 (fun z hz => ?_) fun z hz => (notMem_empty z hz).elim)
    exact (notMem_empty _ (mem_pre.1 hz).2).elim
  · have h1 := hμ.add (repl F (pre I p)) (fun A hA => by
      obtain ⟨B, hB, rfl⟩ := (mem_repl).1 hA
      exact (hm.1 (hF B hB)).2) (hFκ.mono (repl_leC F))
    refine hm.2 ⟨fun z hz => ((mem_sep).1 hz).1, hu.up _ _ h1 (fun u hu' => ?_) (hsub _)⟩
    obtain ⟨h2, h3⟩ := (mem_sep).1 hu'
    exact mem_pre.2 ⟨h2, (mem_sep).2 ⟨hp.app_mem h2, fun A hA =>
      (mem_pre.1 (h3 _ (mem_repl_of_mem hA))).2⟩⟩

/-- **The ordinals `[f]_μ` and `[f]_{μ*}`.** Let `f` be a function of `V[G]` on `I` with values in an
ordinal. If `f` agrees almost everywhere with the function `h ∈ V`, then `[f]_{μ*}` is the ordinal
`[h]_μ` of `V`. -/
theorem chk_uord {ℙ : ForcingNotion V} (hκ : IsLim κ) (hω : omega ∈ κ) (hP : SizeLt ℙ.P κ)
    (hP' : ℙ.P ∈ Vs κ) (G : Generic ℙ) (hμ : IsMeasOn κ I μ) (hβ : IsOrd β) {h : V} {f : G.Ext}
    (hh : IsFunc h I β) (hf : IsFunc f (G.chkEmb I) (G.chkEmb β))
    (hhf : ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (G.chkEmb u) = G.chkEmb (app h u)) :
    G.chkEmb (uord I μ β h) =
      uord (G.chkEmb I) (ustar (G.chkEmb I) (G.chkEmb μ)) (G.chkEmb β) f := by
  let i := G.chkEmb
  have hid : ∀ x, x ∈ i I → app (lam (i I) fun x => x) x = x := fun x hx => app_lam hx
  have hu := hμ.ult
  have key : ∀ (f : G.Ext) (h : V),
      (∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (i u) = i (app h u)) →
        sep (i I) (fun x => app f x = app (i h) (app (lam (i I) fun x => x) x)) ∈
          ustar (i I) (i μ) := fun f h ⟨B, hB, h1⟩ => by
    refine (sep_mem_ustar_iff G hu).2 ⟨B, hB, fun u hu' => ?_⟩
    rw [hid _ (i.mem_iff.2 (hu.sub B hB u hu')), ← i.map_app]
    exact h1 u hu'
  refine uord_transfer i (c := lam (i I) fun x => x) (hμ.isMeasOn₁ hω)
    ((isMeasOn_star_small G hκ.1 hμ hP).isMeasOn₁ (by rw [← i.map_omega]; exact i.mem_iff.2 hω)) hβ
    (fun x hx => by rwa [hid x hx]) (fun d hd => ?_) (fun f hf => ?_) hh hf (key f h hhf)
  · rw [sep_mem_ustar_iff G hu, mem_iff_ae hd]
    constructor
    · intro h1
      refine ⟨_, h1, fun u hu' => ?_⟩
      obtain ⟨h2, h3⟩ := (mem_sep).1 hu'
      rw [hid _ (i.mem_iff.2 h2)]; exact i.mem_iff.2 h3
    · rintro ⟨B, hB, h1⟩
      refine ae_of_mem hu hB fun u hu' => ?_
      have h3 := h1 u hu'
      rw [hid _ (i.mem_iff.2 (hu.sub B hB u hu'))] at h3
      exact i.mem_iff.1 h3
  · obtain ⟨B, h, hB, h1⟩ := G.exists_mem_agree_on hκ hP' (hμ.isCM_self hκ.1) (f := f) fun u hu' => by
      obtain ⟨w, -, h1⟩ := i.mem_map.1 (hf.app_mem (i.mem_iff.2 hu'))
      exact ⟨w, h1⟩
    exact ⟨h, key f h ⟨B, hB, h1⟩⟩

end Extension

section Tower

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V} {ℙ : ForcingNotion V}
  {hℙ : SetModel.IsTower δ ℙ} {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext} {κ I μ : V}

/-- **The ordinals `[h]_{j(μ)}` and `[f]_{μ*}`**: Lemma 5.5(2) (`lem:5.5-2`) on the ordinals. If
`f(u) = h(j(u))` for almost all `u`, then the ordinal `[h]_{j(μ)}`, computed in `M`, is the ordinal
`[f]_{μ*}`, computed in `V[J]`. -/
theorem j_uord (hπ : J.IsCollapse hℙ π) (hκ : IsLim κ) (hω : omega ∈ κ) (hP : SizeLt ℙ.P κ)
    (hP' : ℙ.P ∈ Vs κ) (hμ : IsMeasOn κ I μ) {β h : (J.uf hℙ).Ult} (hβ : IsOrd β) {f : J.Ext}
    (hh : IsFunc h ((J.uf hℙ).j I) β) (hf : IsFunc f (J.chkEmb I) (π β))
    (hhf : ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (J.chkEmb u) = π (app h ((J.uf hℙ).j u))) :
    π (uord ((J.uf hℙ).j I) ((J.uf hℙ).j μ) β h) =
      uord (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) (π β) f := by
  let i := J.chkEmb
  let e := hπ.emb
  let K := J.uf hℙ
  have hu := hμ.ult
  have hC := hμ.isCM_self hκ.1
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap I
  have key : ∀ (f : J.Ext) (h : K.Ult),
      (∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (i u) = π (app h (K.j u))) →
        sep (i I) (fun x => app f x = app (e h) (app c x)) ∈
          ustar (i I) (i μ) := fun f h ⟨B, hB, h1⟩ => by
    refine (sep_mem_ustar_iff J hu).2 ⟨B, hB, fun u hu' => ?_⟩
    rw [hc u (hu.sub B hB u hu')]
    exact (h1 u hu').trans (e.map_app _ _)
  refine uord_transfer e (c := c) (I₀ := K.j I) (μ₀ := K.j μ)
    ((up_j_iff (P := fun _ c => IsMeasOn₁ (c 0) (c 1)) (by prove_up) K ![I, μ]).2 (hμ.isMeasOn₁ hω))
    ((isMeasOn_star_small J hκ.1 hμ hP).isMeasOn₁ (by rw [← i.map_omega]; exact i.mem_iff.2 hω)) hβ
    (fun x hx => ?_) (fun d hd => ?_) (fun f hf => ?_) hh hf (key f h hhf)
  · obtain ⟨u, hu', rfl⟩ := i.mem_map.1 hx
    rw [hc u hu']; exact hπ.mem_j.2 hu'
  · rw [sep_mem_ustar_iff J hu, mem_j_iff_ae hP' hκ.1 hC hu hd]
    refine exists_congr fun B => and_congr_right fun hB => forall_congr' fun u =>
      imp_congr_right fun hu' => ?_
    rw [hc u (hu.sub B hB u hu')]
    exact (hπ.mem_iff _ _).symm
  · obtain ⟨h, B, hB, -, h1⟩ := exists_eq_app_j hπ hP' hκ hC hu (f := f) fun u hu' => by
      obtain ⟨w, -, h1⟩ := e.mem_map.1 (hf.app_mem (i.mem_iff.2 hu'))
      exact ⟨w, h1.symm⟩
    exact ⟨h, key f h ⟨B, hB, h1⟩⟩

/-- The size of the countable tower at an inaccessible cardinal `δ` is less than `δ⁺`. -/
theorem IsPlus.towerQ_sizeLt {δ' : V} (h : IsPlus δ δ') (hl : IsLim δ) (hδ : IsInacc δ) :
    SizeLt (towerQ δ hl).P δ' :=
  ⟨δ, h.2.1, (leC_of_subset fun _ ha => (mem_condQ.1 ha).1).trans hδ.Vs_leC⟩

end Tower

end DerivedModel
