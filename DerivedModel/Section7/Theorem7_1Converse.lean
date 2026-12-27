module

public import DerivedModel.Section3.ClosureWoodin
public import DerivedModel.Section7.Lemma7_6Matching
public import DerivedModel.Section7.Reflection
public import DerivedModel.Section7.SymmetricExtensions

/-!
# Suslin and co-Suslin sets of the derived model

The second half of the last part of Theorem 7.1 of J. R. Steel, *The derived model theorem*: a set
`A ⊆ ℝ*` that is Suslin and co-Suslin in `L(ℝ*, Hom*)` belongs to `Hom*`.

* `exists_tree_stage`: a tree on `ω × κ` of the derived model, `κ` an ordinal, belongs to `V[G ↾ α]`
  for some `α < l`.
* `ctblLevels_derivedM`: the levels `V_ξ`, `ξ < l`, of `V[G ↾ α]` are countable sets of the derived
  model. So each poset of size less than `l` in `V[G ↾ α]` has generic filters in the derived model.
* `absCompl_of_derivedM`: trees of `V[G ↾ α]` whose projections are complements in `ℝ*` are
  `l`-absolute complements in `V[G ↾ α]`.
* `mem_Homstar_of_scs`: the statement.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α κ : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

/-- A tree on `ω × κ` of the derived model, `κ` an ordinal, belongs to one of the models
`V[G ↾ α]`. -/
theorem exists_tree_stage (hl : IsLim l) {T : G.Ext}
    (hT : InL (opair (Rstar G) (Homstar G)) T) (h : IsTreeOn T (G.chkEmb κ)) :
    ∃ α, α ∈ l ∧ InExt G.chkEmb (gRestr G α) T := by
  refine exists_stage_of_inL hl G hT (b := prod (FinSeq omega) (FinSeq κ)) fun z hz => ?_
  obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := h.1 z hz
  rw [G.chkEmb.map_prod, G.chkEmb.map_FinSeq, G.chkEmb.map_FinSeq, G.chkEmb.map_omega]
  exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩⟩

omit [Countable V] in
/-- The levels of the cumulative hierarchy of `V[G ↾ α]` below `l` are countable sets of the derived
model. -/
theorem ctblLevels_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) :
    CtblLevels h.emb (InL.emb (opair (Rstar G) (Homstar G))) (K.chkEmb l) := by
  have hl' := hl.ext (sizeLt_levyCol hl hα) K
  refine ⟨hl'.1, hl'.omega_mem, fun ξ hξ => ?_⟩
  obtain ⟨γ', hγ', h1⟩ := IsBeth.sizeLt_Vs (IsLimWoodin.isBeth hl') hξ
  obtain ⟨γ, hγ, rfl⟩ := K.chkEmb.mem_map.1 hγ'
  obtain ⟨β, hβ, hαβ, hγβ, K', h'⟩ := exists_later G hl.1.1 hα (hl.1.2.2 γ hγ)
  have h2 : h.step h' hαβ (Vs ξ) ≼ᶜ omega := by
    have h3 := (h.step h' hαβ).leC h1
    rw [h.step_chk h'] at h3
    exact h3.trans (chkEmb_leC_omega (hl.1.1.mem hβ) (hγβ _ (mem_succ.2 (.inr rfl))) K')
  have h4 : IsHC (h.step h' hαβ (Vs ξ)) :=
    isHC_of_subset ((h.step h' hαβ).isTrans_iff.2 (isTrans_Vs (hl'.1.1.mem hξ))) (Subset.refl _) h2
  obtain ⟨y, hy⟩ := exists_hc_derivedM hl hβ h' ⟨_, h4⟩
  exact ⟨y.1, y.2.leC, hy.trans (h.emb_step h' hαβ _)⟩

/-- **Trees whose projections are complements in `ℝ*`.** If the trees `T` and `U` of `V[G ↾ α]` have
disjoint projections in `V[G ↾ α]`, and every element of `ℝ*` is in the projection of one of them,
then they are `l`-absolute complements in `V[G ↾ α]`: a poset of size less than `l` has generic
filters in the derived model below any condition, and the reals of the extension are in `ℝ*`. -/
theorem absCompl_of_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {κ T U : K.Ext} (hκ : IsOrd κ)
    (hT : IsTreeOn T κ) (hU : IsTreeOn U κ) (hd : ∀ x, x ∈ proj T κ → x ∉ proj U κ)
    (hc : ∀ x, x ∈ Rstar G → x ∈ proj (h.emb T) (h.emb κ) ∨ x ∈ proj (h.emb U) (h.emb κ)) :
    AbsCompl (K.chkEmb l) omega κ κ T U := by
  have hl' := hl.ext (sizeLt_levyCol hl hα) K
  refine ⟨hT, hU, fun ℙ ⟨γ, hγ, hℙ⟩ J => ?_⟩
  obtain ⟨ℙ', J', e, h1, -, h2⟩ := exists_small_copy hℙ J
  have h3 : ℙ'.P ∈ Vs (K.chkEmb l) := isTrans_mem_Vs hl'.1 h1 (ord_mem_Vs hl'.1 hγ)
  have h4 := (ctblLevels_derivedM hl hα h).isCompl hκ hT hU hd
    (fun z hz => hc _ ((mem_Rl_derivedM_iff hl.1 G z).1 hz)) h3
  have h5 := h4.generic J'
  let i := equivEmb e
  have h6 : ∀ x, i (J'.chkEmb x) = J.chkEmb x := h2
  have h7 : proj (J.chkEmb T) (J.chkEmb κ) = Rl J.Ext \ proj (J.chkEmb U) (J.chkEmb κ) := by
    refine SetModel.ext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, i y = x := e.surjective x
    rw [mem_sdiff, ← h6, ← h6, ← h6, i.mem_proj_iff (J'.chkEmb.isTreeOn hT),
      i.mem_proj_iff (J'.chkEmb.isTreeOn hU), i.mem_Rl_iff, h5, mem_sdiff]
  rw [J.chkEmb.map_omega]
  exact h7

/-- **The converse half of the last part of Theorem 7.1.** A set of reals that is Suslin and
co-Suslin in the derived model belongs to `Hom*`. Trees `T` and `U` that witness this belong to some
`V[G ↾ α]`, by the homogeneity of the collapse, and they are `l`-absolute complements there. -/
theorem mem_Homstar_of_scs (hl : IsLimWoodin l) {B : DerivedM G} (hB : B ⊆ Rl (DerivedM G)) (h : SCS B) :
    (B : G.Ext) ∈ Homstar G := by
  let i := InL.emb (opair (Rstar G) (Homstar G))
  obtain ⟨⟨T₀, κ₀, hκ₀, hT₀, h1⟩, ⟨U₀, κ₁, hκ₁, hU₀, h2⟩⟩ := h
  -- both trees on one ordinal
  obtain ⟨κ, hκ, hT, hU, h1, h2⟩ : ∃ κ, IsOrd κ ∧ IsTreeOn T₀ κ ∧ IsTreeOn U₀ κ ∧ B = proj T₀ κ ∧
      Rl (DerivedM G) \ B = proj U₀ κ := by
    obtain ⟨h3, h4⟩ := hT₀.mono_proj (Z := κ₀ ∪ κ₁) fun x hx => mem_union.2 (.inl hx)
    obtain ⟨h5, h6⟩ := hU₀.mono_proj (Z := κ₀ ∪ κ₁) fun x hx => mem_union.2 (.inr hx)
    exact ⟨_, hκ₀.union hκ₁, h3, h5, h1.trans h4.symm, h2.trans h6.symm⟩
  obtain ⟨κ', h3⟩ := G.exists_eq_chk_of_isOrd (i.isOrd_iff.2 hκ)
  have hT' := i.isTreeOn hT
  have hU' := i.isTreeOn hU
  rw [← h3] at hT' hU'
  obtain ⟨α, hα, h4⟩ := exists_tree_stage hl.1 T₀.property hT'
  obtain ⟨β, hβ, h5⟩ := exists_tree_stage hl.1 U₀.property hU'
  obtain ⟨Kα, hKα⟩ := exists_isRestr G (hl.1.1.mem hα) (hl.1.1.1 _ hα)
  obtain ⟨Kβ, hKβ⟩ := exists_isRestr G (hl.1.1.mem hβ) (hl.1.1.1 _ hβ)
  obtain ⟨T₁, hT₁⟩ := (IsImg.inExt_iff hKα).1 h4
  obtain ⟨U₁, hU₁⟩ := (IsImg.inExt_iff hKβ).1 h5
  obtain ⟨γ, hγ, hαγ, hβγ, K, hK⟩ := exists_later G hl.1.1 hα hβ
  have hT₂ : hK.emb (hKα.step hK hαγ T₁) = i T₀ := (hKα.emb_step hK hαγ T₁).trans hT₁.symm
  have hU₂ : hK.emb (hKβ.step hK hβγ U₁) = i U₀ := (hKβ.emb_step hK hβγ U₁).trans hU₁.symm
  have hκ₂ : hK.emb (K.chkEmb κ') = i κ := (hK.emb_chk κ').trans h3
  generalize hKα.step hK hαγ T₁ = T₂ at hT₂
  generalize hKβ.step hK hβγ U₁ = U₂ at hU₂
  generalize K.chkEmb κ' = κ₂ at hκ₂
  have hκo : IsOrd κ₂ := hK.emb.isOrd_iff.1 (hκ₂ ▸ i.isOrd_iff.2 hκ)
  have hT₃ : IsTreeOn T₂ κ₂ := hK.emb.isTreeOn_iff.1 (by rw [hT₂, hκ₂]; exact i.isTreeOn hT)
  have hU₃ : IsTreeOn U₂ κ₂ := hK.emb.isTreeOn_iff.1 (by rw [hU₂, hκ₂]; exact i.isTreeOn hU)
  have hR : ∀ {x}, x ∈ Rstar G → ∃ y, y ∈ Rl (DerivedM G) ∧ i y = x := fun {x} hx =>
    ⟨⟨x, (inL_left _ _).mem hx⟩, (mem_Rl_derivedM_iff hl.1 G _).2 hx, rfl⟩
  have hBm : ∀ y, y ∈ Rl (DerivedM G) → (i y ∈ proj (hK.emb T₂) (hK.emb κ₂) ↔ y ∈ B) := fun y _ => by
    rw [hT₂, hκ₂, i.mem_proj_iff_of_ord hT (.of_ord hκ), ← h1]
  have hBc : ∀ y, y ∈ Rl (DerivedM G) → (i y ∈ proj (hK.emb U₂) (hK.emb κ₂) ↔ y ∉ B) := fun y hy => by
    rw [hU₂, hκ₂, i.mem_proj_iff_of_ord hU (.of_ord hκ), ← h2, mem_sdiff, and_iff_right hy]
  have h6 : AbsCompl (K.chkEmb l) omega κ₂ κ₂ T₂ U₂ := by
    refine absCompl_of_derivedM hl hγ hK hκo hT₃ hU₃ (fun x hx hx' => ?_) fun x hx => ?_
    · obtain ⟨y, hy, hyx⟩ := hR ((hK.emb_mem_Rstar hl.1.1 hγ).2 (mem_Rl.2 (mem_proj.1 hx).1))
      have h7 := (hK.emb.mem_proj_iff hT₃).2 hx
      have h8 := (hK.emb.mem_proj_iff hU₃).2 hx'
      rw [← hyx] at h7 h8
      exact (hBc y hy).1 h8 ((hBm y hy).1 h7)
    · obtain ⟨y, hy, rfl⟩ := hR hx
      exact (em (y ∈ B)).imp (hBm y hy).2 (hBc y hy).2
  refine (mem_Homstar hl.1.1 G).2 ⟨γ, hγ, K, hK, κ₂, T₂, ⟨_, _, h6⟩, SetModel.ext fun x => ?_⟩
  rw [mem_inter]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := i.mem_map.1 hx
    exact ⟨(hBm y (hB y hy)).2 hy, (mem_Rl_derivedM_iff hl.1 G y).1 (hB y hy)⟩
  · rintro ⟨h7, h8⟩
    obtain ⟨y, hy, rfl⟩ := hR h8
    exact i.mem_iff.2 ((hBm y hy).1 h7)

end DerivedModel
