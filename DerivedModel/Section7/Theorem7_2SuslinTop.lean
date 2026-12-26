module

public import DerivedModel.Section7.Defs
public import SetModel.Suslin.LargestSuslin

/-!
# The largest class of Suslin sets under Ordinal Determinacy

Let `W` be a model of ZF, `AD`, dependent choice and Ordinal Determinacy in which some `∞`-Borel set of
reals is not Suslin. Then the Suslin sets of `W` have the structure `SuslinTop`: there is a complete Suslin
set whose complement is not Suslin, with a norm whose relations are Suslin
(`nonempty_suslinTop_of_ordDet`).

The library proves this (`AD.nonempty_suslinTop`) for a model `W` with a larger model in which all sets of
reals of `W` are Suslin and co-Suslin. The larger model is used for the determinacy of a game on a set of
ordinals and for an infinitary code of one set of reals that is not Suslin. Ordinal Determinacy and the
`∞`-Borel set give both in `W`.

* `OrdDet.isDet`: determinacy of the games on the sets that inject into an ordinal below `Θ`.
* `OrdDet.susOfCodes`: Suslin representations from infinitary codes.
* `isSus_type_of_ordDet`, `exists_isSus_types_of_ordDet`, `not_isSuslin_compl_of_ordDet`,
  `smallCodes_of_ordDet`, `exists_isCritNode_of_code`: the steps of the proof of the library that use the
  larger model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Games on sets that inject into an ordinal -/

section Transfer

variable {M l E A A' σ b b' f B κ θ : V}

/-- The composition of the sequence `p` with the function `b`. -/
noncomputable def seqMap (b p : V) : V := lam (dom p) fun i => app b (app p i)

@[defn] protected theorem DT.seqMap {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => seqMap (f c) (g c) := by unfold DerivedModel.seqMap; prove_def

theorem isFunc_seqMap {p m N : V} (hb : IsFunc b M N) (hp : IsFunc p m M) : IsFunc (seqMap b p) m N := by
  rw [seqMap, hp.dom_eq]
  refine (isFn_lam _).isFunc fun i hi => ?_
  rw [app_lam hi]
  exact hb.app_mem (hp.app_mem hi)

theorem app_seqMap {p m i : V} (hp : IsFunc p m M) (hi : i ∈ m) : app (seqMap b p) i = app b (app p i) := by
  rw [seqMap, hp.dom_eq, app_lam hi]

theorem seqMap_seqMap {p m : V} (hb : IsFunc b l M) (hb' : IsFunc b' M l)
    (h : ∀ a, a ∈ M → app b (app b' a) = a) (hp : IsFunc p m M) : seqMap b (seqMap b' p) = p :=
  (isFunc_seqMap hb (isFunc_seqMap hb' hp)).ext hp fun i hi => by
    rw [app_seqMap (isFunc_seqMap hb' hp) hi, app_seqMap hp hi, h _ (hp.app_mem hi)]

/-- A winning strategy for a game on `l` gives one for the game on a set `M` in bijection with `l`. -/
theorem exists_wins_of_bij (hb : IsFunc b l M) (hb' : IsFunc b' M l)
    (h' : ∀ a, a ∈ l → app b' (app b a) = a) (h : Wins l σ E A')
    (hA : ∀ x, IsFunc x omega M → seqMap b' x ∈ A' → x ∈ A) : ∃ τ, Wins M τ E A := by
  have h1 : ∀ s, s ∈ FinSeq M → seqMap b' s ∈ FinSeq l := fun s hs => by
    obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨m, hm, isFunc_seqMap hb' hs⟩
  refine ⟨lam (FinSeq M) fun s => app b (app σ (seqMap b' s)), (isFn_lam _).isFunc fun s hs => ?_,
    fun x hx hf => hA x hx (h.2 _ (isFunc_seqMap hb' hx) fun n hn hnE => ?_)⟩
  · rw [app_lam hs]
    exact hb.app_mem (h.1.app_mem (h1 s hs))
  · have h2 := hx.rst (mem_omega_subset hn)
    have h3 : rst x n ∈ FinSeq M := mem_FinSeq.2 ⟨n, hn, h2⟩
    rw [app_seqMap hx hn, hf n hn hnE, app_lam h3, h' _ (h.1.app_mem (h1 _ h3))]
    congr 1
    refine (isFunc_seqMap hb' h2).ext ((isFunc_seqMap hb' hx).rst (mem_omega_subset hn)) fun i hi => ?_
    rw [app_seqMap h2 hi, hx.app_rst (mem_omega_subset hn) hi,
      (isFunc_seqMap hb' hx).app_rst (mem_omega_subset hn) hi, app_seqMap hx (mem_omega_subset hn i hi)]

/-- A set that injects into an ordinal is in bijection with an ordinal that is not larger. -/
theorem exists_bij_ord (hκ : IsOrd κ) (hM : M ≼ᶜ κ) : ∃ l b b', IsOrd l ∧ l ⊆ κ ∧ IsFunc b l M ∧
    IsFunc b' M l ∧ (∀ a, a ∈ M → app b (app b' a) = a) ∧ ∀ a, a ∈ l → app b' (app b a) = a := by
  obtain ⟨i, hi, hinj⟩ := hM
  obtain ⟨A, hAe⟩ : ∃ A, A = repl M (app i) := ⟨_, rfl⟩
  have hm : ∀ {x}, x ∈ M → app i x ∈ A := fun hx => hAe ▸ mem_repl_of_mem hx
  have hAκ : A ⊆ κ := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 (hAe ▸ ha)
    exact hi.app_mem hx
  have hA : ∀ a, a ∈ A → IsOrd a := fun a ha => hκ.mem (hAκ a ha)
  have hle : col A A ⊆ κ := by
    have h1 := (hκ.col (A := A)).2
    rwa [hκ.col_eq_otp, show A ∩ κ = A from SetModel.ext fun z => by
      rw [mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hAκ z h⟩⟩] at h1
  have h1 : ∀ x y, x ∈ M → y ∈ M → col A (app i x) = col A (app i y) → x = y := fun x y hx hy h =>
    hinj x y hx hy ((isExt_of_isOrd hA).col_inj (hm hx) (hm hy) h)
  have h2 : ∀ {x}, x ∈ M → sUnion (sep M fun y => col A (app i y) = col A (app i x)) = x :=
    fun {x} hx => SetModel.ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨y, hy, hz⟩
        obtain ⟨hy, h3⟩ := (mem_sep).1 hy
        exact h1 y x hy hx h3 ▸ hz
      · exact fun hz => ⟨x, (mem_sep).2 ⟨hx, rfl⟩, hz⟩
  have h3 : ∀ a, a ∈ col A A → ∃ x, x ∈ M ∧ a = col A (app i x) := fun a ha => by
    obtain ⟨y, hy, -, rfl⟩ := mem_col.1 ha
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 (hAe ▸ hy)
    exact ⟨x, hx, rfl⟩
  have h4 : ∀ {x}, x ∈ M → col A (app i x) ∈ col A A := fun hx => col_mem_col (hm hx) (hm hx)
  refine ⟨col A A, lam (col A A) fun a => sUnion (sep M fun y => col A (app i y) = a),
    lam M fun x => col A (app i x), isOrd_otp hA, hle, (isFn_lam _).isFunc fun a ha => ?_,
    (isFn_lam _).isFunc fun x hx => ?_, fun x hx => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h3 a ha
    rw [app_lam ha, h2 hx]; exact hx
  · rw [app_lam hx]; exact h4 hx
  · rw [app_lam hx, app_lam (h4 hx), h2 hx]
  · obtain ⟨x, hx, rfl⟩ := h3 a ha
    rw [app_lam ha, h2 hx, app_lam hx]

/-- **Games on sets that inject into an ordinal below `Θ`**, from Ordinal Determinacy. -/
theorem OrdDet.isDet (hO : OrdDet V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hM : M ≼ᶜ κ) (h0 : ∃ a, a ∈ M)
    (hf : IsCtsM M f) (hB : B ⊆ Rl V) :
    IsDet M evs (sep (funcs omega M) fun p => app f p ∈ B) := by
  obtain ⟨l, b, b', hl, hlκ, hb, hb', h1, h2⟩ := exists_bij_ord (hθ.1.mem hκ) hM
  have hlθ : l ∈ θ := hl.mem_of_subset_of_mem hθ.1 hlκ hκ
  have hl0 : l ≠ ∅ := by
    obtain ⟨a, ha⟩ := h0
    exact fun h => notMem_empty _ (h ▸ hb'.app_mem ha)
  have hc : ∀ {q}, q ∈ funcs omega l → seqMap b q ∈ funcs omega M := fun hq =>
    mem_funcs.2 (isFunc_seqMap hb (mem_funcs.1 hq))
  obtain ⟨f', hf'⟩ : ∃ f', f' = lam (funcs omega l) fun q => app f (seqMap b q) := ⟨_, rfl⟩
  have hfa : ∀ {q}, q ∈ funcs omega l → app f' q = app f (seqMap b q) := fun hq => by
    rw [hf', app_lam hq]
  have hcts : IsCtsM l f' := by
    refine ⟨hf' ▸ (isFn_lam _).isFunc fun q hq => ?_, fun p k hp hk => ?_⟩
    · rw [app_lam hq]; exact hf.1.app_mem (hc hq)
    · obtain ⟨m, hm, h3⟩ := hf.2 (seqMap b p) k (hc hp) hk
      refine ⟨m, hm, fun q hq h4 => ?_⟩
      rw [hfa hp, hfa hq]
      have hp' := mem_funcs.1 hp
      have hq' := mem_funcs.1 hq
      refine h3 _ (hc hq) (((isFunc_seqMap hb hq').rst (mem_omega_subset hm)).ext
        ((isFunc_seqMap hb hp').rst (mem_omega_subset hm)) fun i hi => ?_)
      have hi' := mem_omega_subset hm i hi
      rw [(isFunc_seqMap hb hq').app_rst (mem_omega_subset hm) hi,
        (isFunc_seqMap hb hp').app_rst (mem_omega_subset hm) hi, app_seqMap hq' hi', app_seqMap hp' hi',
        ← hq'.app_rst (mem_omega_subset hm) hi, h4, hp'.app_rst (mem_omega_subset hm) hi]
  have hval : ∀ {x}, IsFunc x omega M → app f' (seqMap b' x) = app f x := fun hx => by
    rw [hfa (mem_funcs.2 (isFunc_seqMap hb' hx)), seqMap_seqMap hb hb' h1 hx]
  rcases hO θ l f' B hθ hlθ hl0 hcts hB with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · refine .inl (exists_wins_of_bij hb hb' h2 hσ fun x hx h3 => ?_)
    rw [mem_sep, hval hx] at h3
    exact (mem_sep).2 ⟨mem_funcs.2 hx, h3.2⟩
  · refine .inr (exists_wins_of_bij hb hb' h2 hσ fun x hx h3 => ?_)
    rw [mem_sdiff, mem_sep, hval hx] at h3
    exact mem_sdiff.2 ⟨mem_funcs.2 hx, fun h4 => h3.2 ⟨h3.1, ((mem_sep).1 h4).2⟩⟩

end Transfer

/-! ### Suslin representations from infinitary codes -/

section Codes

/-- **Suslin representations from infinitary codes**, from Ordinal Determinacy. A union of at most `κ` sets
of reals with infinitary codes, whose indexings have ordinals at most `κ`, is the projection of a tree on
`ω × κ`, for an infinite ordinal `κ < Θ`. -/
theorem OrdDet.susOfCodes (hO : OrdDet V) (hA : AD V) (hDC : DC V) : (EndEmb.id V).SusOfCodes := by
  intro θ κ D κ₁ c ρ S l R G I hθ hκ hω hD hκ₁ hc hρ hS hDD
  have hκO : IsOrd κ := hθ.1.mem hκ
  have hSys : IsCodeSys κ₁ ρ S l R G I := fun α hα => ⟨(hS α hα).1, (hS α hα).2.1, (hS α hα).2.2.1⟩
  have hDD' : D = ddC ρ S R := hDD
  have hUl : uuC κ₁ c ρ l I ≼ᶜ κ := hSys.uuC_leC hc hκO hω hρ fun α hα => (hS α hα).2.2.2
  by_cases h0 : ∃ α, α ∈ ρ
  · have hdet := OrdDet.isDet hO hθ hκ hUl (hSys.exists_mem_uuC hκ₁.1 hc h0)
      (isCtsM_asR (uuC κ₁ c ρ l I) (bbC κ₁ c ρ S l R I)) (B := wwC D) fun a ha => ((mem_sep).1 ha).1
    rw [hDD'] at hdet
    obtain ⟨σ, hσ, h1⟩ := hdet.resolve_right (hSys.not_wins_second hA hDC hκ₁ hc h0)
    have h2 : D = sep (Rl V) fun y => ∃ p, IsFunc p omega (uuC κ₁ c ρ l I) ∧ Follows σ evs p ∧
        RlC (asR (bbC κ₁ c ρ S l R I) p) (succ ∅) y := SetModel.ext fun y => by
      rw [mem_sep, hDD']
      constructor
      · exact fun hy => ⟨by obtain ⟨α, -, h3, -⟩ := mem_ddC.1 hy; exact h3,
          hSys.exists_run_of_tru hA hDC hκ₁ hc hσ hy⟩
      · rintro ⟨hy, p, hp, h3, h4⟩
        have h5 := h1 p hp h3
        rw [mem_sep, app_lam (mem_funcs.2 hp)] at h5
        exact ((mem_sep).1 h5.2).2 _ (succ_mem_omega empty_mem_omega) y hy h4
    rw [h2]
    exact isSus_runs hκO hω hUl
  · have h1 : D = proj ∅ κ := SetModel.ext fun y => by
      rw [hDD', mem_ddC]
      refine iff_of_false (fun ⟨α, hα, _⟩ => h0 ⟨α, hα⟩) fun h2 => ?_
      obtain ⟨-, b, -, h3⟩ := mem_proj.1 h2
      exact notMem_empty _ (h3 ∅ empty_mem_omega)
    exact ⟨∅, ⟨fun z hz => (notMem_empty _ hz).elim, fun s t n h2 => (notMem_empty _ h2).elim⟩, h1⟩

variable {T κ θ ν C κ₁ c₁ Γ F B : V}

/-- Every type over `T` and its complement are `ν`-Suslin, if `ν < Θ` bounds the ordinal of the standard
indexing of the code of the types of finite sequences. -/
theorem isSus_type_of_ordDet (hO : OrdDet V) (hA : AD V) (hDC : DC V) (hκ : IsOrd κ)
    (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc₁ : IsUltRk κ₁ c₁) (hθ : IsTheta θ)
    (hν : ν ∈ θ) (hle : app c₁ (gmN (tcS T κ) (tcL T κ)) ⊆ ν) (hC : IsType T κ C) :
    IsSus ν C ∧ IsSus ν (Rl V \ C) := by
  have hs : (EndEmb.id V).SusOfCodes := OrdDet.susOfCodes hO hA hDC
  obtain ⟨S, l, I, hS, hI, h1⟩ := hA.exists_code_type hκ hω hT hκ₁ (hDC _)
  obtain ⟨⟨i, hi, h2⟩, j, hj, h3⟩ := h1 C hC
  have h4 : omega ⊆ ν := fun z hz => hle z (hI.omega_subset_app hA hS hκ₁ hc₁ z hz)
  exact ⟨EndEmb.SusOfCodes.single hs hθ hν h4 (SetModel.isType_iff.1 hC).1 hκ₁ hc₁ hS hi hI hle h2.symm,
    EndEmb.SusOfCodes.single hs hθ hν h4 (fun x hx => (mem_sdiff.1 hx).1) hκ₁ hc₁ hS hj hI hle h3.symm⟩

/-- **Types are Suslin below the supremum of the lengths.** Let `Γ` be a pointclass that is closed under
complements and contains a uniformization `F` of the relation of the classes. Then there is an ordinal
`ν < supNm Γ` such that all types over `T` and their complements are `ν`-Suslin. -/
theorem exists_isSus_types_of_ordDet (hO : OrdDet V) (hA : AD V) (hDC : DC V) (hΓ : IsSdPtCl Γ)
    (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hF : F ∈ Γ)
    (hFQ : F ⊆ clQ (tcS T κ) (tcL T κ))
    (hu : ∀ x, x ∈ Rl V → (∃ u, u ∈ Rl V ∧ jn x u ∈ clQ (tcS T κ) (tcL T κ)) →
      ∃! u, u ∈ Rl V ∧ jn x u ∈ F) :
    ∃ ν, ν ∈ supNm Γ ∧ ∀ C, IsType T κ C → IsSus ν C ∧ IsSus ν (Rl V \ C) := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  obtain ⟨κ₁, hκ₁⟩ := exists_omega1 (V := V)
  obtain ⟨c, hc⟩ := exists_isUltRk (l := κ₁) hA (hDC _)
  obtain ⟨ν, h4, h5⟩ := (EndEmb.id V).exists_hasNm_of_unifSet rfl hA hΓ (isCode_tcS hκ hT) hκ₁ hc hF
    hFQ fun x hx => hu x hx (hA.exists_clQ_tcS hκ hT hx)
  exact ⟨ν, h4.mem_supNm hΓ.toIsPtCl, fun C hC => isSus_type_of_ordDet hO hA hDC hκ hω hT hκ₁ hc hθ
    ((hθ.2 ν).2 ⟨h4.isOrd, .inr h4.isImR⟩) (h5 ▸ Subset.refl _) hC⟩

/-- **A Suslin set whose complement is not Suslin.** Let `δ` be the supremum of the lengths of the
prewellorders in the largest good class, and let `T` be a tree on `ω × δ` whose projection is not in this
class. Suppose that every pointclass that is closed under complements and contains the largest good class
and the projection has a prewellorder of length `δ`. Then the complement of the projection is not Suslin. -/
theorem not_isSuslin_compl_of_ordDet (hO : OrdDet V) (h : AD V) (hDC : DC V)
    {T : V} (hT : IsTreeOn T (supNm (gdM V))) (hY : proj T (supNm (gdM V)) ∉ gdM V)
    (hL : ∀ Γ : V, IsSdPtCl Γ → gdM V ⊆ Γ → proj T (supNm (gdM V)) ∈ Γ → supNm (gdM V) ∈ supNm Γ) :
    ¬ IsSuslin (Rl V \ proj T (supNm (gdM V))) := by
  have hD := hDC (power (Rl V))
  intro hs
  have hg := h.isGoodCl_gdM hD
  have hκ : IsOrd (supNm (gdM V)) := isOrd_supNm _
  have hω : omega ⊆ supNm (gdM V) := hκ.1 _ (omega_mem_supNm hg.1.toIsPtCl)
  generalize hκe : supNm (gdM V) = κ at *
  obtain ⟨Y, hYe⟩ : ∃ Y, Y = proj T κ := ⟨_, rfl⟩
  rw [← hYe] at hY hL hs
  have hYR : Y ⊆ Rl V := hYe ▸ fun x hx => mem_Rl.2 (mem_proj.1 hx).1
  have hYp : ∀ {A}, A ∈ upair Y Y → A = Y := fun hA => or_self_iff.1 (mem_upair.1 hA)
  -- the class that is generated by `Y` consists of sets that are Suslin and co-Suslin
  have h1 : gdM V ∪ upair Y Y ⊆ power (Rl V) :=
    fun A hA => (mem_union.1 hA).elim (hg.subset_power A) fun hA => hYp hA ▸ mem_power.2 hYR
  have h2 := subset_sdCl h1
  have hΓ₀ := isSdPtCl_sdCl (gdM V ∪ upair Y Y)
  have hκ₀ := hL _ hΓ₀ (fun A hA => h2 A (mem_union.2 (.inl hA)))
    (h2 Y (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))
  have h3 : sdCl (gdM V ∪ upair Y Y) ⊆ scsC V :=
      sdCl_subset (h.isSdPtCl_scsC hD) fun A hA =>
        mem_scsC.2 ((mem_union.1 hA).elim hg.scs fun hA => by
    have h4 := hYp hA
    subst h4
    exact ⟨⟨T, κ, hκ, hT, hYe⟩, hs⟩)
  -- a sequence of types that gives a semiscale on the complement
  obtain ⟨E, hE, hEu⟩ := (mem_scsC.1 (h3 _ (h.QT_mem hΓ₀ hω hT hκ₀))).1.exists_unif
  obtain ⟨F, hF⟩ := h.exists_isTSq hD.real hκ hT (h.isImR_TyS_of_unif hκ hE hEu)
  -- the class that is generated by `Y` and the types of the sequence
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜, 𝒜 = upair Y Y ∪ repl omega (app F) := ⟨_, rfl⟩
  have h4 : ∀ {A}, A ∈ 𝒜 ↔ A = Y ∨ ∃ i, i ∈ (omega : V) ∧ A = app F i := fun {A} => by
    rw [h𝒜, mem_union, mem_upair, or_self, mem_repl]
  have h5 : 𝒜 ⊆ power (Rl V) := fun A hA => by
    rcases h4.1 hA with rfl | ⟨i, hi, rfl⟩
    · exact mem_power.2 hYR
    · obtain ⟨_, _, h6⟩ := hF.1 i hi; exact mem_power.2 h6.1
  have h6 : gdM V ∪ 𝒜 ⊆ power (Rl V) := fun A hA => (mem_union.1 hA).elim (hg.subset_power A) (h5 A)
  have h7 := subset_sdCl h6
  have hΓ := isSdPtCl_sdCl (gdM V ∪ 𝒜)
  have h8 : ∀ {A}, A ∈ 𝒜 → A ∈ sdCl (gdM V ∪ 𝒜) := fun hA => h7 _ (mem_union.2 (.inr hA))
  have hYΓ := h8 (h4.2 (.inl rfl))
  have hκΓ := hL _ hΓ (fun A hA => h7 A (mem_union.2 (.inl hA))) hYΓ
  have h9 : supNm (gdM V) ⊆ supNm (sdCl (gdM V ∪ 𝒜)) :=
    supNm_mono fun A hA => h7 A (mem_union.2 (.inl hA))
  have hY1 : ∃ l, l ∈ supNm (sdCl (gdM V ∪ 𝒜)) ∧ IsSus l Y := ⟨κ, hκΓ, T, hT, hYe⟩
  have hY2 : ∃ l, l ∈ supNm (sdCl (gdM V ∪ 𝒜)) ∧ IsSus l (Rl V \ Y) := by
    rw [hYe] at hYΓ ⊢
    exact hF.exists_isSus hκ hT hD hΓ hYΓ fun i hi => h8 (h4.2 (.inr ⟨i, hi, rfl⟩))
  -- the relation of the classes is Suslin with a length of this class, so the types are Suslin with
  -- a length of this class
  have h10 : sdCl (gdM V ∪ upair Y Y) ⊆ susCl (sdCl (gdM V ∪ 𝒜)) :=
      sdCl_subset (h.isSdPtCl_susCl hD hΓ) fun A hA =>
        mem_susCl.2 ((mem_union.1 hA).elim (fun hA => by
      obtain ⟨l, hl, h11⟩ := hg.2 A hA
      obtain ⟨l', hl', h12⟩ := hg.2 _ (hg.1.compl A hA)
      exact ⟨h7 A (mem_union.2 (.inl hA)), ⟨l, h9 l hl, h11⟩, l', h9 l' hl', h12⟩) fun hA => by
    have h11 := hYp hA
    subst h11
    exact ⟨hYΓ, hY1, hY2⟩)
  obtain ⟨-, ⟨l, hl, h11⟩, -⟩ := mem_susCl.1 (h10 _ (h.clQ_tcS_mem hΓ₀ hω hT hκ₀))
  obtain ⟨G, hG, hGQ, hGu⟩ := h.exists_unif_of_isSus hΓ hl h11
  obtain ⟨ν, hν, h12⟩ := exists_isSus_types_of_ordDet hO h hDC hΓ hκ hω hT hG hGQ hGu
  exact hY (h.subset_gdM hD h5
      (fun A hA => (h4.1 hA).elim (fun hA => by subst hA; exact ⟨hY1, hY2⟩) fun ⟨i, hi, hA⟩ => by
    subst hA
    exact ⟨⟨ν, hν, (h12 _ (hF.1 i hi)).1⟩, ν, hν, (h12 _ (hF.1 i hi)).2⟩) Y (h4.2 (.inl rfl)))

/-- **The largest good class satisfies the assumptions on small codes**, if it does not contain all sets of
reals. -/
theorem smallCodes_of_ordDet (hO : OrdDet V) (h : AD V) (hDC : DC V) (hB : B ⊆ Rl V) (hn : B ∉ gdM V) :
    SmallCodes (supNm (gdM V)) (gdM V) := by
  have hD := hDC (power (Rl V))
  have hs : (EndEmb.id V).SusOfCodes := OrdDet.susOfCodes hO h hDC
  have hG := h.isGoodCl_gdM hD
  have hδ := h.isCard_supNm hG.1
  have hω := omega_mem_supNm hG.1.toIsPtCl
  have hu : ∀ {l i : V}, i ∈ l → upair i i ⊆ l := fun hi z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hi
  -- the collapse of the least part that contains a node
  have h0 : ∀ {S l i : V}, IsCode S l → i ∈ l → Sml (supNm (gdM V)) S l (upair i i) →
      let H := hlN S l (upair i i)
      IsCode (cpC S H) (col H H) ∧ col H i ∈ col H H ∧ col H H ∈ supNm (gdM V) ∧
        cdA (cpC S H) (col H i) = cdA S i := fun {S l i} hS hi h1 => by
    have hH := hS.isPart_hlN (upair i i)
    have hi' : i ∈ hlN S l (upair i i) := subset_hlN (hu hi) i (mem_upair.2 (.inl rfl))
    exact ⟨hH.isCode_cpC hS, col_mem_col hi' hi',
      (hδ.sizeLt_iff_col fun k hk => hH.isOrd hS hk).1 ((SetModel.sml_iff hS (hu hi)).1 h1),
      hH.cdA_cpC hS hi'⟩
  refine ⟨hδ, hω, hG.1, fun S l i hS hi h1 => ?_, fun S l I ν hS hI h1 => ?_⟩
  · obtain ⟨h2, h3, h4, h5⟩ := h0 hS hi h1
    rw [← h5]; exact h.cdA_mem_of_supNm hG.1 h2 h4 h3
  · obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
    obtain ⟨κ₁, hκ₁⟩ := exists_omega1 (V := V)
    obtain ⟨c, hc⟩ := exists_isUltRk (l := κ₁) h (hDC _)
    let H : V → V := fun i => hlN S l (upair (app ν i) (app ν i))
    let C := lam I fun i => cpC S (H i)
    let L := lam I fun i => col (H i) (H i)
    let R := lam I fun i => col (H i) (app ν i)
    have h2 : ∀ {i}, i ∈ I → app C i = cpC S (H i) ∧ app L i = col (H i) (H i) ∧
        app R i = col (H i) (app ν i) := fun hi => ⟨app_lam hi, app_lam hi, app_lam hi⟩
    refine EndEmb.SusOfCodes.std hs h hθ (h.supNm_mem_theta hG.1 hθ hB hn)
      (hδ.1.1 _ hω) (fun x hx => ?_) hκ₁ hc (ρ := I) (S := C) (l := L) (R := R)
      ?_ (fun i hi => ?_) ?_
    · obtain ⟨i, -, hx⟩ := (mem_bigU).1 hx; exact (mem_cdA.1 hx).1
    · exact hI
    · obtain ⟨h3, h4, h5, -⟩ := h0 hS (h1 i hi).1 (h1 i hi).2
      obtain ⟨h6, h7, h8⟩ := h2 hi
      rw [h6, h7, h8]
      exact ⟨h3, h4, hδ.1.1 _ ((EndEmb.id V).app_gmN_mem_supNm rfl h h hG h3 h5 hκ₁ hc)⟩
    · refine bigU_congr (x := I) (F := fun i => cdA S (app ν i)) fun i hi => ?_
      obtain ⟨-, -, -, h5⟩ := h0 hS (h1 i hi).1 (h1 i hi).2
      obtain ⟨h6, -, h8⟩ := h2 hi
      rw [h6, h8, h5]

/-- **An `∞`-Borel set that is not in the class of the evaluated codes gives a critical node.** If an
`∞`-Borel set of reals is not in the union `gdM V` of the good classes, then some code has a critical node
for the supremum of the lengths of the prewellorders in `gdM V`. -/
theorem exists_isCritNode_of_code (h : AD V) (hD : DCon (power (Rl V))) (hB : IsInfBorel B)
    (hn : B ∉ gdM V) : ∃ S l i : V, IsCritNode (supNm (gdM V)) S l i := by
  have hΓ : IsSdPtCl (gdM V) := (h.isGoodCl_gdM hD).1
  have hδ := h.isCard_supNm hΓ
  have hω : omega ∈ supNm (gdM V) := omega_mem_supNm hΓ.toIsPtCl
  obtain ⟨S, l, i, hS, hi, h1⟩ := hB
  have hS' := hS.irr
  refine Exists.elim (hS'.exists_isCritNode hδ hω (fun m hm _ k hk => hS.exists_of_mem_irr hm hk)
      hi fun ⟨H, hH, h2, h3⟩ => hn ?_) fun S₁ ⟨l₁, i₁, hc⟩ => ⟨S₁, l₁, i₁, hc⟩
  -- a small part that contains the node gives a code of the set on an ordinal below `δ`
  have hiH : i ∈ H := h2 i (mem_upair.2 (.inl rfl))
  have h9 : cdA (cpC (irr S l) H) (col H i) = B := by rw [hH.cdA_cpC hS' hiH, hS.cdA_irr hi, h1]
  exact h9 ▸ h.cdA_mem_of_supNm hΓ (hH.isCode_cpC hS')
    ((hδ.sizeLt_iff_col fun a ha => hH.isOrd hS' ha).1 h3) (col_mem_col hiH hiH)

/-- **The largest class of Suslin sets.** Let `V` be a model of `AD`, dependent choice and Ordinal Determinacy
in which some `∞`-Borel set of reals is not Suslin. Then the Suslin sets of `V` have the structure
`SuslinTop`. -/
theorem nonempty_suslinTop_of_ordDet (h : AD V) (hDC : DC V) (hO : OrdDet V)
    (hE : ∃ E : V, IsInfBorel E ∧ ¬ IsSuslin E) : Nonempty (SuslinTop V) := by
  have hD := hDC (power (Rl V))
  obtain ⟨E, hE, hn⟩ := hE
  have hER : E ⊆ Rl V := by
    obtain ⟨S, l, i, -, -, rfl⟩ := hE
    exact fun x hx => (mem_cdA.1 hx).1
  have hn' : E ∉ gdM V := fun h1 => hn ((h.isGoodCl_gdM hD).scs h1).1
  obtain ⟨_, _, _, hc⟩ := exists_isCritNode_of_code h hD hE hn'
  obtain ⟨X, φ, hX⟩ := h.exists_isSuslinCore hD (smallCodes_of_ordDet hO h hDC hER hn') hc
    fun _ hT hY hL => not_isSuslin_compl_of_ordDet hO h hDC hT hY hL
  exact ⟨hX.suslinTop h hD⟩

end Codes

end DerivedModel
