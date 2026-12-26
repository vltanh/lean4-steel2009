module

public import DerivedModel.Section7.Theorem7_1OrdDet
public import DerivedModel.Section7.Theorem7_2SuslinTop

/-!
# Inner models of a model of `AD⁺` with a largest class of Suslin sets

Let `V` be a model of `AD⁺`.

* `IsInfBorel.exists_small_code`: every `∞`-Borel set of reals has a code on an ordinal below `Θ`. The nodes
  of an irredundant code that can be reached from a given node are images of finite sequences of reals.
* `OrdDet.of_submodel`: Ordinal Determinacy passes to the transitive submodels with the same reals.
* `ADPlus.exists_inner`: for a set `D` of reals, an `∞`-Borel set `E` and an ordinal below `Θ` there is a set
  `F` of reals such that `L(F, ℝ)` satisfies `AD`, dependent choice and Ordinal Determinacy and contains `D`,
  `E` with a code of `E`, and the subsets of the ordinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Codes on ordinals below `Θ` -/

section SmallCode

variable {V : Type u} [L.Structure V] [IsZF V] {S l i E : V}

/-- The least successor of the node `k` that is true at the real `x`. -/
noncomputable def lsuc (S x k : V) : V := lst fun j => j ∈ app S k ∧ Tru S x j

@[defn] protected theorem DT.lsuc {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => lsuc (f c) (g c) (h c) := by unfold DerivedModel.lsuc; prove_def

/-- The node that is reached from `i` along the finite sequence `s` of reals. -/
noncomputable def ndAt (S i s n : V) : V := natRec i (fun m k => lsuc S (app s m) k) n

@[defn] protected theorem DT.ndAt {n : ℕ} {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DT fun c => ndAt (f c) (g c) (h c) (k c) := by
  unfold DerivedModel.ndAt; prove_def

theorem ndAt_empty (S i s : V) : ndAt S i s ∅ = i := natRec_empty (by prove_def)

theorem ndAt_succ {s n : V} (hn : n ∈ (omega : V)) :
    ndAt S i s (succ n) = lsuc S (app s n) (ndAt S i s n) := natRec_succ (by prove_def) hn

theorem ndAt_congr {s s' n : V} (hn : n ∈ (omega : V)) (h : ∀ m, m ∈ n → app s m = app s' m) :
    ndAt S i s n = ndAt S i s' n := by
  refine omega_induction (P := fun n => (∀ m, m ∈ n → app s m = app s' m) → ndAt S i s n = ndAt S i s' n)
    (by prove_def) (fun _ => by rw [ndAt_empty, ndAt_empty]) (fun n hn ih h => ?_) hn h
  rw [ndAt_succ hn, ndAt_succ hn, ih fun m hm => h m (mem_succ.2 (.inl hm)), h n (mem_succ.2 (.inr rfl))]

/-- The nodes that can be reached from `i` in an irredundant code, with the atoms, form a part of the code
that is an image of the reals. -/
theorem exists_part_isImR (hS : IsCode S l) (hi : i ∈ l) :
    ∃ H, IsCdPart (irr S l) l H ∧ i ∈ H ∧ IsImR H := by
  have hS' := hS.irr
  have hl0 : (∅ : V) ∈ l := hS.omega_subset _ empty_mem_omega
  obtain ⟨N, hN⟩ : ∃ N, N = sep l fun j => ∃ s, s ∈ FinSeq (Rl V) ∧ j = ndAt (irr S l) i s (dom s) := ⟨_, rfl⟩
  have hNm : ∀ j, j ∈ N ↔ j ∈ l ∧ ∃ s, s ∈ FinSeq (Rl V) ∧ j = ndAt (irr S l) i s (dom s) := fun j => by
    rw [hN, mem_sep]
  have hiN : i ∈ N := (hNm i).2 ⟨hi, ∅, empty_mem_FinSeq _, by rw [dom_empty, ndAt_empty]⟩
  refine ⟨omega ∪ N, ⟨fun z hz => (mem_union.1 hz).elim (hS.omega_subset z) fun h => ((hNm z).1 h).1,
    fun z hz => mem_union.2 (.inl hz), fun k hk j hj => ?_⟩, mem_union.2 (.inr hiN),
    isImR_omega.union (IsImR.of_cover isImR_Rl.FinSeq ⟨i, hiN⟩
      (F := fun s => ndAt (irr S l) i s (dom s)) fun j hj => ?_)⟩
  · rcases mem_union.1 hk with hk | hk
    · exact mem_union.2 (.inl (isOrd_omega.1 k hk j (hS'.sub k (hS.omega_subset k hk) j hj)))
    · obtain ⟨hkl, s, hs, rfl⟩ := (hNm k).1 hk
      obtain ⟨x, hx, h1, h2⟩ := hS.exists_of_mem_irr hkl hj
      refine mem_union.2 (.inr ((hNm j).2 ⟨hS'.mem_of_mem hkl hj, snoc s x, snoc_mem_FinSeq hs hx, ?_⟩))
      obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
      have hjO : IsOrd j := hS.isOrd.mem (hS'.mem_of_mem hkl hj)
      rw [dom_snoc hs hx, ndAt_succ hd, app_snoc_last hsf hx,
        ndAt_congr (s' := s) hd fun m hm => app_snoc_of_mem hsf hx hm]
      exact lst_eq_iff.2 (.inl ⟨hjO, ⟨hj, h1⟩, fun k hk hk' => h2 k hk'.1 hk hk'.2⟩)
  · obtain ⟨-, s, hs, rfl⟩ := (hNm j).1 hj
    exact ⟨s, hs, rfl⟩

/-- **Every `∞`-Borel set of reals has a code on an ordinal below `Θ`.** -/
theorem IsInfBorel.exists_small_code (hE : IsInfBorel E) :
    ∃ S l i : V, IsCode S l ∧ i ∈ l ∧ cdA S i = E ∧ IsImR l := by
  obtain ⟨S, l, i, hS, hi, h1⟩ := hE
  obtain ⟨H, hH, hiH, hI⟩ := exists_part_isImR hS hi
  have hS' := hS.irr
  refine ⟨cpC (irr S l) H, col H H, col H i, hH.isCode_cpC hS', col_mem_col hiH hiH,
    by rw [hH.cdA_cpC hS' hiH, hS.cdA_irr hi, h1], hI.image (F := col H) (fun j hj => col_mem_col hj hj)
      fun a ha => ?_⟩
  obtain ⟨j, hj, -, rfl⟩ := mem_col.1 ha
  exact ⟨j, hj, rfl⟩

end SmallCode

/-! ### Submodels with the same reals -/

section Submodel

variable {W V : Type u} [L.Structure W] [L.Structure V] [IsZF W] [IsZF V] {e : EndEmb W V}

/-- The subsets of a set that injects into an infinite ordinal below the `Θ` of the submodel are the same
in both models, by the Coding Lemma. -/
theorem exists_eq_of_subset_of_isImR (hR : e (Rl W) = Rl V) (hA : AD V) {κ Y : W} (hκ : IsOrd κ)
    (hI : IsImR κ) (hY : Y ≼ᶜ κ) {S : V} (hS : S ⊆ e Y) : ∃ S', S' ⊆ Y ∧ S = e S' := by
  obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm hκ).1 hI
  exact e.exists_eq_of_subset_of_AD' hR hA (Subset.refl _) hg hY hS

/-- **Ordinal Determinacy passes to a transitive submodel with the same reals.** -/
theorem OrdDet.of_submodel (hR : e (Rl W) = Rl V) (hA : AD V) (hO : OrdDet V) : OrdDet W := by
  intro θ l f A hθ hl hl0 hf hAR
  have hlO : IsOrd l := hθ.1.mem hl
  -- the subsets of the sets that inject into the infinite ordinal `l ∪ ω`
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = l ∪ omega := ⟨_, rfl⟩
  have hκ : IsOrd κ := hκe ▸ hlO.union isOrd_omega
  have hκI : IsImR κ := hκe ▸ (hθ.isImR hl hl0).union isImR_omega
  have hκω : omega ⊆ κ := fun z hz => hκe ▸ mem_union.2 (.inr hz)
  have hlκ : l ≼ᶜ κ := leC_of_subset fun z hz => hκe ▸ mem_union.2 (.inl hz)
  have hP : ∀ {Y : W} {S : V}, Y ≼ᶜ κ → S ⊆ e Y → ∃ S', S' ⊆ Y ∧ S = e S' :=
    fun hY hS => exists_eq_of_subset_of_isImR hR hA hκ hκI hY hS
  have hsq : ∀ {a b : W}, a ≼ᶜ κ → b ≼ᶜ κ → prod a b ≼ᶜ κ := fun ha hb =>
    (prod_leC ha hb).trans (square_leC_ord hκ hκω)
  -- the plays and the strategies
  have hplay : ∀ p, IsFunc p omega (e l) → ∃ p', IsFunc p' omega l ∧ p = e p' := fun p hp => by
    obtain ⟨p', -, rfl⟩ := hP (Y := prod omega l) (hsq (leC_of_subset hκω) hlκ) (S := p) fun z hz => by
      rw [e.map_prod, e.map_omega]; exact hp.1 z hz
    exact ⟨p', e.isFunc_iff.1 (by rw [e.map_omega]; exact hp), rfl⟩
  have hstr : ∀ σ, IsFunc σ (FinSeq (e l)) (e l) → ∃ σ', IsFunc σ' (FinSeq l) l ∧ σ = e σ' := fun σ hσ => by
    obtain ⟨σ', -, rfl⟩ := hP (Y := prod (FinSeq l) l)
      (hsq (FinSeq_leC_of_leC hlκ hκ hκω) hlκ) (S := σ) fun z hz => by
        rw [e.map_prod, e.map_FinSeq]; exact hσ.1 z hz
    exact ⟨σ', e.isFunc_iff.1 (by rw [e.map_FinSeq]; exact hσ), rfl⟩
  have hfun : e (funcs omega l) = funcs omega (e l) := e.eq_of fun p => by
    constructor
    · intro hp
      obtain ⟨p', hp', rfl⟩ := hplay p (mem_funcs.1 hp)
      exact ⟨p', mem_funcs.2 hp', rfl⟩
    · rintro ⟨p', hp', rfl⟩
      have h1 := e.isFunc_iff.2 (mem_funcs.1 hp')
      rw [e.map_omega] at h1
      exact mem_funcs.2 h1
  have hcts : IsCtsM (e l) (e f) := by
    refine ⟨by rw [← hfun, ← hR, e.isFunc_iff]; exact hf.1, fun p k hp hk => ?_⟩
    rw [← hfun] at hp
    obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    obtain ⟨m, hm, h1⟩ := hf.2 p k hp' hk'
    refine ⟨e m, e.mem_omega_iff.2 hm, fun q hq h2 => ?_⟩
    rw [← hfun] at hq
    obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq
    rw [← e.map_rst, ← e.map_rst, e.eq_iff] at h2
    rw [← e.map_app, ← e.map_app, ← e.map_app, ← e.map_app, h1 q hq' h2]
  have hpay : e (sep (funcs omega l) fun p => app f p ∈ A) =
      sep (funcs omega (e l)) fun p => app (e f) p ∈ e A := by
    rw [← hfun]
    exact e.map_sep fun p _ => by rw [← e.map_app, e.mem_iff]
  have hwin : ∀ {σ : V} {E B : W}, Wins (e l) σ (e E) (e B) → ∃ τ, Wins l τ E B := fun {σ E B} h => by
    obtain ⟨τ, hτ, rfl⟩ := hstr σ h.1
    refine ⟨τ, hτ, fun x hx hx' => e.mem_iff.1 (h.2 (e x) ?_ fun n hn hnE => ?_)⟩
    · have h1 := e.isFunc_iff.2 hx
      rwa [e.map_omega] at h1
    · obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      rw [← e.map_app, hx' n hn' (e.mem_iff.1 hnE), e.map_app, e.map_rst]
  obtain ⟨θ', hθ'⟩ := exists_isTheta (V := V)
  have h1 := hO θ' (e l) (e f) (e A) hθ'
    (hθ'.mem_of_isImR (e.isOrd_iff.2 hlO) (e.isImR hR (hθ.isImR hl hl0)))
    (fun h => hl0 (e.inj (by rw [h, e.map_empty]))) hcts (by rw [← hR]; exact e.subset_iff.2 hAR)
  rw [← hpay, ← e.map_evs] at h1
  refine h1.imp (fun ⟨σ, hσ⟩ => hwin hσ) fun ⟨σ, hσ⟩ => hwin (σ := σ) ?_
  rwa [e.map_sdiff, e.map_sdiff, e.map_omega, hfun]

/-- An infinitary code on an ordinal below the `Θ` of the submodel belongs to the submodel. -/
theorem exists_code_of_submodel (hR : e (Rl W) = Rl V) (hA : AD V) {S i : V} {l : W} (hl : IsOrd l)
    (hI : IsImR l) (hS : IsCode S (e l)) (hi : i ∈ e l) :
    ∃ E : W, IsInfBorel E ∧ e E = cdA S i := by
  have hω : omega ⊆ l := e.subset_iff.1 (by rw [e.map_omega]; exact hS.omega_subset)
  obtain ⟨S, rfl, hS'⟩ := e.exists_eq_isCode hl hω
    (fun Y X hY hX => exists_eq_of_subset_of_isImR hR hA hl hI hY hX) (.refl l) hS
  obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
  exact ⟨cdA S i, ⟨S, l, i, hS', hi', rfl⟩, e.map_cdA hR⟩

/-- A norm of `V` on the reals whose relation belongs to the submodel has a length of the submodel. -/
theorem exists_isNm_of_submodel (hR : e (Rl W) = Rl V) {g α : V} {R : W} (hg : IsNm (Rl V) g α)
    (h : e R = nmR g) : ∃ g' α' : W, IsNm (Rl W) g' α' ∧ e α' = α ∧ e g' = g := by
  have hr : ∀ {x}, x ∈ Rl W → e x ∈ Rl V := fun hx => hR ▸ e.mem_iff.2 hx
  have h1 : ∀ x y, x ∈ Rl W → y ∈ Rl W → (jn x y ∈ R ↔ app g (e x) ⊆ app g (e y)) := fun x y hx hy => by
    rw [← jn_mem_nmR (hr hx) (hr hy), ← h, ← e.map_jn hx hy, e.mem_iff]
  have hO : ∀ {x}, x ∈ Rl W → IsOrd (app g (e x)) := fun hx => hg.isOrd_app (hr hx)
  obtain ⟨g', α', hg', h2⟩ := exists_norm (X := Rl W) (R := fun x y => jn x y ∈ R)
    (fun x y hx hy => by
      rw [h1 x y hx hy, h1 y x hy hx]
      exact ((hO hx).mem_or_subset (hO hy)).imp_left fun h => (hO hy).1 _ h)
    (fun x y z hx hy hz => by
      rw [h1 x y hx hy, h1 y z hy hz, h1 x z hx hz]; exact fun h h' => Subset.trans h h')
    (fun B hB ⟨x, hx⟩ => by
      obtain ⟨a, -, ⟨y, hy, rfl⟩, h3⟩ := (hO (hB x hx)).exists_least
        (P := fun a => ∃ y, y ∈ e B ∧ app g y = a) ⟨e x, e.mem_iff.2 hx, rfl⟩
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      refine ⟨y, hy', fun z hz => (h1 y z (hB y hy') (hB z hz)).2 ?_⟩
      exact ((hO (hB z hz)).mem_or_subset (hO (hB y hy'))).resolve_left fun h4 =>
        h3 _ h4 ⟨e z, e.mem_iff.2 hz, rfl⟩)
  have hg'' : IsNm (Rl V) (e g') (e α') := hR ▸ e.isNm_iff.2 hg'
  obtain ⟨h3, h4⟩ := hg''.unique hg fun x y hx hy => by
    rw [← hR] at hx hy
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
    rw [← h1 x y hx' hy', h2 x y hx' hy', ← e.map_app, ← e.map_app, e.subset_iff]
  exact ⟨g', α', hg', h4, h3⟩

/-- The sections of a set of reals of the submodel. -/
theorem map_tsec_of_eq (hR : e (Rl W) = Rl V) (i : ℕ) (F : W) : e (tsec i F) = tsec i (e F) := by
  rw [tsec, tsec, ← hR]
  exact e.map_sep fun y hy => by
    rw [← e.map_num i, ← e.map_mk (num_mem_omega i) hy, e.mem_iff]

end Submodel

/-! ### The inner models -/

section Inner

variable {V : Type u} [L.Structure V] [IsZF V] {D E F lam θ : V}

theorem InL.emb_Rl (F : V) : InL.emb (opair F (Rl V)) (Rl _) = Rl V :=
  (InL.emb (opair F (Rl V))).map_Rl_eq fun _ hx => InL.exists_real F hx

/-- **The inner models.** Let `V` be a model of `AD⁺`, `D` and `E` sets of reals and `lam < Θ`. There is a
set `F` of reals such that `L(F, ℝ)` satisfies `AD`, dependent choice and Ordinal Determinacy, contains `D`,
and contains `E` with an infinitary code of `E`. An infinite ordinal below the `Θ` of `L(F, ℝ)` is at least
`lam`, so all the subsets of `lam` in `V` belong to `L(F, ℝ)` (`exists_eq_of_subset_of_isImR`). -/
theorem ADPlus.exists_inner (h : ADPlus V) (hD : D ⊆ Rl V) (hE : E ⊆ Rl V) (hθ : IsTheta θ)
    (hlam : lam ∈ θ) : ∃ F, F ⊆ Rl V ∧ AD (classSub (InL (opair F (Rl V)))) ∧
      DC (classSub (InL (opair F (Rl V)))) ∧ OrdDet (classSub (InL (opair F (Rl V)))) ∧
      (∃ D', InL.emb (opair F (Rl V)) D' = D) ∧
      (∃ E', IsInfBorel E' ∧ InL.emb (opair F (Rl V)) E' = E) ∧
      ∃ κ : classSub (InL (opair F (Rl V))), IsOrd κ ∧ omega ⊆ κ ∧ IsImR κ ∧
        lam ⊆ InL.emb (opair F (Rl V)) κ := by
  obtain ⟨S, l, i, hS, hi, hSE, hl⟩ := IsInfBorel.exists_small_code (h.infBorel E hE)
  -- a norm of the reals onto an ordinal that is large enough
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = lam ∪ l := ⟨_, rfl⟩
  have hlθ : l ∈ θ := hθ.mem_of_isImR hS.isOrd hl
  have hκθ : κ ∈ θ := hκe ▸ hθ.1.union_mem hlam hlθ
  have hκ : IsOrd κ := hθ.1.mem hκθ
  have hlκ : l ⊆ κ := fun z hz => hκe ▸ mem_union.2 (.inr hz)
  have hκω : omega ⊆ κ := Subset.trans hS.omega_subset hlκ
  obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm hκ).1
    (hθ.isImR hκθ fun h0 => notMem_empty ∅ (h0 ▸ hκω _ empty_mem_omega))
  obtain ⟨F, hF, hFs⟩ := exists_tsec 2 (fun n => if n = 0 then D else nmR g) fun n => by
    split_ifs; exacts [hD, nmR_subset g]
  have hR := InL.emb_Rl F
  obtain ⟨F', hF'⟩ : ∃ F' : classSub (InL (opair F (Rl V))), InL.emb (opair F (Rl V)) F' = F :=
    ⟨InL.set F, rfl⟩
  have hs : ∀ n, n < 2 → InL.emb (opair F (Rl V)) (tsec n F') = if n = 0 then D else nmR g :=
    fun n hn => by rw [map_tsec_of_eq hR, hF', hFs n hn]
  obtain ⟨g', κ', hg', hκ', -⟩ := exists_isNm_of_submodel hR hg (hs 1 (by decide))
  have hκ'O : IsOrd κ' := hg'.1
  have hex : ∀ x, x ∈ Rl V → ∃ y, InL.emb (opair F (Rl V)) y = x := fun _ hx => InL.exists_real F hx
  have hκ'I := hg'.isImR
  refine ⟨F, hF, EndEmb.ad _ hex h.ad, dc_inL hF h.dc, OrdDet.of_submodel hR h.ad h.ordDet,
    ⟨_, hs 0 (by decide)⟩, ?_, κ', hκ'O, ?_, hκ'I, fun z hz => hκ' ▸ hκe ▸ mem_union.2 (.inl hz)⟩
  · obtain ⟨l', hl', rfl⟩ : ∃ l', l' ∈ succ κ' ∧ InL.emb (opair F (Rl V)) l' = l := by
      have h1 : l ∈ InL.emb (opair F (Rl V)) (succ κ') := by
        rw [EndEmb.map_succ, hκ']
        exact mem_succ.2 (((hS.isOrd.subset_iff hκ).1 hlκ))
      obtain ⟨l', hl', h2⟩ := (InL.emb (opair F (Rl V))).mem_map.1 h1
      exact ⟨l', hl', h2.symm⟩
    have hl'O : IsOrd l' := hκ'O.succ.mem hl'
    have hl'I : IsImR l' := hκ'I.of_subset
      ((mem_succ.1 hl').elim (fun h1 => hκ'O.1 _ h1) fun h1 => h1 ▸ Subset.refl _)
      ⟨∅, (InL.emb (opair F (Rl V))).mem_iff.1
        (by rw [EndEmb.map_empty]; exact hS.omega_subset _ empty_mem_omega)⟩
    obtain ⟨E', hE', h1⟩ := exists_code_of_submodel hR h.ad hl'O hl'I hS hi
    exact ⟨E', hE', h1.trans hSE⟩
  · rw [← (InL.emb (opair F (Rl V))).subset_iff, EndEmb.map_omega, hκ']; exact hκω

end Inner

end DerivedModel
