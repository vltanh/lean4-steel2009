module

public import DerivedModel.Basic.SharpExistenceRemarkable
public import SetModel.Determinacy.PartitionMeasures

/-!
# Rowbottom's theorem in ZF

Let `U` be a normal ultrafilter on the uncountable regular cardinal `l` (`Sharp.IsNU`). Everything
is proved in ZF. The usual proofs choose a set in `U` for each finite sequence of ordinals. Here the
set is definable from the value that a function takes almost everywhere (`Sharp.aeVal`).

* `Sharp.IsNU.const`: a function on `l` with fewer than `l` values is constant on a set in `U`.
* `Sharp.IsNU.of_isClub`: `U` contains the clubs.
* `Sharp.IsNU.diag`: `U` is closed under the diagonal intersections of families that are indexed by
  the finite sequences of ordinals below `l`.
* `Sharp.IsNU.homog`: if for each natural number `n` a function on the increasing sequences of the
  length `n + 1` has fewer than `l` values, then one set in `U` is homogeneous for all of them.
* `Sharp.IsNU.isLrg`: the sets in `U` satisfy the conditions of `Sharp.IsLrg`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {l U f g A E S γ : V}

/-- `U` is a normal ultrafilter on `l`: an ultrafilter on `l` that contains no singleton, that is
closed under the intersections of fewer than `l` sets, and such that every function `f` with
`f(α) < α` on a set in `U` is constant on a set in `U`. -/
structure IsNU (l U : V) : Prop where
  ult : IsUltOn l U
  nonprincipal : ∀ ξ, ξ ∈ l → upair ξ ξ ∉ U
  compl : ∀ I F, SizeLt I l → (∀ i, i ∈ I → app F i ∈ U) →
    sep l (fun α => ∀ i, i ∈ I → α ∈ app F i) ∈ U
  normal : ∀ f, sep l (fun α => app f α ∈ α) ∈ U → ∃ ξ, sep l (fun α => app f α = ξ) ∈ U

/-- A function with fewer than `l` values is constant almost everywhere. -/
theorem IsNU.const (h : IsNU l U) (hf : SizeLt (repl l (app f)) l) :
    ∃ ξ, ξ ∈ repl l (app f) ∧ sep l (fun α => app f α = ξ) ∈ U := by
  by_contra hc
  push Not at hc
  let F : V := lam (repl l (app f)) fun ξ => l \ sep l fun α => app f α = ξ
  have h1 := h.compl _ F hf fun i hi => by
    show app (lam _ _) i ∈ U
    rw [app_lam hi]
    exact (h.ult.dich _ fun z hz => ((mem_sep).1 hz).1).resolve_left (hc i hi)
  refine h.ult.ne ?_
  rwa [show sep l (fun α => ∀ i, i ∈ repl l (app f) → α ∈ app F i) = ∅ from
    eq_empty_iff.2 fun z hz => by
      obtain ⟨h2, h3⟩ := (mem_sep).1 hz
      have h4 : app f z ∈ repl l (app f) := (mem_repl).2 ⟨z, h2, rfl⟩
      have h5 : z ∈ app (lam _ _) (app f z) := h3 _ h4
      rw [app_lam h4] at h5
      exact (mem_sdiff.1 h5).2 ((mem_sep).2 ⟨h2, rfl⟩)] at h1

/-- The value that the function `g` on `l` takes almost everywhere. -/
noncomputable def aeVal (l U g : V) : V :=
  sUnion (sep (repl l (app g)) fun v => sep l (fun α => app g α = v) ∈ U)

@[defn] theorem _root_.SetModel.DT.sharpAeVal {m : ℕ} {f₁ f₂ f₃ : (Fin m → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => aeVal (f₁ c) (f₂ c) (f₃ c) := by unfold aeVal; prove_def

theorem IsNU.aeVal_spec (h : IsNU l U) (hg : SizeLt (repl l (app g)) l) :
    aeVal l U g ∈ repl l (app g) ∧ sep l (fun α => app g α = aeVal l U g) ∈ U := by
  obtain ⟨ξ, h1, h2⟩ := h.const hg
  have h3 : aeVal l U g = ξ := by
    have h4 : sep (repl l (app g)) (fun v => sep l (fun α => app g α = v) ∈ U) = upair ξ ξ :=
      ext fun v => by
        rw [mem_sep, mem_upair, or_self]
        refine ⟨fun ⟨h5, h6⟩ => ?_, fun h5 => h5 ▸ ⟨h1, h2⟩⟩
        obtain ⟨α, hα⟩ := h.ult.nonempty (h.ult.inter _ _ h2 h6)
        obtain ⟨h9, h10⟩ := mem_inter.1 hα
        exact ((mem_sep).1 h10).2.symm.trans ((mem_sep).1 h9).2
    rw [aeVal, h4]
    exact ext fun z => by simp [mem_sUnion, mem_upair]
  rw [h3]; exact ⟨h1, h2⟩

/-! ### Clubs -/

/-- Almost all ordinals below `l` are above a given one. -/
theorem IsNU.gt (h : IsNU l U) (hl : SmallCard l) (hγ : γ ∈ l) : sep l (fun α => γ ∈ α) ∈ U := by
  have hsub : ∀ {ξ}, ξ ∈ succ γ → ξ ∈ l := fun hξ => hl.isOrd.trans hξ (hl.succ_mem hγ)
  have h1 := h.compl (succ γ) (lam (succ γ) fun ξ => l \ upair ξ ξ) ⟨_, hl.succ_mem hγ, .refl _⟩
    fun ξ hξ => by
      rw [app_lam hξ]
      exact (h.ult.sdiff_mem_iff fun z hz => by
        rw [mem_upair, or_self] at hz; exact hz ▸ hsub hξ).2 (h.nonprincipal ξ (hsub hξ))
  refine h.ult.up _ _ h1 (fun α hα => ?_) fun z hz => ((mem_sep).1 hz).1
  obtain ⟨h2, h3⟩ := (mem_sep).1 hα
  have h4 : α ∉ succ γ := fun h5 => by
    have h6 := h3 α h5
    rw [app_lam h5] at h6
    exact (mem_sdiff.1 h6).2 (mem_upair.2 (.inl rfl))
  refine (mem_sep).2 ⟨h2, ?_⟩
  rcases (hl.isOrd.mem h2).trichotomy (hl.isOrd.mem hγ) with h6 | h6 | h6
  · exact (h4 (mem_succ.2 (.inl h6))).elim
  · exact (h4 (mem_succ.2 (.inr h6))).elim
  · exact h6

/-- **A normal ultrafilter contains the clubs.** For `α` outside the club, the least upper bound of
the elements of the club below `α` is a regressive function. -/
theorem IsNU.of_isClub (h : IsNU l U) (hl : SmallCard l) (hE : IsClub l E) : E ∈ U := by
  by_contra hc
  have h1 := h.ult.inter _ _ ((h.ult.sdiff_mem_iff hE.1).2 hc)
    (h.gt hl (hl.isOrd.trans empty_mem_omega hl.2.1))
  let Q : V → V → Prop := fun α ξ => ξ ∈ α ∧ ∀ β, β ∈ E → β ∈ α → ξ ∉ β
  have h2 : ∀ α, α ∈ (l \ E) ∩ sep l (fun α => ∅ ∈ α) → α ∈ l ∧ Q α (lst (Q α)) := fun α hα => by
    obtain ⟨h3, h4⟩ := mem_inter.1 hα
    obtain ⟨h5, h6⟩ := mem_sdiff.1 h3
    obtain ⟨ξ, h7⟩ : ∃ ξ, Q α ξ := by
      by_contra h7
      refine h6 (hE.2.2 α h5 ⟨_, ((mem_sep).1 h4).2⟩ fun ξ hξ => ?_)
      by_contra h8
      exact h7 ⟨ξ, hξ, fun β hβ hβα hξβ => h8 ⟨β, hβ, hβα, hξβ⟩⟩
    exact ⟨h5, (lst_spec (P := Q α) ((hl.isOrd.mem h5).mem h7.1) h7).2.1⟩
  obtain ⟨ξ, h3⟩ := h.normal (lam l fun α => lst (Q α)) (h.ult.up _ _ h1 (fun α hα => by
    obtain ⟨h4, h5⟩ := h2 α hα
    exact (mem_sep).2 ⟨h4, by rw [app_lam h4]; exact h5.1⟩) fun z hz => ((mem_sep).1 hz).1)
  have h4 : ∀ {α}, α ∈ sep l (fun α => app (lam l fun α => lst (Q α)) α = ξ) →
      α ∈ (l \ E) ∩ sep l (fun α => ∅ ∈ α) → α ∈ l ∧ Q α ξ := fun {α} hα hα' => by
    obtain ⟨h5, h6⟩ := h2 α hα'
    have h7 := ((mem_sep).1 hα).2
    rw [app_lam h5] at h7
    exact ⟨h5, h7 ▸ h6⟩
  obtain ⟨α, hα⟩ := h.ult.nonempty (h.ult.inter _ _ h3 h1)
  obtain ⟨h5, h6⟩ := h4 (mem_inter.1 hα).1 (mem_inter.1 hα).2
  obtain ⟨β, hβ, h7⟩ := hE.2.1 ξ (hl.isOrd.trans h6.1 h5)
  obtain ⟨α', hα'⟩ := h.ult.nonempty (h.ult.inter _ _ (h.ult.inter _ _ h3 h1) (h.gt hl (hE.1 _ hβ)))
  obtain ⟨h8, h9⟩ := mem_inter.1 hα'
  exact (h4 (mem_inter.1 h8).1 (mem_inter.1 h8).2).2.2 β hβ ((mem_sep).1 h9).2 h7

/-! ### Homogeneous sets -/

/-- **Diagonal intersections** over finite sequences. If the set is not in `U`, then the least bad
sequence `σ(β)` of elements of `β` has the same length and the same values for almost all `β`. -/
theorem IsNU.diag (h : IsNU l U) (hl : SmallCard l) (hA : ∀ s, s ∈ FinSeq l → app A s ∈ U) :
    sep l (fun β => ∀ s, s ∈ FinSeq β → β ∈ app A s) ∈ U := by
  have hlO := hl.isOrd
  set D := sep l (fun β => ∀ s, s ∈ FinSeq β → β ∈ app A s) with hD
  by_contra hcon
  have hB := (h.ult.sdiff_mem_iff (Z := D) fun z hz => ((mem_sep).1 hz).1).2 hcon
  obtain ⟨e, he, hinj⟩ := FinSeq_leC_ord hlO (hlO.1 _ hl.2.1)
  let Q : V → V → Prop := fun β ξ => ∃ s, s ∈ FinSeq β ∧ β ∉ app A s ∧ app e s = ξ
  let σ : V → V := fun β => sUnion (sep (FinSeq β) fun s => app e s = lst (Q β))
  have hσd : DT fun c : Fin 1 → V => σ (c 0) := by prove_def
  have hσd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => σ (f c) :=
    fun hf => hσd.subst (t := fun _ => _) fun _ => hf
  have hsub : ∀ {β s}, β ∈ l → s ∈ FinSeq β → s ∈ FinSeq l := fun hβ hs =>
    FinSeq_mono (hlO.1 _ hβ) _ hs
  have hσ1 : ∀ β s, β ∈ l → s ∈ FinSeq β → app e s = lst (Q β) → σ β = s := fun β s hβ hs h1 => by
    have h2 : sep (FinSeq β) (fun s => app e s = lst (Q β)) = upair s s := ext fun t => by
      rw [mem_sep, mem_upair, or_self]
      exact ⟨fun ⟨h3, h4⟩ => hinj _ _ (hsub hβ h3) (hsub hβ hs) (h4.trans h1.symm),
        fun h3 => h3 ▸ ⟨hs, h1⟩⟩
    show sUnion _ = s
    rw [h2]; exact ext fun z => by simp [mem_sUnion, mem_upair]
  have hσ2 : ∀ β, β ∈ l → σ β ∈ FinSeq β := fun β hβ => by
    by_cases h1 : ∃ s, s ∈ FinSeq β ∧ app e s = lst (Q β)
    · obtain ⟨s, h2, h3⟩ := h1; rw [hσ1 β s hβ h2 h3]; exact h2
    · have h2 : σ β = ∅ := eq_empty_iff.2 fun z hz => by
        obtain ⟨s, h3, -⟩ := (mem_sUnion).1 hz
        exact h1 ⟨s, (mem_sep).1 h3⟩
      rw [h2]; exact empty_mem_FinSeq β
  have hσ3 : ∀ β, β ∈ l \ D → β ∉ app A (σ β) := fun β hβ => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hβ
    obtain ⟨s, h3, h4⟩ : ∃ s, s ∈ FinSeq β ∧ β ∉ app A s := by
      by_contra h3; push Not at h3; exact h2 ((mem_sep).2 ⟨h1, h3⟩)
    obtain ⟨t, h5, h6, h7⟩ :=
      (lst_spec (P := Q β) (hlO.mem (he.app_mem (hsub h1 h3))) ⟨s, h3, h4, rfl⟩).2.1
    rwa [hσ1 β t h1 h5 h7]
  -- the length is constant
  obtain ⟨m, hm, h1⟩ := h.const (f := lam l fun β => dom (σ β))
    (.mono (leC_of_subset fun z hz => by
      obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hz
      rw [app_lam hβ]; exact (mem_FinSeq_dom (hσ2 β hβ)).1) hl.omega_lt)
  have hmω : m ∈ (omega : V) := by
    obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hm
    rw [app_lam hβ]; exact (mem_FinSeq_dom (hσ2 β hβ)).1
  have hdom : ∀ β, β ∈ sep l (fun α => app (lam l fun β => dom (σ β)) α = m) →
      β ∈ l ∧ IsFunc (σ β) m β := fun β hβ => by
    obtain ⟨h2, h3⟩ := (mem_sep).1 hβ
    rw [app_lam h2] at h3
    exact ⟨h2, h3 ▸ (mem_FinSeq_dom (hσ2 β h2)).2⟩
  -- the values are constant
  obtain ⟨c, hc, h2⟩ :=
    exists_fn_of_mem_omega (R := fun i ξ => sep l (fun β => app (σ β) i = ξ) ∈ U) hmω fun i hi => by
      obtain ⟨ξ, h3⟩ := h.normal (lam l fun β => app (σ β) i) (h.ult.up _ _ h1 (fun β hβ => by
        obtain ⟨h4, h5⟩ := hdom β hβ
        exact (mem_sep).2 ⟨h4, by rw [app_lam h4]; exact h5.app_mem hi⟩)
          fun z hz => ((mem_sep).1 hz).1)
      refine ⟨ξ, h.ult.up _ _ h3 (fun β hβ => ?_) fun z hz => ((mem_sep).1 hz).1⟩
      obtain ⟨h4, h5⟩ := (mem_sep).1 hβ
      exact (mem_sep).2 ⟨h4, by rwa [app_lam h4] at h5⟩
  have h3 := h.compl m (lam m fun i => sep l fun β => app (σ β) i = app c i)
    ⟨omega, hl.2.1, leC_of_subset (isOrd_omega.1 _ hmω)⟩ fun i hi => by
      rw [app_lam hi]; exact h2 i hi
  have h4 := h.ult.inter _ _ (h.ult.inter _ _ h1 h3) hB
  have h5 : ∀ β, β ∈ (sep l (fun α => app (lam l fun β => dom (σ β)) α = m) ∩ sep l fun α =>
      ∀ i, i ∈ m → α ∈ app (lam m fun i => sep l fun β => app (σ β) i = app c i) i) ∩ (l \ D) →
      β ∈ l ∧ σ β = c ∧ β ∉ app A c := fun β hβ => by
    obtain ⟨h6, h7⟩ := mem_inter.1 hβ
    obtain ⟨h8, h9⟩ := mem_inter.1 h6
    obtain ⟨h10, h11⟩ := hdom β h8
    have h12 : σ β = c := h11.isFn.ext hc fun i hi => by
      have h13 := ((mem_sep).1 h9).2 i hi
      rw [app_lam hi] at h13
      exact ((mem_sep).1 h13).2
    exact ⟨h10, h12, h12 ▸ hσ3 β h7⟩
  obtain ⟨β, hβ⟩ := h.ult.nonempty h4
  obtain ⟨h6, h7, -⟩ := h5 β hβ
  exact h.ult.disjoint h4 (hA c (h7 ▸ hsub h6 (hσ2 β h6))) fun z hz => (h5 z hz).2.2

/-- **Rowbottom's theorem** for all finite lengths at once. Let `Γ₀(n, s) = F(n, s)`, and let
`Γₖ₊₁(n, s)` be the value that `Γₖ(n, s⌢β)` has for almost all `β`. On the diagonal intersection of
the sets of these `β`, the value `Γₖ(n, s)` depends only on `k`, `n` and the length of `s`. -/
theorem IsNU.homog (h : IsNU l U) (hl : SmallCard l) {F : V → V → V}
    (hF : DT fun c : Fin 2 → V => F (c 0) (c 1))
    (hr : ∀ n, n ∈ (omega : V) → SizeLt (repl (funcs (succ n) l) (F n)) l) :
    ∃ S, S ∈ U ∧ ∀ n, n ∈ (omega : V) → ∀ u, IncS u (succ n) S → ∀ u', IncS u' (succ n) S →
      F n u = F n u' := by
  classical
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun j => by fin_cases j; exacts [hf, hg]
  let Φ : V → V → V := fun n s => if s ∈ funcs (succ n) l then F n s else ∅
  have hΦ : DT fun c : Fin 2 → V => Φ (c 0) (c 1) :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  have hΦ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => Φ (f c) (g c) :=
    fun hf hg => hΦ.subst (t := ![_, _]) fun j => by fin_cases j; exacts [hf, hg]
  let P : V := prod omega (FinSeq l)
  let H : V → V → V := fun _ g => lam P fun p =>
    aeVal l U (lam l fun β => app g (opair (pfst p) (snoc (psnd p) β)))
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun j => by fin_cases j; exacts [hf, hg]
  let Γ : V → V := natRec (lam P fun p => Φ (pfst p) (psnd p)) H
  have hΓ : DT fun c : Fin 1 → V => Γ (c 0) :=
    .natRec (H := fun _ => H) (.const _) (hH' (.var 1) (.var 2)) (.var 0)
  have hΓ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Γ (f c) :=
    fun hf => hΓ.subst (t := fun _ => _) fun _ => hf
  have hP : ∀ {n s}, n ∈ (omega : V) → s ∈ FinSeq l → opair n s ∈ P := fun hn hs =>
    opair_mem_prod.2 ⟨hn, hs⟩
  have h0 : ∀ {n s}, n ∈ (omega : V) → s ∈ FinSeq l → app (Γ ∅) (opair n s) = Φ n s :=
    fun hn hs => by
      show app (natRec _ H ∅) _ = _
      rw [natRec_empty hH, app_lam (hP hn hs), pfst_opair, psnd_opair]
  have h1 : ∀ {k n s}, k ∈ (omega : V) → n ∈ (omega : V) → s ∈ FinSeq l →
      app (Γ (succ k)) (opair n s) = aeVal l U (lam l fun β => app (Γ k) (opair n (snoc s β))) :=
    fun {k n s} hk hn hs => by
      show app (natRec _ H (succ k)) _ = _
      rw [natRec_succ hH hk]
      show app (lam P _) _ = _
      rw [app_lam (hP hn hs), pfst_opair, psnd_opair]
  -- the values of the functions `Γₖ` are among the values of `Φ`
  let R : V → V := fun n => repl (FinSeq l) (Φ n)
  have hΦn : ∀ n, DT fun c : Fin 1 → V => Φ n (c 0) := fun n => hΦ' (.const _) (.var 0)
  have hR : ∀ {n}, n ∈ (omega : V) → SizeLt (R n) l := fun {n} hn => by
    refine SmallCard.subset (fun z hz => ?_) (hl.union (hr n hn) (hl.singleton ∅))
    obtain ⟨s, -, rfl⟩ := (mem_repl (hΦn n)).1 hz
    by_cases h2 : s ∈ funcs (succ n) l
    · exact mem_union.2 (.inl ((mem_repl (hF' (.const _) (.var 0))).2 ⟨s, h2, ite_eq_left h2⟩))
    · exact mem_union.2 (.inr (mem_upair.2 (.inl (ite_eq_right h2))))
  have hsz : ∀ {k n s}, s ∈ FinSeq l →
      (∀ t, t ∈ FinSeq l → app (Γ k) (opair n t) ∈ R n) →
      repl l (app (lam l fun β => app (Γ k) (opair n (snoc s β)))) ⊆ R n :=
    fun {k n s} hs h2 z hz => by
      obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hz
      rw [app_lam hβ]; exact h2 _ (snoc_mem_FinSeq hs hβ)
  have h2 : ∀ {k n s}, k ∈ (omega : V) → n ∈ (omega : V) → s ∈ FinSeq l →
      app (Γ k) (opair n s) ∈ R n := fun {k n s} hk hn hs => by
    refine omega_induction (P := fun k => ∀ s, s ∈ FinSeq l → app (Γ k) (opair n s) ∈ R n)
      (by prove_def) (fun s hs => ?_) (fun k hk ih s hs => ?_) hk s hs
    · rw [h0 hn hs]; exact (mem_repl (hΦn n)).2 ⟨s, hs, rfl⟩
    · rw [h1 hk hn hs]
      exact hsz hs ih _ (h.aeVal_spec (SmallCard.subset (hsz hs ih) (hR hn))).1
  have h3 : ∀ {k n s}, k ∈ (omega : V) → n ∈ (omega : V) → s ∈ FinSeq l →
      sep l (fun β => app (Γ k) (opair n (snoc s β)) = app (Γ (succ k)) (opair n s)) ∈ U :=
    fun {k n s} hk hn hs => by
      have h4 := (h.aeVal_spec (g := lam l fun β => app (Γ k) (opair n (snoc s β)))
        (SmallCard.subset (hsz hs fun t ht => h2 hk hn ht) (hR hn))).2
      rw [← h1 hk hn hs] at h4
      refine h.ult.up _ _ h4 (fun β hβ => ?_) fun z hz => ((mem_sep).1 hz).1
      obtain ⟨h5, h6⟩ := (mem_sep).1 hβ
      exact (mem_sep).2 ⟨h5, by rwa [app_lam h5] at h6⟩
  -- the diagonal intersection
  let W : V → V → V := fun q s => sep l fun β =>
    app (Γ (pfst q)) (opair (psnd q) (snoc s β)) = app (Γ (succ (pfst q))) (opair (psnd q) s)
  have hW : DT fun c : Fin 2 → V => W (c 0) (c 1) := by prove_def
  have hW' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => W (f c) (g c) :=
    fun hf hg => hW.subst (t := ![_, _]) fun j => by fin_cases j; exacts [hf, hg]
  let A : V := lam (FinSeq l) fun s => sep l fun α => ∀ q, q ∈ prod omega (omega : V) →
    α ∈ app (lam (prod omega (omega : V)) fun q => W q s) q
  have hA : ∀ s, s ∈ FinSeq l → app A s ∈ U := fun s hs => by
    show app (lam (FinSeq l) _) s ∈ U
    rw [app_lam hs]
    refine h.compl (prod omega (omega : V)) _ (hl.prod hl.omega_lt hl.omega_lt) fun q hq => ?_
    obtain ⟨k, n, hk, hn, rfl⟩ := mem_prod.1 hq
    rw [app_lam hq]
    simpa only [W, pfst_opair, psnd_opair] using h3 hk hn hs
  refine ⟨_, h.diag hl hA, ?_⟩
  set S := sep l (fun β => ∀ s, s ∈ FinSeq β → β ∈ app A s) with hSd
  have hSl : S ⊆ l := fun z hz => ((mem_sep).1 hz).1
  have hstep : ∀ {k n s β}, k ∈ (omega : V) → n ∈ (omega : V) → β ∈ S → s ∈ FinSeq β →
      app (Γ k) (opair n (snoc s β)) = app (Γ (succ k)) (opair n s) :=
    fun {k n s β} hk hn hβ hs => by
      obtain ⟨h5, h6⟩ := (mem_sep).1 hβ
      have h7 : β ∈ app (lam (FinSeq l) _) s := h6 s hs
      rw [app_lam (FinSeq_mono (hl.isOrd.1 _ h5) _ hs)] at h7
      have hq : opair k n ∈ prod omega (omega : V) := opair_mem_prod.2 ⟨hk, hn⟩
      have h8 := ((mem_sep).1 h7).2 _ hq
      rw [app_lam hq] at h8
      simpa only [W, pfst_opair, psnd_opair] using ((mem_sep).1 h8).2
  -- an increasing sequence of the length `m + 1` and its first `m` elements
  have hlast : ∀ {m u}, m ∈ (omega : V) → IncS u (succ m) S → IncS (rst u m) m S ∧
      rst u m ∈ FinSeq (app u m) ∧ app u m ∈ S ∧ snoc (rst u m) (app u m) = u :=
    fun {m u} hm hu => by
      have hmm : m ∈ succ m := mem_succ.2 (.inr rfl)
      have hms : m ⊆ succ m := fun z hz => mem_succ.2 (.inl hz)
      have h6 := hu.1.rst hms
      have h7 : ∀ i, i ∈ m → app (rst u m) i = app u i := fun i hi =>
        IsFunc.app_rst hu.1.isFn hms hi
      have h8 := hu.app_mem hmm
      refine ⟨⟨h6, fun b hb a ha => ?_⟩, mem_FinSeq.2 ⟨m, hm, h6.isFn.isFunc fun i hi => ?_⟩, h8,
        (isFunc_snoc h6 h8).isFn.ext hu.1.isFn fun i hi => ?_⟩
      · rw [h7 b hb, h7 a ((isOrd_of_mem_omega hm).1 b hb a ha)]; exact hu.mono ha (hms b hb)
      · rw [h7 i hi]; exact hu.mono hi hmm
      · rcases mem_succ.1 hi with hi | rfl
        · rw [app_snoc_of_mem h6 h8 hi, h7 i hi]
        · exact app_snoc_last h6 h8
  have h4 : ∀ m, m ∈ (omega : V) → ∀ k, k ∈ (omega : V) → ∀ n, n ∈ (omega : V) →
      ∀ u, IncS u m S → ∀ u', IncS u' m S → app (Γ k) (opair n u) = app (Γ k) (opair n u') :=
    fun m hm => by
      refine omega_induction (P := fun m => ∀ k, k ∈ (omega : V) → ∀ n, n ∈ (omega : V) →
        ∀ u, IncS u m S → ∀ u', IncS u' m S → app (Γ k) (opair n u) = app (Γ k) (opair n u'))
        (by prove_def) (fun k _ n _ u hu u' hu' => ?_) (fun m hm ih k hk n hn u hu u' hu' => ?_) hm
      · rw [hu.1.isFn.ext hu'.1.isFn fun i hi => (notMem_empty i hi).elim]
      · obtain ⟨h6, h7, h8, h9⟩ := hlast hm hu
        obtain ⟨h6', h7', h8', h9'⟩ := hlast hm hu'
        rw [← h9, ← h9', hstep hk hn h8 h7, hstep hk hn h8' h7']
        exact ih _ (succ_mem_omega hk) n hn _ h6 _ h6'
  intro n hn u hu u' hu'
  have h5 : ∀ {u}, IncS u (succ n) S → app (Γ ∅) (opair n u) = F n u := fun {u} hu => by
    have h6 : IsFunc u (succ n) l := hu.1.isFn.isFunc fun i hi => hSl _ (hu.app_mem hi)
    rw [h0 hn (mem_FinSeq.2 ⟨_, succ_mem_omega hn, h6⟩)]
    exact ite_eq_left (SetModel.mem_funcs.2 h6)
  rw [← h5 hu, ← h5 hu']
  exact h4 _ (succ_mem_omega hn) ∅ empty_mem_omega n hn u hu u' hu'

/-! ### The conditions for large sets -/

/-- An unbounded subset of an uncountable regular cardinal has an increasing enumeration. -/
theorem exists_incS_of_unbounded (hl : SmallCard l) (hS : S ⊆ l)
    (hu : ∀ α, α ∈ l → ∃ β, β ∈ S ∧ α ∈ β) : ∃ j, IncS j l S := by
  let Q : V → V → Prop := fun α β => β ∈ S ∧ α ∈ β
  have hQ : ∀ α, α ∈ l → Q α (lst (Q α)) := fun α hα => by
    obtain ⟨β, hβ⟩ := hu α hα
    exact (lst_spec (P := Q α) (hl.isOrd.mem (hS _ hβ.1)) hβ).2.1
  have hE := isClub_closed hl (F := fun α => lst (Q α)) (by prove_def) fun α hα => hS _ (hQ α hα).1
  obtain ⟨c, hc, hc1, -⟩ := hE.exists_enum hl
  have hcl : ∀ {ξ}, ξ ∈ l → app c ξ ∈ l := fun hξ => hE.1 _ (hc.app_mem hξ)
  refine ⟨lam l fun ξ => lst (Q (app c ξ)), incS_lam (by prove_def) hl.isOrd.1
    (fun ξ hξ => (hQ _ (hcl hξ)).1) fun η hη ξ hξ => ?_⟩
  have h1 := ((mem_sep).1 (hc.app_mem hη)).2.2 _ (hc1 ξ η hη hξ)
  exact (hl.isOrd.mem (hS _ (hQ _ (hcl hη)).1)).trans h1 (hQ _ (hcl hη)).2

/-- The sets in a normal ultrafilter are large. -/
theorem IsNU.isLrg (h : IsNU l U) (hl : SmallCard l) : IsLrg l (· ∈ U) where
  lim := hl.1.1
  sub _ hS := h.ult.sub _ hS
  inter _ _ h1 h2 := h.ult.inter _ _ h1 h2
  enum S hS := exists_incS_of_unbounded hl (h.ult.sub _ hS) fun α hα =>
    let ⟨β, hβ⟩ := h.ult.nonempty (h.ult.inter _ _ hS (h.gt hl hα))
    ⟨β, (mem_inter.1 hβ).1, ((mem_sep).1 (mem_inter.1 hβ).2).2⟩
  closed f hf := by
    have h1 := isClub_closed hl (F := SetModel.succ) (by prove_def) fun ξ hξ => hl.succ_mem hξ
    have h2 := isClub_closed hl (F := app f) (by prove_def) hf
    refine h.ult.up _ _ (h.of_isClub hl (h1.inter hl h2)) (fun α hα => ?_) fun α hα =>
      ((mem_sep).1 hα).1
    obtain ⟨h3, h4⟩ := mem_inter.1 hα
    obtain ⟨hαl, h5, h6⟩ := (mem_sep).1 h3
    exact (mem_sep).2 ⟨hαl, ⟨hl.isOrd.mem hαl, h5, h6⟩, ((mem_sep).1 h4).2.2⟩

end Sharp

end DerivedModel
