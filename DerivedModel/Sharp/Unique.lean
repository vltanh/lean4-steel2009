module

public import DerivedModel.Sharp.Wadge

/-!
# Sharps: uniqueness

* `Sharp.IsGam.eq_of_isGam`: the type of the indiscernibles and the length determine the sequence. The levels
  that two sequences with the same type generate are isomorphic transitive sets.
* `Sharp.IsGam.restr`: the first `γ` indiscernibles, for a limit ordinal `γ`.
* `IsSharp.unique`: there is at most one sharp. The sequences for two sharps of `C` define two increasing
  continuous functions on the ordinals, which have common fixed points.

The arguments are those for the sharp of a real in A. Kanamori, *The Higher Infinite*, Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V]
  {c c' s s' C S D A B B' α β γ ζ δ i i' j g v v' w n n' m r t t' a b d x y z X F : V}

/-! ### Environments that do not move the indices -/

/-- The identity on a finite set of indices gives an environment. -/
theorem IsLoc.env (h : IsLoc c s B α i) (hD : D ∈ fins α) :
    IsEnv₀ c B α α s i (lam D fun x => x) ∧ dom (lam D fun x => x) = D := by
  have hd : dom (lam D fun x => x) = D := (isFn_lam _).dom_eq
  refine ⟨⟨h, by rwa [hd], ?_, fun η hη ξ hξ hh => ?_⟩, hd⟩
  · rw [hd]
    exact (isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact fins_subset hD x hx
  · rw [hd] at hη hξ
    rwa [app_lam hη, app_lam hξ]

theorem ev_id (hn : n ∈ (omega : V)) (hv : IncS v (succ n) α) (hd : ∀ k, k ∈ succ n → app v k ∈ D) :
    ev X i (lam D fun x => x) (opair t v) = Fv X (cmp i v) n t := by
  rw [ev_opair hn hv, show cmp (lam D fun x => x) v = v from hv.isFn_cmp.ext hv.1.isFn fun k hk => by
    rw [hv.app_cmp hk, app_lam (hd k hk)] ]

/-- **Comparison of two sequences with the same type.** The values of two terms have the same `Δ₁`
relations for both sequences. -/
theorem fv_iff {P : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop} (hP : D1 P) (h : IsLoc c s B α i)
    (h' : IsLoc c' s' B α i') (hn : n ∈ (omega : V)) (hv : IncS v (succ n) α) (ht : t ∈ s) (ht' : t ∈ s')
    (hm : m ∈ (omega : V)) (hw : IncS w (succ m) α) (hr : r ∈ s) (hr' : r ∈ s') :
    P ⟨V⟩ ![Fv (opair c s) (cmp i v) n t, Fv (opair c s) (cmp i w) m r] ↔
      P ⟨V⟩ ![Fv (opair c' s') (cmp i' v) n t, Fv (opair c' s') (cmp i' w) m r] := by
  have hD : ran v ∪ ran w ∈ fins α := union_mem_fins (ran_mem_fins (succ_mem_omega hn) hv.1)
    (ran_mem_fins (succ_mem_omega hm) hw.1)
  have hvD : ∀ k, k ∈ succ n → app v k ∈ ran v ∪ ran w := fun k hk =>
    mem_union.2 (.inl (mem_ran.2 ⟨k, hv.1.opair_app_mem hk⟩))
  have hwD : ∀ k, k ∈ succ m → app w k ∈ ran v ∪ ran w := fun k hk =>
    mem_union.2 (.inr (mem_ran.2 ⟨k, hw.1.opair_app_mem hk⟩))
  obtain ⟨h1, h2⟩ := h.env hD
  obtain ⟨h1', -⟩ := h'.env hD
  have hfit : ∀ {s : V}, t ∈ s → r ∈ s → ∀ j, Fits s (lam (ran v ∪ ran w) fun x => x)
      ((![opair t v, opair r w] : Fin 2 → V) j) := fun ht hr => by
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change pfst (opair t v) ∈ _; rwa [pfst_opair]
    · change ∀ k, k ∈ dom (psnd (opair t v)) → app (psnd (opair t v)) k ∈ _
      rw [psnd_opair, hv.1.dom_eq, h2]; exact hvD
    · change pfst (opair r w) ∈ _; rwa [pfst_opair]
    · change ∀ k, k ∈ dom (psnd (opair r w)) → app (psnd (opair r w)) k ∈ _
      rw [psnd_opair, hw.1.dom_eq, h2]; exact hwD
  have h3 := ev_iff hP (S := s ∩ s') (a := ![opair t v, opair r w]) h.lim.1
    (fun x hx => h.sub x (mem_inter.1 hx).1) (Fin.forall_fin_two.2
      ⟨mem_Dt.2 ⟨_, _, _, mem_inter.2 ⟨ht, ht'⟩, hn, hv, rfl⟩,
        mem_Dt.2 ⟨_, _, _, mem_inter.2 ⟨hr, hr'⟩, hm, hw, rfl⟩⟩) h1 h1' (hfit ht hr) (hfit ht' hr')
  have h4 : ∀ {X i : V}, (fun j => ev X i (lam (ran v ∪ ran w) fun x => x)
      ((![opair t v, opair r w] : Fin 2 → V) j)) = ![Fv X (cmp i v) n t, Fv X (cmp i w) m r] := fun {X i} => by
    funext j
    fin_cases j
    · exact ev_id hn hv hvD
    · exact ev_id hm hw hwD
  rwa [h4, h4] at h3

/-! ### The sequence is determined by the type -/

/-- The values of the terms are the same for two sequences with the same type. -/
theorem IsGam.fv_eq (h : IsGam c s B α i) (h' : IsGam c' s B α i')
    (hl : IsLoc c s B α i) (hl' : IsLoc c' s B α i') (hn : n ∈ (omega : V)) (hv : IncS v (succ n) α)
    (ht : t ∈ s) : Fv (opair c s) (cmp i v) n t = Fv (opair c' s) (cmp i' v) n t := by
  suffices H : ∀ x, ∀ n, n ∈ (omega : V) → ∀ v, IncS v (succ n) α → ∀ t, t ∈ s →
      Fv (opair c s) (cmp i v) n t = x → Fv (opair c' s) (cmp i' v) n t = x from (H _ n hn v hv t ht rfl).symm
  intro x
  refine mem_induction (P := fun x => ∀ n, n ∈ (omega : V) → ∀ v, IncS v (succ n) α → ∀ t, t ∈ s →
      Fv (opair c s) (cmp i v) n t = x → Fv (opair c' s) (cmp i' v) n t = x) (by prove_def)
    (fun x ih n hn v hv t ht hx => ?_) x
  have hmem : ∀ {c i}, IsLoc c s B α i → Fv (opair c s) (cmp i v) n t ∈ Lv (opair c s) (app i (app v n)) :=
    fun hl => fv_mem rfl (by rw [hv.app_cmp (mem_succ.2 (.inr rfl))]
                             exact hl.isZFs _ (hv.app_mem (mem_succ.2 (.inr rfl))))
      (hv.app_cmp (mem_succ.2 (.inr rfl))).symm
  have hvn := hv.app_mem (mem_succ.2 (.inr rfl) : n ∈ succ n)
  have key : ∀ m, m ∈ (omega : V) → ∀ w, IncS w (succ m) α → ∀ r, r ∈ s →
      (Fv (opair c s) (cmp i w) m r ∈ x ↔ Fv (opair c' s) (cmp i' w) m r ∈ Fv (opair c' s) (cmp i' v) n t) :=
    fun m hm w hw r hr => by
      rw [← hx]
      exact fv_iff (P := fun A c => c 0 ∈ c 1) (.mem (.var 0) (.var 1)) hl hl' hm hw hr hr hn hv ht ht
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨m, hm, w, hw, r, hr, rfl⟩ := h'.gen α (mem_succ.2 (.inr rfl)) h.lim _ hvn z
      (isTrans_Lv _ _ _ (hmem hl') _ hz)
    have h1 := (key m hm w hw r hr).2 hz
    rwa [ih _ h1 m hm w hw r hr rfl]
  · obtain ⟨m, hm, w, hw, r, hr, rfl⟩ := h.gen α (mem_succ.2 (.inr rfl)) h.lim _ hvn z
      (isTrans_Lv _ _ _ (hmem hl) _ (hx ▸ hz))
    have h1 := (key m hm w hw r hr).1 hz
    rwa [ih _ hz m hm w hw r hr rfl] at h1

/-- The indiscernibles are values of terms. -/
theorem exists_fv_ind : ∃ K : ℕ, ∀ (A : ZModel.{u}) {c s B α i ξ : A}, IsLoc c s B α i → ξ ∈ α →
    Fv (opair c s) (cmp i (snoc (snoc ∅ ξ) (succ ξ))) (succ ∅) (SetModel.mk (num K) (cstR ∅)) = app i ξ := by
  obtain ⟨K, hK⟩ := exists_term.{u} (G := fun A c => c 3 = app (c 2) ∅) (.eq (.var 3) (.app (.var 2) .empty))
  refine ⟨K, fun A c s B α i ξ h hξ => ?_⟩
  have hu := incS_pair h.lim hξ
  have h01 : (∅ : A) ∈ succ ∅ := mem_succ.2 (.inr rfl)
  have h02 : (∅ : A) ∈ succ (succ ∅) := mem_succ.2 (.inl h01)
  have hsξ := h.lim.succ_mem hξ
  refine hK A h (succ_mem_omega empty_mem_omega) hu (h.cst_mem empty_mem_omega) ?_ fun y _ => ?_
  · rw [app_snoc_last (incS_single hξ).1 hsξ]
    exact h.app_mem_Lv hsξ (mem_succ.2 (.inr rfl))
  · change y = app (rst (cmp i _) (succ ∅)) ∅ ↔ _
    rw [IsFn.app_rst hu.isFn_cmp (fun z hz => mem_succ.2 (.inl hz)) h01, hu.app_cmp h02,
      app_snoc_of_mem (incS_single hξ).1 hsξ h01, app_snoc_last (isFunc_empty _) hξ]

/-- The type and the length determine the sequence of indiscernibles. -/
theorem IsGam.eq_of_isGam (h : IsGam c s B α i) (h' : IsGam c' s B α i')
    (hl : IsLoc c s B α i) (hl' : IsLoc c' s B α i') : i = i' := by
  obtain ⟨K, hK⟩ := exists_fv_ind.{u}
  refine h.isFn.ext h'.isFn fun ξ hξ => ?_
  rw [← hK ⟨V⟩ hl hξ, ← hK ⟨V⟩ hl' hξ]
  exact h.fv_eq h' hl hl' (succ_mem_omega empty_mem_omega) (incS_pair h.lim hξ)
    (hl.tag_mem (num_mem_omega K) (hl.cst_mem empty_mem_omega))

@[defn] protected theorem _root_.SetModel.DP.sharpIsGam {k : ℕ} {f₁ f₂ f₃ f₄ f₅ : (Fin k → V) → V}
    (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsGam (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  have h : ∀ c s B α i : V, IsGam c s B α i ↔ IsInd c s B α i ∧
      (∀ γ, γ ∈ α → IsLim γ → ∀ δ, δ ∈ app i γ → ∃ ξ, ξ ∈ γ ∧ δ ∈ app i ξ) ∧
      ∀ γ, γ ∈ succ α → IsLim γ → ∀ ξ, ξ ∈ γ → ∀ x, x ∈ Lv (opair c s) (app i ξ) →
        ∃ n, n ∈ (omega : V) ∧ ∃ v, IncS v (succ n) γ ∧ ∃ t, t ∈ s ∧ x = Fv (opair c s) (cmp i v) n t :=
    fun c s B α i => ⟨fun h => ⟨h.toIsInd, h.cont, h.gen⟩, fun ⟨h1, h2, h3⟩ => { h1 with cont := h2, gen := h3 }⟩
  simp only [h]; prove_def

/-- The first `γ` indiscernibles, for a limit ordinal `γ`. -/
theorem IsGam.restr (h : IsGam c s B α i) (hγ : IsLim γ) (hγα : γ ⊆ α) : IsGam c s B γ (rst i γ) := by
  have ha : ∀ {ξ}, ξ ∈ γ → app (rst i γ) ξ = app i ξ := fun hξ => IsFn.app_rst h.isFn hγα hξ
  have hc : ∀ {v n}, IncS v n γ → cmp (rst i γ) v = cmp i v := fun hv =>
    hv.isFn_cmp.ext hv.isFn_cmp fun k hk => by rw [hv.app_cmp hk, hv.app_cmp hk, ha (hv.app_mem hk)]
  refine { lim := hγ, isFn := IsFunc.rst h.isFn hγα |>.isFn, isOrd := fun ξ hξ => ?_, mono := fun η hη ξ hξ => ?_,
           isZFs := fun ξ hξ => ?_, chain := fun η hη ξ hξ => ?_, «type» := fun y hy v hv => ?_,
           cont := fun δ hδ hδl x hx => ?_, gen := fun δ hδ hδl ξ hξ x hx => ?_ }
  · rw [ha hξ]; exact h.isOrd _ (hγα _ hξ)
  · rw [ha hη, ha (hγ.1.trans hξ hη)]; exact h.mono _ (hγα _ hη) _ hξ
  · rw [ha hξ]; exact h.isZFs _ (hγα _ hξ)
  · rw [ha hη, ha (hγ.1.trans hξ hη)]; exact h.chain _ (hγα _ hη) _ hξ
  · rw [hc hv]; exact h.type y hy v (hv.subset hγα)
  · rw [ha hδ] at hx
    obtain ⟨ξ, hξ, h1⟩ := h.cont _ (hγα _ hδ) hδl x hx
    exact ⟨ξ, hξ, by rwa [ha (hγ.1.trans hξ hδ)]⟩
  · have hδγ : δ ⊆ γ := (hδl.1.mem_succ_iff hγ.1).1 hδ
    rw [ha (hδγ _ hξ)] at hx
    obtain ⟨n, hn, v, hv, t, ht, h1⟩ := h.gen δ ((hδl.1.mem_succ_iff h.lim.1).2 (Subset.trans hδγ hγα))
      hδl ξ hξ x hx
    exact ⟨n, hn, v, hv, t, ht, by rw [hc (hv.subset hδγ)]; exact h1⟩

end Sharp

open Sharp

section Unique

variable {V : Type u} [L.Structure V] [IsZF V] {B B' C α i ξ ζ : V}

/-- The indiscernible with the index `ξ`, for the sharp `B` of `C`. -/
noncomputable def jF (C B ξ : V) : V := by
  classical exact if h : ∃ ζ, ∃ α i, IsGam C (Rl V) B α i ∧ ξ ∈ α ∧ ζ = app i ξ then h.choose else ∅

theorem IsSharp.jF_eq (hi : IsGam C (Rl V) B α i) (hξ : ξ ∈ α) : jF C B ξ = app i ξ := by
  have h1 : ∃ ζ, ∃ α i, IsGam C (Rl V) B α i ∧ ξ ∈ α ∧ ζ = app i ξ := ⟨_, α, i, hi, hξ, rfl⟩
  rw [jF, dite_eq_left h1]
  obtain ⟨α', i', hi', hξ', h2⟩ := h1.choose_spec
  rw [h2]
  -- the common part of the two sequences
  have key : ∀ {α α' i i'}, IsGam C (Rl V) B α i → IsGam C (Rl V) B α' i' → α ⊆ α' → ξ ∈ α →
      app i' ξ = app i ξ := fun {α α' i i'} h h' hs hξ => by
    have h3 := h'.restr h.lim hs
    rw [h.eq_of_isGam h3 h.toIsInd.isLoc h3.toIsInd.isLoc, IsFn.app_rst h'.isFn hs hξ]
  rcases hi.lim.1.mem_or_subset hi'.lim.1 with h3 | h3
  · exact key hi hi' (hi'.lim.1.1 _ h3) hξ
  · exact (key hi' hi h3 hξ').symm

theorem dt_jF : DT fun c : Fin 1 → V => jF C B (c 0) := by
  refine DT.of_graph ?_
  refine DP.congr (P := fun c : Fin 2 → V => (∃ α i, IsGam C (Rl V) B α i ∧ c 0 ∈ α ∧ c 1 = app i (c 0)) ∨
    ((¬ ∃ ζ, ∃ α i, IsGam C (Rl V) B α i ∧ c 0 ∈ α ∧ ζ = app i (c 0)) ∧ c 1 = ∅)) ?_ fun c => ?_
  · prove_def
  · change c 1 = jF C B (c 0) ↔ _
    constructor
    · intro h
      by_cases h1 : ∃ ζ, ∃ α i, IsGam C (Rl V) B α i ∧ c 0 ∈ α ∧ ζ = app i (c 0)
      · obtain ⟨ζ, α, i, h2, h3, -⟩ := h1
        exact .inl ⟨α, i, h2, h3, by rw [h, IsSharp.jF_eq h2 h3]⟩
      · exact .inr ⟨h1, by rw [h, jF, dite_eq_right h1]⟩
    · rintro (⟨α, i, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · rw [h4, IsSharp.jF_eq h2 h3]
      · rw [h2, jF, dite_eq_right h1]

@[defn] theorem _root_.SetModel.DT.sharpJF {k : ℕ} {f : (Fin k → V) → V} (hf : DT f) :
    DT fun c => jF C B (f c) := dt_jF.subst (t := fun _ => _) fun _ => hf

namespace IsSharp

variable (h : IsSharp C B)
include h

theorem jF_spec (hξ : IsOrd ξ) : IsOrd (jF C B ξ) ∧ ξ ⊆ jF C B ξ ∧
    (∀ η, η ∈ ξ → jF C B η ∈ jF C B ξ) ∧
    (IsLim ξ → ∀ δ, δ ∈ jF C B ξ → ∃ η, η ∈ ξ ∧ δ ∈ jF C B η) := by
  obtain ⟨α, hα, hξα, -⟩ := exists_add_omega hξ
  obtain ⟨i, hi⟩ := h.2 α hα
  rw [jF_eq hi hξα]
  refine ⟨hi.isOrd _ hξα, hi.toIsInd.subset_app hξα, fun η hη => ?_, fun hl δ hδ => ?_⟩
  · rw [jF_eq hi (hα.1.trans hη hξα)]; exact hi.mono _ hξα _ hη
  · obtain ⟨η, hη, h1⟩ := hi.cont _ hξα hl δ hδ
    exact ⟨η, hη, by rwa [jF_eq hi (hα.1.trans hη hξα)]⟩

/-- A limit ordinal that is closed under the function of the indiscernibles is an indiscernible with
itself as the index. -/
theorem jF_eq_self (hζ : IsLim ζ) (hc : ∀ ξ, ξ ∈ ζ → jF C B ξ ∈ ζ) : jF C B ζ = ζ := by
  obtain ⟨-, h1, -, h2⟩ := h.jF_spec hζ.1
  refine SetModel.ext fun δ => ⟨fun hδ => ?_, fun hδ => h1 _ hδ⟩
  obtain ⟨η, hη, h3⟩ := h2 hζ δ hδ
  exact hζ.1.trans h3 (hc η hη)

end IsSharp

/-- Above every ordinal there is a limit ordinal that is closed under a given operation on ordinals. -/
theorem exists_isLim_closed {G : V → V} (hG : DT fun c : Fin 1 → V => G (c 0))
    (hGo : ∀ α, IsOrd α → IsOrd (G α)) (hα : IsOrd α) :
    ∃ ζ : V, IsLim ζ ∧ α ∈ ζ ∧ ∀ ξ, ξ ∈ ζ → G ξ ∈ ζ := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  let S : V → V := fun θ => succ (θ ∪ bigU θ fun α => succ (G α))
  have hS : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => S (f c) := fun hf => by prove_def
  have hSo : ∀ θ, IsOrd θ → IsOrd (S θ) := fun θ hθ => (hθ.union (isOrd_sUnion fun α hα => by
    obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hα
    exact (hGo β (hθ.mem hβ)).succ)).succ
  have hS1 : ∀ θ, IsOrd θ → θ ∈ S θ := fun θ hθ => by
    refine (hθ.mem_succ_iff ?_).2 fun z hz => mem_union.2 (.inl hz)
    exact (isOrd_sUnion fun x hx => by
      rcases mem_upair.1 hx with rfl | rfl
      · exact hθ
      · exact isOrd_sUnion fun α hα => by
          obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hα
          exact (hGo β (hθ.mem hβ)).succ)
  have hS2 : ∀ θ, IsOrd θ → ∀ ξ, ξ ∈ θ → G ξ ∈ S θ := fun θ hθ ξ hξ =>
    mem_succ.2 (.inl (mem_union.2 (.inr ((mem_bigU).2 ⟨ξ, hξ, mem_succ.2 (.inr rfl)⟩))))
  let T : V → V := fun k => natRec (succ α) (fun _ r => S r) k
  have hT : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => T (f c) := fun hf => by prove_def
  have hT0 : T ∅ = succ α := natRec_empty (by prove_def)
  have hTs : ∀ {k : V}, k ∈ (omega : V) → T (succ k) = S (T k) := fun hk =>
    natRec_succ (H := fun _ r => S r) (by prove_def) hk
  have hTo : ∀ k, k ∈ (omega : V) → IsOrd (T k) := fun k hk => by
    refine omega_induction (P := fun k => IsOrd (T k)) (by prove_def) (by rw [hT0]; exact hα.succ)
      (fun k hk ih => by rw [hTs hk]; exact hSo _ ih) hk
  have hm : ∀ z, z ∈ bigU (omega : V) T ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ T k := fun z => mem_bigU
  have hU : IsOrd (bigU (omega : V) T) := isOrd_sUnion fun x hx => by
    obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hx
    exact hTo k hk
  have h0 : α ∈ bigU (omega : V) T := (hm _).2 ⟨∅, empty_mem_omega, by rw [hT0]; exact mem_succ.2 (.inr rfl)⟩
  refine ⟨_, ⟨hU, ⟨α, h0⟩, fun β hβ => ?_⟩, h0, fun ξ hξ => ?_⟩
  · obtain ⟨k, hk, h1⟩ := (hm _).1 hβ
    refine (hm _).2 ⟨succ k, succ_mem_omega hk, ?_⟩
    rw [hTs hk]
    have h2 := hTo k hk
    exact ((h2.mem h1).succ).mem_of_subset_of_mem (hSo _ h2) (fun z hz => by
      rcases mem_succ.1 hz with hz | rfl
      · exact h2.trans hz h1
      · exact h1) (hS1 _ h2)
  · obtain ⟨k, hk, h1⟩ := (hm _).1 hξ
    exact (hm _).2 ⟨succ k, succ_mem_omega hk, by rw [hTs hk]; exact hS2 _ (hTo k hk) _ h1⟩

/-- **A set has at most one sharp.** -/
theorem IsSharp.unique (h : IsSharp C B) (h' : IsSharp C B') : B = B' := by
  -- common fixed points of the two functions
  have h1 : ∀ δ, IsOrd δ → ∃ ζ, IsLim ζ ∧ δ ∈ ζ ∧ jF C B ζ = ζ ∧ jF C B' ζ = ζ := fun δ hδ => by
    obtain ⟨ζ, hζ, h2, h3⟩ := exists_isLim_closed (G := fun ξ => jF C B ξ ∪ jF C B' ξ) (by prove_def)
      (fun ξ hξ => (h.jF_spec hξ).1.union (h'.jF_spec hξ).1) hδ
    refine ⟨ζ, hζ, h2, h.jF_eq_self hζ fun ξ hξ => ?_, h'.jF_eq_self hζ fun ξ hξ => ?_⟩
    · exact (h.jF_spec (hζ.1.mem hξ)).1.mem_of_subset_of_mem hζ.1 (fun z hz => mem_union.2 (.inl hz)) (h3 ξ hξ)
    · exact (h'.jF_spec (hζ.1.mem hξ)).1.mem_of_subset_of_mem hζ.1 (fun z hz => mem_union.2 (.inr hz)) (h3 ξ hξ)
  -- finite sequences of common fixed points
  have h2 : ∀ n, n ∈ (omega : V) → ∃ δ v, IsLim δ ∧ IncS v n δ ∧ ∀ k, k ∈ n →
      jF C B (app v k) = app v k ∧ jF C B' (app v k) = app v k := fun n hn => by
    refine omega_induction (P := fun n => ∃ δ v, IsLim δ ∧ IncS v n δ ∧ ∀ k, k ∈ n →
      jF C B (app v k) = app v k ∧ jF C B' (app v k) = app v k) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · exact ⟨omega, ∅, isLim_omega, ⟨isFunc_empty _, fun b hb => (notMem_empty b hb).elim⟩,
        fun k hk => (notMem_empty k hk).elim⟩
    · obtain ⟨δ, v, hδ, hv, h3⟩ := ih
      obtain ⟨ζ, hζ, h4, h5, h6⟩ := h1 δ hδ.1
      obtain ⟨δ', hδ', h7, -⟩ := exists_add_omega hζ.1
      have h8 : IncS v n δ' := hv.subset fun z hz => hδ'.1.trans (hζ.1.trans hz h4) h7
      refine ⟨δ', snoc v ζ, hδ', h8.snoc (isOrd_of_mem_omega hn).1 h7 fun k hk => hζ.1.trans (hv.app_mem hk) h4,
        fun k hk => ?_⟩
      rcases mem_succ.1 hk with hk | rfl
      · rw [app_snoc_of_mem h8.1 h7 hk]; exact h3 k hk
      · rw [app_snoc_last h8.1 h7]; exact ⟨h5, h6⟩
  refine SetModel.ext fun y => ?_
  by_cases hy : y ∈ Rl V
  · obtain ⟨δ, v, hδ, hv, h3⟩ := h2 _ (succ_mem_omega (SetModel.tg_mem hy))
    obtain ⟨i, hi⟩ := h.2 δ hδ
    obtain ⟨i', hi'⟩ := h'.2 δ hδ
    have h4 : cmp i v = cmp i' v := hv.isFn_cmp.ext hv.isFn_cmp fun k hk => by
      rw [hv.app_cmp hk, hv.app_cmp hk, ← jF_eq hi (hv.app_mem hk), ← jF_eq hi' (hv.app_mem hk),
        (h3 k hk).1, (h3 k hk).2]
    rw [hi.type y hy v hv, hi'.type y hy v hv, h4]
  · exact ⟨fun h3 => (hy (h.1 y h3)).elim, fun h3 => (hy (h'.1 y h3)).elim⟩

end Unique

end DerivedModel
