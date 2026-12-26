module

public import DerivedModel.Basic.SharpExistenceRemarkable
public import SetModel.Determinacy.PartitionMeasures

/-!
# Homogeneous sets from a partition cardinal

Let `l` be a partition cardinal (`IsPC`). The large subsets of `l` are the sets that contain all
suprema of strictly increasing sequences `ω → E` of the elements of some club `E` (`Sharp.IsLgC`).
Everything is proved in ZF.

* `Sharp.exists_ofType_of_incS`: a finite increasing sequence of such suprema is an initial part of
  a function `ω → l` of type `E`, in the sense of the partition measures.
* `Sharp.exists_isLgC_const`: if for each natural number `n` a function on the increasing sequences
  of the length `n + 1` has fewer than `l` values, then one large set is homogeneous for all of
  them. The partition measure on the functions `ω → l` is closed under countable intersections, so
  the clubs for the different `n` need not be chosen.
* `Sharp.isLrg_isLgC`: these sets satisfy the conditions of `Sharp.IsLrg`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {l E E' S S' f n v α β γ : V}

/-- The ordinals below `l` that are suprema of strictly increasing sequences `ω → E`. -/
noncomputable def omLim (l E : V) : V := sep l fun α => ∃ f, IncS f omega E ∧ α = bigU omega (app f)

theorem mem_omLim : α ∈ omLim l E ↔ α ∈ l ∧ ∃ f, IncS f omega E ∧ α = bigU omega (app f) := by
  unfold omLim; exact mem_sep

theorem omLim_mono (h : E ⊆ E') : omLim l E ⊆ omLim l E' := fun α hα => by
  obtain ⟨h1, f, hf, h2⟩ := mem_omLim.1 hα
  exact mem_omLim.2 ⟨h1, f, hf.subset h, h2⟩

theorem omLim_subset (hE : IsClub l E) : omLim l E ⊆ E := fun α hα => by
  obtain ⟨h1, f, hf, rfl⟩ := mem_omLim.1 hα
  have h2 : ∀ m, m ∈ (omega : V) → app f m ∈ bigU omega (app f) := fun m hm =>
    (mem_bigU).2 ⟨succ m, succ_mem_omega hm, hf.mono (mem_succ.2 (.inr rfl)) (succ_mem_omega hm)⟩
  refine hE.2.2 _ h1 ⟨_, h2 ∅ empty_mem_omega⟩ fun β hβ => ?_
  obtain ⟨m, hm, hβ⟩ := (mem_bigU).1 hβ
  exact ⟨_, hf.app_mem hm, h2 m hm, hβ⟩

/-- A large subset of `l`: it contains the suprema of the increasing `ω`-sequences from a club. -/
def IsLgC (l S : V) : Prop := S ⊆ l ∧ ∃ E, IsClub l E ∧ omLim l E ⊆ S

/-! ### Finite sequences of suprema -/

/-- **Finitely many suprema** of increasing `ω`-sequences from `E` form an initial part of a
function of type `E` on `ω`. -/
theorem exists_ofType_of_incS (hl : SmallCard l) (hE : IsClub l E) (hn : n ∈ (omega : V))
    (hv : IncS v n (omLim l E)) : ∃ k, OfType (memR omega) omega E k ∧ ∀ i, i ∈ n → app k i = app v i := by
  classical
  have hlO := hl.isOrd
  have hnO := isOrd_of_mem_omega hn
  have hnω : n ⊆ omega := isOrd_omega.1 _ hn
  have hvl : ∀ {i}, i ∈ n → app v i ∈ l := fun hi => (mem_omLim.1 (hv.app_mem hi)).1
  -- the sequences for the elements of `v`
  obtain ⟨F, -, hF⟩ := exists_fn_of_mem_omega (R := fun i f => IncS f omega E ∧ app v i = bigU omega (app f)) hn
    fun i hi => (mem_omLim.1 (hv.app_mem hi)).2
  have hFl : ∀ {i m}, i ∈ n → m ∈ (omega : V) → IsOrd (app (app F i) m) := fun hi hm =>
    hlO.mem (hE.1 _ ((hF _ hi).1.app_mem hm))
  -- the place where the sequence of `v(i)` is above the elements of `v` before
  let Q : V → V → Prop := fun i m => m ∈ (omega : V) ∧ ∀ j, j ∈ i → app v j ⊆ app (app F i) m
  have hQ : ∀ i, i ∈ n → Q i (lst (Q i)) := fun i hi => by
    have h1 : ∃ m, Q i m := by
      rcases omega_cases (hnω i hi) with rfl | ⟨i', hi', rfl⟩
      · exact ⟨∅, empty_mem_omega, fun j hj => (notMem_empty j hj).elim⟩
      · have h2 : i' ∈ succ i' := mem_succ.2 (.inr rfl)
        have h3 := hv.mono h2 hi
        rw [(hF _ hi).2, mem_bigU] at h3
        obtain ⟨m, hm, h3⟩ := h3
        refine ⟨m, hm, fun j hj => ?_⟩
        have h4 := (hFl hi hm).1 _ h3
        rcases mem_succ.1 hj with hj | rfl
        · exact fun z hz => h4 z ((hlO.mem (hvl (hnO.trans h2 hi))).trans hz (hv.mono hj (hnO.trans h2 hi)))
        · exact h4
    obtain ⟨m, hm⟩ := h1
    exact (lst_spec (P := Q i) (isOrd_of_mem_omega hm.1) hm).2.1
  -- the sequence above `v`
  obtain ⟨γ, hγ, hγv⟩ := hl.bounded (F := app v) (hl.of_countable (leC_of_subset hnω)) (by prove_def)
    fun i hi => hvl hi
  obtain ⟨h₁, hh₁, hh₁γ⟩ := exists_incOn hl (isWellOn_memR (isOrd_omega (V := V))) hl.omega_lt hE hγ
  let G : V → V := fun p => if pfst p ∈ n then app (app F (pfst p)) (adn (lst (Q (pfst p))) (psnd p)) else app h₁ p
  have hG : DT fun c : Fin 1 → V => G (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  have ha : ∀ {i m}, i ∈ (omega : V) → m ∈ (omega : V) →
      app (lam (prod omega omega) G) (opair i m) = G (opair i m) := fun hi hm =>
    app_lam (opair_mem_prod.2 ⟨hi, hm⟩) hG
  have hG1 : ∀ {i m}, i ∈ n → G (opair i m) = app (app F i) (adn (lst (Q i)) m) := fun hi => by
    simp only [G, pfst_opair, psnd_opair]; exact ite_eq_left hi
  have hG2 : ∀ {i m}, i ∉ n → G (opair i m) = app h₁ (opair i m) := fun hi => by
    simp only [G, pfst_opair]; exact ite_eq_right hi
  have hinc : IncOn (memR omega) omega E (lam (prod omega omega) G) := by
    refine ⟨(isFn_lam _ hG).isFunc fun p hp => ?_, fun i m i' m' hi hm hi' hm' h1 => ?_⟩
    · obtain ⟨i, m, hi, hm, rfl⟩ := mem_prod.1 hp
      rw [ha hi hm]
      by_cases h2 : i ∈ n
      · rw [hG1 h2]; exact (hF i h2).1.app_mem (adn_mem (hQ i h2).1 hm)
      · rw [hG2 h2]; exact hh₁.1.app_mem hp
    · rw [ha hi hm, ha hi' hm']
      by_cases h2 : i' ∈ n
      · have h3 : i ∈ n := by
          rcases h1 with h1 | ⟨rfl, -⟩
          · exact hnO.trans (opair_mem_memR.1 h1).2.2 h2
          · exact h2
        rw [hG1 h2, hG1 h3]
        rcases h1 with h1 | ⟨rfl, h1⟩
        · have h4 := (opair_mem_memR.1 h1).2.2
          have h5 : app (app F i) (adn (lst (Q i)) m) ∈ app v i := by
            rw [(hF i h3).2, mem_bigU]
            have h6 := adn_mem (hQ i h3).1 hm
            exact ⟨_, succ_mem_omega h6, (hF i h3).1.mono (mem_succ.2 (.inr rfl)) (succ_mem_omega h6)⟩
          have h7 := (hQ i' h2).2 i h4 _ h5
          have h8 := adn_mem (hQ i' h2).1 hm'
          rcases (IsOrd.subset_iff (isOrd_of_mem_omega (hQ i' h2).1) (isOrd_of_mem_omega h8)).1
            (subset_adn _ hm') with h9 | h9
          · exact (hFl h2 h8).trans h7 ((hF i' h2).1.mono h9 h8)
          · rwa [← h9]
        · exact (hF i h2).1.mono (adn_mem_adn _ hm' h1) (adn_mem (hQ i h2).1 hm')
      · rw [hG2 h2]
        by_cases h3 : i ∈ n
        · rw [hG1 h3]
          refine hh₁γ _ (opair_mem_prod.2 ⟨hi', hm'⟩) _ ?_
          refine (hlO.mem hγ).trans ?_ (hγv i h3)
          rw [(hF i h3).2, mem_bigU]
          have h6 := adn_mem (hQ i h3).1 hm
          exact ⟨_, succ_mem_omega h6, (hF i h3).1.mono (mem_succ.2 (.inr rfl)) (succ_mem_omega h6)⟩
        · rw [hG2 h3]; exact hh₁.2 i m i' m' hi hm hi' hm' h1
  refine ⟨_, ⟨_, hinc, rfl⟩, fun i hi => ?_⟩
  have hiω := hnω i hi
  refine SetModel.ext fun z => ?_
  rw [mem_app_bs hiω, (hF i hi).2, mem_bigU]
  constructor
  · rintro ⟨m, hm, hz⟩
    rw [ha hiω hm, hG1 hi] at hz
    exact ⟨_, adn_mem (hQ i hi).1 hm, hz⟩
  · rintro ⟨m, hm, hz⟩
    refine ⟨m, hm, ?_⟩
    rw [ha hiω hm, hG1 hi]
    -- the shifted places are not below the places
    have h1 : IncS (lam omega (adn (lst (Q i)))) omega omega := incS_lam (by prove_def) isOrd_omega.1
      (fun k hk => adn_mem (hQ i hi).1 hk) fun b hb a hab => adn_mem_adn _ hb hab
    have h2 := h1.subset_app isOrd_omega (fun a ha => isOrd_of_mem_omega ha) hm
    rw [app_lam hm] at h2
    have h3 := adn_mem (hQ i hi).1 hm
    rcases (IsOrd.subset_iff (isOrd_of_mem_omega hm) (isOrd_of_mem_omega h3)).1 h2 with h4 | h4
    · exact (hFl hi h3).trans hz ((hF i hi).1.mono h4 h3)
    · rwa [← h4]

/-! ### Homogeneous sets -/

/-- **One homogeneous set for all lengths.** -/
theorem exists_isLgC_const (hl : IsPC l) {F : V → V → V} (hF : DT fun c : Fin 2 → V => F (c 0) (c 1))
    (h : ∀ n, n ∈ (omega : V) → SizeLt (repl (funcs (succ n) l) (F n)) l) :
    ∃ S, IsLgC l S ∧ ∀ n, n ∈ (omega : V) → ∀ u, IncS u (succ n) S → ∀ u', IncS u' (succ n) S →
      F n u = F n u' := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) := fun hf hg =>
    hF.subst (t := ![_, _]) fun j => by fin_cases j; exacts [hf, hg]
  have hsl := hl.smallCard
  have hW := isWellOn_memR (isOrd_omega (V := V))
  have hU := isUltOn_pm hl hW hsl.omega_lt
  have hsω : ∀ {n}, n ∈ (omega : V) → succ n ⊆ omega := fun hn => isOrd_omega.1 _ (succ_mem_omega hn)
  have hr : ∀ {n k}, n ∈ (omega : V) → k ∈ funcs omega l → rst k (succ n) ∈ funcs (succ n) l := fun hn hk =>
    SetModel.mem_funcs.2 ((SetModel.mem_funcs.1 hk).rst (hsω hn))
  -- the functions with the same value as `k`
  let W : V → V → V := fun n k => sep (funcs omega l) fun k' => F n (rst k' (succ n)) = F n (rst k (succ n))
  have hW' : ∀ {n k k'}, k' ∈ W n k ↔ k' ∈ funcs omega l ∧ F n (rst k' (succ n)) = F n (rst k (succ n)) :=
    mem_sep
  let Y : V → V := fun n => sep (funcs omega l) fun k => W n k ∈ pm l (memR omega) omega
  have hY : ∀ {n k}, k ∈ Y n ↔ k ∈ funcs omega l ∧ W n k ∈ pm l (memR omega) omega := mem_sep
  have h1 : ∀ n, n ∈ (omega : V) → Y n ∈ pm l (memR omega) omega := fun n hn => by
    obtain ⟨ρ, hρ, e, he, hinj⟩ := h n hn
    have hm : ∀ {k}, k ∈ funcs omega l → F n (rst k (succ n)) ∈ repl (funcs (succ n) l) (F n) := fun hk =>
      (mem_repl).2 ⟨_, hr hn hk, rfl⟩
    obtain ⟨E, hE, h2⟩ := exists_constant hl hW hsl.omega_lt hρ (F := fun k => app e (F n (rst k (succ n))))
      (by prove_def) fun k hk => he.app_mem (hm hk)
    refine mem_pm.2 ⟨fun k hk => (hY.1 hk).1, E, hE, fun k hk => ?_⟩
    have hkf := hk.mem_funcs hsl hE.1
    refine hY.2 ⟨hkf, mem_pm.2 ⟨fun k' hk' => (hW'.1 hk').1, E, hE, fun k' hk' => ?_⟩⟩
    have hkf' := hk'.mem_funcs hsl hE.1
    exact hW'.2 ⟨hkf', hinj _ _ (hm hkf') (hm hkf) (h2 k' k hk' hk)⟩
  obtain ⟨-, E, hE, h2⟩ := mem_pm.1 (pm_complete hl hW hsl.omega_lt hsl.omega_lt (Y := Y) (by prove_def) h1)
  have h3 : ∀ {n k k'}, n ∈ (omega : V) → OfType (memR omega) omega E k → OfType (memR omega) omega E k' →
      F n (rst k (succ n)) = F n (rst k' (succ n)) := fun {n k k'} hn hk hk' => by
    have h4 := (hY.1 (((mem_sep).1 (h2 k hk)).2 n hn)).2
    have h5 := (hY.1 (((mem_sep).1 (h2 k' hk')).2 n hn)).2
    have h6 := hU.inter _ _ h4 h5
    by_contra h7
    refine hU.ne ?_
    rwa [show W n k ∩ W n k' = ∅ from eq_empty_iff.2 fun z hz => h7 (by
      obtain ⟨h8, h9⟩ := mem_inter.1 hz
      exact (hW'.1 h8).2.symm.trans (hW'.1 h9).2)] at h6
  refine ⟨omLim l E, ⟨fun z hz => (mem_omLim.1 hz).1, E, hE, Subset.refl _⟩, fun n hn u hu u' hu' => ?_⟩
  have h4 : ∀ {u}, IncS u (succ n) (omLim l E) → ∃ k, OfType (memR omega) omega E k ∧ rst k (succ n) = u :=
    fun {u} hu => by
      obtain ⟨k, hk, h5⟩ := exists_ofType_of_incS hsl hE (succ_mem_omega hn) hu
      have hkf := SetModel.mem_funcs.1 (hk.mem_funcs hsl hE.1)
      exact ⟨k, hk, (hkf.isFn.rst (hsω hn)).ext hu.1.isFn fun i hi => by
        rw [IsFunc.app_rst hkf.isFn (hsω hn) hi]; exact h5 i hi⟩
  obtain ⟨k, hk, rfl⟩ := h4 hu
  obtain ⟨k', hk', rfl⟩ := h4 hu'
  exact h3 hn hk hk'

/-! ### The conditions for large sets -/

/-- An unbounded subset of an uncountable regular cardinal has an increasing enumeration. -/
theorem exists_incS_of_unbounded (hl : SmallCard l) (hS : S ⊆ l) (hu : ∀ α, α ∈ l → ∃ β, β ∈ S ∧ α ∈ β) :
    ∃ j, IncS j l S := by
  let Q : V → V → Prop := fun α β => β ∈ S ∧ α ∈ β
  have hQ : ∀ α, α ∈ l → Q α (lst (Q α)) := fun α hα => by
    obtain ⟨β, hβ⟩ := hu α hα
    exact (lst_spec (P := Q α) (hl.isOrd.mem (hS _ hβ.1)) hβ).2.1
  have hE := isClub_closed hl (F := fun α => lst (Q α)) (by prove_def) fun α hα => hS _ (hQ α hα).1
  obtain ⟨c, hc, hc1, -⟩ := hE.exists_enum hl
  have hcl : ∀ {ξ}, ξ ∈ l → app c ξ ∈ l := fun hξ => hE.1 _ (hc.app_mem hξ)
  refine ⟨lam l fun ξ => lst (Q (app c ξ)), incS_lam (by prove_def) hl.isOrd.1 (fun ξ hξ => (hQ _ (hcl hξ)).1)
    fun η hη ξ hξ => ?_⟩
  have h1 := ((mem_sep).1 (hc.app_mem hη)).2.2 _ (hc1 ξ η hη hξ)
  exact (hl.isOrd.mem (hS _ (hQ _ (hcl hη)).1)).trans h1 (hQ _ (hcl hη)).2

theorem exists_mem_omLim (hl : SmallCard l) (hE : IsClub l E) (hα : α ∈ l) : ∃ β, β ∈ omLim l E ∧ α ∈ β := by
  have h1 : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h0 : (∅ : V) ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
  obtain ⟨h, hh, hhα⟩ := exists_incOn hl (isWellOn_memR (isOrd_of_mem_omega h1))
    (hl.of_countable (leC_of_subset (isOrd_omega.1 _ h1))) hE (hl.succ_mem hα)
  have h2 := (isFunc_bs hl (hh.mono hE.1).1).app_mem h0
  have hf : IncS (lam omega fun m => app h (opair ∅ m)) omega E := incS_lam (by prove_def) isOrd_omega.1
    (fun m hm => hh.1.app_mem (opair_mem_prod.2 ⟨h0, hm⟩)) fun b hb a hab =>
      hh.2 _ _ _ _ h0 (isOrd_omega.trans hab hb) h0 hb (.inr ⟨rfl, hab⟩)
  refine ⟨_, mem_omLim.2 ⟨h2, _, hf, ?_⟩, (mem_app_bs h0).2 ⟨∅, empty_mem_omega,
    hhα _ (opair_mem_prod.2 ⟨h0, empty_mem_omega⟩) _ (mem_succ.2 (.inr rfl))⟩⟩
  rw [bs, app_lam h0]
  exact bigU_congr fun m hm => by rw [app_lam hm]

theorem IsLgC.of_isClub (hE : IsClub l E) : IsLgC l E := ⟨hE.1, E, hE, omLim_subset hE⟩

theorem IsLgC.mono (h : IsLgC l S) (hS : S ⊆ S') (hS' : S' ⊆ l) : IsLgC l S' :=
  let ⟨_, E, hE, h1⟩ := h; ⟨hS', E, hE, fun z hz => hS z (h1 z hz)⟩

theorem IsLgC.inter (hl : SmallCard l) (h : IsLgC l S) (h' : IsLgC l S') : IsLgC l (S ∩ S') := by
  obtain ⟨hS, E, hE, h1⟩ := h
  obtain ⟨-, E', hE', h2⟩ := h'
  exact ⟨fun z hz => hS z (mem_inter.1 hz).1, _, hE.inter hl hE', fun z hz => mem_inter.2
    ⟨h1 z (omLim_mono (fun _ h => (mem_inter.1 h).1) z hz), h2 z (omLim_mono (fun _ h => (mem_inter.1 h).2) z hz)⟩⟩

/-- The sets that contain the suprema of the increasing `ω`-sequences from a club are large. -/
theorem isLrg_isLgC (hl : SmallCard l) : IsLrg l (IsLgC l) where
  lim := hl.1.1
  sub _ h := h.1
  inter _ _ h h' := h.inter hl h'
  enum S := fun ⟨hS, E, hE, h⟩ => exists_incS_of_unbounded hl hS fun α hα =>
    let ⟨β, hβ, h1⟩ := exists_mem_omLim hl hE hα; ⟨β, h β hβ, h1⟩
  closed f hf := by
    have h1 := isClub_closed hl (F := SetModel.succ) (by prove_def) fun ξ hξ => hl.succ_mem hξ
    have h2 := isClub_closed hl (F := app f) (by prove_def) hf
    refine (IsLgC.of_isClub (h1.inter hl h2)).mono (fun α hα => ?_) fun α hα => ((mem_sep).1 hα).1
    obtain ⟨h3, h4⟩ := mem_inter.1 hα
    obtain ⟨hαl, h5, h6⟩ := (mem_sep).1 h3
    exact (mem_sep).2 ⟨hαl, ⟨hl.isOrd.mem hαl, h5, h6⟩, ((mem_sep).1 h4).2.2⟩

end Sharp

end DerivedModel
