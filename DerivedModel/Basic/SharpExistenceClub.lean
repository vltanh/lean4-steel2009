module

public import DerivedModel.Basic.SharpExistenceNormal
public import DerivedModel.Basic.SharpGam

/-!
# A normal ultrafilter on a partition cardinal

Let `l` be a partition cardinal (`IsPC`). The large subsets of `l` are the sets that contain all
suprema of strictly increasing sequences `ω → E` of the elements of some club `E` (`Sharp.IsLgC`).
They form a normal ultrafilter on `l`. Everything is proved in ZF.

* `Sharp.exists_ofType_of_incS`: a finite increasing sequence of such suprema is an initial part of
  a function `ω → l` of type `E`, in the sense of the partition measures.
* `Sharp.exists_isLgC_const`: a function with fewer than `l` values on the increasing sequences of a
  fixed finite length is constant on the sequences of the elements of a large set.
* `Sharp.isLgC_or_compl`: a subset of `l` or its complement is large, by the case of the length one.
* `Sharp.IsLgC.exists_const`: a function that is regressive on a large set is constant on a large
  set, by the case of the length two.
* `Sharp.exists_isNU`: the large sets form a normal ultrafilter.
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

/-- **Homogeneous sets for one length.** A function with fewer than `l` values on the sequences of
the length `n` is constant on the increasing sequences of the elements of a large set. -/
theorem exists_isLgC_const (hl : IsPC l) (hn : n ∈ (omega : V)) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : SizeLt (repl (funcs n l) F) l) :
    ∃ S, IsLgC l S ∧ ∀ u, IncS u n S → ∀ u', IncS u' n S → F u = F u' := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) :=
    fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have hsl := hl.smallCard
  have hnω : n ⊆ omega := isOrd_omega.1 _ hn
  have hm : ∀ {k}, IsFunc k omega l → F (rst k n) ∈ repl (funcs n l) F := fun hk =>
    (mem_repl).2 ⟨_, SetModel.mem_funcs.2 (hk.rst hnω), rfl⟩
  obtain ⟨ρ, hρ, e, he, hinj⟩ := h
  obtain ⟨E, hE, h1⟩ := exists_constant hl (isWellOn_memR (isOrd_omega (V := V))) hsl.omega_lt hρ
    (F := fun k => app e (F (rst k n))) (by prove_def) fun k hk =>
      he.app_mem (hm (SetModel.mem_funcs.1 hk))
  have h2 : ∀ {u}, IncS u n (omLim l E) → ∃ k, OfType (memR omega) omega E k ∧
      IsFunc k omega l ∧ rst k n = u := fun {u} hu => by
    obtain ⟨k, hk, h3⟩ := exists_ofType_of_incS hsl hE hn hu
    have hkf := SetModel.mem_funcs.1 (hk.mem_funcs hsl hE.1)
    exact ⟨k, hk, hkf, (hkf.isFn.rst hnω).ext hu.1.isFn fun i hi => by
      rw [IsFunc.app_rst hkf.isFn hnω hi]; exact h3 i hi⟩
  refine ⟨omLim l E, ⟨fun z hz => (mem_omLim.1 hz).1, E, hE, Subset.refl _⟩, fun u hu u' hu' => ?_⟩
  obtain ⟨k, hk, hkf, rfl⟩ := h2 hu
  obtain ⟨k', hk', hkf', rfl⟩ := h2 hu'
  exact hinj _ _ (hm hkf) (hm hkf') (h1 k k' hk hk')

/-- A property has the same truth value at all increasing sequences of the length `n` of the
elements of a large set. -/
theorem exists_isLgC_iff (hl : IsPC l) (hn : n ∈ (omega : V)) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0)) :
    ∃ S, IsLgC l S ∧ ∀ u, IncS u n S → ∀ u', IncS u' n S → (P u ↔ P u') := by
  classical
  let F : V → V := fun u => if P u then ∅ else succ ∅
  have hF : DT fun c : Fin 1 → V => F (c 0) := .ite hP (by prove_def) (by prove_def)
  obtain ⟨S, hS, h1⟩ := exists_isLgC_const hl hn hF
    (hl.smallCard.of_countable (leC_of_subset fun z hz => by
      obtain ⟨u, -, rfl⟩ := (mem_repl hF).1 hz
      by_cases h : P u
      · rw [show F u = ∅ from ite_eq_left h]; exact empty_mem_omega
      · rw [show F u = succ ∅ from ite_eq_right h]; exact succ_mem_omega empty_mem_omega))
  refine ⟨S, hS, fun u hu u' hu' => ?_⟩
  have h2 := h1 u hu u' hu'
  by_cases h : P u <;> by_cases h' : P u'
  · exact iff_of_true h h'
  · rw [show F u = ∅ from ite_eq_left h, show F u' = succ ∅ from ite_eq_right h'] at h2
    exact (succ_ne_empty _ h2.symm).elim
  · rw [show F u = succ ∅ from ite_eq_right h, show F u' = ∅ from ite_eq_left h'] at h2
    exact (succ_ne_empty _ h2).elim
  · exact iff_of_false h h'

/-! ### Large sets -/

theorem exists_mem_omLim (hl : SmallCard l) (hE : IsClub l E) (hα : α ∈ l) :
    ∃ β, β ∈ omLim l E ∧ α ∈ β := by
  have h1 : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h0 : (∅ : V) ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
  obtain ⟨h, hh, hhα⟩ := exists_incOn hl (isWellOn_memR (isOrd_of_mem_omega h1))
    (hl.of_countable (leC_of_subset (isOrd_omega.1 _ h1))) hE (hl.succ_mem hα)
  have h2 := (isFunc_bs hl (hh.mono hE.1).1).app_mem h0
  have hf : IncS (lam omega fun m => app h (opair ∅ m)) omega E := incS_lam (by prove_def)
    isOrd_omega.1 (fun m hm => hh.1.app_mem (opair_mem_prod.2 ⟨h0, hm⟩)) fun b hb a hab =>
      hh.2 _ _ _ _ h0 (isOrd_omega.trans hab hb) h0 hb (.inr ⟨rfl, hab⟩)
  refine ⟨_, mem_omLim.2 ⟨h2, _, hf, ?_⟩, (mem_app_bs h0).2 ⟨∅, empty_mem_omega,
    hhα _ (opair_mem_prod.2 ⟨h0, empty_mem_omega⟩) _ (mem_succ.2 (.inr rfl))⟩⟩
  rw [bs, app_lam h0]
  exact bigU_congr fun m hm => by rw [app_lam hm]

theorem IsLgC.mono (h : IsLgC l S) (hS : S ⊆ S') (hS' : S' ⊆ l) : IsLgC l S' :=
  let ⟨_, E, hE, h1⟩ := h; ⟨hS', E, hE, fun z hz => hS z (h1 z hz)⟩

theorem IsLgC.inter (hl : SmallCard l) (h : IsLgC l S) (h' : IsLgC l S') : IsLgC l (S ∩ S') := by
  obtain ⟨hS, E, hE, h1⟩ := h
  obtain ⟨-, E', hE', h2⟩ := h'
  exact ⟨fun z hz => hS z (mem_inter.1 hz).1, _, hE.inter hl hE', fun z hz => mem_inter.2
    ⟨h1 z (omLim_mono (fun _ h => (mem_inter.1 h).1) z hz),
      h2 z (omLim_mono (fun _ h => (mem_inter.1 h).2) z hz)⟩⟩

/-- A large set has an element above a given ordinal. -/
theorem IsLgC.exists_gt (hl : SmallCard l) (hS : IsLgC l S) (hα : α ∈ l) : ∃ β, β ∈ S ∧ α ∈ β :=
  let ⟨_, _, hE, h⟩ := hS; let ⟨β, hβ, h1⟩ := exists_mem_omLim hl hE hα; ⟨β, h β hβ, h1⟩

/-- A large set has an element that is a limit of its elements. -/
theorem IsLgC.exists_limit (hl : SmallCard l) (hS : IsLgC l S) :
    ∃ β, β ∈ S ∧ ∀ γ, γ ∈ β → ∃ α, α ∈ S ∧ α ∈ β ∧ γ ∈ α := by
  obtain ⟨-, E, hE, h1⟩ := hS
  -- the supremum of the first `ω` elements of an enumeration
  obtain ⟨j, hj⟩ := exists_incS_of_unbounded hl (S := omLim l E) (fun z hz => (mem_omLim.1 hz).1)
    fun α hα => exists_mem_omLim hl hE hα
  have hω : omega ⊆ l := hl.isOrd.1 _ hl.2.1
  have hf : IncS (rst j omega) omega (omLim l E) := by
    refine ⟨hj.1.rst hω, fun b hb a ha => ?_⟩
    rw [IsFunc.app_rst hj.1.isFn hω hb, IsFunc.app_rst hj.1.isFn hω (isOrd_omega.trans ha hb)]
    exact hj.mono ha (hω _ hb)
  have hfl : ∀ m, m ∈ (omega : V) → app (rst j omega) m ∈ l := fun m hm =>
    (mem_omLim.1 (hf.app_mem hm)).1
  have hmem : ∀ z, z ∈ bigU omega (app (rst j omega)) ↔
      ∃ m, m ∈ (omega : V) ∧ z ∈ app (rst j omega) m := fun z => mem_bigU
  obtain ⟨γ, hγ, h2⟩ := hl.bounded hl.omega_lt (F := app (rst j omega)) (by prove_def) hfl
  have hb : bigU omega (app (rst j omega)) ∈ l :=
    (isOrd_sUnion fun x hx => by
      obtain ⟨m, hm, rfl⟩ := (mem_repl (by prove_def)).1 hx
      exact hl.isOrd.mem (hfl m hm)).mem_of_subset_of_mem hl.isOrd (fun z hz => by
        obtain ⟨m, hm, h3⟩ := (hmem z).1 hz
        exact (hl.isOrd.mem hγ).trans h3 (h2 m hm)) hγ
  refine ⟨_, h1 _ (mem_omLim.2 ⟨hb, _, hf.subset (omLim_subset hE), rfl⟩), fun δ hδ => ?_⟩
  obtain ⟨m, hm, h3⟩ := (hmem δ).1 hδ
  exact ⟨_, h1 _ (hf.app_mem hm), (hmem _).2 ⟨succ m, succ_mem_omega hm,
    hf.mono (mem_succ.2 (.inr rfl)) (succ_mem_omega hm)⟩, h3⟩

/-! ### The normal ultrafilter -/

theorem app_snoc_single (z : V) : app (snoc ∅ z) ∅ = z :=
  app_snoc_last (isFunc_empty (upair z z)) (mem_upair.2 (.inl rfl))

/-- A function on `l` with fewer than `l` values is constant on a large set. -/
theorem exists_isLgC_eq (hl : IsPC l) {G : V → V} (hG : DT fun c : Fin 1 → V => G (c 0))
    (h : SizeLt (repl l G) l) : ∃ S, IsLgC l S ∧ ∀ α, α ∈ S → ∀ β, β ∈ S → G α = G β := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) :=
    fun hf => hG.subst (t := fun _ => _) fun _ => hf
  obtain ⟨S, hS, h1⟩ := exists_isLgC_const hl (succ_mem_omega empty_mem_omega)
    (F := fun u => G (app u ∅)) (by prove_def) (.mono (leC_of_subset fun z hz => by
      obtain ⟨u, hu, rfl⟩ := (mem_repl (by prove_def)).1 hz
      exact (mem_repl hG).2 ⟨_, (SetModel.mem_funcs.1 hu).app_mem (mem_succ.2 (.inr rfl)), rfl⟩) h)
  refine ⟨S, hS, fun α hα β hβ => ?_⟩
  have h2 := h1 _ (incS_single hα) _ (incS_single hβ)
  rwa [app_snoc_single, app_snoc_single] at h2

/-- A subset of `l` or its complement is large. -/
theorem isLgC_or_compl (hl : IsPC l) (hS : S ⊆ l) : IsLgC l S ∨ IsLgC l (l \ S) := by
  obtain ⟨S₁, hS₁, h1⟩ := exists_isLgC_iff hl (succ_mem_omega empty_mem_omega)
    (P := fun u => app u ∅ ∈ S) (by prove_def)
  have h2 : ∀ {α β}, α ∈ S₁ → β ∈ S₁ → (α ∈ S ↔ β ∈ S) := fun hα hβ => by
    have h3 := h1 _ (incS_single hα) _ (incS_single hβ)
    rwa [app_snoc_single, app_snoc_single] at h3
  by_cases h : ∃ α, α ∈ S₁ ∧ α ∈ S
  · obtain ⟨α, hα, hαS⟩ := h
    exact .inl (hS₁.mono (fun β hβ => (h2 hα hβ).1 hαS) hS)
  · exact .inr (hS₁.mono (fun β hβ => mem_sdiff.2 ⟨hS₁.1 _ hβ, fun hc => h ⟨β, hβ, hc⟩⟩)
      fun z hz => (mem_sdiff.1 hz).1)

/-- **Normality.** Let `G(β) < β` on a large set. By homogeneity for pairs, the truth value of
`G(β) < α` is the same for all pairs `α < β` of a large set. It is true for a limit `β` of elements
of the set. So the values of `G` above an element `α` of the set are below `α`, and `G` is constant
on a large set. -/
theorem IsLgC.exists_const (hl : IsPC l) {G : V → V} (hG : DT fun c : Fin 1 → V => G (c 0))
    (hS : IsLgC l S) (hr : ∀ α, α ∈ S → G α ∈ α) :
    ∃ S', IsLgC l S' ∧ ∃ ξ, ∀ α, α ∈ S' → G α = ξ := by
  classical
  have hs := hl.smallCard
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) :=
    fun hf => hG.subst (t := fun _ => _) fun _ => hf
  obtain ⟨S₁, hS₁, h1⟩ := exists_isLgC_iff hl (succ_mem_omega (succ_mem_omega empty_mem_omega))
    (P := fun u => G (app u (succ ∅)) ∈ app u ∅) (by prove_def)
  have hS₂ := hS.inter hs hS₁
  -- the pairs as sequences
  have hp : ∀ {a b}, a ∈ S₁ → b ∈ S₁ → a ∈ b → IncS (snoc (snoc ∅ a) b) (succ (succ ∅)) S₁ ∧
      app (snoc (snoc ∅ a) b) ∅ = a ∧ app (snoc (snoc ∅ a) b) (succ ∅) = b :=
    fun {a b} ha hb hab => by
      have h3 := incS_single ha
      refine ⟨h3.snoc isOrd_empty.succ.1 hb fun k hk => ?_, ?_, app_snoc_last h3.1 hb⟩
      · rcases mem_succ.1 hk with hk | rfl
        · exact (notMem_empty _ hk).elim
        · rwa [app_snoc_single]
      · rw [app_snoc_of_mem h3.1 hb (mem_succ.2 (.inr rfl)), app_snoc_single]
  have h2 : ∀ {α β α' β'}, α ∈ S₁ → β ∈ S₁ → α ∈ β → α' ∈ S₁ → β' ∈ S₁ → α' ∈ β' →
      G β ∈ α → G β' ∈ α' := fun hα hβ hαβ hα' hβ' hαβ' h3 => by
    obtain ⟨h4, h5, h6⟩ := hp hα hβ hαβ
    obtain ⟨h7, h8, h9⟩ := hp hα' hβ' hαβ'
    have h10 := h1 _ h4 _ h7
    rw [h5, h6, h8, h9] at h10
    exact h10.1 h3
  obtain ⟨β, hβ, hβ1⟩ := hS₂.exists_limit hs
  obtain ⟨α, hα, hαβ, h3⟩ := hβ1 _ (hr β (mem_inter.1 hβ).1)
  have hα₁ := (mem_inter.1 hα).2
  have h4 : ∀ {γ}, γ ∈ S₁ → α ∈ γ → G γ ∈ α := fun hγ hαγ =>
    h2 hα₁ (mem_inter.1 hβ).2 hαβ hα₁ hγ hαγ h3
  -- the function `G` where its values are below `α`
  let G' : V → V := fun γ => if G γ ∈ α then G γ else α
  have hGd : DT fun c : Fin 1 → V => G' (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  obtain ⟨S₃, hS₃, h5⟩ := exists_isLgC_eq hl hGd
    (.mono (y := succ α) (leC_of_subset fun z hz => by
      obtain ⟨γ, -, rfl⟩ := (mem_repl hGd).1 hz
      by_cases h : G γ ∈ α
      · exact mem_succ.2 (.inl (by rw [show G' γ = G γ from ite_eq_left h]; exact h))
      · exact mem_succ.2 (.inr (ite_eq_right h))) ⟨_, hs.succ_mem (hS₂.1 _ hα), .refl _⟩)
  obtain ⟨γ, hγ, hαγ⟩ := (hS₃.inter hs hS₂).exists_gt hs (hS₂.1 _ hα)
  obtain ⟨h7, h8⟩ := mem_inter.1 hγ
  have h9 := h4 (mem_inter.1 h8).2 hαγ
  refine ⟨S₃, hS₃, G γ, fun δ hδ => ?_⟩
  have h10 : G' δ = G γ := (h5 δ hδ γ h7).trans (ite_eq_left h9)
  by_cases h : G δ ∈ α
  · exact (show G' δ = G δ from ite_eq_left h).symm.trans h10
  · exact (mem_irrefl α (by rwa [← h10, show G' δ = α from ite_eq_right h] at h9)).elim

/-- **A partition cardinal has a normal ultrafilter**: the sets that contain the suprema of the
increasing `ω`-sequences from a club. -/
theorem exists_isNU (hl : IsPC l) : ∃ U, IsNU l U := by
  classical
  have hs := hl.smallCard
  have hm : ∀ S, S ∈ sep (power l) (fun S => IsLgC l S) ↔ IsLgC l S := fun S => by
    rw [mem_sep, mem_power]; exact and_iff_right_of_imp fun h => h.1
  have hne : ∀ {S}, IsLgC l S → ∃ β, β ∈ S := fun h => let ⟨β, hβ, _⟩ := h.exists_limit hs; ⟨β, hβ⟩
  refine ⟨sep (power l) fun S => IsLgC l S, ⟨fun Z hZ => ((hm Z).1 hZ).1,
    fun Z Z' hZ h1 h2 => (hm _).2 (((hm _).1 hZ).mono h1 h2),
    fun Z Z' hZ hZ' => (hm _).2 (((hm _).1 hZ).inter hs ((hm _).1 hZ')),
    fun Z hZ => by rw [hm, hm]; exact isLgC_or_compl hl hZ, fun h => ?_⟩, fun ξ _ h => ?_,
    fun I F hI hF => ?_, fun f hf => ?_⟩
  · obtain ⟨β, hβ⟩ := hne ((hm _).1 h); exact notMem_empty β hβ
  · -- a large set has elements above each of its elements
    rw [hm] at h
    obtain ⟨β, hβ⟩ := hne h
    obtain ⟨γ, hγ, h1⟩ := h.exists_gt hs (h.1 _ hβ)
    rw [mem_upair, or_self] at hβ hγ
    subst hβ; subst hγ; exact mem_irrefl _ h1
  · -- the least index of a set to which `α` does not belong is constant on a large set
    rw [hm]
    obtain ⟨ρ, hρ, j, hj, hinj⟩ := hI
    let Z := sep l fun α => ∀ i, i ∈ I → α ∈ app F i
    refine (isLgC_or_compl hl (S := Z) fun z hz => ((mem_sep).1 hz).1).resolve_right fun h1 => ?_
    let Q : V → V → Prop := fun α η => ∃ i, i ∈ I ∧ α ∉ app F i ∧ app j i = η
    let G : V → V := fun α => if α ∈ l \ Z then lst (Q α) else ∅
    have hGd : DT fun c : Fin 1 → V => G (c 0) :=
      .ite (by prove_def) (by prove_def) (by prove_def)
    have hG : ∀ α, α ∈ l \ Z → G α ∈ ρ ∧ Q α (G α) := fun α hα => by
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hα
      obtain ⟨i, hi, hi'⟩ : ∃ i, i ∈ I ∧ α ∉ app F i := by
        by_contra h4; push Not at h4; exact h3 ((mem_sep).2 ⟨h2, h4⟩)
      obtain ⟨-, h5, -⟩ :=
        lst_spec (P := Q α) ((hs.isOrd.mem hρ).mem (hj.app_mem hi)) ⟨i, hi, hi', rfl⟩
      rw [show G α = lst (Q α) from ite_eq_left hα]
      obtain ⟨i', h6, h7, h8⟩ := h5
      exact ⟨h8 ▸ hj.app_mem h6, i', h6, h7, h8⟩
    obtain ⟨S, hS, h2⟩ := exists_isLgC_eq hl hGd
      (SmallCard.subset (y := ρ ∪ upair ∅ ∅) (fun z hz => by
        obtain ⟨α, -, rfl⟩ := (mem_repl hGd).1 hz
        by_cases h3 : α ∈ l \ Z
        · exact mem_union.2 (.inl (hG α h3).1)
        · exact mem_union.2 (.inr (mem_upair.2 (.inl (ite_eq_right h3)))))
        (hs.union ⟨ρ, hρ, .refl _⟩ (hs.singleton ∅)))
    have h3 := hS.inter hs h1
    obtain ⟨α, hα⟩ := hne h3
    obtain ⟨h4, h5⟩ := mem_inter.1 hα
    obtain ⟨-, i, hi, -, h6⟩ := hG α h5
    obtain ⟨β, hβ⟩ := hne (h3.inter hs ((hm _).1 (hF i hi)))
    obtain ⟨h8, h9⟩ := mem_inter.1 hβ
    obtain ⟨h10, h11⟩ := mem_inter.1 h8
    obtain ⟨-, i', hi', h12, h13⟩ := hG β h11
    exact h12 (hinj i' i hi' hi (h13.trans ((h2 β h10 α h4).trans h6.symm)) ▸ h9)
  · rw [hm] at hf
    obtain ⟨S, hS, ξ, h1⟩ := hf.exists_const hl (G := app f) (by prove_def)
      fun α hα => ((mem_sep).1 hα).2
    exact ⟨ξ, (hm _).2 (hS.mono (fun α hα => (mem_sep).2 ⟨hS.1 _ hα, h1 α hα⟩)
      fun z hz => ((mem_sep).1 hz).1)⟩

end Sharp

end DerivedModel
