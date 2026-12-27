module

public import SetModel.Determinacy.HomogeneousUB
public import SetModel.UniversallyBaire.InitialTrees

/-!
# The construction of Martin and Steel for a family of systems of measures

The library builds the iteration trees of Martin and Steel for one system `(ν, l)` of measures on
`Z`, indexed by the finite sequences `s` of elements of a set `S` (`MSys.exists_nodes`), and derives
a homogeneity system for the tree `msT Γ ν l S F` (`MSys.exists_homSys`). This file does the same
for all systems `(N(m), L(m))`, `m ∈ M`, of a set at once. The choices at the node `s` are made by one
choice function from the values `N(m)(s ↾ i)`, `L(m)(s ↾ i)`, `i ≤ dom s`, and from the earlier
choices. So the measure at `s` depends only on these finitely many values. This is the continuity
of Remark 3.2 in J. R. Steel, *The derived model theorem*.

* `ItInv.congr`: the invariant of the construction for `s` depends only on the values of the system at
  the restrictions of `s`.
* `cdSys ν l s`: the sequence `s` with the values of the system at its restrictions.
* `exists_nodes_family`: the construction for a family.
* `homSys_of_nodes`: the homogeneity system `msM` of the tree `msT`, for given nodes.
* `exists_homSys_family`: the theorem of Martin and Steel for a family of systems.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The value of a record at the number `i`. -/
local notation:max st "⟪" i "⟫" => app st (num i)

section ZF

variable [IsZF V] {A B D Γ Z R c c' S Y ν ν' l l' s t h a k M N L : V}

theorem rst_dom_self (hs : s ∈ FinSeq S) : rst s (dom s) = s := (mem_FinSeq_dom hs).2.rst_self

/-- The invariant of the construction for `s` depends only on the values of the system at the
restrictions of `s`. -/
theorem ItInv.congr (h1 : ItInv A B D Γ Z c Y ν l s h) (hs : s ∈ FinSeq S)
    (hv : ∀ i, i ∈ succ (dom s) → app ν (rst s i) = app ν' (rst s i))
    (hl : ∀ i, i ∈ succ (dom s) → i ≠ ∅ → app l (rst s i) = app l' (rst s i)) :
    ItInv A B D Γ Z c Y ν' l' s h where
  fn := h1.fn
  ge := h1.ge
  func := h1.func
  recs := h1.recs
  rel i hi := hv i hi ▸ h1.rel i hi
  mono := h1.mono
  low i hi hi0 := hv i hi ▸ hl i hi hi0 ▸ h1.low i hi hi0
  stp m hm := by
    have h2 := hl (dom s) (mem_succ.2 (.inr rfl)) (hm ▸ succ_ne_empty m)
    rw [rst_dom_self hs] at h2
    exact h2 ▸ h1.stp m hm
  root := h1.root

/-! ### Codes of the finite parts of a system -/

/-- The sequence `s` together with the values of the system `(ν, l)` at `s ↾ (i + 1)`. -/
noncomputable def cdSys (ν l s : V) : V := lam (dom s) fun i =>
  opair (app s i) (opair (app ν (rst s (succ i))) (app l (rst s (succ i))))

@[defn] protected theorem DT.cdSys {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => cdSys (f c) (g c) (h c) := by unfold DerivedModel.cdSys; prove_def

theorem app_cdSys {i : V} (hi : i ∈ dom s) : app (cdSys ν l s) i =
    opair (app s i) (opair (app ν (rst s (succ i))) (app l (rst s (succ i)))) := by
  rw [cdSys, app_lam (F := fun i =>
    opair (app s i) (opair (app ν (rst s (succ i))) (app l (rst s (succ i))))) hi]

theorem dom_cdSys : dom (cdSys ν l s) = dom s := (isFn_lam _).dom_eq

/-- The values that occur in the codes for a family of systems. -/
noncomputable def cdV (S M N L : V) : V := prod S (repl (prod M (FinSeq S)) fun p =>
  opair (app (app N (pfst p)) (psnd p)) (app (app L (pfst p)) (psnd p)))

theorem cdSys_mem {m : V} (hm : m ∈ M) (hs : s ∈ FinSeq S) :
    cdSys (app N m) (app L m) s ∈ FinSeq (cdV S M N L) := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
  refine mem_FinSeq.2 ⟨_, hd, (isFn_lam _).isFunc fun i hi => ?_⟩
  change app (cdSys (app N m) (app L m) s) i ∈ _
  have h1 : succ i ∈ succ (dom s) := succ_mem_succ_of_mem (isOrd_of_mem_omega hd) hi
  rw [app_cdSys hi]
  exact opair_mem_prod.2 ⟨hf.app_mem hi, (mem_repl).2 ⟨opair m (rst s (succ i)),
    opair_mem_prod.2 ⟨hm, (rst_mem_FinSeq hs h1).1⟩, by simp only [pfst_opair, psnd_opair]⟩⟩

/-- The code of `s` determines `s`. -/
theorem eq_of_cdSys_eq (hs : s ∈ FinSeq S) (ht : t ∈ FinSeq S) (h1 : cdSys ν l s = cdSys ν' l' t) :
    s = t := by
  have hd : dom s = dom t := by rw [← dom_cdSys (ν := ν) (l := l), h1, dom_cdSys]
  refine (mem_FinSeq_dom hs).2.isFn.ext (hd ▸ (mem_FinSeq_dom ht).2.isFn) fun i hi => ?_
  have h2 := congrArg (fun z => app z i) h1
  simp only [app_cdSys hi, app_cdSys (hd ▸ hi)] at h2
  exact (opair_inj.1 h2).1

/-- Two systems with the same code at `s` have the same values at the restrictions of `s` to positive
numbers. -/
theorem agree_of_cdSys_eq (hs : s ∈ FinSeq S) (h1 : cdSys ν l s = cdSys ν' l' s) {i : V}
    (hi : i ∈ succ (dom s)) (hi0 : i ≠ ∅) :
    app ν (rst s i) = app ν' (rst s i) ∧ app l (rst s i) = app l' (rst s i) := by
  have hd := (mem_FinSeq_dom hs).1
  rcases omega_cases (isOrd_omega.1 _ (succ_mem_omega hd) _ hi) with rfl | ⟨j, hj, rfl⟩
  · exact (hi0 rfl).elim
  have hj' : j ∈ dom s := by
    rcases mem_succ.1 hi with h2 | h2
    · exact (isOrd_of_mem_omega hd).1 _ h2 _ (mem_succ.2 (.inr rfl))
    · exact h2 ▸ mem_succ.2 (.inr rfl)
  have h2 := congrArg (fun z => app z j) h1
  simp only [app_cdSys hj'] at h2
  exact opair_inj.1 (opair_inj.1 h2).2

theorem cdSys_congr (hs : s ∈ FinSeq S) (h1 : ∀ i, i ∈ succ (dom s) →
    app ν (rst s i) = app ν' (rst s i) ∧ app l (rst s i) = app l' (rst s i)) :
    cdSys ν l s = cdSys ν' l' s :=
  (isFn_lam _).ext (isFn_lam _) fun i hi => by
    change app (cdSys ν l s) i = app (cdSys ν' l' s) i
    have h2 := h1 (succ i) (succ_mem_succ_of_mem (isOrd_of_mem_omega (mem_FinSeq_dom hs).1) hi)
    rw [app_cdSys hi, app_cdSys hi, h2.1, h2.2]

/-- The code of a restriction is the restriction of the code. -/
theorem rst_cdSys (hs : s ∈ FinSeq S) {k : V} (hk : k ∈ succ (dom s)) :
    cdSys ν l (rst s k) = rst (cdSys ν l s) k := by
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
  obtain ⟨h1, h2⟩ := rst_mem_FinSeq hs hk
  have hks : k ⊆ dom s := by
    rcases mem_succ.1 hk with h3 | rfl
    exacts [(isOrd_of_mem_omega hd).1 _ h3, fun _ hz => hz]
  have hc : IsFn (cdSys ν l s) (dom s) := isFn_lam _
  have hc' : IsFn (cdSys ν l (rst s k)) k := by
    have h3 : IsFn (cdSys ν l (rst s k)) (dom (rst s k)) := isFn_lam _
    rwa [h2] at h3
  have hkω : k ∈ (omega : V) := isOrd_omega.1 _ (succ_mem_omega hd) _ hk
  refine hc'.ext (hc.rst hks) fun i hi => ?_
  rw [app_cdSys (h2.symm ▸ hi), hc.app_rst hks hi, app_cdSys (hks _ hi), hf.app_rst hks hi,
    rst_rst (succ_subset_of_mem hkω hi)]

theorem cdSys_snoc (hs : s ∈ FinSeq S) (ha : a ∈ S) : cdSys ν l (snoc s a) = snoc (cdSys ν l s)
    (opair a (opair (app ν (snoc s a)) (app l (snoc s a)))) := by
  have hs' := snoc_mem_FinSeq hs ha
  have hd := dom_snoc hs ha
  obtain ⟨hdω, hf⟩ := mem_FinSeq_dom hs
  have h1 := rst_cdSys (ν := ν) (l := l) hs' (k := dom s)
    (hd ▸ mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))
  rw [rst_snoc_of_subset hs ha (Subset.refl _), rst_dom_self hs] at h1
  have hc : IsFn (cdSys ν l (snoc s a)) (succ (dom s)) := hd ▸ isFn_lam _
  have hc' : IsFn (cdSys ν l s) (dom s) := isFn_lam _
  obtain ⟨X, hX, hX'⟩ := hc'.exists_isFunc (opair a (opair (app ν (snoc s a)) (app l (snoc s a))))
  refine hc.ext (isFunc_snoc hX' hX).isFn fun i hi => ?_
  rcases mem_succ.1 hi with hi' | rfl
  · rw [app_snoc_of_mem hX' hX hi', h1, hc.app_rst (fun z hz => mem_succ.2 (.inl hz)) hi']
  · rw [app_snoc_last hX' hX, app_cdSys (hd ▸ hi), app_snoc_last hf ha,
      ← hd, rst_dom_self hs']

end ZF

section ZFC

variable [IsZFC V] {A B D Γ Z R c c' S Y ν l M N L ν₀ : V}

/-- The rounds for all finite sequences give the records of the nodes. -/
theorem nodes_of_iterations (h : MSys A B D Γ Z R c c' S ν l Y) {F : V}
    (h1 : ∀ s, s ∈ FinSeq S → ItInv A B D Γ Z c Y ν l s (app F s) ∧
      ∀ a, a ∈ S → ∃ x, app F (snoc s a) = snoc (app F s) x) :
    Nodes A B D Γ Z c S Y ν l (lam (FinSeq S) fun s => app (app F s) (dom s)) := by
  -- the rounds for `s` are the last rounds for the restrictions of `s`
  have key : ∀ s, s ∈ FinSeq S →
      ∀ i, i ∈ succ (dom s) → app (app F s) i = app (app F (rst s i)) i := by
    have h2 : ∀ k, k ∈ (omega : V) →
        ∀ s, IsFunc s k S → ∀ i, i ∈ succ k → app (app F s) i = app (app F (rst s i)) i :=
        fun k hk => by
      refine omega_induction (P := fun k =>
        ∀ s, IsFunc s k S → ∀ i, i ∈ succ k → app (app F s) i = app (app F (rst s i)) i)
        (by prove_def) (fun s hs i hi => ?_) (fun k hk ih s hs i hi => ?_) hk
      · obtain rfl : i = ∅ := (mem_succ.1 hi).resolve_left (notMem_empty _)
        rw [hs.rst_self]
      · rcases mem_succ.1 hi with hi | rfl
        · have hsub : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
          have hsk := hs.rst hsub
          have ha := hs.app_mem (mem_succ.2 (.inr rfl))
          have hsF : rst s k ∈ FinSeq S := mem_FinSeq.2 ⟨k, hk, hsk⟩
          have e : s = snoc (rst s k) (app s k) :=
              hs.isFn.ext (isFunc_snoc hsk ha).isFn fun i hi => by
            rcases mem_succ.1 hi with hi | rfl
            · rw [app_snoc_of_mem hsk ha hi, hs.app_rst hsub hi]
            · rw [app_snoc_last hsk ha]
          obtain ⟨x, hx⟩ := (h1 _ hsF).2 _ ha
          have h3 := (h1 _ hsF).1.fn
          rw [hsk.dom_eq] at h3
          obtain ⟨X, hX, h4⟩ := h3.exists_isFunc x
          have hik : i ⊆ k := by
            rcases mem_succ.1 hi with h5 | rfl
            exacts [(isOrd_of_mem_omega hk).1 _ h5, fun _ hz => hz]
          rw [← e] at hx
          rw [hx, app_snoc_of_mem h4 hX hi, ih _ hsk i hi, rst_rst hik]
        · rw [hs.rst_self]
    exact fun s hs => h2 _ (mem_FinSeq_dom hs).1 s (mem_FinSeq_dom hs).2
  let r : V := lam (FinSeq S) fun s => app (app F s) (dom s)
  have hr : ∀ {s}, s ∈ FinSeq S → app r s = app (app F s) (dom s) :=
    fun hs => app_lam (F := fun s => app (app F s) (dom s)) hs
  have hr' : ∀ {s i}, s ∈ FinSeq S → i ∈ succ (dom s) → app (app F s) i = app r (rst s i) :=
      fun {s i} hs hi => by
    rw [hr (rst_mem_FinSeq hs hi).1, (rst_mem_FinSeq hs hi).2, key s hs i hi]
  change Nodes A B D Γ Z c S Y ν l r
  refine ⟨?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs i hi => ?_,
    fun s hs i hi hi0 => ?_, fun s hs m hm => ?_⟩
  · have h2 := (h1 _ (empty_mem_FinSeq S)).1.root
    rw [hr (empty_mem_FinSeq S), dom_empty]; exact h2
  · rw [hr hs]; exact (h1 s hs).1.ge
  · rw [hr hs]; exact (h1 s hs).1.func
  · rw [hr hs]; exact (h1 s hs).1.recs _ (mem_succ.2 (.inr rfl))
  · rw [hr hs, ← hr' hs hi]; exact (h1 s hs).1.rel i hi
  · rw [hr hs]; exact (h1 s hs).1.low i hi hi0
  · have hm' : m ∈ succ (dom s) := mem_succ.2 (.inl (hm ▸ mem_succ.2 (.inr rfl)))
    have hl : app l s ∈ succ (dom s) := mem_succ.2 (.inl (h.l_mem s hs (hm ▸ succ_ne_empty m)))
    rw [hr hs, ← hr' hs hm', ← hr' hs hl]; exact (h1 s hs).1.stp m hm

/-- **The construction for a family of systems.** The systems `(N(m), L(m))`, `m ∈ M`, with the same
measure at `∅` have nodes such that the record at `s` depends only on the values of the system at
the restrictions of `s`. -/
theorem exists_nodes_family (h0 : ∀ m, m ∈ M → app (app N m) ∅ = ν₀)
    (h : ∀ m, m ∈ M → MSys A B D Γ Z R c c' S (app N m) (app L m) Y) :
    ∃ r, ∀ m, m ∈ M → Nodes A B D Γ Z c S Y (app N m) (app L m) (app r m) ∧
      ∀ m', m' ∈ M → ∀ s, s ∈ FinSeq S → (∀ i, i ∈ succ (dom s) →
        app (app N m) (rst s i) = app (app N m') (rst s i) ∧
          app (app L m) (rst s i) = app (app L m') (rst s i)) →
        app (app r m) s = app (app r m') s := by
  by_cases hM : ∃ m₀, m₀ ∈ M
  swap
  · exact ⟨∅, fun m hm => (hM ⟨m, hm⟩).elim⟩
  obtain ⟨m₀, hm₀⟩ := hM
  -- agreement of the systems with the same code
  have hag : ∀ {m m' s h₁}, m ∈ M → m' ∈ M → s ∈ FinSeq S →
      cdSys (app N m) (app L m) s = cdSys (app N m') (app L m') s →
      ItInv A B D Γ Z c Y (app N m) (app L m) s h₁ →
      ItInv A B D Γ Z c Y (app N m') (app L m') s h₁ := fun {m m' s h₁} hm hm' hs e h1 => by
    refine ItInv.congr h1 hs (fun i hi => ?_) fun i hi hi0 => (agree_of_cdSys_eq hs e hi hi0).2
    by_cases hi0 : i = ∅
    · rw [hi0, rst_empty, h0 m hm, h0 m' hm']
    · exact (agree_of_cdSys_eq hs e hi hi0).1
  let P : V → V → Prop := fun t H => ∀ m, m ∈ M → ∀ s, s ∈ FinSeq S →
    t = cdSys (app N m) (app L m) s → ItInv A B D Γ Z c Y (app N m) (app L m) s H
  have hP : ∀ t H, P t H ↔ ∀ m, m ∈ M → ∀ s, s ∈ FinSeq S →
    t = cdSys (app N m) (app L m) s → ItInv A B D Γ Z c Y (app N m) (app L m) s H := fun _ _ => .rfl
  obtain ⟨H₀, hH₀⟩ := (h m₀ hm₀).exists_root
  have hE : ∀ {s : V}, s ∈ FinSeq S → dom s = ∅ → s = ∅ := fun {s} hs hd => by
    have := rst_dom_self hs; rw [hd, rst_empty] at this; exact this.symm
  have hroot : P ∅ H₀ := fun m hm s hs e => by
    have hs0 : s = ∅ := hE hs (by rw [← dom_cdSys (ν := app N m) (l := app L m), ← e, dom_empty])
    subst hs0
    refine hag hm₀ hm hs ?_ hH₀
    refine (isFn_lam _).ext (isFn_lam _) fun i hi => ?_
    rw [dom_empty] at hi; exact (notMem_empty _ hi).elim
  obtain ⟨F, -, -, hF⟩ := exists_seq_rec (S := cdV S M N L) (P := P) (by prove_def) hroot
    fun t ht H hH a ha => by
      by_cases hex : ∃ m, m ∈ M ∧ ∃ s, s ∈ FinSeq S ∧ snoc t a = cdSys (app N m) (app L m) s
      · obtain ⟨m, hm, s, hs, e⟩ := hex
        have hds : dom s = succ (dom t) := by
          rw [← dom_cdSys (ν := app N m) (l := app L m), ← e, dom_snoc ht ha]
        have hdt : dom t ∈ dom s := hds ▸ mem_succ.2 (.inr rfl)
        have hdt' : dom t ∈ succ (dom s) := mem_succ.2 (.inl hdt)
        obtain ⟨hs1, hs2⟩ := rst_mem_FinSeq hs hdt'
        have hsf := (mem_FinSeq_dom hs).2
        have ha' := hsf.app_mem hdt
        have hsf' := hds ▸ hsf
        have es : s = snoc (rst s (dom t)) (app s (dom t)) := by
          have hsub : dom t ⊆ succ (dom t) := fun z hz => mem_succ.2 (.inl hz)
          refine hsf'.isFn.ext (isFunc_snoc (hsf'.rst hsub) ha').isFn fun i hi => ?_
          rcases mem_succ.1 hi with hi' | rfl
          · rw [app_snoc_of_mem (hsf'.rst hsub) ha' hi', hsf'.app_rst hsub hi']
          · rw [app_snoc_last (hsf'.rst hsub) ha']
        have h1 : ItInv A B D Γ Z c Y (app N m) (app L m) (rst s (dom t)) H := by
          refine hH m hm _ hs1 ?_
          rw [rst_cdSys hs hdt', ← e, rst_snoc_of_subset ht ha (Subset.refl _), rst_dom_self ht]
        obtain ⟨x, hx⟩ := (h m hm).exists_next hs1 h1 ha'
        rw [← es] at hx
        refine ⟨x, fun m' hm' s' hs' e' => ?_⟩
        have e1 := e.symm.trans e'
        obtain rfl := eq_of_cdSys_eq hs hs' e1
        exact hag hm hm' hs e1 hx
      · exact ⟨∅, fun m hm s hs e => (hex ⟨m, hm, s, hs, e⟩).elim⟩
  have hD : DT fun c : Fin 2 → V => app F (cdSys (app N (c 0)) (app L (c 0)) (c 1)) := by prove_def
  let F' : V → V := fun m => lam (FinSeq S) fun s => app F (cdSys (app N m) (app L m) s)
  have hF' : ∀ {m s}, s ∈ FinSeq S → app (F' m) s = app F (cdSys (app N m) (app L m) s) :=
    fun {m s} hs => app_lam (F := fun s => app F (cdSys (app N m) (app L m) s)) hs
  let r : V := lam M fun m => lam (FinSeq S) fun s => app (app (F' m) s) (dom s)
  have hr : ∀ {m}, m ∈ M → app r m = lam (FinSeq S) fun s => app (app (F' m) s) (dom s) :=
    fun {m} hm => app_lam (F := fun m => lam (FinSeq S) fun s => app (app (F' m) s) (dom s)) hm
  refine ⟨r, fun m hm => ⟨?_, fun m' hm' s hs hs' => ?_⟩⟩
  · rw [hr hm]
    refine nodes_of_iterations (h m hm) fun s hs => ?_
    rw [hF' hs]
    obtain ⟨h1, h2⟩ := hF _ (cdSys_mem hm hs)
    refine ⟨h1 m hm s hs rfl, fun a ha => ?_⟩
    have hs1 := snoc_mem_FinSeq hs ha
    rw [hF' hs1, cdSys_snoc hs ha]
    refine h2 _ ?_
    have h3 := (mem_FinSeq_dom (cdSys_mem (N := N) (L := L) hm hs1)).2
    rw [dom_cdSys, dom_snoc hs ha, cdSys_snoc hs ha] at h3
    have h4 := h3.app_mem (mem_succ.2 (.inr rfl))
    have hc : IsFn (cdSys (app N m) (app L m) s) (dom s) := isFn_lam _
    obtain ⟨X, hX, hX'⟩ := hc.exists_isFunc
      (opair a (opair (app (app N m) (snoc s a)) (app (app L m) (snoc s a))))
    rwa [app_snoc_last hX' hX] at h4
  · rw [hr hm, hr hm', app_lam (F := fun s => app (app (F' m) s) (dom s)) hs,
      app_lam (F := fun s => app (app (F' m') s) (dom s)) hs, hF' hs, hF' hs, cdSys_congr hs hs']

end ZFC

/-! ### The homogeneity systems -/

section

local macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.memApp ?_ ?_ ?_)

variable [IsZFC V] {A B D Γ Z R c c' S Y ν l I q r top κ δ σ M N L ν₀ : V}

/-- **The theorem of Martin and Steel for given nodes**: the measures `msM r S Y` are a homogeneity
system for the tree `msT Γ ν l S Y`, and the tree projects to the set of the sequences whose section
has ranks. This is `MSys.exists_homSys` of the library with its tree and its measures named. -/
theorem homSys_of_nodes (h : MSys A B D Γ Z R c c' S ν l Y) (hr : Nodes A B D Γ Z c S Y ν l r)
    (hA' : PowCl A) (hY' : FinSeq Y ∈ A) (hκ : IsOrd κ) (hω : omega ∈ κ) (hκB : Vs κ ⊆ B)
    (hq : Lad A D I q) (htop : top ∈ I) (hsm : SmallCard top) (hYt : FinSeq Y ∈ Vs top)
    (hYc : SizeLt (FinSeq Y) top)
    (hrk : ∀ x, x ∈ projM (msT Γ ν l S Y) S Y → ∃ ρ, RkB Γ Z l top x ρ) :
    IsHomSys κ (FinSeq Y) S Y (msT Γ ν l S Y) (msM r S Y) ∧
      ∀ x, IsFunc x omega S → (∃ ρ, RkB Γ Z l top x ρ) → x ∈ projM (msT Γ ν l S Y) S Y := by
  have hA := h.mc.mdl
  have hBA := hA.trans _ h.B_mem_A
  -- the condition of the tree for restrictions of two sequences
  have hstp : ∀ {s u i k : V},
      i ≠ ∅ → i ∈ k → k ∈ (omega : V) →
        ∀ {s' u' a : V}, k ⊆ a → IsFunc u' a Y → s = rst s' k → u = rst u' k →
          IsFunc (rst s' i) i S → (StpT Γ ν l s u i ↔ StpT Γ ν l s' u' i) :=
          fun {s u i k} hi0 hi hk {s' u' a} hka hu' hs hu hsi => by
    have hik := (isOrd_of_mem_omega hk).1 _ hi
    have hiω := isOrd_omega.1 _ hk _ hi
    subst hs; subst hu
    have hli : app l (rst s' i) ∈ i := by
      have := h.l_mem _ (mem_FinSeq_of_isFunc hiω hsi) (by rwa [hsi.dom_eq])
      rwa [hsi.dom_eq] at this
    unfold StpT
    rw [rst_rst hik, hu'.app_rst hka hi, hu'.app_rst hka (hik _ hli)]
  have hrestr : ∀ s u k, opair s u ∈ msT Γ ν l S Y → k ∈ (omega : V) →
      opair (rst s k) (rst u k) ∈ msT Γ ν l S Y := fun s u k h1 hk => by
    obtain ⟨m, hm, hs, hu, h2⟩ := mem_msT.1 h1
    by_cases h3 : k ∈ m
    · have hkm := (isOrd_of_mem_omega hm).1 _ h3
      refine mem_msT.2 ⟨k, hk, hs.rst hkm, hu.rst hkm, fun i hi hi0 => ?_⟩
      exact (hstp hi0 hi hk hkm hu rfl rfl
        (hs.rst fun z hz => hkm _ ((isOrd_of_mem_omega hk).1 _ hi _ hz))).2 (h2 i (hkm _ hi) hi0)
    · have hmk : m ⊆ k := by
        rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega hm) with h4 | rfl | h4
        exacts [(h3 h4).elim, fun _ hz => hz, (isOrd_of_mem_omega hk).1 _ h4]
      rwa [rst_of_dom_subset hs hmk, rst_of_dom_subset hu hmk]
  have hcc : ∀ x, IsFunc x omega S → (∃ ρ, RkB Γ Z l top x ρ) →
      CC (lam omega fun k => app (msM r S Y) (rst x k)) := fun x hx ⟨ρ, hρ⟩ =>
    hr.cc_of_ranks h hA' hY' hq htop hsm hYt hYc hx hρ
  have hlarge : ∀ s, s ∈ FinSeq S → sep (FinSeq Y) (fun u => opair s u ∈ msT Γ ν l S Y) ∈
      app (msM r S Y) s := fun s hs => by
    rw [app_msM hs]; exact hr.large h hA' hY' hκ hω hκB hs
  refine ⟨⟨fun s u h1 => ?_, hrestr, fun s hs => ?_,
    hlarge, fun s hs k hk X hX => ?_, fun x hx h1 => ?_⟩, fun x hx hρ => ?_⟩
  · obtain ⟨k, hk, h2, h3, -⟩ := mem_msT.1 h1
    exact ⟨k, hk, h2, h3⟩
  · rw [app_msM hs]; exact isCM_sdm (hr.ge s hs) hA hA' hY' (hr.seed_mem h.Y_mem hY' hs) hκ hκB hBA
  · -- coherence
    have hk' : k ∈ succ (dom s) := mem_succ.2 (.inl hk)
    obtain ⟨hsk, hdk⟩ := rst_mem_FinSeq hs hk'
    rw [app_msM hsk] at hX
    obtain ⟨hXY, hX'⟩ := mem_sdm.1 hX
    have hXA := hA' _ hY' _ hXY
    obtain ⟨hn, hsf⟩ := mem_FinSeq_dom hs
    have hkω := isOrd_omega.1 _ hn _ hk
    have hkn := (isOrd_of_mem_omega hn).1 _ hk
    have hj := (hr.ge s hs).emb
    let X' : V := sep (FinSeq Y) fun u => rst u k ∈ X
    have hX'' : ∀ u, u ∈ X' ↔ u ∈ FinSeq Y ∧ rst u k ∈ X := fun u => (mem_sep)
    have hsub : X' ⊆ FinSeq Y := fun u hu => ((hX'' u).1 hu).1
    have h1 :=
      (hj.d0 (p := fun _ c =>
        ∀ u, u ∈ c 0 → ∀ w, w ∈ c 1 → IsFunc w (c 2) (c 3) → (∀ p, p ∈ w → p ∈ u) → u ∈ c 4)
        (by prove_dl) (c := ![FinSeq Y, X, k, Y, X'])
        (forall_vecCons hY' (forall_vecCons hXA
          (forall_vecCons (hj.dom.fin _ (omega_subset_Vs hkω))
            (forall_vecCons h.Y_mem (forall_vecCons (hA' _ hY' _ hsub) forall_vecEmpty)))))).2 fun u
              hu w hw hw' hwu => (hX'' u).2 ⟨hu,
                (eq_rst_of_subset (mem_FinSeq_dom hu).2 hw' hwu).2 ▸ hw⟩
    have h2 := h1 _ (hr.seed_mem h.Y_mem hY' hs) (rst (Nodes.seed r s) k)
    change _ ∈ app (app r s)⟪1⟫ X → IsFunc _ (app (app r s)⟪1⟫ k) (app (app r s)⟪1⟫ Y) → _ at h2
    rw [hj.fix_nat hkω] at h2
    rw [app_msM hs]
    refine mem_sdm.2 ⟨hsub, h2 ?_ ((hr.isFunc_seed hs).rst hkn) rst_subset⟩
    rw [Nodes.seed, rst_rst hkn]
    exact (hr.seed_restr h.Y_mem hXA hs hk').2 hX'
  · exact hcc x hx (hrk x (mem_projM.2 ⟨hx, h1⟩))
  · rw [mem_projM]
    refine ⟨hx, ?_⟩
    obtain ⟨t, ht, m, hm, h1⟩ :=
        hcc x hx hρ (lam omega fun k => sep (FinSeq Y) fun u => opair (rst x k) u ∈ msT Γ ν l S Y)
          fun k hk => by
      rw [app_lam (F := fun k => sep (FinSeq Y) fun u => opair (rst x k) u ∈ msT Γ ν l S Y) hk,
        app_lam (F := fun k => app (msM r S Y) (rst x k)) hk]
      exact hlarge _ (Nodes.mem_seq hx hk).1
    have h2 : ∀ k, k ∈ (omega : V) → m ⊆ k → opair (rst x k) (rst t k) ∈ msT Γ ν l S Y :=
        fun k hk hmk => by
      have h3 := h1 k hk hmk
      rw [app_lam (F := fun k => sep (FinSeq Y) fun u => opair (rst x k) u ∈ msT Γ ν l S Y) hk]
        at h3
      exact ((mem_sep).1 h3).2
    have h3 : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ msT Γ ν l S Y := fun k hk => by
      by_cases h4 : m ⊆ k
      · exact h2 k hk h4
      · have hkm : k ⊆ m := by
          rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega hm) with h5 | rfl | h5
          exacts [(isOrd_of_mem_omega hm).1 _ h5, fun _ hz => hz,
            (h4 ((isOrd_of_mem_omega hk).1 _ h5)).elim]
        have h5 := hrestr _ _ k (h2 m hm fun _ hz => hz) hk
        rwa [rst_rst hkm, rst_rst hkm] at h5
    refine ⟨t, ht.isFunc fun i hi => ?_, h3⟩
    obtain ⟨k, hk, h4, h5, -⟩ := mem_msT.1 (h3 _ (succ_mem_omega hi))
    obtain rfl : succ i = k :=
      (hx.rst (mem_omega_subset (succ_mem_omega hi))).dom_eq.symm.trans h4.dom_eq
    have h6 := h5.app_mem (mem_succ.2 (.inr rfl))
    obtain ⟨X, -, h7⟩ := ht.exists_isFunc ∅
    rwa [h7.app_rst (mem_omega_subset hk) (mem_succ.2 (.inr rfl))] at h6

end

section

variable [IsZFC V] {δ S Γ Z M N L σ ν₀ : V}

/-- **The theorem of Martin and Steel for a family of systems of measures.** Let `δ` be a Woodin
cardinal and `S ∈ V_δ`. For each `m ∈ M` let `ν = N(m)` be a system of ultrafilters on `Z`, indexed by
the finite sequences `s` of elements of `S`, that are complete for partitions into `V_δ` pieces, and
let `ν_s` project to `ν_{s ↾ l(s)}` by the relation `Γ`, for `l = L(m)`. Suppose that the sections of
the elements of the projection of `msT Γ ν l S (Z → c)` have ranks below `σ`, for each `c`. Then
there is one set `F = (Z → c)` such that for each `κ < δ` the trees `msT Γ ν l S F` have
`κ`-complete homogeneity systems, and the measure at `s` depends only on the values of `ν` and `l` at the
restrictions of `s`. -/
theorem exists_homSys_family (hδ : HasStrongEmb δ) (hS : S ∈ Vs δ) (hσ : IsOrd σ)
    (h0 : ∀ m, m ∈ M → app (app N m) ∅ = ν₀)
    (hl : ∀ m, m ∈ M → ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → app (app L m) s ∈ dom s)
    (hcpl : ∀ m, m ∈ M → ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → ∀ X, X ∈ app (app N m) s →
      ∀ F, IsFunc F X (Vs δ) →
        ∃ d, d ∈ Vs δ ∧ ∃ Y, Y ∈ app (app N m) s ∧ ∀ f, f ∈ Y → f ∈ X ∧ d = app F f)
    (hprj : ∀ m, m ∈ M → ∀ s, s ∈ FinSeq S → dom s ≠ ∅ →
      PrjM (app (app N m) s) (app (app N m) (rst s (app (app L m) s))) Γ s)
    (hrel : ∀ s f g, opair s (opair f g) ∈ Γ → f ∈ Z ∧ g ∈ Z)
    (hne : ∀ m, m ∈ M → ∀ s, s ∈ FinSeq S → ∀ X, X ∈ app (app N m) s → (∃ f, f ∈ X) ∧ X ⊆ Z)
    (hroot : ∃ g, g ∈ Z ∧ upair g g ∈ ν₀)
    (hrk : ∀ m, m ∈ M → ∀ c x,
      x ∈ projM (msT Γ (app N m) (app L m) S (funcs Z c)) S (funcs Z c) →
        ∃ ρ, RkB Γ Z (app L m) σ x ρ) :
    ∃ c, ∀ κ, IsOrd κ → omega ∈ κ → κ ∈ δ → ∃ Q, ∀ m, m ∈ M →
      IsHomSys κ (FinSeq (funcs Z c)) S (funcs Z c)
        (msT Γ (app N m) (app L m) S (funcs Z c)) (app Q m) ∧
      (∀ x, IsFunc x omega S → (∃ ρ, RkB Γ Z (app L m) σ x ρ) →
        x ∈ projM (msT Γ (app N m) (app L m) S (funcs Z c)) S (funcs Z c)) ∧
      ∀ m', m' ∈ M → ∀ s, s ∈ FinSeq S → (∀ i, i ∈ succ (dom s) →
        app (app N m) (rst s i) = app (app N m') (rst s i) ∧
          app (app L m) (rst s i) = app (app L m') (rst s i)) →
        app (app Q m) s = app (app Q m') s := by
  have hδl := hδ.1.1.1
  obtain ⟨θ₀, R, c, c', hθ₀, hc⟩ := exists_mC (Γ := Γ) (Z := Z) hδ
  refine ⟨succ c, fun κ hκ hω hκδ => ?_⟩
  obtain ⟨Y, hYe⟩ : ∃ Y : V, Y = funcs Z (succ c) := ⟨_, rfl⟩
  have hY : ∀ F, F ∈ Y ↔ IsFunc F Z (succ c) := fun F => by rw [hYe]; exact mem_funcs
  rw [← hYe]
  -- the level `V_β` that contains the finite sequences and the index sets of the intersections
  have hFS := FinSeq_mem_Vs hδl hδ.1.2.1 hS
  have hβ₀ := (SetModel.mem_Vs hδl.1).1 hFS
  obtain ⟨β, hβO, hβ, hκβ, hSβ⟩ : ∃ β : V, IsOrd β ∧ β ∈ δ ∧ κ ⊆ β ∧ rk (FinSeq S) ⊆ β :=
    ⟨_, hκ.union (isOrd_rk _), hδl.1.union_mem hκδ hβ₀, fun z hz => mem_union.2 (.inl hz),
      fun z hz => mem_union.2 (.inr hz)⟩
  -- the length of the ladder
  obtain ⟨m, hm, hm', -⟩ := exists_card (FinSeq Y)
  obtain ⟨top, htop, h1⟩ := exists_smallCard_mem ((hσ.union (isOrd_rk (FinSeq Y))).union hm.1)
  have htO := htop.isOrd
  have h2 := (hσ.union (isOrd_rk (FinSeq Y))).mem_of_subset_of_mem htO
    (fun z hz => mem_union.2 (.inl hz)) h1
  have hσt : σ ⊆ top := htO.1 _ (hσ.mem_of_subset_of_mem htO (fun z hz => mem_union.2 (.inl hz)) h2)
  have hYt : FinSeq Y ∈ Vs top :=
    (SetModel.mem_Vs htO).2 ((isOrd_rk _).mem_of_subset_of_mem htO
      (fun z hz => mem_union.2 (.inr hz)) h2)
  have hYc : SizeLt (FinSeq Y) top :=
    ⟨m, hm.1.mem_of_subset_of_mem htO (fun z hz => mem_union.2 (.inr hz)) h1, hm'⟩
  -- the model
  let NV : V := repl M (app N)
  obtain ⟨θ, hθ, h3⟩ :=
    exists_isTl hδ.1.smallCard
      (isOrd_rk (opair (tlt δ ∅ (succ top))
        (opair θ₀ (opair NV (opair (FinSeq Y) (opair Y (succ top)))))))
  have hθl := hθ.isLim
  obtain ⟨h4, h5⟩ := mem_of_opair_mem_Vs hθl ((SetModel.mem_Vs hθl.1).2 h3)
  obtain ⟨h6, h5⟩ := mem_of_opair_mem_Vs hθl h5
  obtain ⟨h7, h5⟩ := mem_of_opair_mem_Vs hθl h5
  obtain ⟨h8, h5⟩ := mem_of_opair_mem_Vs hθl h5
  obtain ⟨h9, h10⟩ := mem_of_opair_mem_Vs hθl h5
  have h4 := ord_of_mem_Vs hθl (isOrd_tlt _ _ _) h4
  have h6 := ord_of_mem_Vs hθl hθ₀.isLim.1 h6
  have hsys : ∀ m, m ∈ M → MSys (Vs θ) (Vs β) (Vs δ) Γ Z R c c' S (app N m) (app L m) Y :=
      fun m hm =>
    ⟨hc.mono hθ.1.isMdl (isLvl_Vs hθl hθ₀.isLim hθ₀.1.omega_mem h6) (hδ.wd hθl hθ.2.1),
      Vs_mem_Vs hδl hβ, fun s hs => Vs_mono (isOrd_rk _) hβO hSβ _ (subset_Vs_rk _ _ hs),
      isTrans_Vs hθl.1 _ h7 _ ((mem_repl).2 ⟨m, hm, rfl⟩),
      hl m hm, fun s hs hs0 X hX F _ hF => hcpl m hm s hs hs0 X hX F hF, hprj m hm, hrel,
      hne m hm, h0 m hm ▸ hroot, h9, fun F _ => hY F⟩
  obtain ⟨r, hr⟩ := exists_nodes_family h0 hsys
  refine ⟨lam M fun m => msM (app r m) S Y, fun m hm => ?_⟩
  have hQ : ∀ {m}, m ∈ M → app (lam M fun m => msM (app r m) S Y) m = msM (app r m) S Y :=
    fun hm => app_lam (F := fun m => msM (app r m) S Y) hm (by unfold msM; prove_def)
  obtain ⟨h11, h12⟩ := homSys_of_nodes (hsys m hm) (hr m hm).1
    (fun x hx y hy => isTrans_mem_Vs hθl hy hx) h8 hκ hω
    (Vs_mono hκ hβO hκβ) (lad_Vs hδ.1 isOrd_empty htO.succ.1 hθl h10 h4) (mem_succ.2 (.inr rfl))
    htop hYt hYc fun x hx => by
      subst hYe
      exact (hrk m hm _ x hx).imp fun ρ h => h.mono hσt
  rw [hQ hm]
  refine ⟨h11, fun x hx hρ => h12 x hx (hρ.imp fun ρ h => h.mono hσt), fun m' hm' s hs h13 => ?_⟩
  rw [hQ hm', app_msM hs, app_msM hs, Nodes.seed, Nodes.seed, (hr m hm).2 m' hm' s hs h13]

end

end DerivedModel
