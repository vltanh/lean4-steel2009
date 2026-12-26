module

public import DerivedModel.Section5.TreeProductionHulls

/-!
# Clubs of countable hulls

* `exists_fn_finSeq`: closure under a function on the finite subsets of `M` follows from closure under a
  function on the finite sequences of elements of `M`.
* `Sub.elemSub`: the trace on `M` of an elementary submodel of the universe is an elementary submodel
  of `M` (`ElemSub`).
* `incH φ a κ M σ`: the set of the countable `x ⊆ M` for which `σ''x` is not generically correct.
  `exists_clubCorrect_of_not_isStat`: if it is not stationary, then there are club many countable
  `X ⊆ M` such that `σ''X` is generically correct.
* `exists_clubCorrect_of_hull`: if the traces on `M` of the countable elementary submodels with a given
  parameter are generically correct, then there are club many countable `X ⊆ M` such that `σ''X` is
  generically correct.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

section Closure

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem ran_snoc (s x : V) : ran (snoc s x) = ran s ∪ upair x x := SetModel.ext fun z => by
  rw [mem_ran, mem_union, mem_ran, mem_upair, or_self]
  constructor
  · rintro ⟨i, hi⟩
    rcases mem_union.1 hi with h | h
    · exact .inl ⟨i, h⟩
    · rw [mem_upair, or_self] at h
      exact .inr (opair_inj.1 h).2
  · rintro (⟨i, hi⟩ | rfl)
    · exact ⟨i, mem_union.2 (.inl hi)⟩
    · exact ⟨dom s, mem_union.2 (.inr (by simp))⟩

theorem snoc_ne_empty (s x : V) : snoc s x ≠ ∅ := fun h =>
  notMem_empty (opair (dom s) x) (h ▸ mem_union.2 (.inr (by simp)))

/-- Closure under a function on finite sets follows from closure under a function on finite
sequences. -/
theorem exists_fn_finSeq {M κ E : V} (hω : omega ⊆ M) (hκ : κ ∈ M) (hE : IsFunc E (fins M) (fins M)) :
    ∃ F, IsFunc F (FinSeq M) M ∧ ∀ X, X ⊆ M → κ ∈ X → (∀ s, s ∈ FinSeq X → app F s ∈ X) →
      ClosedUnder E X := by
  -- enumerations of the values of `E`
  obtain ⟨N, -, hN⟩ := exists_fn (R := fun u h => (∀ m, m ∈ (omega : V) → app h m ∈ M) ∧
      ∀ z, z ∈ app E u ∨ z ∈ app E (u \ upair κ κ) → ∃ m, m ∈ (omega : V) ∧ app h m = z) (fins M)
    fun u hu => by
      have hu' := fins_sdiff κ hu
      obtain ⟨h, -, h1, h2⟩ := exists_enum_omega (x := app E u ∪ app E (u \ upair κ κ)) κ
        (union_leC_omega (fins_leC_omega (hE.app_mem hu)) (fins_leC_omega (hE.app_mem hu')))
      refine ⟨h, fun m hm => ?_, fun z hz => h2 z (mem_union.2 hz)⟩
      rcases h1 m hm with h3 | h3
      · exact (mem_union.1 h3).elim (fins_subset (hE.app_mem hu) _) (fins_subset (hE.app_mem hu') _)
      · exact h3 ▸ hκ
  have hranf : ∀ {X s : V}, s ∈ FinSeq X → ran s ∈ fins X := fun {X s} hs => by
    refine FinSeq_induction (M := X) (Q := fun s => ran s ∈ fins X) ?_ (fun s x hx ih => ?_) hs
    · rw [show ran (∅ : V) = ∅ from SetModel.ext fun z => by rw [mem_ran]; simp]
      exact empty_mem_fins X
    · rw [ran_snoc]; exact insert_mem_fins ih hx
  have h0 : ∀ X : V, ∅ ∈ FinSeq X := empty_mem_FinSeq
  obtain ⟨F, hFn, hF⟩ := exists_fn (R := fun s z => z ∈ M ∧ (s = ∅ → z = ∅) ∧
      (∀ k, k ∈ (omega : V) → s = snoc ∅ k → z = succ k) ∧
        ∀ t m, t ∈ FinSeq M → t ≠ ∅ → m ∈ (omega : V) → s = snoc t m → z = app (app N (ran t)) m)
    (FinSeq M) fun s hs => by
      by_cases h1 : ∃ k, k ∈ (omega : V) ∧ s = snoc ∅ k
      · obtain ⟨k, hk, rfl⟩ := h1
        refine ⟨succ k, hω _ (succ_mem_omega hk), fun h => (snoc_ne_empty _ _ h).elim,
          fun k' hk' h => ?_, fun t m ht hne hm h => ?_⟩
        · rw [(snoc_inj (h0 M) (h0 M) (hω k hk) (hω k' hk') h).2]
        · exact (hne (snoc_inj (h0 M) ht (hω k hk) (hω m hm) h).1.symm).elim
      by_cases h2 : ∃ t m, t ∈ FinSeq M ∧ m ∈ (omega : V) ∧ s = snoc t m
      · obtain ⟨t, m, ht, hm, rfl⟩ := h2
        refine ⟨app (app N (ran t)) m, (hN _ (hranf ht)).1 m hm, fun h => (snoc_ne_empty _ _ h).elim,
          fun k hk h => (h1 ⟨k, hk, h⟩).elim, fun t' m' ht' _ hm' h => ?_⟩
        obtain ⟨rfl, rfl⟩ := snoc_inj ht ht' (hω m hm) (hω m' hm') h
        rfl
      · exact ⟨∅, hω _ empty_mem_omega, fun _ => rfl, fun k hk h => (h1 ⟨k, hk, h⟩).elim,
          fun t m ht _ hm h => (h2 ⟨t, m, ht, hm, h⟩).elim⟩
  refine ⟨F, hFn.isFunc fun s hs => (hF s hs).1, fun X hX hκX hcl t ht => ?_⟩
  have hωX : ∀ k, k ∈ (omega : V) → k ∈ X := fun k hk =>
    omega_induction (P := fun k => k ∈ X) (by prove_def)
      (by have h1 := hcl ∅ (h0 X); rwa [(hF ∅ (h0 M)).2.1 rfl] at h1)
      (fun k hk ih => by
        have h1 := hcl _ (snoc_mem_FinSeq (h0 X) ih)
        rwa [(hF _ (snoc_mem_FinSeq (h0 M) (hω k hk))).2.2.1 k hk rfl] at h1) hk
  obtain ⟨s, hs, hne, hsr⟩ : ∃ s, s ∈ FinSeq X ∧ s ≠ ∅ ∧ ran s = t ∪ upair κ κ := by
    refine fins_induction (X := X) (P := fun t => ∃ s, s ∈ FinSeq X ∧ s ≠ ∅ ∧ ran s = t ∪ upair κ κ)
      ⟨snoc ∅ κ, snoc_mem_FinSeq (h0 X) hκX, snoc_ne_empty _ _, ?_⟩
        (fun t x _ hx ⟨s, hs, _, hsr⟩ => ⟨snoc s x, snoc_mem_FinSeq hs hx, snoc_ne_empty _ _, ?_⟩) ht
    · rw [ran_snoc]
      refine congrArg (· ∪ upair κ κ) (SetModel.ext fun z => by rw [mem_ran]; simp)
    · rw [ran_snoc, hsr]
      exact SetModel.ext fun z => by simp only [mem_union]; tauto
  intro z hz
  have hsM := FinSeq_mono hX s hs
  have h1 : z ∈ app E (ran s) ∨ z ∈ app E (ran s \ upair κ κ) := by
    by_cases h2 : κ ∈ t
    · left
      rwa [hsr, show t ∪ upair κ κ = t from SetModel.ext fun w => by
        rw [mem_union, mem_upair, or_self]; exact ⟨fun h => h.elim id fun h => h ▸ h2, .inl⟩]
    · right
      rwa [hsr, show (t ∪ upair κ κ) \ upair κ κ = t from SetModel.ext fun w => by
        rw [mem_sdiff, mem_union, mem_upair, or_self]
        exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, fun h3 => h2 (h3 ▸ h)⟩⟩]
  obtain ⟨m, hm, h2⟩ := (hN _ (hranf hsM)).2 z h1
  have h3 := hcl _ (snoc_mem_FinSeq hs (hωX m hm))
  rwa [(hF _ (snoc_mem_FinSeq hsM (hω m hm))).2.2.2 s m hsM hne hm rfl, h2] at h3

end Closure

/-- The set `X` is an elementary submodel of the set `M`. -/
def ElemSub {V : Type u} [L.Structure V] (X M : V) : Prop := X ⊆ M ∧
  ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (c : Fin k → V), (∀ i, c i ∈ X) → (RIn X φ c ↔ RIn M φ c)

section Trace

variable {U : Type u} [L.Structure U] [IsZFC U] {Y : L.ElementarySubstructure U} {y : U}

/-- **Traces.** The trace on `M` of an elementary submodel of the universe with `M` as an element is
an elementary submodel of `M`. -/
theorem Sub.elemSub (hy : ∀ x, x ∈ y ↔ x ∈ Y) (M : Y) : ElemSub (y ∩ (M : U)) (M : U) := by
  refine ⟨fun z hz => (mem_inter.1 hz).2, fun {k} φ c hc => ?_⟩
  have hc' : ∀ i, ∃ d : setSub M, ((d : Y) : U) = c i := fun i => by
    obtain ⟨h1, h2⟩ := mem_inter.1 (hc i)
    exact ⟨⟨⟨c i, (hy _).1 h1⟩, Sub.coe_mem.1 h2⟩, rfl⟩
  choose d hd using hc'
  have h1 : RIn (M : U) φ (fun i => ((d i : Y) : U)) ↔ RIn M φ fun i => (d i : Y) := by
    have h2 := ((UP.rIn φ (f := fun _ c => c (Fin.last k)) (v := fun i _ c => c i.castSucc)
      (.var _) fun i => .var _)).map_iff (Sub.inc Y) (Fin.snoc (fun i => (d i : Y)) M : Fin (k + 1) → Y)
    simpa using h2
  have hm : ∀ x : setSub M, ((x : Y) : U) ∈ y ∩ (M : U) := fun x =>
    mem_inter.2 ⟨(hy _).2 (x : Y).property, Sub.coe_mem.2 x.property⟩
  let f : setSub M ≃ setSub (y ∩ (M : U)) := Equiv.ofBijective (fun x => ⟨_, hm x⟩)
    ⟨fun x z h => Subtype.ext (Subtype.ext (congrArg (fun w : setSub (y ∩ (M : U)) => (w : U)) h)),
      fun z => by
      obtain ⟨h1, h2⟩ := mem_inter.1 z.property
      exact ⟨⟨⟨z, (hy _).1 h1⟩, Sub.coe_mem.1 h2⟩, rfl⟩⟩
  let e : setSub M ≃[L] setSub (y ∩ (M : U)) := equivOfMem f fun x z => by
    rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
    exact Sub.coe_mem
  have h2 := rIn_iff φ d
  have h3 := rIn_iff φ fun i => e (d i)
  have h4 := StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := d)
  obtain rfl : (fun i => ((d i : Y) : U)) = c := funext hd
  rw [h1, h2]
  refine h3.trans (Iff.trans ?_ h4)
  exact iff_of_eq (congrArg (fun v => φ.Realize v _) (funext fun i => i.elim))

end Trace

section Stat

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {n : ℕ} {κ M σ a : V}
  {φ : L.BoundedFormula Empty 2}

/-- The set of the countable `x ⊆ M` with `κ ∈ x` for which `σ''x` is not generically correct. -/
noncomputable def incH {V : Type u} [L.Structure V] [IsZF V] (φ : L.BoundedFormula Empty 2)
    (a κ M σ : V) : V :=
  sep (power M) fun x => x ≼ᶜ omega ∧ κ ∈ x ∧ ¬ Correct φ a κ (repl x (app σ))

@[defnu] theorem UT.incH (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃)
    (h₄ : UT f₄) : UT fun A c => incH φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold DerivedModel.incH; prove_up

omit [Countable V] in
theorem dp_incH : DP fun c : Fin 1 → V => κ ∈ c 0 ∧ ¬ Correct φ a κ (repl (c 0) (app σ)) :=
  ((show UP fun (A : ZModel.{u}) (c : Fin 4 → A) => c 1 ∈ c 0 ∧
    ¬ Correct φ (c 2) (c 1) (repl (c 0) (app (c 3))) by prove_up).dp ⟨V⟩).subst
      (t := fun i c => (![c 0, κ, a, σ] : Fin 4 → V) i) fun i => by
        fin_cases i
        exacts [.var 0, .const κ, .const a, .const σ]

omit [Countable V] in
theorem mem_incH {x : V} : x ∈ incH φ a κ M σ ↔
    x ⊆ M ∧ x ≼ᶜ omega ∧ κ ∈ x ∧ ¬ Correct φ a κ (repl x (app σ)) := by
  have hP' : DP fun c : Fin 1 → V => c 0 ≼ᶜ omega ∧ κ ∈ c 0 ∧ ¬ Correct φ a κ (repl (c 0) (app σ)) := by
    have hP'' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f →
        DP fun c => κ ∈ f c ∧ ¬ Correct φ a κ (repl (f c) (app σ)) := fun hf =>
      DP.comp₁ (P := fun x => κ ∈ x ∧ ¬ Correct φ a κ (repl x (app σ))) dp_incH hf
    exact .and (by prove_def) (hP'' (.var 0))
  rw [incH, mem_sep hP', mem_power]

omit [Countable V] in
/-- If the set of the hulls that are not generically correct is not stationary, then there are club many
countable `X ⊆ M` for which `σ''X` is generically correct. -/
theorem exists_clubCorrect_of_not_isStat (h : HullEmb n κ M σ)
    (hn : ¬ (IsStat (incH φ a κ M σ) ∧ sUnion (incH φ a κ M σ) = M)) :
    ∃ F, ClubCorrect φ a κ M σ F := by
  obtain ⟨E, hE, h1⟩ := exists_avoid_countable
    (fun x => κ ∈ x ∧ ¬ Correct φ a κ (repl x (app σ))) dp_incH hn
  obtain ⟨F, hF, h2⟩ := exists_fn_finSeq (fun k hk => (h.app_nat hk).1) h.mem hE
  exact ⟨F, hF, fun X hX hXω hκX _ hcl => by_contra fun h3 =>
    h1 X hX hXω ⟨hκX, h3⟩ (h2 X hX hκX hcl)⟩

/-- **Clubs of generically correct hulls.** Suppose that, in every elementary extension, the image under
`σ` of the trace on `M` of a countable elementary submodel is generically correct if the submodel
contains `κ`, `M`, `σ` and the parameter `q`. Then there are club many countable `X ⊆ M` for which
`σ''X` is generically correct. -/
theorem exists_clubCorrect_of_hull (h : HullEmb n κ M σ) (q : V)
    (H : ∀ (W : Type u) [L.Structure W] [Countable W] [IsZFC W] (e : V ↪ₑ[L] W)
      (Y : L.ElementarySubstructure W) (y : W), (∀ z, z ∈ y ↔ z ∈ Y) → y ≼ᶜ omega → e κ ∈ Y → e M ∈ Y →
        e σ ∈ Y → e q ∈ Y → Correct φ (e a) (e κ) (repl (y ∩ e M) (app (e σ)))) :
    ∃ F, ClubCorrect φ a κ M σ F := by
  refine exists_clubCorrect_of_not_isStat h ?_
  rintro ⟨hst, hU⟩
  obtain ⟨W, _, _, _, e, Y, y, hy, hyω, hyS, ht⟩ := exists_elementary_of_isStat hst
    (fun x hx => (mem_incH.1 hx).2.1) (opair κ (opair M (opair σ q)))
  have hop : ∀ x z : V, e (opair x z) = opair (e x) (e z) := fun x z =>
    (UP.map_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) e ![opair x z, x, z]).2 rfl
  simp only [hop] at ht
  obtain ⟨hκY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hMY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hσY, hqY⟩ := Sub.of_opair_mem ht
  have hE : e (incH φ a κ M σ) = incH φ (e a) (e κ) (e M) (e σ) :=
    (UP.map_iff (P := fun _ c => c 0 = incH φ (c 1) (c 2) (c 3) (c 4)) (by prove_up) e
      ![incH φ a κ M σ, a, κ, M, σ]).2 rfl
  rw [hU, hE] at hyS
  exact (mem_incH.1 hyS).2.2.2 (H W e Y y hy hyω hκY hMY hσY hqY)

end Stat

end DerivedModel
