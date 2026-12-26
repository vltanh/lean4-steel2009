module

public import DerivedModel.Section2.MartinSolovaySmall

/-!
# Martin-Solovay trees for countable sets of measures

Let `κ` be a limit ordinal, and let `T` be a tree on `ω × Q` with `Q ⊆ V_κ`. The measures are the
elements of `cms κ (V_κ)`, the `κ`-complete ultrafilters on `V_κ`, and `χ` is an uncountable regular
cardinal above the size of `V_κ`. A measure `u` comes with its dimension `n`, as the pair `(n, u)`.
The pair `(n', u')` projects to `(n, u)` if `n ≤ n'` and `u` is the image of `u'` under `v ↦ v ↾ n`.

* `lkS κ T`: the set of the triples `(s, (c, c'))` such that `c = (n, u)`, `c' = (n', u')`, `s` has
  length `n'`, `T_s` has measure one for `u'`, and `c'` projects to `c`.
* `rjS κ χ`: the set of the pairs `((c, c'), (α, β))` such that `β` is below the image of `α` under
  the map from the ultrapower by `u` to the ultrapower by `u'` that is given by `v ↦ v ↾ n`.
* `msT m L R θ`: for an enumeration `m` of pairs `(n, u)`, the tree of the attempts to build a real
  `x` and ordinals `α_e` such that `α_e` is below the image of `α_i` for all `i < e` such that
  `T_{x ↾ n'}` has measure one for `m(e) = (n', u')` and `m(e)` projects to `m(i)`.

Results:

* `exists_enum_dim`: a countable set of pairs `(n, u)` in which each `n` occurs has a one to one
  enumeration `m` such that the dimension of `m(e)` is at most `e`.
* `not_desc_of_cc`: there is no descending sequence of ordinals along a subsequence of a countably
  complete tower.
* `exists_msFun`: let `ℙ ∈ V_κ`, and let `x` be a real of a `ℙ`-generic extension that is not in the
  projection of `T`. The rank function of the tree `T_x` agrees, on sets of measure one, with
  functions of the ground model (`MS.exists_agree_of_interCl`), and these functions represent
  ordinals that descend along the projections between all the measures that concentrate on `T_x`.
* `mem_proj_msT`: these ordinals give a branch of `msT` over `x`, if `m` is one to one.
* `exists_desc_of_msT`: a branch of `msT` over `x` gives a descending sequence of ordinals along a
  subsequence of each tower of measures that concentrates on the tree `T_x`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

namespace StrongMS

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The triples `(s, (c, c'))` such that the section of the tree `T` over `s` has measure one for
`c'`, and `c'` projects to `c`. -/
noncomputable def lkS (κ T : V) : V :=
  sep (prod (FinSeq omega) (prod (prod omega (cms κ (Vs κ))) (prod omega (cms κ (Vs κ))))) fun p =>
    dom (pfst p) = pfst (psnd (psnd p)) ∧
      sep (Vs κ) (fun v => opair (pfst p) v ∈ T) ∈ psnd (psnd (psnd p)) ∧
        pfst (pfst (psnd p)) ⊆ pfst (psnd (psnd p)) ∧ ∀ X, X ∈ psnd (pfst (psnd p)) →
          sep (Vs κ) (fun v => rst v (pfst (pfst (psnd p))) ∈ X) ∈ psnd (psnd (psnd p))

/-- The pairs of ordinals that descend along the projection of one measure to another. -/
noncomputable def rjS (κ χ : V) : V :=
  sep (prod (prod (prod omega (cms κ (Vs κ))) (prod omega (cms κ (Vs κ))))
    (prod (jS (Vs κ) χ (cms κ (Vs κ))) (jS (Vs κ) χ (cms κ (Vs κ))))) fun p =>
      psnd (psnd p) ∈ jj (Vs κ) χ (psnd (pfst (pfst p))) (psnd (psnd (pfst p))) (pfst (pfst (pfst p)))
        (pfst (psnd p))

variable {κ χ T s u u' α β k k' : V}

theorem mem_lkS (hs : IsFunc s k' omega) (hk' : k' ∈ (omega : V)) :
    opair s (opair (opair k u) (opair k' u')) ∈ lkS κ T ↔
      (k ∈ (omega : V) ∧ u ∈ cms κ (Vs κ) ∧ u' ∈ cms κ (Vs κ)) ∧
        sep (Vs κ) (fun v => opair s v ∈ T) ∈ u' ∧
          k ⊆ k' ∧ ∀ X, X ∈ u → sep (Vs κ) (fun v => rst v k ∈ X) ∈ u' := by
  have h1 : s ∈ FinSeq (omega : V) := mem_FinSeq.2 ⟨_, hk', hs⟩
  rw [lkS, mem_sep]
  simp only [opair_mem_prod, pfst_opair, psnd_opair, hs.dom_eq, h1, hk', true_and, and_assoc]

theorem mem_rjS : opair (opair (opair k u) (opair k' u')) (opair α β) ∈ rjS κ χ ↔
    ((k ∈ (omega : V) ∧ u ∈ cms κ (Vs κ)) ∧ k' ∈ (omega : V) ∧ u' ∈ cms κ (Vs κ)) ∧
      (α ∈ jS (Vs κ) χ (cms κ (Vs κ)) ∧ β ∈ jS (Vs κ) χ (cms κ (Vs κ))) ∧
        β ∈ jj (Vs κ) χ u u' k α := by
  rw [rjS, mem_sep]
  simp only [opair_mem_prod, pfst_opair, psnd_opair, and_assoc]

/-- The condition of the tree `msT`. -/
def msC (m L R k s t : V) : Prop := ∀ i e, i ∈ succ k → e ∈ succ k → i ∈ e →
  opair (rst s (pfst (app m e))) (opair (app m i) (app m e)) ∈ L →
    opair (opair (app m i) (app m e)) (opair (app t i) (app t e)) ∈ R

@[defn] protected theorem DP.msC {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => msC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold msC; prove_def

/-- The pairs `((n', β), (n, α))` such that `n < n'` and `β` is below the image of `α` under the map
from the ultrapower by `ν(n)` to the ultrapower by `ν(n')`. -/
noncomputable def twR (κ χ ν : V) : V :=
  sep (prod (prod omega (jS (Vs κ) χ (cms κ (Vs κ)))) (prod omega (jS (Vs κ) χ (cms κ (Vs κ)))))
    fun p => pfst (psnd p) ∈ pfst (pfst p) ∧
      opair (opair (opair (pfst (psnd p)) (app ν (pfst (psnd p))))
        (opair (pfst (pfst p)) (app ν (pfst (pfst p))))) (opair (psnd (psnd p)) (psnd (pfst p))) ∈ rjS κ χ

theorem mem_twR {ν : V} : opair (opair k' β) (opair k α) ∈ twR κ χ ν ↔ k ∈ k' ∧
    opair (opair (opair k (app ν k)) (opair k' (app ν k'))) (opair α β) ∈ rjS κ χ := by
  rw [twR, mem_sep]
  simp only [opair_mem_prod, pfst_opair, psnd_opair]
  refine and_iff_right_of_imp fun h => ?_
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := mem_rjS.1 h.2
  exact ⟨⟨h2.1, h3.2⟩, h1.1, h3.1⟩

/-- The Martin-Solovay tree of a sequence `m` of pairs of a natural number and a measure. -/
noncomputable def msT (m L R θ : V) : V := iniTree θ (msC m L R)

theorem isTreeOn_msT (m L R θ : V) : IsTreeOn (msT m L R θ) θ := isTreeOn_iniTree (by prove_def)

end Defs

/-! ### Enumerations -/

/-- A function `a : ω → ω` that increases in each step is strictly increasing. -/
theorem incr_of_step {V : Type u} [L.Structure V] [IsZF V] {a : V}
    (h : ∀ k, k ∈ (omega : V) → app a k ∈ (omega : V) ∧ app a k ∈ app a (succ k)) :
    (∀ k k', k' ∈ (omega : V) → k ∈ k' → app a k ∈ app a k') ∧
      ∀ k, k ∈ (omega : V) → k ⊆ app a k := by
  constructor
  · intro k k' hk' hkk'
    refine omega_induction (P := fun k' => k ∈ k' → app a k ∈ app a k') (by prove_def)
      (fun h => (notMem_empty _ h).elim) (fun j hj ih h1 => ?_) hk' hkk'
    have h2 := h j hj
    rcases mem_succ.1 h1 with h3 | rfl
    · exact (isOrd_of_mem_omega (h _ (succ_mem_omega hj)).1).trans (ih h3) h2.2
    · exact h2.2
  · intro k hk
    refine omega_induction (P := fun k => k ⊆ app a k) (by prove_def)
      (fun z hz => (notMem_empty z hz).elim) (fun j hj ih z hz => ?_) hk
    have h2 := h j hj
    have hO := isOrd_of_mem_omega (h _ (succ_mem_omega hj)).1
    rcases mem_succ.1 hz with h3 | rfl
    · exact hO.trans (ih z h3) h2.2
    · exact (isOrd_of_mem_omega hj).mem_of_subset_of_mem hO ih h2.2

/-- **The enumeration.** Let `C` be a countable set of pairs with first components in `ω`, in which
each natural number occurs. There is a one to one enumeration `m` of `C` such that the first
component of `m(e)` is at most `e`. -/
theorem exists_enum_dim {V : Type u} [L.Structure V] [IsZFC V] {C : V} (hC : C ≼ᶜ omega)
    (h1 : ∀ c, c ∈ C → pfst c ∈ (omega : V)) (h2 : ∀ n, n ∈ (omega : V) → ∃ c, c ∈ C ∧ pfst c = n) :
    ∃ m, IsFunc m omega C ∧ (∀ c, c ∈ C → ∃ e, e ∈ (omega : V) ∧ app m e = c) ∧
      (∀ i e, e ∈ (omega : V) → i ∈ e → app m i ≠ app m e) ∧
        ∀ e, e ∈ (omega : V) → pfst (app m e) ⊆ e := by
  obtain ⟨g, hg, hg'⟩ := hC
  -- the first element that is not in `A` and whose first component is at most `e`
  obtain ⟨q, -, hq⟩ := exists_fn (R := fun p y => (∃ c, c ∈ C ∧ c ∉ pfst p ∧ pfst c ⊆ psnd p) →
    (y ∈ C ∧ y ∉ pfst p ∧ pfst y ⊆ psnd p) ∧
      ∀ c, c ∈ C → c ∉ pfst p → pfst c ⊆ psnd p → app g y ⊆ app g c) (prod (power C) omega)
    fun p _ => by
      by_cases h : ∃ c, c ∈ C ∧ c ∉ pfst p ∧ pfst c ⊆ psnd p
      swap
      · exact ⟨∅, fun h' => (h h').elim⟩
      obtain ⟨c, hc⟩ := h
      obtain ⟨-, ⟨y, hy, h3⟩, h4⟩ := lst_spec (P := fun i => ∃ y, (y ∈ C ∧ y ∉ pfst p ∧
        pfst y ⊆ psnd p) ∧ app g y = i) (isOrd_of_mem_omega (hg.app_mem hc.1)) ⟨c, hc, rfl⟩
      refine ⟨y, fun _ => ⟨hy, fun c' h5 h6 h7 => ?_⟩⟩
      refine ((isOrd_of_mem_omega (hg.app_mem h5)).mem_or_subset
        (isOrd_of_mem_omega (hg.app_mem hy.1))).resolve_left fun h8 => ?_
      rw [h3] at h8
      exact h4 _ h8 ⟨c', ⟨h5, h6, h7⟩, rfl⟩
  obtain ⟨f, -, hf0, hf1⟩ := exists_rec_omega (∅ : V)
    (T := fun e A => A ∪ upair (app q (opair A e)) (app q (opair A e))) (by prove_def)
  let m : V := lam omega fun e => app q (opair (app f e) e)
  have hm : ∀ e, e ∈ (omega : V) → app m e = app q (opair (app f e) e) := fun e he => app_lam he
  -- `f(e)` is the set of the values of `m` below `e`
  have hf : ∀ e, e ∈ (omega : V) → ∀ c, c ∈ app f e ↔ ∃ i, i ∈ e ∧ c = app m i := fun e he => by
    refine omega_induction (P := fun e => ∀ c, c ∈ app f e ↔ ∃ i, i ∈ e ∧ c = app m i) (by prove_def)
      (fun c => ?_) (fun e he ih c => ?_) he
    · rw [hf0]
      exact iff_of_false (notMem_empty c) fun ⟨i, hi, _⟩ => notMem_empty i hi
    · rw [hf1 e he, mem_union, ih c, mem_upair, or_self, ← hm e he]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, mem_succ.2 (.inl hi), h⟩
        · exact ⟨e, mem_succ.2 (.inr rfl), h⟩
      · rintro ⟨i, hi, h⟩
        rcases mem_succ.1 hi with h3 | rfl
        · exact .inl ⟨i, h3, h⟩
        · exact .inr h
  -- the choice of `m(e)` is possible, since each `m(i)`, `i < e`, has a first component below `e`
  have key₀ : ∀ e, e ∈ (omega : V) → (∀ i, i ∈ e → app m i ∈ C ∧ pfst (app m i) ⊆ i) →
      (app m e ∈ C ∧ app m e ∉ app f e ∧ pfst (app m e) ⊆ e) ∧
        ∀ c, c ∈ C → c ∉ app f e → pfst c ⊆ e → app g (app m e) ⊆ app g c := fun e he h => by
    have hfC : app f e ∈ power C := mem_power.2 fun c hc => by
      obtain ⟨i, hi, rfl⟩ := (hf e he c).1 hc
      exact (h i hi).1
    have h3 := hq _ (opair_mem_prod.2 ⟨hfC, he⟩)
    rw [pfst_opair, psnd_opair, ← hm e he] at h3
    obtain ⟨c, hc, hce⟩ := h2 e he
    refine h3 ⟨c, hc, fun h4 => ?_, hce ▸ Subset.refl _⟩
    obtain ⟨i, hi, rfl⟩ := (hf e he c).1 h4
    have h5 := (h i hi).2 i
    rw [hce] at h5
    exact mem_irrefl i (h5 hi)
  have key₁ : ∀ e, e ∈ (omega : V) → ∀ i, i ∈ e → app m i ∈ C ∧ pfst (app m i) ⊆ i := fun e he => by
    refine omega_induction (P := fun e => ∀ i, i ∈ e → app m i ∈ C ∧ pfst (app m i) ⊆ i) (by prove_def)
      (fun i hi => (notMem_empty i hi).elim) (fun e he ih i hi => ?_) he
    rcases mem_succ.1 hi with h3 | rfl
    · exact ih i h3
    · exact ⟨(key₀ _ he ih).1.1, (key₀ _ he ih).1.2.2⟩
  have key := fun e he => key₀ e he (key₁ e he)
  refine ⟨m, (isFn_lam _).isFunc fun e he => (key e he).1.1, fun c hc => ?_, fun i e he hi h => ?_,
    fun e he => (key e he).1.2.2⟩
  · -- each element is chosen
    have h3 : ∀ k, k ∈ (omega : V) → ∃ e, e ∈ (omega : V) ∧ ∀ c, c ∈ C → app g c ∈ k → c ∈ app f e :=
      fun k hk => by
        refine omega_induction (P := fun k => ∃ e, e ∈ (omega : V) ∧ ∀ c, c ∈ C → app g c ∈ k →
          c ∈ app f e) (by prove_def) ⟨∅, empty_mem_omega, fun c _ h => (notMem_empty _ h).elim⟩
            (fun k hk ⟨e, he, ih⟩ => ?_) hk
        by_cases h4 : ∃ c, c ∈ C ∧ app g c = k
        swap
        · exact ⟨e, he, fun c hc h5 => (mem_succ.1 h5).elim (ih c hc) fun h6 => (h4 ⟨c, hc, h6⟩).elim⟩
        obtain ⟨c₀, hc₀, rfl⟩ := h4
        obtain ⟨e', he', h5, h6⟩ : ∃ e', e' ∈ (omega : V) ∧ e ⊆ e' ∧ pfst c₀ ⊆ e' := by
          rcases (isOrd_of_mem_omega he).mem_or_subset (isOrd_of_mem_omega (h1 _ hc₀)) with h7 | h7
          · exact ⟨_, h1 _ hc₀, (isOrd_of_mem_omega (h1 _ hc₀)).1 _ h7, Subset.refl _⟩
          · exact ⟨e, he, Subset.refl _, h7⟩
        have h8 : ∀ c, c ∈ app f e → c ∈ app f e' := fun c hc => by
          obtain ⟨i, hi, rfl⟩ := (hf e he c).1 hc
          exact (hf e' he' _).2 ⟨i, h5 i hi, rfl⟩
        have h9 : ∀ {c}, c ∈ app f e' → c ∈ app f (succ e') := fun {c} hc => by
          rw [hf1 e' he']; exact mem_union.2 (.inl hc)
        refine ⟨succ e', succ_mem_omega he', fun c hc h10 => ?_⟩
        rcases mem_succ.1 h10 with h11 | h11
        · exact h9 (h8 c (ih c hc h11))
        obtain rfl := hg' _ _ hc hc₀ h11
        by_cases h12 : c ∈ app f e'
        · exact h9 h12
        obtain ⟨⟨h13, h14, -⟩, h15⟩ := key e' he'
        have h16 := h15 c hc h12 h6
        have h17 := isOrd_of_mem_omega (hg.app_mem h13)
        rcases (h17.subset_iff (isOrd_of_mem_omega (hg.app_mem hc))).1 h16 with h18 | h18
        · exact (h14 (h8 _ (ih _ h13 h18))).elim
        · exact (hf _ (succ_mem_omega he') c).2 ⟨e', mem_succ.2 (.inr rfl), (hg' _ _ h13 hc h18).symm⟩
    obtain ⟨e, he, h4⟩ := h3 _ (succ_mem_omega (hg.app_mem hc))
    obtain ⟨i, hi, h5⟩ := (hf e he c).1 (h4 c hc (mem_succ.2 (.inr rfl)))
    exact ⟨i, mem_omega_subset he i hi, h5.symm⟩
  · exact (key e he).1.2.1 ((hf e he _).2 ⟨i, hi, h.symm⟩)

/-! ### Threads in outer models -/

/-- The existence of a function on `ω` with initial segments in a given set is absolute. -/
theorem exists_thread {A U : Type u} [L.Structure A] [L.Structure U] [IsZFC A] [IsZF U]
    (e : EndEmb A U) {Y c : A} {y : U} (hy : IsFunc y omega (e Y))
    (h : ∀ k, k ∈ (omega : U) → rst y (succ k) ∈ e c) :
    ∃ y', IsFunc y' omega Y ∧ ∀ k, k ∈ (omega : A) → rst y' (succ k) ∈ c := by
  let x : A := lam omega fun _ => ∅
  have hx : IsFunc x omega omega :=
    (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact empty_mem_omega
  have h1 : e x ∈ proj (e (iniTree Y fun _ _ t => t ∈ c)) (e Y) := by
    refine (e.mem_proj_iniTree_iff (by prove_def)).2 ⟨e.isReal_iff.2 hx, y, hy, ?_⟩
    intro k s t hk _ _ _ ht
    rw [← e.mem_iff, ht, e.map_succ]
    exact h _ (e.mem_omega_iff.2 hk)
  rw [e.mem_proj_iff (isTreeOn_iniTree (by prove_def))] at h1
  exact ((mem_proj_iniTree_iff (by prove_def)).1 h1).2

/-! ### Descending sequences along a tower -/

section Tower

variable {A : Type u} [L.Structure A] [IsZFC A] {κ χ ν : A}

theorem isUlp_of_mem (hκ : IsLim κ) (hω : omega ∈ κ) (hχ : IsOrd χ) {u : A}
    (hu : u ∈ cms κ (Vs κ)) : IsUlp (Vs κ) χ u := (mem_cms.1 hu).isUlp hκ hω hχ

theorem rst_mem_Vs (hκ : IsLim κ) (k : A) : ∀ v, v ∈ Vs κ → rst v k ∈ Vs κ :=
  fun _ hv => isTrans_mem_Vs hκ rst_subset hv

/-- **Countably complete towers.** There is no descending sequence of ordinals along a subsequence
of a countably complete tower of measures. -/
theorem not_desc_of_cc (hκ : IsLim κ) (hω : omega ∈ κ) (hχ : IsOrd χ)
    (hν : ∀ n, n ∈ (omega : A) → app ν n ∈ cms κ (Vs κ))
    (hc : ∀ n n', n' ∈ (omega : A) → n ∈ n' → ∀ X, X ∈ app ν n →
      sep (Vs κ) (fun v => rst v n ∈ X) ∈ app ν n')
    (hcc : CC ν) : ¬ Desc (twR κ χ ν) := by
  rintro ⟨f, -, hf⟩
  have hU := fun n hn => isUlp_of_mem hκ hω hχ (hν n hn)
  have hr := fun k => rst_mem_Vs hκ k
  let a : A := lam omega fun k => pfst (app f k)
  let b : A := lam omega fun k => psnd (app f k)
  have ha : ∀ k, k ∈ (omega : A) → app a k = pfst (app f k) := fun k hk => app_lam hk
  have hb : ∀ k, k ∈ (omega : A) → app b k = psnd (app f k) := fun k hk => app_lam hk
  have hf' : ∀ k, k ∈ (omega : A) → app a k ∈ app a (succ k) ∧
      opair (opair (opair (app a k) (app ν (app a k))) (opair (app a (succ k)) (app ν (app a (succ k)))))
        (opair (app b k) (app b (succ k))) ∈ rjS κ χ := fun k hk => by
    have hk1 := succ_mem_omega hk
    have h1 := hf k hk
    obtain ⟨h2, h3⟩ := opair_mem_prod.1 ((mem_sep).1 h1).1
    obtain ⟨x, y, -, -, h4⟩ := mem_prod.1 h2
    obtain ⟨x', y', -, -, h5⟩ := mem_prod.1 h3
    rw [ha k hk, hb k hk, ha _ hk1, hb _ hk1]
    rw [h4, h5] at h1 ⊢
    simp only [pfst_opair, psnd_opair]
    exact mem_twR.1 h1
  have haω : ∀ k, k ∈ (omega : A) → app a k ∈ (omega : A) := fun k hk =>
    (mem_rjS.1 (hf' k hk).2).1.1.1
  obtain ⟨hmono, hge⟩ := incr_of_step fun k hk => ⟨haω k hk, (hf' k hk).1⟩
  -- the functions that represent the ordinals
  obtain ⟨φ, -, hφ⟩ := exists_fn (R := fun k g => g ∈ funcs (Vs κ) χ ∧
    ur (Vs κ) χ (app ν (app a k)) g = app b k) omega fun k hk => by
      have hk1 := succ_mem_omega hk
      obtain ⟨g, g', h1, h2, -⟩ := ((hU _ (haω k hk)).mem_jj (hU _ (haω _ hk1)) (hr _)
        (hc _ _ (haω _ hk1) (hf' k hk).1)).1 (mem_rjS.1 (hf' k hk).2).2.2
      exact ⟨g, h1.1, h2.1⟩
  have h1 : ∀ k, k ∈ (omega : A) → sep (Vs κ) (fun v => app (app φ (succ k)) v ∈
      app (app φ k) (rst v (app a k))) ∈ app ν (app a (succ k)) := fun k hk => by
    have hk1 := succ_mem_omega hk
    refine ((hU _ (haω k hk)).ur_mem_jj_iff (hU _ (haω _ hk1)) (hr _)
      (hc _ _ (haω _ hk1) (hf' k hk).1) (hφ k hk).1 (hφ _ hk1).1).1 ?_
    rw [(hφ k hk).2, (hφ _ hk1).2]
    exact (mem_rjS.1 (hf' k hk).2).2.2
  let B : A := lam omega fun n => sep (Vs κ) fun v => ∀ k, k ∈ (omega : A) → n = app a (succ k) →
    app (app φ (succ k)) v ∈ app (app φ k) (rst v (app a k))
  have hB : ∀ n, n ∈ (omega : A) → app B n = sep (Vs κ) fun v => ∀ k, k ∈ (omega : A) →
      n = app a (succ k) → app (app φ (succ k)) v ∈ app (app φ k) (rst v (app a k)) :=
    fun n hn => app_lam hn
  obtain ⟨t, -, m, hm, ht⟩ := hcc B fun n hn => by
    have hU' := (hU n hn).ult
    rw [hB n hn]
    by_cases h : ∃ k, k ∈ (omega : A) ∧ n = app a (succ k)
    · obtain ⟨k, hk, rfl⟩ := h
      refine hU'.sep_of (h1 k hk) (by prove_def) fun v hv j hj h2 => ?_
      have hk1 := succ_mem_omega hk
      have hj1 := succ_mem_omega hj
      have h3 : succ k = succ j := by
        rcases (isOrd_of_mem_omega hk1).trichotomy (isOrd_of_mem_omega hj1) with h3 | h3 | h3
        · have h4 := hmono _ _ hj1 h3
          rw [← h2] at h4; exact (mem_irrefl _ h4).elim
        · exact h3
        · have h4 := hmono _ _ hk1 h3
          rw [← h2] at h4; exact (mem_irrefl _ h4).elim
      obtain rfl := succ_inj h3
      exact ((mem_sep).1 hv).2
    · exact hU'.sep_of hU'.top_mem (by prove_def) fun v hv j hj h2 => (h ⟨j, hj, h2⟩).elim
  refine not_descending_from (F := fun k => app (app φ k) (rst t (app a k))) (by prove_def) hm
    fun k hk hmk => ?_
  have hk1 := succ_mem_omega hk
  have h2 := ht _ (haω _ hk1) fun z hz => hge _ hk1 z (mem_succ.2 (.inl (hmk z hz)))
  rw [hB _ (haω _ hk1)] at h2
  have h3 := ((mem_sep).1 h2).2 k hk rfl
  rwa [rst_rst ((isOrd_of_mem_omega (haω _ hk1)).1 _ (hf' k hk).1)] at h3

end Tower

/-! ### The ordinals of the measures over a real outside the projection -/

theorem not_thr_of_notMem_proj {V : Type u} [L.Structure V] [IsZF V] {T Q Y x : V}
    (hT : IsTreeOn T Q) (hx : IsFunc x omega omega) (hxT : x ∉ proj T Q) :
    ¬ Thr (lam omega fun n => sep Y fun v => opair (rst x n) v ∈ T) := by
  rintro ⟨t, ht, m, hm, h⟩
  have h1 : ∀ n, n ∈ (omega : V) → ∃ n', n' ∈ (omega : V) ∧ n ⊆ n' ∧ IsFunc (rst t n') n' Q ∧
      opair (rst x n') (rst t n') ∈ T := fun n hn => by
    obtain ⟨n', h2, hmn, hnn⟩ : ∃ n', n' ∈ (omega : V) ∧ m ⊆ n' ∧ n ⊆ n' := by
      rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn) with h3 | h3
      · exact ⟨n, hn, (isOrd_of_mem_omega hn).1 _ h3, Subset.refl _⟩
      · exact ⟨m, hm, Subset.refl _, h3⟩
    have h3 := h _ h2 hmn
    rw [app_lam h2] at h3
    have h4 := ((mem_sep).1 h3).2
    refine ⟨_, h2, hnn, ?_, h4⟩
    obtain ⟨k, -, h5, h6⟩ := hT.exists_of_mem h4
    rwa [← h5.dom_eq, (hx.rst (mem_omega_subset h2)).dom_eq] at h6
  refine hxT (mem_proj.2 ⟨hx, t, ht.isFunc fun n hn => ?_, fun n hn => ?_⟩)
  · obtain ⟨n', hn', h2, h3, -⟩ := h1 _ (succ_mem_omega hn)
    have h4 := h2 n (mem_succ.2 (.inr rfl))
    have h5 := h3.app_mem h4
    rwa [ht.app_rst (mem_omega_subset hn') h4] at h5
  · obtain ⟨n', hn', h2, -, h3⟩ := h1 n hn
    have h4 := hT.2 _ _ n h3 hn
    rwa [rst_rst h2, rst_rst h2] at h4

/-- A measure that projects to a different measure has the larger dimension. -/
theorem dim_mem_of_ne {A : Type u} [L.Structure A] [IsZFC A] {κ T Q s n n' u u' : A} (hκ : IsLim κ)
    (hω : omega ∈ κ) (hT : IsTreeOn T Q) (hs : IsFunc s n' omega) (hn' : n' ∈ (omega : A))
    (h : opair s (opair (opair n u) (opair n' u')) ∈ lkS κ T) (hne : opair n u ≠ opair n' u') :
    n ∈ n' := by
  obtain ⟨⟨hn, hu, hu'⟩, h1, h2, h3⟩ := (mem_lkS hs hn').1 h
  refine (((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega hn')).1 h2).resolve_right ?_
  rintro rfl
  have hU := (mem_cms.1 hu).isUltOn hκ hω
  have hU' := (mem_cms.1 hu').isUltOn hκ hω
  refine hne (congrArg _ (hU.eq_of_subset hU' fun X hX => ?_))
  refine hU'.up _ _ (hU'.inter _ _ h1 (h3 X hX)) (fun v hv => ?_) (hU.sub X hX)
  obtain ⟨h4, h5⟩ := mem_inter.1 hv
  obtain ⟨k, -, h6, h7⟩ := hT.exists_of_mem ((mem_sep).1 h4).2
  obtain rfl : n = k := by rw [← hs.dom_eq, h6.dom_eq]
  have h8 := ((mem_sep).1 h5).2
  rwa [h7.rst_self] at h8

/-- **The ordinals of the measures.** Let `x` be a real of a `ℙ`-generic extension, `ℙ ∈ V_κ`, that
is not in the projection of the tree `T`. There is a function in the extension that assigns ordinals
to the pairs of a natural number and a measure, and these ordinals descend along all projections
between different measures that concentrate on `T_x`. -/
theorem exists_msFun {A : Type u} [L.Structure A] [IsZFC A] {ℙ : ForcingNotion A} (G : Generic ℙ)
    {κ χ T Q : A} (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) (hχ : SmallCard χ)
    (hκχ : SizeLt (Vs κ) χ) (hκχ' : κ ∈ χ) (hT : IsTreeOn T Q) {x : G.Ext}
    (hx : IsFunc x omega omega) (hxT : x ∉ proj (G.chkEmb T) (G.chkEmb Q)) : ∃ F : G.Ext,
      (∀ n u, n ∈ (omega : G.Ext) → u ∈ G.chkEmb (cms κ (Vs κ)) →
        app F (opair n u) ∈ G.chkEmb (jS (Vs κ) χ (cms κ (Vs κ)))) ∧
      ∀ n u n' u', n' ∈ (omega : G.Ext) → opair n u ≠ opair n' u' →
        opair (rst x n') (opair (opair n u) (opair n' u')) ∈ G.chkEmb (lkS κ T) →
          opair (opair (opair n u) (opair n' u')) (opair (app F (opair n u)) (app F (opair n' u'))) ∈
            G.chkEmb (rjS κ χ) := by
  let i := G.chkEmb
  have hPχ : SizeLt ℙ.P χ := hκχ.of_subset (isTrans_Vs hκ.1 _ hP)
  have hχ' := G.smallCard_chk hχ hPχ
  have hT' := i.isTreeOn hT
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_ranks (Y := i (Vs κ)) (not_thr_of_notMem_proj hT' hx hxT
    (Y := i (Vs κ)))
  have hB : ∀ {n v}, n ∈ (omega : G.Ext) →
      (v ∈ app (lam omega fun n => sep (i (Vs κ)) fun v => opair (rst x n) v ∈ i T) n ↔
        v ∈ i (Vs κ) ∧ opair (rst x n) v ∈ i T) := fun {n v} hn => by rw [app_lam hn, mem_sep]
  -- the ranks descend along the restrictions
  have hrV : ∀ {k v}, k ∈ (omega : G.Ext) → v ∈ i (Vs κ) → rst v k ∈ i (Vs κ) := fun hk hv => by
    obtain ⟨k, -, rfl⟩ := i.exists_omega hk
    obtain ⟨v, hv', rfl⟩ := i.mem_map.1 hv
    rw [← i.map_rst]; exact i.mem_iff.2 (rst_mem_Vs hκ k v hv')
  have hrk : ∀ n', n' ∈ (omega : G.Ext) → ∀ n v, n ∈ n' → v ∈ i (Vs κ) → IsFn v n' →
      opair (rst x n') v ∈ i T → rk (app (app r n') v) ∈ rk (app (app r n) (rst v n)) :=
    fun n' hn' => by
      refine omega_induction (P := fun n' => ∀ n v, n ∈ n' → v ∈ i (Vs κ) → IsFn v n' →
        opair (rst x n') v ∈ i T → rk (app (app r n') v) ∈ rk (app (app r n) (rst v n))) (by prove_def)
        (fun n v hn => (notMem_empty n hn).elim) (fun j hj ih n v hn hv hvf hvT => ?_) hn'
      have h1 := hT'.2 _ _ j hvT hj
      rw [rst_rst (subset_succ_self j)] at h1
      have h2 : IsFn (rst v j) j := hvf.rst (subset_succ_self j)
      have h3 := rk_mem (hr3 j hj _ _ ((hB hj).2 ⟨hrV hj hv, h1⟩) ((hB (succ_mem_omega hj)).2 ⟨hv, hvT⟩)
        (hrV hj hv) hv h2 hvf rst_subset)
      rcases mem_succ.1 hn with h4 | rfl
      · have h5 := ih n _ h4 (hrV hj hv) h2 h1
        rw [rst_rst ((isOrd_of_mem_omega hj).1 _ h4)] at h5
        exact (isOrd_rk _).trans h3 h5
      · exact h3
  have hrχ : ∀ n v, n ∈ (omega : G.Ext) → v ∈ i (Vs κ) → rk (app (app r n) v) ∈ i χ :=
    fun n v hn hv => by
      have h1 := hr2 (i χ) hχ' ((i.mem_Vs_iff hχ.isOrd).2 (Vs_mem_Vs hχ.1.1 hκχ')) (by
        obtain ⟨β, hβ, h1⟩ := hκχ
        exact ⟨i β, i.mem_iff.2 hβ, i.leC h1⟩) n hn
      have h2 := isTrans_Vs hχ'.isOrd _ h1 _ ((hr1 n hn).opair_app_mem hv)
      exact (mem_Vs hχ'.isOrd).1 ((isTrans_Vs hχ'.isOrd).snd_mem h2)
  -- the functions of the ground model
  let O : A := lam (prod (cms κ (Vs κ)) (funcs (Vs κ) χ)) fun p => ur (Vs κ) χ (pfst p) (psnd p)
  have hO : ∀ {U f}, U ∈ cms κ (Vs κ) → f ∈ funcs (Vs κ) χ → app O (opair U f) = ur (Vs κ) χ U f :=
    fun hU hf => by
      simp only [O]; rw [app_lam (opair_mem_prod.2 ⟨hU, hf⟩), pfst_opair, psnd_opair]
  have hex : ∀ c, c ∈ prod omega (i (cms κ (Vs κ))) → ∃ α, ∃ X g, X ∈ psnd c ∧
      g ∈ i (funcs (Vs κ) χ) ∧ (∀ v, v ∈ X → app g v = rk (app (app r (pfst c)) v)) ∧
        α = app (i O) (opair (psnd c) g) := fun c hc => by
    obtain ⟨n, u, hn, hu, rfl⟩ := mem_prod.1 hc
    obtain ⟨U, hU, rfl⟩ := i.mem_map.1 hu
    rw [pfst_opair, psnd_opair]
    let f : G.Ext := lam (i (Vs κ)) fun v => rk (app (app r n) v)
    have hf : ∀ v, v ∈ i (Vs κ) → app f v = rk (app (app r n) v) := fun v hv => app_lam hv
    have hU' := mem_cms.1 hU
    obtain ⟨f', X, -, hX, hf'⟩ := MS.exists_agree_of_interCl G (hU'.isUltOn hκ hω)
        (fun F hF => hU'.inter _ F hP hF) (f := f) fun v hv => by
      have h1 := hrχ n (i v) hn (i.mem_iff.2 hv)
      obtain ⟨w, -, h2⟩ := i.mem_map.1 h1
      exact ⟨w, (hf _ (i.mem_iff.2 hv)).trans h2⟩
    have hXκ := (mem_cms.1 hU).sub X hX
    let g : A := lam (Vs κ) fun v => sep (app f' v) fun _ => app f' v ∈ χ
    have hg : ∀ v, v ∈ Vs κ → app g v = sep (app f' v) fun _ => app f' v ∈ χ := fun v hv => app_lam hv
    have hg1 : ∀ {v}, v ∈ Vs κ → app f' v ∈ χ → app g v = app f' v := fun {v} hv h => by
      rw [hg v hv]; exact SetModel.ext fun z => by rw [mem_sep]; exact and_iff_left h
    refine ⟨_, i X, i g, i.mem_iff.2 hX, i.mem_iff.2 (mem_funcs.2 ((isFn_lam _).isFunc fun v hv => ?_)),
      fun v hv => ?_, rfl⟩
    · by_cases h : app f' v ∈ χ
      · rw [show app (lam (Vs κ) _) v = _ from hg1 hv h]; exact h
      · rw [show app (lam (Vs κ) _) v = ∅ from (hg v hv).trans (eq_empty_iff.2 fun z hz =>
          h ((mem_sep).1 hz).2)]
        exact empty_mem_lim hχ.1.1
    · obtain ⟨v, hv', rfl⟩ := i.mem_map.1 hv
      replace hv := hv'
      have h1 := i.mem_iff.2 (hXκ v hv)
      have h2 := hf' v hv
      rw [hf _ h1] at h2
      have h3 := hrχ n _ hn h1
      rw [h2, i.mem_iff] at h3
      rw [← i.map_app, hg1 (hXκ v hv) h3, h2]
  obtain ⟨F, -, hF⟩ := exists_fn (prod omega (i (cms κ (Vs κ)))) hex
  have hF' : ∀ n U, n ∈ (omega : G.Ext) → U ∈ cms κ (Vs κ) → ∃ X g, X ∈ U ∧ g ∈ funcs (Vs κ) χ ∧
      (∀ v, v ∈ X → i (app g v) = rk (app (app r n) (i v))) ∧
        app F (opair n (i U)) = i (ur (Vs κ) χ U g) := fun n U hn hU => by
    obtain ⟨X, g, h1, h2, h3, h4⟩ := hF _ (opair_mem_prod.2 ⟨hn, i.mem_iff.2 hU⟩)
    rw [psnd_opair] at h1 h4
    rw [pfst_opair] at h3
    obtain ⟨X, hX, rfl⟩ := i.mem_map.1 h1
    obtain ⟨g, hg, rfl⟩ := i.mem_map.1 h2
    refine ⟨X, g, hX, hg, fun v hv => by rw [i.map_app, h3 _ (i.mem_iff.2 hv)], ?_⟩
    rw [h4, ← i.map_opair, ← i.map_app, hO hU hg]
  have hUlp := fun U hU => isUlp_of_mem hκ hω hχ.isOrd (u := U) hU
  refine ⟨F, fun n u hn hu => ?_, fun n u n' u' hn' hne h => ?_⟩
  · obtain ⟨U, hU, rfl⟩ := i.mem_map.1 hu
    obtain ⟨X, g, -, hg, -, h1⟩ := hF' n U hn hU
    rw [h1]
    exact i.mem_iff.2 (mem_jS.2 ⟨U, hU, (hUlp U hU).ur_mem_jO hg⟩)
  obtain ⟨n', hn1, rfl⟩ := i.exists_omega hn'
  obtain ⟨s, hs, hs'⟩ := i.exists_fin_func (Y := omega) (t := rst x (i n')) hn1 (by
    rw [i.map_omega]; exact hx.rst (mem_omega_subset hn'))
  obtain ⟨s', w, h1, h2, h3⟩ := i.opair_mem.1 h
  obtain rfl := i.eq_iff.1 (hs'.symm.trans h2)
  obtain ⟨c, c', hc, hc', rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h1).1).2
  obtain ⟨m, U, hm, hU, rfl⟩ := mem_prod.1 hc
  obtain ⟨m', U', -, hU', rfl⟩ := mem_prod.1 hc'
  rw [i.map_opair, i.map_opair, i.map_opair, opair_inj, opair_inj, opair_inj, i.eq_iff] at h3
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h3
  have hnn : m ∈ n' := dim_mem_of_ne hκ hω hT hs hn1 h1 fun h4 => hne (by
    rw [← i.map_opair, ← i.map_opair, h4])
  obtain ⟨-, h5, h4, h6⟩ := (mem_lkS hs hn1).1 h1
  obtain ⟨X, g, hX, hg, h7, h8⟩ := hF' _ U (i.mem_omega_iff.2 hm) hU
  obtain ⟨X', g', hX', hg', h9, h10⟩ := hF' _ U' hn' hU'
  rw [h8, h10, ← i.map_opair, ← i.map_opair, ← i.map_opair, ← i.map_opair, ← i.map_opair, i.mem_iff]
  refine mem_rjS.2 ⟨⟨⟨hm, hU⟩, hn1, hU'⟩, ⟨mem_jS.2 ⟨U, hU, (hUlp U hU).ur_mem_jO hg⟩,
    mem_jS.2 ⟨U', hU', (hUlp U' hU').ur_mem_jO hg'⟩⟩, ?_⟩
  refine ((hUlp U hU).ur_mem_jj_iff (hUlp U' hU') (rst_mem_Vs hκ m) h6 hg hg').2 ?_
  have hu := (hUlp U' hU').ult
  refine hu.sep_of (hu.inter _ _ hX' (hu.inter _ _ h5 (h6 X hX))) (by prove_def) fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
  obtain ⟨hv2, hv3⟩ := mem_inter.1 hv2
  obtain ⟨hvκ, hv2⟩ := (mem_sep).1 hv2
  have hv3 := ((mem_sep).1 hv3).2
  rw [← i.mem_iff, h9 v hv1, h7 _ hv3]
  obtain ⟨k, -, h11, h12⟩ := hT.exists_of_mem hv2
  obtain rfl : n' = k := by rw [← hs.dom_eq, h11.dom_eq]
  have h13 := hrk _ hn' (i m) (i v) (i.mem_iff.2 hnn) (i.mem_iff.2 hvκ) (i.isFn_iff.2 h12.isFn) (by
    rw [hs', ← i.map_opair, i.mem_iff]; exact hv2)
  rwa [← i.map_rst] at h13

/-! ### Branches of the Martin-Solovay tree -/

section Branches

variable {B : Type u} [L.Structure B] [IsZF B] {m L' R θ : B}

/-- Ordinals that descend along the projections between different measures over `x` give a branch of
the Martin-Solovay tree over `x`, in any outer model, if the enumeration is one to one. -/
theorem mem_proj_msT {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb B U) {x F : U}
    (hx : IsFunc x omega omega) (hm : ∀ j, j ∈ (omega : B) → ∃ n u, app m j = opair n u ∧
      n ∈ (omega : B) ∧ n ⊆ j)
    (hm1 : ∀ i j, j ∈ (omega : B) → i ∈ j → app m i ≠ app m j)
    (hF : ∀ i, i ∈ (omega : U) → app F (app (e m) i) ∈ e θ)
    (h : ∀ n u n' u', n' ∈ (omega : U) → opair n u ≠ opair n' u' →
      opair (rst x n') (opair (opair n u) (opair n' u')) ∈ e L' →
        opair (opair (opair n u) (opair n' u')) (opair (app F (opair n u)) (app F (opair n' u'))) ∈
          e R) : x ∈ proj (e (msT m L' R θ)) (e θ) := by
  refine (e.mem_proj_iniTree_iff (by prove_def)).2 ⟨hx, lam omega fun i => app F (app (e m) i),
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hF i hi, ?_⟩
  intro k s t hk hs ht hs' ht' i j hi hj hij hL
  have hk1 := succ_mem_omega hk
  have hω := fun {i} hi => mem_omega_subset hk1 i hi
  have hyt : ∀ {i}, i ∈ succ k → e (app t i) = app F (app (e m) (e i)) := fun {i} hi => by
    have hi' := e.mem_omega_iff.2 (hω hi)
    rw [e.map_app, ht', IsFunc.app_rst (x := omega) (y := e θ) ((isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact hF i hi) (mem_omega_subset (e.mem_omega_iff.2 hk1)) (e.mem_iff.2 hi),
      app_lam hi']
  obtain ⟨n, u, h1, -⟩ := hm i (hω hi)
  obtain ⟨n', u', h2, hn', h3⟩ := hm j (hω hj)
  have hne := hm1 i j (hω hj) hij
  have hjk : n' ⊆ succ k := fun z hz => (isOrd_of_mem_omega hk1).trans (h3 z hz) hj
  rw [h1, h2] at hne hL ⊢
  rw [pfst_opair] at hL
  rw [← e.mem_iff] at hL ⊢
  simp only [e.map_opair, hyt hi, hyt hj]
  rw [← e.map_app, ← e.map_app, h1, h2, e.map_opair, e.map_opair]
  refine h _ _ _ _ (e.mem_omega_iff.2 hn') (fun h4 => hne ?_) ?_
  · rwa [← e.map_opair, ← e.map_opair, e.eq_iff] at h4
  · rwa [e.map_opair, e.map_opair, e.map_opair, e.map_opair, e.map_rst, hs',
      rst_rst (e.subset_iff.2 hjk)] at hL

/-- A branch of the Martin-Solovay tree over `x` gives a descending sequence along a subsequence of
each tower that concentrates on the tree over `x`. The place of the measure of dimension `n` in the
enumeration is at least `n`, so the places have an increasing subsequence. -/
theorem exists_desc_of_msT {x u : B} (hx : x ∈ proj (msT m L' R θ) θ)
    (hu : ∀ n n', n' ∈ (omega : B) → n ∈ n' →
      opair (rst x n') (opair (opair n (app u n)) (opair n' (app u n'))) ∈ L')
    (hd : ∀ j, j ∈ (omega : B) → pfst (app m j) ⊆ j)
    (hm : ∀ n, n ∈ (omega : B) → ∃ j, j ∈ (omega : B) ∧ app m j = opair n (app u n)) :
    ∃ a β, ∀ k, k ∈ (omega : B) → app a k ∈ (omega : B) ∧ app a k ∈ app a (succ k) ∧
      opair (opair (opair (app a k) (app u (app a k))) (opair (app a (succ k)) (app u (app a (succ k)))))
        (opair (app β k) (app β (succ k))) ∈ R := by
  obtain ⟨hx, α, hα, h⟩ := (mem_proj_iniTree_iff (by prove_def)).1 hx
  -- the places of the measures in the enumeration
  let N : B → B := fun n => lst fun j => j ∈ (omega : B) ∧ app m j = opair n (app u n)
  have hN : ∀ n, n ∈ (omega : B) → N n ∈ (omega : B) ∧ app m (N n) = opair n (app u n) ∧ n ⊆ N n :=
    fun n hn => by
      obtain ⟨j, hj⟩ := hm n hn
      obtain ⟨-, h1, -⟩ := lst_spec (P := fun j => j ∈ (omega : B) ∧ app m j = opair n (app u n))
        (isOrd_of_mem_omega hj.1) hj
      have h2 := hd _ h1.1
      rw [h1.2, pfst_opair] at h2
      exact ⟨h1.1, h1.2, h2⟩
  obtain ⟨a, -, ha0, ha1⟩ := exists_rec_omega (∅ : B) (T := fun _ n => succ (N n))
    (by simp only [N]; prove_def)
  have ha : ∀ k, k ∈ (omega : B) → app a k ∈ (omega : B) := fun k hk =>
    omega_induction (P := fun k => app a k ∈ (omega : B)) (by prove_def)
      (by rw [ha0]; exact empty_mem_omega)
        (fun k hk ih => by rw [ha1 k hk]; exact succ_mem_omega (hN _ ih).1) hk
  have hinc : ∀ k, k ∈ (omega : B) → app a k ∈ app a (succ k) := fun k hk => by
    rw [ha1 k hk]
    exact (isOrd_of_mem_omega (ha k hk)).mem_of_subset_of_mem
      (isOrd_of_mem_omega (succ_mem_omega (hN _ (ha k hk)).1)) (hN _ (ha k hk)).2.2 (mem_succ.2 (.inr rfl))
  refine ⟨a, lam omega fun k => app α (N (app a k)), fun k hk => ⟨ha k hk, hinc k hk, ?_⟩⟩
  have hk1 := succ_mem_omega hk
  obtain ⟨h1, h2, -⟩ := hN _ (ha k hk)
  obtain ⟨h3, h4, h5⟩ := hN _ (ha _ hk1)
  have h6 : N (app a k) ∈ N (app a (succ k)) :=
    h5 _ (by rw [ha1 k hk]; exact mem_succ.2 (.inr rfl))
  have h8 := mem_omega_subset (succ_mem_omega h3)
  have h9 : N (app a (succ k)) ∈ succ (N (app a (succ k))) := mem_succ.2 (.inr rfl)
  have h10 : N (app a k) ∈ succ (N (app a (succ k))) := mem_succ.2 (.inl h6)
  have h11 := h _ h3 _ _ h10 h9 h6
  rw [h2, h4, pfst_opair, rst_rst fun z hz => mem_succ.2 (.inl (h5 z hz)), hα.app_rst h8 h10,
    hα.app_rst h8 h9] at h11
  rw [app_lam hk, app_lam hk1]
  exact h11 (hu _ _ (ha _ hk1) (hinc k hk))

end Branches

end StrongMS

end DerivedModel
