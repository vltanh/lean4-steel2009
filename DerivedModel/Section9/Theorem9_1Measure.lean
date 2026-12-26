module

public import DerivedModel.Section9.Theorem9_2Game

/-!
# A normal fine measure on the countable subsets of an ordinal

Let `l < Θ`, and suppose that every set of reals is Suslin and co-Suslin. This file constructs a normal
fine measure on the set `Pc l` of the nonempty countable subsets of `l`.

* `IsLms l b`: the function `b` sends the reals of a set to sequences in `l^ω`, and `b(x)` is the
  leftmost branch over `x` of the tree of the initial segments of the pairs `(x, b(x))`. Every element of
  `l` is an element of a sequence `b(x)`.
* `Full b X`: each node of this tree with entries in `X` extends to a pair `(x, b(x))` with
  `b(x) ∈ X^ω`, and each element of `X` is a term of such a sequence.
* `cdL b g`: the real that codes the pairs `(s, t)` for which `(s, g ∘ t)` is a node. If the ranges of
  `g` and `g'` are full and the reals are equal, then `g = g'` (`cdL_inj`). So a game on `l` in which the
  players enumerate a full set has a payoff that is read off a real.
* `Cls F X`: the set `X` is closed under the functions `s ↦ F(n, s)` on the finite sequences.
* `lms_dich`: for a property `Q` of pairs of a set `X` and an element of `X`, either `Q` fails at all
  full closed `X` and all their elements, for some `F`, or there are `α` and `F` such that `Q(X, α)`
  holds for all full closed `X` with `α ∈ X`.
* `Lg l P`: the set of the `X ∈ Pc l` with the property `P` has measure one, that is, it contains all sets
  that are full and closed for some `b` and `F`. The measure is an ultrafilter (`Lg.dich`, `Lg.exists`),
  it is countably complete (`Lg.all`) and fine (`Lg.mem`), almost all sets are closed under a given
  function (`Lg.closed`), and a function that chooses an element of `X` is constant almost everywhere
  (`Lg.const`). The definition has the parameter `l` only.

## References

* R. M. Solovay, *The independence of DC from AD*, Cabal Seminar 76-77 (1978).
* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 13.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Definitions -/

/-- The function `b` gives the leftmost branches of the tree of the initial segments of the pairs
`(x, b(x))`, and its values cover `l`. -/
def IsLms (l b : V) : Prop :=
  IsFunc b (dom b) (funcs omega l) ∧ dom b ⊆ Rl V ∧
    (∀ x, x ∈ dom b → ∀ c, c ∈ funcs omega l →
      (∀ k, k ∈ (omega : V) →
        ∃ x', x' ∈ dom b ∧ rst x' k = rst x k ∧ rst (app b x') k = rst c k) →
      ∀ k, k ∈ (omega : V) → rst c k = rst (app b x) k → app (app b x) k ⊆ app c k) ∧
    ∀ α, α ∈ l → ∃ x, x ∈ dom b ∧ ∃ k, k ∈ (omega : V) ∧ app (app b x) k = α

/-- The nodes with entries in `X` extend to branches in `X^ω`, and these cover `X`. -/
def Full (b X : V) : Prop :=
  (∀ x k, x ∈ dom b → k ∈ (omega : V) → rst (app b x) k ∈ FinSeq X →
    ∃ x', x' ∈ dom b ∧ rst x' k = rst x k ∧ rst (app b x') k = rst (app b x) k ∧
      IsFunc (app b x') omega X) ∧
    ∀ α, α ∈ X → ∃ x, x ∈ dom b ∧ IsFunc (app b x) omega X ∧
      ∃ k, k ∈ (omega : V) ∧ app (app b x) k = α

/-- The set `X` is closed under the functions `s ↦ F(n, s)`. -/
def Cls (F X : V) : Prop := ∀ k s, k ∈ (omega : V) → s ∈ FinSeq X → app F (opair k s) ∈ X

/-- The set of the functions `F` from `ω × l^{<ω}` to `l`. -/
noncomputable def FnL (l : V) : V := funcs (prod omega (FinSeq l)) l

/-- The set of the nonempty countable subsets of `l`. -/
noncomputable def Pc (l : V) : V := sep (power l) fun X => X ≼ᶜ omega ∧ ∃ a, a ∈ X

/-- Almost all nonempty countable subsets of `l` have the property `P`. -/
def Lg (l : V) (P : V → Prop) : Prop :=
  ∃ b F, IsLms l b ∧ F ∈ FnL l ∧ ∀ X, X ∈ Pc l → Full b X → Cls F X → P X

/-- The real that codes the pairs `(s, t)` of finite sequences such that `(s, g ∘ t)` is a node of the
tree of `b`. -/
noncomputable def cdL (b g : V) : V := lam omega fun m => bit (∃ k x w, k ∈ (omega : V) ∧ x ∈ dom b ∧
  w ∈ Rl V ∧ m = pr k (pr (encn x k) (encn w k)) ∧ ∀ i, i ∈ k → app (app b x) i = app g (app w i))

section Definable

variable {f g : (Fin n → V) → V}

@[defn] protected theorem DP.isLms (hf : DT f) (hg : DT g) : DP fun c => IsLms (f c) (g c) := by
  unfold DerivedModel.IsLms; prove_def

@[defn] protected theorem DP.full (hf : DT f) (hg : DT g) : DP fun c => Full (f c) (g c) := by
  unfold DerivedModel.Full; prove_def

@[defn] protected theorem DP.cls (hf : DT f) (hg : DT g) : DP fun c => Cls (f c) (g c) := by
  unfold DerivedModel.Cls; prove_def

@[defn] protected theorem DT.fnL (hf : DT f) : DT fun c => FnL (f c) := by
  unfold DerivedModel.FnL; prove_def

@[defn] protected theorem DT.pc (hf : DT f) : DT fun c => Pc (f c) := by
  unfold DerivedModel.Pc; prove_def

@[defn] protected theorem DT.cdL (hf : DT f) (hg : DT g) : DT fun c => cdL (f c) (g c) := by
  unfold DerivedModel.cdL; prove_def

@[defn] protected theorem DP.lg {P : (Fin n → V) → V → Prop} (hf : DT f)
    (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) :
    DP fun c => Lg (f c) (P c) := by
  have hP' := @DP.closed₁ _ _ _ P hP
  unfold DerivedModel.Lg; prove_def

end Definable

section Uniform

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isLms (hf : UT f) (hg : UT g) :
    UP fun A c => IsLms (f A c) (g A c) := by unfold DerivedModel.IsLms; prove_up

@[defnu] protected theorem UP.full (hf : UT f) (hg : UT g) :
    UP fun A c => Full (f A c) (g A c) := by unfold DerivedModel.Full; prove_up

@[defnu] protected theorem UP.cls (hf : UT f) (hg : UT g) :
    UP fun A c => Cls (f A c) (g A c) := by unfold DerivedModel.Cls; prove_up

@[defnu] protected theorem UT.fnL (hf : UT f) : UT fun A c => FnL (f A c) := by
  unfold DerivedModel.FnL; prove_up

@[defnu] protected theorem UT.pc (hf : UT f) : UT fun A c => Pc (f A c) := by
  unfold DerivedModel.Pc; prove_up

@[defnu] protected theorem UP.lg {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : UT f)
    (hP : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    UP fun A c => Lg (f A c) (P A c) := by
  unfold DerivedModel.Lg
  have hP' : ∀ {m : ℕ} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}
      {g : ∀ A : ZModel.{u}, (Fin m → A) → A}, (∀ i, UT (t i)) → UT g →
        UP fun A c => P A (fun i => t i A c) (g A c) := fun ht hg => UP.closed₁ hP ht hg
  exact UP.ex (UP.ex (UP.and (by prove_up) (UP.and (by prove_up) (UP.all (UP.imp (by prove_up)
    (UP.imp (by prove_up) (UP.imp (by prove_up) (hP' (by intro i; prove_up) (by prove_up)))))))))

end Uniform

/-! ### The real of an enumeration -/

section Codes

variable {l b g g' x w k X F α : V}

theorem rst_eq_rst_iff {X Y x y k : V} (hx : IsFunc x omega X) (hy : IsFunc y omega Y)
    (hk : k ∈ (omega : V)) : rst x k = rst y k ↔ ∀ i, i ∈ k → app x i = app y i := by
  have hs : k ⊆ (omega : V) := fun z hz => isOrd_omega.trans hz hk
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · rw [← hx.app_rst hs hi, h, hy.app_rst hs hi]
  · exact (hx.isFn.rst hs).ext (hy.isFn.rst hs) fun i hi => by
      rw [hx.app_rst hs hi, hy.app_rst hs hi, h i hi]

theorem mem_ran_iff_of_isFunc {Y : V} (hg : IsFunc g omega Y) {a : V} :
    a ∈ ran g ↔ ∃ j, j ∈ (omega : V) ∧ app g j = a := hg.isFn.mem_ran_iff

theorem IsLms.app_isFunc (h : IsLms l b) (hx : x ∈ dom b) : IsFunc (app b x) omega l :=
  mem_funcs.1 (h.1.app_mem hx)

theorem cdL_mem (b g : V) : cdL b g ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun m hm => by
    rw [app_lam hm]; exact bit_mem _)

/-- The digit of the real of `g` at the code of `(x ↾ k, w ↾ k)`. -/
theorem app_cdL (hb : IsLms l b) (hk : k ∈ (omega : V)) (hx : x ∈ dom b) (hw : w ∈ Rl V) :
    app (cdL b g) (pr k (pr (encn x k) (encn w k))) = succ ∅ ↔
      ∃ x' w', x' ∈ dom b ∧ w' ∈ Rl V ∧ rst x' k = rst x k ∧ rst w' k = rst w k ∧
        ∀ i, i ∈ k → app (app b x') i = app g (app w' i) := by
  have hxR := hb.2.1 x hx
  have h1 := encn_mem hxR hk
  have h2 := encn_mem hw hk
  rw [cdL, app_lam (pr_mem hk (pr_mem h1 h2)), bit_eq_one]
  constructor
  · rintro ⟨k', x', w', hk', hx', hw', he, h⟩
    have hx'R := hb.2.1 x' hx'
    obtain ⟨rfl, he⟩ := pr_inj hk (pr_mem h1 h2) hk' (pr_mem (encn_mem hx'R hk') (encn_mem hw' hk')) he
    obtain ⟨h3, h4⟩ := pr_inj h1 h2 (encn_mem hx'R hk) (encn_mem hw' hk) he
    exact ⟨x', w', hx', hw', (encn_inj hxR hx'R hk hk h3).2.symm, (encn_inj hw hw' hk hk h4).2.symm, h⟩
  · rintro ⟨x', w', hx', hw', h3, h4, h⟩
    exact ⟨k, x', w', hk, hx', hw', by
      rw [encn_congr (hb.2.1 x' hx') hxR hk h3, encn_congr hw' hw hk h4], h⟩

/-- The real of an enumeration is read off continuously. -/
theorem isCtsM_cdL (hb : IsLms l b) : IsCtsM l (lam (funcs omega l) (cdL b)) := by
  refine ⟨(isFn_lam _).isFunc fun g hg => by rw [app_lam hg]; exact cdL_mem b g, fun g m hg hm => ?_⟩
  -- the digit `m` depends on the values at the terms of a finite sequence
  by_cases h : ∃ k x w, k ∈ (omega : V) ∧ x ∈ dom b ∧ w ∈ Rl V ∧ m = pr k (pr (encn x k) (encn w k))
  · obtain ⟨k, x, w, hk, hx, hw, rfl⟩ := h
    have hwf := mem_Rl.1 hw
    -- a bound for the terms of `w ↾ k`
    obtain ⟨N, hN, h1⟩ : ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ k → app w i ∈ N := by
      refine omega_induction (P := fun k => k ⊆ (omega : V) →
          ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ k → app w i ∈ N) (by prove_def)
        (fun _ => ⟨∅, empty_mem_omega, fun i hi => (notMem_empty i hi).elim⟩) ?_ hk
        fun z hz => isOrd_omega.trans hz hk
      rintro j hj ih -
      obtain ⟨N, hN, h1⟩ := ih fun z hz => isOrd_omega.trans hz hj
      obtain ⟨N', hN', h2, h3⟩ := exists_omega_max hN (hwf.app_mem hj)
      refine ⟨N', hN', fun i hi => ?_⟩
      rcases mem_succ.1 hi with hi | rfl
      exacts [h2 _ (h1 i hi), h3]
    refine ⟨N, hN, fun q hq he => ?_⟩
    have h2 := (rst_eq_rst_iff (mem_funcs.1 hq) (mem_funcs.1 hg) hN).1 he
    rw [app_lam hq, app_lam hg]
    have h3 : app (cdL b q) (pr k (pr (encn x k) (encn w k))) = succ ∅ ↔
        app (cdL b g) (pr k (pr (encn x k) (encn w k))) = succ ∅ := by
      rw [app_cdL hb hk hx hw, app_cdL hb hk hx hw]
      refine exists_congr fun x' => exists_congr fun w' => and_congr_right fun hx' =>
        and_congr_right fun hw' => and_congr_right fun _ => and_congr_right fun he =>
        forall_congr' fun i => forall_congr' fun hi => ?_
      rw [h2 _ ((rst_eq_rst_iff (mem_Rl.1 hw') hwf hk).1 he i hi ▸ h1 i hi)]
    rw [cdL, cdL, app_lam hm, app_lam hm] at h3 ⊢
    rw [bit_eq_one, bit_eq_one] at h3
    exact bit_congr h3
  · refine ⟨∅, empty_mem_omega, fun q hq _ => ?_⟩
    have h0 : ∀ q, app (cdL b q) m = ∅ := fun q => by
      rw [cdL, app_lam hm, bit_eq_zero]
      rintro ⟨k, x, w, hk, hx, hw, he, -⟩
      exact h ⟨k, x, w, hk, hx, hw, he⟩
    rw [app_lam hq, app_lam hg, h0, h0]

/-- A pair of an element `x` of the domain and a sequence `w` with `b(x) = g ∘ w`. -/
theorem exists_index (hg : IsFunc g omega l)
    (h : IsFunc (app b x) omega (ran g)) :
    ∃ w, w ∈ Rl V ∧ ∀ i, i ∈ (omega : V) → app (app b x) i = app g (app w i) := by
  have h1 : ∀ i, i ∈ (omega : V) → ∃ j, j ∈ (omega : V) ∧ app g j = app (app b x) i := fun i hi =>
    (mem_ran_iff_of_isFunc hg).1 (h.app_mem hi)
  have h2 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => lst fun j => j ∈ (omega : V) ∧
      app g j = app (app b x) i) i ∈ (omega : V) ∧ app g (app (lam omega fun i => lst fun j =>
        j ∈ (omega : V) ∧ app g j = app (app b x) i) i) = app (app b x) i := fun i hi => by
    obtain ⟨j, hj, hj'⟩ := h1 i hi
    rw [app_lam hi]
    exact (lst_spec (P := fun j => j ∈ (omega : V) ∧ app g j = app (app b x) i)
      (isOrd_of_mem_omega hj) ⟨hj, hj'⟩).2.1
  exact ⟨_, mem_Rl.2 ((isFn_lam _).isFunc fun i hi => (h2 i hi).1), fun i hi => (h2 i hi).2.symm⟩

/-- The least term at which two enumerations of full sets with the same real differ is not smaller for the
first one. -/
theorem app_subset_of_cdL (hb : IsLms l b) (hg : IsFunc g omega l) (hg' : IsFunc g' omega l)
    (hX : Full b (ran g)) (he : cdL b g = cdL b g') (hk : k ∈ (omega : V)) (hx : x ∈ dom b)
    (hw : w ∈ Rl V) (h : ∀ i, i ∈ succ k → app (app b x) i = app g (app w i))
    (h' : ∀ i, i ∈ k → app g (app w i) = app g' (app w i)) :
    app g (app w k) ⊆ app g' (app w k) := by
  have hsk := succ_mem_omega hk
  have hsub : ∀ {j}, j ∈ (omega : V) → j ⊆ (omega : V) := fun hj z hz => isOrd_omega.trans hz hj
  have hwf := mem_Rl.1 hw
  have hbx := hb.app_isFunc hx
  -- a branch in the range of `g`
  obtain ⟨x', hx', h1, h2, h3⟩ := hX.1 x (succ k) hx hsk (mem_FinSeq.2 ⟨_, hsk,
    ((hbx.rst (hsub hsk)).isFn).isFunc fun i hi => by
      rw [hbx.app_rst (hsub hsk) hi, h i hi]
      exact (mem_ran_iff_of_isFunc hg).2 ⟨_, hwf.app_mem (hsub hsk _ hi), rfl⟩⟩)
  have hbx' := hb.app_isFunc hx'
  have h2 := (rst_eq_rst_iff hbx' hbx hsk).1 h2
  obtain ⟨w', hw', h4⟩ := exists_index hg h3
  have hwf' := mem_Rl.1 hw'
  obtain ⟨v, hv, h5⟩ := exists_fn_of_unique (R := fun i y => (i ∈ succ k ∧ y = app w i) ∨
      (i ∉ succ k ∧ y = app w' i)) (omega : V) (fun i _ => by
        by_cases hi : i ∈ succ k
        exacts [⟨_, .inl ⟨hi, rfl⟩⟩, ⟨_, .inr ⟨hi, rfl⟩⟩]) (by
        rintro i - y z (⟨h6, rfl⟩ | ⟨h6, rfl⟩) (⟨h7, rfl⟩ | ⟨h7, rfl⟩)
        exacts [rfl, (h7 h6).elim, (h6 h7).elim, rfl])
  have h6 : ∀ i, i ∈ succ k → app v i = app w i := fun i hi =>
    ((h5 i (hsub hsk _ hi)).resolve_right fun h => h.1 hi).2
  have hvR : v ∈ Rl V := mem_Rl.2 (hv.isFunc fun i hi => by
    rcases h5 i hi with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h ▸ hwf.app_mem hi, h ▸ hwf'.app_mem hi])
  have hvf := mem_Rl.1 hvR
  have h7 : ∀ i, i ∈ (omega : V) → app (app b x') i = app g (app v i) := fun i hi => by
    rcases h5 i hi with ⟨hi', h⟩ | ⟨-, h⟩
    exacts [by rw [h, h2 i hi', ← ‹∀ i, i ∈ succ k → app (app b x) i = app g (app w i)› i hi'],
      by rw [h, h4 i hi] ]
  -- the sequence `g' ∘ v` is a branch over the same real
  have hc : IsFunc (lam omega fun i => app g' (app v i)) omega l := (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact hg'.app_mem (hvf.app_mem hi)
  have h8 := hb.2.2.1 x' hx' _ (mem_funcs.2 hc) (fun n hn => by
    obtain ⟨x₁, w₁, hx₁, hw₁, h8, h9, h10⟩ := (app_cdL hb hn hx' hvR).1
      (he ▸ (app_cdL hb hn hx' hvR).2 ⟨x', v, hx', hvR, rfl, rfl, fun i hi => h7 i (hsub hn i hi)⟩)
    refine ⟨x₁, hx₁, h8, (rst_eq_rst_iff (hb.app_isFunc hx₁) hc hn).2 fun i hi => ?_⟩
    rw [app_lam (hsub hn i hi), h10 i hi, (rst_eq_rst_iff (mem_Rl.1 hw₁) hvf hn).1 h9 i hi])
    k hk ((rst_eq_rst_iff hc hbx' hk).2 fun i hi => by
      have hi' : i ∈ succ k := mem_succ.2 (.inl hi)
      rw [app_lam (hsub hk i hi), h6 i hi', ← h' i hi, ← h i hi', h2 i hi'])
  have hks : k ∈ succ k := mem_succ.2 (.inr rfl)
  rwa [app_lam hk, h2 k hks, h k hks, h6 k hks] at h8

/-- **An enumeration of a full set is determined by its real.** -/
theorem cdL_inj (hb : IsLms l b) (hg : IsFunc g omega l) (hg' : IsFunc g' omega l)
    (hX : Full b (ran g)) (hX' : Full b (ran g')) (he : cdL b g = cdL b g') : g = g' := by
  have hsub : ∀ {j}, j ∈ (omega : V) → j ⊆ (omega : V) := fun hj z hz => isOrd_omega.trans hz hj
  have key : ∀ k, k ∈ (omega : V) → ∀ x w, x ∈ dom b → w ∈ Rl V →
      (∀ i, i ∈ succ k → app (app b x) i = app g (app w i)) →
        app g (app w k) = app g' (app w k) := fun k hk => by
    refine IsOrd.induction (P := fun k => k ∈ (omega : V) → ∀ x w, x ∈ dom b → w ∈ Rl V →
      (∀ i, i ∈ succ k → app (app b x) i = app g (app w i)) →
        app g (app w k) = app g' (app w k)) (fun k _ ih hk x w hx hw h => ?_)
          (isOrd_of_mem_omega hk) (by prove_def) hk
    have h1 : ∀ i, i ∈ k → app g (app w i) = app g' (app w i) := fun i hi =>
      ih i hi (hsub hk i hi) x w hx hw fun j hj => h j (mem_succ.2 (.inl (by
        rcases mem_succ.1 hj with hj | rfl
        exacts [(isOrd_of_mem_omega hk).trans hj hi, hi])))
    refine Subset.antisymm (app_subset_of_cdL hb hg hg' hX he hk hx hw h h1) ?_
    have hsk := succ_mem_omega hk
    obtain ⟨x', w', hx', hw', h2, h3, h4⟩ := (app_cdL hb hsk hx hw).1
      (he ▸ (app_cdL hb hsk hx hw).2 ⟨x, w, hx, hw, rfl, rfl, h⟩)
    have h3 := (rst_eq_rst_iff (mem_Rl.1 hw') (mem_Rl.1 hw) hsk).1 h3
    exact app_subset_of_cdL hb hg' hg hX' he.symm hk hx' hw (fun i hi => by rw [h4 i hi, h3 i hi])
      fun i hi => (h1 i hi).symm
  refine hg.isFn.ext hg'.isFn fun j hj => ?_
  obtain ⟨x, hx, h1, k, hk, h2⟩ := hX.2 _ ((mem_ran_iff_of_isFunc hg).2 ⟨j, hj, rfl⟩)
  obtain ⟨w, hw, h3⟩ := exists_index hg h1
  have hwf := mem_Rl.1 hw
  -- the index `j` at the place `k`
  obtain ⟨v, hv, h5⟩ := exists_fn_of_unique (R := fun i y => (i = k ∧ y = j) ∨
      (i ≠ k ∧ y = app w i)) (omega : V) (fun i _ => by
        by_cases hi : i = k
        exacts [⟨_, .inl ⟨hi, rfl⟩⟩, ⟨_, .inr ⟨hi, rfl⟩⟩]) (by
        rintro i - y z (⟨h6, rfl⟩ | ⟨h6, rfl⟩) (⟨h7, rfl⟩ | ⟨h7, rfl⟩)
        exacts [rfl, (h7 h6).elim, (h6 h7).elim, rfl])
  have hvk : app v k = j := ((h5 k hk).resolve_right fun h => h.1 rfl).2
  have hvR : v ∈ Rl V := mem_Rl.2 (hv.isFunc fun i hi => by
    rcases h5 i hi with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h ▸ hj, h ▸ hwf.app_mem hi])
  have h6 := key k hk x v hx hvR fun i hi => by
    rcases h5 i (hsub (succ_mem_omega hk) i hi) with ⟨rfl, h⟩ | ⟨-, h⟩
    exacts [by rw [h, h2], by rw [h, h3 i (hsub (succ_mem_omega hk) i hi)] ]
  rwa [hvk] at h6

end Codes

/-! ### Closed countable sets -/

section Closed

variable {l : V}

theorem mem_Pc {X : V} : X ∈ Pc l ↔ X ⊆ l ∧ X ≼ᶜ omega ∧ ∃ a, a ∈ X := by
  rw [Pc, mem_sep, mem_power]

theorem app_mem_encn {x k i : V} (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) (hi : i ∈ k) :
    app x i ∈ encn x k := by
  refine omega_induction (P := fun k => ∀ i, i ∈ k → app x i ∈ encn x k) (by prove_def)
    (fun i hi => (notMem_empty i hi).elim) (fun k hk ih i hi => ?_) hk i hi
  have h1 := mem_pr (encn_mem hx hk) ((mem_Rl.1 hx).app_mem hk)
  rw [encn_succ x hk]
  rcases mem_succ.1 hi with hi | rfl
  · exact (isOrd_of_mem_omega (pr_mem (encn_mem hx hk) ((mem_Rl.1 hx).app_mem hk))).trans (ih i hi) h1.1
  · exact h1.2

/-- **Closed sets.** Suppose that for all `j ∈ ω` and all finite sequences `s` in `l` some sequence in
`l^ω` has the property `R(j, s, ·)`. Then `l` has a countable subset `X` that contains the terms of a
given sequence, such that the sequences for the `s` in `X^{<ω}` can be taken in `X^ω`. -/
theorem exists_closed_Pc (hD : DCon (FinSeq (funcs omega l))) {R : V → V → V → Prop}
    (h : ∀ j s, j ∈ (omega : V) → s ∈ FinSeq l → ∃ Y, IsFunc Y omega l ∧ R j s Y)
    {Y₀ : V} (hY₀ : IsFunc Y₀ omega l)
    (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2) := by prove_def) :
    ∃ X, X ∈ Pc l ∧ ran Y₀ ⊆ X ∧
      ∀ j s, j ∈ (omega : V) → s ∈ FinSeq X → ∃ Y, IsFunc Y omega X ∧ R j s Y := by
  have hR' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => R (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hR hf hg hh
  -- the finite sequence with the code `u`
  let q : V → V → V := fun t u => lam (dom (dcs u)) fun i =>
    app (app t (prl (app (dcs u) i))) (prr (app (dcs u) i))
  obtain ⟨w, hw, h1⟩ := hD.exists_run (P := fun t => t = t) (R := fun t z =>
      (dom t = ∅ → z = Y₀) ∧ ∀ j u, j ∈ (omega : V) → u ∈ (omega : V) → dom t = pr j u →
        q t u ∈ FinSeq l → R j (q t u) z) rfl fun t ht _ => by
    by_cases h0 : ∃ j u, j ∈ (omega : V) ∧ u ∈ (omega : V) ∧ dom t = pr j u ∧ q t u ∈ FinSeq l
    · obtain ⟨j, u, hj, hu, h1, h2⟩ := h0
      obtain ⟨Y, hY, h3⟩ := h j _ hj h2
      refine ⟨Y, mem_funcs.2 hY, rfl, fun h4 => (pr_ne hj hu (h1.symm.trans h4)).elim,
        fun j' u' hj' hu' h4 _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := pr_inj hj hu hj' hu' (h1.symm.trans h4)
      exact h3
    · exact ⟨Y₀, mem_funcs.2 hY₀, rfl, fun _ => rfl, fun j u hj hu h1 h2 =>
        (h0 ⟨j, u, hj, hu, h1, h2⟩).elim⟩
  have hwn : ∀ n, n ∈ (omega : V) → IsFunc (app w n) omega l := fun n hn =>
    mem_funcs.1 (hw.app_mem hn)
  have hsub : ∀ {j}, j ∈ (omega : V) → j ⊆ (omega : V) := fun hj z hz => isOrd_omega.trans hz hj
  let X : V := sep l fun α => ∃ a n, a ∈ (omega : V) ∧ n ∈ (omega : V) ∧ app (app w a) n = α
  have hX : ∀ α, α ∈ X ↔ ∃ a n, a ∈ (omega : V) ∧ n ∈ (omega : V) ∧ app (app w a) n = α :=
    fun α => (mem_sep).trans (and_iff_right_of_imp fun ⟨a, n, ha, hn, h⟩ =>
      h ▸ (hwn a ha).app_mem hn)
  have hd : ∀ k, k ∈ (omega : V) → dom (rst w k) = k := fun k hk => (hw.rst (hsub hk)).dom_eq
  have hw0 : app w ∅ = Y₀ := (h1 ∅ empty_mem_omega).2.1 (hd ∅ empty_mem_omega)
  refine ⟨X, mem_Pc.2 ⟨fun α hα => ((mem_sep).1 hα).1, ?_, ?_⟩, fun α hα => ?_, fun j s hj hs => ?_⟩
  · refine leC_of_surj_ord isOrd_omega (F := fun m => app (app w (prl m)) (prr m)) fun α hα => ?_
    obtain ⟨a, n, ha, hn, h2⟩ := (hX α).1 hα
    exact ⟨pr a n, pr_mem ha hn, by rw [prl_pr ha hn, prr_pr ha hn, h2]⟩
  · exact ⟨app Y₀ ∅, (hX _).2 ⟨∅, ∅, empty_mem_omega, empty_mem_omega, by rw [hw0]⟩⟩
  · obtain ⟨n, hn, h2⟩ := (mem_ran_iff_of_isFunc hY₀).1 hα
    exact (hX α).2 ⟨∅, n, empty_mem_omega, hn, by rw [hw0, h2]⟩
  · obtain ⟨hds, hsf⟩ := mem_FinSeq_dom hs
    -- the code of `s`
    let c : V := lam (dom s) fun i => lst fun m => m ∈ (omega : V) ∧
      ∃ a n, a ∈ (omega : V) ∧ n ∈ (omega : V) ∧ m = pr a n ∧ app (app w a) n = app s i
    have h2 : ∀ i, i ∈ dom s → app c i ∈ (omega : V) ∧
        ∃ a n, a ∈ (omega : V) ∧ n ∈ (omega : V) ∧ app c i = pr a n ∧
          app (app w a) n = app s i := fun i hi => by
      obtain ⟨a, n, ha, hn, h3⟩ := (hX _).1 (hsf.app_mem hi)
      have h4 := (lst_spec (P := fun m => m ∈ (omega : V) ∧ ∃ a n, a ∈ (omega : V) ∧
        n ∈ (omega : V) ∧ m = pr a n ∧ app (app w a) n = app s i)
        (isOrd_of_mem_omega (pr_mem ha hn)) ⟨pr_mem ha hn, a, n, ha, hn, rfl, h3⟩).2.1
      rwa [show app c i = _ from app_lam hi]
    have hcf : IsFunc c (dom s) (omega : V) := (isFn_lam _).isFunc fun i hi => (h2 i hi).1
    have hc : c ∈ FinSeq (omega : V) := mem_FinSeq.2 ⟨_, hds, hcf⟩
    have hdc : dom c = dom s := hcf.dom_eq
    have hu := cs_mem hc
    have hk := pr_mem hj hu
    obtain ⟨hp, hp'⟩ := pad_mem hc
    have h3 : q (rst w (pr j (cs c))) (cs c) = s := by
      have h4 : dom (dcs (cs c)) = dom s := by rw [dcs_cs hc, hdc]
      refine IsFn.ext (x := dom s) (h4 ▸ isFn_lam _) hsf.isFn fun i hi => ?_
      obtain ⟨-, a, n, ha, hn, h5, h6⟩ := h2 i hi
      have h7 : a ∈ pr j (cs c) := by
        have h8 : app c i ∈ cs c := by
          have h9 := app_mem_encn hp (hdc.symm ▸ hds) (hdc.symm ▸ hi)
          rwa [← cs_eq hc, ← (mem_Rl.1 hp).app_rst (hsub (hdc.symm ▸ hds)) (hdc.symm ▸ hi), hp'] at h9
        refine (isOrd_of_mem_omega hk).trans ?_ (mem_pr hj hu).2
        exact (isOrd_of_mem_omega hu).trans (h5 ▸ (mem_pr ha hn).1) h8
      rw [show app (q (rst w (pr j (cs c))) (cs c)) i = _ from app_lam (h4.symm ▸ hi), dcs_cs hc, h5,
        prl_pr ha hn, prr_pr ha hn, hw.app_rst (hsub hk) h7, h6]
    have h4 := (h1 _ hk).2.2 j (cs c) hj hu (hd _ hk) (by
      rw [h3]; exact FinSeq_mono (fun α hα => ((mem_sep).1 hα).1) s hs)
    rw [h3] at h4
    exact ⟨_, (hwn _ hk).isFn.isFunc fun n hn => (hX _).2 ⟨_, n, hk, hn, rfl⟩, h4⟩

/-- The requirement on a sequence `Y` for the node with the code `m` and the entries `s`. -/
def ReqN (b m s Y : V) : Prop :=
  (∃ x, x ∈ dom b ∧ encn x (dom s) = m ∧ rst (app b x) (dom s) = s) →
    ∃ x, x ∈ dom b ∧ encn x (dom s) = m ∧ rst (app b x) (dom s) = s ∧ Y = app b x

/-- The requirement on a sequence `Y` for the first entry of `s`. -/
def ReqC (b s Y : V) : Prop :=
  ∃ x, x ∈ dom b ∧ Y = app b x ∧ ∃ k, k ∈ (omega : V) ∧ app Y k = app s ∅

section Definable

variable {n : ℕ} {f₀ f₁ f₂ f₃ : (Fin n → V) → V}

@[defn] protected theorem DP.reqN (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => ReqN (f₀ c) (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.ReqN; prove_def

@[defn] protected theorem DP.reqC (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) :
    DP fun c => ReqC (f₀ c) (f₁ c) (f₂ c) := by unfold DerivedModel.ReqC; prove_def

end Definable

/-- **Full closed sets.** Countably many systems and functions have a common full closed set. -/
theorem exists_full_Pc (hD : DCon (FinSeq (funcs omega l))) (h0 : ∃ a, a ∈ l) {B H : V}
    (hB : ∀ n, n ∈ (omega : V) → IsLms l (app B n)) (hH : ∀ n, n ∈ (omega : V) → app H n ∈ FnL l) :
    ∃ X, X ∈ Pc l ∧ ∀ n, n ∈ (omega : V) → Full (app B n) X ∧ Cls (app H n) X := by
  obtain ⟨a₀, ha₀⟩ := h0
  have hY : ∀ a, a ∈ l → IsFunc (lam omega fun _ => a) omega l := fun a ha =>
    (isFn_lam _).isFunc fun n hn => by rwa [app_lam hn]
  have hω := empty_mem_omega (V := V)
  have h1ω := succ_mem_omega hω
  have h2ω := succ_mem_omega h1ω
  have hH' : ∀ n m s, n ∈ (omega : V) → m ∈ (omega : V) → s ∈ FinSeq l →
      app (app H n) (opair m s) ∈ l := fun n m s hn hm hs =>
    (mem_funcs.1 (hH n hn)).app_mem (opair_mem_prod.2 ⟨hm, hs⟩)
  have hne : ∀ {a a' b b' : V}, a ∈ (omega : V) → a' ∈ (omega : V) → b ∈ (omega : V) →
      b' ∈ (omega : V) → a ≠ a' → pr a b ≠ pr a' b' := fun ha ha' hb hb' h h' =>
    h (pr_inj ha hb ha' hb' h').1
  have h01 : (∅ : V) ≠ succ ∅ := fun h => succ_ne_empty _ h.symm
  have h02 : (∅ : V) ≠ succ (succ ∅) := fun h => succ_ne_empty _ h.symm
  have h12 : succ (∅ : V) ≠ succ (succ ∅) := fun h => h01 (succ_inj h)
  obtain ⟨X, hX, -, h1⟩ := exists_closed_Pc hD (R := fun j s Y => ∀ n m, n ∈ (omega : V) →
      m ∈ (omega : V) → (j = pr ∅ (pr n m) → ReqN (app B n) m s Y) ∧
        (j = pr (succ ∅) (pr n m) → app s ∅ ∈ l → ReqC (app B n) s Y) ∧
          (j = pr (succ (succ ∅)) (pr n m) → app Y ∅ = app (app H n) (opair m s)))
    (fun j s hj hs => by
      by_cases h : ∃ i n m, i ∈ (omega : V) ∧ n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ j = pr i (pr n m)
      swap
      · exact ⟨_, hY a₀ ha₀, fun n m hn hm => ⟨fun h1 => (h ⟨_, n, m, hω, hn, hm, h1⟩).elim,
          fun h1 => (h ⟨_, n, m, h1ω, hn, hm, h1⟩).elim, fun h1 => (h ⟨_, n, m, h2ω, hn, hm, h1⟩).elim⟩⟩
      obtain ⟨i, n, m, hi, hn, hm, rfl⟩ := h
      have hinj : ∀ {i' n' m'}, i' ∈ (omega : V) → n' ∈ (omega : V) → m' ∈ (omega : V) →
          pr i (pr n m) = pr i' (pr n' m') → i = i' ∧ n = n' ∧ m = m' := fun hi' hn' hm' h => by
        obtain ⟨h1, h2⟩ := pr_inj hi (pr_mem hn hm) hi' (pr_mem hn' hm') h
        exact ⟨h1, pr_inj hn hm hn' hm' h2⟩
      by_cases hi0 : i = ∅
      · subst hi0
        by_cases h : ∃ x, x ∈ dom (app B n) ∧ encn x (dom s) = m ∧ rst (app (app B n) x) (dom s) = s
        · obtain ⟨x, hx, h2, h3⟩ := h
          refine ⟨_, (hB n hn).app_isFunc hx, fun n' m' hn' hm' => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
          · obtain ⟨-, rfl, rfl⟩ := hinj hω hn' hm' h
            exact fun _ => ⟨x, hx, h2, h3, rfl⟩
          · exact (h01 (hinj h1ω hn' hm' h).1).elim
          · exact (h02 (hinj h2ω hn' hm' h).1).elim
        · refine ⟨_, hY a₀ ha₀, fun n' m' hn' hm' => ⟨fun h' => ?_, fun h => ?_, fun h => ?_⟩⟩
          · obtain ⟨-, rfl, rfl⟩ := hinj hω hn' hm' h'
            exact fun h' => (h h').elim
          · exact (h01 (hinj h1ω hn' hm' h).1).elim
          · exact (h02 (hinj h2ω hn' hm' h).1).elim
      by_cases hi1 : i = succ ∅
      · subst hi1
        by_cases h : app s ∅ ∈ l
        · obtain ⟨x, hx, k, hk, h2⟩ := (hB n hn).2.2.2 _ h
          refine ⟨_, (hB n hn).app_isFunc hx, fun n' m' hn' hm' => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
          · exact (h01 (hinj hω hn' hm' h).1.symm).elim
          · obtain ⟨-, rfl, rfl⟩ := hinj h1ω hn' hm' h
            exact fun _ => ⟨x, hx, rfl, k, hk, h2⟩
          · exact (h12 (hinj h2ω hn' hm' h).1).elim
        · refine ⟨_, hY a₀ ha₀, fun n' m' hn' hm' => ⟨fun h' => ?_, fun _ h' => (h h').elim, fun h => ?_⟩⟩
          · exact (h01 (hinj hω hn' hm' h').1.symm).elim
          · exact (h12 (hinj h2ω hn' hm' h).1).elim
      refine ⟨_, hY _ (hH' n m s hn hm hs), fun n' m' hn' hm' =>
        ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
      · exact (hi0 (hinj hω hn' hm' h).1).elim
      · exact (hi1 (hinj h1ω hn' hm' h).1).elim
      · obtain ⟨-, rfl, rfl⟩ := hinj h2ω hn' hm' h
        rw [app_lam hω]) (hY a₀ ha₀)
  have hXl := (mem_Pc.1 hX).1
  have hsub : ∀ {j}, j ∈ (omega : V) → j ⊆ (omega : V) := fun hj z hz => isOrd_omega.trans hz hj
  refine ⟨X, hX, fun n hn => ⟨⟨fun x k hx hk hs => ?_, fun α hα => ?_⟩, fun k s hk hs => ?_⟩⟩
  · have hb := hB n hn
    have hxR := hb.2.1 x hx
    have hbx := hb.app_isFunc hx
    have hd : dom (rst (app (app B n) x) k) = k := (hbx.rst (hsub hk)).dom_eq
    obtain ⟨Y, hY, h2⟩ := h1 _ _ (pr_mem hω (pr_mem hn (encn_mem hxR hk))) hs
    obtain ⟨x', hx', h3, h4, rfl⟩ := (h2 n _ hn (encn_mem hxR hk)).1 rfl
      ⟨x, hx, by rw [hd], by rw [hd]⟩
    rw [hd] at h3 h4
    exact ⟨x', hx', (encn_inj (hb.2.1 x' hx') hxR hk hk h3).2, h4, hY⟩
  · have hs : snoc ∅ α ∈ FinSeq X := snoc_mem_FinSeq (empty_mem_FinSeq _) hα
    have h2 : app (snoc (∅ : V) α) ∅ = α := by
      have h3 := mem_FinSeq_dom (empty_mem_FinSeq X)
      rw [dom_empty] at h3
      exact app_snoc_last h3.2 hα
    obtain ⟨Y, hY, h3⟩ := h1 _ _ (pr_mem h1ω (pr_mem hn hω)) hs
    obtain ⟨x, hx, rfl, k, hk, h4⟩ := (h3 n ∅ hn hω).2.1 rfl (by rw [h2]; exact hXl α hα)
    exact ⟨x, hx, hY, k, hk, h4.trans h2⟩
  · obtain ⟨Y, hY, h2⟩ := h1 _ _ (pr_mem h2ω (pr_mem hn hk)) hs
    exact (h2 n k hn hk).2.2 rfl ▸ hY.app_mem hω

end Closed

/-! ### The dichotomy -/

section Dichotomy

variable {l b θ : V}

/-- An enumeration of a set in `Pc l` with a given first term. -/
theorem exists_enum_Pc {X α : V} (hX : X ∈ Pc l) (hα : α ∈ X) :
    ∃ e, IsFunc e omega X ∧ app e ∅ = α ∧ ∀ a, a ∈ X → ∃ k, k ∈ (omega : V) ∧ app e k = a := by
  obtain ⟨e, -, h1, h2⟩ := exists_enum_omega α (mem_Pc.1 hX).2.1
  have h1 : ∀ k, k ∈ (omega : V) → app e k ∈ X := fun k hk => (h1 k hk).elim id fun h => h ▸ hα
  obtain ⟨q, hq⟩ := exists_interleave (V := V) (fun _ => α) (app e) (by prove_def) (by prove_def)
  have hq' : ∀ m, m ∈ (omega : V) → app (lam omega (app q)) m = app q m := fun m hm => app_lam hm
  refine ⟨lam omega (app q), (isFn_lam _).isFunc fun m hm => ?_, ?_, fun a ha => ?_⟩
  · rw [hq' m hm]
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
    · rw [(hq k hk).1]; exact hα
    · rw [(hq k hk).2]; exact h1 k hk
  · rw [hq' _ empty_mem_omega, ← dbl_empty, (hq _ empty_mem_omega).1]
  · obtain ⟨k, hk, h3⟩ := h2 a ha
    exact ⟨_, succ_mem_omega (dbl_mem hk), by
      rw [hq' _ (succ_mem_omega (dbl_mem hk)), (hq k hk).2, h3]⟩

open Classical in
/-- A run in a closed set that follows a strategy and has given moves at the other places. -/
theorem exists_follows_of_closed {X σ E q : V} (hσ : ∀ s, s ∈ FinSeq X → app σ s ∈ X)
    (hq : IsFunc q omega X) : ∃ w, IsFunc w omega X ∧ Follows σ E w ∧
      ∀ n, n ∈ (omega : V) → n ∉ E → app w n = app q n := by
  obtain ⟨w, hw, h1⟩ := exists_play (M := X)
    (fun s => if dom s ∈ E then app σ s else app q (dom s)) (by prove_def) fun s hs => by
      split_ifs with h
      exacts [hσ s hs, hq.app_mem (mem_FinSeq_dom hs).1]
  have hd : ∀ k, k ∈ (omega : V) → dom (rst w k) = k := fun k hk =>
    (hw.rst fun z hz => isOrd_omega.trans hz hk).dom_eq
  exact ⟨w, hw, fun n hn hE => by rw [h1 n hn, hd n hn, ite_eq_left hE],
    fun n hn hE => by rw [h1 n hn, hd n hn, ite_eq_right hE]⟩

/-- The function of `FnL l` that sends `(k, s)` to `G(s)`. -/
theorem exists_mem_FnL {G : V → V} (hG : ∀ s, s ∈ FinSeq l → G s ∈ l)
    (hd : DT fun c : Fin 1 → V => G (c 0) := by prove_def) :
    ∃ F, F ∈ FnL l ∧ ∀ X, X ⊆ l → Cls F X → ∀ s, s ∈ FinSeq X → G s ∈ X := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hd.subst (t := fun _ => _) fun _ => hf
  have h1 : ∀ k s, k ∈ (omega : V) → s ∈ FinSeq l →
      app (lam (prod omega (FinSeq l)) fun p => G (psnd p)) (opair k s) = G s := fun k s hk hs => by
    rw [app_lam (opair_mem_prod.2 ⟨hk, hs⟩), psnd_opair]
  refine ⟨lam (prod omega (FinSeq l)) fun p => G (psnd p), mem_funcs.2 ((isFn_lam _).isFunc
    fun p hp => ?_), fun X hX hF s hs => ?_⟩
  · obtain ⟨k, s, hk, hs, rfl⟩ := mem_prod.1 hp
    rw [h1 k s hk hs]; exact hG s hs
  · exact h1 _ s empty_mem_omega (FinSeq_mono hX s hs) ▸ hF _ s empty_mem_omega hs

/-- **The dichotomy.** For a property `Q` of a set and an element of it, either there is an ordinal `α`
such that `Q(X, α)` holds for all full closed `X` with `α ∈ X`, or `Q(X, α)` fails for all full closed `X`
and all `α ∈ X`. -/
theorem lms_dich (h : AD V) (hD : DCon (Rl V)) (hθ : IsTheta θ) (hl : l ∈ θ) (h0 : ∃ a, a ∈ l)
    (hS : ∀ A : V, A ⊆ Rl V → SCS A) (hb : IsLms l b) {Q : V → V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    (∃ α F, α ∈ l ∧ F ∈ FnL l ∧ ∀ X, X ∈ Pc l → Full b X → Cls F X → α ∈ X → Q X α) ∨
      ∃ F, F ∈ FnL l ∧ ∀ X, X ∈ Pc l → Full b X → Cls F X → ∀ α, α ∈ X → ¬ Q X α := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  let B : V := sep (Rl V) fun y => ∃ g, g ∈ funcs omega l ∧ Full b (ran g) ∧ Q (ran g) (app g ∅) ∧
    y = cdL b g
  have hB : ∀ y, y ∈ B ↔ y ∈ Rl V ∧ ∃ g, g ∈ funcs omega l ∧ Full b (ran g) ∧
    Q (ran g) (app g ∅) ∧ y = cdL b g := fun y => mem_sep
  -- a run with a full range is won by the first player if and only if `Q` holds
  have key : ∀ w X α, X ∈ Pc l → Full b X → IsFunc w omega X → app w ∅ = α →
      (∀ a, a ∈ X → ∃ k, k ∈ (omega : V) ∧ app w k = a) →
        (w ∈ sep (funcs omega l) (fun p => app (lam (funcs omega l) (cdL b)) p ∈ B) ↔ Q X α) :=
      fun w X α hX hF hw hα hs => by
    have hwl : w ∈ funcs omega l := mem_funcs.2 (hw.isFn.isFunc fun i hi =>
      (mem_Pc.1 hX).1 _ (hw.app_mem hi))
    have hr : ran w = X := SetModel.ext fun a => (mem_ran_iff_of_isFunc hw).trans
      ⟨fun ⟨k, hk, h⟩ => h ▸ hw.app_mem hk, hs a⟩
    rw [mem_sep, app_lam hwl, hB]
    constructor
    · rintro ⟨-, -, g, hg, h1, h2, h3⟩
      have h4 := cdL_inj hb (mem_funcs.1 hwl) (mem_funcs.1 hg) (hr.symm ▸ hF) h1 h3
      rwa [← h4, hr, hα] at h2
    · exact fun h1 => ⟨hwl, cdL_mem _ _, w, hwl, hr.symm ▸ hF, by rwa [hr, hα], rfl⟩
  rcases h.isDet_of_scs hD hθ hl (.refl l) h0 (isCtsM_cdL hb) (hS B fun y hy => ((hB y).1 hy).1) evs
    with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · -- the first player wins
    obtain ⟨F, hF, h2⟩ := exists_mem_FnL (l := l) (G := app σ) fun s hs => hσ.app_mem hs
    refine .inl ⟨app σ ∅, F, hσ.app_mem (empty_mem_FinSeq _), hF, fun X hX hf hc hα => ?_⟩
    have hXl := (mem_Pc.1 hX).1
    obtain ⟨e, he, -, h3⟩ := exists_enum_Pc hX hα
    obtain ⟨q, hq⟩ := exists_interleave (V := V) (app e) (app e) (by prove_def) (by prove_def)
    have hq1 : ∀ m, m ∈ (omega : V) → app (lam omega (app q)) m = app q m := fun m hm => app_lam hm
    have hq' : IsFunc (lam omega (app q)) omega X := (isFn_lam _).isFunc fun m hm => by
      rw [hq1 m hm]
      obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
      exacts [(hq k hk).1 ▸ he.app_mem hk, (hq k hk).2 ▸ he.app_mem hk]
    obtain ⟨w, hw, h4, h5⟩ := exists_follows_of_closed (E := evs) (h2 X hXl hc) hq'
    have h6 := h1 w (hw.isFn.isFunc fun i hi => hXl _ (hw.app_mem hi)) h4
    refine (key w X _ hX hf hw ?_ fun a ha => ?_).1 h6
    · rw [h4 ∅ empty_mem_omega ((mem_evs_iff empty_mem_omega).2 ⟨∅, empty_mem_omega,
        dbl_empty.symm⟩), rst_empty]
    · obtain ⟨k, hk, h7⟩ := h3 a ha
      have h8 := succ_mem_omega (dbl_mem hk)
      exact ⟨_, h8, by rw [h5 _ h8 (succ_dbl_notMem_evs hk), hq1 _ h8, (hq k hk).2, h7]⟩
  · -- the second player wins
    obtain ⟨F, hF, h2⟩ := exists_mem_FnL (l := l) (G := app σ) fun s hs => hσ.app_mem hs
    refine .inr ⟨F, hF, fun X hX hf hc α hα hQX => ?_⟩
    have hXl := (mem_Pc.1 hX).1
    obtain ⟨e, he, h30, h3⟩ := exists_enum_Pc hX hα
    obtain ⟨q, hq⟩ := exists_interleave (V := V) (app e) (app e) (by prove_def) (by prove_def)
    have hq1 : ∀ m, m ∈ (omega : V) → app (lam omega (app q)) m = app q m := fun m hm => app_lam hm
    have hq' : IsFunc (lam omega (app q)) omega X := (isFn_lam _).isFunc fun m hm => by
      rw [hq1 m hm]
      obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
      exacts [(hq k hk).1 ▸ he.app_mem hk, (hq k hk).2 ▸ he.app_mem hk]
    obtain ⟨w, hw, h4, h5⟩ := exists_follows_of_closed (E := omega \ evs) (h2 X hXl hc) hq'
    have h6 := h1 w (hw.isFn.isFunc fun i hi => hXl _ (hw.app_mem hi)) h4
    have h9 : ∀ k, k ∈ (omega : V) → app w (dbl k) = app e k := fun k hk => by
      have h8 := dbl_mem hk
      rw [h5 _ h8 fun h => (mem_sdiff.1 h).2 ((mem_evs_iff h8).2 ⟨k, hk, rfl⟩), hq1 _ h8, (hq k hk).1]
    refine (mem_sdiff.1 h6).2 ((key w X α hX hf hw ?_ fun a ha => ?_).2 hQX)
    · rw [← dbl_empty, h9 _ empty_mem_omega, h30]
    · obtain ⟨k, hk, h7⟩ := h3 a ha
      exact ⟨_, dbl_mem hk, (h9 k hk).trans h7⟩

end Dichotomy

/-! ### The measure -/

/-- The hypotheses under which `Lg l` is a normal fine measure. -/
structure LgHyp (l : V) : Prop where
  ad : AD V
  dc : DCon (Rl V)
  scs : ∀ A : V, A ⊆ Rl V → SCS A
  lt : ∃ θ : V, IsTheta θ ∧ l ∈ θ
  ne : ∃ a, a ∈ l
  lms : ∃ b, IsLms l b

section Measure

variable {l b : V} {P Q : V → Prop}

theorem LgHyp.isImR (h : LgHyp l) : IsImR l :=
  let ⟨_, hθ, hl⟩ := h.lt
  let ⟨a, ha⟩ := h.ne
  hθ.isImR hl fun h0 => notMem_empty a (h0 ▸ ha)

theorem LgHyp.dcon_funcs (h : LgHyp l) : DCon (FinSeq (funcs omega l)) :=
  (isImR_funcs_omega h.dc.ccRl h.isImR).FinSeq.dcon h.dc

/-- The set of the functions `F` is an image of the reals. -/
theorem LgHyp.isImR_FnL (h : LgHyp l) : IsImR (FnL l) := by
  obtain ⟨θ, hθ, hl⟩ := h.lt
  obtain ⟨a, ha⟩ := h.ne
  have hκ : l ∪ omega ∈ θ := hθ.isOrd.union_mem hl hθ.omega_mem
  have hm : ∀ s, s ∈ FinSeq l → s ∈ FinSeq (l ∪ omega) :=
    FinSeq_mono fun z hz => mem_union.2 (.inl hz)
  refine ((h.ad.isImR_power_FinSeq_prod hθ hκ hl).power_of_leC (S := prod (prod omega (FinSeq l)) l)
    (leC_of (F := fun p => opair (snoc (psnd (pfst p)) (pfst (pfst p))) (psnd p))
      (fun p hp => ?_) fun p p' hp hp' he => ?_)).of_subset
        (fun F hF => mem_power.2 (mem_funcs.1 hF).1)
    ⟨lam (prod omega (FinSeq l)) fun _ => a, mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by
      rwa [app_lam hs])⟩
  · obtain ⟨z, c, hz, hc, rfl⟩ := mem_prod.1 hp
    obtain ⟨k, s, hk, hs, rfl⟩ := mem_prod.1 hz
    rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair]
    exact opair_mem_prod.2 ⟨snoc_mem_FinSeq (hm s hs) (mem_union.2 (.inr hk)), hc⟩
  · obtain ⟨z, c, hz, hc, rfl⟩ := mem_prod.1 hp
    obtain ⟨k, s, hk, hs, rfl⟩ := mem_prod.1 hz
    obtain ⟨z', c', hz', hc', rfl⟩ := mem_prod.1 hp'
    obtain ⟨k', s', hk', hs', rfl⟩ := mem_prod.1 hz'
    rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair, pfst_opair, psnd_opair, pfst_opair,
      psnd_opair] at he
    obtain ⟨h1, rfl⟩ := opair_inj.1 he
    obtain ⟨rfl, rfl⟩ := snoc_inj (hm s hs) (hm s' hs') (mem_union.2 (.inr hk))
      (mem_union.2 (.inr hk')) h1
    rfl

/-- Closure under countably many functions of `FnL l` is closure under one. -/
theorem exists_FnL_all (h0 : ∃ a, a ∈ l) {H : V} (hH : ∀ n, n ∈ (omega : V) → app H n ∈ FnL l) :
    ∃ F, F ∈ FnL l ∧ ∀ X, X ⊆ l → Cls F X → ∀ n, n ∈ (omega : V) → Cls (app H n) X := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨F, hF, h1⟩ := exists_fn_of_unique (R := fun p y =>
      (∃ n k s, n ∈ (omega : V) ∧ k ∈ (omega : V) ∧ s ∈ FinSeq l ∧ p = opair (pr n k) s ∧
        y = app (app H n) (opair k s)) ∨
        (¬ ∃ n k s, n ∈ (omega : V) ∧ k ∈ (omega : V) ∧ s ∈ FinSeq l ∧ p = opair (pr n k) s) ∧ y = a)
    (prod omega (FinSeq l)) (fun p _ => by
      by_cases h : ∃ n k s, n ∈ (omega : V) ∧ k ∈ (omega : V) ∧ s ∈ FinSeq l ∧ p = opair (pr n k) s
      · obtain ⟨n, k, s, hn, hk, hs, h⟩ := h; exact ⟨_, .inl ⟨n, k, s, hn, hk, hs, h, rfl⟩⟩
      · exact ⟨a, .inr ⟨h, rfl⟩⟩) (by
      rintro p - y z (⟨n, k, s, hn, hk, hs, rfl, rfl⟩ | ⟨h3, rfl⟩)
        (⟨n', k', s', hn', hk', hs', h4, rfl⟩ | ⟨h4, rfl⟩)
      · obtain ⟨h5, rfl⟩ := opair_inj.1 h4
        obtain ⟨rfl, rfl⟩ := pr_inj hn hk hn' hk' h5
        rfl
      · exact (h4 ⟨n, k, s, hn, hk, hs, rfl⟩).elim
      · exact (h3 ⟨n', k', s', hn', hk', hs', h4⟩).elim
      · rfl)
  refine ⟨F, mem_funcs.2 (hF.isFunc fun p hp => ?_), fun X hX hc n hn k s hk hs => ?_⟩
  · rcases h1 p hp with ⟨n, k, s, hn, hk, hs, -, h4⟩ | ⟨-, h4⟩
    exacts [h4 ▸ (mem_funcs.1 (hH n hn)).app_mem (opair_mem_prod.2 ⟨hk, hs⟩), h4 ▸ ha]
  · have hs' := FinSeq_mono hX s hs
    rcases h1 _ (opair_mem_prod.2 ⟨pr_mem hn hk, hs'⟩) with ⟨n', k', s', hn', hk', -, h4, h5⟩ | ⟨h4, -⟩
    · obtain ⟨h6, rfl⟩ := opair_inj.1 h4
      obtain ⟨rfl, rfl⟩ := pr_inj hn hk hn' hk' h6
      exact h5 ▸ hc _ s (pr_mem hn hk) hs
    · exact (h4 ⟨n, k, s, hn, hk, hs', rfl⟩).elim

/-- Two functions of `FnL l` and two elements of `l` are combined in one function. -/
theorem exists_FnL_two (h0 : ∃ a, a ∈ l) {F G : V} (hF : F ∈ FnL l) (hG : G ∈ FnL l) :
    ∃ F', F' ∈ FnL l ∧ ∀ X, X ⊆ l → Cls F' X → Cls F X ∧ Cls G X := by
  obtain ⟨H, hH⟩ := exists_interleave (V := V) (fun _ => F) (fun _ => G) (by prove_def) (by prove_def)
  obtain ⟨F', hF', h1⟩ := exists_FnL_all h0 (H := H) fun n hn => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
    exacts [(hH k hk).1 ▸ hF, (hH k hk).2 ▸ hG]
  exact ⟨F', hF', fun X hX hc => ⟨(hH _ empty_mem_omega).1 ▸ h1 X hX hc _ (dbl_mem empty_mem_omega),
    (hH _ empty_mem_omega).2 ▸ h1 X hX hc _ (succ_mem_omega (dbl_mem empty_mem_omega))⟩⟩

/-- A function of `FnL l` whose closed sets contain a given element. -/
theorem exists_FnL_mem {α : V} (hα : α ∈ l) :
    ∃ F, F ∈ FnL l ∧ ∀ X, X ⊆ l → Cls F X → α ∈ X := by
  obtain ⟨F, hF, h1⟩ := exists_mem_FnL (l := l) (G := fun _ => α) fun _ _ => hα
  exact ⟨F, hF, fun X hX hc => h1 X hX hc ∅ (empty_mem_FinSeq _)⟩

/-- Two sets of measure one have a common element. -/
theorem Lg.exists₂ (h : LgHyp l) (hP : Lg l P) (hQ : Lg l Q) : ∃ X, X ∈ Pc l ∧ P X ∧ Q X := by
  obtain ⟨b, F, hb, hF, h1⟩ := hP
  obtain ⟨b', F', hb', hF', h2⟩ := hQ
  obtain ⟨B, hB⟩ := exists_interleave (V := V) (fun _ => b) (fun _ => b') (by prove_def) (by prove_def)
  obtain ⟨H, hH⟩ := exists_interleave (V := V) (fun _ => F) (fun _ => F') (by prove_def) (by prove_def)
  obtain ⟨X, hX, h3⟩ := exists_full_Pc h.dcon_funcs h.ne (B := B) (H := H) (fun n hn => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
    exacts [(hB k hk).1 ▸ hb, (hB k hk).2 ▸ hb']) fun n hn => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
    exacts [(hH k hk).1 ▸ hF, (hH k hk).2 ▸ hF']
  have h4 := h3 _ (dbl_mem empty_mem_omega)
  have h5 := h3 _ (succ_mem_omega (dbl_mem empty_mem_omega))
  rw [(hB _ empty_mem_omega).1, (hH _ empty_mem_omega).1] at h4
  rw [(hB _ empty_mem_omega).2, (hH _ empty_mem_omega).2] at h5
  exact ⟨X, hX, h1 X hX h4.1 h4.2, h2 X hX h5.1 h5.2⟩

theorem Lg.exists (h : LgHyp l) (hP : Lg l P) : ∃ X, X ∈ Pc l ∧ P X :=
  let ⟨X, hX, h1, _⟩ := hP.exists₂ h hP; ⟨X, hX, h1⟩

theorem Lg.mono (hP : Lg l P) (hPQ : ∀ X, X ∈ Pc l → P X → Q X) : Lg l Q :=
  let ⟨b, F, hb, hF, h⟩ := hP; ⟨b, F, hb, hF, fun X hX h1 h2 => hPQ X hX (h X hX h1 h2)⟩

theorem Lg.not (h : LgHyp l) (hP : Lg l P) (hP' : Lg l fun X => ¬ P X) : False :=
  let ⟨_, _, h1, h2⟩ := hP.exists₂ h hP'; h2 h1

/-- The measure does not depend on the system. -/
theorem lg_iff (h : LgHyp l) (hb : IsLms l b)
    (hd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    Lg l P ↔ ∃ F, F ∈ FnL l ∧ ∀ X, X ∈ Pc l → Full b X → Cls F X → P X := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    hd.subst (t := fun _ => _) fun _ => hf
  refine ⟨fun hP => ?_, fun ⟨F, hF, h1⟩ => ⟨b, F, hb, hF, h1⟩⟩
  obtain ⟨θ, hθ, hl⟩ := h.lt
  rcases lms_dich h.ad h.dc hθ hl h.ne h.scs hb (Q := fun X _ => P X) with
    ⟨α, F, hα, hF, h1⟩ | ⟨F, hF, h1⟩
  · obtain ⟨G, hG, h2⟩ := exists_FnL_mem hα
    obtain ⟨F', hF', h3⟩ := exists_FnL_two h.ne hF hG
    refine ⟨F', hF', fun X hX hf hc => ?_⟩
    have hXl := (mem_Pc.1 hX).1
    exact h1 X hX hf (h3 X hXl hc).1 (h2 X hXl (h3 X hXl hc).2)
  · refine (hP.not h ⟨b, F, hb, hF, fun X hX hf hc => ?_⟩).elim
    obtain ⟨a, ha⟩ := (mem_Pc.1 hX).2.2
    exact h1 X hX hf hc a ha

/-- **The measure is an ultrafilter.** -/
theorem Lg.dich (h : LgHyp l) (hd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    Lg l P ∨ Lg l fun X => ¬ P X := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    hd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨θ, hθ, hl⟩ := h.lt
  obtain ⟨b, hb⟩ := h.lms
  rcases lms_dich h.ad h.dc hθ hl h.ne h.scs hb (Q := fun X _ => P X) with
    ⟨α, F, hα, hF, h1⟩ | ⟨F, hF, h1⟩
  · obtain ⟨G, hG, h2⟩ := exists_FnL_mem hα
    obtain ⟨F', hF', h3⟩ := exists_FnL_two h.ne hF hG
    refine .inl ⟨b, F', hb, hF', fun X hX hf hc => ?_⟩
    have hXl := (mem_Pc.1 hX).1
    exact h1 X hX hf (h3 X hXl hc).1 (h2 X hXl (h3 X hXl hc).2)
  · refine .inr ⟨b, F, hb, hF, fun X hX hf hc => ?_⟩
    obtain ⟨a, ha⟩ := (mem_Pc.1 hX).2.2
    exact h1 X hX hf hc a ha

/-- **The measure is countably complete.** -/
theorem Lg.all (h : LgHyp l) {P : V → V → Prop} (hP : ∀ n, n ∈ (omega : V) → Lg l (P n))
    (hd : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    Lg l fun X => ∀ n, n ∈ (omega : V) → P n X := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  obtain ⟨b, hb⟩ := h.lms
  obtain ⟨H, hH, h1⟩ := ((isImR_omega.prod h.isImR_FnL).dcon h.dc).exists_omega
    (P := fun n F => ∀ X, X ∈ Pc l → Full b X → Cls F X → P n X) fun n hn =>
      (lg_iff h hb (P := P n) (by prove_def)).1 (hP n hn)
  obtain ⟨F, hF, h2⟩ := exists_FnL_all h.ne fun n hn => hH.app_mem hn
  exact ⟨b, F, hb, hF, fun X hX hf hc n hn => h1 n hn X hX hf (h2 X (mem_Pc.1 hX).1 hc n hn)⟩

theorem Lg.and (h : LgHyp l) (hP : Lg l P) (hQ : Lg l Q)
    (hdP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hdQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : Lg l fun X => P X ∧ Q X := by
  obtain ⟨b, hb⟩ := h.lms
  obtain ⟨F, hF, h1⟩ := (lg_iff h hb hdP).1 hP
  obtain ⟨G, hG, h2⟩ := (lg_iff h hb hdQ).1 hQ
  obtain ⟨F', hF', h3⟩ := exists_FnL_two h.ne hF hG
  refine ⟨b, F', hb, hF', fun X hX hf hc => ?_⟩
  have h4 := h3 X (mem_Pc.1 hX).1 hc
  exact ⟨h1 X hX hf h4.1, h2 X hX hf h4.2⟩

theorem Lg.of_forall (h : LgHyp l) (hP : ∀ X, X ∈ Pc l → P X) : Lg l P := by
  obtain ⟨b, hb⟩ := h.lms
  obtain ⟨a, ha⟩ := h.ne
  obtain ⟨F, hF, -⟩ := exists_FnL_mem ha
  exact ⟨b, F, hb, hF, fun X hX _ _ => hP X hX⟩

/-- **The measure is fine.** -/
theorem Lg.mem (h : LgHyp l) {α : V} (hα : α ∈ l) : Lg l fun X => α ∈ X := by
  obtain ⟨b, hb⟩ := h.lms
  obtain ⟨F, hF, h1⟩ := exists_FnL_mem hα
  exact ⟨b, F, hb, hF, fun X hX _ hc => h1 X (mem_Pc.1 hX).1 hc⟩

/-- Almost all sets are closed under a function on the finite sequences. -/
theorem Lg.closed (h : LgHyp l) {G : V → V} (hG : ∀ s, s ∈ FinSeq l → G s ∈ l)
    (hd : DT fun c : Fin 1 → V => G (c 0) := by prove_def) :
    Lg l fun X => ∀ s, s ∈ FinSeq X → G s ∈ X := by
  obtain ⟨b, hb⟩ := h.lms
  obtain ⟨F, hF, h1⟩ := exists_mem_FnL hG hd
  exact ⟨b, F, hb, hF, fun X hX _ hc => h1 X (mem_Pc.1 hX).1 hc⟩

/-- **The measure is normal.** -/
theorem Lg.const (h : LgHyp l) {Q : V → V → Prop} (hP : Lg l fun X => ∃ α, α ∈ X ∧ Q X α)
    (hd : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    ∃ α, α ∈ l ∧ Lg l fun X => Q X α := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hd hf hg
  obtain ⟨θ, hθ, hl⟩ := h.lt
  obtain ⟨b, hb⟩ := h.lms
  rcases lms_dich h.ad h.dc hθ hl h.ne h.scs hb (Q := Q) with ⟨α, F, hα, hF, h1⟩ | ⟨F, hF, h1⟩
  · obtain ⟨G, hG, h2⟩ := exists_FnL_mem hα
    obtain ⟨F', hF', h3⟩ := exists_FnL_two h.ne hF hG
    refine ⟨α, hα, b, F', hb, hF', fun X hX hf hc => ?_⟩
    have hXl := (mem_Pc.1 hX).1
    exact h1 X hX hf (h3 X hXl hc).1 (h2 X hXl (h3 X hXl hc).2)
  · exact (hP.not h ⟨b, F, hb, hF, fun X hX hf hc ⟨α, hα, h2⟩ => h1 X hX hf hc α hα h2⟩).elim

end Measure

/-! ### Systems of leftmost branches -/

section Exists

variable {θ γ : V}

/-- For an ordinal `γ < Θ` some set of reals has no tree on `ω × γ`. -/
theorem exists_not_isSus (h : AD V) (hθ : IsTheta θ) (hγ : γ ∈ θ) :
    ∃ E : V, E ⊆ Rl V ∧ ¬ IsSus γ E := by
  by_contra hcon
  push Not at hcon
  have h2 : IsImR (power (prod (FinSeq (omega : V)) (FinSeq γ))) := by
    have h1 : γ ∪ omega ∈ θ := hθ.isOrd.union_mem hγ hθ.omega_mem
    have hO := hθ.isOrd.mem h1
    have hω : (omega : V) ⊆ γ ∪ omega := fun z hz => mem_union.2 (.inr hz)
    have hc := FinSeq_leC_ord hO hω
    exact (h.isImR_power_prod hO hω (hθ.isImR h1 fun h0 =>
      notMem_empty ∅ (h0 ▸ hω _ empty_mem_omega))).power_of_leC (prod_leC
        ((leC_of_subset (FinSeq_mono hω)).trans hc)
        ((leC_of_subset (FinSeq_mono fun z hz => mem_union.2 (.inl hz))).trans hc))
  refine not_isImR_power_Rl (V := V) (h2.image (F := fun T => proj T γ)
    (fun T _ => mem_power.2 fun x hx => ((mem_sep).1 hx).1) fun E hE => ?_)
  obtain ⟨T, hT, h3⟩ := hcon E (mem_power.1 hE)
  refine ⟨T, mem_power.2 fun z hz => ?_, h3.symm⟩
  obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 z hz
  exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩⟩

/-- **Systems of leftmost branches.** If every set of reals is Suslin, then there are such systems for
arbitrarily large ordinals below `Θ`. -/
theorem exists_isLms (h : AD V) (hS : ∀ A : V, A ⊆ Rl V → IsSuslin A) (hθ : IsTheta θ)
    (hγ : γ ∈ θ) : ∃ l b, l ∈ θ ∧ γ ⊆ l ∧ IsLms l b := by
  have hγ' : γ ∪ omega ∈ θ := hθ.isOrd.union_mem hγ hθ.omega_mem
  obtain ⟨E, hE, hE'⟩ := exists_not_isSus h hθ hγ'
  obtain ⟨κ, T, hκ, -, hT, rfl⟩ := (hS E hE).exists_tree_lt_theta hθ
  have hκO := hθ.isOrd.mem hκ
  have hsub : ∀ {j}, j ∈ (omega : V) → j ⊆ (omega : V) := fun hj z hz => isOrd_omega.trans hz hj
  have hlm : ∀ x, x ∈ proj T κ → IsLeftmost T κ x (lmb T κ x) := fun x hx => isLeftmost_lmb hκO hx
  -- the ordinals that occur in the leftmost branches
  let O : V := sep κ fun α => ∃ x k, x ∈ proj T κ ∧ k ∈ (omega : V) ∧ app (lmb T κ x) k = α
  have hO : ∀ α, α ∈ O ↔ ∃ x k, x ∈ proj T κ ∧ k ∈ (omega : V) ∧ app (lmb T κ x) k = α := fun α =>
    (mem_sep).trans (and_iff_right_of_imp fun ⟨x, k, hx, hk, h⟩ => h ▸ (hlm x hx).1.1.app_mem hk)
  have hOκ : O ⊆ κ := fun α hα => ((mem_sep).1 hα).1
  have hOO : ∀ α, α ∈ O → IsOrd α := fun α hα => hκO.mem (hOκ α hα)
  have hext := isExt_of_isOrd hOO
  have hlO : IsOrd (col O O) := isOrd_otp hOO
  let b : V := lam (proj T κ) fun x => lam omega fun k => col O (app (lmb T κ x) k)
  have hdb : dom b = proj T κ := (isFn_lam _).dom_eq
  have hb : ∀ x k, x ∈ proj T κ → k ∈ (omega : V) → app (app b x) k = col O (app (lmb T κ x) k) :=
    fun x k hx hk => by rw [show app b x = _ from app_lam hx, app_lam hk]
  have hbO : ∀ x k, x ∈ proj T κ → k ∈ (omega : V) → app (lmb T κ x) k ∈ O := fun x k hx hk =>
    (hO _).2 ⟨x, k, hx, hk, rfl⟩
  have hbf : ∀ x, x ∈ proj T κ → IsFunc (app b x) omega (col O O) := fun x hx => by
    rw [show app b x = _ from app_lam hx]
    exact (isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]; exact col_mem_col (hbO x k hx hk) (hbO x k hx hk)
  -- a sequence with initial segments in the tree of `b` gives a branch of `T`
  have key : ∀ {Y x y : V}, x ∈ Rl V → IsFunc y omega Y → (∀ k, k ∈ (omega : V) →
      ∃ x', x' ∈ proj T κ ∧ rst x' k = rst x k ∧ rst (app b x') k = rst y k) →
        ∃ c, IsBranch T κ x c ∧ ∀ k, k ∈ (omega : V) → app c k ∈ O ∧ col O (app c k) = app y k :=
      fun {Y x y} hx hy h1 => by
    obtain ⟨c, hc, h2⟩ := exists_fn_of_unique (R := fun k α => α ∈ O ∧ col O α = app y k) (omega : V)
      (fun k hk => by
        obtain ⟨x', hx', -, h3⟩ := h1 _ (succ_mem_omega hk)
        have h4 := (rst_eq_rst_iff (hbf x' hx') hy (succ_mem_omega hk)).1 h3 k (mem_succ.2 (.inr rfl))
        exact ⟨_, hbO x' k hx' hk, by rw [← h4, hb x' k hx' hk]⟩)
      fun k _ α β hα hβ => hext.col_inj hα.1 hβ.1 (hα.2.trans hβ.2.symm)
    have hcf : IsFunc c omega κ := hc.isFunc fun k hk => hOκ _ (h2 k hk).1
    refine ⟨c, ⟨hcf, fun k hk => ?_⟩, h2⟩
    obtain ⟨x', hx', h3, h4⟩ := h1 k hk
    have h5 : rst (lmb T κ x') k = rst c k :=
      (rst_eq_rst_iff (hlm x' hx').1.1 hcf hk).2 fun i hi => by
        have hi' := hsub hk i hi
        refine hext.col_inj (hbO x' i hx' hi') (h2 i hi').1 ?_
        rw [(h2 i hi').2, ← hb x' i hx' hi', (rst_eq_rst_iff (hbf x' hx') hy hk).1 h4 i hi]
    rw [← h3, ← h5]
    exact (hlm x' hx').1.2 k hk
  have hne : ∃ α, α ∈ O := by
    by_contra hO0
    push Not at hO0
    refine hE' ⟨∅, ⟨fun z hz => (notMem_empty z hz).elim, fun s t n hz => (notMem_empty _ hz).elim⟩,
      SetModel.ext fun x => ⟨fun hx => (hO0 _ (hbO x ∅ hx empty_mem_omega)).elim, fun hx => ?_⟩⟩
    obtain ⟨-, y, hy⟩ := mem_proj.1 hx
    exact (notMem_empty _ (hy.2 ∅ empty_mem_omega)).elim
  have hlθ : col O O ∈ θ := by
    obtain ⟨α, hα⟩ := hne
    refine hθ.mem_of_isImR hlO (((hθ.isImR hκ fun h0 =>
      notMem_empty α (h0 ▸ hOκ α hα)).of_subset hOκ ⟨α, hα⟩).image (F := col O)
        (fun β hβ => col_mem_col hβ hβ) fun z hz => ?_)
    obtain ⟨β, hβ, -, rfl⟩ := mem_col.1 hz
    exact ⟨β, hβ, rfl⟩
  refine ⟨col O O, b, hlθ, ?_, ?_, ?_, ?_, ?_⟩
  · -- otherwise the projection of `T` has a tree on `ω × (γ ∪ ω)`
    refine ((hlO.mem_or_subset (hθ.isOrd.mem hγ)).resolve_left fun h1 => hE' ?_)
    have h2 : col O O ⊆ γ ∪ omega := fun z hz =>
      mem_union.2 (.inl ((hθ.isOrd.mem hγ).trans hz h1))
    have hbf' : ∀ x, x ∈ proj T κ → IsFunc (app b x) omega (γ ∪ omega) := fun x hx =>
      (hbf x hx).isFn.isFunc fun k hk => h2 _ ((hbf x hx).app_mem hk)
    let T' : V := sep (prod (FinSeq omega) (FinSeq (γ ∪ omega))) fun z => ∃ x k, x ∈ proj T κ ∧
      k ∈ (omega : V) ∧ z = opair (rst x k) (rst (app b x) k)
    have hT' : ∀ z, z ∈ T' ↔ ∃ x k, x ∈ proj T κ ∧
        k ∈ (omega : V) ∧ z = opair (rst x k) (rst (app b x) k) := fun z =>
      (mem_sep).trans (and_iff_right_of_imp fun ⟨x, k, hx, hk, h⟩ => h ▸ opair_mem_prod.2
        ⟨(mem_Rl.1 (hE x hx)).rst_mem_FinSeq hk, (hbf' x hx).rst_mem_FinSeq hk⟩)
    refine ⟨T', ⟨fun z hz => ?_, fun s t n hz hn => ?_⟩, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨x, k, hx, hk, rfl⟩ := (hT' z).1 hz
      exact ⟨k, hk, _, _, (mem_Rl.1 (hE x hx)).rst (hsub hk), (hbf' x hx).rst (hsub hk), rfl⟩
    · obtain ⟨x, k, hx, hk, h3⟩ := (hT' _).1 hz
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
      rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hk) with h4 | h4
      · have h5 := (isOrd_of_mem_omega hk).1 n h4
        exact (hT' _).2 ⟨x, n, hx, hn, by rw [rst_rst h5, rst_rst h5]⟩
      · refine (hT' _).2 ⟨x, k, hx, hk, ?_⟩
        rw [rst_eq_self_of_subset ((mem_Rl.1 (hE x hx)).rst_mem_FinSeq hk)
            (by rw [((mem_Rl.1 (hE x hx)).rst (hsub hk)).dom_eq]; exact h4),
          rst_eq_self_of_subset ((hbf x hx).rst_mem_FinSeq hk)
            (by rw [((hbf x hx).rst (hsub hk)).dom_eq]; exact h4)]
    · exact mem_proj.2 ⟨mem_Rl.1 (hE x hx), _, hbf' x hx, fun k hk => (hT' _).2 ⟨x, k, hx, hk, rfl⟩⟩
    · obtain ⟨hxR, y, hy, h3⟩ := mem_proj.1 hx
      obtain ⟨c, hc, -⟩ := key (mem_Rl.2 hxR) hy fun k hk => by
        obtain ⟨x', k', hx', hk', h4⟩ := (hT' _).1 (h3 k hk)
        obtain ⟨h5, h6⟩ := opair_inj.1 h4
        have h7 : k = k' := by
          rw [← (hxR.rst (hsub hk)).dom_eq, h5, ((mem_Rl.1 (hE x' hx')).rst (hsub hk')).dom_eq]
        exact ⟨x', hx', by rw [h7, ← h5, h7], by rw [h7, ← h6, h7]⟩
      exact mem_proj.2 ⟨hxR, c, hc⟩
  · exact hdb ▸ (isFn_lam _).isFunc fun x hx => mem_funcs.2 (hbf x hx)
  · rw [hdb]; exact hE
  · intro x hx c hc h1 k hk h2
    rw [hdb] at hx h1
    have hc := mem_funcs.1 hc
    obtain ⟨c', hc', h3⟩ := key (hE x hx) hc h1
    have h4 : rst (lmb T κ x) k = rst c' k := (rst_eq_rst_iff (hlm x hx).1.1 hc'.1 hk).2 fun i hi => by
      have hi' := hsub hk i hi
      refine hext.col_inj (hbO x i hx hi') (h3 i hi').1 ?_
      rw [(h3 i hi').2, ← hb x i hx hi', (rst_eq_rst_iff hc (hbf x hx) hk).1 h2 i hi]
    have h5 := (hlm x hx).2 c' hc' k hk h4
    rw [hb x k hx hk, ← (h3 k hk).2]
    have h6 := hbO x k hx hk
    refine ((hlO.mem (col_mem_col (h3 k hk).1 (h3 k hk).1)).not_mem_iff
      (hlO.mem (col_mem_col h6 h6))).1 fun h7 => ?_
    exact mem_irrefl _ (h5 _ ((hext.col_mem_iff (h3 k hk).1).1 h7))
  · intro α hα
    obtain ⟨β, hβ, -, rfl⟩ := mem_col.1 hα
    obtain ⟨x, k, hx, hk, h1⟩ := (hO β).1 hβ
    exact ⟨x, hdb.symm ▸ hx, k, hk, by rw [hb x k hx hk, h1]⟩

end Exists

end DerivedModel
