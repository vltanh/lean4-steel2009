module

public import DerivedModel.Section8.Lemma8_2Counterexample
public import DerivedModel.Section8.Lemma8_3Scale
public import DerivedModel.Section9.Lemma9_4

/-!
# Lemma 8.2 for `Σ²₁(A)` with real parameters

J. R. Steel, *The derived model theorem*, does not define the pointclass `Σ²₁(A)` of Lemma 8.2. The
statement and the proof suggest the lightface one. This file shows that the statement of the lemma
for Suslin and co-Suslin sets `A` also fails with real parameters, in every model of `AD` and
dependent choice for the reals in which all sets of reals are Suslin.

* `IsSigma21R A r U`: the set `U` of reals is `Σ²₁(A)` with the real `r` as a parameter.
* `nOD W`: the set of the codes of the pairs `(x, y)` of reals with `y` not ordinal definable from
  `x`. It is ordinal definable, so a set that is ordinal definable from it and a real `r` is ordinal
  definable from `r`.
* `IsUnifOf A B`: `B` is the graph of a function on the reals, and it is contained in `A`. The
  collection of these sets `B` is `Σ²₁(A)` (`sigma21Coll_isUnifOf`).
* `not_scaleProperty_real_parameters`: the two conclusions of the lemma fail for `nOD W`.

For the lightface pointclass, G. Goldberg and D. Hathaway refute conclusion (2) under
`ZF + AD⁺ + AD_ℝ + DC`, with the set `ℝ \ HOD` and the collection of its scales, and
`not_scaleProperty_countable` refutes both conclusions with a countable set, under `AD` and
dependent choice for the reals.

## References

* G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD*, arXiv 2505.01393v3, Remark
  6.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The set `U` of reals is `Σ²₁(A)` with the real parameter `r`. -/
def IsSigma21R (A r U : W) : Prop := ∃ φ : (LP 2).BoundedFormula Empty 2,
  ∀ x, x ∈ U ↔ x ∈ Rl W ∧ ∃ B, B ⊆ Rl W ∧ HCSatR ![A, B] φ ![x, r]

/-- A set that is `Σ²₁(A)` with the parameter `r` is ordinal definable from `A` and `r`. -/
theorem IsSigma21R.isOD {A r U : W} (hr : r ∈ Rl W) (h : IsSigma21R A r U) :
    IsOD (opair A r) U := by
  obtain ⟨φ, h⟩ := h
  have hφ : UP fun M (c : Fin 4 → M) => hcT ![c 0, c 3] φ ![c 2, c 1] :=
    (UP.hcT φ (P := ![fun _ c => c 0, fun _ c => c 3]) (t := ![fun _ c => c 2, fun _ c => c 1])
      (fun i => by fin_cases i <;> exact .var _) (fun i => by fin_cases i <;> exact .var _)).congr
      fun M c => by
        rw [show (fun i => (![fun _ c => c 0, fun _ c => c 3] : Fin 2 → ∀ M : ZModel.{u},
          (Fin 4 → M) → M) i M c) = ![c 0, c 3] from funext fun i => by fin_cases i <;> rfl,
          show (fun i => (![fun _ c => c 2, fun _ c => c 1] : Fin 2 → ∀ M : ZModel.{u},
            (Fin 4 → M) → M) i M c) = ![c 2, c 1] from funext fun i => by fin_cases i <;> rfl]
  have h1 := IsOD.op₂ (P := opair A r)
    (F := fun M A r => sep (Rl M) fun x => ∃ B, B ⊆ Rl M ∧ hcT ![A, B] φ ![x, r])
    (by
      refine UT.sep (by prove_up)
        (P := fun M (c : Fin 2 → M) x => ∃ B, B ⊆ Rl M ∧ hcT ![c 0, B] φ ![x, c 1])
        (UP.ex (P := fun M (c : Fin 3 → M) B =>
          B ⊆ Rl M ∧ hcT ![Fin.init c 0, B] φ ![c 2, Fin.init c 1]) (UP.and (by prove_up) ?_))
      exact hφ) (.of_opair_left (.self A)) (.of_opair_right (.self r))
  have hd : DP fun c : Fin 1 → W => ∃ B, B ⊆ Rl W ∧ hcT ![A, B] φ ![c 0, r] :=
    DP.ex (P := fun (c : Fin 1 → W) B => B ⊆ Rl W ∧ hcT ![A, B] φ ![c 0, r])
      (DP.and (by prove_def) ((hφ.dp ⟨W⟩).subst
        (t := ![fun _ => A, fun _ => r, fun c => c 0, fun c => c 1]) fun i => by
          fin_cases i <;> [exact .const _; exact .const _; exact .var _; exact .var _]))
  rwa [show sep (Rl W) (fun x => ∃ B, B ⊆ Rl W ∧ hcT ![A, B] φ ![x, r]) = U from
    SetModel.ext fun x => by
      rw [mem_sep hd, h]
      refine and_congr_right fun hx => exists_congr fun B => and_congr_right fun _ => ?_
      rw [hcSatR_iff]
      exact (and_iff_right fun i => by
        fin_cases i; exacts [isHC_of_real hx, isHC_of_real hr]).symm] at h1

/-- The set `B` of reals is contained in `A`, and it is the set of the codes of the pairs in the
graph of a function from the reals to the reals. -/
def IsUnifOf (A B : W) : Prop := B ⊆ Rl W ∧ B ⊆ A ∧ ∀ x, x ∈ Rl W → ∃ y, y ∈ Rl W ∧ jn x y ∈ B ∧
  ∀ y', y' ∈ Rl W → jn x y' ∈ B → y' = y

/-- The collection of the graphs of functions that are contained in `A` is `Σ²₁(A)`. -/
theorem sigma21Coll_isUnifOf (A : W) : Sigma21Coll A (IsUnifOf A) := by
  obtain ⟨ψ, hψ⟩ : UR.{u} fun A E (c : Fin 1 → A) => ∃ y, y ∈ Rl A ∧ jn (c 0) y ∈ E ∧
    ∀ y', y' ∈ Rl A → jn (c 0) y' ∈ E → y' = y := by prove_ur
  obtain ⟨φ, hφ⟩ : HP.{u} fun M (E : Fin 3 → M) (_ : Fin 0 → HC M) =>
      (∀ w : HC M, w.1 ∈ E 1 → w.1 ∈ E 0) ∧ ∃ o : HC M, o.1 = omega ∧
        ∀ x : HC M, IsFunc x.1 o.1 o.1 → realH o.1 (E 1) ψ fun _ => x :=
    .and (.all (.imp (.pred 1 (Fin.last 0)) (.pred 0 (Fin.last 0))))
      (.ex (.and (.of_d0 (.isOmega ⟨Fin.last 0, fun _ _ => rfl⟩))
        (.all (.imp (.isFunc (Fin.last 1) (Fin.last 0).castSucc)
          (.realH 1 ψ (Fin.last 0).castSucc fun _ => Fin.last 1)))))
  refine ⟨φ, fun B => ?_⟩
  have key : ∀ C, B ⊆ Rl W → (HCSat ![A, B, C] φ ![] ↔ IsUnifOf A B) := fun C hB => by
    refine (hφ ⟨W⟩ ![A, B, C] ![]).symm.trans ?_
    constructor
    · rintro ⟨h1, o, ho, h2⟩
      refine ⟨hB, fun w hw => h1 ⟨w, isHC_of_real (hB w hw)⟩ hw, fun x hx => ?_⟩
      have h3 := h2 ⟨x, isHC_of_real hx⟩ (by rw [ho]; exact mem_Rl.1 hx)
      rw [ho] at h3
      exact (hψ ⟨W⟩ B (fun _ => x) fun _ => hx).2 ((realH_iff ψ fun _ => hx).1 h3)
    · rintro ⟨-, h1, h2⟩
      refine ⟨fun w hw => h1 w.1 hw, ⟨omega, isHC_omega⟩, rfl, fun x hx => ?_⟩
      have hx' := mem_Rl.2 hx
      exact (realH_iff ψ fun _ => hx').2
        ((hψ ⟨W⟩ B (fun _ => x.1) fun _ => hx').1 (h2 _ hx'))
  constructor
  · exact fun h => ⟨h.1, ∅, fun _ h => (notMem_empty _ h).elim, (key ∅ h.1).2 h⟩
  · exact fun ⟨hB, C, _, h⟩ => (key C hB).1 h

/-- The set of the codes of the pairs `(x, y)` of reals with `y` not ordinal definable from `x`. -/
noncomputable def nOD (W : Type u) [L.Structure W] [IsZF W] : W :=
  sep (Rl W) fun w => ¬ IsOD (evn w) (odd w)

theorem isOD_nOD : IsOD (∅ : W) (nOD W) := by
  refine IsOD.of_UP (k := 0) (c := ![])
    (Φ := fun M _ z => z = sep (Rl M) fun w => ¬ IsOD (evn w) (odd w)) ?_
    (fun i => i.elim0) fun y => Iff.rfl
  prove_up

theorem jn_mem_nOD {x y : W} (hx : x ∈ Rl W) (hy : y ∈ Rl W) :
    jn x y ∈ nOD W ↔ ¬ IsOD x y := by
  rw [nOD, mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]

/-- The code of a scale is defined from its relation `≤*`. -/
theorem scC_eq_of_leStar {ψ U : W} (h : IsScale ψ U) : scC ψ = sep (Rl W) fun w =>
    mk (tg w) (jn (evn (odd w)) (odd (odd w))) ∈ leStar ψ U ∧
      mk (tg w) (jn (odd (odd w)) (odd (odd w))) ∈ leStar ψ U := by
  have hU : dom (app ψ ∅) = U := (h.isFn ∅ empty_mem_omega).dom_eq
  refine SetModel.ext fun w => ?_
  rw [scC, mem_sep, mem_sep]
  refine and_congr_right fun hw => ?_
  have hm : tg w ∈ (omega : W) := tg_mem hw
  have ha := evn_mem (odd_mem hw)
  have hb := odd_mem (odd_mem hw)
  rw [mk_mem_leStar hm ha hb, mk_mem_leStar hm hb hb, hU]
  have h2 : app (app ψ (tg w)) (odd (odd w)) ⊆ app (app ψ (tg w)) (odd (odd w)) := fun _ h => h
  tauto

/-- **A set of pairs without uniformizations that are definable from a real.** Assume `AD`,
dependent choice for the reals, and that all sets of reals are Suslin. The set `nOD W` contains the
graph of a function from the reals to the reals. No function with this property is ordinal definable
from `nOD W` and a real `r`, and no scale on `nOD W` has a relation `≤*` that is ordinal definable
from `nOD W` and a real `r`: both would give a real that is ordinal definable from `r` and is not
ordinal definable from `r`. -/
theorem nOD_not_unif (h : AD W) (hdc : DCon (Rl W)) (hS : ∀ E : W, E ⊆ Rl W → IsSuslin E) :
    (∀ r ψ, r ∈ Rl W → IsScale ψ (nOD W) → ¬ IsOD (opair (nOD W) r) (leStar ψ (nOD W))) ∧
      (∃ f, IsFunc f (Rl W) (Rl W) ∧ ∀ x, x ∈ Rl W → jn x (app f x) ∈ nOD W) ∧
      ∀ r f, r ∈ Rl W → (∀ x, x ∈ Rl W → app f x ∈ Rl W ∧ jn x (app f x) ∈ nOD W) →
        ¬ IsOD (opair (nOD W) r) f := by
  have hA : nOD W ⊆ Rl W := fun x hx => ((mem_sep).1 hx).1
  have hO : ∀ {r z : W}, IsOD (opair (nOD W) r) z → IsOD r z := fun {r z} hz =>
    (IsOD.op₂ (F := fun _ a b => opair a b) (by prove_up) (.of_empty isOD_nOD) (.self r)).trans hz
  -- a scale chooses an element of every section
  have key : ∀ ψ, IsScale ψ (nOD W) → ∀ x, x ∈ Rl W → ∃ y, (y ∈ Rl W ∧ jn x y ∈ nOD W) ∧
      (y ∈ Rl W ∧ jn x y ∈ UnS (scC ψ)) ∧ ∀ y', y' ∈ Rl W ∧ jn x y' ∈ UnS (scC ψ) → y' = y :=
    fun ψ hψ x hx => by
      obtain ⟨y₀, hy₀, h1⟩ := exists_real_not_isOD h x
      have hu := (scaleOn_scC hψ).unif hdc
      obtain ⟨y, h2, h3⟩ := hu.2 x hx ⟨y₀, hy₀, (jn_mem_nOD hx hy₀).2 h1⟩
      exact ⟨y, ⟨h2.1, hu.1 _ h2.2⟩, h2, h3⟩
  refine ⟨fun r ψ hr hψ hod => ?_, ?_, fun r f hr hf hod => ?_⟩
  · obtain ⟨y, ⟨hy, h1⟩, h2, h3⟩ := key ψ hψ r hr
    refine (jn_mem_nOD hr hy).1 h1 ?_
    have h4 := scC_eq_of_leStar hψ
    refine IsOD.of_UP (k := 2) (c := ![leStar ψ (nOD W), r])
      (Φ := fun M c z => z ∈ Rl M ∧ jn (c 1) z ∈ UnS (sep (Rl M) fun w =>
        mk (tg w) (jn (evn (odd w)) (odd (odd w))) ∈ c 0 ∧
          mk (tg w) (jn (odd (odd w)) (odd (odd w))) ∈ c 0)) ?_
      (fun i => by fin_cases i; exacts [hO hod, .self r]) fun z => ?_
    · unfold UnS ScLt ScLtAt ScEq ScLe
      prove_up
    · change z ∈ Rl W ∧ jn r z ∈ UnS (sep (Rl W) fun w =>
        mk (tg w) (jn (evn (odd w)) (odd (odd w))) ∈ leStar ψ (nOD W) ∧
          mk (tg w) (jn (odd (odd w)) (odd (odd w))) ∈ leStar ψ (nOD W)) ↔ z = y
      rw [← h4]
      exact ⟨h3 z, fun h => h ▸ h2⟩
  · obtain ⟨T, κ, hκ, hT, hp⟩ := hS _ hA
    have hψ : IsScale (tsc T κ) (nOD W) := hp ▸
      ⟨isSemiscale_tsc hκ, fun s x hs hx hsx hc m hm => tsc_lsc hκ hm hs hx hsx hc⟩
    refine ⟨lam (Rl W) fun x =>
      SetModel.sUnion (sep (Rl W) fun y => jn x y ∈ UnS (scC (tsc T κ))), ?_, ?_⟩
    all_goals
      have hv : ∀ x, x ∈ Rl W → ∃ y, (y ∈ Rl W ∧ jn x y ∈ nOD W) ∧
          SetModel.sUnion (sep (Rl W) fun y => jn x y ∈ UnS (scC (tsc T κ))) = y :=
        fun x hx => by
          obtain ⟨y, h1, h2, h3⟩ := key _ hψ x hx
          refine ⟨y, h1, SetModel.ext fun u => ?_⟩
          rw [mem_sUnion]
          exact ⟨fun ⟨z, hz, hu⟩ => h3 z ((mem_sep).1 hz) ▸ hu,
            fun hu => ⟨y, (mem_sep).2 h2, hu⟩⟩
    · refine (isFn_lam _).isFunc fun x hx => ?_
      obtain ⟨y, h1, h2⟩ := hv x hx
      rw [app_lam hx, h2]; exact h1.1
    · intro x hx
      obtain ⟨y, h1, h2⟩ := hv x hx
      rw [app_lam hx, h2]; exact h1.2
  · obtain ⟨h1, h2⟩ := hf r hr
    exact (jn_mem_nOD hr h1).1 h2
      (.op₂ (F := fun _ f r => app f r) (by prove_up) (hO hod) (.self r))

/-- **Lemma 8.2 fails with real parameters if all sets of reals are Suslin**
(`text:8.2-real-parameters`). Assume `AD`, dependent choice for the reals, and that all sets of
reals are Suslin. There is a Suslin and co-Suslin set `A` of reals such that

* there is no scale on `A`, which is a `Σ²₁(A)` set, with a relation `≤*` that is `Σ²₁(A)` with a
  real parameter;
* some nonempty collection of sets of reals is `Σ²₁(A)`, without a real parameter, and has no member
  that is `Σ²₁(A)` with a real parameter.

The set `A` is `nOD W`, the set of the codes of the pairs `(x, y)` with `y` not ordinal definable
from `x`, and the collection consists of the graphs of functions that are contained in `A`. Under
these assumptions every set of reals is Suslin and co-Suslin, so the reflection hypothesis of
Lemma 8.2 holds. -/
theorem not_scaleProperty_real_parameters (h : AD W) (hdc : DCon (Rl W))
    (hS : ∀ E : W, E ⊆ Rl W → IsSuslin E) :
    ∃ A : W, A ⊆ Rl W ∧ SCS A ∧ IsSigma21 A A ∧
      (¬ ∃ ψ r, r ∈ Rl W ∧ IsScale ψ A ∧ IsSigma21R A r (leStar ψ A)) ∧
      ∃ S : W → Prop, Sigma21Coll A S ∧ (∃ B, S B) ∧
        ∀ B, S B → ∀ r, r ∈ Rl W → ¬ IsSigma21R A r B := by
  obtain ⟨h1, ⟨f, hf, h2⟩, h3⟩ := nOD_not_unif h hdc hS
  have hA : nOD W ⊆ Rl W := fun x hx => ((mem_sep).1 hx).1
  refine ⟨nOD W, hA, ⟨hS _ hA, hS _ fun x hx => (mem_sdiff.1 hx).1⟩, isSigma21_self hA,
    fun ⟨ψ, r, hr, hψ, h4⟩ => h1 r ψ hr hψ (h4.isOD hr), IsUnifOf (nOD W),
    sigma21Coll_isUnifOf _, ⟨sep (Rl W) fun w => odd w = app f (evn w),
      fun w hw => ((mem_sep).1 hw).1, fun w hw => ?_, fun x hx => ?_⟩, fun B hB r hr h4 => ?_⟩
  · obtain ⟨hw, h5⟩ := (mem_sep).1 hw
    have h6 := h2 _ (evn_mem hw)
    rwa [← h5, jn_evn_odd hw] at h6
  · have hy := hf.app_mem hx
    refine ⟨app f x, hy, (mem_sep).2 ⟨jn_mem hx hy, by rw [odd_jn hx hy, evn_jn hx hy]⟩,
      fun y' hy' h5 => ?_⟩
    have h6 := ((mem_sep).1 h5).2
    rwa [odd_jn hx hy', evn_jn hx hy'] at h6
  · have h5 := h4.isOD hr
    have hv : ∀ x, x ∈ Rl W → ∃ y, (y ∈ Rl W ∧ jn x y ∈ B) ∧
        SetModel.sUnion (sep (Rl W) fun y => jn x y ∈ B) = y := fun x hx => by
      obtain ⟨y, hy, h6, h7⟩ := hB.2.2 x hx
      refine ⟨y, ⟨hy, h6⟩, SetModel.ext fun u => ?_⟩
      rw [mem_sUnion]
      exact ⟨fun ⟨z, hz, hu⟩ => h7 z ((mem_sep).1 hz).1 ((mem_sep).1 hz).2 ▸ hu,
        fun hu => ⟨y, (mem_sep).2 ⟨hy, h6⟩, hu⟩⟩
    refine h3 r (lam (Rl W) fun x => SetModel.sUnion (sep (Rl W) fun y => jn x y ∈ B)) hr
      (fun x hx => ?_) (.op₁ (F := fun M B => lam (Rl M) fun x =>
        SetModel.sUnion (sep (Rl M) fun y => jn x y ∈ B)) (by prove_up) h5)
    obtain ⟨y, h6, h7⟩ := hv x hx
    rw [app_lam hx, h7]
    exact ⟨h6.1, hB.2.1 _ h6.2⟩

end DerivedModel
