module

public import DerivedModel.Section8.Defs

/-!
# The scale property fails for `Σ²₁(A)` for some countable `A`

J. R. Steel, *The derived model theorem*, states Lemma 8.2 for `Σ²₁(A)`, for every Suslin and
co-Suslin set `A` of reals. This file refutes the general statement.

G. Goldberg and D. Hathaway refute conclusion (2) of the lemma under `ZF + AD⁺ + AD_ℝ + DC`, with
the set `ℝ \ HOD` and the collection of its scales. Conclusion (1) fails for this set too, since a
scale with `Σ²₁(A)` relations is ordinal definable from `A`. The set in this file is countable, and
the only hypotheses are `AD` and dependent choice for the reals.

* `hcT`, `hcSat_iff`, `UP.hcT`: truth in `(HC, ∈, A_0, …, A_{k-1})` as a predicate of the model,
  given by one formula in all models of ZF. `IsSigma21.isOD`: a `Σ²₁(A)` set is ordinal definable
  from `A`.
* `exists_degree_not_isOD`: under AD there is a real `z` such that no real of the same degree as `z`
  is ordinal definable from the degree `{x : x ≡ z}`. Otherwise the first real of the degree that is
  ordinal definable from it is a function of the degree with values in the reals, and by the theorem
  of Martin it is constant on a cone.
* `scs_of_enum`: a set of reals that is enumerated by the natural numbers is Suslin and co-Suslin.
* `IsScale.exists_isOD`: a nonempty set of reals with a scale has an element that is ordinal
  definable from the relation `≤*` of the scale.
* `not_scaleProperty_countable`: under AD and dependent choice for the reals there is a countable
  Suslin and co-Suslin set `A` of reals without an element that is ordinal definable from `A`, such
  that `Σ²₁(A)` does not have the scale property, and a nonempty `Σ²₁(A)` collection of sets of
  reals has no `Δ²₁(A)` member.

## References

* G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD*, arXiv 2505.01393v3, Remark
  6.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Truth in `(HC, ∈, A_0, …, A_{k-1})` -/

section Truth

variable {V : Type u} [L.Structure V] [IsZF V] {k n : ℕ}

/-- The index of a variable. -/
def tixP {k n : ℕ} : (LP k).Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl e) => e.elim
  | .func f _ => nomatch f

/-- The truth of a formula in the hereditarily countable sets, with the quantifiers restricted to
them. -/
def hcT (P : Fin k → V) : ∀ {n : ℕ}, (LP k).BoundedFormula Empty n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, c => c (tixP s) = c (tixP t)
  | _, .rel .mem ts, c => c (tixP (ts 0)) ∈ c (tixP (ts 1))
  | _, .rel (.pred i) ts, c => c (tixP (ts 0)) ∈ P i
  | _, .imp φ ψ, c => hcT P φ c → hcT P ψ c
  | _, .all φ, c => ∀ x, IsHC x → hcT P φ (Fin.snoc c x)

theorem hcSat_iff (P : Fin k → V) : ∀ {n : ℕ} (φ : (LP k).BoundedFormula Empty n)
    (c : Fin n → HC V),
    HCSat P φ c ↔ hcT P φ fun i => (c i).1 := by
  let _ := hcStr P
  have ht : ∀ {n : ℕ} (t : (LP k).Term (Empty ⊕ Fin n)) (c : Fin n → HC V),
      t.realize (Sum.elim Empty.elim c) = c (tixP t) := fun t c => by
    rcases t with (e | i) | ⟨f, _⟩
    · exact e.elim
    · rfl
    · exact nomatch f
  intro n φ
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c
    change s.realize _ = t.realize _ ↔ _
    rw [ht, ht]; exact Subtype.ext_iff
  | rel R ts =>
    intro c
    cases R with
    | mem =>
      change ((ts 0).realize (Sum.elim Empty.elim c)).1 ∈ ((ts 1).realize
        (Sum.elim Empty.elim c)).1 ↔ _
      rw [ht, ht]; rfl
    | pred i =>
      change ((ts 0).realize (Sum.elim Empty.elim c)).1 ∈ P i ↔ _
      rw [ht]; rfl
  | imp φ ψ ih ih' => exact fun c => imp_congr (ih c) (ih' c)
  | all φ ih =>
    intro c
    have hs : ∀ x : HC V, (fun i => ((Fin.snoc c x : Fin _ → HC V) i).1) =
        Fin.snoc (fun i => (c i).1) x.1 := fun x => by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    refine Iff.trans (forall_congr' fun x => (ih (Fin.snoc c x)).trans
      (iff_of_eq (congrArg _ (hs x))))
      ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩

theorem hcSatR_iff {P : Fin k → V} {φ : (LP k).BoundedFormula Empty n} {x : Fin n → V} :
    HCSatR P φ x ↔ (∀ i, IsHC (x i)) ∧ hcT P φ x := by
  constructor
  · rintro ⟨c, h1, h2⟩
    obtain rfl : (fun i => (c i).1) = x := funext h1
    exact ⟨fun i => (c i).2, (hcSat_iff P φ c).1 h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨fun i => ⟨x i, h1 i⟩, fun _ => rfl, (hcSat_iff P φ _).2 h2⟩

@[defnu] protected theorem UP.isHC {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UP fun A c => IsHC (f A c) := by unfold DerivedModel.IsHC; prove_up

/-- One formula gives the truth of `φ` in `(HC, ∈, A_0, …, A_{k-1})`, in all models of ZF. -/
protected theorem UP.hcT : ∀ {n : ℕ} (φ : (LP k).BoundedFormula Empty n) {m : ℕ}
    {P : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A},
    (∀ i, UT (P i)) → (∀ i, UT (t i)) → UP fun A c => hcT (fun i => P i A c) φ fun i => t i A c
  | _, .falsum, _, _, _, _, _ => UP.false
  | _, .equal _ _, _, _, _, _, ht => UP.eq (ht _) (ht _)
  | _, .rel .mem _, _, _, _, _, ht => UP.mem (ht _) (ht _)
  | _, .rel (.pred i) _, _, _, _, hP, ht => UP.mem (ht _) (hP i)
  | _, .imp φ ψ, _, _, _, hP, ht => (UP.hcT φ hP ht).imp (UP.hcT ψ hP ht)
  | n, .all φ, m, P, t, hP, ht => by
    refine UP.all (P := fun A c x => IsHC x → hcT (fun i => P i A c) φ
      (Fin.snoc (fun i => t i A c) x))
      ((UP.isHC (.var _)).imp ?_)
    refine (UP.hcT φ (P := fun i A c => P i A (Fin.init c))
      (t := Fin.snoc (fun i A c => t i A (Fin.init c)) fun A c => c (Fin.last m))
      (fun i => (hP i).comp_init) (Fin.lastCases (by simpa using UT.var _) fun i => by
        simpa using (ht i).comp_init)).congr fun A c => ?_
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end Truth

/-! ### Sets that are ordinal definable from `A` -/

section Definable

variable {V : Type u} [L.Structure V] [IsZF V] {A U x : V}

/-- Every real is hereditarily countable. -/
theorem isHC_of_real (hx : x ∈ Rl V) : IsHC x := by
  have h1 : x ⊆ Vs (omega : V) := fun w hw => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hx).1 w hw)
    exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)
  refine LeC.trans (leC_of_subset (tc_subset (isTrans_Vs isOrd_omega) h1)) ?_
  exact leC_of_surj_ord isOrd_omega (F := hfe) fun b hb => exists_hfe hb

theorem isOD_Rl (P : V) : IsOD P (Rl V) :=
  IsOD.of_UT (f := fun A (_ : Fin 0 → A) => Rl A) (by prove_up) (c := Fin.elim0) fun i => i.elim0

/-- A `Σ²₁(A)` set of reals is ordinal definable from `A`. -/
theorem IsSigma21.isOD (h : IsSigma21 A U) : IsOD A U := by
  obtain ⟨φ, h⟩ := h
  have hφ : UP fun M (c : Fin 3 → M) => hcT ![c 0, c 2] φ ![c 1] :=
    (UP.hcT φ (P := ![fun _ c => c 0, fun _ c => c 2]) (t := ![fun _ c => c 1])
      (fun i => by fin_cases i <;> exact .var _) (fun i => by fin_cases i; exact .var _)).congr
      fun M c => by
        rw [show (fun i => (![fun _ c => c 0, fun _ c => c 2] : Fin 2 → ∀ M : ZModel.{u},
          (Fin 3 → M) → M) i M c) = ![c 0, c 2] from funext fun i => by fin_cases i <;> rfl,
          show (fun i => (![fun _ c => c 1] : Fin 1 → ∀ M : ZModel.{u}, (Fin 3 → M) → M) i M c) =
          ![c 1] from funext fun i => by fin_cases i; rfl]
  have h1 := IsOD.op₁ (P := A) (F := fun M A => sep (Rl M) fun x => ∃ B, B ⊆ Rl M ∧
    hcT ![A, B] φ ![x])
    (by
      refine UT.sep (by prove_up) (P := fun M (c : Fin 1 → M) x => ∃ B, B ⊆ Rl M ∧
        hcT ![c 0, B] φ ![x])
        (UP.ex (P := fun M (c : Fin 2 → M) B => B ⊆ Rl M ∧ hcT ![Fin.init c 0, B] φ ![c 1])
          (UP.and (by prove_up) ?_))
      exact hφ) (.self A)
  have hd : DP fun c : Fin 1 → V => ∃ B, B ⊆ Rl V ∧ hcT ![A, B] φ ![c 0] :=
    DP.ex (P := fun (c : Fin 1 → V) B => B ⊆ Rl V ∧ hcT ![A, B] φ ![c 0])
      (DP.and (by prove_def) ((hφ.dp ⟨V⟩).subst (t := ![fun _ => A, fun c => c 0, fun c => c 1])
        fun i => by fin_cases i <;> [exact .const _; exact .var _; exact .var _]))
  rwa [show sep (Rl V) (fun x => ∃ B, B ⊆ Rl V ∧ hcT ![A, B] φ ![x]) = U
    from SetModel.ext fun x => by
    rw [mem_sep hd, h]
    refine and_congr_right fun hx => exists_congr fun B => and_congr_right fun _ => ?_
    rw [hcSatR_iff]
    exact (and_iff_right fun i => by fin_cases i; exact isHC_of_real hx).symm] at h1

end Definable

/-! ### Countable sets of reals -/

section Countable

variable {V : Type u} [L.Structure V] [IsZF V] {f : V}

/-- A set of reals that is enumerated by the natural numbers is Suslin and co-Suslin. -/
theorem scs_of_enum (hf : IsFunc f omega (Rl V)) : SCS (repl omega (app f)) := by
  have hfm : ∀ k, k ∈ (omega : V) → app f k ∈ Rl V := fun k hk => hf.app_mem hk
  have hA : repl omega (app f) ⊆ Rl V := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hx; exact hfm k hk
  have key : ∀ {P : V → Prop}, DP (fun c : Fin 1 → V => P (c 0)) →
      (∀ v, v ∈ Rl V → ¬ P v → Nbd v fun w => ¬ P w) → IsSuslin (sep (Rl V) P) := fun {P} hP h => by
    have h1 := (isOpenR_sep h hP.not).isSuslin_compl
    rwa [show Rl V \ sep (Rl V) (fun v => ¬ P v) = sep (Rl V) P from SetModel.ext fun v => by
      rw [mem_sdiff, mem_sep hP.not, mem_sep hP]; tauto] at h1
  have nev : ∀ {v k}, v ∈ Rl V → k ∈ (omega : V) → Nbd v fun w => app (evn w) k = app (evn v) k :=
    fun hv hk => nbd_digit isCts_evn hv hk
  have nod : ∀ {v k}, v ∈ Rl V → k ∈ (omega : V) → Nbd v fun w => app (odd w) k = app (odd v) k :=
    fun hv hk => nbd_digit isCts_odd hv hk
  constructor
  · have h1 := (key (P := fun w => evn w = app f (tg (odd w))) (by prove_def) fun v hv h => by
      have hk := tg_mem (odd_mem hv)
      obtain ⟨j, hj, h1⟩ : ∃ j, j ∈ (omega : V) ∧ app (evn v) j ≠ app (app f (tg (odd v))) j := by
        by_contra hcon
        exact h (Rl_ext (evn_mem hv) (hfm _ hk) fun j hj => by_contra fun h1 => hcon ⟨j, hj, h1⟩)
      exact ((nev hv hj).and (nod hv empty_mem_omega)).mono fun w _ ⟨h2, h3⟩ h4 =>
        h1 (by rw [← h2, h4, tg, tg, h3])).ex
    rwa [show (sep (Rl V) fun y => ∃ z, z ∈ Rl V ∧
      jn y z ∈ sep (Rl V) fun w => evn w = app f (tg (odd w))) = repl omega (app f) from
        SetModel.ext fun y => by
      rw [mem_sep, mem_repl]
      constructor
      · rintro ⟨hy, z, hz, h⟩
        have h := ((mem_sep).1 h).2
        rw [evn_jn hy hz, odd_jn hy hz] at h
        exact ⟨_, tg_mem hz, h⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨hfm k hk, cstR k, cstR_mem hk, (mem_sep).2 ⟨jn_mem (hfm k hk) (cstR_mem hk), ?_⟩⟩
        rw [evn_jn (hfm k hk) (cstR_mem hk), odd_jn (hfm k hk) (cstR_mem hk), tg,
          app_cstR empty_mem_omega] ] at h1
  · have h1 := (key (P := fun w => ∀ k, k ∈ (omega : V) →
      app (evn w) (app (odd w) k) ≠ app (app f k) (app (odd w) k)) (by prove_def) fun v hv h => by
        push Not at h
        obtain ⟨k, hk, h⟩ := h
        exact ((nev hv ((mem_Rl.1 (odd_mem hv)).app_mem hk)).and (nod hv hk)).mono
          fun w _ ⟨h2, h3⟩ h4 => h4 k hk (by rw [h3, h2, h])).ex
    rwa [show (sep (Rl V) fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ sep (Rl V) fun w =>
      ∀ k, k ∈ (omega : V) →
      app (evn w) (app (odd w) k) ≠ app (app f k) (app (odd w) k)) = Rl V \ repl omega (app f) from
        SetModel.ext fun y => by
      rw [mem_sep, mem_sdiff, mem_repl]
      refine and_congr_right fun hy => ⟨?_, fun h => ?_⟩
      · rintro ⟨z, hz, h⟩ ⟨k, hk, rfl⟩
        have h := ((mem_sep).1 h).2 k hk
        rw [evn_jn hy hz, odd_jn hy hz] at h
        exact h rfl
      · have h2 : ∀ k, k ∈ (omega : V) → lst (fun j => j ∈ (omega : V) ∧
          app y j ≠ app (app f k) j) ∈
            (omega : V) ∧ app y (lst fun j => j ∈ (omega : V) ∧ app y j ≠ app (app f k) j) ≠
              app (app f k) (lst fun j => j ∈ (omega : V) ∧ app y j ≠ app (app f k) j) :=
                fun k hk => by
          obtain ⟨j, hj, h1⟩ : ∃ j, j ∈ (omega : V) ∧ app y j ≠ app (app f k) j := by
            by_contra hcon
            exact h ⟨k, hk, Rl_ext hy (hfm _ hk) fun j hj => by_contra fun h1 => hcon ⟨j, hj, h1⟩⟩
          exact (lst_spec (P := fun j => j ∈ (omega : V) ∧ app y j ≠ app (app f k) j)
            (isOrd_of_mem_omega hj) ⟨hj, h1⟩).2.1
        have hz : (lam omega fun k => lst fun j => j ∈ (omega : V) ∧
          app y j ≠ app (app f k) j) ∈ Rl V :=
          mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact (h2 k hk).1)
        refine ⟨_, hz, (mem_sep).2 ⟨jn_mem hy hz, fun k hk => ?_⟩⟩
        rw [evn_jn hy hz, odd_jn hy hz, app_lam hk]
        exact (h2 k hk).2] at h1

/-- The set of the reals of the same degree as `z`. -/
noncomputable def dgS (z : V) : V := sep (Rl V) fun x => Dg x z ∧ Dg z x

@[defn] protected theorem DT.dgS {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c =>
    dgS (f c) := by
  unfold DerivedModel.dgS; prove_def

theorem mem_dgS {z x : V} : x ∈ dgS z ↔ x ∈ Rl V ∧ Dg x z ∧ Dg z x := (mem_sep)

open Classical in
/-- The degree of a real has an enumeration by the natural numbers. -/
theorem exists_enum_dgS {z : V} (hz : z ∈ Rl V) :
    ∃ f, IsFunc f omega (Rl V) ∧ dgS z = repl omega (app f) := by
  have hzz : z ∈ dgS z := mem_dgS.2 ⟨hz, .refl z, .refl z⟩
  have h1 : ∀ t, (if tvD z t ∈ dgS z then tvD z t else z) ∈ dgS z := fun t => by
    split_ifs with h
    exacts [h, hzz]
  have hd : DT fun c : Fin 1 → V => if tvD z (c 0) ∈ dgS z then tvD z (c 0) else z := by prove_def
  refine ⟨lam omega fun t => if tvD z t ∈ dgS z then tvD z t else z, (isFn_lam _ hd).isFunc
    fun t ht => by rw [app_lam ht hd]; exact (mem_dgS.1 (h1 t)).1, SetModel.ext fun x => ?_⟩
  rw [mem_repl]
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := (mem_dgS.1 hx).2.1
    exact ⟨t, ht, by rw [app_lam ht hd, ite_eq_left hx]⟩
  · rintro ⟨t, ht, rfl⟩
    rw [app_lam ht hd]; exact h1 t

/-- Under `AD` there is a real `z` such that no real of the degree of `z` is ordinal definable from
the set of the reals of this degree. -/
theorem exists_degree_not_isOD (h : AD V) :
    ∃ z, z ∈ Rl V ∧ ∀ x, x ∈ dgS z → ¬ IsOD (dgS z) x := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ z, z ∈ Rl V → pick (dgS z) (fun x => x ∈ dgS z) ∈ dgS z := fun z hz => by
    obtain ⟨x, hx, hx'⟩ := hcon z hz
    exact (pick_spec (P := dgS z) (𝒜 := fun x => x ∈ dgS z) ⟨x, hx', hx⟩).1
  obtain ⟨c, hc, r, hr, h2⟩ := h.cn_const_Rl isDegree_Dg (F := fun z =>
    pick (dgS z) fun x => x ∈ dgS z)
    (.of_forall fun z hz => (mem_dgS.1 (h1 z hz)).1) fun x y hx hy hxy hyx => by
      rw [show dgS x = dgS y from SetModel.ext fun w => by
        rw [mem_dgS, mem_dgS]
        exact and_congr_right fun _ => ⟨fun h => ⟨h.1.trans hxy, hyx.trans h.2⟩,
          fun h => ⟨h.1.trans hyx, hxy.trans h.2⟩⟩]
  -- all reals are in the closure of one real
  refine not_Rl_leC_omega (V := V) (LeC.trans (leC_of_subset fun x hx => ?_) (Dg.countable c))
  have hw := jn_mem hr hx
  have h3 : Dg r (jn r x) := by simpa [evn_jn hr hx] using (Dg.refl (jn r x)).evn
  have h4 : Dg x (jn r x) := by simpa [odd_jn hr hx] using (Dg.refl (jn r x)).odd
  have h5 := (mem_dgS.1 (h1 _ hw)).2.2
  rw [h2 _ hw h3] at h5
  exact (mem_sep).2 ⟨hx, h4.trans h5⟩

end Countable

/-! ### The first element of a set with a scale -/

section Leftmost

variable {V : Type u} [L.Structure V] [IsZF V] {ψ A m a b : V}

/-- The code of the relations `evn a = evn b = 0` and `odd a ≤*_m odd b ∈ U`, for the code `R` of
`≤*`. -/
noncomputable def lfC (R : V) : V := sep (Rl V) fun w =>
  (evn (evn (odd w)) = cstR ∅ ∧ evn (odd (odd w)) = cstR ∅) ∧
    mk (tg w) (jn (odd (evn (odd w))) (odd (odd (odd w)))) ∈ R ∧
      mk (tg w) (jn (odd (odd (odd w))) (odd (odd (odd w)))) ∈ R

theorem mk_mem_leStar (hm : m ∈ (omega : V)) (ha : a ∈ Rl V) (hb : b ∈ Rl V) :
    mk m (jn a b) ∈ leStar ψ A ↔
      a ∈ A ∧ (b ∉ A ∨ app (app ψ m) a ⊆ app (app ψ m) b) := by
  have h1 := jn_mem ha hb
  rw [leStar, mem_sep, and_iff_right (mk_mem hm h1), odd_mk hm h1, evn_jn ha hb, odd_jn ha hb,
    evn_mk hm h1, app_cstR empty_mem_omega]

theorem scLe_lfC (hm : m ∈ (omega : V)) (ha : a ∈ Rl V) (hb : b ∈ Rl V) :
    ScLe (lfC (leStar ψ A)) m a b ↔ (evn a = cstR ∅ ∧ evn b = cstR ∅) ∧
      odd a ∈ A ∧ odd b ∈ A ∧ app (app ψ m) (odd a) ⊆ app (app ψ m) (odd b) := by
  have h1 := jn_mem ha hb
  rw [ScLe, lfC, mem_sep, and_iff_right (mk_mem hm h1), odd_mk hm h1, evn_jn ha hb, odd_jn ha hb,
    tg_mk hm h1, mk_mem_leStar hm (odd_mem ha) (odd_mem hb), mk_mem_leStar hm (odd_mem hb)
      (odd_mem hb)]
  have h2 : app (app ψ m) (odd b) ⊆ app (app ψ m) (odd b) := fun _ h => h
  tauto

theorem scaleOn_lfC (h : IsScale ψ A) :
    ScaleOn (lfC (leStar ψ A)) (sep (Rl V) fun w => evn w = cstR ∅ ∧ odd w ∈ A) where
  sub_code _ hw := ((mem_sep).1 hw).1
  sub _ hw := ((mem_sep).1 hw).1
  field m a b hm ha hb h1 := by
    obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := (scLe_lfC hm ha hb).1 h1
    exact ⟨(mem_sep).2 ⟨ha, h1, h3⟩, (mem_sep).2 ⟨hb, h2, h4⟩⟩
  trans m a b c hm ha hb hc h1 h2 := by
    have ha := ((mem_sep).1 ha).1; have hb := ((mem_sep).1 hb).1; have hc := ((mem_sep).1 hc).1
    rw [scLe_lfC hm ha hb] at h1
    rw [scLe_lfC hm hb hc] at h2
    exact (scLe_lfC hm ha hc).2 ⟨⟨h1.1.1, h2.1.2⟩, h1.2.1, h2.2.2.1, fun x hx =>
      h2.2.2.2 x (h1.2.2.2 x hx)⟩
  total m a b hm ha hb := by
    obtain ⟨ha, h1, h2⟩ := (mem_sep).1 ha
    obtain ⟨hb, h3, h4⟩ := (mem_sep).1 hb
    rw [scLe_lfC hm ha hb, scLe_lfC hm hb ha]
    rcases (h.isOrd m _ hm h2).mem_or_subset (h.isOrd m _ hm h4) with h5 | h5
    exacts [.inl ⟨⟨h1, h3⟩, h2, h4, (h.isOrd m _ hm h4).1 _ h5⟩, .inr ⟨⟨h3, h1⟩, h4, h2, h5⟩]
  least m X hm hX hne := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨β, hβ, ⟨a, ha, rfl⟩, h1⟩ := (h.isOrd m _ hm ((mem_sep).1 (hX a ha)).2.2).exists_least
      (P := fun β => ∃ a, a ∈ X ∧ app (app ψ m) (odd a) = β) ⟨a, ha, rfl⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨ha', h2, h3⟩ := (mem_sep).1 (hX a ha)
    obtain ⟨hb', h4, h5⟩ := (mem_sep).1 (hX b hb)
    exact (scLe_lfC hm ha' hb').2 ⟨⟨h2, h4⟩, h3, h5,
      ((h.isOrd m _ hm h5).mem_or_subset hβ).resolve_left
      fun h6 => h1 _ h6 ⟨b, hb, rfl⟩⟩
  lim a x ha hx hc hev := by
    have haE : ∀ i, i ∈ (omega : V) →
        app a i ∈ Rl V ∧ evn (app a i) = cstR ∅ ∧ odd (app a i) ∈ A := fun i hi =>
      (mem_sep).1 (ha.app_mem hi)
    have hs : IsFunc (lam omega fun i => odd (app a i)) omega A :=
      (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact (haE i hi).2.2
    have hcs : ConvR (lam omega fun i => odd (app a i)) (odd x) := fun k hk => by
      obtain ⟨N, hN, h1⟩ := hc _ (succ_mem_omega (dbl_mem hk))
      exact ⟨N, hN, fun i hi hNi => by rw [app_lam hi, app_odd hk, app_odd hk, h1 i hi hNi]⟩
    have hle : ∀ m i j, m ∈ (omega : V) → i ∈ (omega : V) → j ∈ (omega : V) →
        ScLe (lfC (leStar ψ A)) m (app a i) (app a j) →
          app (app ψ m) (odd (app a i)) ⊆ app (app ψ m) (odd (app a j)) := fun m i j hm hi hj h1 =>
      ((scLe_lfC hm (haE i hi).1 (haE j hj).1).1 h1).2.2.2
    have hev' : ∀ m, m ∈ (omega : V) → EvConst (app ψ m) (lam omega fun i => odd (app a i)) :=
        fun m hm => by
      obtain ⟨N, hN, h1⟩ := hev m hm
      refine ⟨N, hN, fun i hi hNi => ?_⟩
      rw [app_lam hi, app_lam hN]
      exact SetModel.ext fun u => ⟨hle m i N hm hi hN (h1 i N hi hN hNi fun _ h => h) u,
        hle m N i hm hN hi (h1 N i hN hi (fun _ h => h) hNi) u⟩
    have hxe : evn x = cstR ∅ := Rl_ext (evn_mem hx) (cstR_mem empty_mem_omega) fun k hk => by
      obtain ⟨N, hN, h1⟩ := hc _ (dbl_mem hk)
      rw [app_evn hk, ← h1 N hN fun _ h => h, ← app_evn hk, (haE N hN).2.1]
    have hxA := h.lim _ _ hs (odd_mem hx) hcs hev'
    refine ⟨(mem_sep).2 ⟨hx, hxe, hxA⟩, fun m hm => ?_⟩
    obtain ⟨N, hN, h1⟩ := h.lsc _ _ hs (odd_mem hx) hcs hev' m hm
    refine ⟨N, hN, fun i hi hNi => (scLe_lfC hm hx (haE i hi).1).2 ⟨⟨hxe, (haE i hi).2.1⟩, hxA,
      (haE i hi).2.2, ?_⟩⟩
    have h2 := h1 i hi hNi
    rwa [app_lam hi] at h2

/-- A nonempty set of reals with a scale has an element that is ordinal definable from the relation
`≤*` of the scale. -/
theorem IsScale.exists_isOD (hdc : DCon (Rl V)) (h : IsScale ψ A) (hA : ∃ x, x ∈ A) :
    ∃ x, x ∈ A ∧ IsOD (leStar ψ A) x := by
  have h0 := cstR_mem (V := V) empty_mem_omega
  have hE := (scaleOn_lfC h).unif hdc
  have h1 : ∀ z, z ∈ Rl V → (jn (cstR ∅) z ∈ (sep (Rl V) fun w => evn w = cstR ∅ ∧
    odd w ∈ A) ↔ z ∈ A) :=
    fun z hz => by
      rw [mem_sep, and_iff_right (jn_mem h0 hz), evn_jn h0 hz, odd_jn h0 hz, and_iff_right rfl]
  obtain ⟨x, hx⟩ := hA
  obtain ⟨z, ⟨hz, h2⟩, h3⟩ := hE.2 _ h0 ⟨x, h.sub x hx, (h1 x (h.sub x hx)).2 hx⟩
  refine ⟨z, (h1 z hz).1 (hE.1 _ h2), ?_⟩
  refine IsOD.of_UP (k := 1) (c := ![leStar ψ A])
    (Φ := fun M c z => z ∈ Rl M ∧ jn (cstR ∅) z ∈ UnS (lfC (c 0))) ?_ (fun i => by
      fin_cases i; exact .self _)
    fun y => ⟨h3 y, fun h => h ▸ ⟨hz, h2⟩⟩
  unfold UnS ScLt ScLtAt ScEq ScLe lfC
  prove_up

end Leftmost

/-! ### The counterexample -/

section Counterexample

variable {W : Type u} [L.Structure W] [IsZF W] {A x : W}

theorem isSigma21_self (hA : A ⊆ Rl W) : IsSigma21 A A := by
  refine ⟨.rel (.pred 0) ![.var (.inr 0)], fun x =>
    ⟨fun hx => ⟨hA x hx, ∅, fun _ h => (notMem_empty _ h).elim,
    hcSatR_iff.2 ⟨fun i => by fin_cases i; exact isHC_of_real (hA x hx), hx⟩⟩, ?_⟩⟩
  rintro ⟨-, B, -, h⟩
  exact (hcSatR_iff.1 h).2

/-- The formula of `LP 3` that says that the second predicate is `{x}` for an element `x` of the
first one. -/
def sglF : (LP 3).BoundedFormula Empty 0 :=
  .ex (.rel (RelP.pred 0 : (LP 3).Relations 1) ![.var (.inr 0)] ⊓
    .all ((BoundedFormula.rel (RelP.pred 1 : (LP 3).Relations 1) ![.var (.inr 1)]).iff
      (.equal (.var (.inr 1)) (.var (.inr 0)))))

theorem hcT_sglF {A B C : W} : hcT ![A, B, C] sglF ![] ↔
    ∃ x, IsHC x ∧ x ∈ A ∧ ∀ y, IsHC y → (y ∈ B ↔ y = x) := by
  have h1 : hcT ![A, B, C] sglF ![] ↔ ¬ ∀ x, IsHC x → ¬ ¬ (x ∈ A → ¬ ∀ y, IsHC y →
    ¬ ((y ∈ B → y = x) → ¬ (y = x → y ∈ B))) := Iff.rfl
  rw [h1]
  push Not
  simp only [iff_def]

/-- The collection of the sets `{x}` for `x ∈ A` is `Σ²₁(A)`. -/
theorem sigma21Coll_singletons (hA : A ⊆ Rl W) : Sigma21Coll A fun B => ∃ x, x ∈ A ∧
    B = upair x x := by
  refine ⟨sglF, fun B => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun y hy => ?_, ∅, fun _ h => (notMem_empty _ h).elim, (hcSat_iff _ _ _).2 ?_⟩
    · rw [mem_upair, or_self] at hy; exact hy ▸ hA x hx
    · rw [show (fun i => ((![] : Fin 0 → HC W) i).1) = ![] from funext fun i => i.elim0, hcT_sglF]
      exact ⟨x, isHC_of_real (hA x hx), hx, fun y _ => by rw [mem_upair, or_self]⟩
  · rintro ⟨hB, C, -, h⟩
    have h := (hcSat_iff _ _ _).1 h
    rw [show (fun i => ((![] : Fin 0 → HC W) i).1) = ![] from funext fun i => i.elim0,
      hcT_sglF] at h
    obtain ⟨x, hx, hxA, h⟩ := h
    refine ⟨x, hxA, SetModel.ext fun y => ?_⟩
    rw [mem_upair, or_self]
    exact ⟨fun hy => (h y (isHC_of_real (hB y hy))).1 hy, fun hy => (h y (hy ▸ hx)).2 hy⟩

/-- **The scale property fails for `Σ²₁(A)` for some countable set `A`**
(`text:8.2-counterexample`). Under `AD` and dependent choice for the reals there is a countable set
`A` of reals, hence a Suslin and co-Suslin one, without an element that is ordinal definable from
`A`, such that `Σ²₁(A)` does not have the scale property, and some nonempty `Σ²₁(A)` collection of
sets of reals has no `Δ²₁(A)` member. The collection consists of the sets `{x}` for `x ∈ A`.

This refutes both conclusions of Lemma 8.2 for Suslin and co-Suslin sets `A`. The paper does not
define `Σ²₁(A)`. Here it is the lightface pointclass, as in Theorem 8.1(2) and in the proof of the
lemma: `A` is a predicate and there are no real parameters. With real parameters a countable set
does not refute the statement, because a real that enumerates `A` is allowed as a parameter. That
form fails for another set in the models in which all sets of reals are Suslin
(`not_scaleProperty_real_parameters`).

Conclusion (2) is refuted in G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD*
(arXiv 2505.01393v3, Remark 6.2), under `ZF + AD⁺ + AD_ℝ + DC`, with the set `ℝ \ HOD` and the
collection of its scales. The theorem here has a countable set and assumes only `AD` and dependent
choice for the reals. -/
theorem not_scaleProperty_countable (h : AD W) (hdc : DCon (Rl W)) :
    ∃ A : W, A ⊆ Rl W ∧ A ≼ᶜ omega ∧ SCS A ∧ (∀ x, x ∈ A → ¬ IsOD A x) ∧ ¬ ScaleProperty A ∧
      ∃ S : W → Prop, Sigma21Coll A S ∧ (∃ B, S B) ∧ ∀ B, S B → ¬ IsDelta21 A B := by
  obtain ⟨z, hz, h1⟩ := exists_degree_not_isOD h
  obtain ⟨f, hf, h2⟩ := exists_enum_dgS hz
  have hzz : z ∈ dgS z := mem_dgS.2 ⟨hz, .refl z, .refl z⟩
  have hA : dgS z ⊆ Rl W := fun x hx => (mem_dgS.1 hx).1
  refine ⟨dgS z, hA, ?_, h2 ▸ scs_of_enum hf, h1, fun hs => ?_, _, sigma21Coll_singletons hA,
    ⟨_, z, hzz, rfl⟩, ?_⟩
  · exact LeC.trans (leC_of_subset fun x hx => (mem_sep).2 ⟨hA x hx, (mem_dgS.1 hx).2.1⟩)
      (Dg.countable z)
  · obtain ⟨ψ, hψ, h3, -⟩ := hs _ (isSigma21_self hA)
    obtain ⟨x, hx, h4⟩ := hψ.exists_isOD hdc ⟨z, hzz⟩
    exact h1 x hx (h3.isOD.trans h4)
  · rintro _ ⟨x, hx, rfl⟩ h3
    refine h1 x hx ?_
    have h4 := h3.1.isOD.sUnion
    rwa [show sUnion (upair x x) = x from SetModel.ext fun u => by
      simp [mem_sUnion, mem_upair] ] at h4

end Counterexample

end DerivedModel
