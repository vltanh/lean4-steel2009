module

public import DerivedModel.Section8.Lemma8_3Scale

/-!
# The tree of a `Σ²₁` scale

The direction from the scale property to trees in Lemma 8.3 of J. R. Steel, *The derived model
theorem*.

* `exists_tree_of_relLe`: the tree of a sequence of prewellorders with the limit property of a
  semiscale is ordinal definable from the relation of the sequence.
* `exists_tree_odIn`: if the relation of a semiscale on `U` is ordinal definable from `q` in `L(B,
  ℝ)`, then `U` is the projection of a tree that is ordinal definable from `q` in `L(B, ℝ)`.
* `odIn_of_wLe`: a `Σ²₁(A)` set with witnesses that are at most `B` in the Wadge order is ordinal
  definable from `A` in `L(B, ℝ)`.
* `exists_wLe_bound`: if every function from the reals to `Θ` is bounded, then one set `B` bounds
  the witnesses for all elements of a set of reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The tree of a sequence of prewellorders -/

section Pwo

variable {V : Type u} [L.Structure V] [IsZF V] {L' U T n x y : V}

/-- The relation `x ≤_n y` that is coded in the set `L'` of reals. -/
def RelLe (L' n x y : V) : Prop := jn (cstR n) (jn x y) ∈ L'

@[defn] protected theorem DP.relLe {m : ℕ} {f₁ f₂ f₃ f₄ : (Fin m → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃)
    (h₄ : DT f₄) : DP fun c => RelLe (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold RelLe; prove_def

@[defnu] protected theorem UP.relLe {m : ℕ} {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin m → A) → A}
    (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UP fun A c => RelLe (f₁ A c) (f₂ A c) (f₃ A c)
      (f₄ A c) := by
  unfold RelLe; prove_up

/-- `ψ` is the sequence of the rank functions of the prewellorders `≤_n` of `U`. -/
def IsRkSeq (L' U ψ : V) : Prop := IsFn ψ omega ∧ ∀ n, n ∈ (omega : V) → IsFn (app ψ n) U ∧
  ∀ x, x ∈ U → ∀ w, w ∈ app (app ψ n) x ↔ ∃ y, y ∈ U ∧ ¬ RelLe L' n x y ∧ w = app (app ψ n) y

@[defnu] protected theorem UP.isRkSeq {m : ℕ} {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin m → A) → A}
    (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => IsRkSeq (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold IsRkSeq; prove_up

@[defnu] protected theorem UT.smT {m : ℕ} {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin m → A) → A}
    (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => smT (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.smT iniTree; prove_up

/-- **The tree of a sequence of prewellorders.** Let `≤_n` be prewellorders of a set `U` of reals
such that a limit of elements of `U` belongs to `U` if their ranks in every `≤_n` are eventually
constant. Then `U` is the projection of a tree on some `ω × κ` that is ordinal definable from the
relations and `U`. -/
theorem exists_tree_of_relLe (hc : CCRl V) (hU : U ⊆ Rl V)
    (ht : ∀ n x y, n ∈ (omega : V) → x ∈ U → y ∈ U → RelLe L' n x y ∨ RelLe L' n y x)
    (htr : ∀ n x y z, n ∈ (omega : V) → x ∈ U → y ∈ U → z ∈ U → RelLe L' n x y → RelLe L' n y z →
      RelLe L' n x z)
    (hwf : ∀ n B, n ∈ (omega : V) → B ⊆ U → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → RelLe L' n x y)
    (hlim : ∀ s x, IsFunc s omega U → x ∈ Rl V → ConvR s x →
      (∀ n, n ∈ (omega : V) → ∃ K, K ∈ (omega : V) ∧
      ∀ i, i ∈ (omega : V) → K ⊆ i → RelLe L' n (app s i) (app s K) ∧
        RelLe L' n (app s K) (app s i)) → x ∈ U) :
    ∃ κ T, IsOrd κ ∧ IsTreeOn T κ ∧ proj T κ = U ∧ IsOD (opair L' U) T := by
  obtain ⟨c, hc1⟩ := exists_collapse (S := prod omega U)
    (R := fun q p => pfst q = pfst p ∧ ¬ RelLe L' (pfst p) (psnd p) (psnd q)) (by prove_def) fun B
      hB ⟨p, hp⟩ => by
      obtain ⟨n, x, hn, hx, rfl⟩ := mem_prod.1 (hB _ hp)
      obtain ⟨y, hy, h1⟩ := hwf n (sep U fun y => opair n y ∈ B) hn (fun _ h => ((mem_sep).1 h).1)
        ⟨x, (mem_sep).2 ⟨hx, hp⟩⟩
      refine ⟨_, ((mem_sep).1 hy).2, fun q hq ⟨h2, h3⟩ => h3 ?_⟩
      obtain ⟨n', z, hn', hz, rfl⟩ := mem_prod.1 (hB _ hq)
      rw [pfst_opair, pfst_opair] at h2
      subst h2
      rw [pfst_opair, psnd_opair, psnd_opair]
      exact h1 z ((mem_sep).2 ⟨hz, hq⟩)
  have hc2 : ∀ {n x w}, n ∈ (omega : V) → x ∈ U →
      (w ∈ app c (opair n x) ↔ ∃ y, y ∈ U ∧ ¬ RelLe L' n x y ∧ w = app c (opair n y)) :=
        fun {n x w} hn hx => by
    rw [hc1 _ (opair_mem_prod.2 ⟨hn, hx⟩)]
    constructor
    · rintro ⟨q, hq, ⟨h2, h3⟩, h4⟩
      obtain ⟨n', y, hn', hy, rfl⟩ := mem_prod.1 hq
      rw [pfst_opair, pfst_opair] at h2
      subst h2
      rw [pfst_opair, psnd_opair, psnd_opair] at h3
      exact ⟨y, hy, h3, h4⟩
    · rintro ⟨y, hy, h3, h4⟩
      refine ⟨_, opair_mem_prod.2 ⟨hn, hy⟩, ⟨by rw [pfst_opair, pfst_opair], ?_⟩, h4⟩
      rwa [pfst_opair, psnd_opair, psnd_opair]
  let ψ : V := lam omega fun n => lam U fun x => app c (opair n x)
  have hψ : ∀ {n x}, n ∈ (omega : V) → x ∈ U → app (app ψ n) x = app c (opair n x) :=
    fun hn hx => by
    rw [app_lam hn, app_lam hx]
  have hrk : IsRkSeq L' U ψ := by
    refine ⟨isFn_lam _, fun n hn => ⟨by rw [app_lam hn]; exact isFn_lam _, fun x hx w => ?_⟩⟩
    rw [hψ hn hx, hc2 hn hx]
    exact exists_congr fun y => and_congr_right fun hy => by rw [hψ hn hy]
  -- the rank functions order `U` as the relations do
  have hsub : ∀ {n x y}, n ∈ (omega : V) → x ∈ U → y ∈ U →
      (app (app ψ n) x ⊆ app (app ψ n) y ↔ RelLe L' n x y) := fun {n x y} hn hx hy => by
    constructor
    · intro h1
      by_contra h2
      exact mem_irrefl _ (h1 _ (((hrk.2 n hn).2 x hx _).2 ⟨y, hy, h2, rfl⟩))
    · intro h1 z hz
      obtain ⟨w, hw, h2, rfl⟩ := ((hrk.2 n hn).2 x hx _).1 hz
      exact ((hrk.2 n hn).2 y hy _).2 ⟨w, hw, fun h3 => h2 (htr n x y w hn hx hy hw h1 h3), rfl⟩
  have htrans : ∀ {n x}, n ∈ (omega : V) → x ∈ U → IsTrans (app (app ψ n) x) :=
    fun {n x} hn hx z hz => by
    obtain ⟨w, hw, h2, rfl⟩ := ((hrk.2 n hn).2 x hx _).1 hz
    exact (hsub hn hw hx).2 ((ht n x w hn hx hw).resolve_left h2)
  have hord : ∀ {n x}, n ∈ (omega : V) → x ∈ U → IsOrd (app (app ψ n) x) := fun {n x} hn hx =>
    ⟨htrans hn hx, fun z hz => by
      obtain ⟨w, hw, -, rfl⟩ := ((hrk.2 n hn).2 x hx _).1 hz
      exact htrans hn hw⟩
  have hsc : IsSemiscale ψ U := by
    refine ⟨hU, fun n hn => (hrk.2 n hn).1, fun n x hn hx => hord hn hx, fun s x hs hx hsx h1 => ?_⟩
    refine hlim s x hs hx hsx fun n hn => ?_
    obtain ⟨K, hK, h2⟩ := h1 n hn
    refine ⟨K, hK, fun i hi hKi => ?_⟩
    have h3 := h2 i hi hKi
    exact ⟨(hsub hn (hs.app_mem hi) (hs.app_mem hK)).1 (h3 ▸ Subset.refl _),
      (hsub hn (hs.app_mem hK) (hs.app_mem hi)).1 (h3 ▸ Subset.refl _)⟩
  obtain ⟨κ, hκ, h1⟩ := hsc.exists_bound
  refine ⟨κ, _, hκ, isTreeOn_smT ψ U κ, (hsc.eq_proj hc h1).symm, ?_⟩
  -- the sequence of the rank functions is unique
  have huniq : ∀ ψ', IsRkSeq L' U ψ' ↔ ψ' = ψ := fun ψ' => by
    refine ⟨fun h => ?_, fun h => h ▸ hrk⟩
    refine h.1.ext hrk.1 fun n hn => (h.2 n hn).1.ext (hrk.2 n hn).1 fun x hx => ?_
    by_contra hcon
    obtain ⟨z, hz, h2⟩ := hwf n (sep U fun x => app (app ψ' n) x ≠ app (app ψ n) x) hn
      (fun _ h => ((mem_sep).1 h).1) ⟨x, (mem_sep).2 ⟨hx, hcon⟩⟩
    obtain ⟨hzU, h3⟩ := (mem_sep).1 hz
    have h4 : ∀ y, y ∈ U → ¬ RelLe L' n z y → app (app ψ' n) y = app (app ψ n) y :=
      fun y hy h5 => by
      by_contra h6; exact h5 (h2 y ((mem_sep).2 ⟨hy, h6⟩))
    refine h3 (SetModel.ext fun w => ?_)
    rw [(h.2 n hn).2 z hzU, (hrk.2 n hn).2 z hzU]
    exact exists_congr fun y => and_congr_right fun hy => and_congr_right fun h5 => by
      rw [h4 y hy h5]
  have h2 : IsOD (opair L' U) L' := .of_opair_left (.self _)
  have h3 : IsOD (opair L' U) U := .of_opair_right (.self _)
  have h4 : IsOD (opair L' U) ψ := IsOD.of_UP (Φ := fun A c z => IsRkSeq (c 0) (c 1) z) (k := 2)
    (c := ![L', U])
    (UP.isRkSeq (.var 0) (.var 1) (.var 2)) (fun i => by fin_cases i <;> assumption) huniq
  exact IsOD.op₃ (F := fun _ a b c => smT a b c) (UT.smT (.var 0) (.var 1) (.var 2)) h4 h3 (.ord hκ)

end Pwo

/-! ### The tree of a scale in `L(B, ℝ)` -/

section ScaleTree

@[defnu] protected theorem UP.hcV (φ : (LP 2).BoundedFormula Empty 1) {m : ℕ}
    {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃)
      (h₄ : UT f₄) :
    UP fun A c => HCV φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) :=
  ((D1.hcV (n := 4) φ (.var 0) (.var 1) (.var 2) (.var 3)).pos.up).subst
    (t := ![f₁, f₂, f₃, f₄]) fun i => by
    fin_cases i <;> assumption

@[defn] protected theorem DP.hcV {V : Type u} [L.Structure V] [IsZF V]
    (φ : (LP 2).BoundedFormula Empty 1) {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin m → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => HCV φ (f₁ c) (f₂ c) (f₃ c) (f₄ c) :=
  ((D1.hcV (n := 4) φ (.var 0) (.var 1) (.var 2) (.var 3)).pos.up.dp ⟨V⟩).subst
    (t := ![f₁, f₂, f₃, f₄]) fun i => by
    fin_cases i <;> assumption

variable {V : Type u} [L.Structure V] [IsZF V] {φ : (LP 2).BoundedFormula Empty 1}
    {θ q A B S U ψ : V}

/-- **A semiscale has a tree that is definable from its relation.** If the relation `≤*` of a
semiscale on `U` is ordinal definable from `q` in `L(B, ℝ)`, then `U` is the projection of a tree on
some `ω × κ` that is ordinal definable from `q` in `L(B, ℝ)`. -/
theorem exists_tree_odIn (hdc : DCon (Rl V)) (hψ : IsSemiscale ψ U) (h : ODIn B q (leStar ψ U)) :
    ∃ κ T, IsOrd κ ∧ IsTreeOn T κ ∧ proj T κ = U ∧ ODIn B q T := by
  obtain ⟨q', L', hq, hL, h1⟩ := h
  let e := InL.emb (opair B (Rl V))
  have hL' : e L' = leStar ψ U := hL
  have hRl : e (Rl _) = Rl V := InL.coe_Rl B
  have hRe : ∀ y, y ∈ Rl V → ∃ y', e y' = y := fun y hy => InL.exists_real B hy
  have h0 := empty_mem_omega (V := classSub (InL (opair B (Rl V))))
  have hle : ∀ {n x y}, n ∈ (omega : classSub (InL (opair B (Rl V)))) → x ∈ Rl _ → y ∈ Rl _ →
      (RelLe L' n x y ↔ e x ∈ U ∧ (e y ∉ U ∨ app (app ψ (e n)) (e x) ⊆ app (app ψ (e n)) (e y))) :=
        fun {n x y} hn hx hy => by
    have h2 := e.mem_omega_iff.2 hn
    have h3 := e.mem_Rl_iff.2 hx
    have h4 := e.mem_Rl_iff.2 hy
    rw [RelLe, ← e.mem_iff, e.map_jn (cstR_mem hn) (jn_mem hx hy), e.map_jn hx hy, e.map_cstR, hL',
      leStar, mem_sep,
      evn_jn (cstR_mem h2) (jn_mem h3 h4), odd_jn (cstR_mem h2) (jn_mem h3 h4), evn_jn h3 h4,
        odd_jn h3 h4,
      app_cstR empty_mem_omega]
    exact and_iff_right (jn_mem (cstR_mem h2) (jn_mem h3 h4))
  let U' : classSub (InL (opair B (Rl V))) := sep (Rl _) fun x => RelLe L' ∅ x x
  have hU' : ∀ {x}, x ∈ U' ↔ x ∈ Rl _ ∧ e x ∈ U := fun {x} => by
    rw [mem_sep]
    refine and_congr_right fun hx => (hle h0 hx hx).trans ⟨And.left, fun h =>
      ⟨h, .inr (Subset.refl _)⟩⟩
  have hle' : ∀ {n x y}, n ∈ (omega : classSub (InL (opair B (Rl V)))) → x ∈ U' → y ∈ U' →
      (RelLe L' n x y ↔ app (app ψ (e n)) (e x) ⊆ app (app ψ (e n)) (e y)) :=
        fun {n x y} hn hx hy => by
    obtain ⟨hx, hx1⟩ := hU'.1 hx
    obtain ⟨hy, hy1⟩ := hU'.1 hy
    rw [hle hn hx hy, and_iff_right hx1, or_iff_right (not_not.2 hy1)]
  have hord : ∀ {n x}, n ∈ (omega : classSub (InL (opair B (Rl V)))) → x ∈ U' →
    IsOrd (app (app ψ (e n)) (e x)) :=
    fun hn hx => hψ.isOrd _ _ (e.mem_omega_iff.2 hn) (hU'.1 hx).2
  obtain ⟨κ, T, hκ, hT, hTU, hTO⟩ := exists_tree_of_relLe (L' := L') (U := U')
    (e.dcon_Rl hRe hdc).ccRl
    (fun x hx => (hU'.1 hx).1)
    (fun n x y hn hx hy => by
      rw [hle' hn hx hy, hle' hn hy hx]
      by_contra hcon
      push Not at hcon
      refine hcon.1 fun z hz => ?_
      exact (hord hn hy).1 _ (not_not.1 (mt ((hord hn hx).not_mem_iff (hord hn hy)).1 hcon.2)) _ hz)
    (fun n x y z hn hx hy hz h2 h3 => by
      rw [hle' hn hx hy] at h2
      rw [hle' hn hy hz] at h3
      rw [hle' hn hx hz]
      exact Subset.trans h2 h3)
    (fun n B' hn hB ⟨x, hx⟩ => by
      obtain ⟨α, hα, ⟨y, hy, hya⟩, h2⟩ := (hord hn (hB x hx)).exists_least
        (P := fun α => ∃ y, y ∈ e B' ∧ app (app ψ (e n)) y = α) ⟨_, e.mem_iff.2 hx, rfl⟩
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      refine ⟨y, hy', fun z hz => (hle' hn (hB y hy') (hB z hz)).2 ?_⟩
      rw [← (hord hn (hB z hz)).not_mem_iff (hord hn (hB y hy')), hya]
      exact fun h3 => h2 _ h3 ⟨_, e.mem_iff.2 hz, rfl⟩)
    (fun s x hs hx hsx h2 => by
      have hs' : IsFunc (e s) omega (e U') := by
        have := e.isFunc_iff.2 hs
        rwa [e.map_omega] at this
      have hs1 : IsFunc (e s) omega U := hs'.isFn.isFunc fun i hi => by
        obtain ⟨z, hz, h3⟩ := e.mem_map.1 (hs'.app_mem hi)
        rw [h3]; exact (hU'.1 hz).2
      refine hU'.2 ⟨hx, hψ.lim (e s) (e x) hs1 (e.mem_Rl_iff.2 hx) (fun k hk => ?_) fun n hn => ?_⟩
      · obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
        obtain ⟨K, hK, h3⟩ := hsx k hk'
        refine ⟨e K, e.mem_omega_iff.2 hK, fun i hi hKi => ?_⟩
        obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
        rw [← e.map_app, ← e.map_app, ← e.map_app, h3 i hi' (e.subset_iff.1 hKi)]
      · obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
        obtain ⟨K, hK, h3⟩ := h2 n hn'
        refine ⟨e K, e.mem_omega_iff.2 hK, fun i hi hKi => ?_⟩
        obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
        obtain ⟨h4, h5⟩ := h3 i hi' (e.subset_iff.1 hKi)
        rw [hle' hn' (hs.app_mem hi') (hs.app_mem hK), e.map_app, e.map_app] at h4
        rw [hle' hn' (hs.app_mem hK) (hs.app_mem hi'), e.map_app, e.map_app] at h5
        exact Subset.antisymm h4 h5)
  refine ⟨e κ, e T, e.isOrd_iff.2 hκ, e.isTreeOn hT, SetModel.ext fun x => ?_, q', T, hq, rfl, ?_⟩
  · have h2 : ∀ {x' : classSub (InL (opair B (Rl V)))}, x' ∈ Rl _ →
      (e x' ∈ proj (e T) (e κ) ↔ e x' ∈ U) := fun {x'} hx => by
      rw [e.mem_proj_iff_of_ord hT (.of_ord hκ), hTU, hU', and_iff_right hx]
    constructor
    · intro hx
      obtain ⟨x', rfl⟩ := hRe x (mem_Rl.2 (mem_proj.1 hx).1)
      exact (h2 (e.mem_Rl_iff.1 (mem_Rl.2 (mem_proj.1 hx).1))).1 hx
    · intro hx
      obtain ⟨x', rfl⟩ := hRe x (hψ.sub x hx)
      exact (h2 (e.mem_Rl_iff.1 (hψ.sub _ hx))).2 hx
  · refine IsOD.trans (.opair h1 ?_) hTO
    exact IsOD.op₁ (F := fun (M : ZModel.{u}) (l : M) => sep (Rl M) fun x => RelLe l ∅ x x)
      (by prove_up) h1

/-- A set of reals that is `Σ²₁(A)` with witnesses of Wadge rank at most the rank of `B` is ordinal
definable from `A` in `L(B, ℝ)`. -/
theorem odIn_of_wLe (h : AD V) (hdc : DCon (Rl V)) (hA : A ⊆ Rl V) (hB : B ⊆ Rl V)
    (hAB : InL (opair B (Rl V)) A)
    (hS : ∀ w, w ∈ S ↔ w ∈ Rl V ∧ ∃ C, C ⊆ Rl V ∧ WLe C B ∧ HCSatR ![A, C] φ ![w]) :
      ODIn B A S := by
  let e := InL.emb (opair B (Rl V))
  have hRl : e (Rl _) = Rl V := InL.coe_Rl B
  have hRe : ∀ y, y ∈ Rl V → ∃ y', e y' = y := fun y hy => InL.exists_real B hy
  obtain ⟨A', rfl⟩ : ∃ z, e z = A := ⟨⟨A, hAB⟩, rfl⟩
  have hw := (e.ad hRe h).isWadgeWo (e.dcon_Rl hRe hdc)
  have hBe : e (InL.set B) = B := rfl
  have hB' : InL.set B ⊆ Rl _ := e.subset_iff.1 (Eq.mpr (congrArg (e (InL.set B) ⊆ ·) hRl) hB)
  let N := classSub (InL (opair B (Rl V)))
  let S' : N := sep (Rl N) fun w => ∃ C : N, C ∈ power (Rl N) ∧ wr C ∈ succ (wr (InL.set B)) ∧
    HCV φ (Rl N) A' C w
  have h1 : IsOD A' S' := IsOD.of_UT (k := 2) (f := fun (M : ZModel.{u}) (c : Fin 2 → M) =>
    sep (Rl M) fun w =>
    ∃ C, C ∈ power (Rl M) ∧ wr C ∈ c 1 ∧ HCV φ (Rl M) (c 0) C w) (by prove_up) (c :=
      ![A', succ (wr (InL.set B))]) fun i => by
      fin_cases i
      exacts [.self _, .ord (isOrd_wr _).succ]
  refine ⟨A', S', rfl, ?_, h1⟩
  have hV : ∀ {C w : N}, C ⊆ Rl N → w ∈ Rl N → (HCV φ (Rl N) A' C w ↔
    HCSatR ![e A', e C] φ ![e w]) :=
      fun {C w} hC hw => by
    have h2 := (D1.hcV (n := 4) φ (.var 0) (.var 1) (.var 2) (.var 3)).endEmb_iff e
      ![Rl _, A', C, w]
    have h3 := hcV_iff (φ := φ) hA (Eq.mp (congrArg (e C ⊆ ·) hRl) (e.subset_iff.2 hC))
      (e.mem_Rl_iff.2 hw)
    exact Iff.trans h2.symm
      (Iff.trans (iff_of_eq (congrArg (fun r => HCV φ r (e A') (e C) (e w)) hRl)) h3)
  have hW : ∀ {C : N}, C ⊆ Rl N → (wr C ∈ succ (wr (InL.set B)) ↔ WLe (e C) B) := fun {C} hC => by
    rw [(isOrd_wr _).mem_succ_iff (isOrd_wr _), hw.wr_subset_iff hC hB', ← e.wLe_iff hRl, hBe]
  refine SetModel.ext fun w => ?_
  change w ∈ e S' ↔ w ∈ S
  rw [hS, e.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw, C, hC, h2, h3⟩ := (mem_sep).1 hw
    have hC' := mem_power.1 hC
    exact ⟨e.mem_Rl_iff.2 hw, e C, Eq.mp (congrArg (e C ⊆ ·) hRl) (e.subset_iff.2 hC'),
      (hW hC').1 h2,
      (hV hC' hw).1 h3⟩
  · rintro ⟨hw, C, hC, h2, h3⟩
    obtain ⟨w, rfl⟩ := hRe w hw
    obtain ⟨a, ha, -, h4⟩ := h2.exists_rd
    obtain ⟨a, rfl⟩ := hRe a ha
    obtain ⟨C, rfl⟩ : ∃ C', e C' = C := ⟨rd (InL.set B) a, (e.map_rd hRl _ _).trans h4.symm⟩
    have hC' : C ⊆ Rl _ := e.subset_iff.1 (Eq.mpr (congrArg (e C ⊆ ·) hRl) hC)
    have hw' := e.mem_Rl_iff.1 hw
    exact ⟨w, (mem_sep).2 ⟨hw', C, mem_power.2 hC', (hW hC').2 h2, (hV hC' hw').2 h3⟩, rfl⟩

/-- **One bound for the witnesses.** Let every function from the reals to `Θ` be bounded. If every
element of a set `S` of reals has a witness for `φ`, then there is a set `B` of reals such that
every element of `S` has a witness that is at most `B` in the Wadge order. -/
theorem exists_wLe_bound (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ)
    (hreg : ∀ f, IsFunc f (Rl V) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl V → app f x ∈ β) (hA : A ⊆ Rl V)
    (hS : ∀ w, w ∈ S → w ∈ Rl V ∧ ∃ C, C ⊆ Rl V ∧ HCSatR ![A, C] φ ![w]) :
    ∃ B, B ⊆ Rl V ∧ ∀ w, w ∈ S → ∃ C, C ⊆ Rl V ∧ WLe C B ∧ HCSatR ![A, C] φ ![w] := by
  have hw := h.isWadgeWo hdc
  let r : V → V := fun w => lst fun α => ∃ C, C ∈ power (Rl V) ∧ wr C = α ∧ HCV φ (Rl V) A C w
  have hr : ∀ w C, C ∈ power (Rl V) → HCV φ (Rl V) A C w → ∃ C, C ∈ power (Rl V) ∧ wr C = r w ∧
      HCV φ (Rl V) A C w := fun w C hC h1 =>
    (lst_spec (P := fun α => ∃ C, C ∈ power (Rl V) ∧ wr C = α ∧ HCV φ (Rl V) A C w) (isOrd_wr C)
      ⟨C, hC, rfl, h1⟩).2.1
  have hrθ : ∀ w, r w ∈ θ := fun w => by
    by_cases h1 : ∃ C, C ∈ power (Rl V) ∧ HCV φ (Rl V) A C w
    · obtain ⟨C, hC, h1⟩ := h1
      obtain ⟨C', hC', h2, -⟩ := hr w C hC h1
      rw [← h2]; exact hw.wr_mem_theta hθ (mem_power.1 hC')
    · rcases lst_eq_iff.1 (rfl : r w = r w) with ⟨-, ⟨C, hC, -, h2⟩, -⟩ | ⟨-, h2⟩
      · exact (h1 ⟨C, hC, h2⟩).elim
      · rw [h2]; exact hθ.1.1 _ hθ.omega_mem _ empty_mem_omega
  obtain ⟨β, hβ, h1⟩ := hreg (lam (Rl V) r) ((isFn_lam _).isFunc fun w hw => by
    rw [app_lam hw]; exact hrθ w)
  obtain ⟨B, hB, rfl⟩ := (hw.range_wr hθ).1 hβ
  refine ⟨B, hB, fun w hwS => ?_⟩
  obtain ⟨hwR, C, hC, h2⟩ := hS w hwS
  obtain ⟨C', hC', h3, h4⟩ := hr w C (mem_power.2 hC) ((hcV_iff hA hC hwR).2 h2)
  have hC'' := mem_power.1 hC'
  refine ⟨C', hC'', (hw.wr_subset_iff hC'' hB).1 ?_, (hcV_iff hA hC'' hwR).1 h4⟩
  have h5 := h1 w hwR
  rw [app_lam hwR, ← h3] at h5
  exact (isOrd_wr B).1 _ h5

end ScaleTree

end DerivedModel
