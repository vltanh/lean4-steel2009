module

public import DerivedModel.Section4.StrongRowbottom

/-!
# Homogeneous sets for the finite sets of ordinals

Rowbottom's theorem for a normal ultrafilter `U` on `κ` (`IsNrm κ U`), in the form in which it gives
the indiscernibles for Remark 6.6 of J. R. Steel, *The derived model theorem*.

* `osz s`: the order type of the set `s` of ordinals. For a finite set it is the number of the
  elements (`osz_mem_omega`), and `s` is the range of an increasing function on it
  (`exists_isUp_osz`).
* `IsNrm.exists_homog_fins`: for a set `S` and a natural number `n` there is a set `C ∈ U` such that
  `S` contains all the finite subsets of `C` with `n` elements or none of them.
* `IsNrm.exists_const_fins`: a function on the finite subsets of `κ` with values in an element of
  `V_κ` is constant on the subsets with `n` elements of some `C ∈ U`.
* `IsNrm.sInter_mem`: the intersection of the elements of `U` in a countable set.
* `IsNrm.closed_mem`: the ordinals that are closed under a function on `κ` form a set in `U`.
* `IsNrm.exists_col_eq`: the collapse of a set that contains `C ∈ U` fixes `κ` and the elements of a
  set in `U`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V] {n : ℕ}

/-- The order type of the set `s` of ordinals. -/
noncomputable def osz (s : V) : V := col s s

@[defn] protected theorem _root_.SetModel.DT.osz {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => osz (f c) := by unfold osz; prove_def

@[defnu] protected theorem _root_.SetModel.UT.osz {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UT fun A c => osz (f A c) := by unfold osz; exact .col hf hf

end Defs

theorem _root_.SetModel.EndEmb.map_osz {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W]
    [IsZF U] (e : EndEmb W U) (s : W) : e (osz s) = osz (e s) := e.map_col s s

section ZF

variable [IsZF V] {κ s n C : V}

theorem ord_of_mem_fins (hκ : IsOrd κ) (hs : s ∈ fins κ) {a : V} (ha : a ∈ s) : IsOrd a :=
  hκ.mem (fins_subset hs a ha)

/-- A finite set `s` of ordinals is the range of an increasing function on its order type. -/
theorem exists_isUp_osz (hs : ∀ a, a ∈ s → IsOrd a) :
    ∃ g, IsUp (osz s) s g ∧ ∀ a, a ∈ s → col s a ∈ osz s ∧ app g (col s a) = a := by
  have hE := isExt_of_isOrd hs
  have h1 : ∀ a, a ∈ s → sUnion (sep s fun b => col s b = col s a) = a := fun a ha =>
    SetModel.ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨b, hb, hz⟩
        obtain ⟨hb, h2⟩ := (mem_sep).1 hb
        rwa [hE.col_inj hb ha h2] at hz
      · exact fun hz => ⟨a, (mem_sep).2 ⟨ha, rfl⟩, hz⟩
  have hF : DT fun c : Fin 1 → V => sUnion (sep s fun b => col s b = c 0) := by prove_def
  have h2 : ∀ i, i ∈ osz s → ∃ a, a ∈ s ∧ i = col s a := fun i hi => by
    obtain ⟨a, ha, -, h⟩ := mem_col.1 hi; exact ⟨a, ha, h⟩
  have h3 : ∀ a, a ∈ s → col s a ∈ osz s := fun a ha => col_mem_col ha ha
  have h4 : ∀ a, a ∈ s → app (lam (osz s) fun i => sUnion (sep s fun b => col s b = i)) (col s a) = a :=
    fun a ha => by rw [app_lam (h3 a ha) hF]; exact h1 a ha
  refine ⟨_, ⟨(isFn_lam _ hF).isFunc fun i hi => ?_, fun i j hi hj hij => ?_⟩,
    fun a ha => ⟨h3 a ha, h4 a ha⟩⟩
  · obtain ⟨a, ha, rfl⟩ := h2 i hi
    rw [h4 a ha]; exact ha
  · obtain ⟨a, ha, rfl⟩ := h2 i hi
    obtain ⟨b, hb, rfl⟩ := h2 j hj
    rw [h4 a ha, h4 b hb]; exact (hE.col_mem_iff ha).1 hij

theorem isOrd_osz (hs : ∀ a, a ∈ s → IsOrd a) : IsOrd (osz s) := isOrd_otp hs

/-- The order type of a finite set of ordinals is a natural number. -/
theorem osz_mem_omega {X : V} (hs : ∀ a, a ∈ s → IsOrd a) (hf : s ∈ fins X) : osz s ∈ (omega : V) := by
  refine ((isOrd_osz hs).mem_or_subset isOrd_omega).resolve_right fun h => ?_
  obtain ⟨g, hg, -⟩ := exists_isUp_osz hs
  refine not_omega_leC_of_mem_fins hf ((leC_of_subset h).trans ⟨g, hg.1, fun i j hi hj h1 => ?_⟩)
  have hO := isOrd_osz hs
  rcases (hO.mem hi).trichotomy (hO.mem hj) with h2 | h2 | h2
  · exact (mem_irrefl _ (h1 ▸ hg.2 _ _ hi hj h2)).elim
  · exact h2
  · exact (mem_irrefl _ (h1 ▸ hg.2 _ _ hj hi h2)).elim

end ZF

namespace IsNrm

variable [IsZFC V] {κ U C n A : V}

/-- **Rowbottom's theorem for finite sets.** For a set `S` and a natural number `n` there is a set
`C ∈ U` such that `S` contains all the subsets of `C` with `n` elements or none of them. -/
theorem exists_homog_fins (h : IsNrm κ U) (hn : n ∈ (omega : V)) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∃ C, C ∈ U ∧ C ⊆ κ ∧ ((∀ s, s ∈ fins C → osz s = n → P s) ∨
      ∀ s, s ∈ fins C → osz s = n → ¬ P s) := by
  have hPd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    DP.comp₁ hP hf
  obtain ⟨C, hC, hCκ, h1⟩ := h.exists_homog hn n (fun a ha => isOrd_omega.mem (isOrd_omega.trans ha hn))
    (.refl n) (sep (funcs n κ) fun g => P (ran g))
  have key : ∀ s, s ∈ fins C → osz s = n → ∃ g, IsUp n C g ∧ ran g = s := fun s hs hsn => by
    have hsC := fins_subset hs
    obtain ⟨g, hg, h2⟩ := exists_isUp_osz fun a ha => h.isOrd.mem (hCκ a (hsC a ha))
    rw [hsn] at hg h2
    refine ⟨g, ⟨hg.1.isFn.isFunc fun i hi => hsC _ (hg.1.app_mem hi), hg.2⟩, SetModel.ext fun a => ?_⟩
    rw [hg.1.isFn.mem_ran_iff]
    exact ⟨fun ⟨i, hi, h3⟩ => h3 ▸ hg.1.app_mem hi, fun ha => ⟨_, (h2 a ha).1, (h2 a ha).2⟩⟩
  have hm : ∀ g, IsUp n C g → (g ∈ sep (funcs n κ) (fun g => P (ran g)) ↔ P (ran g)) := fun g hg =>
    (mem_sep (P := fun g => P (ran g)) (hPd (f := fun c : Fin 1 → V => ran (c 0))
      (by prove_def))).trans (and_iff_right (mem_funcs.2
        (hg.1.isFn.isFunc fun i hi => hCκ _ (hg.1.app_mem hi))))
  refine ⟨C, hC, hCκ, h1.imp (fun h1 s hs hsn => ?_) fun h1 s hs hsn => ?_⟩ <;>
  · obtain ⟨g, hg, rfl⟩ := key s hs hsn
    have := h1 g hg
    rwa [hm g hg] at this

/-- Intersections of two sets in `U`, as subsets of `κ`. -/
theorem inter_mem (h : IsNrm κ U) {C' : V} (hC : C ∈ U) (hC' : C' ∈ U) : C ∩ C' ∈ U :=
  h.ult.inter _ _ hC hC'

theorem sep_mem (h : IsNrm κ U) {P : V → Prop} (hC : C ∈ U) (h1 : ∀ α, α ∈ C → α ∈ κ → P α)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : sep κ P ∈ U :=
  h.cm.up _ _ (h.inter_mem hC h.self) (fun z hz => (mem_sep hP).2
    ⟨(mem_inter.1 hz).2, h1 z (mem_inter.1 hz).1 (mem_inter.1 hz).2⟩)
    fun _ hz => ord_mem_Vs h.inacc.isLim ((mem_sep hP).1 hz).1

theorem ne_empty (h : IsNrm κ U) (hC : C ∈ U) : ∃ α, α ∈ C :=
  h.cm.exists_mem (ord_mem_Vs h.inacc.isLim (empty_mem_lim h.inacc.isLim)) hC

/-- A set in `U` has finite subsets with any number of elements. -/
theorem exists_fins (h : IsNrm κ U) (hC : C ∈ U) (hn : n ∈ (omega : V)) :
    ∃ s, s ∈ fins C ∧ osz s = n := by
  have h0 : C ∩ κ ∈ U := h.inter_mem hC h.self
  obtain ⟨c, hc⟩ := h.exists_enum h0 fun z hz => (mem_inter.1 hz).2
  have hnκ : n ∈ κ := h.isOrd.trans hn h.inacc.2.1
  have hsub : ∀ i, i ∈ n → i ∈ κ := fun i hi => h.isOrd.trans hi hnκ
  have hcC : ∀ i, i ∈ n → app c i ∈ C ∩ κ := fun i hi => hc.1.app_mem (hsub i hi)
  have hm : ∀ z, z ∈ repl n (app c) ↔ ∃ i, i ∈ n ∧ z = app c i := fun z => mem_repl
  have ho : ∀ a, a ∈ repl n (app c) → IsOrd a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := (hm a).1 ha
    exact h.isOrd.mem (mem_inter.1 (hcC i hi)).2
  refine ⟨repl n (app c), repl_mem_fins (self_mem_fins hn) (fun i hi =>
    (mem_inter.1 (hcC i hi)).1) (by prove_def), ?_⟩
  have key : ∀ i, i ∈ (omega : V) → i ∈ n → col (repl n (app c)) (app c i) = i := by
    refine fun i hi => isOrd_omega.mem hi |>.induction (P := fun i => i ∈ n →
      col (repl n (app c)) (app c i) = i) (fun i hio ih hin => SetModel.ext fun z => ?_) (by prove_def)
    rw [mem_col]
    constructor
    · rintro ⟨a, ha', ha, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (hm a).1 ha
      have hji : j ∈ i := by
        rcases ((isOrd_of_mem_omega hn).mem hj).trichotomy hio with h1 | h1 | h1
        · exact h1
        · exact (mem_irrefl _ (h1 ▸ ha')).elim
        · exact (mem_irrefl _ ((ho _ ha).trans ha'
            (hc.2 _ _ (hsub i hin) (hsub j hj) h1))).elim
      rw [ih j hji hj]; exact hji
    · intro hz
      have hzn := (isOrd_of_mem_omega hn).trans hz hin
      exact ⟨app c z, hc.2 _ _ (hsub z hzn) (hsub i hin) hz, (hm _).2 ⟨z, hzn, rfl⟩,
        (ih z hz hzn).symm⟩
  refine SetModel.ext fun z => ?_
  rw [osz, mem_col]
  constructor
  · rintro ⟨a, ha, -, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (hm a).1 ha
    rw [key i (isOrd_omega.trans hi hn) hi]; exact hi
  · intro hz
    exact ⟨app c z, (hm _).2 ⟨z, hz, rfl⟩, (hm _).2 ⟨z, hz, rfl⟩,
      (key z (isOrd_omega.trans hz hn) hz).symm⟩

/-- A function on the finite subsets of `κ` with values in an element of `V_κ` is constant on the
subsets with `n` elements of a set in `U`. -/
theorem exists_const_fins (h : IsNrm κ U) (hn : n ∈ (omega : V)) (hA : A ∈ Vs κ) {F : V → V}
    (hFA : ∀ s, s ∈ fins κ → osz s = n → F s ∈ A)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ C, C ∈ U ∧ C ⊆ κ ∧ ∃ a, a ∈ A ∧ ∀ s, s ∈ fins C → osz s = n → F s = a := by
  have hF' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨D, -, hD⟩ := exists_fn (R := fun a C => C ∈ U ∧ C ⊆ κ ∧
    ((∀ s, s ∈ fins C → osz s = n → F s = a) ∨ ∀ s, s ∈ fins C → osz s = n → ¬ F s = a)) A
    fun a _ => h.exists_homog_fins hn (P := fun s => F s = a)
  have h1 := h.cm.inter A D hA fun a ha => (hD a ha).1
  have h2 := h.inter_mem h1 h.self
  have h3 : ∀ s, s ∈ fins (sep (Vs κ) (fun y => ∀ a, a ∈ A → y ∈ app D a) ∩ κ) →
      s ∈ fins κ ∧ ∀ a, a ∈ A → s ∈ fins (app D a) := fun s hs =>
    ⟨fins_mono (fun z hz => (mem_inter.1 hz).2) s hs, fun a ha =>
      fins_mono (fun z hz => ((mem_sep (P := fun y => ∀ a, a ∈ A → y ∈ app D a)).1
        (mem_inter.1 hz).1).2 a ha) s hs⟩
  obtain ⟨s₀, hs₀, hsn⟩ := h.exists_fins h2 hn
  have h4 := hFA s₀ (h3 s₀ hs₀).1 hsn
  refine ⟨_, h2, fun z hz => (mem_inter.1 hz).2, F s₀, h4, fun s hs hs' => ?_⟩
  exact (hD _ h4).2.2.resolve_right (fun h5 => h5 s₀ ((h3 s₀ hs₀).2 _ h4) hsn rfl) s
    ((h3 s hs).2 _ h4) hs'

/-- The ordinals that are closed under a function on `κ` form a set in `U`. -/
theorem closed_mem (h : IsNrm κ U) {f : V} (hf : ∀ ξ, ξ ∈ κ → app f ξ ∈ κ) :
    sep κ (fun α => ∀ ξ, ξ ∈ α → app f ξ ∈ α) ∈ U := by
  have h1 := h.diag (lam κ fun ξ => sep κ fun β => app f ξ ∈ β) fun ξ hξ => by
    rw [app_lam hξ]; exact h.gt _ (hf ξ hξ)
  refine h.sep_mem h1 fun α hα hακ ξ hξ => ?_
  have h2 := ((mem_sep).1 hα).2 ξ hξ
  rw [app_lam (h.isOrd.trans hξ hακ)] at h2
  exact ((mem_sep).1 h2).2

/-- The intersection of fewer than `κ` sets in `U`, given as the values of a function. -/
theorem iInter_mem (h : IsNrm κ U) {I F : V} (hI : I ∈ Vs κ) (hF : ∀ i, i ∈ I → app F i ∈ U) :
    sep κ (fun α => ∀ i, i ∈ I → α ∈ app F i) ∈ U :=
  h.sep_mem (h.cm.inter I F hI hF) fun _ hα _ => ((mem_sep).1 hα).2

/-- The intersection of the elements of `U` in a countable set. -/
theorem sInter_mem (h : IsNrm κ U) {m : V} (hm : m ≼ᶜ omega) :
    sep κ (fun α => ∀ Z, Z ∈ U → Z ∈ m → α ∈ Z) ∈ U := by
  obtain ⟨e, he, hinj⟩ := hm
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun i Z => Z ∈ U ∧ ∀ Z', Z' ∈ U → Z' ∈ m → app e Z' = i →
    Z' = Z) omega fun i _ => by
      by_cases h1 : ∃ Z, Z ∈ U ∧ Z ∈ m ∧ app e Z = i
      · obtain ⟨Z, hZ, hZm, rfl⟩ := h1
        exact ⟨Z, hZ, fun Z' _ hZ' h2 => hinj _ _ hZ' hZm h2⟩
      · exact ⟨κ, h.self, fun Z' h2 h3 h4 => (h1 ⟨Z', h2, h3, h4⟩).elim⟩
  refine h.sep_mem (h.iInter_mem (ord_mem_Vs h.inacc.isLim h.inacc.2.1) fun i hi => (hF i hi).1)
    fun α hα _ Z hZ hZm => ?_
  rw [(hF _ (he.app_mem hZm)).2 Z hZ hZm rfl]
  exact ((mem_sep).1 hα).2 _ (he.app_mem hZm)

/-- Let `C ∈ U`. The collapse of a set that contains `C` fixes `κ` and the elements of a set
`E ∈ U`, which depends only on `C`. -/
theorem exists_col_eq (h : IsNrm κ U) (hC : C ∈ U) (hCκ : C ⊆ κ) :
    ∃ E, E ∈ U ∧ E ⊆ C ∧ ∀ m, C ⊆ m → col m κ = κ ∧ ∀ α, α ∈ E → col m α = α := by
  obtain ⟨c, hc⟩ := h.exists_enum hC hCκ
  have h1 := h.closed_mem fun ξ hξ => hCκ _ (hc.1.app_mem hξ)
  refine ⟨_, h.inter_mem hC h1, fun z hz => (mem_inter.1 hz).1, fun m hm => ?_⟩
  have key : ∀ ξ, IsOrd ξ → ξ ∈ κ → ξ ⊆ col m (app c ξ) := fun ξ hξ =>
    hξ.induction (P := fun ξ => ξ ∈ κ → ξ ⊆ col m (app c ξ)) (fun ξ hξ ih hξκ η hη => by
      have hηκ := h.isOrd.trans hη hξκ
      have h2 := col_mem_col (hc.2 η ξ hηκ hξκ hη) (hm _ (hc.1.app_mem hηκ))
      exact (hξ.mem hη).mem_of_subset_of_mem (IsOrd.col (h.isOrd.mem (hCκ _ (hc.1.app_mem hξκ)))).1
        (ih η hη hηκ) h2) (by prove_def)
  have key' : ∀ α, IsOrd α → α ⊆ κ → (∀ ξ, ξ ∈ α → app c ξ ∈ α) → col m α = α := fun α hα hακ h2 =>
    SetModel.ext fun ξ => ⟨hα.col.2 ξ, fun hξ => by
      have h3 := col_mem_col (h2 ξ hξ) (hm _ (hc.1.app_mem (hακ _ hξ)))
      exact (hα.mem hξ).mem_of_subset_of_mem hα.col.1 (key ξ (hα.mem hξ) (hακ _ hξ)) h3⟩
  refine ⟨key' κ h.isOrd (Subset.refl _) fun ξ hξ => hCκ _ (hc.1.app_mem hξ), fun α hα => ?_⟩
  obtain ⟨h2, h3⟩ := (mem_sep).1 (mem_inter.1 hα).2
  exact key' α (h.isOrd.mem h2) (h.isOrd.1 α h2) h3

end IsNrm

end DerivedModel
