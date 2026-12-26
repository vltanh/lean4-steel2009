module

public import DerivedModel.Section6.Absorption
public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section2.MeasureLemmas

/-!
# The hereditarily countable sets of two models with the same reals

* `isHC_iff`, `IsHC.mem`, `IsHC.upair`, `IsHC.opair`, `isHC_of_isFunc`, `isHC_of_mem_Rl`,
  `IsHC.of_countable`: closure properties of the hereditarily countable sets.
* `EndEmb.exists_of_isHC`: if every real of `U` belongs to `W`, then every hereditarily countable
  set of `U` belongs to `W`. `EndEmb.isHC_iff`: in this case `W` and `U` have the same hereditarily
  countable sets.
* `HCSat.iff_of_emb`: in this case the structures `(HC, ∈, A)` of the two models satisfy the same
  formulas.
* `UP.hcSat`: one formula defines the satisfaction of `φ` in `(HC, ∈, A)` in all models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Closure properties -/

section Closure

variable {V : Type u} [L.Structure V] [IsZF V] {x y t : V}

theorem isHC_of_subset (ht : IsTrans t) (h : x ⊆ t) (hc : t ≼ᶜ omega) : IsHC x :=
  LeC.trans (leC_of_subset (tc_subset ht h)) hc

theorem IsHC.mem (hx : IsHC x) (h : y ∈ x) : IsHC y :=
  LeC.trans (leC_of_subset (tc_mono (subset_tc x y h))) hx

theorem IsHC.subset (hx : IsHC x) (h : y ⊆ x) : IsHC y :=
  isHC_of_subset (isTrans_tc x) (fun z hz => subset_tc x z (h z hz)) hx

theorem IsHC.leC (hx : IsHC x) : x ≼ᶜ omega := LeC.trans (leC_of_subset (subset_tc x)) hx

theorem IsHC.union (hx : IsHC x) (hy : IsHC y) : IsHC (x ∪ y) := by
  refine isHC_of_subset (t := tc x ∪ tc y) (fun z hz w hw => ?_) (fun z hz => ?_)
    (union_leC_omega hx hy)
  · exact mem_union.2 ((mem_union.1 hz).imp (fun h => isTrans_tc x z h w hw)
      fun h => isTrans_tc y z h w hw)
  · exact mem_union.2 ((mem_union.1 hz).imp (subset_tc x z) (subset_tc y z))

theorem IsHC.upair (hx : IsHC x) (hy : IsHC y) : IsHC (upair x y) := by
  refine isHC_of_subset (t := SetModel.upair x y ∪ (tc x ∪ tc y)) (fun z hz w hw => ?_)
    (fun z hz => mem_union.2 (.inl hz)) (union_leC_omega (upair_leC_omega _ _)
      (union_leC_omega hx hy))
  refine mem_union.2 (.inr (mem_union.2 ?_))
  rcases mem_union.1 hz with h | h
  · rcases mem_upair.1 h with rfl | rfl
    · exact .inl (subset_tc _ _ hw)
    · exact .inr (subset_tc _ _ hw)
  · exact (mem_union.1 h).imp (fun h => isTrans_tc x z h w hw) fun h => isTrans_tc y z h w hw

theorem IsHC.opair (hx : IsHC x) (hy : IsHC y) : IsHC (opair x y) :=
  (hx.upair hx).upair (hx.upair hy)

theorem isHC_omega : IsHC (omega : V) :=
  isHC_of_subset isOrd_omega.1 (Subset.refl _) (.refl _)

theorem isHC_empty : IsHC (∅ : V) := isHC_omega.mem empty_mem_omega

/-- A countable ordinal is hereditarily countable. -/
theorem IsHC.of_ord (hx : IsOrd x) (h : x ≼ᶜ omega) : IsHC x :=
  isHC_of_subset hx.1 (Subset.refl _) h

/-- A function between hereditarily countable sets is hereditarily countable. -/
theorem isHC_of_isFunc {F : V} (hf : IsFunc F x y) (hx : IsHC x) (hy : IsHC y) : IsHC F := by
  have hT : IsHC (tc x ∪ tc y) := by
    refine isHC_of_subset (t := tc x ∪ tc y) (fun a ha b hb => ?_) (Subset.refl _) (union_leC_omega hx hy)
    rcases mem_union.1 ha with ha | ha
    · exact mem_union.2 (.inl (isTrans_tc x a ha b hb))
    · exact mem_union.2 (.inr (isTrans_tc y a ha b hb))
  set T : V := tc x ∪ tc y
  have hTt : IsTrans T := fun a ha b hb => by
    rcases mem_union.1 ha with ha | ha
    · exact mem_union.2 (.inl (isTrans_tc x a ha b hb))
    · exact mem_union.2 (.inr (isTrans_tc y a ha b hb))
  have hTT : prod T T ≼ᶜ omega := (prod_leC hT.leC hT.leC).trans omega_prod_leC
  set P : V := repl (prod T T) fun p => upair (pfst p) (psnd p) with hPdef
  set Q : V := repl (prod T T) fun p => opair (pfst p) (psnd p) with hQdef
  have hP : ∀ {a b}, a ∈ T → b ∈ T → upair a b ∈ P := fun {a b} ha hb =>
    (mem_repl).2 ⟨opair a b, opair_mem_prod.2 ⟨ha, hb⟩, by rw [pfst_opair, psnd_opair]⟩
  have hQ : ∀ {a b}, a ∈ T → b ∈ T → opair a b ∈ Q := fun {a b} ha hb =>
    (mem_repl).2 ⟨opair a b, opair_mem_prod.2 ⟨ha, hb⟩, by rw [pfst_opair, psnd_opair]⟩
  refine isHC_of_subset (t := T ∪ P ∪ Q) (fun u hu z hz => ?_) (fun p hp => ?_)
    (union_leC_omega (union_leC_omega hT.leC ((repl_leC_of_leC_ord isOrd_omega hTT (by prove_def)).trans hTT))
      ((repl_leC_of_leC_ord isOrd_omega hTT (by prove_def)).trans hTT))
  · rcases mem_union.1 hu with hu | hu
    · rcases mem_union.1 hu with hu | hu
      · exact mem_union.2 (.inl (mem_union.2 (.inl (hTt u hu z hz))))
      · obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hu
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hq
        rw [pfst_opair, psnd_opair, mem_upair] at hz
        exact mem_union.2 (.inl (mem_union.2 (.inl (hz.elim (· ▸ ha) (· ▸ hb)))))
    · obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hu
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hq
      rw [pfst_opair, psnd_opair, SetModel.opair, mem_upair] at hz
      refine mem_union.2 (.inl (mem_union.2 (.inr ?_)))
      rcases hz with rfl | rfl
      · exact hP ha ha
      · exact hP ha hb
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hf.1 p hp)
    exact mem_union.2 (.inr (hQ (mem_union.2 (.inl (subset_tc x a ha))) (mem_union.2 (.inr (subset_tc y b hb)))))

end Closure

/-- A countable set of hereditarily countable sets is hereditarily countable. -/
theorem IsHC.of_countable {V : Type u} [L.Structure V] [IsZFC V] {x : V} (hx : x ≼ᶜ omega)
    (h : ∀ y, y ∈ x → IsHC y) : IsHC x := by
  have h1 : bigU x tc ≼ᶜ omega := (bigU_leC (by prove_def) h).trans
    ((prod_leC hx (.refl _)).trans omega_prod_leC)
  refine isHC_of_subset (t := x ∪ bigU x tc) (fun z hz w hw => ?_)
    (fun z hz => mem_union.2 (.inl hz)) (union_leC_omega hx h1)
  refine mem_union.2 (.inr ((mem_bigU (by prove_def)).2 ?_))
  rcases mem_union.1 hz with h | h
  · exact ⟨z, h, subset_tc z w hw⟩
  · obtain ⟨y, hy, h2⟩ := (mem_bigU (by prove_def)).1 h
    exact ⟨y, hy, isTrans_tc y z h2 w hw⟩

/-- A real is hereditarily countable: it is a subset of `V_ω`. -/
theorem isHC_of_mem_Rl {V : Type u} [L.Structure V] [IsZFC V] {x : V} (hx : x ∈ Rl V) : IsHC x := by
  refine isHC_of_subset (isTrans_Vs isOrd_omega) (fun z hz => ?_) Vs_omega_leC
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hx).1 z hz)
  exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)

/-! ### The truth definition -/

section Sat

variable {V : Type u} [L.Structure V] [IsZF V] {k n : ℕ} {A : Fin k → V} {c : Fin n → HC V}

/-- The terms of `LP k` are variables. -/
theorem exists_var_LP (t : (LP k).Term (Empty ⊕ Fin n)) : ∃ i, t = .var (.inr i) := by
  cases t with
  | var i => rcases i with i | i
             · exact i.elim
             · exact ⟨i, rfl⟩
  | func f _ => exact f.elim

theorem hcSat_equal {i j : Fin n} : HCSat A (.equal (.var (.inr i)) (.var (.inr j))) c ↔
    (c i).1 = (c j).1 := Subtype.ext_iff

theorem hcSat_mem {ts : Fin 2 → (LP k).Term (Empty ⊕ Fin n)} {i j : Fin n}
    (hi : ts 0 = .var (.inr i)) (hj : ts 1 = .var (.inr j)) :
    HCSat A (.rel (RelP.mem : (LP k).Relations 2) ts) c ↔ (c i).1 ∈ (c j).1 := by
  let _ := hcStr A
  change (((ts 0).realize (Sum.elim Empty.elim c) : HC V)).1 ∈
    (((ts 1).realize (Sum.elim Empty.elim c) : HC V)).1 ↔ _
  rw [hi, hj]; rfl

theorem hcSat_pred {m : Fin k} {ts : Fin 1 → (LP k).Term (Empty ⊕ Fin n)} {i : Fin n}
    (hi : ts 0 = .var (.inr i)) :
    HCSat A (.rel (RelP.pred m : (LP k).Relations 1) ts) c ↔ (c i).1 ∈ A m := by
  let _ := hcStr A
  change (((ts 0).realize (Sum.elim Empty.elim c) : HC V)).1 ∈ A m ↔ _
  rw [hi]; rfl

theorem hcSat_imp {φ ψ : (LP k).BoundedFormula Empty n} :
    HCSat A (φ.imp ψ) c ↔ (HCSat A φ c → HCSat A ψ c) := Iff.rfl

theorem hcSat_all {φ : (LP k).BoundedFormula Empty (n + 1)} :
    HCSat A φ.all c ↔ ∀ x : HC V, HCSat A φ (Fin.snoc (α := fun _ => HC V) c x) := Iff.rfl

theorem hcSnoc_val {x : HC V} {i : Fin (n + 1)} : ((Fin.snoc (α := fun _ => HC V) c x) i).1 =
    (Fin.snoc (α := fun _ => V) (fun i => (c i).1) x.1 : Fin (n + 1) → V) i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem HCSat.congr {A' : Fin k → V} {φ : (LP k).BoundedFormula Empty n} {d : Fin n → HC V}
    (h : A = A') (h' : ∀ i, (c i).1 = (d i).1) : HCSat A φ c ↔ HCSat A' φ d := by
  obtain rfl : c = d := funext fun i => Subtype.ext (h' i)
  rw [h]

end Sat

/-! ### Two models with the same reals -/

section Emb

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

include e

/-- If every real of `U` belongs to `W`, then every relation of `U` on `ω` belongs to `W`. -/
theorem _root_.SetModel.EndEmb.exists_of_subset_prod (hR : ∀ r, r ∈ Rl U → ∃ x, e x = r) {E : U}
    (hE : E ⊆ prod omega omega) : ∃ x, e x = E := by
  classical
  obtain ⟨f, hf, hf'⟩ := exists_enum_pairs (V := W)
  have hd : DT fun c : Fin 1 → U => if app (e f) (c 0) ∈ E then succ (∅ : U) else ∅ :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  obtain ⟨r, hr⟩ := hR (lam omega fun n => if app (e f) n ∈ E then succ (∅ : U) else ∅)
    (mem_Rl.2 (isFunc_lam (fun n _ => by
      by_cases h : app (e f) n ∈ E
      · rw [ite_eq_left h]; exact succ_mem_omega empty_mem_omega
      · rw [ite_eq_right h]; exact empty_mem_omega) hd))
  have hr' : ∀ n, n ∈ (omega : W) → (app r n ≠ ∅ ↔ e (app f n) ∈ E) := fun n hn => by
    rw [Ne, ← e.eq_iff, e.map_app, hr, e.map_empty, app_lam (e.mem_omega_iff.2 hn) hd, ← e.map_app]
    by_cases h : e (app f n) ∈ E
    · rw [ite_eq_left h]; exact iff_of_true (succ_ne_empty _) h
    · rw [ite_eq_right h]; exact iff_of_false (fun h1 => h1 rfl) h
  refine ⟨sep (prod omega omega) fun p => ∃ n, n ∈ (omega : W) ∧ app f n = p ∧ app r n ≠ ∅,
    e.eq_of fun u => ⟨fun hu => ?_, ?_⟩⟩
  · have h1 := hE u hu
    rw [← e.map_omega, ← e.map_prod] at h1
    obtain ⟨p, hp, rfl⟩ := e.mem_map.1 h1
    obtain ⟨n, hn, h2⟩ := hf' p hp
    exact ⟨p, (mem_sep).2 ⟨hp, n, hn, h2, (hr' n hn).2 (h2 ▸ hu)⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨-, n, hn, rfl, h2⟩ := (mem_sep).1 hp
    exact (hr' n hn).1 h2

/-- Let every real of `U` belong to `W`, and let `t` be a countable transitive set of `U`. Some
function of `W` on `ω` has all elements of `t` among its values. -/
theorem _root_.SetModel.EndEmb.exists_enum_of_trans (hR : ∀ r, r ∈ Rl U → ∃ x, e x = r) {t : U}
    (ht : IsTrans t) (hc : t ≼ᶜ omega) :
    ∃ c : W, ∀ a, a ∈ t → ∃ j, j ∈ (omega : W) ∧ a = e (app c j) := by
  obtain ⟨h, hh, hhi⟩ := hc
  let E : U := sep (prod omega omega) fun p => ∃ a b, a ∈ t ∧ b ∈ t ∧ a ∈ b ∧
    p = opair (app h a) (app h b)
  have hE : ∀ i j, opair i j ∈ E ↔ ∃ a b, a ∈ t ∧ b ∈ t ∧ a ∈ b ∧ i = app h a ∧ j = app h b := by
    intro i j
    rw [mem_sep, opair_mem_prod]
    simp only [opair_inj]
    refine ⟨fun h => h.2, fun ⟨a, b, ha, hb, hab, h1, h2⟩ =>
      ⟨⟨h1 ▸ hh.app_mem ha, h2 ▸ hh.app_mem hb⟩, a, b, ha, hb, hab, h1, h2⟩⟩
  obtain ⟨E', hE'⟩ := e.exists_of_subset_prod hR (E := E) fun p hp => ((mem_sep).1 hp).1
  have hEE : ∀ i j, opair i j ∈ E' ↔ opair (e i) (e j) ∈ E := fun i j => by
    rw [← hE', ← e.map_opair, e.mem_iff]
  obtain ⟨c, hc⟩ := exists_collapse (S := (omega : W)) (R := fun i j => opair i j ∈ E')
    (by prove_def) fun B hB ⟨b, hb⟩ => by
      by_cases h1 : ∃ a, a ∈ t ∧ app h a ∈ e B
      · obtain ⟨a, ha, h2⟩ := h1
        -- an element of minimal rank
        obtain ⟨m, hm, hm'⟩ : ∃ m, (m ∈ t ∧ app h m ∈ e B) ∧ ∀ y, y ∈ m → ¬ (y ∈ t ∧ app h y ∈ e B) := by
          by_contra hcon
          push Not at hcon
          refine mem_induction (P := fun x => ¬ (x ∈ t ∧ app h x ∈ e B)) (by prove_def)
            (fun x ih hx => ?_) a ⟨ha, h2⟩
          obtain ⟨y, hy, h3⟩ := hcon x hx
          exact ih y hy h3
        obtain ⟨i, hi, h3⟩ := e.mem_map.1 hm.2
        refine ⟨i, hi, fun j hj h4 => ?_⟩
        rw [hEE, hE] at h4
        obtain ⟨a', b', ha', hb', hab, h5, h6⟩ := h4
        rw [← h3] at h6
        obtain rfl := hhi _ _ hm.1 hb' h6
        exact hm' a' hab ⟨ha', h5 ▸ e.mem_iff.2 hj⟩
      · refine ⟨b, hb, fun j hj h4 => h1 ?_⟩
        rw [hEE, hE] at h4
        obtain ⟨a', b', ha', hb', hab, h5, h6⟩ := h4
        exact ⟨b', hb', h6 ▸ e.mem_iff.2 hb⟩
  have key : ∀ a, a ∈ t → app (e c) (app h a) = a := fun a => by
    refine mem_induction (P := fun a => a ∈ t → app (e c) (app h a) = a) (by prove_def)
      (fun a ih ha => ?_) a
    have h1 := hh.app_mem ha
    rw [← e.map_omega] at h1
    obtain ⟨i, hi, h2⟩ := e.mem_map.1 h1
    rw [h2, ← e.map_app]
    refine e.eq_of fun u => ⟨fun hu => ?_, ?_⟩
    · have hut := ht a ha u hu
      have h3 := hh.app_mem hut
      rw [← e.map_omega] at h3
      obtain ⟨j, hj, h4⟩ := e.mem_map.1 h3
      refine ⟨app c j, (hc i hi _).2 ⟨j, hj, (hEE j i).2 ((hE _ _).2
        ⟨u, a, hut, ha, hu, h4.symm, h2.symm⟩), rfl⟩, ?_⟩
      rw [e.map_app, ← h4, ih u hu hut]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨j, hj, h3, rfl⟩ := (hc i hi _).1 hw
      obtain ⟨a', b', ha', hb', hab, h5, h6⟩ := (hE _ _).1 ((hEE _ _).1 h3)
      rw [← h2] at h6
      obtain rfl := hhi _ _ ha hb' h6
      rw [e.map_app, h5, ih a' hab ha']
      exact hab
  refine ⟨c, fun a ha => ?_⟩
  have h1 := hh.app_mem ha
  rw [← e.map_omega] at h1
  obtain ⟨i, hi, h2⟩ := e.mem_map.1 h1
  exact ⟨i, hi, by rw [e.map_app, ← h2, key a ha]⟩

/-- **Models with the same reals have the same hereditarily countable sets.** -/
theorem _root_.SetModel.EndEmb.exists_of_isHC (hR : ∀ r, r ∈ Rl U → ∃ x, e x = r) {y : U}
    (hy : IsHC y) : ∃ x, IsHC x ∧ e x = y := by
  have ht : IsTrans (tc y ∪ upair y y) := fun z hz w hw => by
    rcases mem_union.1 hz with h | h
    · exact mem_union.2 (.inl (isTrans_tc y z h w hw))
    · rw [mem_upair, or_self] at h
      exact mem_union.2 (.inl (subset_tc y w (h ▸ hw)))
  obtain ⟨c, hc⟩ := e.exists_enum_of_trans hR ht (union_leC_omega hy (singleton_leC_omega y))
  obtain ⟨j, hj, h1⟩ := hc y (mem_union.2 (.inr (by simp)))
  refine ⟨app c j, ?_, h1.symm⟩
  refine leC_of_surj_ord isOrd_omega (F := app c) fun b hb => ?_
  have h2 : e b ∈ tc y := by rw [h1, ← e.map_tc, e.mem_iff]; exact hb
  obtain ⟨i, hi, h3⟩ := hc _ (mem_union.2 (.inl h2))
  exact ⟨i, hi, (e.eq_iff.1 h3).symm⟩

theorem _root_.SetModel.EndEmb.isHC {x : W} (hx : IsHC x) : IsHC (e x) := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨e f, ?_⟩
  rw [← e.map_tc, ← e.map_omega]
  exact e.isInj_iff.2 hf

theorem _root_.SetModel.EndEmb.isHC_iff (hR : ∀ r, r ∈ Rl U → ∃ x, e x = r) {x : W} :
    IsHC (e x) ↔ IsHC x := by
  refine ⟨fun h => ?_, e.isHC⟩
  obtain ⟨y, hy, h1⟩ := e.exists_of_isHC hR h
  exact e.eq_iff.1 h1 ▸ hy

/-- **The structures `(HC, ∈, A)` of two models with the same reals.** If every real of `U` belongs
to `W` and `B_i ∩ W = A_i` on the hereditarily countable sets, then the structures satisfy the same
formulas. -/
theorem HCSat.iff_of_emb (hR : ∀ r, r ∈ Rl U → ∃ x, e x = r) {k : ℕ} {A : Fin k → W} {B : Fin k → U}
    (hAB : ∀ i x, IsHC x → (e x ∈ B i ↔ x ∈ A i)) {n : ℕ} (φ : (LP k).BoundedFormula Empty n)
    (c : Fin n → HC W) (d : Fin n → HC U) (hcd : ∀ i, (d i).1 = e (c i).1) :
    HCSat A φ c ↔ HCSat B φ d := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := exists_var_LP t₁
    obtain ⟨j, rfl⟩ := exists_var_LP t₂
    rw [hcSat_equal, hcSat_equal, hcd, hcd, e.eq_iff]
  | rel R ts =>
    cases R with
    | mem =>
      obtain ⟨i, hi⟩ := exists_var_LP (ts 0)
      obtain ⟨j, hj⟩ := exists_var_LP (ts 1)
      rw [hcSat_mem hi hj, hcSat_mem hi hj, hcd, hcd, e.mem_iff]
    | pred m =>
      obtain ⟨i, hi⟩ := exists_var_LP (ts 0)
      rw [hcSat_pred hi, hcSat_pred hi, hcd, hAB m _ (c i).2]
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ c d hcd) (ih₂ c d hcd)
  | all φ ih =>
    rw [hcSat_all, hcSat_all]
    have h1 : ∀ (x : HC W) (y : HC U), y.1 = e x.1 → ∀ i,
        ((Fin.snoc (α := fun _ => HC U) d y) i).1 = e ((Fin.snoc (α := fun _ => HC W) c x) i).1 := by
      intro x y hxy i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last, hxy]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hcd]
    refine ⟨fun h y => ?_, fun h x => ?_⟩
    · obtain ⟨x, hx, hxy⟩ := e.exists_of_isHC hR y.2
      exact (ih _ _ (h1 ⟨x, hx⟩ y hxy.symm)).1 (h ⟨x, hx⟩)
    · exact (ih _ _ (h1 x ⟨e x.1, e.isHC x.2⟩ rfl)).2 (h ⟨e x.1, e.isHC x.2⟩)

end Emb

/-! ### One formula for the satisfaction in all models -/

/-- The satisfaction of `φ` in `(HC, ∈, A)`, for hereditarily countable parameters. -/
def HCSat' {V : Type u} [L.Structure V] [IsZF V] {k n : ℕ} (A : Fin k → V)
    (φ : (LP k).BoundedFormula Empty n) (x : Fin n → V) : Prop :=
  ∃ c : Fin n → HC V, (∀ i, (c i).1 = x i) ∧ HCSat A φ c

theorem hcSat'_iff {V : Type u} [L.Structure V] [IsZF V] {k n : ℕ} {A : Fin k → V}
    {φ : (LP k).BoundedFormula Empty n} {c : Fin n → HC V} :
    HCSat' A φ (fun i => (c i).1) ↔ HCSat A φ c := by
  refine ⟨fun ⟨d, h1, h2⟩ => ?_, fun h => ⟨c, fun _ => rfl, h⟩⟩
  obtain rfl : d = c := funext fun i => Subtype.ext (h1 i)
  exact h2

theorem hcSat'_mk {V : Type u} [L.Structure V] [IsZF V] {k n : ℕ} {A : Fin k → V}
    {φ : (LP k).BoundedFormula Empty n} {x : Fin n → V} :
    HCSat' A φ x ↔ ∃ h : ∀ i, IsHC (x i), HCSat A φ fun i => ⟨x i, h i⟩ := by
  constructor
  · rintro ⟨d, h1, h2⟩
    obtain rfl : (fun i => (d i).1) = x := funext h1
    exact ⟨fun i => (d i).2, h2⟩
  · exact fun ⟨h, h1⟩ => ⟨_, fun _ => rfl, h1⟩

/-- The interpretations and the parameters of a formula of `LP k`, taken from one sequence. -/
def hcPrd {M : Type u} {k n : ℕ} (c : Fin (k + n) → M) (i : Fin k) : M := c (Fin.castAdd n i)

/-- The parameters of a formula of `LP k`. -/
def hcPar {M : Type u} {k n : ℕ} (c : Fin (k + n) → M) (i : Fin n) : M := c (Fin.natAdd k i)

/-- A sequence extended by one parameter. -/
def hcSn {M : Type u} {k n : ℕ} (c : Fin (k + n) → M) (x : M) : Fin (k + (n + 1)) → M :=
  Fin.snoc (α := fun _ => M) (n := k + n) c x

theorem hcPrd_sn {M : Type u} {k n : ℕ} (c : Fin (k + n) → M) (x : M) : hcPrd (hcSn c x) = hcPrd c :=
  funext fun i => Fin.snoc_castSucc (α := fun _ => M) (n := k + n) x c (Fin.castAdd n i)

theorem hcPar_sn {M : Type u} {k n : ℕ} (c : Fin (k + n) → M) (x : M) (i : Fin (n + 1)) :
    hcPar (hcSn c x) i = (Fin.snoc (α := fun _ => M) (hcPar c) x : Fin (n + 1) → M) i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    exact Fin.snoc_last (α := fun _ => M) (n := k + n) x c
  · rw [Fin.snoc_castSucc]
    exact Fin.snoc_castSucc (α := fun _ => M) (n := k + n) x c (Fin.natAdd k i)

theorem UP.hcPar_isHC (k n : ℕ) :
    UP.{u} fun M (c : Fin (k + n) → M) => ∀ i : Fin n, IsHC (hcPar c i) := by
  have hhc : ∀ {m : ℕ} (i : Fin m), UP.{u} fun M (c : Fin m → M) => IsHC (c i) := fun i => by
    unfold IsHC; prove_up
  have : ∀ j ≤ n, UP.{u} fun M (c : Fin (k + n) → M) => ∀ i : Fin n, i.1 < j → IsHC (hcPar c i) := by
    intro j
    induction j with
    | zero => exact fun _ => UP.true.congr fun _ _ => by simp
    | succ j ih =>
      intro hj
      refine ((ih (by omega)).and (hhc (Fin.natAdd k ⟨j, hj⟩))).congr fun M c => ⟨fun h =>
        ⟨fun i hi => h i (by omega), h ⟨j, hj⟩ (by simp)⟩, fun h i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact h.1 i h1
      · obtain rfl : i = ⟨j, hj⟩ := Fin.ext h1
        exact h.2
  exact (this n le_rfl).congr fun M c => ⟨fun h i _ => h i, fun h i => h i i.2⟩

/-- Satisfaction in `(HC, ∈, A)` is defined by one formula in all models. -/
theorem UP.hcSat_hcPar {k n : ℕ} (φ : (LP k).BoundedFormula Empty n) :
    UP.{u} fun M (c : Fin (k + n) → M) => HCSat' (hcPrd c) φ (hcPar c) := by
  have hall := UP.hcPar_isHC.{u} k
  suffices h : UP.{u} fun M (c : Fin (k + n) → M) => ∀ h : ∀ i, IsHC (hcPar c i),
      HCSat (hcPrd c) φ fun i => ⟨hcPar c i, h i⟩ from
    ((hall n).and h).congr fun M c => hcSat'_mk.trans
      ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
  induction φ with
  | falsum => exact (hall _).not.congr fun M c => ⟨fun h h1 => h h1, fun h h1 => (h h1).elim⟩
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := exists_var_LP t₁
    obtain ⟨j, rfl⟩ := exists_var_LP t₂
    exact ((hall _).imp (UP.var_eq (Fin.natAdd k i) (Fin.natAdd k j))).congr fun M c =>
      forall_congr' fun h => hcSat_equal
  | rel R ts =>
    cases R with
    | mem =>
      obtain ⟨i, hi⟩ := exists_var_LP (ts 0)
      obtain ⟨j, hj⟩ := exists_var_LP (ts 1)
      exact ((hall _).imp (UP.var_mem (Fin.natAdd k i) (Fin.natAdd k j))).congr fun M c =>
        forall_congr' fun h => hcSat_mem hi hj
    | pred m =>
      obtain ⟨i, hi⟩ := exists_var_LP (ts 0)
      exact ((hall _).imp (UP.var_mem (Fin.natAdd k i) (Fin.castAdd _ m))).congr fun M c =>
        forall_congr' fun h => hcSat_pred hi
  | imp φ ψ ih₁ ih₂ =>
    exact ((hall _).imp (ih₁.imp ih₂)).congr fun M c => ⟨fun h h1 h2 _ => h h1 (h2 h1),
      fun h h1 h2 => h h1 (fun _ => h2) h1⟩
  | @all n φ ih =>
    have h1 : UP.{u} fun M (c : Fin (k + n) → M) => ∀ x, ∀ h : ∀ i, IsHC (hcPar (hcSn c x) i),
        HCSat (hcPrd (hcSn c x)) φ fun i => ⟨hcPar (hcSn c x) i, h i⟩ :=
      .all (P := fun M c x => ∀ h : ∀ i, IsHC (hcPar (hcSn c x) i),
        HCSat (hcPrd (hcSn c x)) φ fun i => ⟨hcPar (hcSn c x) i, h i⟩) (ih.congr fun M c => by
          have : hcSn (k := k) (n := n) (Fin.init c) (c (Fin.last (k + n))) = c :=
            Fin.snoc_init_self (α := fun _ => M) c
          rw [this])
    refine ((hall n).imp h1).congr fun M c => forall_congr' fun h => hcSat_all.trans ?_
    have h2 : ∀ x : M, (∀ i, IsHC (hcPar (hcSn c x) i)) ↔ IsHC x := fun x => by
      refine ⟨fun h3 => ?_, fun h3 i => ?_⟩
      · have := h3 (Fin.last n)
        rwa [hcPar_sn, Fin.snoc_last] at this
      · rw [hcPar_sn]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rwa [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]; exact h i
    refine ⟨fun h3 x h4 => ?_, fun h3 x => ?_⟩
    · exact (HCSat.congr (hcPrd_sn c x).symm fun i =>
        hcSnoc_val.trans (hcPar_sn c x i).symm).1 (h3 ⟨x, (h2 x).1 h4⟩)
    · exact (HCSat.congr (hcPrd_sn c x.1) fun i =>
        (hcSnoc_val (c := fun i => ⟨hcPar c i, h i⟩) (x := x)).symm ▸ hcPar_sn c x.1 i).1 (h3 x.1 ((h2 x.1).2 x.2))

/-- Satisfaction in `(HC, ∈, A)` for definable `A` and definable parameters. -/
theorem UP.hcSat {k n m : ℕ} (φ : (LP k).BoundedFormula Empty n)
    {A : Fin k → ∀ M : ZModel.{u}, (Fin m → M) → M} {x : Fin n → ∀ M : ZModel.{u}, (Fin m → M) → M}
    (hA : ∀ i, UT (A i)) (hx : ∀ i, UT (x i)) :
    UP.{u} fun M c => HCSat' (fun i => A i M c) φ fun i => x i M c := by
  refine ((UP.hcSat_hcPar φ).subst (t := Fin.append A x) fun i => ?_).congr fun M c => ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hA i
    · rw [Fin.append_right]; exact hx i
  · have h1 : hcPrd (fun i => Fin.append A x i M c) = fun i => A i M c := funext fun i => by
      rw [hcPrd, Fin.append_left]
    have h2 : hcPar (fun i => Fin.append A x i M c) = fun i => x i M c := funext fun i => by
      rw [hcPar, Fin.append_right]
    rw [h1, h2]

end DerivedModel
