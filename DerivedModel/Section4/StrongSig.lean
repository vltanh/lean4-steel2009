module

public import DerivedModel.Section4.StrongBase
public import DerivedModel.Section4.StrongStep

/-!
# Projective sets in Martin-Solovay form

* `LCR.jn`, `LCN.encn`, `LCP.ball`: joins, codes of initial segments and bounded quantifiers of
  locally constant functions and properties of reals are locally constant.
* `evCP`: the sequence of locally constant properties that says that a value of the function with a
  given code is not `∅`. Its `Σ¹₂` set is the universal `Σ¹₂` set (`exists_evCP_iff`).
* `DMap.evn`, `DMap.odd`, `DMap.jn`: operations on digit maps.
* `sigR n`: the universal `Σ¹_{n+2}` set, in all models. It arises from the universal `Σ¹₂` set by
  `n` nested real quantifiers (`prj_sigR`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section LC

variable {V : Type u} [L.Structure V] [IsZF V]

theorem LCR.jn {F G : V → V} (hF : LCR F) (hG : LCR G) : LCR fun x => jn (F x) (G x) := fun x hx => by
  have h1 := hF x hx
  have h2 := hG x hx
  refine ⟨jn_mem h1.1 h2.1, fun m hm => ?_⟩
  obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hm
  · obtain ⟨k, hk, h3⟩ := h1.2 j hj
    exact ⟨k, hk, fun y hy h => by
      rw [app_jn_dbl (hF y hy).1 (hG y hy).1 hj, app_jn_dbl h1.1 h2.1 hj, h3 y hy h]⟩
  · obtain ⟨k, hk, h3⟩ := h2.2 j hj
    exact ⟨k, hk, fun y hy h => by
      rw [app_jn_succ_dbl (hF y hy).1 (hG y hy).1 hj, app_jn_succ_dbl h1.1 h2.1 hj, h3 y hy h]⟩

/-- The code of an initial segment of fixed length is locally constant. -/
theorem LCN.encn {F : V → V} (hF : LCR F) (hF' : DT fun c : Fin 1 → V => F (c 0)) {n : V}
    (hn : n ∈ (omega : V)) : LCN fun x => encn (F x) n := fun x hx => by
  refine ⟨encn_mem (hF x hx).1 hn, ?_⟩
  have hF'' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF'.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun n => ∃ k, k ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y k = rst x k →
    SetModel.encn (F y) n = SetModel.encn (F x) n) (by prove_def)
    ⟨∅, empty_mem_omega, fun y _ _ => by rw [encn_empty, encn_empty]⟩ (fun n hn ⟨k₁, hk₁, h1⟩ => ?_) hn
  obtain ⟨k₂, hk₂, h2⟩ := (hF x hx).2 n hn
  obtain ⟨k, hk, h3⟩ := exists_common (x := x) hk₁ hk₂
  exact ⟨k, hk, fun y hy h => by
    rw [encn_succ _ hn, encn_succ _ hn, h1 y hy (h3 y h).1, h2 y hy (h3 y h).2]⟩

/-- Bounded quantifiers. -/
theorem LCP.ball {P : V → V → Prop} {n : V} (hn : n ∈ (omega : V))
    (h : ∀ i, i ∈ (omega : V) → LCP (P i)) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1)) :
    LCP fun x => ∀ i, i ∈ n → P i x := fun x hx => by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  refine omega_induction (P := fun n => ∃ k, k ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y k = rst x k →
    ((∀ i, i ∈ n → P i y) ↔ ∀ i, i ∈ n → P i x)) (by prove_def)
    ⟨∅, empty_mem_omega, fun y _ _ => iff_of_true (fun i hi => (notMem_empty i hi).elim)
      fun i hi => (notMem_empty i hi).elim⟩ (fun n hn ⟨k₁, hk₁, h1⟩ => ?_) hn
  obtain ⟨k₂, hk₂, h2⟩ := h n hn x hx
  obtain ⟨k, hk, h3⟩ := exists_common (x := x) hk₁ hk₂
  refine ⟨k, hk, fun y hy hyx => ?_⟩
  have h4 : ∀ z, (∀ i, i ∈ succ n → P i z) ↔ (∀ i, i ∈ n → P i z) ∧ P n z := fun z =>
    ⟨fun h => ⟨fun i hi => h i (mem_succ.2 (.inl hi)), h n (mem_succ.2 (.inr rfl))⟩, fun h i hi =>
      (mem_succ.1 hi).elim (h.1 i) fun e => e ▸ h.2⟩
  rw [h4, h4, h1 y hy (h3 y hyx).1, h2 y hy (h3 y hyx).2]

theorem LCP.congr {P Q : V → Prop} (h : LCP P) (hPQ : ∀ x, x ∈ Rl V → (Q x ↔ P x)) : LCP Q :=
  fun x hx => by
    obtain ⟨k, hk, h1⟩ := h x hx
    exact ⟨k, hk, fun y hy hyx => by rw [hPQ y hy, hPQ x hx, h1 y hy hyx]⟩

/-- The argument of the function in the universal `Σ¹₂` set. -/
noncomputable def wd (x : V) : V := jn (jn (odd (evn (evn x))) (odd (evn x))) (odd x)

@[defn] protected theorem _root_.SetModel.DT.wd {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => wd (f c) := by unfold DerivedModel.wd; prove_def

theorem lcr_wd : LCR (wd : V → V) := (LCR.id.evn.evn.odd.jn LCR.id.evn.odd).jn LCR.id.odd

/-- The number `j` codes a pair `(k, n)`, where `n` is the least length of an initial segment on
which the function with the given code has a `k`-th value, and this value is not `∅`. -/
def EvC (j x : V) : Prop := ∃ k, k ∈ (omega : V) ∧ ∃ n, n ∈ (omega : V) ∧ j = pr k n ∧
  sUnion (app (evn (evn (evn x))) (pr k (encn (wd x) n))) ≠ ∅ ∧
    ∀ i, i ∈ n → app (evn (evn (evn x))) (pr k (encn (wd x) i)) = ∅

@[defn] protected theorem _root_.SetModel.DP.evC {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DP fun c => EvC (f c) (g c) := by unfold EvC; prove_def

theorem lcp_evC {j : V} : LCP (EvC j) := by
  by_cases hj : ∃ k n, k ∈ (omega : V) ∧ n ∈ (omega : V) ∧ j = pr k n
  · obtain ⟨k, n, hk, hn, rfl⟩ := hj
    have h1 : ∀ i, i ∈ (omega : V) → LCN fun x : V => app (evn (evn (evn x))) (pr k (encn (wd x) i)) :=
      fun i hi => LCR.id.evn.evn.evn.app ((LCN.encn lcr_wd (by prove_def) hi).map fun m => pr_mem hk)
    refine LCP.congr (((((h1 n hn).map fun m => sUnion_mem_omega).eq (.const empty_mem_omega)).not).and
      (.ball hn (P := fun i x => app (evn (evn (evn x))) (pr k (encn (wd x) i)) = ∅)
        (fun i hi => (h1 i hi).eq (.const empty_mem_omega)) (by prove_def))) fun x _ => ?_
    constructor
    · rintro ⟨k', hk', n', hn', he, h⟩
      obtain ⟨rfl, rfl⟩ := pr_inj hk hn hk' hn' he
      exact h
    · exact fun h => ⟨k, hk, n, hn, rfl, h⟩
  · exact (LCP.const False).congr fun x _ => iff_false_intro fun ⟨k, hk, n, hn, he, _⟩ =>
      hj ⟨k, n, hk, hn, he⟩

end LC

/-- The properties `EvC`, in all models. -/
def evCP : LPred.{u} where
  P _ j x := EvC j x
  dp _ := by prove_def
  map {A B} E {j x} hj hx := by
    have hwd : E (wd x) = wd (E x) := by simp only [wd, E.map_jn_all, E.map_odd, E.map_evn]
    have h1 : ∀ k i, E (app (evn (evn (evn x))) (pr k (encn (wd x) i))) =
        app (evn (evn (evn (E x)))) (pr (E k) (encn (wd (E x)) (E i))) := fun k i => by
      rw [E.map_app, E.map_pr, E.map_encn, hwd, E.map_evn, E.map_evn, E.map_evn]
    unfold EvC
    rw [← E.map_omega, E.exists_mem]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [E.exists_mem]
    refine exists_congr fun n => and_congr_right fun _ => ?_
    rw [E.forall_mem, ← E.map_pr, E.eq_iff, ← h1, ← E.map_sUnion, ← E.map_empty, Ne, E.eq_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
      imp_congr_right fun _ => ?_
    rw [← h1, E.eq_iff]
  lc _ _ _ := lcp_evC

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The properties say that a value of the function with the code `evn z` is not `∅`. -/
theorem exists_evCP_iff {z y y' : V} (hz : z ∈ Rl V) (hy : y ∈ Rl V) (hy' : y' ∈ Rl V) :
    (∃ j, j ∈ (omega : V) ∧ evCP.At j (jn (jn z y) y')) ↔
      ∃ k, k ∈ (omega : V) ∧ app (cf (evn z) (jn (jn (odd z) y) y')) k ≠ ∅ := by
  have h1 := jn_mem hz hy
  have hw : wd (jn (jn z y) y') = jn (jn (odd z) y) y' := by
    rw [wd, evn_jn h1 hy', odd_jn h1 hy', evn_jn hz hy, odd_jn hz hy]
  have hc : evn (evn (evn (jn (jn z y) y'))) = evn z := by rw [evn_jn h1 hy', evn_jn hz hy]
  have h0 : ∀ j, evCP.At j (jn (jn z y) y') ↔ EvC j (jn (jn z y) y') := fun _ => Iff.rfl
  simp only [h0, EvC, hw, hc]
  have hU : sUnion (∅ : V) = ∅ := SetModel.ext fun z => by simp
  constructor
  · rintro ⟨-, -, k, hk, n, hn, rfl, h2, h3⟩
    refine ⟨k, hk, ?_⟩
    rw [app_cf hk]
    have h4 : n = dcd (evn z) (jn (jn (odd z) y) y') k := lst_eq_iff.2 (.inl ⟨isOrd_of_mem_omega hn,
      ⟨hn, fun h => h2 (by rw [h, hU])⟩, fun i hi h => h.2 (h3 i hi)⟩)
    rwa [← h4]
  · rintro ⟨k, hk, h2⟩
    rw [app_cf hk] at h2
    have hn := dcd_mem (evn z) (jn (jn (odd z) y) y') k
    have h4 : app (evn z) (pr k (encn (jn (jn (odd z) y) y')
        (dcd (evn z) (jn (jn (odd z) y) y') k))) ≠ ∅ := fun h => h2 (by rw [h, hU])
    have h5 := lst_spec (P := fun n => n ∈ (omega : V) ∧
      app (evn z) (pr k (encn (jn (jn (odd z) y) y') n)) ≠ ∅) (isOrd_of_mem_omega hn) ⟨hn, h4⟩
    exact ⟨_, pr_mem hk hn, k, hk, _, hn, rfl, h2, fun i hi => by_contra fun h =>
      h5.2.2 i hi ⟨mem_omega_subset hn i hi, h⟩⟩

/-! ### Digit maps -/

section Digits

variable {B : Type u} [L.Structure B] [IsZF B] {x : B}

/-- The even part of a digit map. -/
noncomputable def DMap.evn (a : DMap.{u}) : DMap.{u} where
  a M := SetModel.evn (a.a M)
  isFunc M := mem_Rl.1 (evn_mem (mem_Rl.2 (a.isFunc M)))
  map E := by rw [E.map_evn, a.map E]

/-- The odd part of a digit map. -/
noncomputable def DMap.odd (a : DMap.{u}) : DMap.{u} where
  a M := SetModel.odd (a.a M)
  isFunc M := mem_Rl.1 (odd_mem (mem_Rl.2 (a.isFunc M)))
  map E := by rw [E.map_odd, a.map E]

/-- The join of two digit maps. -/
noncomputable def DMap.jn (a b : DMap.{u}) : DMap.{u} where
  a M := SetModel.jn (a.a M) (b.a M)
  isFunc M := mem_Rl.1 (jn_mem (mem_Rl.2 (a.isFunc M)) (mem_Rl.2 (b.isFunc M)))
  map E := by rw [E.map_jn_all, a.map E, b.map E]

theorem cps_mem (a : DMap.{u}) (hx : x ∈ Rl B) : cps x (a.a ⟨B⟩) ∈ Rl B :=
  mem_Rl.2 (isFunc_cps (mem_Rl.1 hx) (a.isFunc ⟨B⟩))

theorem cps_evn (a : DMap.{u}) : cps x (a.evn.a ⟨B⟩) = evn (cps x (a.a ⟨B⟩)) :=
  lam_congr fun k hk => by
    rw [show app (a.evn.a ⟨B⟩) k = app (a.a ⟨B⟩) (dbl k) from app_evn hk, app_cps (dbl_mem hk)]

theorem cps_odd (a : DMap.{u}) : cps x (a.odd.a ⟨B⟩) = odd (cps x (a.a ⟨B⟩)) :=
  lam_congr fun k hk => by
    rw [show app (a.odd.a ⟨B⟩) k = app (a.a ⟨B⟩) (succ (dbl k)) from app_odd hk,
      app_cps (succ_mem_omega (dbl_mem hk))]

theorem cps_jn (a b : DMap.{u}) (hx : x ∈ Rl B) :
    cps x ((a.jn b).a ⟨B⟩) = jn (cps x (a.a ⟨B⟩)) (cps x (b.a ⟨B⟩)) := by
  have ha := mem_Rl.2 (a.isFunc ⟨B⟩)
  have hb := mem_Rl.2 (b.isFunc ⟨B⟩)
  rw [← jn_evn_odd (cps_mem (a.jn b) hx), ← cps_evn, ← cps_odd]
  rw [show (a.jn b).evn.a ⟨B⟩ = a.a ⟨B⟩ from evn_jn ha hb,
    show (a.jn b).odd.a ⟨B⟩ = b.a ⟨B⟩ from odd_jn ha hb]

end Digits

/-! ### The universal sets -/

/-- The digit map of `⟨z, y⟩ ↦ ⟨evn z, ⟨odd z, y⟩⟩`. -/
noncomputable def shD : DMap.{u} := DMap.id.evn.evn.jn (DMap.id.evn.odd.jn DMap.id.odd)

theorem cps_shD {z y : V} (hz : z ∈ Rl V) (hy : y ∈ Rl V) :
    cps (jn z y) (shD.a ⟨V⟩) = jn (evn z) (jn (odd z) y) := by
  have h := jn_mem hz hy
  rw [shD, cps_jn _ _ h, cps_jn _ _ h, cps_evn, cps_evn, cps_odd, cps_evn, cps_odd, cps_id h,
    evn_jn hz hy, odd_jn hz hy]

/-- The universal `Σ¹_{n+2}` set, in all models. -/
noncomputable def sigR : ℕ → RSet.{u}
  | 0 => evCP.sig
  | n + 1 => ((sigR n).compl.cps shD).ex

/-- The class of sets that contains only the universal `Σ¹₂` set. -/
def IsBs (D : RSet.{u}) : Prop := D = evCP.sig

theorem prj_sigR : ∀ n, Prj IsBs n (sigR.{u} n)
  | 0 => .base rfl
  | n + 1 => ((prj_sigR n).compl.cps shD).ex

theorem mem_sigR_succ {n : ℕ} {z : V} : z ∈ (sigR (n + 1)).S ⟨V⟩ ↔
    z ∈ Rl V ∧ ∃ y, y ∈ Rl V ∧ jn (evn z) (jn (odd z) y) ∉ (sigR n).S ⟨V⟩ := by
  refine (mem_sep (P := fun z => ∃ y, y ∈ Rl V ∧ jn z y ∈ ((sigR n).compl.cps shD).S ⟨V⟩)).trans ?_
  refine and_congr_right fun hz => exists_congr fun y => and_congr_right fun hy => ?_
  refine (mem_sep (P := fun w => cps w (shD.a ⟨V⟩) ∈ (sigR n).compl.S ⟨V⟩)).trans ?_
  rw [and_iff_right (jn_mem hz hy), cps_shD hz hy]
  exact mem_sdiff.trans (and_iff_right (jn_mem (evn_mem hz) (jn_mem (odd_mem hz) hy)))

end DerivedModel
