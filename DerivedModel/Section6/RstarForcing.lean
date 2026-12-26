module

public import DerivedModel.Section7.ReflectionSwaps
public import SetModel.Reflection.Setting

/-!
# Properties of the reals of the symmetric collapse are decided in the ground model

Let `H` be a generic filter on `Col(ω, <l)`, and let `ℝ*` be the set of the reals of the models
`V[H ↾ α]`, `α < l`. A property of `ℝ*` and of elements of `V` in `V[H]`, given by one formula in
all models, does not depend on `H`, since `Col(ω, <l)` is homogeneous, and it is given by one
formula in the ground model (`exists_up_rstar`). The formula says that some condition forces the
property for the canonical name of `ℝ*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {l : V} {n : ℕ}

/-- The set `ℝ*` is the value of the canonical term in the generic filter. -/
theorem symR_gen [IsZFC V] (hl : IsOrd l) (H : Generic (levyCol l)) :
    symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen = Rstar H := by
  have h1 : IsImg H.chkEmb H H.gen := fun u => H.mem_gen
  refine SetModel.ext fun y => (h1.mem_symR hl).trans ((mem_Rstar hl H).trans ?_).symm
  exact Iff.rfl

/-- The property `Q` of `ℝ*` and of elements of the ground model depends only on the extension and
on `ℝ*`. -/
theorem rstar_iff_of_equiv [IsZFC V] {Q : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hQ : UP.{u} Q)
    {H H' : Generic (levyCol l)} (E : H'.Ext ≃[L] H.Ext) (hE : ∀ x, E (H'.chkEmb x) = H.chkEmb x)
    (hR : E (Rstar H') = Rstar H) (v : Fin n → V) :
    Q ⟨H'.Ext⟩ (Fin.cons (Rstar H') fun i => H'.chkEmb (v i)) ↔
      Q ⟨H.Ext⟩ (Fin.cons (Rstar H) fun i => H.chkEmb (v i)) := by
  refine (UP.iff_equiv hQ E _).symm.trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hR
  · exact hE _

/-- A condition belongs to a generic filter with the same extension and the same `ℝ*` as `H`. -/
theorem exists_equiv_mem [IsZFC V] [Countable V] (hl : IsOrd l) (H : Generic (levyCol l)) {p : V}
    (hp : p ∈ colP l) : ∃ (H' : Generic (levyCol l)) (E : H'.Ext ≃[L] H.Ext), p ∈ H' ∧
      (∀ x, E (H'.chkEmb x) = H.chkEmb x) ∧ E (Rstar H') = Rstar H := by
  obtain ⟨s, hs, h6⟩ := exists_swap_mem isOrd_empty H hp (by
    obtain ⟨q, hq⟩ := H.exists_mem
    have h7 : p ∩ colS ∅ = ∅ := SetModel.ext fun z => by
      refine ⟨fun hz => ?_, fun hz => (notMem_empty z hz).elim⟩
      obtain ⟨β, n, v, ⟨hβ, -, -⟩, -⟩ := mem_colS.1 (mem_inter.1 hz).2
      exact (notMem_empty β hβ).elim
    rw [h7]
    exact H.up hq (le_colR.2 ⟨H.mem_P hq, mem_colP.2 ⟨empty_mem_fins _,
      fun _ _ _ hz => (notMem_empty _ hz).elim, fun _ _ _ hz => (notMem_empty _ hz).elim⟩,
        fun z hz => (notMem_empty z hz).elim⟩))
  obtain ⟨E, hE, -, hR, -⟩ := exists_swG_equiv hl (fun z hz => (notMem_empty z hz).elim) H hs
  exact ⟨_, E, h6, hE, hR⟩

/-- **Properties of `ℝ*` in the ground model.** -/
theorem exists_up_rstar {Q : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hQ : UP.{u} Q) :
    ∃ P : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop, UP.{u} P ∧
      ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l : A) (v : Fin n → A), IsOrd l →
        ∀ H : Generic (levyCol l), P ⟨A⟩ (Fin.cons l v) ↔
          Q ⟨H.Ext⟩ (Fin.cons (Rstar H) fun i => H.chkEmb (v i)) := by
  have hQ' : UP.{u} fun A (c : Fin (n + 3) → A) =>
      Q A (Fin.cons (symR (c 0) (c 1) (c 2)) fun i => c i.succ.succ.succ) := by
    refine (hQ.subst (t := Fin.cons (fun _ c => symR (c 0) (c 1) (c 2))
      fun i _ c => c i.succ.succ.succ) fun i => ?_).congr fun A c => iff_of_eq (congrArg _
        (funext fun i => ?_))
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; prove_up
      · simp only [Fin.cons_succ]; exact .var _
    · refine Fin.cases ?_ (fun i => ?_) i <;> simp
  obtain ⟨φ, hφ⟩ := hQ'
  let nm : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Fin (n + 3) → A := fun A c =>
    Fin.cons (chk (c 0)) (Fin.cons (chk (symD (c 0))) (Fin.cons (genN (colP (c 0)))
      fun i => chk (c i.succ)))
  refine ⟨fun A c => ∃ q, q ∈ colP (c 0) ∧ Forces (colP (c 0)) (colR (c 0)) φ q (nm A c), ?_, ?_⟩
  · refine .ex (.and (by prove_up) (.forces φ (f := fun _ c => colP (c 0)) (g := fun _ c => colR (c 0))
      (h := fun _ c => c (Fin.last _)) (v := fun i A c => nm A (Fin.init c) i) (by prove_up)
        (by prove_up) (by prove_up) fun i => ?_))
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) i
    · simp only [nm, Fin.cons_zero]; prove_up
    · simp only [nm, Fin.cons_zero, Fin.cons_succ]; prove_up
    · simp only [nm, Fin.cons_zero, Fin.cons_succ]; prove_up
    · simp only [nm, Fin.cons_succ]; prove_up
  · intro A _ _ _ l v hl H
    have key : ∀ H : Generic (levyCol l), φ.Realize Empty.elim (fun i => H.val (nm ⟨A⟩ (Fin.cons l v) i)) ↔
        Q ⟨H.Ext⟩ (Fin.cons (Rstar H) fun i => H.chkEmb (v i)) := fun H => by
      rw [← symR_gen hl H]
      exact (hφ ⟨H.Ext⟩ _).symm
    rw [← key H]
    constructor
    · rintro ⟨q, hq, h1⟩
      obtain ⟨H', E, hqH', hE, hR⟩ := exists_equiv_mem hl H hq
      exact (key H).2 ((rstar_iff_of_equiv hQ E hE hR v).1 ((key H').1
        ((H'.realize_iff φ _).2 ⟨q, hqH', h1⟩)))
    · intro h1
      obtain ⟨q, hq, h2⟩ := (H.realize_iff φ _).1 h1
      exact ⟨q, H.mem_P hq, h2⟩

end DerivedModel
