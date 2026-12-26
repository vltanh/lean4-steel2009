module

public import DerivedModel.Section2.Defs

/-!
# Absolute complements are definable by one formula

In all countable models of ZF, the relation "`T` and `U` are `κ`-absolute complements" of Definition
2.15 is defined by one formula: a condition of a poset forces the statement about the projections
(`exists_formula_absCompl`). So is the relation "`T` is `κ`-absolutely complemented"
(`exists_formula_isAbsCompl`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The statement about projections of Definition 2.15, in one model. -/
def ComplProj {V : Type u} [L.Structure V] [IsZF V] (X Y Z T U : V) : Prop :=
  projM T X Y = funcs omega X \ projM U X Z

theorem UP.complProj : UP.{u} fun M (c : Fin 5 → M) => ComplProj (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold ComplProj; prove_up

/-- One formula defines the `κ`-absolute complements in all countable models. -/
theorem exists_formula_absCompl : ∃ χ : L.BoundedFormula Empty 6,
    ∀ (V : Type u) [L.Structure V] [IsZF V] [Countable V] (c : Fin 6 → V),
      AbsCompl (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) ↔ χ.Realize Empty.elim c := by
  obtain ⟨ψ, hψ⟩ := UP.complProj.{u}
  have h : UP.{u} fun M (c : Fin 6 → M) => IsTr (c 1) (c 2) (c 4) ∧ IsTr (c 1) (c 3) (c 5) ∧
      ∀ P R, IsPoset P R → SizeLt P (c 0) → ∀ p, p ∈ P →
        Forces P R ψ p fun i : Fin 5 => chk (c i.succ) := by
    unfold IsTr
    refine UP.and (by prove_up) (UP.and (by prove_up) (UP.all (UP.all (UP.imp (by prove_up)
      (UP.imp (by prove_up) (UP.all (UP.imp (by prove_up)
        (UP.forces ψ (by prove_up) (by prove_up) (by prove_up) fun i => ?_))))))))
    fin_cases i <;> prove_up
  obtain ⟨χ, hχ⟩ := h
  refine ⟨χ, fun V _ _ _ c => Iff.trans ?_ (hχ ⟨V⟩ c)⟩
  have key : ∀ (ℙ : ForcingNotion V) (H : Generic ℙ),
      ComplProj (H.chkEmb (c 1)) (H.chkEmb (c 2)) (H.chkEmb (c 3)) (H.chkEmb (c 4))
        (H.chkEmb (c 5)) ↔ ψ.Realize Empty.elim fun i : Fin 5 => H.val (chk (c i.succ)) :=
    fun ℙ H => hψ ⟨H.Ext⟩ fun i => H.val (chk (c i.succ))
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun P R hP hs p hp => (forces_iff (ℙ := ⟨P, R, hP⟩)).2
      ⟨hp, fun H _ => (key ⟨P, R, hP⟩ H).1 (h3 ⟨P, R, hP⟩ hs H)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ℙ hs G => ?_⟩
    obtain ⟨p, hp⟩ := G.exists_mem
    exact (key ℙ G).2 ((forces_iff.1 (h3 ℙ.P ℙ.R ℙ.isPoset hs p (G.mem_P hp))).2 G hp)

/-- One formula defines the `κ`-absolutely complemented trees in all countable models. -/
theorem exists_formula_isAbsCompl : ∃ χ : L.BoundedFormula Empty 4,
    ∀ (V : Type u) [L.Structure V] [IsZF V] [Countable V] (c : Fin 4 → V),
      IsAbsCompl (c 0) (c 1) (c 2) (c 3) ↔ χ.Realize Empty.elim c := by
  obtain ⟨χ, hχ⟩ := exists_formula_absCompl.{u}
  have h : UP.{u} fun M (c : Fin 4 → M) => ∃ Z U, χ.Realize Empty.elim
      ((Fin.snoc (Fin.snoc c Z) U : Fin 6 → M) ∘ ![0, 1, 2, 4, 3, 5]) := by
    refine UP.ex (UP.ex ?_)
    refine UP.congr (UP.rename (P := fun M c => χ.Realize Empty.elim c) ⟨χ, fun _ _ => Iff.rfl⟩
      ![0, 1, 2, 4, 3, 5]) fun M c => ?_
    rw [Fin.snoc_init_self, Fin.snoc_init_self]
  obtain ⟨χ', hχ'⟩ := h
  refine ⟨χ', fun V _ _ _ c => Iff.trans ?_ (hχ' ⟨V⟩ c)⟩
  exact exists_congr fun Z => exists_congr fun U =>
    hχ V ((Fin.snoc (Fin.snoc c Z) U : Fin 6 → V) ∘ ![0, 1, 2, 4, 3, 5])

end DerivedModel
