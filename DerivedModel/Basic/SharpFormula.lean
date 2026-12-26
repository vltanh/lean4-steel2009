module

public import DerivedModel.Basic.SharpAbsolute
public import DerivedModel.Basic.SharpCountable
public import DerivedModel.Basic.SharpHC

/-!
# Sharps: one formula over the hereditarily countable sets

* `exists_formula_isSharp`: one formula over `(HC, ∈, C, B)` says that `B` is `C^#`, in all models of ZF and
  dependent choice for the reals.
* `EndEmb.isSharp_iff`: two transitive models with the same reals agree about sharps, if dependent choice for
  the reals holds in the larger one.

The formula says that for each real `r` and each countable limit ordinal `β > ω` there are a countable set `s`
of reals with `r ∈ s` and a countable remarkable sequence of the length `β` of indiscernibles for
`L(C ∩ s, s)` with the type `B ∩ s`. The relation between `C ∩ s`, `s`, `B ∩ s`, `β` and the sequence is `Δ₁`,
and a formula over the hereditarily countable sets defines it (`HP.of_d1`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {c s C B B' α β i r : V}

/-- Only the reals of `s` in the type matter. -/
theorem IsLoc.congr_type (h : IsLoc c s B α i) (hB : ∀ y, y ∈ s → (y ∈ B' ↔ y ∈ B)) : IsLoc c s B' α i :=
  { h with type := fun y hy v hv => (hB y hy).trans (h.type y hy v hv) }

/-- The relation between countable sets in the formula: `r` is in the set `s` of reals, and `i` is a
remarkable sequence of the length `β` of indiscernibles for `L(c, s)` with the type `b`. -/
def LocS (r β s c b i : V) : Prop := r ∈ s ∧ c ⊆ s ∧ IsLoc c s b β i ∧ IsRem c s β i

theorem D1.locS : D1 fun (A : ZModel.{u}) (c : Fin 6 → A) => LocS (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  refine .and (.mem (.var _) (.var _)) (.and (.subset (.var _) (.var _)) (.and ?_ ?_))
  · exact D1.isLoc (.var _) (.var _) (.var _) (.var _) (.var _)
  · exact D1.isRem (.var _) (.var _) (.var _) (.var _)

/-- The statement of the formula. -/
def LocC (C B : V) : Prop := ∀ r β : HC V, r.1 ∈ Rl V ∧ IsLim β.1 ∧ omega ∈ β.1 →
  ∃ s c b i : HC V, LocS r.1 β.1 s.1 c.1 b.1 i.1 ∧
    ∀ y : HC V, y.1 ∈ s.1 → ((y.1 ∈ c.1 ↔ y.1 ∈ C) ∧ (y.1 ∈ b.1 ↔ y.1 ∈ B))

theorem isSharp_iff_locC (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (hB : B ⊆ Rl V) : IsSharp C B ↔ LocC C B := by
  constructor
  · rintro h r β ⟨hr, hβ, hωβ⟩
    obtain ⟨s, i, hrs, hsω, hi, h1, h2⟩ := h.exists_countable hdc hC hr hβ β.2.leC hωβ
    have hs : IsHC s := isHC_of_subset_Rl h1.sub hsω
    refine ⟨⟨s, hs⟩, ⟨C ∩ s, hs.subset inter_subset_right'⟩, ⟨B ∩ s, hs.subset inter_subset_right'⟩, ⟨i, hi⟩,
      ⟨hrs, inter_subset_right', h1.congr_type fun y hy => ?_, h2⟩, fun y hy => ⟨?_, ?_⟩⟩
    all_goals rw [mem_inter]; exact and_iff_left hy
  · intro h
    refine isSharp_of_local hdc hC hB fun r hr β hβ hβω hωβ => ?_
    obtain ⟨s, c, b, i, ⟨hrs, hcs, h1, h2⟩, h3⟩ := h ⟨r, isHC_real hr⟩ ⟨β, .of_ord hβ.1 hβω⟩ ⟨hr, hβ, hωβ⟩
    have h4 : C ∩ s.1 = c.1 := SetModel.ext fun y => by
      rw [mem_inter]
      exact ⟨fun h => ((h3 ⟨y, s.2.mem h.2⟩ h.2).1).2 h.1,
        fun h => ⟨((h3 ⟨y, s.2.mem (hcs y h)⟩ (hcs y h)).1).1 h, hcs y h⟩⟩
    refine ⟨s.1, i.1, hrs, ?_, ?_⟩
    · rw [h4]; exact h1.congr_type fun y hy => ((h3 ⟨y, s.2.mem hy⟩ hy).2).symm
    · rw [h4]; exact h2

theorem HP.locC : HP fun (A : ZModel.{u}) (E : Fin 2 → A) (_ : Fin 0 → HC A) => LocC (E 0) (E 1) := by
  unfold LocC
  refine .all (.all (.imp ?_ (.ex (.ex (.ex (.ex (.and ?_ (.all (.imp (.mem _ _) (.and ?_ ?_))))))))))
  · refine (HP.of_d1 (P := fun A c => IsFunc (c 0) (omega : A) omega ∧ IsLim (c 1) ∧ omega ∈ c 1) ?_).congr
      fun A E c => by rw [← mem_Rl]; rfl
    exact .and (.isFunc (.var _) .omega .omega) (.and (D1.isLim (.var _)) (.mem .omega (.var _)))
  · exact (HP.of_d1 D1.locS).congr fun A E c => Iff.rfl
  · exact .iff (.mem _ _) (.pred _ _)
  · exact .iff (.mem _ _) (.pred _ _)

end Sharp

/-- **The relation `B = C^#` is uniformly definable over `(HC, ∈, C, B)`** in the models of ZF and dependent
choice for the reals.

J. R. Steel, *The derived model theorem*, p. 313, says that the relation `X = Y^#` is uniformly
`Π¹₁` in `X`, `Y`. Read for all sets of reals this is false, by the following argument, which is not
formalized. Let `V = L[U]` for a normal measure `U`, let `V[G]` be the extension by a Cohen real,
and let `X` be the sharp of `ℝ` in `V[G]`. The set `X ∩ V` is in `V` by homogeneity, and a `Π¹₁`
formula that holds for `X` in `V[G]` holds for `X ∩ V` in `V`, so that `L(ℝ)` would have the same
theory in `V` and in `V[G]`. But the sentence "every real is ordinal definable" is true in `L(ℝ)` of
`V` and false in `L(ℝ)` of `V[G]`. The proof of Claim 2 of Lemma 7.4 uses only that one formula over
the hereditarily countable sets defines the relation in all models, which is this theorem. -/
theorem exists_formula_isSharp : ∃ φ : (LP 2).BoundedFormula Empty 0, ∀ (A : ZModel.{u}) (C B : A),
    DCon (Rl A) → C ⊆ Rl A → B ⊆ Rl A → (HCSat ![C, B] φ ![] ↔ IsSharp C B) := by
  obtain ⟨φ, hφ⟩ := Sharp.HP.locC.{u}
  exact ⟨φ, fun A C B hdc hC hB => (hφ A ![C, B] ![]).symm.trans (Sharp.isSharp_iff_locC hdc hC hB).symm⟩

/-- **Correctness.** Let `W` be a transitive model of ZF in a model `V` of ZF and dependent choice for the
reals, and let every real of `V` be in `W`. Then `W` and `V` agree about sharps. -/
theorem _root_.SetModel.EndEmb.isSharp_iff {V W : Type u} [L.Structure V] [IsZF V] [L.Structure W] [IsZF W]
    (e : EndEmb W V) (hR : ∀ x, x ∈ Rl V → ∃ y, e y = x) (hdc : DCon (Rl V)) {C B : W} (hC : C ⊆ Rl W)
    (hB : B ⊆ Rl W) : IsSharp (e C) (e B) ↔ IsSharp C B := by
  obtain ⟨φ, hφ⟩ := exists_formula_isSharp.{u}
  have h1 : ∀ {D : W}, D ⊆ Rl W → e D ⊆ Rl V := fun h => by
    rw [← e.map_Rl_eq hR]; exact e.subset_iff.2 h
  rw [← hφ ⟨V⟩ (e C) (e B) hdc (h1 hC) (h1 hB), ← hφ ⟨W⟩ C B (e.dcon_Rl hR hdc) hC hB]
  exact (HCSat.iff_of_emb e hR (Fin.forall_fin_two.2 ⟨fun x _ => e.mem_iff, fun x _ => e.mem_iff⟩) φ _ _
    fun i => i.elim0).symm

end DerivedModel
