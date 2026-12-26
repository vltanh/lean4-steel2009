module

public import DerivedModel.Basic.SharpStretch
public import DerivedModel.Section6.NormalMeasures

/-!
# Formulas about reals and indiscernibles

The truth definition for the sharp of a set `R` of reals, for Remark 6.6 of J. R. Steel, *The
derived model theorem*. Let `B` be a base of a normal ultrafilter on `κ`.

* `SatL κ R c x s`: the level `L_κ(R)` satisfies the formula coded by `c` at `x` and the increasing
  enumeration of the finite set `s` of ordinals.
* `NrmTr κ B R n c x`: for some `C ∈ B` this holds for all sets `s` of `n` elements of `C`. The
  elements of `C` are the indiscernibles.
* `NrmBase.nrmTr_neg_iff`: for a formula and its negation, exactly one of the two statements holds.
* `EndEmb.nrmTr_iff`: absoluteness between transitive models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V] {n : ℕ}

/-- The increasing enumeration of a finite set `s` of ordinals, as a function on the order type of
`s`. -/
noncomputable def enm (s : V) : V := repl s fun a => opair (col s a) a

/-- The sequence of the set `⟨∅, R⟩`, the real `x` and the increasing enumeration of `s`, as an
assignment of the variables. -/
noncomputable def asg (R x s : V) : V := snoc (snoc (snoc ∅ (opair ∅ R)) x) (enm s)

/-- The level `L_κ(R)` satisfies the formula coded by `c` at `⟨∅, R⟩`, `x` and the increasing
enumeration of `s`. Here the levels are those of the constructible hierarchy over `⟨∅, R⟩`. -/
def SatL (κ R c x s : V) : Prop := asg R x s ∈ Sat (Lv (opair ∅ R) κ) c

/-- For some `C ∈ B`, the level `L_κ(R)` satisfies the formula coded by `c` at `x` and at all sets
of `n` elements of `C`. -/
def NrmTr (κ B R n c x : V) : Prop :=
  ∃ C, C ∈ B ∧ C ⊆ κ ∧ ∀ s, s ∈ fins C → osz s = n → SatL κ R c x s

/-- The code of the negation of a formula. -/
noncomputable def negC (c : V) : V := opair (succ (succ ∅)) (opair c ∅)

@[defn] protected theorem _root_.SetModel.DT.enm {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => enm (f c) := by unfold enm; prove_def

@[defnu] protected theorem _root_.SetModel.UT.enm {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UT fun A c => enm (f A c) := by unfold enm; prove_up

@[defn] protected theorem _root_.SetModel.DT.asg {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => asg (f c) (g c) (h c) := by unfold asg; prove_def

@[defnu] protected theorem _root_.SetModel.UT.asg {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => asg (f A c) (g A c) (h A c) := by
  unfold asg; prove_up

@[defn] protected theorem _root_.SetModel.DP.satL {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => SatL (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SatL; prove_def

@[defnu] protected theorem _root_.SetModel.UP.satL {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => SatL (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SatL; prove_up

@[defn] protected theorem _root_.SetModel.DP.nrmTr {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => NrmTr (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold NrmTr; prove_def

@[defnu] protected theorem _root_.SetModel.UP.nrmTr {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => NrmTr (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by unfold NrmTr; prove_up

end Defs

section ZF

variable [IsZF V] {κ B B' R n c x s C : V}

/-- The finite subsets of a limit level `L_κ(X)` belong to `L_κ(X)`. -/
theorem fins_Lv_subset {X : V} (hκ : IsLim κ) (hs : s ∈ fins (Lv X κ)) : s ∈ Lv X κ := by
  have h1 : ∀ {a b : V}, a ∈ Lv X κ → b ∈ Lv X κ → ∃ β, β ∈ κ ∧ a ∈ Lv X β ∧ b ∈ Lv X β :=
    fun {a b} ha hb => by
      have h2 : ∀ {a : V}, a ∈ Lv X κ → ∃ β, β ∈ κ ∧ a ∈ Lv X β := fun ha => by
        rw [Lv_lim hκ, mem_bigU] at ha; exact ha
      obtain ⟨β, hβ, ha⟩ := h2 ha
      obtain ⟨γ, hγ, hb⟩ := h2 hb
      exact ⟨β ∪ γ, hκ.1.union_mem hβ hγ, Lv_mono (fun z hz => mem_union.2 (.inl hz)) _ ha,
        Lv_mono (fun z hz => mem_union.2 (.inr hz)) _ hb⟩
  have h2 : ∀ {β}, β ∈ κ → Lv X (succ β) ⊆ Lv X κ := fun {β} hβ =>
    Lv_mono (hκ.1.1 _ (hκ.2.2 β hβ))
  have hpair : ∀ {a b : V}, a ∈ Lv X κ → b ∈ Lv X κ → upair a b ∈ Lv X κ := fun ha hb => by
    obtain ⟨β, hβ, h3, h4⟩ := h1 ha hb
    exact h2 hβ _ (upair_mem_Lv_succ (hκ.1.mem hβ) h3 h4)
  have hUn : ∀ {a : V}, a ∈ Lv X κ → sUnion a ∈ Lv X κ := fun ha => by
    obtain ⟨β, hβ, h3, -⟩ := h1 ha ha
    exact h2 hβ _ (sUnion_mem_Lv_succ (hκ.1.mem hβ) h3)
  refine fins_induction (P := fun s => s ∈ Lv X κ)
    (ord_subset_Lv X hκ.1 _ (empty_mem_lim hκ)) (fun s a _ h3 ih => ?_) hs (by prove_def)
  have h4 := hUn (hpair ih (hpair h3 h3))
  rwa [show sUnion (upair s (upair a a)) = s ∪ upair a a from SetModel.ext fun z => by
    rw [mem_sUnion, mem_union]
    constructor
    · rintro ⟨y, hy, hz⟩
      rcases mem_upair.1 hy with rfl | rfl
      exacts [.inl hz, .inr hz]
    · rintro (hz | hz)
      exacts [⟨_, mem_upair.2 (.inl rfl), hz⟩, ⟨_, mem_upair.2 (.inr rfl), hz⟩] ] at h4

/-- The enumerations of the finite subsets of `κ` belong to `L_κ(X)`. -/
theorem enm_mem_Lv {X : V} (hκ : IsLim κ) (hs : s ∈ fins κ) : enm s ∈ Lv X κ := by
  have h0 : ∀ z, z ∈ κ → z ∈ Lv X κ := ord_subset_Lv X hκ.1
  have hpair : ∀ {a b : V}, a ∈ Lv X κ → b ∈ Lv X κ → upair a b ∈ Lv X κ := fun {a b} ha hb =>
    fins_Lv_subset hκ (by
      rw [show upair a b = (∅ ∪ upair a a) ∪ upair b b from SetModel.ext fun z => by simp]
      exact insert_mem_fins (insert_mem_fins (empty_mem_fins _) ha) hb)
  have h1 : ∀ a, a ∈ s → col s a ∈ Lv X κ := fun a ha => by
    have h2 := osz_mem_omega (fun a ha => ord_of_mem_fins hκ.1 hs ha) hs
    exact h0 _ (Sharp.omega_subset_of_isLim hκ _ (isOrd_omega.1 _ h2 _ (col_mem_col ha ha)))
  exact fins_Lv_subset hκ (repl_mem_fins hs fun a ha => hpair (hpair (h1 a ha) (h1 a ha))
    (hpair (h1 a ha) (h0 a (fins_subset hs a ha))))

theorem mem_Lv_of_mem (hx : x ∈ R) : x ∈ Lv (opair ∅ R) κ :=
  Sharp.mem_Lv_of_mem_right hx rfl

theorem asg_mem_FinSeq (hκ : IsLim κ) (hx : x ∈ R) (hs : s ∈ fins κ) :
    asg R x s ∈ FinSeq (Lv (opair ∅ R) κ) :=
  snoc_mem_FinSeq (snoc_mem_FinSeq (snoc_mem_FinSeq (empty_mem_FinSeq _) (self_mem_Lv _ κ))
    (mem_Lv_of_mem hx)) (enm_mem_Lv hκ hs)

/-- The negation is true if and only if the formula is not true. -/
theorem satL_neg_iff (hκ : IsLim κ) (hx : x ∈ R) (hs : s ∈ fins κ) :
    SatL κ R (negC c) x s ↔ ¬ SatL κ R c x s := by
  have h0 := asg_mem_FinSeq hκ hx hs
  rw [SatL, negC, mem_Sat_imp h0]
  exact ⟨fun h h1 => not_mem_Sat_empty h0 (h h1), fun h h1 => (h h1).elim⟩

theorem NrmTr.mono (h : ∀ Z, Z ∈ B → Z ⊆ κ → ∃ C, C ∈ B' ∧ C ⊆ Z) (h1 : NrmTr κ B R n c x) :
    NrmTr κ B' R n c x := by
  obtain ⟨Z, hZ, hZκ, h2⟩ := h1
  obtain ⟨C, hC, hCZ⟩ := h Z hZ hZκ
  exact ⟨C, hC, fun z hz => hZκ z (hCZ z hz), fun s hs => h2 s (fins_mono hCZ s hs)⟩

end ZF

namespace NrmBase

variable [IsZFC V] {κ B R n c x U : V}

/-- The truth definition does not change if the base is replaced by the ultrafilter. -/
theorem nrmTr_iff (hBU : B ⊆ U) (h : ∀ Z, Z ∈ U → ∃ C, C ∈ B ∧ C ⊆ Z ∧ C ⊆ κ) :
    NrmTr κ B R n c x ↔ NrmTr κ U R n c x :=
  ⟨.mono fun Z hZ _ => ⟨Z, hBU _ hZ, Subset.refl _⟩, .mono fun Z hZ _ =>
    let ⟨C, hC, h1, _⟩ := h Z hZ; ⟨C, hC, h1⟩⟩

theorem _root_.DerivedModel.IsNrm.nrmTr_neg_iff (hU : IsNrm κ U) (hn : n ∈ (omega : V)) (hx : x ∈ R) :
    NrmTr κ U R n (negC c) x ↔ ¬ NrmTr κ U R n c x := by
  have hκ := hU.inacc.isLim
  constructor
  · rintro ⟨C, hC, hCκ, h1⟩ ⟨C', hC', hCκ', h2⟩
    obtain ⟨s, hs, hsn⟩ := hU.exists_fins (hU.inter_mem hC hC') hn
    have h3 := fins_mono (fun z hz => (mem_inter.1 hz).1) s hs
    exact (satL_neg_iff hκ hx (fins_mono hCκ s h3)).1 (h1 s h3 hsn)
      (h2 s (fins_mono (fun z hz => (mem_inter.1 hz).2) s hs) hsn)
  · intro h1
    obtain ⟨C, hC, hCκ, h2⟩ := hU.exists_homog_fins hn (P := fun s => SatL κ R c x s)
    exact ⟨C, hC, hCκ, fun s hs hsn => (satL_neg_iff hκ hx (fins_mono hCκ s hs)).2
      ((h2.resolve_left fun h3 => h1 ⟨C, hC, hCκ, h3⟩) s hs hsn)⟩

theorem nrmTr_neg_iff (hB : NrmBase κ B) (hn : n ∈ (omega : V)) (hx : x ∈ R) :
    NrmTr κ B R n (negC c) x ↔ ¬ NrmTr κ B R n c x := by
  obtain ⟨U, hU, h1, h2⟩ := hB
  rw [nrmTr_iff h1 h2, nrmTr_iff h1 h2, hU.nrmTr_neg_iff hn hx]

end NrmBase

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem _root_.SetModel.EndEmb.map_enm (s : W) : e (enm s) = enm (e s) :=
  e.map_repl fun a _ => by rw [e.map_opair, e.map_col]

theorem _root_.SetModel.EndEmb.map_asg (R x s : W) : e (asg R x s) = asg (e R) (e x) (e s) := by
  rw [asg, asg, e.map_snoc, e.map_snoc, e.map_snoc, e.map_empty, e.map_opair, e.map_empty, e.map_enm]

theorem _root_.SetModel.EndEmb.satL_iff {κ R c x s : W} :
    SatL (e κ) (e R) (e c) (e x) (e s) ↔ SatL κ R c x s := by
  rw [SatL, SatL, ← e.map_asg, ← e.map_empty, ← e.map_opair, ← e.map_Lv, ← e.map_Sat, e.mem_iff]

theorem _root_.SetModel.EndEmb.map_negC (c : W) : e (negC c) = negC (e c) := by
  simp only [negC, e.map_opair, e.map_succ, e.map_empty]

theorem _root_.SetModel.EndEmb.nrmTr_iff {κ B R n c x : W} :
    NrmTr (e κ) (e B) (e R) (e n) (e c) (e x) ↔ NrmTr κ B R n c x := by
  rw [NrmTr, e.exists_mem]
  refine exists_congr fun C => and_congr_right fun _ => and_congr e.subset_iff ?_
  rw [← e.map_fins, e.forall_mem]
  refine forall_congr' fun s => imp_congr_right fun _ => imp_congr ?_ e.satL_iff
  rw [← e.map_osz, e.eq_iff]

end Absolute

end DerivedModel
