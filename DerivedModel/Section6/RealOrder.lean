module

public import DerivedModel.Section6.HomWadge

/-!
# The wellorder of the reals from their definitions

Remark 6.4 of J. R. Steel, *The derived model theorem*. Let `l` be a limit of Woodin cardinals such
that every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal. An index `a` defines the real `x`
below a set `C`, if `x` is the only real `y` with `UnRel D a y` for some `D ≤ C` in the Wadge order
(`BddIdx C a x`). The reals are ordered by the least Wadge degree of a set `C` below which they have
an index, and then by the least index below `C`.

* `RealLtBy C x y`: the real `x` comes before `y`, where `C` has the least Wadge degree for `y`. All
  its quantifiers range over the reals (`UR.realLtBy`), since a set below `C` is given by a real.
* `RealLt H x y`: `RealLtBy C x y` for some `C ∈ H`.
* `realLt_total`, `realLt_irrefl`, `realLt_trans`, `exists_realLt_min`: for `H = Hom_{<l}` this is a
  wellorder of the reals.
* `exists_sigHom_of_UR`: the statement `∃ B ∈ Hom_{<l}, P B c`, for a relation `P` that is given by
  a real formula, is a `(Σ²₁)^{Hom_{<l}}` statement.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- For a relation `P` that is given by a real formula, `∃ B ∈ Hom_{<l}, P B c` is a
`(Σ²₁)^{Hom_{<l}}` statement about the reals `c`. The formula does not depend on the model. -/
theorem exists_sigHom_of_UR {n : ℕ} {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (hP : UR P) :
    ∃ φ : (LP 1).BoundedFormula Empty n, ∀ {V : Type u} [L.Structure V] [IsZF V] (l : V) (c : Fin n → HC V),
      (∀ i, (c i).1 ∈ Rl V) → (SigHom l φ c ↔ ∃ B, B ∈ HomLt l omega ∧ P ⟨V⟩ B fun i => (c i).1) := by
  obtain ⟨ψ, hψ⟩ := hP
  obtain ⟨φ, hφ⟩ := HP.exists_real.{u} (0 : Fin 1) ψ
  refine ⟨φ, fun {V} _ _ l c hc => exists_congr fun B => and_congr_right fun _ => ?_⟩
  rw [hψ ⟨V⟩ B _ hc, ← show _ ↔ ψ.Real B _ from hφ ⟨V⟩ ![B] (fun i => (c i).1) hc]
  refine ⟨fun h => ⟨c, fun _ => rfl, h⟩, fun ⟨d, hd, h⟩ => ?_⟩
  rwa [show d = c from funext fun i => Subtype.ext (hd i)] at h

/-! ### The order of the indices -/

section Idx

variable {V : Type u} [L.Structure V] [IsZF V] {a b c : V}

theorem IdxLt.trichotomy (ha : a ∈ Rl V) (hb : b ∈ Rl V) (h : IsIdx a) (h' : IsIdx b) :
    IdxLt a b ∨ IdxLt b a ∨ ∃ α, NodeCode (odd a) α ∧ NodeCode (odd b) α ∧ tg a = tg b := by
  obtain ⟨α, hα, hαO⟩ := h
  obtain ⟨β, hβ, hβO⟩ := h'
  rw [hα.idxLt_iff hβ, hβ.idxLt_iff hα]
  rcases hαO.trichotomy hβO with h1 | rfl | h1
  · exact .inl (.inl h1)
  · rcases (isOrd_of_mem_omega (tg_mem ha)).trichotomy (isOrd_of_mem_omega (tg_mem hb)) with h2 | h2 | h2
    · exact .inl (.inr ⟨rfl, h2⟩)
    · exact .inr (.inr ⟨_, hα, hβ, h2⟩)
    · exact .inr (.inl (.inr ⟨rfl, h2⟩))
  · exact .inr (.inl (.inl h1))

theorem IdxLt.neg_trans (ha : a ∈ Rl V) (hb : b ∈ Rl V) (hc : c ∈ Rl V) (h : IsIdx a) (h' : IsIdx b)
    (h'' : IsIdx c) (h1 : IdxLt a c) (h2 : ¬ IdxLt a b) : IdxLt b c := by
  obtain ⟨α, hα, hαO⟩ := h
  obtain ⟨β, hβ, hβO⟩ := h'
  obtain ⟨γ, hγ, hγO⟩ := h''
  rw [hα.idxLt_iff hγ] at h1
  rw [hα.idxLt_iff hβ] at h2
  rw [hβ.idxLt_iff hγ]
  push Not at h2
  have ta := isOrd_of_mem_omega (tg_mem ha)
  have tb := isOrd_of_mem_omega (tg_mem hb)
  have tc := isOrd_of_mem_omega (tg_mem hc)
  rcases hαO.trichotomy hβO with h3 | rfl | h3
  · exact (h2.1 h3).elim
  · rcases h1 with h1 | ⟨rfl, h1⟩
    · exact .inl h1
    · refine .inr ⟨rfl, ?_⟩
      rcases ta.trichotomy tb with h4 | h4 | h4
      · exact (h2.2 rfl h4).elim
      · rwa [← h4]
      · exact tc.trans h4 h1
  · rcases h1 with h1 | ⟨rfl, -⟩
    · exact .inl (hγO.trans h3 h1)
    · exact .inl h3

/-- Every nonempty definable class of indices has a least element. -/
theorem exists_idxLt_min {P : V → Prop} (hP : DP fun d : Fin 1 → V => P (d 0)) (hPI : ∀ a, P a → a ∈ Rl V ∧ IsIdx a)
    (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → ¬ IdxLt b a := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  obtain ⟨a, ha⟩ := h
  obtain ⟨-, α, hα, hαO⟩ := hPI a ha
  obtain ⟨α, hαO, ⟨a, ha, hα⟩, hmin⟩ := hαO.exists_least (P := fun α => ∃ a, P a ∧ NodeCode (odd a) α)
    ⟨a, ha, hα⟩ (by unfold NodeCode WFR IsCo; prove_def)
  obtain ⟨m, hm, ⟨a, ha, hα, rfl⟩, hmin'⟩ := (isOrd_of_mem_omega (tg_mem (hPI a ha).1)).exists_least
    (P := fun m => ∃ a, P a ∧ NodeCode (odd a) α ∧ tg a = m) ⟨a, ha, hα, rfl⟩
      (by unfold NodeCode WFR IsCo; prove_def)
  refine ⟨a, ha, fun b hb hlt => ?_⟩
  obtain ⟨-, β, hβ, -⟩ := hPI b hb
  rcases (hβ.idxLt_iff hα).1 hlt with h1 | ⟨rfl, h1⟩
  · exact hmin β h1 ⟨b, hb, hβ⟩
  · exact hmin' _ h1 ⟨b, hb, hβ, rfl⟩

end Idx

/-! ### Indices below a set -/

section Defs

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The index `a` defines the real `x` below the set `C`. -/
def BddIdx (C a x : W) : Prop :=
  IsIdx a ∧ ∀ y, y ∈ Rl W → ((∃ D, WLe D C ∧ UnRel D a y) ↔ y = x)

/-- Some index defines the real `x` below the set `C`. -/
def HasBdd (C x : W) : Prop := ∃ a, a ∈ Rl W ∧ BddIdx C a x

/-- The real `x` comes before the real `y`, and `C` has the least Wadge degree for `y`. -/
def RealLtBy (C x y : W) : Prop :=
  HasBdd C y ∧ (¬ ∃ D, WLe D C ∧ ¬ WLeR C D ∧ HasBdd D y) ∧
    ((∃ D, WLe D C ∧ ¬ WLeR C D ∧ HasBdd D x) ∨
      ∃ a, a ∈ Rl W ∧ ∃ b, b ∈ Rl W ∧ BddIdx C a x ∧ BddIdx C b y ∧ IdxLt a b ∧
        ∀ d, d ∈ Rl W → BddIdx C d y → ¬ IdxLt d b)

/-- The order of the reals that is given by the sets in `H`. -/
def RealLt (H x y : W) : Prop := ∃ C, C ∈ H ∧ RealLtBy C x y

@[defn] protected theorem DP.unRel {n : ℕ} {f g h : (Fin n → W) → W} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => UnRel (f c) (g c) (h c) := by
  unfold DerivedModel.UnRel IsTrSeq WFR Bis; prove_def

@[defn] protected theorem DP.isIdx {n : ℕ} {f : (Fin n → W) → W} (hf : DT f) :
    DP fun c => IsIdx (f c) := by
  unfold DerivedModel.IsIdx NodeCode WFR IsCo; prove_def

@[defn] protected theorem DP.idxLt {n : ℕ} {f g : (Fin n → W) → W} (hf : DT f) (hg : DT g) :
    DP fun c => IdxLt (f c) (g c) := by unfold DerivedModel.IdxLt Bis; prove_def

@[defn] protected theorem DP.bddIdx {n : ℕ} {f g h : (Fin n → W) → W} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => BddIdx (f c) (g c) (h c) := by unfold DerivedModel.BddIdx; prove_def

@[defn] protected theorem DP.hasBdd {n : ℕ} {f g : (Fin n → W) → W} (hf : DT f) (hg : DT g) :
    DP fun c => HasBdd (f c) (g c) := by unfold DerivedModel.HasBdd; prove_def

@[defn] protected theorem DP.realLt {n : ℕ} {f g h : (Fin n → W) → W} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => RealLt (f c) (g c) (h c) := by unfold DerivedModel.RealLt RealLtBy; prove_def

theorem UR.bddIdx : UR.{u} fun A E (c : Fin 2 → A) => BddIdx E (c 0) (c 1) := by
  refine .and (UR.isIdx.rename ![0]) (.all (.iff ?_ (.eq (.var _) (.var _))))
  exact UR.exWLe (P := fun A D (c : Fin 3 → A) => UnRel D (c 0) (c 2)) (UR.unRel.rename ![0, 2])

theorem UR.hasBdd : UR.{u} fun A E (c : Fin 1 → A) => HasBdd E (c 0) :=
  .ex (UR.bddIdx.rename ![Fin.last 1, 0])

/-- The order of the reals is given by one real formula with the predicate `C`. -/
theorem UR.realLtBy : UR.{u} fun A E (c : Fin 2 → A) => RealLtBy E (c 0) (c 1) := by
  have h1 := UR.hasBdd.{u}
  have h2 := UR.bddIdx.{u}
  have h3 := UR.idxLt.{u}
  refine .and (h1.rename ![1]) (.and (.not (UR.exWLt (h1.rename ![1]))) (.or (UR.exWLt (h1.rename ![0])) ?_))
  refine .ex (.ex (.and (h2.rename ![2, 0]) (.and (h2.rename ![3, 1]) (.and (h3.rename ![2, 3]) (.all ?_)))))
  exact .imp (h2.rename ![4, 1]) (.not (h3.rename ![4, 3]))

end Defs

/-! ### The wellorder -/

section Order

variable {V : Type u} [L.Structure V] [IsZFC V] {l C C' a x y z : V}

theorem BddIdx.congr (h : WLe C C') (h' : WLe C' C) (hx : BddIdx C a x) : BddIdx C' a x := by
  refine ⟨hx.1, fun y hy => (exists_congr fun D => and_congr_left' ?_).trans (hx.2 y hy)⟩
  exact ⟨fun h1 => h1.trans h', fun h1 => h1.trans h⟩

/-- An index defines one real below a set. -/
theorem BddIdx.unique (hx : x ∈ Rl V) {b α : V} (h : BddIdx C a x) (h' : BddIdx C b y)
    (ha : NodeCode (odd a) α) (hb : NodeCode (odd b) α) (hab : tg a = tg b) : x = y := by
  refine (h'.2 x hx).1 ?_
  obtain ⟨D, h1, h2⟩ := (h.2 x hx).2 rfl
  exact ⟨D, h1, (ha.unRel_congr hb hab).1 h2⟩

/-- The set `C` has the least Wadge degree among the sets in `Hom_{<l}` below which `x` has an
index. -/
def IsMinFor (l C x : V) : Prop :=
  C ∈ HomLt l omega ∧ HasBdd C x ∧ ∀ D, D ∈ HomLt l omega → HasBdd D x → WLe C D

theorem isMinFor_iff (hl : IsLimWoodin l) (hC : C ∈ HomLt l omega) :
    IsMinFor l C x ↔ HasBdd C x ∧ ¬ ∃ D, WLe D C ∧ ¬ WLeR C D ∧ HasBdd D x := by
  have hs := HomLt.subset hC
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1, fun ⟨D, h3, h4, h5⟩ => h4 ((wLeR_iff hs).2
    (h2 D (HomLt.of_wLe hl hC h3) h5))⟩, fun ⟨h1, h2⟩ => ⟨hC, h1, fun D hD h3 => ?_⟩⟩
  by_contra h4
  exact h2 ⟨D, (HomLt.wLe_total hl hC hD).resolve_left h4, fun h => h4 ((wLeR_iff hs).1 h), h3⟩

/-- For a nonempty set `S` of reals there is a set `C` in `Hom_{<l}` of least Wadge degree below
which some real in `S` has an index. -/
theorem RealsSigHom.exists_min_hom (hl : IsLimWoodin l) (h : RealsSigHom l) {S : V} (hS : S ⊆ Rl V)
    (h0 : ∃ x, x ∈ S) : ∃ C, C ∈ HomLt l omega ∧ (∃ x, x ∈ S ∧ HasBdd C x) ∧
      ∀ D, D ∈ HomLt l omega → (∃ x, x ∈ S ∧ HasBdd D x) → WLe C D := by
  have hm : ∀ C, C ∈ sep (HomLt l omega) (fun C => ∃ x, x ∈ S ∧ HasBdd C x) ↔
      C ∈ HomLt l omega ∧ ∃ x, x ∈ S ∧ HasBdd C x := fun C => mem_sep
  obtain ⟨C, hC, hmin⟩ := HomLt.exists_wLe_min hl (D := sep (HomLt l omega) fun C =>
      ∃ x, x ∈ S ∧ HasBdd C x) (fun C hC => ((hm C).1 hC).1) (by
    obtain ⟨x, hx⟩ := h0
    obtain ⟨a, ha, hI, h1⟩ := h.exists_index hl (hS x hx)
    obtain ⟨E, hE, h2⟩ := (h1 x (hS x hx)).2 rfl
    refine ⟨E, (hm E).2 ⟨hE, x, hx, a, ha, hI, fun y hy => ⟨fun ⟨D, h3, h4⟩ => ?_, ?_⟩⟩⟩
    · exact (h1 y hy).1 ⟨D, HomLt.of_wLe hl hE h3, h4⟩
    · rintro rfl; exact ⟨E, .refl (HomLt.subset hE), h2⟩)
  obtain ⟨h1, h2⟩ := (hm C).1 hC
  exact ⟨C, h1, h2, fun D hD h3 => hmin D ((hm D).2 ⟨hD, h3⟩)⟩

theorem RealsSigHom.exists_isMinFor (hl : IsLimWoodin l) (h : RealsSigHom l) (hx : x ∈ Rl V) :
    ∃ C, IsMinFor l C x := by
  have hS : ∀ y, y ∈ upair x x ↔ y = x := fun y => by simp
  obtain ⟨C, hC, ⟨y, hy, h1⟩, h2⟩ := h.exists_min_hom hl (S := upair x x)
    (fun y hy => (hS y).1 hy ▸ hx) ⟨x, (hS x).2 rfl⟩
  obtain rfl := (hS y).1 hy
  exact ⟨C, hC, h1, fun D hD h3 => h2 D hD ⟨_, (hS _).2 rfl, h3⟩⟩

theorem exists_least_bddIdx (h : HasBdd C x) :
    ∃ a, a ∈ Rl V ∧ BddIdx C a x ∧ ∀ b, b ∈ Rl V → BddIdx C b x → ¬ IdxLt b a := by
  obtain ⟨a, ⟨ha, h1⟩, h2⟩ := exists_idxLt_min (P := fun a => a ∈ Rl V ∧ BddIdx C a x) (by prove_def)
    (fun a ha => ⟨ha.1, ha.2.1⟩) (let ⟨a, ha, h1⟩ := h; ⟨a, ha, h1⟩)
  exact ⟨a, ha, h1, fun b hb h3 => h2 b ⟨hb, h3⟩⟩

/-- No real comes before itself. -/
theorem realLt_irrefl : ¬ RealLt (HomLt l omega) x x := by
  rintro ⟨C, hC, h1, h2, h3 | ⟨a, ha, b, hb, h3, h4, h5, h6⟩⟩
  · exact h2 h3
  · exact h6 a ha h3 h5

/-- Any two reals are comparable. -/
theorem realLt_total (hl : IsLimWoodin l) (h : RealsSigHom l) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    RealLt (HomLt l omega) x y ∨ x = y ∨ RealLt (HomLt l omega) y x := by
  -- the case of a smaller Wadge degree
  have key : ∀ {x y C C' : V}, IsMinFor l C x → IsMinFor l C' y → ¬ WLe C' C →
      RealLt (HomLt l omega) x y := fun {x y C C'} hC hC' hne =>
    ⟨C', hC'.1, hC'.2.1, ((isMinFor_iff hl hC'.1).1 hC').2,
      .inl ⟨C, (HomLt.wLe_total hl hC.1 hC'.1).resolve_right hne,
        fun h1 => hne ((wLeR_iff (HomLt.subset hC'.1)).1 h1), hC.2.1⟩⟩
  obtain ⟨C, hC⟩ := h.exists_isMinFor hl hx
  obtain ⟨C', hC'⟩ := h.exists_isMinFor hl hy
  by_cases h1 : WLe C' C
  · by_cases h2 : WLe C C'
    · obtain ⟨a, ha, h3, h4⟩ := exists_least_bddIdx hC.2.1
      obtain ⟨b, hb, h5, h6⟩ := exists_least_bddIdx hC'.2.1
      rcases IdxLt.trichotomy ha hb h3.1 h5.1 with h7 | h7 | ⟨α, h7, h8, h9⟩
      · exact .inl ⟨C', hC'.1, hC'.2.1, ((isMinFor_iff hl hC'.1).1 hC').2,
          .inr ⟨a, ha, b, hb, h3.congr h2 h1, h5, h7, h6⟩⟩
      · exact .inr (.inr ⟨C, hC.1, hC.2.1, ((isMinFor_iff hl hC.1).1 hC).2,
          .inr ⟨b, hb, a, ha, h5.congr h1 h2, h3, h7, h4⟩⟩)
      · exact .inr (.inl ((h3.congr h2 h1).unique hx h5 h7 h8 h9))
    · exact .inr (.inr (key hC' hC h2))
  · exact .inl (key hC hC' h1)

/-- Every nonempty set of reals has a least element. -/
theorem exists_realLt_min (hl : IsLimWoodin l) (h : RealsSigHom l) {S : V} (hS : S ⊆ Rl V)
    (h0 : ∃ x, x ∈ S) : ∃ m, m ∈ S ∧ ∀ y, y ∈ S → ¬ RealLt (HomLt l omega) y m := by
  obtain ⟨C, hC, ⟨x₀, hx₀, a₀, ha₀, h1⟩, hmin⟩ := h.exists_min_hom hl hS h0
  obtain ⟨a, ⟨ha, x, hx, h2⟩, h3⟩ := exists_idxLt_min
    (P := fun a => a ∈ Rl V ∧ ∃ x, x ∈ S ∧ BddIdx C a x) (by prove_def)
    (fun a ⟨ha, _, _, h⟩ => ⟨ha, h.1⟩) ⟨a₀, ha₀, x₀, hx₀, h1⟩
  refine ⟨x, hx, fun y hy ⟨C', hC', h4, h5, h6⟩ => ?_⟩
  have hs := HomLt.subset hC'
  have h7 : WLe C C' := hmin C' hC' ⟨x, hx, h4⟩
  have h8 : WLe C' C := ((isMinFor_iff hl hC').2 ⟨h4, h5⟩).2.2 C hC ⟨a, ha, h2⟩
  rcases h6 with ⟨D, h9, h10, h11⟩ | ⟨b, hb, c, hc, h9, h10, h11, h12⟩
  · exact h10 ((wLeR_iff hs).2 (h8.trans (hmin D (HomLt.of_wLe hl hC' h9) ⟨y, hy, h11⟩)))
  · refine h12 a ha (h2.congr h7 h8) ?_
    exact IdxLt.neg_trans hb ha hc h9.1 h2.1 h10.1 h11 (h3 b ⟨hb, y, hy, h9.congr h8 h7⟩)

/-- The order of the reals is transitive. -/
theorem realLt_trans (hl : IsLimWoodin l) (h : RealsSigHom l) (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hz : z ∈ Rl V)
    (h1 : RealLt (HomLt l omega) x y) (h2 : RealLt (HomLt l omega) y z) : RealLt (HomLt l omega) x z := by
  have hS : ∀ w, w ∈ upair x y ∪ upair z z ↔ w = x ∨ w = y ∨ w = z := fun w => by simp [or_assoc]
  obtain ⟨m, hm, h3⟩ := exists_realLt_min hl h (S := upair x y ∪ upair z z) (fun w hw => by
    rcases (hS w).1 hw with rfl | rfl | rfl <;> assumption) ⟨x, (hS x).2 (.inl rfl)⟩
  rcases (hS m).1 hm with rfl | rfl | rfl
  · rcases realLt_total hl h hx hz with h4 | rfl | h4
    · exact h4
    · exact (h3 y ((hS y).2 (.inr (.inl rfl))) h2).elim
    · exact (h3 z ((hS z).2 (.inr (.inr rfl))) h4).elim
  · exact (h3 x ((hS x).2 (.inl rfl)) h1).elim
  · exact (h3 y ((hS y).2 (.inr (.inl rfl))) h2).elim

end Order

end DerivedModel
