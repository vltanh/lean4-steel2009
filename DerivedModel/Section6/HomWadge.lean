module

public import DerivedModel.Section6.UniversalFormula
public import SetModel.Determinacy.WadgeDeterminacy

/-!
# The Wadge order of `Hom_{<l}`

Let `l` be a limit of Woodin cardinals. The sets in `Hom_{<l}` are determined and `Hom_{<l}` is
closed under the operations of real formulas. So the Wadge order prewellorders `Hom_{<l}`.

* `HomLt.of_wLe`: `Hom_{<l}` is an initial segment of the Wadge order.
* `HomLt.wLe_total`, `HomLt.exists_wLe_min`: any two sets in `Hom_{<l}` are comparable, and every
  nonempty subset of `Hom_{<l}` has a least element.
* `HomLt.false_of_flip`: no set in `Hom_{<l}` is a flip set.
* `UR.exWLe`, `UR.exWLt`: a quantifier over the sets below a set `E` of reals, or strictly below it,
  in the Wadge order is a quantifier over the reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Hom

variable {V : Type u} [L.Structure V] [IsZFC V] {l A B : V}

/-- A set below a set in `Hom_{<l}` in the Wadge order is in `Hom_{<l}`. -/
theorem HomLt.of_wLe (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (h : WLe B A) : B ∈ HomLt l omega := by
  obtain ⟨f, hf, rfl | rfl⟩ := h
  · exact HomLt.pre hA hf
  · exact HomLt.pre (HomLt.sdiff hl hA) hf

/-- **The Wadge lemma** for `Hom_{<l}`. -/
theorem HomLt.wLe_total (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (hB : B ∈ HomLt l omega) :
    WLe A B ∨ WLe B A := by
  obtain ⟨κ, hκ, h, -⟩ := hl.exists_wadge
  rcases (h A B ((mem_HomLt.1 hA).2 κ hκ) ((mem_HomLt.1 hB).2 κ hκ)).1 with ⟨f, hf, h1⟩ | ⟨f, hf, h1⟩
  · exact .inl ⟨f, hf, .inl h1⟩
  · exact .inr (wLe_iff.2 ⟨HomLt.subset hB, f, hf.isCts, .inr h1⟩)

/-- No set in `Hom_{<l}` is a flip set. -/
theorem HomLt.false_of_flip (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega)
    (h : ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ A ↔ flp n z ∉ A)) :
    False := by
  refine false_of_flip_of_isDet ?_ h
  have h1 := HomLt.isDet hl (HomLt.pre hA isCts_Zb)
  rwa [show SetModel.pre (Rl V) (lam (Rl V) fun x => Zb x) A = sep (Rl V) fun w => Zb w ∈ A from
    SetModel.ext fun w => by
      rw [mem_pre, mem_sep]; exact and_congr_right fun hw => by rw [app_lam hw] ] at h1

/-- **The Wadge order of `Hom_{<l}` is well-founded.** -/
theorem HomLt.exists_wLe_min (hl : IsLimWoodin l) {D : V} (hD : ∀ A, A ∈ D → A ∈ HomLt l omega)
    (h0 : ∃ A, A ∈ D) : ∃ A, A ∈ D ∧ ∀ B, B ∈ D → WLe A B := by
  by_contra hcon
  have hstep : ∀ A, A ∈ D → ∃ B, B ∈ D ∧ ¬ WLe A B := fun A hA => by
    by_contra h1
    exact hcon ⟨A, hA, fun B hB => by_contra fun h2 => h1 ⟨B, hB, h2⟩⟩
  obtain ⟨κ, hκ, hw, -⟩ := hl.exists_wadge
  obtain ⟨A₀, hA₀⟩ := h0
  obtain ⟨F, hF, -, h1⟩ := exists_dc (S := D) (s₀ := A₀) (R := fun _ A B => ¬ WLe A B) (by prove_def) hA₀
    fun _ _ A hA => hstep A hA
  have hH : ∀ n, n ∈ (omega : V) → app F n ∈ HomLt l omega := fun n hn => hD _ (hF.app_mem hn)
  have hG := fun n hn => hw _ _ ((mem_HomLt.1 (hH n hn)).2 κ hκ)
    ((mem_HomLt.1 (hH _ (succ_mem_omega hn))).2 κ hκ)
  refine not_descending_of_games (A := F) (fun n hn => ?_) (fun n hn => ?_) fun f hf hflip => ?_
  · exact (hG n hn).1.resolve_left fun ⟨f, hf, h⟩ => h1 n hn ⟨f, hf, .inl h⟩
  · exact (hG n hn).2.resolve_left fun ⟨f, hf, h⟩ => h1 n hn ⟨f, hf, .inr h⟩
  · exact HomLt.false_of_flip hl (HomLt.pre (hH _ empty_mem_omega) hf) hflip

end Hom

/-! ### Quantifiers over an initial segment of the Wadge order -/

/-- The set `E ∩ ℝ` is below `D` in the Wadge order. -/
def WLeR {W : Type u} [L.Structure W] [IsZF W] (E D : W) : Prop :=
  ∃ c, c ∈ Rl W ∧ IsCts (lam (Rl W) (cf (odd c))) ∧ ∀ v, v ∈ Rl W → (v ∈ E ↔ v ∈ rd D c)

@[defn] protected theorem DP.wLeR {W : Type u} [L.Structure W] [IsZF W] {n : ℕ} {f g : (Fin n → W) → W}
    (hf : DT f) (hg : DT g) : DP fun c => WLeR (f c) (g c) := by
  unfold DerivedModel.WLeR; prove_def

theorem wLeR_iff {W : Type u} [L.Structure W] [IsZF W] {E D : W} (hE : E ⊆ Rl W) : WLeR E D ↔ WLe E D := by
  rw [wLe_iff_exists_rd]
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h => SetModel.ext fun v => ⟨fun hv => (h v (hE v hv)).1 hv,
    fun hv => (h v (rd_subset _ _ v hv)).2 hv⟩, fun h v _ => by rw [h]⟩

section Uniform

variable {n : ℕ}

theorem UR.ctsCode : UR.{u} fun A _ (c : Fin 1 → A) => IsCts (lam (Rl A) (cf (odd (c 0)))) := by
  refine UR.congr (P := fun A _ c => ∀ x, x ∈ Rl A → ∀ k, k ∈ (omega : A) → ∃ n, n ∈ (omega : A) ∧
    ∀ y, y ∈ Rl A → encn y n = encn x n → app (cf (odd (c 0)) y) k = app (cf (odd (c 0)) x) k)
    (by prove_ur) fun A E c hc => ?_
  have hf : IsFunc (lam (Rl A) (cf (odd (c 0)))) (Rl A) (Rl A) :=
    (isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact cf_mem (odd_mem (hc 0)) hx
  rw [isCts_iff, and_iff_right hf]
  refine forall_congr' fun x => imp_congr_right fun hx => forall_congr' fun k => imp_congr_right fun _ =>
    exists_congr fun n => and_congr_right fun hn => forall_congr' fun y => imp_congr_right fun hy => ?_
  rw [app_lam hx, app_lam hy]
  exact imp_congr_left ⟨fun h => encn_congr hy hx hn h, fun h => (encn_inj hy hx hn hn h).2⟩

/-- A relation of a set with a code relative to `E` is given by a real formula with the predicate
`E`. -/
theorem UR.of_rd {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (hP : UR P) :
    UR fun A E (c : Fin (n + 1) → A) => P A (rd E (c (Fin.last n))) (Fin.init c) := by
  obtain ⟨φ, hφ⟩ := hP.init
  obtain ⟨θ, hθ⟩ : UR.{u} fun A E (c : Fin 2 → A) => tg (c 0) = ∅ ↔ cf (odd (c 0)) (c 1) ∈ E := by prove_ur
  refine ⟨θ.subst (fun _ => Fin.last n) φ, fun A E c hc => ?_⟩
  refine Iff.trans ?_ (RF.real_subst θ φ (fun _ => Fin.last n) hc).symm
  rw [show θ.ext E (c ∘ fun _ => Fin.last n) = rd E (c (Fin.last n)) from SetModel.ext fun y => by
    rw [RF.mem_ext, mem_rd]
    refine and_congr_right fun hy => ?_
    refine (hθ A E _ fun i => ?_).symm.trans ?_
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact hy
      · rw [Fin.snoc_castSucc]; exact hc _
    · exact Iff.rfl]
  exact hφ A _ c hc

theorem UR.exWLe {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (hP : UR P) :
    UR fun A E c => ∃ D, WLe D E ∧ P A D c := by
  refine (UR.ex (P := fun A E c d => IsCts (lam (Rl A) (cf (odd d))) ∧ P A (rd E d) c)
    (.and (UR.ctsCode.rename fun _ => Fin.last n) (UR.of_rd hP))).congr fun A E c _ => ?_
  constructor
  · rintro ⟨D, h1, h2⟩
    obtain ⟨d, hd, hd', rfl⟩ := h1.exists_rd
    exact ⟨d, hd, hd', h2⟩
  · rintro ⟨d, _, hd', h⟩
    exact ⟨_, rd_wLe hd', h⟩

theorem UR.exWLt {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (hP : UR P) :
    UR fun A E c => ∃ D, WLe D E ∧ ¬ WLeR E D ∧ P A D c := by
  have h1 : UR.{u} fun A E (c : Fin 1 → A) => WLeR E (rd E (c 0)) := by
    unfold WLeR
    simp only [mem_rd]
    refine .ex (.and (UR.ctsCode.rename fun _ => Fin.last 1) ?_)
    refine UR.congr (P := fun A E (c : Fin 2 → A) => ∀ v, v ∈ Rl A → (v ∈ E ↔
      (tg (c 1) = ∅ ↔ (tg (c 0) = ∅ ↔ cf (odd (c 0)) (cf (odd (c 1)) v) ∈ E)))) (by prove_ur)
      fun A E c hc => ?_
    refine forall_congr' fun v => imp_congr_right fun hv => ?_
    have h2 : cf (odd (c 1)) v ∈ Rl A := cf_mem (odd_mem (hc 1)) hv
    change (v ∈ E ↔ v ∈ Rl A ∧ (tg (c 1) = ∅ ↔ cf (odd (c 1)) v ∈ Rl A ∧ _)) ↔ _
    rw [and_iff_right hv, and_iff_right h2]
    rfl
  refine (UR.ex (P := fun A E c d => IsCts (lam (Rl A) (cf (odd d))) ∧ ¬ WLeR E (rd E d) ∧ P A (rd E d) c)
    (.and (UR.ctsCode.rename fun _ => Fin.last n) (.and (.not (h1.rename fun _ => Fin.last n))
      (UR.of_rd hP)))).congr fun A E c _ => ?_
  constructor
  · rintro ⟨D, h1, h2⟩
    obtain ⟨d, hd, hd', rfl⟩ := h1.exists_rd
    exact ⟨d, hd, hd', h2⟩
  · rintro ⟨d, _, hd', h⟩
    exact ⟨_, rd_wLe hd', h⟩

end Uniform

end DerivedModel
