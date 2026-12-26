module

public import DerivedModel.Section8.Remark8_4SLevels
public import DerivedModel.Section8.Remark8_4SSealModel
public import DerivedModel.Section8.Remark8_4SSealing

/-!
# A counterexample to the reflection theorem gives a smaller one

* `rfl8_of_forall_bounded`: the reflection theorem for a model of `V = L(P(ℝ))` in which every function from the reals
  to `Θ` is bounded.
* `RflCtr.exists_unbounded`: so in a counterexample some function from the reals to `Θ` is unbounded.
* `adPlus_inL_homLt`, `isSuslin_inL_homLt`: if every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`, then
  `L(Hom_{<l})` satisfies `AD⁺`, and all its sets of reals are Suslin in it.
* `HomModel.rflCtr_inL_homLt`: if `V` is a counterexample, then `L(Hom_{<l})` of the model of a `HomModel` for `V` is a
  counterexample.
* `UP.rflCtr`: one formula says in all models that the model is a counterexample.
* `HomModel.exists_isHC_homLt`: the set `Hom_{<l}` belongs to `HC` of `V`, so `L(Hom_{<l})` is a class `L(P)` of `V` for
  a hereditarily countable set `P`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 31 and 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Reflection for bounded functions -/

section Bounded

variable {W : Type u} [L.Structure W] [IsZF W]

/-- If every set is in `L(X)`, then truth in `L(X)` is truth in the universe. -/
theorem realize_classTop {X : W} (hL : ∀ x : W, InL X x) {φ : L.BoundedFormula Empty 2} {a p : W}
    (h : φ.Realize Empty.elim ![a, p]) :
    φ.Realize Empty.elim (![⟨a, hL a⟩, ⟨p, hL p⟩] : Fin 2 → classSub (InL X)) := by
  refine (StrongHomClass.realize_boundedFormula (classTop hL) φ).1 ?_
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- Reflection in a model of `V = L(P(ℝ))` in which every function from the reals to `Θ` is bounded. -/
theorem rfl8_of_forall_bounded (hW : ADPlus W) (hL : ∀ x : W, InL (power (Rl W)) x) {θ A : W}
    (hθ : IsTheta θ) (hb : ∀ f, IsFunc f (Rl W) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl W → app f x ∈ β)
    (hA : A ⊆ Rl W) {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ)
    (h : φ.Realize Empty.elim ![A, power (Rl W)]) : Rfl8 θ A φ :=
  sigma1_reflection_of_bounded (hW.ad.isWadgeWo hW.dc) hθ hb hA hφ
    ⟨⟨A, hL A⟩, ⟨_, hL _⟩, rfl, rfl, realize_classTop hL h⟩

end Bounded

variable {V : Type u} [L.Structure V] [IsZF V] {φ : L.BoundedFormula Empty 2}

/-- In a counterexample some function from the reals to `Θ` is unbounded. -/
theorem RflCtr.exists_unbounded (hφ : IsSigma1 φ) (h : RflCtr φ V) :
    ∃ θ f : V, IsTheta θ ∧ IsFunc f (Rl V) θ ∧ ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β := by
  obtain ⟨A, hA, h1, h2⟩ := h.ctr
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  by_contra hn
  push Not at hn
  exact h2 θ hθ (rfl8_of_forall_bounded h.adPlus h.inL hθ (fun f hf => hn θ f hθ hf) hA hφ h1)

/-! ### One formula for the counterexamples -/

theorem UP.rflCtr (φ : L.BoundedFormula Empty 2) : UP.{u} fun A (_ : Fin 0 → A) => RflCtr φ A := by
  have h1 : UP.{u} fun M (_ : Fin 0 → M) => ((∀ A : M, A ⊆ Rl M → IsDet omega evs A) ∧ DCon (Rl M) ∧
      (∀ θ l f A : M, IsTheta θ → l ∈ θ → l ≠ ∅ → IsCtsM l f → A ⊆ Rl M →
        IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)) ∧
      ∀ A : M, A ⊆ Rl M → ∃ S l i, IsCode S l ∧ i ∈ l ∧ cdA S i = A) ∧ (∀ x : M, InL (power (Rl M)) x) ∧
      (∀ E : M, E ⊆ Rl M → IsSuslin E) ∧ ∃ A : M, A ⊆ Rl M ∧ φ.Realize Empty.elim ![A, power (Rl M)] ∧
        ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ := by
    unfold InL IsSuslin IsTreeOn proj IsBranch Rfl8; prove_up
  exact h1.congr fun M _ => ⟨fun h => ⟨⟨h.adPlus.ad, h.adPlus.dc, h.adPlus.ordDet, h.adPlus.infBorel⟩, h.inL, h.sus,
    h.ctr⟩, fun h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Isomorphic models are counterexamples for the same formulas. -/
theorem RflCtr.of_equiv {W : Type u} [L.Structure W] [IsZF W] (e : V ≃[L] W) (h : RflCtr φ V) : RflCtr φ W :=
  ((UP.rflCtr.{u} φ).map_iff e.toElementaryEmbedding ![]).2 h

variable [Countable V]

/-! ### The model `L(Hom_{<l})` -/

/-- A `Σ₁` formula that is true in a transitive set is true. -/
theorem _root_.SetModel.IsSigma1.of_rIn {W : Type u} [L.Structure W] [IsZF W] {n : ℕ} {ψ : L.BoundedFormula Empty n}
    (hψ : IsSigma1 ψ) {t : W} (ht : IsTrans t) :
    ∀ c : Fin n → W, (∀ i, c i ∈ t) → RIn t ψ c → ψ.Realize Empty.elim c := by
  induction hψ with
  | delta0 h => exact fun c hc => (rIn_iff_of_delta0 ht h hc).1
  | ex _ ih =>
    intro c hc h
    obtain ⟨x, hx, h1⟩ := rIn_ex.1 h
    exact BoundedFormula.realize_ex.2 ⟨x, ih _ (Fin.lastCases (by simpa using hx) fun i => by simpa using hc i) h1⟩

section LHom

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l : N}

omit [Countable N] in
/-- The reals of `L(Hom_{<l})` are all the reals, since `Hom_{<l}` contains the singletons of the reals. -/
theorem map_Rl_inL_homLt (hl : IsLimWoodin l) : InL.emb (HomLt l omega) (Rl _) = Rl N :=
  (InL.emb (HomLt l omega)).map_Rl_eq fun x hx =>
    ⟨⟨x, ((inL_self _).mem (singleton_mem_HomLt hl hx)).mem (mem_upair.2 (.inl rfl))⟩, rfl⟩

omit [Countable N] in
/-- If every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`, then `Hom_{<l}` is the power set of the reals in
`L(Hom_{<l})`. -/
theorem map_power_inL_homLt (hl : IsLimWoodin l)
    (h : ∀ E : N, E ⊆ Rl N → InL (HomLt l omega) E → E ∈ HomLt l omega) :
    InL.emb (HomLt l omega) (power (Rl _)) = HomLt l omega := by
  let e := InL.emb (HomLt l omega)
  have hR : e (Rl _) = Rl N := map_Rl_inL_homLt hl
  refine SetModel.ext fun B => ⟨fun hB => ?_, fun hB => ?_⟩
  · obtain ⟨B, hB, rfl⟩ := e.mem_map.1 hB
    exact h _ (hR ▸ e.subset_iff.2 (mem_power.1 (e.mem_iff.1 hB))) B.2
  · exact e.mem_map.2 ⟨⟨B, (inL_self _).mem hB⟩, mem_power.2 (e.subset_iff.1 (hR ▸ (mem_HomLt.1 hB).1)), rfl⟩

/-- If every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`, then all sets of reals of `L(Hom_{<l})` are Suslin in
`L(Hom_{<l})`: a set in `Hom_{<l}` has a scale whose relation is in `Hom_{<l}`, by Theorem 5.3. -/
theorem isSuslin_inL_homLt (hl : IsLimWoodin l)
    (h : ∀ E : N, E ⊆ Rl N → InL (HomLt l omega) E → E ∈ HomLt l omega) {E : classSub (InL (HomLt l omega))}
    (hE : E ⊆ Rl _) : IsSuslin E := by
  let e := InL.emb (HomLt l omega)
  have hR : e (Rl _) = Rl N := map_Rl_inL_homLt hl
  have hdc : DCon (Rl (classSub (InL (HomLt l omega)))) :=
    e.dcon_Rl (fun x hx => (e.mem_map.1 (hR.symm ▸ hx)).imp fun _ h => h.2.symm) (dc_of_isZFC N (Rl N))
  have hE' : e E ∈ HomLt l omega := h _ (hR ▸ e.subset_iff.2 hE) E.2
  obtain ⟨ψ, hψ, hC⟩ := theorem5_3 hl hE'
  obtain ⟨D, hD, hD0, hD1⟩ := exists_join_HomLt hl hC hE'
  obtain ⟨D₀, rfl⟩ : ∃ D₀, e D₀ = D := ⟨⟨D, (inL_self _).mem hD⟩, rfl⟩
  have h1 : tsec 1 D₀ = E := e.inj ((map_tsec_of_eq hR 1 D₀).trans hD1)
  have h2 : RScl (tsec 0 D₀) (tsec 1 D₀) := by
    refine (UR.iff_of_emb (P := fun _ A => RScl (tsec 0 A) (tsec 1 A)) (UR.rScl 0 1) e hR).1 ?_
    rw [hD0, hD1]; exact hψ.rScl
  rw [← h1]
  exact (h2.scaleOn hdc (tsec_subset _ _) (tsec_subset _ _)).isSuslin hdc.ccRl

/-- If every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`, then `L(Hom_{<l})` satisfies `AD⁺`: the sets in
`Hom_{<l}` are determined, and `AD⁺` holds in a model of AD in which all sets of reals are Suslin. -/
theorem adPlus_inL_homLt (hl : IsLimWoodin l)
    (h : ∀ E : N, E ⊆ Rl N → InL (HomLt l omega) E → E ∈ HomLt l omega) :
    ADPlus (classSub (InL (HomLt l omega))) := by
  let e := InL.emb (HomLt l omega)
  have hR : e (Rl _) = Rl N := map_Rl_inL_homLt hl
  have hAD : AD (classSub (InL (HomLt l omega))) := fun E hE => isDet_iff_sDet.2
    ((UR.iff_of_emb (P := fun _ E => SDet E) UR.sDet e hR).1
      (isDet_iff_sDet.1 (HomLt.isDet hl (h _ (hR ▸ e.subset_iff.2 hE) E.2))))
  let i : EndEmb (classSub (InL (HomLt l omega))) (classSub (InL (HomLt l omega))) :=
    ⟨id, fun _ _ => .rfl, fun _ _ h => h, fun _ u _ => ⟨u, rfl⟩⟩
  exact adPlus_of_suslin i rfl hAD fun A hA => isSuslin_inL_homLt hl h hA

end LHom

/-- **`L(Hom_{<l})` is a counterexample.** Its sets of reals are the elements of `Hom_{<l}`, since `Hom_{<l}` is sealed
(`HomModel.sealedLt_of_rflCtr`, `SealedLt.mem_homLt_of_inL`). They are determined and Suslin in `L(Hom_{<l})`, so it
satisfies `AD⁺` (`adPlus_inL_homLt`). The formula holds in `L(Hom_{<l})` because it holds in a level. If it held in a
level over a proper initial segment of the Wadge order, then this would be the set of the sets below some
`C ∈ Hom_{<l}`, against `HomModel.leastFor_of_rflCtr`. -/
theorem HomModel.rflCtr_inL_homLt (M : HomModel V) (hφ : IsSigma1 φ) (h : RflCtr φ V) {A : V} (hA : A ⊆ Rl V)
    (h1 : φ.Realize Empty.elim ![A, power (Rl V)]) (h2 : ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ) {Y T : M.N}
    (hT : M.Star Y T A) : RflCtr φ (classSub (InL (HomLt M.l omega))) := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  obtain ⟨h3, ⟨ζ, hζ, h4⟩, h5⟩ := M.leastFor_of_rflCtr h.adPlus h.inL h.sus hφ hθ h1 (h2 θ hθ) hT
  have hs : ∀ E : M.N, E ⊆ Rl M.N → InL (HomLt M.l omega) E → E ∈ HomLt M.l omega := fun E hE hi =>
    (M.sealedLt_of_rflCtr hφ h hA h1 h2 hT).mem_homLt_of_inL M.limlim hE hi
  let e := InL.emb (HomLt M.l omega)
  have hR : e (Rl _) = Rl M.N := map_Rl_inL_homLt M.lim
  have hP : e (power (Rl _)) = HomLt M.l omega := map_power_inL_homLt M.lim hs
  have hb : InL.base (HomLt M.l omega) = power (Rl (classSub (InL (HomLt M.l omega)))) := e.inj hP.symm
  have hAD := adPlus_inL_homLt M.lim hs
  have hw := hAD.ad.isWadgeWo hAD.dc
  obtain ⟨B, hB⟩ : ∃ B, e B = proj T Y := ⟨⟨_, (inL_self _).mem h3⟩, rfl⟩
  have hBR : B ⊆ Rl _ := e.subset_iff.1 (by rw [hR, hB]; exact (mem_HomLt.1 h3).1)
  -- the levels of `L(Hom_{<l})` and of `N`
  have key : ∀ (X : classSub (InL (HomLt M.l omega))) (ξ : classSub (InL (HomLt M.l omega))),
      RIn (Lv (e X) (e ξ)) φ ![proj T Y, e X] ↔ RIn (Lv X ξ) φ ![B, X] := fun X ξ => by
    rw [← e.map_Lv, ← e.rIn_iff]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> [exact hB.symm; rfl]
  refine ⟨hAD, hb ▸ InL.forall_base _, fun E hE => isSuslin_inL_homLt M.lim hs hE, B, hBR, ?_, ?_⟩
  · obtain ⟨ξ, rfl⟩ := InL.exists_ord (HomLt M.l omega) hζ
    have h6 := (key (power (Rl _)) ξ).1 (by rw [hP]; exact h4)
    exact hφ.of_rIn (isTrans_Lv _ _) _ (fun i => by
      fin_cases i <;> [exact isTrans_Lv _ _ _ (self_mem_Lv _ ξ) _ (mem_power.2 hBR); exact self_mem_Lv _ ξ]) h6
  · rintro t ht ⟨α, P, hα, hPs, hPn, hc, hBP, h6⟩
    -- `P` is the set of the sets below a set `C` of least rank outside `P`
    obtain ⟨C, hC, hCm⟩ := hw.2 (power (Rl _) \ P) (fun _ h => (mem_sdiff.1 h).1) (by
      by_contra hn
      push Not at hn
      exact hPn (Subset.antisymm hPs fun D hD => by_contra fun h => hn D (mem_sdiff.2 ⟨hD, h⟩)))
    obtain ⟨hCR, hCP⟩ := mem_sdiff.1 hC
    have hPC : P = wlow C := SetModel.ext fun D => by
      rw [mem_wlow]
      constructor
      · intro hD
        have hDR := mem_power.1 (hPs D hD)
        have h7 : ¬ WLe C D := fun h => hCP (hc C D hD (mem_power.1 hCR) h)
        exact ⟨hDR, (hw.1 D C hDR (mem_power.1 hCR)).resolve_right h7, h7⟩
      · rintro ⟨hDR, -, h7⟩
        exact by_contra fun h => h7 (hCm D (mem_sdiff.2 ⟨mem_power.2 hDR, h⟩))
    have hPe : e P = wlow (e C) := (congrArg e hPC).trans (e.map_wlow hR C)
    refine h5 (e C) ((congrArg (e C ∈ ·) hP).mp (e.mem_iff.2 hCR)) (by rw [← hPe, ← hB]; exact e.mem_iff.2 hBP) (e α)
      (e.isOrd_iff.2 (ht.isOrd.mem hα)) ?_
    rw [← hPe]
    exact (key P α).2 h6

/-- The set `Hom_{<l}` of `N` belongs to `HC` of `V`, and `L(Hom_{<l})` is the same in `N` and in `V`. The set is an
element of a level of `N` below `l`, and these levels are countable sets of `V`. -/
theorem HomModel.exists_isHC_homLt (M : HomModel V) :
    ∃ P : V, IsHC P ∧ Nonempty (classSub (InL (HomLt M.l omega)) ≃[L] classSub (InL P)) := by
  have hl := M.lim.1
  have hω := isOrd_omega (V := M.N)
  have h1 : HomLt M.l omega ∈ Vs (succ (succ (succ (omega : M.N)))) := by
    rw [Vs_succ hω.succ.succ, Vs_succ hω.succ, Vs_succ hω, mem_power]
    exact fun A hA => mem_power.2 fun x hx => mem_power.2 (Rl_subset_Vs_omega ((mem_HomLt.1 hA).1 x hx))
  have hξ : succ (succ (succ (omega : M.N))) ∈ M.l := hl.succ_mem (hl.succ_mem (hl.succ_mem M.lim.omega_mem))
  obtain ⟨R, hR, hRe⟩ := M.level.level _ hξ
  obtain ⟨P, hP, hPe⟩ := M.G.chkEmb.mem_map.1 (hRe ▸ (M.f.comp M.H.chkEmb).mem_iff.2 h1)
  have hRt : IsTrans R := M.G.chkEmb.isTrans_iff.1 (hRe ▸ (M.f.comp M.H.chkEmb).isTrans_iff.2
    (isTrans_Vs (hl.1.mem hξ)))
  obtain ⟨F, -⟩ := exists_outer_equiv (M.f.comp M.H.chkEmb) M.G.chkEmb (fun α hα => by
    obtain ⟨β, rfl⟩ := M.ord_f α hα
    obtain ⟨γ, rfl⟩ := M.H.exists_eq_chk_of_isOrd (M.f.isOrd_iff.1 hα)
    exact ⟨γ, rfl⟩) (fun α hα => M.G.exists_eq_chk_of_isOrd hα) hPe
  exact ⟨P, (leC_of_subset (tc_subset hRt (hRt P hP))).trans hR, ⟨F⟩⟩

end DerivedModel
