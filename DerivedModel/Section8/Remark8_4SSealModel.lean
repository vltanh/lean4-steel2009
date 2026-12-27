module

public import DerivedModel.Section8.Remark8_4SLevels
public import DerivedModel.Section8.Remark8_4SSeal
public import DerivedModel.Section8.Remark8_4SSealed

/-!
# Sealing in the model of a counterexample

Let `V` be a counterexample to the reflection theorem, and let `N` be the model of a `HomModel` for
`V`. Then `Hom_{<l}` is sealed in all extensions of `N` by forcing notions in `V_l`.

* `UnsealedAt g S f l`: the internal collapse of `V[J]` sends the function `f` to a set different
  from `Hom_{<l}`. `unsealedAt_iff`: for the function with the constant value `Hom_{<l}` this says
  that the embedding by the tower does not send `Hom_{<l}` to `Hom_{<l}` of `V[J]`.
* `exists_condition_of_not_sealedTow`: if `SealedTow l` fails, then a condition of a tower forces
  the failure.
* `exists_formula_sealedTow`: one formula defines the failure of `SealedTow` in all countable models
  of ZFC.
* `HomModel.sealedTow_of_rflCtr`, `HomModel.sealedLt_of_rflCtr`: the theorem, for the towers of `N`
  and for the towers of its small extensions.

## References

* J. R. Steel, *The derived model theorem*, Claim 4 in the proof of Lemma 7.4.
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 31.

Lemma 31 is the alternative that `L(A, ℝ)` of `N[x]` satisfies the formula for some `A ∈ Hom_{<l}`
and a real `x`, or `Hom_{<l}` is sealed. In a counterexample the first case is excluded. This is a
part of `HomModel.leastFor_of_rflCtr`, for the levels over the sets below some `C ∈ Hom_{<l}` in
place of `L(A, ℝ)`. The proof for one tower is that of Claim 4 (`towJ_homLt_eq_of_leastFor`). Steel
and Trang choose the embedding of `N[x]` for a filter that contains a given condition. Here
`HomModel.exists_ext` gives such a filter for which `N[J]` is again a model for `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The failure of sealing is definable -/

section Formula

/-- Some internal collapse of the functions in `S` modulo `g` sends the function `f` to a set
different from `Hom_{<l}`. -/
def UnsealedAt {V : Type u} [L.Structure V] [IsZF V] (g S f l : V) : Prop :=
  ∃ w, IsColl g S w ∧ app w f ≠ HomLt l omega

theorem up_unsealedAt : UP.{u} fun _ (c : Fin 4 → _) => UnsealedAt (c 0) (c 1) (c 2) (c 3) := by
  refine .ex (.and (UP.isColl.subst (t := ![fun _ c => c 0, fun _ c => c 1, fun _ c => c 4]) fun i => ?_) (by prove_up))
  fin_cases i <;> exact .var _

/-- The functions on the conditions of the countable tower at `δ` with values in the transitive
closure of `{x}`. -/
noncomputable def towFns {V : Type u} [L.Structure V] [IsZF V] (δ x : V) : V := fnS (condQ δ) (tc (upair x x))

@[defnu] protected theorem UT.towFns {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => towFns (f A c) (g A c) := by
  unfold DerivedModel.towFns fnS condQ; prove_up

variable {N : Type u} [L.Structure N] [IsZFC N] {l δ : N}

/-- The failure of the equality for a generic filter `J` in terms of the internal collapse of
`N[J]`. -/
theorem unsealedAt_iff {hδ : IsLim δ} {J : Generic (towerQ δ hδ)} {π : (J.uf (.countable hδ)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hδ) π) {x l : N} :
    UnsealedAt J.gen (J.chkEmb (towFns δ x)) (J.chkEmb (SetModel.cstF x)) (J.chkEmb l) ↔
      towJ J π x ≠ HomLt (J.chkEmb l) omega := by
  have hx : x ∈ tc (upair x x) := subset_tc _ _ (by simp)
  have h0 : ∃ y, y ∈ tc (upair x x) := ⟨x, hx⟩
  have hN : IsTrans (tc (upair x x)) := isTrans_tc _
  have hf : (J.cstFnc (.countable hδ) x).val ∈ fnS (towerQ δ hδ).P (tc (upair x x)) :=
    cstF_mem_fnS (J.mem_P (Generic.one_mem_of_isTower (.countable hδ) J)) hx
  obtain ⟨w, hw, hw'⟩ := hπ.exists_isColl hN h0
  have key : ∀ w', IsColl J.gen (J.chkEmb (towFns δ x)) w' → app w' (J.chkEmb (SetModel.cstF x)) = towJ J π x :=
      fun w' h => by
    have h1 := Generic.app_isColl_eq hN h0 (Subset.refl _) h hw hf
    exact h1.trans ((hw' _ hf).trans (congrArg π (Generic.cls_cstFnc x)))
  exact ⟨fun ⟨w', h1, h2⟩ => key w' h1 ▸ h2, fun h => ⟨w, hw, (key w hw).symm ▸ h⟩⟩

variable [Countable N]

/-- **A condition forces the failure.** If the embedding by a countable tower does not send
`Hom_{<l}` to `Hom_{<l}` of the extension, for one generic filter, then this holds for all generic
filters that contain a certain condition. -/
theorem exists_condition_of_not_sealedTow (h : ¬ SealedTow l) : ∃ (δ : N) (hδ : IsLim δ), IsWoodin δ ∧ δ ∈ l ∧
    ∃ q, q ∈ (towerQ δ hδ).P ∧ ∀ J : Generic (towerQ δ hδ), q ∈ J →
      UnsealedAt J.gen (J.chkEmb (towFns δ (HomLt l omega))) (J.chkEmb (SetModel.cstF (HomLt l omega)))
        (J.chkEmb l) := by
  unfold SealedTow at h
  push Not at h
  obtain ⟨δ, hδ, hW, hδl, J, π, hπ, hne⟩ := h
  obtain ⟨q, hq, h1⟩ := up_unsealedAt.exists_forced J
    ![genN (condQ δ), chk (towFns δ (HomLt l omega)), chk (SetModel.cstF (HomLt l omega)), chk l]
    ((unsealedAt_iff hπ).2 hne)
  exact ⟨δ, hδ, hW, hδl, q, J.mem_P hq, h1⟩

/-- **One formula for the failure of sealing**, in all countable models of ZFC: a condition of the
countable tower at some Woodin cardinal below `l` forces `UnsealedAt`. -/
theorem exists_formula_sealedTow : ∃ χ : L.BoundedFormula Empty 1, ∀ {A : Type u} [L.Structure A] [IsZFC A]
    [Countable A] (l : A), χ.Realize Empty.elim ![l] ↔ ¬ SealedTow l := by
  obtain ⟨ψ, hψ⟩ := up_unsealedAt.{u}
  have h1 : UP.{u} fun _ (c : Fin 1 → _) => ∃ δ, δ ∈ c 0 ∧ IsWoodin δ ∧ ∃ q, Forces (condQ δ) (towerRel (condQ δ)) ψ q
      ![genN (condQ δ), chk (towFns δ (HomLt (c 0) omega)), chk (SetModel.cstF (HomLt (c 0) omega)), chk (c 0)] := by
    refine .ex (.and (by prove_up) (.and (UP.isWoodin.subst (t := ![fun _ c => c 1]) fun i => by
      fin_cases i; exact .var _) (.ex ?_)))
    refine (UP.forces ψ (f := fun _ c => condQ (c 1)) (g := fun _ c => towerRel (condQ (c 1))) (h := fun _ c => c 2)
      (v := ![fun _ c => genN (condQ (c 1)), fun _ c => chk (towFns (c 1) (HomLt (c 0) omega)),
        fun _ c => chk (SetModel.cstF (HomLt (c 0) omega)), fun _ c => chk (c 0)])
      (by unfold condQ; prove_up) (by unfold towerRel condQ Pr; prove_up) (.var _) fun i => ?_).congr fun A c =>
        iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
    fin_cases i
    · exact (by unfold condQ; prove_up : UT fun _ (c : Fin 3 → _) => genN (condQ (c 1)))
    · exact (by prove_up : UT fun _ (c : Fin 3 → _) => chk (towFns (c 1) (HomLt (c 0) omega)))
    · exact (by unfold SetModel.cstF; prove_up : UT fun _ (c : Fin 3 → _) => chk (SetModel.cstF (HomLt (c 0) omega)))
    · exact (by prove_up : UT fun _ (c : Fin 3 → _) => chk (c 0))
  obtain ⟨χ, hχ⟩ := h1
  refine ⟨χ, fun {A _ _ _} l => (hχ ⟨A⟩ ![l]).symm.trans ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨δ, hδl, hW, q, hq⟩ hs
    have hδ : IsLim δ := hW.1.isLim
    have h2 := (forces_iff (ℙ := towerQ δ hδ)).1 hq
    obtain ⟨J, hJ⟩ := exists_generic (towerQ δ hδ) h2.1
    obtain ⟨π, hπ⟩ := J.exists_isCollapse hδ hW.hasStrongEmb
    have h3 := (hψ ⟨J.Ext⟩ _).2 (h2.2 J hJ)
    exact (unsealedAt_iff hπ).1 h3 (hs δ hδ hW hδl J π hπ)
  · obtain ⟨δ, hδ, hW, hδl, q, hq, h2⟩ := exists_condition_of_not_sealedTow h
    exact ⟨δ, hδl, hW, q, (forces_iff (ℙ := towerQ δ hδ)).2 ⟨hq, fun J hJ => (hψ ⟨J.Ext⟩ _).1 (h2 J hJ)⟩⟩

end Formula

/-! ### The model of a counterexample -/

/-- One formula defines `LeastFor` in all models. -/
theorem up_leastFor (φ : L.BoundedFormula Empty 2) : UP.{u} fun _ (c : Fin 2 → _) => LeastFor φ (c 0) (c 1) := by
  unfold LeastFor; prove_up

namespace HomModel

variable {V : Type u} [L.Structure V] [IsZF V] {φ : L.BoundedFormula Empty 2} [Countable V]

/-- **Sealing for the towers of the model.** Suppose that a condition of the countable tower at `δ`
forces the failure. By `exists_ext` it belongs to a filter `J` such that `N[J]` is the model of a
`HomModel` for `V`. So `LeastFor` holds in `N` and in `N[J]` by `leastFor_of_rflCtr`, and the
equality holds for `J` by `towJ_homLt_eq_of_leastFor`.

Departure from Steel and Trang, Lemma 31: they derive the equality for `J` from an inclusion for
which they give no argument and which is equivalent to the equality (see `Remark8_4SSeal.lean`).
Here it follows from `LeastFor` in `N` and in `N[J]`, as in Claim 4 of the proof of Lemma 7.4. -/
theorem sealedTow_of_rflCtr (M : HomModel V) (hφ : IsSigma1 φ) (h : RflCtr φ V) {A : V}
    (h1 : φ.Realize Empty.elim ![A, power (Rl V)]) (h2 : ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ) {Y T : M.N}
    (hT : M.Star Y T A) : SealedTow M.l := by
  by_contra hs
  obtain ⟨δ, hδ, hW, hδl, q, hq, h3⟩ := exists_condition_of_not_sealedTow hs
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  have hP : (towerQ δ hδ).P ∈ Vs M.l := isTrans_mem_Vs M.lim.1 (fun x hx => (mem_condQ.1 hx).1)
    (Vs_mem_Vs M.lim.1 hδl)
  obtain ⟨J, M', e, hqJ, hl, hY⟩ := M.exists_ext hP hq
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hδ hW.hasStrongEmb
  have h4 := M'.leastFor_of_rflCtr h.adPlus h.inL h.sus hφ hθ h1 (h2 θ hθ) (hY Y T A hT)
  have h5 : LeastFor φ (HomLt (J.chkEmb M.l) omega) (proj (J.chkEmb T) (J.chkEmb Y)) := by
    have h6 : UP.{u} fun _ (c : Fin 3 → _) => LeastFor φ (HomLt (c 0) omega) (proj (c 1) (c 2)) :=
      (up_leastFor φ).subst (t := ![fun _ c => HomLt (c 0) omega, fun _ c => proj (c 1) (c 2)]) fun i => by
        fin_cases i
        · exact (by prove_up : UT fun _ (c : Fin 3 → _) => HomLt (c 0) omega)
        · exact (by prove_up : UT fun _ (c : Fin 3 → _) => proj (c 1) (c 2))
    refine (h6.map_iff e.toElementaryEmbedding ![J.chkEmb M.l, J.chkEmb T, J.chkEmb Y]).1 ?_
    change LeastFor φ (HomLt (e (J.chkEmb M.l)) omega) (proj (e (J.chkEmb T)) (e (J.chkEmb Y)))
    rwa [hl]
  exact (unsealedAt_iff hπ).1 (h3 J hqJ) (towJ_homLt_eq_of_leastFor M.lim hW hδl hδ J hπ hT.1
    (M.leastFor_of_rflCtr h.adPlus h.inL h.sus hφ hθ h1 (h2 θ hθ) hT) h5)

/-- **Sealing in the model of a counterexample.** Let `V` be a counterexample for `φ`, and let `M`
be a `HomModel` for `V` in which a tree gives the set of the counterexample. Then `Hom_{<l}` is
sealed.

The failure of `SealedTow` in an extension by a forcing notion in `V_l` is forced by a condition,
because one formula defines it. By `exists_ext` the condition belongs to a filter `g` such that
`N[g]` is the model of a `HomModel` for `V`, and there `SealedTow` holds by
`sealedTow_of_rflCtr`. -/
theorem sealedLt_of_rflCtr (M : HomModel V) (hφ : IsSigma1 φ) (h : RflCtr φ V) {A : V}
    (h1 : φ.Realize Empty.elim ![A, power (Rl V)]) (h2 : ∀ θ, IsTheta θ → ¬ Rfl8 θ A φ) {Y T : M.N}
    (hT : M.Star Y T A) : SealedLt M.l := by
  intro ℙ hℙ G
  change SealedTow (G.chkEmb M.l)
  by_contra hs
  obtain ⟨χ, hχ⟩ := exists_formula_sealedTow.{u}
  obtain ⟨p, hp, h3⟩ := (G.realize_iff χ ![chk M.l]).1 (by
    have h4 := (hχ (G.chkEmb M.l)).2 hs
    convert h4 using 1
    funext i; fin_cases i; rfl)
  obtain ⟨g, M', e, hpg, hl, hY⟩ := M.exists_ext hℙ (G.mem_P hp)
  have h4 : ¬ SealedTow (g.chkEmb M.l) := (hχ _).1 (by
    have h5 := (forces_iff.1 h3).2 g hpg
    convert h5 using 1
    funext i; fin_cases i; rfl)
  refine h4 ?_
  have h5 := SealedTow.map (equivEmb e.symm) e.symm.surjective
    (M'.sealedTow_of_rflCtr hφ h h1 h2 (hY Y T A hT))
  have h6 : equivEmb e.symm M'.l = g.chkEmb M.l := by rw [← hl]; exact e.symm_apply_apply _
  rwa [h6] at h5

end HomModel

end DerivedModel
