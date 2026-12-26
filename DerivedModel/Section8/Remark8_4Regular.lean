module

public import DerivedModel.Section7.Theorem7_2Choice
public import DerivedModel.Section7.SymmetricHull
public import DerivedModel.Section8.Lemma8_3Levels
public import DerivedModel.Section8.Remark8_4Level
public import SetModel.Reflection.PointedCodes
public import SetModel.Reflection.Setting

/-!
# `Θ` is regular for functions on the reals if some set of reals is not Suslin

Let `W` be a model of `AD⁺` with a set `E` of reals that is not Suslin.

* `isODR_of_last`: in a model of AD and DC with a good tree `T` on `ω × κ` for the largest Suslin cardinal,
  every set of reals is definable from `T`, `κ`, a real and ordinals. It belongs to `L(ult(κ), ult(T), ℝ)` for
  the ultrapower of the tree by the cone measure.
* `ADPlus.exists_isODR`: there is a set `g` such that every set of reals of `W` is definable from `g`, a real and
  ordinals. A set `B` of reals belongs to an inner model `L(F, ℝ)` with such a tree. The norm relation of the
  projection of the tree is Suslin, so it is Wadge reducible to `E` or to its complement, and `κ` is bounded below
  `Θ` independently of `B`. So the tree is the value at a real of a fixed map `g` of the reals onto a power set.
* `ADPlus.bounded_of_not_isSuslin`: every function from the reals to `Θ` is bounded.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 12 and 13.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Models with a tree for the largest Suslin cardinal -/

section Last

/-- The version of `isODR_of_last` for countable models. -/
theorem isODR_of_last_of_countable {V : Type u} [L.Structure V] [IsZF V] [Countable V] (h : AD V) (hDC : DC V)
    {e : Fin 5 → ℕ} {κ T : V} (hT : IsGT e κ T (trS T κ)) (hL : Last κ T) {B : V} (hB : B ⊆ Rl V) :
    IsODR (opair κ T) B := by
  obtain ⟨p, hp⟩ : ∃ p, p = opair (ulO κ) (ulT κ T) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = opair p (Rl V) := ⟨_, rfl⟩
  have hXR : InL X (Rl V) := hX ▸ inL_right _ _
  have h1 : InL X p := hX ▸ inL_left _ _
  rw [hp] at h1
  have h2 := h1.of_opair
  obtain ⟨B', hB'⟩ := (InL.emb X).exists_eq_of_last
    ((InL.emb X).map_Rl_eq fun x hx => ⟨⟨x, hXR.mem hx⟩, rfl⟩) (fun β hβ => InL.exists_ord X hβ)
      h hDC hT hL (S := ⟨_, h2.2⟩) (κ₁ := ⟨_, h2.1⟩) rfl rfl hB
  have h3 : InL X B := hB' ▸ B'.property
  -- the ultrapower is hereditarily definable from the tree
  have hq := (IsOD.self (opair κ T))
  have hκ : IsOD (opair κ T) κ := .ord hT.ord
  have hTq : IsOD (opair κ T) T := .of_opair_right (.self T)
  have hpq : HD (opair κ T) p := hp ▸ (HD.ord (isOrd_ulO κ)).opair (.of_isTreeOn (isOrd_ulO κ)
    (isTreeOn_ulT hT.tree) (.op₂ (F := fun _ x y => ulT x y) (by prove_up) hκ hTq))
  have hR : IsODR (opair κ T) (Rl V) := .of_isOD (IsOD.of_UT (f := fun A (_ : Fin 0 → A) => Rl A)
    (by prove_up) (c := Fin.elim0) fun i => i.elim0)
  refine InL.closed_induction (D := IsODR (opair κ T)) (fun hf _ hc => .of_UT hf hc)
    (fun α hα => .of_isOD (.ord hα)) (fun z hz => .of_isOD (.of_mem_Vs_omega hz)) (fun z hz => ?_) h3
  let S : V := upair X X ∪ (X ∪ (tc (upair p p) ∪ (upair (Rl V) (Rl V) ∪ (Rl V ∪ Vs omega))))
  have hS : ∀ z, z ∈ S ↔ z = X ∨ z ∈ X ∨ z ∈ tc (upair p p) ∨ z = Rl V ∨ z ∈ Rl V ∨ z ∈ Vs (omega : V) :=
    fun z => by simp only [S, mem_union, mem_upair, or_self]
  have hpt : p ∈ tc (upair p p) := subset_tc _ _ (by simp)
  have h4 : z ∈ S := tc_subset (fun y hy w hw => ?_)
    (fun w hw => (hS w).2 (.inl (by simpa using hw))) z hz
  · have hpR : IsODR (opair κ T) p := .of_isOD hpq.isOD
    rcases (hS z).1 h4 with rfl | h | h | rfl | h | h
    · rw [hX]; exact .op₂ (F := fun _ x y => opair x y) (by prove_up) hpR hR
    · rw [hX, opair, mem_upair] at h
      rcases h with rfl | rfl
      · exact .op₂ (F := fun _ x y => upair x y) (by prove_up) hpR hpR
      · exact .op₂ (F := fun _ x y => upair x y) (by prove_up) hpR hR
    · exact .of_isOD (hpq z h)
    · exact hR
    · exact .real h
    · exact .of_isOD (.of_mem_Vs_omega h)
  · rw [hS] at hy ⊢
    rcases hy with rfl | hy | hy | rfl | hy | hy
    · exact .inr (.inl hw)
    · rw [hX, opair, mem_upair] at hy
      rcases hy with rfl | rfl
      · rw [mem_upair, or_self] at hw; exact .inr (.inr (.inl (hw ▸ hpt)))
      · rw [mem_upair] at hw
        rcases hw with rfl | rfl
        · exact .inr (.inr (.inl hpt))
        · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inl (isTrans_tc _ y hy w hw)))
    · exact .inr (.inr (.inr (.inr (.inl hw))))
    · exact .inr (.inr (.inr (.inr (.inr (Rl_subset_Vs_omega hy w hw)))))
    · exact .inr (.inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))))

/-- **Definability from the tree.** In a model of AD and DC with a good tree `T` on `ω × κ` for the largest
Suslin cardinal, every set of reals is definable from `T`, `κ`, a real and ordinals. -/
theorem isODR_of_last {V : Type u} [L.Structure V] [IsZF V] (h : AD V) (hDC : DC V)
    {e : Fin 5 → ℕ} {κ T : V} (hT : IsGT e κ T (trS T κ)) (hL : Last κ T) {B : V} (hB : B ⊆ Rl V) :
    IsODR (opair κ T) B := by
  obtain ⟨M, hM, hs⟩ := exists_countable_sub (s := {κ, T, B}) (by simp)
  have hκM : κ ∈ M := hs (by simp)
  have hTM : T ∈ M := hs (by simp)
  have hBM : B ∈ M := hs (by simp)
  have h1 : AD M ∧ DC M := (UP.map_iff (P := fun B (_ : Fin 0 → B) => AD B ∧ DC B) (by unfold AD DC; prove_up)
    M.subtype ![]).1 ⟨h, hDC⟩
  have h2 : IsGT e (⟨κ, hκM⟩ : M) ⟨T, hTM⟩ (trS ⟨T, hTM⟩ ⟨κ, hκM⟩) ∧ Last (⟨κ, hκM⟩ : M) ⟨T, hTM⟩ :=
    (UP.map_iff (P := fun B (c : Fin 2 → B) => IsGT e (c 0) (c 1) (trS (c 1) (c 0)) ∧ Last (c 0) (c 1))
      (by prove_up) M.subtype ![⟨κ, hκM⟩, ⟨T, hTM⟩]).1 ⟨hT, hL⟩
  have h3 : (⟨B, hBM⟩ : M) ⊆ Rl M := (UP.map_iff (P := fun B (c : Fin 1 → B) => c 0 ⊆ Rl B) (by prove_up)
    M.subtype ![⟨B, hBM⟩]).1 hB
  exact (UP.map_iff (P := fun B (c : Fin 3 → B) => IsODR (opair (c 0) (c 1)) (c 2)) (by prove_up)
    M.subtype ![⟨κ, hκM⟩, ⟨T, hTM⟩, ⟨B, hBM⟩]).2 (isODR_of_last_of_countable h1.1 h1.2 h2.1 h2.2 h3)

end Last

/-! ### The bound of the length of the tree -/

section Bound

variable {V : Type u} [L.Structure V] [IsZF V] {E : V}

/-- The relation `≤*` of the first norm of a good tree is Wadge reducible to the projection of the tree. -/
theorem _root_.SetModel.IsGTNorms.wLe_leSt {a b κ U φ : V} (ha : a ∈ (omega : V)) (h : IsGTNorms a b κ U φ) :
    WLe (leSt U (app φ ∅)) U := by
  have h0 := empty_mem_omega (V := V)
  refine wLe_iff.2 ⟨leSt_subset _ _, _, (isCts_mk ha).comp (isCts_mk h0), .inl fun w hw => ?_⟩
  have h1 : app (lam (Rl V) fun x => app (lam (Rl V) fun x => mk a x) (app (lam (Rl V) fun x => mk ∅ x) x)) w =
      mk a (mk ∅ w) := by rw [app_lam hw, app_lam hw, app_lam (mk_mem h0 hw)]
  rw [h1]
  have h2 := h.le ∅ (evn w) (odd w) h0 (evn_mem hw) (odd_mem hw)
  rw [LeN, jn_evn_odd hw] at h2
  rw [h2]
  conv_lhs => rw [← jn_evn_odd hw]
  exact jn_mem_leSt (evn_mem hw) (odd_mem hw)

/-- **Definability of the sets of reals.** Under `AD⁺`, if some set of reals is not Suslin, then there is a set
`g` such that every set of reals is definable from `g`, a real and ordinals. -/
theorem ADPlus.exists_isODR (h : ADPlus V) (hE : E ⊆ Rl V) (hn : ¬ IsSuslin E) :
    ∃ g, ∀ B, B ⊆ Rl V → IsODR g B := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  obtain ⟨β, hβ, hβ'⟩ := exists_normBound hE hθ
  -- the trees on ordinals up to `β` are the values of one function at the reals
  obtain ⟨l, hl⟩ : ∃ l, l = β ∪ omega := ⟨_, rfl⟩
  have hlθ : l ∈ θ := hl ▸ hθ.1.union_mem hβ hθ.omega_mem
  have hlo : IsOrd l := hθ.1.mem hlθ
  have hωl : omega ⊆ l := fun z hz => hl ▸ mem_union.2 (.inr hz)
  have hβl : β ⊆ l := fun z hz => hl ▸ mem_union.2 (.inl hz)
  have hlI : IsImR l := hθ.isImR hlθ fun h0 => notMem_empty _ (h0 ▸ hωl _ empty_mem_omega)
  have hK : prod (FinSeq (omega : V)) (FinSeq l) ≼ᶜ l :=
    (prod_leC ((FinSeq_leC_ord isOrd_omega (Subset.refl _)).trans (leC_of_subset hωl))
      (FinSeq_leC_ord hlo hωl)).trans (square_leC_ord hlo hωl)
  obtain ⟨g, hg, hg'⟩ := (h.ad.isImR_power hlo hlI).power_of_leC hK
  refine ⟨g, fun B hB => ?_⟩
  -- an inner model that contains `B` and has a good tree
  obtain ⟨F, hF, hA, hD, hO, ⟨B', hB'⟩, ⟨E', hE', hEE⟩, -⟩ := h.exists_inner hB hE hθ hθ.omega_mem
  obtain ⟨j, hj⟩ : ∃ j, j = InL.emb (opair F (Rl V)) := ⟨_, rfl⟩
  rw [← hj] at hB' hEE
  have hR : j (Rl _) = Rl V := hj ▸ InL.emb_Rl F
  obtain ⟨S⟩ := nonempty_suslinTop_of_ordDet hA hD hO ⟨E', hE', fun h1 => hn (hEE ▸ isSuslin_map hR h1)⟩
  obtain ⟨e, κ, T, hG, hL⟩ := S.exists_isGT hA
  have hBR : B' ⊆ Rl _ := j.subset_iff.1 (by rw [hB', hR]; exact hB)
  obtain ⟨r, hr, h1⟩ := isODR_of_last hA hD hG hL hBR
  have hrR : j r ∈ Rl V := j.mem_Rl_iff.2 hr
  have h2 : IsOD (opair (opair (j κ) (j T)) (j r)) B := by
    refine ODIn.isOD h.ad h.dc hF ⟨opair (opair κ T) r, B', ?_, ?_, h1⟩
    · rw [← j.map_opair, ← j.map_opair, hj]; rfl
    · rw [← hB', hj]; rfl
  -- the length of the tree
  have hκ : IsOrd (j κ) := j.isOrd_iff.2 hG.ord
  have hT : IsTreeOn (j T) (j κ) := j.isTreeOn hG.tree
  have hU : proj T κ ⊆ Rl _ := fun x hx => mem_Rl.2 (mem_proj.1 hx).1
  have hU' : j (proj T κ) ⊆ Rl V := by have h3 := j.subset_iff.2 hU; rwa [hR] at h3
  have hUs : IsSuslin (j (proj T κ)) := isSuslin_map hR ⟨T, κ, hG.ord, hG.tree, rfl⟩
  obtain ⟨φ, hφ⟩ := hG.norms
  have hφ' : IsGTNorms (j (num (e 0))) (j (num (e 1))) (j κ) (j (proj T κ)) (j φ) :=
    (j.isGTNorms_iff hR (num_mem_omega _) (num_mem_omega _) hU).2 hφ
  have hUE : WLe (j (proj T κ)) E := by
    have hc : Rl V \ (Rl V \ E) = E := SetModel.ext fun x => by
      rw [mem_sdiff, mem_sdiff]
      exact ⟨fun ⟨h3, h4⟩ => by_contra fun h5 => h4 ⟨h3, h5⟩, fun h3 => ⟨hE x h3, fun h4 => h4.2 h3⟩⟩
    obtain ⟨f, hf, h3⟩ := exists_pre_of_isSuslin h.ad (X := Rl V \ E) (fun x hx => (mem_sdiff.1 hx).1)
      (by rwa [hc]) hUs hU'
    exact ⟨f, hf, .inr h3⟩
  have hκβ : j κ ⊆ β := hβ' _ _ _ hU' (hφ'.isNm hκ)
    ((hφ'.wLe_leSt (j.mem_omega_iff.2 (num_mem_omega _))).trans hUE)
  -- the tree is a value of `g`
  have hTK : j T ∈ power (prod (FinSeq (omega : V)) (FinSeq l)) := mem_power.2 fun z hz => by
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 _ hz
    exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, FinSeq_mono (Subset.trans hκβ hβl) _
      (mem_FinSeq.2 ⟨n, hn, ht⟩)⟩
  obtain ⟨y, hy, hyT⟩ := hg' _ hTK
  have h3 : ∀ z, z ∈ Rl V → IsODR g z := fun z hz => .real hz
  obtain ⟨x, hx, h4⟩ := IsODR.exists_real (A := g) (c := ![j T, j r]) fun i => by
    fin_cases i
    · exact hyT ▸ IsODR.op₂ (F := fun _ x y => app x y) (by prove_up) (.of_isOD (.self g)) (h3 y hy)
    · exact h3 _ hrR
  exact ⟨x, hx, (((IsOD.ord hκ).opair (h4 0)).opair (h4 1)).trans h2⟩

/-- **Regularity of `Θ` for functions on the reals.** Under `AD⁺`, if some set of reals is not Suslin, then
every function from the reals to `Θ` is bounded. -/
theorem ADPlus.bounded_of_not_isSuslin (h : ADPlus V) (hE : E ⊆ Rl V) (hn : ¬ IsSuslin E) {θ f : V}
    (hθ : IsTheta θ) (hf : IsFunc f (Rl V) θ) : ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl V → app f x ∈ β := by
  obtain ⟨g, hg⟩ := h.exists_isODR hE hn
  obtain ⟨F, hF⟩ := hθ.exists_family (G := fun α x => pick (opair g x) fun G => IsNm (Rl V) G α)
    fun α hα h0 => by
    obtain ⟨G, hG⟩ := (isImR_iff_exists_isNm (hθ.1.mem hα)).1 (hθ.isImR hα h0)
    obtain ⟨x, hx, h1⟩ := hg _ (nmR_subset G)
    refine ⟨x, hx, (pick_spec (P := opair g x) (𝒜 := fun G => IsNm (Rl V) G α) ⟨G, h1.trans ?_, hG⟩).1⟩
    exact IsOD.of_UP (Φ := fun A (c : Fin 2 → A) G => IsNm (Rl A) G (c 1) ∧ nmR G = c 0) (by prove_up)
      (c := ![nmR G, α]) (fun i => by fin_cases i <;> [exact .self _; exact .ord (hθ.1.mem hα)])
      fun G' => ⟨fun h2 => (h2.1.unique_of_nmR hG h2.2).1, by rintro rfl; exact ⟨hG, rfl⟩⟩
  exact hθ.bounded hF hf

end Bound

end DerivedModel
