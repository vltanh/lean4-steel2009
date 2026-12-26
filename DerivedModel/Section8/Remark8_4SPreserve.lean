module

public import DerivedModel.Section8.Remark8_4SPrikry
public import SetModel.OrdinalDefinability.InL
public import SetModel.StationaryTower.HullPair

/-!
# Definable sets in an extension by the Prikry forcing

Let `U` be the extension of `V` by the Prikry forcing with an ultrafilter `U(s)` on `D` for each
finite sequence `s` of elements of `D`. Let `E` and `X` be sets of `V`, and let `P` be the triple of
the generic sequence, `E` and `X`.

* `HD.chk`: if `V = L(X)`, then the sets of `V` that are hereditarily ordinal definable from a set
  `Q` of `V` are hereditarily ordinal definable in `U` from each set that defines `X` and `Q`.
* `NPrikry.exists_isOD`: let `C(p)` be a countable set for each finite sequence `p`, and let `D`,
  `U`, `C` and `X` be ordinal definable from `E`. For all sufficiently long initial segments `p` of
  the generic sequence, each subset of `C(p)` that is ordinal definable in `U` from `P` belongs to
  `V` and is ordinal definable in `V` from `E` and `p`.

For the second statement let `K(p)` be the set of the subsets of `C(p)` that are ordinal definable
in `V` from `E` and `p`. The function `prvF` of `p` decides for all `η ∈ C(p)` whether `η` is in the
first subset of `C(p)`, in the order of the definitions from `P`, that is not in `K(p)`. The
function `prvD` is below the functions of all initial segments of its argument, so it is above the
function of a condition in the generic filter, and the condition `(p, prvG p)` is in the generic
filter for all long initial segments `p`. If there were a first subset outside `K(p)`, then it would
be the set of the `η` that this condition forces into it, which is an element of `K(p)`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 24 and 29 (a).
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Lemma 6.19.

In both sources the class `V` can be used in the definitions in the extension, so that the sets of
`V` that are definable in `V` are definable in the extension. Here the set `X` with `V = L(X)` is a
parameter, and `HD.chk` gives this inclusion. Steel and Trang fix one initial segment and find a
condition of the generic filter that decides the elements of a subset. Koellner and Woodin have one
function that serves for all initial segments, and the function `prvD` is of this kind.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Uniform definitions -/

section Uniform

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.npkP (hf : UT f) (hg : UT g) : UT fun A c => npkP (f A c) (g A c) := by
  unfold DerivedModel.npkP; prove_up

@[defnu] protected theorem UT.npkR (hf : UT f) (hg : UT g) : UT fun A c => npkR (f A c) (g A c) := by
  unfold DerivedModel.npkR; prove_up

@[defnu] protected theorem UT.npkE (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UT fun A c => npkE (f A c) (g A c) (h A c) (k A c) := by unfold DerivedModel.npkE; prove_up

theorem UT.npkS {m : ℕ} {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g)
    (φ : L.BoundedFormula Empty n) {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} (hv : ∀ i, UT (v i)) :
    UT fun A c => DerivedModel.npkS (f A c) (g A c) φ fun i => v i A c := by
  unfold DerivedModel.npkS
  refine UT.sep (UT.FinSeq hf) (UP.ex ?_)
  exact UP.forces φ (UT.npkP hf.comp_init.comp_init hg.comp_init.comp_init)
    (UT.npkR hf.comp_init.comp_init hg.comp_init.comp_init)
    (UT.opair (UT.var (Fin.last m)).comp_init (.var _)) fun i => (hv i).comp_init.comp_init

theorem UT.npkD {m : ℕ} {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g)
    (φ : L.BoundedFormula Empty n) {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} (hv : ∀ i, UT (v i)) :
    UT fun A c => DerivedModel.npkD (f A c) (g A c) φ fun i => v i A c :=
  UT.npkE hf hg (UT.npkS hf hg φ hv) (UT.npkS hf hg ∼φ hv)

end Uniform

/-! ### Definable sets of the ground model -/

section Up

variable {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V} {G : Generic ℙ} {P : G.Ext} {X Q x : V}

/-- If `V = L(X)`, then the embedding of `V` in an extension is an isomorphism with the class `L(X)`
of the extension. -/
theorem exists_equiv_inL_chk (G : Generic ℙ) (hL : ∀ x : V, InL X x) :
    ∃ F : V ≃[L] classSub (InL (G.chkEmb X)), ∀ x, (F x : G.Ext) = G.chkEmb x := by
  have hO : ∀ α : G.Ext, IsOrd α → ∃ β, G.chkEmb β = α := fun α hα => G.exists_eq_chk_of_isOrd hα
  let F : V → classSub (InL (G.chkEmb X)) := fun x => ⟨G.chkEmb x, (G.chkEmb.inL_iff hO).2 (hL x)⟩
  refine ⟨equivOfMem (Equiv.ofBijective F ⟨fun x y h => ?_, fun y => ?_⟩) fun x y => ?_, fun x => rfl⟩
  · exact G.chkEmb.inj (congrArg (fun z : classSub (InL (G.chkEmb X)) => (z : G.Ext)) h)
  · obtain ⟨x, hx⟩ := G.chkEmb.exists_of_inL hO y.property
    exact ⟨x, Subtype.ext hx.symm⟩
  · change F x ∈ F y ↔ x ∈ y
    rw [← SetModel.coe_mem_coe]; exact G.chkEmb.mem_iff

theorem _root_.SetModel.IsOD.chk (hL : ∀ x : V, InL X x) (hX : IsOD P (G.chkEmb X)) (hQ : IsOD P (G.chkEmb Q))
    (h : IsOD Q x) : IsOD P (G.chkEmb x) := by
  obtain ⟨α, β, n, hα, hβ, hn, rfl⟩ := h.exists_odc
  obtain ⟨F, hF⟩ := exists_equiv_inL_chk G hL
  have h1 : UT.{u} fun A (c : Fin 4 → A) => odc (c 0) (c 1) (c 2) (c 3) := by prove_up
  have h2 := UT.map_eq h1 F.toElementaryEmbedding ![Q, α, β, n]
  have h3 : relT (InL (G.chkEmb X)) (fun A (c : Fin 4 → A) => odc (c 0) (c 1) (c 2) (c 3))
      ![G.chkEmb Q, G.chkEmb α, G.chkEmb β, G.chkEmb n] = G.chkEmb (odc Q α β n) := by
    have h4 : (![G.chkEmb Q, G.chkEmb α, G.chkEmb β, G.chkEmb n] : Fin 4 → G.Ext) =
        fun i => (F ((![Q, α, β, n] : Fin 4 → V) i) : G.Ext) := funext fun i => by
      fin_cases i <;> exact (hF _).symm
    rw [h4, relT_coe]
    exact (congrArg (fun z : classSub (InL (G.chkEmb X)) => (z : G.Ext)) h2.symm).trans (hF _)
  rw [← h3]
  refine IsOD.of_UT (f := fun A (c : Fin 5 → A) => relT (InL (c 0))
    (fun A (c : Fin 4 → A) => odc (c 0) (c 1) (c 2) (c 3)) ![c 1, c 2, c 3, c 4]) (by prove_up)
      (c := ![G.chkEmb X, G.chkEmb Q, G.chkEmb α, G.chkEmb β, G.chkEmb n]) fun i => ?_
  fin_cases i
  exacts [hX, hQ, .ord (G.chkEmb.isOrd_iff.2 hα), .ord (G.chkEmb.isOrd_iff.2 hβ),
    .ord (G.chkEmb.isOrd_iff.2 (isOrd_of_mem_omega hn))]

/-- **Definable sets of the ground model.** Let `V = L(X)`. If `X` and `Q` are ordinal definable
from `P` in an extension, then the sets of `V` that are hereditarily ordinal definable from `Q` are
hereditarily ordinal definable from `P` in the extension. -/
theorem _root_.SetModel.HD.chk (hL : ∀ x : V, InL X x) (hX : IsOD P (G.chkEmb X)) (hQ : IsOD P (G.chkEmb Q))
    (h : HD Q x) : HD P (G.chkEmb x) := by
  intro u hu
  have h1 : IsTrans (G.chkEmb (tc (upair x x))) := G.chkEmb.isTrans_iff.2 (isTrans_tc _)
  have h2 : u ∈ G.chkEmb (tc (upair x x)) := tc_subset h1 (fun w hw => by
    rw [mem_upair, or_self] at hw
    exact hw ▸ G.chkEmb.mem_iff.2 (subset_tc _ _ (by simp))) u hu
  obtain ⟨u', hu', rfl⟩ := G.chkEmb.mem_map.1 h2
  exact IsOD.chk hL hX hQ (h u' hu')

end Up

/-! ### The first new subset -/

section New

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `a` is a subset of `C` that is ordinal definable from `P` and is not an element of `K`. -/
def NewO (P C K a : V) : Prop := IsOD P a ∧ a ⊆ C ∧ a ∉ K

@[defn] protected theorem DP.newO {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => NewO (f c) (g c) (h c) (k c) := by unfold DerivedModel.NewO; prove_def

@[defnu] protected theorem UP.newO {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) (hk : UT k) : UP fun A c => NewO (f A c) (g A c) (h A c) (k A c) := by
  unfold DerivedModel.NewO; prove_up

/-- The set `c 5` is an element of the first subset of `c 3`, in the order of the definitions from
the triple of the sequence of `c 0`, `c 1` and `c 2`, that is not an element of `c 4`. -/
def NewOM (A : ZModel.{u}) (c : Fin 6 → A) : Prop :=
  c 5 ∈ pick (opair (prkSeq (c 0)) (opair (c 1) (c 2)))
    (NewO (opair (prkSeq (c 0)) (opair (c 1) (c 2))) (c 3) (c 4))

theorem UP.newOM : UP NewOM.{u} := by unfold NewOM; prove_up

/-- A formula for `NewOM`. -/
noncomputable def newOφ : L.BoundedFormula Empty 6 := UP.newOM.{u}.choose

/-- The names for the arguments of the formula. -/
noncomputable def nmO (D U E X C K η : V) : Fin 6 → V := ![genN (npkP D U), chk E, chk X, chk C, chk K, chk η]

/-- The set of the subsets of `C(p)` that are ordinal definable from `E` and `p`. -/
noncomputable def odK (E C p : V) : V := sep (power (app C p)) (IsOD (opair E p))

/-- The function that decides the elements of the first new subset of `C(p)`. -/
noncomputable def prvF (D U E X C p : V) : V :=
  prkF D (app C p) fun η => npkD D U newOφ.{u} (nmO D U E X (app C p) (odK E C p) η)

/-- The function of the condition with the finite sequence `p`: the function `prvF` at the finite
sequences that extend `p`, and `D` at the other ones. -/
noncomputable def prvG (D U E X C p : V) : V :=
  lam (FinSeq D) fun s => sep D fun d => p ⊆ s → d ∈ app (prvF D U E X C p) s

/-- A function that is below the functions `prvF` for all initial segments of its argument. -/
noncomputable def prvD (D U E X C : V) : V :=
  lam (FinSeq D) fun s => sep D fun d => ∀ i, i ∈ succ (dom s) → d ∈ app (prvF D U E X C (rst s i)) s

/-- The set of the `η ∈ C(p)` that the condition `(p, prvG p)` forces into the first new subset. -/
noncomputable def prvS (D U E X C p : V) : V := sep (app C p) fun η =>
  Forces (npkP D U) (npkR D U) newOφ.{u} (opair p (prvG D U E X C p)) (nmO D U E X (app C p) (odK E C p) η)

end New

section NewUniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem UT.nmO (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇)
    (i : Fin 6) : UT fun A c =>
      DerivedModel.nmO (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) i := by
  unfold DerivedModel.nmO; prove_up

@[defnu] protected theorem UT.odK (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => odK (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.odK; prove_up

@[defnu] theorem UT.npkD_nmO (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆)
    (h₇ : UT f₇) : UT fun A c => DerivedModel.npkD (f₁ A c) (f₂ A c) newOφ.{u}
      (DerivedModel.nmO (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c)) :=
  UT.npkD h₁ h₂ newOφ.{u} (v := fun i A c =>
    DerivedModel.nmO (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) i)
      fun i => UT.nmO h₁ h₂ h₃ h₄ h₅ h₆ h₇ i

@[defnu] protected theorem UT.prvF (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => prvF (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.prvF; prove_up

@[defnu] protected theorem UT.prvG (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => prvG (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.prvG; prove_up

@[defnu] protected theorem UT.prvS (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => prvS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.prvS
  refine .sep (by prove_up) (UP.forces newOφ.{u} ?_ ?_ ?_ (v := fun i A c => DerivedModel.nmO (f₁ A (Fin.init c))
    (f₂ A (Fin.init c)) (f₃ A (Fin.init c)) (f₄ A (Fin.init c)) (app (f₅ A (Fin.init c)) (f₆ A (Fin.init c)))
      (odK (f₃ A (Fin.init c)) (f₅ A (Fin.init c)) (f₆ A (Fin.init c))) (c (Fin.last n)) i) fun i => ?_)
  · prove_up
  · prove_up
  · prove_up
  · exact UT.nmO (by prove_up) (by prove_up) (by prove_up) (by prove_up) (by prove_up) (by prove_up)
      (by prove_up) i

end NewUniform

/-! ### Preservation -/

section Preservation

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {D U E X C p s d η : V}

@[defn] protected theorem DT.prvF {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k)
    (hl : DT l) (hm : DT m) : DT fun c => prvF (f c) (g c) (h c) (k c) (l c) (m c) :=
  ((UT.prvF (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) : UT fun A (c : Fin 6 → A) =>
    prvF (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)).dt ⟨V⟩).subst (t := ![f, g, h, k, l, m]) fun i => by
      fin_cases i <;> assumption

theorem dt_nmO (D U E X C K : V) (j : Fin 6) : DT fun c : Fin 1 → V => nmO D U E X C K (c 0) j := by
  unfold nmO; prove_def

theorem app_prvG (hs : s ∈ FinSeq D) :
    d ∈ app (prvG D U E X C p) s ↔ d ∈ D ∧ (p ⊆ s → d ∈ app (prvF D U E X C p) s) := by
  rw [prvG, app_lam hs, mem_sep]

theorem app_prvD (hs : s ∈ FinSeq D) :
    d ∈ app (prvD D U E X C) s ↔ d ∈ D ∧ ∀ i, i ∈ succ (dom s) → d ∈ app (prvF D U E X C (rst s i)) s := by
  rw [prvD, app_lam hs, mem_sep]

theorem mem_prvS : η ∈ prvS D U E X C p ↔ η ∈ app C p ∧
    Forces (npkP D U) (npkR D U) newOφ.{u} (opair p (prvG D U E X C p))
      (nmO D U E X (app C p) (odK E C p) η) :=
  mem_sep (DP.forces newOφ.{u} (.const _) (.const _) (.const _)
    (v := fun i c => nmO D U E X (app C p) (odK E C p) (c 0) i) (dt_nmO D U E X _ _))

theorem mem_odK {a : V} : a ∈ odK E C p ↔ a ⊆ app C p ∧ IsOD (opair E p) a := by rw [odK, mem_sep, mem_power]

variable (hU : IsNodeUlt D U) (hc : CtblNode D U)

include hU hc

theorem isNodeFn_prvF (hC : app C p ≼ᶜ omega) : IsNodeFn D U (prvF D U E X C p) :=
  (npk_decide_prkF hU hc hC newOφ.{u} (v := fun j i => nmO D U E X (app C p) (odK E C p) i j)
    (dt_nmO D U E X _ _)).1

theorem isNodeFn_prvG (hC : app C p ≼ᶜ omega) : IsNodeFn D U (prvG D U E X C p) :=
  isNodeFn_lam hU fun s hs => (hU s hs).up _ _ ((isNodeFn_prvF hU hc hC).2 s hs)
    (fun d hd => (mem_sep).2 ⟨(hU s hs).sub _ ((isNodeFn_prvF hU hc hC).2 s hs) d hd, fun _ => hd⟩)
      fun d hd => ((mem_sep).1 hd).1

theorem isNodeFn_prvD (hC : ∀ p, p ∈ FinSeq D → app C p ≼ᶜ omega) : IsNodeFn D U (prvD D U E X C) := by
  refine isNodeFn_lam hU fun s hs => (hc s hs).inter (hU s hs) (F := fun i => app (prvF D U E X C (rst s i)) s)
    ((leC_of_subset (mem_omega_subset (succ_mem_omega (mem_FinSeq_dom hs).1))).trans (.refl _)) fun i hi => ?_
  have hd := (mem_FinSeq_dom hs).1
  have hi' : i ⊆ dom s := by
    rcases mem_succ.1 hi with h | rfl
    · exact (isOrd_of_mem_omega hd).1 i h
    · exact Subset.refl _
  have h1 := (rst_mem_FinSeq_of_subset hs (isOrd_omega.trans hi (succ_mem_omega hd)) hi').1
  exact (isNodeFn_prvF hU hc (hC _ h1)).2 s hs

/-- The conditions `(p, prvG p)` for the long initial segments `p` of the generic sequence are in
the generic filter. -/
theorem NPrikry.exists_mem_prvG (G : Generic (npk hU)) (hC : ∀ p, p ∈ FinSeq D → app C p ≼ᶜ omega) :
    ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ∈ k → ∀ p, rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb p →
      p ∈ FinSeq D ∧ dom p = k ∧ opair p (prvG D U E X C p) ∈ G := by
  obtain ⟨p₀, Ψ, hG, h1⟩ := NPrikry.exists_mem_le G (isNodeFn_prvD (E := E) (X := X) hU hc hC)
  have hp₀ := (NPrikry.mem_FinSeq_of_mem hG).1
  refine ⟨dom p₀, (mem_FinSeq_dom hp₀).1, fun k hk hpk p hp => ?_⟩
  obtain ⟨q, Χ, hq, -, hkq, h2⟩ := NPrikry.exists_segment hG hk
  obtain rfl : p = rst q k := G.chkEmb.inj (hp.symm.trans h2)
  obtain ⟨hpF, hpd⟩ := rst_mem_FinSeq_of_subset (NPrikry.mem_FinSeq_of_mem hq).1 hk hkq
  refine ⟨hpF, hpd, NPrikry.mem_of_segment hG hk ((isOrd_of_mem_omega hk).1 _ hpk) hp
    (isNodeFn_prvG hU hc (hC _ hpF)) fun s hs => ?_⟩
  by_cases hps : rst q k ⊆ s
  · refine .inl fun d hd => (app_prvG hs).2 ⟨?_, fun _ => ?_⟩
    · exact ((app_prvD hs).1 (h1 s hs d hd)).1
    · have h3 := ((app_prvD hs).1 (h1 s hs d hd)).2 (dom (rst q k)) ?_
      · rwa [rst_dom_of_subset hpF hs hps] at h3
      · have hds := isOrd_of_mem_omega (mem_FinSeq_dom hs).1
        exact ((isOrd_of_mem_omega (mem_FinSeq_dom hpF).1).mem_succ_iff hds).2 (dom_subset hps)
  · exact .inr (SetModel.ext fun d => (app_prvG hs).trans ⟨fun h => h.1, fun h => ⟨h, fun h' => (hps h').elim⟩⟩)

/-- **Preservation for a condition.** If the condition `(p, prvG p)` is in the generic filter, then
each subset of `C(p)` that is ordinal definable in the extension from the generic sequence, `E` and
`X` belongs to `V` and is ordinal definable in `V` from `E` and `p`. -/
theorem NPrikry.mem_odK {G : Generic (npk hU)} (hC : app C p ≼ᶜ omega) (hDE : IsOD E D) (hUE : IsOD E U)
    (hXE : IsOD E X) (hCE : IsOD E C) (hG : opair p (prvG D U E X C p) ∈ G) {a : G.Ext}
    (ha : IsOD (opair (prkSeq G.gen) (opair (G.chkEmb E) (G.chkEmb X))) a) (haC : a ⊆ G.chkEmb (app C p)) :
    a ∈ G.chkEmb (odK E C p) := by
  by_contra hk
  obtain ⟨hp, hΦ⟩ := NPrikry.mem_FinSeq_of_mem hG
  obtain ⟨P, hP⟩ : ∃ P, P = opair (prkSeq G.gen) (opair (G.chkEmb E) (G.chkEmb X)) := ⟨_, rfl⟩
  rw [← hP] at ha
  -- the first new set
  obtain ⟨-, h3, h4⟩ := (pick_spec (P := P) (𝒜 := NewO P (G.chkEmb (app C p)) (G.chkEmb (odK E C p)))
    ⟨a, ha, ha, haC, hk⟩).1
  -- its elements are decided by the condition
  have h5 : ∀ η, G.chkEmb η ∈ pick P (NewO P (G.chkEmb (app C p)) (G.chkEmb (odK E C p))) ↔
      (newOφ.{u}).Realize Empty.elim fun i => G.val (nmO D U E X (app C p) (odK E C p) η i) := fun η => by
    refine Iff.trans ?_ (UP.newOM.{u}.choose_spec ⟨G.Ext⟩ fun i => G.val (nmO D U E X (app C p) (odK E C p) η i))
    rw [hP]; exact Iff.rfl
  have h6 : ∀ η, η ∈ app C p → (G.chkEmb η ∈ pick P (NewO P (G.chkEmb (app C p)) (G.chkEmb (odK E C p))) ↔
      Forces (npkP D U) (npkR D U) newOφ.{u} (opair p (prvG D U E X C p))
        (nmO D U E X (app C p) (odK E C p) η)) := fun η hη => by
    rw [h5, G.realize_iff]
    refine ⟨fun ⟨q, hq, h6⟩ => ?_, fun h6 => ⟨_, hG, h6⟩⟩
    have h7 := (npk_decide_prkF hU hc hC newOφ.{u} (v := fun j i => nmO D U E X (app C p) (odK E C p) i j)
      (dt_nmO D U E X _ _)).2 p _ hp hΦ (fun s hs hps d hd => ((app_prvG hs).1 hd).2 hps) η hη
    refine h7.resolve_right fun h8 => ?_
    obtain ⟨r, -, h9, h10⟩ := G.dir hG hq
    exact (forces_not.1 h8).2 r h9 (h6.mono (npk hU).isPoset h10)
  have h7 : pick P (NewO P (G.chkEmb (app C p)) (G.chkEmb (odK E C p))) = G.chkEmb (prvS D U E X C p) :=
    SetModel.ext fun x => by
      rw [G.chkEmb.mem_map]
      constructor
      · intro hx
        obtain ⟨η, hη, rfl⟩ := G.chkEmb.mem_map.1 (h3 x hx)
        exact ⟨η, mem_prvS.2 ⟨hη, (h6 η hη).1 hx⟩, rfl⟩
      · rintro ⟨η, hη, rfl⟩
        obtain ⟨hη, h8⟩ := mem_prvS.1 hη
        exact (h6 η hη).2 h8
  rw [h7] at h4
  refine h4 (G.chkEmb.mem_iff.2 (DerivedModel.mem_odK.2 ⟨fun η hη => (mem_prvS.1 hη).1, ?_⟩))
  refine IsOD.of_UT (f := fun A (c : Fin 6 → A) => prvS (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)) (by prove_up)
    (c := ![D, U, E, X, C, p]) fun i => ?_
  fin_cases i
  exacts [.of_opair_left hDE, .of_opair_left hUE, .of_opair_left (.self E), .of_opair_left hXE, .of_opair_left hCE,
    .of_opair_right (.self p)]

/-- **Preservation.** Let `C(p)` be a countable set for each finite sequence `p`, and let `D`, `U`,
`X` and `C` be ordinal definable from `E`. For all sufficiently long initial segments `p` of the
generic sequence, each subset of `C(p)` that is ordinal definable in the extension from the generic
sequence, `E` and `X` belongs to `V` and is ordinal definable in `V` from `E` and `p`. -/
theorem NPrikry.exists_isOD (G : Generic (npk hU)) (hC : ∀ p, p ∈ FinSeq D → app C p ≼ᶜ omega) (hDE : IsOD E D)
    (hUE : IsOD E U) (hXE : IsOD E X) (hCE : IsOD E C) :
    ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ∈ k → ∀ p, rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb p →
      ∀ a : G.Ext, IsOD (opair (prkSeq G.gen) (opair (G.chkEmb E) (G.chkEmb X))) a → a ⊆ G.chkEmb (app C p) →
        ∃ a', a' ⊆ app C p ∧ IsOD (opair E p) a' ∧ G.chkEmb a' = a := by
  obtain ⟨m, hm, h1⟩ := NPrikry.exists_mem_prvG (E := E) (X := X) hU hc G hC
  refine ⟨m, hm, fun k hk hmk p hp a ha haC => ?_⟩
  obtain ⟨hpF, -, h2⟩ := h1 k hk hmk p hp
  obtain ⟨a', h3, rfl⟩ := G.chkEmb.mem_map.1 (NPrikry.mem_odK hU hc (hC p hpF) hDE hUE hXE hCE h2 ha haC)
  obtain ⟨h4, h5⟩ := DerivedModel.mem_odK.1 h3
  exact ⟨a', h4, h5, rfl⟩

end Preservation

end DerivedModel
