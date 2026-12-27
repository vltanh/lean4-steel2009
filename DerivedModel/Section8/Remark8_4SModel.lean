module

public import DerivedModel.Section8.Remark8_4SSmall
public import DerivedModel.Section8.Remark8_4SCompl
public import DerivedModel.Section8.Remark8_4SExtension
public import DerivedModel.Section8.Remark8_4STrees
public import DerivedModel.Section9.Theorem9_1

/-!
# A model with Woodin cardinals that captures all sets of reals

Let `V` be a countable model of `AD⁺` and `V = L(P(ℝ))` in which all sets of reals are Suslin, and
let some function from the reals to `Θ` be unbounded. Let `G` be generic for the Prikry forcing with
the ultrafilters `entU θ E`, and let `P` be the triple of the generic sequence, `E` and `P(ℝ)` of
`V`. The model `N = HM P` of the sets of the extension that are hereditarily ordinal definable from
`P` has the property `HomLevels`, for the ordinal `l = ω₁` of `V`.

* `IsEnt.isLimWoodin`: the supremum of the ordinals `Θ_{x(n)}` for an entry `(v, x)` is a limit of
  Woodin cardinals of `N`. So `l` is a limit of limits of Woodin cardinals (`isLimLimWoodin_parP`).
* `ctblLevels_parP`: the levels of `N` below `l` are countable sets of `V`.
* `SmEq.exists_img`: a set of `V` that is defined from a real of the model of `x(0)`, the countable
  set `v`, and ordinals belongs to an extension of `N` by a small generic filter that belongs to
  `V`.
* `exists_real_isOD`: a sequence in a countable set of ordinals is ordinal definable from the set
  and a real.
* `homLevels_parP`: the model has the property `HomLevels`.
* `ADPlus.exists_homModel`: a `HomModel` for `V`. A set of reals and its complement are given by
  trees that are ordinal definable from an `ω`-sequence of ordinals below `Θ`. The range of the
  sequence is a subset of `v` for some entry, and a real of the model of `x(0)` defines the sequence
  from `v`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, the forcing notions before Lemma 21
  and after Lemma 27, the models `N` before Lemma 25 and after Lemma 29, and Lemmas 24, 25 and 29.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Theorem 5.43, Lemma 6.19 and
  Theorem 6.20.

Steel and Trang have one forcing notion for the case that the cofinality of `Θ` is `ω`, and one for
uncountable cofinality. The terms of the generic sequence are countable sets `σ` of sets of
ordinals, and they are measured by supercompactness measures. For cofinality `ω` the `n`-th term
consists of subsets of `κ_n`, where the cardinals `κ_n` are cofinal in `Θ`. For uncountable
cofinality it consists of bounded subsets of an ordinal `Θ_α`, which is chosen by a measure on the
ordinals of cofinality `ω`. The Woodin cardinals come from the ordinal `Θ` of the model
`HOD_{σ ∪ {σ}}`, which satisfies `AD⁺` and not `AD_ℝ` in the first case, and `AD_ℝ` in the second
one. Here one forcing notion serves for both cases. A term `(v, x)` is a countable set `v` of
ordinals and an `ω`-sequence `x` of degrees, and the Woodin cardinals are those that Theorem 5.43 of
Koellner and Woodin gives for the degrees `x(n)`. Steel and Trang define `N` with a predicate for
`V`. Here `P(ℝ)` of `V` is a parameter, which is enough because `V = L(P(ℝ))` (`HD.chk`). That `N`
is a class `L(X)` is proved in `Remark8_4SClass.lean`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {θ E s v x l : V}

/-! ### Ordinals of the model -/

section Ord

variable {ℙ : ForcingNotion V} {G : Generic ℙ}

/-- An ordinal of `V` as an element of the model. -/
noncomputable def ordP {ℙ : ForcingNotion V} {G : Generic ℙ} (P : G.Ext) (α : V) (hα : IsOrd α) : HM P :=
  ⟨G.chkEmb α, .ord (G.chkEmb.isOrd_iff.2 hα)⟩

theorem ordP_mem_iff {P : G.Ext} {α β : V} (hα : IsOrd α) (hβ : IsOrd β) :
    ordP P α hα ∈ ordP P β hβ ↔ α ∈ β :=
  SetModel.coe_mem_coe.symm.trans G.chkEmb.mem_iff

theorem exists_mem_ordP {P : G.Ext} {β : V} (hβ : IsOrd β) {α : HM P} (hα : α ∈ ordP P β hβ) :
    ∃ α', ∃ h : α' ∈ β, α = ordP P α' (hβ.mem h) := by
  obtain ⟨α', h1, h2⟩ := G.chkEmb.mem_map.1 (SetModel.coe_mem_coe.2 hα : (α : G.Ext) ∈ G.chkEmb β)
  exact ⟨α', h1, Subtype.ext h2⟩

theorem isLim_ordP {P : G.Ext} {β : V} (hβ : IsLim β) : IsLim (ordP P β hβ.1) :=
  (HM.emb P).isLim_iff.1 (G.chkEmb.isLim_iff.2 hβ)

end Ord

/-! ### Woodin cardinals -/

section Woodin

variable {ℙ : ForcingNotion V} {G : Generic ℙ}

theorem IsEnt.isFunc (hs : IsEnt G θ E s v x) : IsFunc x omega (𝔻 (entY E s v)) := hs.gd.1

theorem IsEnt.rst_succ (hs : IsEnt G θ E s v x) {n : V} (hn : n ∈ (omega : V)) :
    rst x (succ n) = snoc (rst x n) (app x n) := (hs.isFunc.snoc_rst hn).symm

theorem IsEnt.lstE_eq (hs : IsEnt G θ E s v x) {n : V} (hn : n ∈ (omega : V)) :
    lstE (rst x (succ n)) = app x n := by
  rw [hs.rst_succ hn, lstE_snoc (hs.isFunc.rst_mem_FinSeq hn) (hs.isFunc.app_mem hn)]

theorem IsEnt.etP_mem (hs : IsEnt G θ E s v x) {n : V} (hn : n ∈ (omega : V)) :
    etP (entY E s v) (rst x (succ n)) ∈ ThD (entY E s v) (app x (succ n)) := by
  refine (hs.gd.2.2 _ (succ_mem_omega hn)).2 fun h => ?_
  have h1 := (hs.isFunc.rst (mem_omega_subset (succ_mem_omega hn))).dom_eq
  rw [h, dom_empty] at h1
  exact notMem_empty n (h1 ▸ mem_succ.2 (.inr rfl))

variable (h : AD V) (hl : IsOmega1 l) (hs : IsEnt G θ E s v x)

include h hl hs

theorem IsEnt.thD_mem_succ {n : V} (hn : n ∈ (omega : V)) :
    ThD (entY E s v) (app x n) ∈ ThD (entY E s v) (app x (succ n)) := by
  have h1 := (h.etP_spec hl (entY E s v) (rst x (succ n))).1.2.2.1
  rw [dlP, hs.lstE_eq hn] at h1
  exact (hl.1.mem (h.ThD_mem_omega1 hl _ _)).trans h1 (hs.etP_mem hn)

/-- The supremum of the ordinals `Θ_{x(n)}`. -/
noncomputable def spT (E s v x : V) : V := bigU omega fun n => ThD (entY E s v) (app x n)

omit [IsZF V] h hl hs in
theorem mem_spT [IsZF V] {z : V} : z ∈ spT E s v x ↔ ∃ n, n ∈ (omega : V) ∧ z ∈ ThD (entY E s v) (app x n) :=
  mem_bigU

theorem IsEnt.spT_spec : IsLim (spT E s v x) ∧ spT E s v x ∈ l := by
  have hO : ∀ n, IsOrd (ThD (entY E s v) (app x n)) := fun n => hl.1.mem (h.ThD_mem_omega1 hl _ _)
  have h1 : IsOrd (spT E s v x) := isOrd_sUnion fun β hβ => by
    obtain ⟨n, -, rfl⟩ := (mem_repl).1 hβ
    exact hO n
  obtain ⟨β, hβ, h2⟩ := (h.isReg_omega1 hl).2 omega ((hl.2 _).2 ⟨isOrd_omega, .refl _⟩)
    (lam omega fun n => ThD (entY E s v) (app x n))
      ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact h.ThD_mem_omega1 hl _ _)
  refine ⟨⟨h1, ⟨_, mem_spT.2 ⟨_, succ_mem_omega empty_mem_omega, hs.thD_mem_succ h hl empty_mem_omega⟩⟩,
    fun γ hγ => ?_⟩, h1.mem_of_subset_of_mem hl.1 (fun z hz => ?_) hβ⟩
  · obtain ⟨n, hn, h3⟩ := mem_spT.1 hγ
    refine mem_spT.2 ⟨_, succ_mem_omega hn, ((hO n).mem h3).succ.mem_of_subset_of_mem (hO _) (fun z hz => ?_)
      (hs.thD_mem_succ h hl hn)⟩
    rcases mem_succ.1 hz with hz | rfl
    exacts [(hO n).trans hz h3, h3]
  · obtain ⟨n, hn, h3⟩ := mem_spT.1 hz
    have h4 := h2 n hn
    rw [app_lam hn] at h4
    exact (hl.1.mem hβ).trans h3 h4

/-- **Limits of Woodin cardinals.** The supremum of the ordinals `Θ_{x(n)}` is a limit of Woodin
cardinals of the model. -/
theorem IsEnt.isLimWoodin (hA : ∀ d, d ∈ (omega : V) → SmEq G (parP G E) (entY E s v) (rst x d)) :
    IsLimWoodin (ordP (parP G E) (spT E s v x) (hs.spT_spec h hl).1.1) := by
  refine ⟨isLim_ordP (hs.spT_spec h hl).1, fun α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := exists_mem_ordP _ hα'
  obtain ⟨n, hn, h1⟩ := mem_spT.1 hα
  have hO := hl.1.mem (h.ThD_mem_omega1 hl (entY E s v) (app x n))
  refine ⟨ordP (parP G E) _ hO, (ordP_mem_iff _ _).2 (mem_spT.2 ⟨_, succ_mem_omega hn, hs.thD_mem_succ h hl hn⟩),
    (ordP_mem_iff _ _).2 h1, ?_⟩
  have h2 := (hA _ (succ_mem_omega hn)).isWoodinB h hl (by
    rw [dlP, hs.lstE_eq hn, hs.rst_succ hn]; exact (hs.gd.2.2 n hn).1)
  have h3 : (⟨G.chkEmb (dlP (entY E s v) (rst x (succ n))), .ord (G.chkEmb.isOrd_iff.2 (hl.1.mem
      (h.dlP_mem hl (entY E s v) (rst x (succ n)))))⟩ : HM (parP G E)) = ordP (parP G E) _ hO :=
    Subtype.ext (congrArg G.chkEmb (by rw [dlP, hs.lstE_eq hn]))
  exact (h3 ▸ h2).isWoodin

end Woodin

/-! ### Countable levels and small extensions -/

section Levels

variable {ℙ : ForcingNotion V} {G : Generic ℙ} {P : G.Ext} {Y p : V}

theorem rp_leC (h : AD V) (hl : IsOmega1 l) (Y p : V) : RP Y p ≼ᶜ omega := by
  obtain ⟨-, β, hβ, -, h1, h2, -⟩ := h.isBP hl Y p
  exact (leC_of_surj_ord hβ (F := app (bP Y p)) fun b hb => h2.2 b hb).trans h1

/-- The levels of the model below `ω₁` of `V` are countable sets of `V`. -/
theorem ctblLevels_parP (h : AD V) (hl : IsOmega1 l)
    (hA : ∀ ξ, ξ ∈ l → ∃ Y p, SmEq G P Y p ∧ ξ ∈ etP Y p) :
    CtblLevels (HM.emb P) G.chkEmb (ordP P l hl.1) := by
  have hlim := (h.isReg_omega1 hl).1
  have he' : ∀ z, HM.emb P z = (z : G.Ext) := fun _ => rfl
  have hl' : HM.emb P (ordP P l hl.1) = G.chkEmb l := rfl
  refine ⟨isLim_ordP hlim, ?_, fun ξ hξ => ?_⟩
  · rw [← (HM.emb P).mem_iff, hl', EndEmb.map_omega, ← G.chkEmb.map_omega, G.chkEmb.mem_iff]
    exact (hl.2 _).2 ⟨isOrd_omega, .refl _⟩
  obtain ⟨ξ₀, hξ₀, rfl⟩ := exists_mem_ordP _ hξ
  obtain ⟨Y, p, hA, h1⟩ := hA ξ₀ hξ₀
  have hη := (h.etP_spec hl Y p).1.1.1
  have hO := hl.1.mem hξ₀
  have hs : ∀ w, w ∈ sep (RP Y p) (fun w => rk w ∈ ξ₀) ↔ w ∈ RP Y p ∧ rk w ∈ ξ₀ := fun w => mem_sep
  refine ⟨sep (RP Y p) fun w => rk w ∈ ξ₀, (leC_of_subset fun w hw => ((hs w).1 hw).1).trans
    (rp_leC h hl Y p), G.chkEmb.eq_of fun u => ?_⟩
  have h4 : ∀ w : HM P, w ∈ Vs (ordP P ξ₀ hO) ↔ rk (w : G.Ext) ∈ G.chkEmb ξ₀ := fun w => by
    rw [mem_Vs (isLim_ordP hlim |>.1.mem hξ), ← (HM.emb P).mem_iff, (HM.emb P).map_rk]; exact Iff.rfl
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := (HM.emb P).mem_map.1 hu
    have h5 := (h4 w).1 hw
    have h6 : (w : G.Ext) ∈ G.chkEmb (RP Y p) := (hA.mem_RP_iff h hl).2
      ⟨w.property, (G.chkEmb.isOrd_iff.2 hη).trans h5 (G.chkEmb.mem_iff.2 h1)⟩
    obtain ⟨v, hv, h7⟩ := G.chkEmb.mem_map.1 h6
    exact ⟨v, (hs v).2 ⟨hv, by rwa [h7, ← G.chkEmb.map_rk, G.chkEmb.mem_iff] at h5⟩, h7⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv, h5⟩ := (hs v).1 hv
    have h6 := ((hA.mem_RP_iff h hl).1 (G.chkEmb.mem_iff.2 hv)).1
    refine ((HM.emb P).mem_iff (x := ⟨_, h6⟩)).2 ((h4 _).2 ?_)
    change rk (G.chkEmb v) ∈ _
    rw [← G.chkEmb.map_rk, G.chkEmb.mem_iff]
    exact h5

/-- A filter in `V` that is generic over the model for a partial order of the model on an ordinal
below `ω₁`. -/
theorem exists_generic_img (hl : IsOmega1 l) (hlim : IsLim l) {ν ro g : V} (hν : ν ∈ l) (hP : IsPoset ν ro)
    (hro : HD P (G.chkEmb ro))
    (hg : GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (HD P)) (G.chkEmb g)) :
    ∃ ℚ : ForcingNotion (HM P), ℚ.P ∈ Vs (ordP P l hl.1) ∧ ∃ k : Generic ℚ, IsImg (HM.emb P) k (G.chkEmb g) := by
  have h0 : HD P (G.chkEmb ν) := .ord (G.chkEmb.isOrd_iff.2 (hl.1.mem hν))
  have h5 : ∀ {a : G.Ext} (ha : HD P a), HM.emb P ⟨a, ha⟩ = a := fun _ => rfl
  have h7 : HM.emb P (ordP P l hl.1) = G.chkEmb l := rfl
  generalize HM.emb P = e at h5 h7 ⊢
  have hP' : IsPoset (⟨_, h0⟩ : HM P) ⟨_, hro⟩ :=
    e.isPoset_iff.1 (by rw [h5, h5]; exact G.chkEmb.isPoset_iff.2 hP)
  let ℚ : ForcingNotion (HM P) := ⟨⟨_, h0⟩, ⟨_, hro⟩, hP'⟩
  have h6 : e (power ℚ.P) = sep (power (G.chkEmb ν)) (HD P) := e.eq_of fun u => by
    rw [mem_sep, mem_power, ← h5 h0]
    constructor
    · rintro ⟨h6, h7⟩
      exact ⟨⟨u, h7⟩, mem_power.2 (e.subset_iff.1 (by rw [h5 h7]; exact h6)), (h5 h7).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.subset_iff.2 (mem_power.1 hw), by rw [h5 w.property]; exact w.property⟩
  obtain ⟨k, hk⟩ := e.genIn_iff.1 (show GenIn (e ℚ.P) (e ℚ.R) (e (power ℚ.P)) (G.chkEmb g) by
      rw [h6, show e ℚ.P = _ from h5 h0, show e ℚ.R = _ from h5 hro]; exact hg)
  refine ⟨ℚ, ord_mem_Vs (e.isLim_iff.1 (by rw [h7]; exact G.chkEmb.isLim_iff.2 hlim)) (e.mem_iff.1 ?_), k, hk⟩
  rw [h7, show e ℚ.P = _ from h5 h0]; exact G.chkEmb.mem_iff.2 hν

/-- **Small extensions that contain a given set.** A set `S ⊆ W` of `V` that is ordinal definable
from a real of the model of the last degree of `p` and a set that is definable from `Y` and `p`
belongs to an extension of the model by a filter in `V` that is generic for a forcing notion in
`V_l`. -/
theorem SmEq.exists_img (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) {z u S W : V}
    (hz : z ∈ Rd Y (lstE p)) (hu : IsOD (opair Y p) u) (hW : HD (opair Y p) W) (hSW : S ⊆ W)
    (hS : IsOD (opair z u) S) :
    ∃ ℚ : ForcingNotion (HM P), ℚ.P ∈ Vs (ordP P l hl.1) ∧ ∃ (k : Generic ℚ) (s : V)
      (hk : IsImg (HM.emb P) k (G.chkEmb s)) (S₁ : k.Ext), hk.emb S₁ = G.chkEmb S := by
  obtain ⟨ν, ro, g, I, hν, hP, h1, h2, -, h3, h4⟩ := hA.exists_capture h hl hz hu hW hS
  obtain ⟨ℚ, hQ, k, hk⟩ := exists_generic_img hl (h.isReg_omega1 hl).1 hν hP h1 h3
  have hW' := hA.up W hW
  obtain ⟨W₁, h6⟩ : ∃ W₁, hk.emb W₁ = G.chkEmb W := ⟨k.chkEmb ⟨_, hW'⟩, hk.emb_chk _⟩
  obtain ⟨I₁, h7⟩ : ∃ I₁, hk.emb I₁ = G.chkEmb I := ⟨k.chkEmb ⟨_, h2⟩, hk.emb_chk _⟩
  refine ⟨ℚ, hQ, k, g, hk, sep W₁ fun t => app I₁ t ∈ k.gen, ?_⟩
  have h5 : S = sep W fun t => app I t ∈ g := SetModel.ext fun t => by
    rw [mem_sep]
    exact ⟨fun ht => ⟨hSW t ht, (h4 t (hSW t ht)).1 ht⟩, fun ht => (h4 t ht.1).2 ht.2⟩
  have h8 : ∀ t, app (G.chkEmb I) (hk.emb t) ∈ G.chkEmb g ↔ app I₁ t ∈ k.gen := fun t => by
    have h9 := hk.emb.mem_iff (x := app I₁ t) (y := k.gen)
    rwa [hk.emb.map_app, h7, hk.emb_gen] at h9
  rw [hk.emb.map_sep (P' := fun t => app (G.chkEmb I) t ∈ G.chkEmb g) (fun t _ => h8 t), h6, h5,
    G.chkEmb.map_sep (P' := fun t => app (G.chkEmb I) t ∈ G.chkEmb g) (fun t _ => by
      rw [← G.chkEmb.map_app, G.chkEmb.mem_iff])]

end Levels

/-! ### Sequences in a countable set of ordinals -/

/-- The function `g` from `ω` onto the set `v` of ordinals has the order given by the real `z`. -/
def EnO (z v g : V) : Prop := IsFunc g omega v ∧ (∀ u, u ∈ v → ∃ k, k ∈ (omega : V) ∧ app g k = u) ∧
  ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (app g i ∈ app g j ↔ app z (pr i j) = ∅)

@[defn] protected theorem DP.enO {n : ℕ} {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) :
    DP fun c => EnO (f c) (g c) (k c) := by unfold DerivedModel.EnO; prove_def

@[defnu] protected theorem UP.enO {n : ℕ} {f g k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hk : UT k) : UP fun A c => EnO (f A c) (g A c) (k A c) := by unfold DerivedModel.EnO; prove_up

/-- The set and the order determine the function. -/
theorem EnO.unique {z g g' : V} (hv : ∀ u, u ∈ v → IsOrd u) (h : EnO z v g) (h' : EnO z v g') {n : V}
    (hn : n ∈ (omega : V)) : app g n = app g' n := by
  by_contra hne
  obtain ⟨γ, -, ⟨n, hn, rfl, hne⟩, hmin⟩ := (hv _ (h.1.app_mem hn)).exists_least
    (P := fun γ => ∃ n, n ∈ (omega : V) ∧ app g n = γ ∧ app g n ≠ app g' n) ⟨n, hn, rfl, hne⟩ (by prove_def)
  have h1 : ∀ m, m ∈ (omega : V) → app g m ∈ app g n → app g m = app g' m := fun m hm h2 =>
    by_contra fun h3 => hmin _ h2 ⟨m, hm, rfl, h3⟩
  rcases (hv _ (h.1.app_mem hn)).trichotomy (hv _ (h'.1.app_mem hn)) with h2 | h2 | h2
  · obtain ⟨m, hm, h3⟩ := h'.2.1 _ (h.1.app_mem hn)
    have h4 : app g m ∈ app g n := (h.2.2 m hm n hn).2 ((h'.2.2 m hm n hn).1 (h3 ▸ h2))
    exact mem_irrefl _ ((h1 m hm h4).trans h3 ▸ h4)
  · exact hne h2
  · obtain ⟨m, hm, h3⟩ := h.2.1 _ (h'.1.app_mem hn)
    have h4 := h1 m hm (h3 ▸ h2)
    exact mem_irrefl (app g' n) (by
      have h5 := (h'.2.2 m hm n hn).2 ((h.2.2 m hm n hn).1 (h3 ▸ h2))
      rwa [← h4, h3] at h5)

/-- **Sequences in a countable set of ordinals.** An `ω`-sequence in a countable set `v` of ordinals
is ordinal definable from `v` and a real. The real codes the order of an enumeration of `v` in the
order type `ω` and the places of the terms of the sequence in the enumeration. -/
theorem exists_real_isOD {a : V} (hv : ∀ u, u ∈ v → IsOrd u) (hc : v ≼ᶜ omega) (ha : IsFunc a omega v) :
    ∃ z, z ∈ Rl V ∧ IsOD (opair z v) a := by
  obtain ⟨g, hg, h1, h2⟩ := exists_enum_omega (app a ∅) hc
  have hg' : IsFunc g omega v := hg.isFunc fun k hk => (h1 k hk).elim id fun h => h ▸ ha.app_mem empty_mem_omega
  obtain ⟨z, hz, h3⟩ := exists_nodeRel fun i j => app g i ∈ app g j
  have h4 : EnO z v g := ⟨hg', h2, fun i hi j hj => (h3 i j hi hj).symm⟩
  let r : V := lam omega fun n => lst fun m => m ∈ (omega : V) ∧ app g m = app a n
  have h5 : ∀ n, n ∈ (omega : V) → app r n ∈ (omega : V) ∧ app g (app r n) = app a n := fun n hn => by
    obtain ⟨m, hm, h6⟩ := h2 _ (ha.app_mem hn)
    rw [app_lam hn]
    exact (lst_spec (P := fun m => m ∈ (omega : V) ∧ app g m = app a n) (isOrd_of_mem_omega hm) ⟨hm, h6⟩).2.1
  have hr : r ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun n hn => (h5 n hn).1)
  refine ⟨jn z r, jn_mem hz hr, ?_⟩
  have h6 : a = sep (prod omega v) fun p => ∃ g, EnO z v g ∧ app g (app r (pfst p)) = psnd p :=
    SetModel.ext fun p => by
      rw [mem_sep]
      constructor
      · intro hp
        obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 (ha.1 _ hp)
        refine ⟨ha.1 _ hp, g, h4, ?_⟩
        rw [pfst_opair, psnd_opair, (h5 n hn).2]; exact ((ha.opair_mem_iff hn).1 hp).symm
      · rintro ⟨hp, g', h7, h8⟩
        obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 hp
        rw [pfst_opair, psnd_opair] at h8
        refine (ha.opair_mem_iff hn).2 ?_
        rw [← (h5 n hn).2, h4.unique hv h7 (h5 n hn).1, h8]
  have hz' : IsOD (opair (jn z r) v) z := by
    have := IsOD.op₁ (P := opair (jn z r) v) (F := fun _ x => evn x) (by prove_up)
      (.of_opair_left (.self (jn z r)))
    rwa [evn_jn hz hr] at this
  have hr' : IsOD (opair (jn z r) v) r := by
    have := IsOD.op₁ (P := opair (jn z r) v) (F := fun _ x => odd x) (by prove_up)
      (.of_opair_left (.self (jn z r)))
    rwa [odd_jn hz hr] at this
  rw [h6]
  exact IsOD.op₃ (F := fun _ z r v => sep (prod omega v) fun p => ∃ g, EnO z v g ∧ app g (app r (pfst p)) = psnd p)
    (by prove_up) hz' hr' (.of_opair_right (.self v))

/-! ### Trees of the model -/

/-- The sum of two sets. -/
noncomputable def dsU (W T T' : V) : V := sep (prod W (succ (succ ∅))) fun t =>
  (psnd t = ∅ ∧ pfst t ∈ T) ∨ (psnd t = succ ∅ ∧ pfst t ∈ T')

@[defnu] protected theorem UT.dsU {n : ℕ} {f g k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hk : UT k) : UT fun A c => dsU (f A c) (g A c) (k A c) := by unfold DerivedModel.dsU; prove_up

theorem dsU_left {W T T' : V} (hT : T ⊆ W) : T = sep W fun t => opair t ∅ ∈ dsU W T T' := SetModel.ext fun t => by
  rw [mem_sep, dsU, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  refine ⟨fun h => ⟨hT t h, ⟨hT t h, by simp⟩, .inl ⟨rfl, h⟩⟩, fun h => h.2.2.elim (·.2) fun h => ?_⟩
  exact absurd h.1.symm (succ_ne_empty _)

theorem dsU_right {W T T' : V} (hT' : T' ⊆ W) : T' = sep W fun t => opair t (succ ∅) ∈ dsU W T T' :=
  SetModel.ext fun t => by
    rw [mem_sep, dsU, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    refine ⟨fun h => ⟨hT' t h, ⟨hT' t h, by simp⟩, .inr ⟨rfl, h⟩⟩, fun h => h.2.2.elim (fun h => ?_) (·.2)⟩
    exact absurd h.1 (succ_ne_empty _)

/-! ### The model -/

section Main

variable (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E) (hθ : IsTheta θ)
  (hE : IsStemFn θ E) (hl : IsOmega1 l) (hL : ∀ y : V, InL (power (Rl V)) y) {hU : IsNodeUlt (entS θ) (entU θ E)}
  (G : Generic (npk hU))

include h hdc hR hS hθ hE hl hL

/-- Some entry has a given countable ordinal and a given real in the model of its first degree. -/
theorem exists_isEnt_real {β z : V} (hβ : β ∈ l) (hz : z ∈ Rl V) : ∃ s v x, IsEnt G θ E s v x ∧
    (∀ d, d ∈ (omega : V) → SmEq G (parP G E) (entY E s v) (rst x d)) ∧
      β ∈ ThD (entY E s v) (app x ∅) ∧ z ∈ Rd (entY E s v) (app x ∅) := by
  obtain ⟨m, hm, h1⟩ := exists_smEq h hl hθ hL G
  obtain ⟨s, v, x, hs, hms, h2⟩ := exists_isEnt h hdc hR hS hθ hE hl G
    (R := fun s v x => β ∈ ThD (entY E s v) (app x ∅) ∧ z ∈ Rd (entY E s v) (app x ∅)) (by prove_def)
    empty_mem_omega hm fun s hs _ => real_mem_entU h hdc hR hS hθ hE hs (hl.1.mem hβ) ((hl.2 _).1 hβ).2 hz
  exact ⟨s, v, x, hs, h1 s v x hs hms, h2⟩

theorem ctblLevels_entries : CtblLevels (HM.emb (parP G E)) G.chkEmb (ordP (parP G E) l hl.1) := by
  refine ctblLevels_parP h hl fun ξ hξ => ?_
  obtain ⟨s, v, x, hs, hA, h1, -⟩ := exists_isEnt_real h hdc hR hS hθ hE hl hL G hξ (cstR_mem empty_mem_omega)
  obtain ⟨hη, -, hδ, -⟩ := (h.etP_spec hl (entY E s v) (rst x (succ ∅))).1
  rw [dlP, hs.lstE_eq empty_mem_omega] at hδ
  exact ⟨_, _, hA _ (succ_mem_omega empty_mem_omega), hη.1.trans h1 hδ⟩

/-- `ω₁` of `V` is a limit of limits of Woodin cardinals of the model. -/
theorem isLimLimWoodin_parP : IsLimLimWoodin (ordP (parP G E) l hl.1) := by
  refine ⟨isLim_ordP (h.isReg_omega1 hl).1, fun α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := exists_mem_ordP _ hα'
  obtain ⟨s, v, x, hs, hA, h1, -⟩ := exists_isEnt_real h hdc hR hS hθ hE hl hL G hα (cstR_mem empty_mem_omega)
  exact ⟨_, (ordP_mem_iff _ _).2 (hs.spT_spec h hl).2, (ordP_mem_iff _ _).2 (mem_spT.2 ⟨∅, empty_mem_omega, h1⟩),
    hs.isLimWoodin h hl hA⟩

/-- Each real of `V` belongs to a small extension of the model. -/
theorem exists_img_real {z : V} (hz : z ∈ Rl V) : ∃ ℚ : ForcingNotion (HM (parP G E)),
    ℚ.P ∈ Vs (ordP (parP G E) l hl.1) ∧ ∃ (k : Generic ℚ) (s : V), IsImg (HM.emb (parP G E)) k (G.chkEmb s) ∧
      InExt (HM.emb (parP G E)) (G.chkEmb s) (G.chkEmb z) := by
  obtain ⟨s, v, x, hs, hA, -, h2⟩ := exists_isEnt_real h hdc hR hS hθ hE hl hL G
    ((hl.2 _).2 ⟨isOrd_omega, .refl _⟩) hz
  have h3 : ∀ {P : V}, HD P (prod omega omega) := .of_subset
    (IsOD.op₁ (F := fun _ x => prod x x) (by prove_up) (.ord isOrd_omega)) fun u hu => by
      obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 hu
      exact .opair (.ord (isOrd_of_mem_omega hn)) (.ord (isOrd_of_mem_omega hm))
  obtain ⟨ℚ, hQ, k, t, hk, S₁, h4⟩ := (hA _ (succ_mem_omega empty_mem_omega)).exists_img h hl (z := z) (u := ∅)
    (by rwa [hs.lstE_eq empty_mem_omega]) (.ord isOrd_empty) h3 (mem_Rl.1 hz).1 (.of_opair_left (.self z))
  exact ⟨ℚ, hQ, k, t, hk, (IsImg.inExt_iff hk).2 ⟨S₁, h4.symm⟩⟩

/-- For a countable sequence of ordinals below `Θ` there is an entry `(v, x)` such that `v` and a
real of the model of `x(0)` define the sequence. -/
theorem exists_isEnt_seq {a γ : V} (hγ : γ ∈ θ) (ha : IsFunc a omega γ) : ∃ s v x, IsEnt G θ E s v x ∧
    (∀ d, d ∈ (omega : V) → SmEq G (parP G E) (entY E s v) (rst x d)) ∧
      ∃ z, z ∈ Rd (entY E s v) (app x ∅) ∧ IsOD (opair z v) a := by
  obtain ⟨m, hm, h1⟩ := exists_smEq h hl hθ hL G
  -- the values of `E` at the long initial segments are larger than `γ`
  obtain ⟨m₀, hm₀, h2⟩ := lt_mem_entU h hdc hR hS hθ hE hγ
  obtain ⟨m₁, hm₁, h3⟩ := NPrikry.exists_entry G (R := fun s e => γ ∈ app E (snoc s e)) (by prove_def) hm₀ h2
  obtain ⟨N, hN, hmN, hmN'⟩ := exists_omega_max hm (succ_mem_omega hm₁)
  obtain ⟨s, v, x, hs, hms, h4⟩ := exists_isEnt h hdc hR hS hθ hE hl G (R := fun s v x => γ ∈ app E s →
    ∃ z, z ∈ Rd (entY E s v) (app x ∅) ∧ IsOD (opair z v) a) (by prove_def) empty_mem_omega hN fun s hs _ => by
      by_cases hγs : γ ∈ app E s
      · have hEs := hθ.isOrd.mem (hE.func.app_mem hs)
        have h5 : IsFunc a omega (app E s) := ha.isFn.isFunc fun k hk => hEs.trans (ha.app_mem hk) hγs
        have hUs := isNodeUlt_entU h hdc hR hS hθ hE s hs
        refine hUs.up _ _ (hUs.inter _ _ (ran_mem_entU h hdc hR hS hθ hE hs h5)
          (mem_entU_of_trf h hdc hR hS hθ hE hs (R := fun v x => (∀ k, k ∈ (omega : V) → app a k ∈ v) →
            ∃ z, z ∈ Rd (entY E s v) (app x ∅) ∧
            IsOD (opair z v) a) (by prove_def) fun v hv => ?_)) (fun e he => ?_) fun e he => ((mem_sep).1 he).1
        · have hUt := isUltOn_trf h hdc hR (entY E s v)
          by_cases hav : ∀ k, k ∈ (omega : V) → app a k ∈ v
          · obtain ⟨hvE, hvc, -⟩ := mem_Pc.1 hv
            obtain ⟨z, hz, h6⟩ := exists_real_isOD (fun u hu => hEs.mem (hvE u hu)) hvc
              (h5.isFn.isFunc hav)
            refine hUt.up _ _ (trf_of_cn (Y := entY E s v) (R := fun _ d => z ∈ Rd (entY E s v) d) (by prove_def)
              fun q _ => (cn_cone hz).mono fun x hx h2 => (mem_Rd_dgr hx).2 ⟨hz, h2⟩) (fun x hx => ?_)
                fun x hx => ((mem_sep).1 hx).1
            obtain ⟨h7, h8⟩ := (mem_sep).1 hx
            exact (mem_sep).2 ⟨h7, fun _ => ⟨z, h8 ∅ empty_mem_omega, h6⟩⟩
          · exact hUt.up _ _ hUt.top_mem (fun x hx => (mem_sep).2 ⟨hx, fun h => (hav h).elim⟩)
              fun x hx => ((mem_sep).1 hx).1
        · obtain ⟨h6, h7⟩ := mem_inter.1 he
          exact (mem_sep).2 ⟨((mem_sep).1 h6).1, fun _ => ((mem_sep).1 h7).2 ((mem_sep).1 h6).2⟩
      · have hUs := isNodeUlt_entU h hdc hR hS hθ hE s hs
        exact hUs.up _ _ hUs.top_mem (fun x hx => (mem_sep).2 ⟨hx, fun h => (hγs h).elim⟩)
          fun x hx => ((mem_sep).1 hx).1
  refine ⟨s, v, x, hs, h1 s v x hs fun z hz => hms z (hmN z hz), h4 ?_⟩
  -- `s` is an initial segment of the generic sequence after `m₁`
  have hd := mem_FinSeq_dom hs.mem
  have h5 : succ m₁ ⊆ dom s := fun z hz => hms z ((isOrd_of_mem_omega hN).1 _ hmN' z hz)
  obtain ⟨k, hk, h6⟩ : ∃ k, k ∈ (omega : V) ∧ dom s = succ k := by
    rcases omega_cases hd.1 with h6 | ⟨k, hk, h6⟩
    · exact (notMem_empty m₁ (h6 ▸ h5 m₁ (mem_succ.2 (.inr rfl)))).elim
    · exact ⟨k, hk, h6⟩
  have h7 : m₁ ⊆ k := (isOrd_of_mem_omega hm₁).mem_succ_iff (isOrd_of_mem_omega hk) |>.1
    (h6 ▸ h5 m₁ (mem_succ.2 (.inr rfl)))
  obtain ⟨s', e, hs', -, he, h8, -, h9⟩ := h3 k hk h7
  have h10 : snoc s' e = s := G.chkEmb.inj (h9.symm.trans (by
    have h11 : rst (rst (prkSeq G.gen) (G.chkEmb (succ (dom s)))) (G.chkEmb (dom s)) = G.chkEmb s := by
      rw [hs.seq, ← G.chkEmb.map_rst, hd.2.rst_snoc hs.ent]
    rw [← h6, ← h11, rst_rst (G.chkEmb.subset_iff.2 fun z hz => mem_succ.2 (.inl hz))]))
  exact h10 ▸ h8

/-- **The properties of the model.** The ordinal `l = ω₁` of `V` is a limit of limits of Woodin
cardinals, the levels of the model below `l` are countable in `V`, and the reals and the sets of
reals of `V` are given by small extensions of the model. -/
theorem homLevels_parP [Countable V] : HomLevels (HM.emb (parP G E)) G.chkEmb (ordP (parP G E) l hl.1) := by
  have hct := ctblLevels_entries h hdc hR hS hθ hE hl hL G
  have hlim := isLimLimWoodin_parP h hdc hR hS hθ hE hl hL G
  refine ⟨⟨hct, fun α hα => IsBeth.sizeLt_Vs hlim.lim.isBeth hα,
    fun z hz => exists_img_real h hdc hR hS hθ hE hl hL G hz⟩, hlim, fun B hB => ?_⟩
  obtain ⟨γ, a, T, T', hγ, ha, hT, hT', haT, haT', h1, h2⟩ := AD.exists_trees_isOD h hdc hθ hS hB
  obtain ⟨s, v, x, hs, hA, z, hz, hza⟩ := exists_isEnt_seq h hdc hR hS hθ hE hl hL G hγ ha
  have hθO := hθ.isOrd
  obtain ⟨W, hW⟩ : ∃ W, W = prod (FinSeq (omega : V)) (FinSeq θ) := ⟨_, rfl⟩
  have hsub : ∀ {T}, IsTreeOn T θ → T ⊆ W := fun hT t h0 => by
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 _ h0
    exact hW ▸ opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩⟩
  have hWO : ∀ {P : V}, IsOD P W := hW ▸ IsOD.op₂ (F := fun _ a b => prod (FinSeq a) (FinSeq b)) (by prove_up)
    (.ord isOrd_omega) (.ord hθO)
  have hWm : ∀ {P t : V}, t ∈ W → HD P t := fun ht => .of_mem_prod_FinSeq isOrd_omega hθO (hW ▸ ht)
  have h2O : IsOrd (succ (succ (∅ : V))) := isOrd_empty.succ.succ
  -- the sum of the two trees belongs to a small extension
  obtain ⟨ℚ, hQ, k, t, hk, S₁, h3⟩ := (hA _ (succ_mem_omega empty_mem_omega)).exists_img h hl (z := z) (u := v)
    (S := dsU W T T') (W := prod W (succ (succ ∅))) (by rwa [hs.lstE_eq empty_mem_omega])
      (.of_opair_left (.of_opair_right (.of_opair_right (.self v))))
        (.of_subset (IsOD.op₂ (F := fun _ a b => prod a b) (by prove_up) hWO (.ord h2O)) fun u hu => by
          obtain ⟨t, n, ht, hn, rfl⟩ := mem_prod.1 hu
          exact .opair (hWm ht) (.ord (h2O.mem hn)))
          (fun t ht => ((mem_sep).1 ht).1)
            (IsOD.op₃ (F := fun _ W T T' => dsU W T T') (by prove_up) hWO (hza.trans haT) (hza.trans haT'))
  obtain ⟨W₁, h4⟩ : ∃ W₁, hk.emb W₁ = G.chkEmb W :=
    ⟨k.chkEmb ⟨_, (hA _ empty_mem_omega).up W (.of_subset hWO fun u hu => hWm hu)⟩, hk.emb_chk _⟩
  obtain ⟨Y, h5⟩ : ∃ Y, hk.emb Y = G.chkEmb θ := ⟨k.chkEmb (ordP (parP G E) θ hθO), hk.emb_chk _⟩
  have h7 : ∀ {R c : V} {c₁ : k.Ext}, hk.emb c₁ = G.chkEmb c → R = sep W (fun t => opair t c ∈ dsU W T T') →
      hk.emb (sep W₁ fun t => opair t c₁ ∈ S₁) = G.chkEmb R := fun {R c c₁} hc hR => by
    rw [hk.emb.map_sep (P' := fun t => opair t (G.chkEmb c) ∈ G.chkEmb (dsU W T T')) (fun t _ => by
        rw [← h3, ← hc, ← hk.emb.map_opair, hk.emb.mem_iff]), h4, hR,
      G.chkEmb.map_sep (P' := fun t => opair t (G.chkEmb c) ∈ G.chkEmb (dsU W T T')) (fun t _ => by
        rw [← G.chkEmb.map_opair, G.chkEmb.mem_iff])]
  have h8 := h7 (c := ∅) (c₁ := ∅) (by rw [EndEmb.map_empty, EndEmb.map_empty]) (dsU_left (hsub hT))
  have h9 := h7 (c := succ ∅) (c₁ := succ ∅) (by simp only [EndEmb.map_succ, EndEmb.map_empty])
    (dsU_right (hsub hT'))
  have hw := WellOrderable.of_ord hθO
  have h10 := hct.absCompl_ext (B := B) hlim.lim.isBeth hQ hk (Y := Y) (Y' := Y)
    (hk.emb.isTreeOn_iff.1 (by rw [h8, h5]; exact G.chkEmb.isTreeOn hT))
      (hk.emb.isTreeOn_iff.1 (by rw [h9, h5]; exact G.chkEmb.isTreeOn hT'))
        (fun y hy => by rw [h8, h5, G.chkEmb.mem_proj_iff_of_ord hT hw, h1])
          fun y hy => by rw [h9, h5, G.chkEmb.mem_proj_iff_of_ord hT' hw, h2, mem_sdiff, and_iff_right hy]
  exact ⟨ℚ, hQ, k, t, hk, Y, _, ⟨_, _, h10⟩, fun y hy => by
    rw [h8, h5, G.chkEmb.mem_proj_iff_of_ord hT hw, h1]⟩

end Main

/-- **A model that captures all sets of reals.** Let `V` be a countable model of `AD⁺` and
`V = L(P(ℝ))` in which all sets of reals are Suslin and some function from the reals to `Θ` is
unbounded. Then there is a `HomModel` for `V`. -/
theorem ADPlus.exists_homModel [Countable V] (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E) {f : V} (hθ : IsTheta θ) (hf : IsFunc f (Rl V) θ)
    (hfu : ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β) : Nonempty (HomModel V) := by
  obtain ⟨l, hl⟩ := exists_omega1 (V := V)
  have hR := theorem9_1 hV.ad hS
  obtain ⟨E, hE⟩ := exists_isStemFn hV.ad hS hθ hf hfu
  have hU := isNodeUlt_entU hV.ad hV.dc hR hS hθ hE
  obtain ⟨p, hp⟩ := (npk hU).isPoset.1
  obtain ⟨G, -⟩ := exists_generic (npk hU) hp
  obtain ⟨M, -⟩ := (homLevels_parP hV.ad hV.dc hR hS hθ hE hl hL G).exists_homModel
    fun α hα => HM.exists_ord (parP G E) hα
  exact ⟨M⟩

end DerivedModel
