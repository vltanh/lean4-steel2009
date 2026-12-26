module

public import DerivedModel.Basic.SharpWadgeClosed
public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section7.Theorem7_2Suslin
public import DerivedModel.Section8.Remark8_4SDefs
public import DerivedModel.Section8.Theorem8_1Setting

/-!
# A model in which all sets of reals are Suslin is a derived model

Let `V` be a countable model of `AD⁺` and `V = L(P(ℝ))` in which all sets of reals are Suslin, and let some function
from the reals to `Θ` be unbounded.

* `exists_homModel`: there is a `HomModel` for `V`.
* `exists_chkEmb_eq_of_wadgeClosed`: a set generic extension of `V` has no transitive submodel of AD and dependent choice
  for the reals with the reals of `V`, all sets of reals of `V`, and a further set of reals.
* `HomModel.homstar_eq`: so `Hom*` is the set of the sets of reals of `V`.
* `HomModel.exists_equiv_derivedM`: `V` is isomorphic to the derived model, by a map that sends `ℝ` to `ℝ*` and
  `P(ℝ)` to `Hom*`.
* `exists_derivedM_of_singular`: the statement without `HomModel`, for Theorem 7.2.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 3 and Lemma 25.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **The model with Woodin cardinals** (Woodin). Let `V` be a countable model of `AD⁺` and `V = L(P(ℝ))` in which all
sets of reals are Suslin and `Θ` is singular. Then there are a model `N` of ZFC with a limit `l` of limits of Woodin
cardinals, and a symmetric collapse over `N` such that the elements of `ℝ*` are the reals of `V` and every set of
reals of `V` is in `Hom*`. -/
theorem exists_homModel [Countable V] (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {θ f : V} (hθ : IsTheta θ) (hf : IsFunc f (Rl V) θ)
    (hfu : ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β) : Nonempty (HomModel V) := by
  sorry

/-- The set with the code `c` relative to `A`, in an outer model with possibly more reals. -/
theorem map_rd_sep {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (A c : W) :
    e (rd A c) = sep (e (Rl W)) fun x => tg (e c) = ∅ ↔ cf (odd (e c)) x ∈ e A := by
  rw [rd, e.map_sep (P' := fun x => tg (e c) = ∅ ↔ cf (odd (e c)) x ∈ e A) fun x _ => by
    rw [← e.map_odd, ← e.map_cf, e.mem_iff, ← e.map_tg, ← e.map_empty, e.eq_iff] ]

/-- **No new sets of reals in models of determinacy.** Let `V` be countable and satisfy `V = L(P(ℝ))`. Let `W` be a
transitive submodel, with the same ordinals, of an extension of `V` by a set forcing, such that `W` satisfies AD and
dependent choice for the reals and has the reals of `V`. If every set of reals of `V` belongs to `W`, then `W` has no
other set of reals.

Suppose that `W` has a further set of reals, and let `C` be one of least Wadge rank. The set `P = P(ℝ)` of `V` is the
set of the sets of reals of `W` that are strictly below `C`, so `P` belongs to `W`. This is impossible by
`not_genericExt_of_wadgeClosed`: an ultrapower of `V = L(P)` by an ultrafilter of `W` gives an elementary embedding of
`V` into `V`, and such an embedding contradicts the argument of A. Suzuki, *No elementary embedding from V into V is
definable from parameters*, J. Symbolic Logic 64 (1999). -/
theorem exists_chkEmb_eq_of_wadgeClosed [Countable V] (hL : ∀ x : V, InL (power (Rl V)) x)
    {ℙ : ForcingNotion V} (G : Generic ℙ) {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb W G.Ext)
    (hO : ∀ α : G.Ext, IsOrd α → ∃ β, e β = α) (hADW : AD W) (hdcW : DCon (Rl W))
    (hR : e (Rl W) = G.chkEmb (Rl V)) (hP : ∀ D : V, D ⊆ Rl V → ∃ D' : W, e D' = G.chkEmb D) {B : W}
    (hB : B ⊆ Rl W) : ∃ D : V, D ⊆ Rl V ∧ e B = G.chkEmb D := by
  classical
  have hw := hADW.isWadgeWo hdcW
  by_contra hB'
  -- the ranks of the further sets of reals
  obtain ⟨r, hr⟩ : ∃ r : W, r = lam (power (Rl W)) wr := ⟨_, rfl⟩
  let Q : G.Ext → Prop := fun α => ∃ D, D ∈ e (power (Rl W)) ∧ D ∉ G.chkEmb (power (Rl V)) ∧ app (e r) D = α
  have hrD : ∀ D : W, D ⊆ Rl W → app (e r) (e D) = e (wr D) := fun D hD => by
    rw [← e.map_app, hr, app_lam (mem_power.2 hD)]
  have hBQ : Q (e (wr B)) := ⟨e B, e.mem_iff.2 (mem_power.2 hB), fun h => by
    obtain ⟨D, hD, h1⟩ := G.chkEmb.mem_map.1 h
    exact hB' ⟨D, mem_power.1 hD, h1⟩, hrD B hB⟩
  obtain ⟨-, ⟨C', h1, h2, h3⟩, h4⟩ := lst_spec (P := Q) (e.isOrd_iff.2 (isOrd_wr B)) hBQ
  obtain ⟨C, hC, rfl⟩ := e.mem_map.1 h1
  rw [mem_power] at hC
  rw [hrD C hC] at h3
  have hmin : ∀ D : W, D ⊆ Rl W → wr D ∈ wr C → e D ∈ G.chkEmb (power (Rl V)) := fun D hD h5 => by
    by_contra h6
    exact h4 (e (wr D)) (h3 ▸ e.mem_iff.2 h5) ⟨e D, e.mem_iff.2 (mem_power.2 hD), h6, hrD D hD⟩
  refine not_genericExt_of_wadgeClosed hL G e hO hADW hdcW (P := wlow C) (D := C) hR
    (SetModel.ext fun E => ⟨fun hE => ?_, fun hE => ?_⟩) hC fun h => (mem_wlow.1 h).2.2 (.refl hC)
  · obtain ⟨D, hD, rfl⟩ := e.mem_map.1 hE
    obtain ⟨h5, h6, h7⟩ := mem_wlow.1 hD
    exact hmin D h5 ((hw.wr_mem_iff h5 hC).2 h7)
  · obtain ⟨E, hE', rfl⟩ := G.chkEmb.mem_map.1 hE
    obtain ⟨D, hD⟩ := hP E (mem_power.1 hE')
    have hDR : D ⊆ Rl W := e.subset_iff.1 (by rw [hD, hR]; exact G.chkEmb.subset_iff.2 (mem_power.1 hE'))
    have h5 : ¬ WLe C D := fun h5 => h2 (by
      obtain ⟨a, ha, -, h6⟩ := h5.exists_rd
      obtain ⟨a', ha', h7⟩ := G.chkEmb.mem_map.1 (hR ▸ e.mem_iff.2 ha)
      have h8 : e C = G.chkEmb (rd E a') := by
        rw [h6, map_rd_sep, map_rd_sep, hR, hD, h7]
      rw [h8]; exact G.chkEmb.mem_iff.2 (mem_power.2 (rd_subset _ _)))
    rw [← hD]
    exact e.mem_iff.2 (mem_wlow.2 ⟨hDR, (hw.1 D C hDR hC).resolve_right h5, h5⟩)

namespace HomModel

variable [Countable V] (M : HomModel V)

/-- The embedding of the derived model in the outer model. -/
noncomputable def dm : EndEmb (DerivedM M.H) M.G.Ext := M.f.comp (InL.emb (opair (Rstar M.H) (Homstar M.H)))

theorem dm_apply (x : DerivedM M.H) : M.dm x = M.f (x : M.H.Ext) := rfl

theorem dm_Rl : M.dm (Rl (DerivedM M.H)) = M.G.chkEmb (Rl V) := by
  have h : ((Rl (DerivedM M.H) : DerivedM M.H) : M.H.Ext) = Rstar M.H := by
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have h1 : InL (opair (Rstar M.H) (Homstar M.H)) z := (Rl (DerivedM M.H)).property.mem hz
      exact (mem_Rl_derivedM_iff M.lim.1 M.H ⟨z, h1⟩).1 (SetModel.coe_mem_coe.1 hz)
    · have h1 : InL (opair (Rstar M.H) (Homstar M.H)) z := (inL_left _ _).mem hz
      exact SetModel.coe_mem_coe.2 ((mem_Rl_derivedM_iff M.lim.1 M.H ⟨z, h1⟩).2 hz)
  rw [dm_apply, h, M.real_eq]

theorem dm_ord (α : M.G.Ext) (hα : IsOrd α) : ∃ β, M.dm β = α := by
  obtain ⟨β, rfl⟩ := M.ord_f α hα
  obtain ⟨γ, rfl⟩ := InL.exists_ord (opair (Rstar M.H) (Homstar M.H)) (M.f.isOrd_iff.1 hα)
  exact ⟨γ, rfl⟩

/-- **`Hom*` is the set of the sets of reals of `V`** (Steel, Trang, Lemma 25). -/
theorem homstar_eq (hL : ∀ x : V, InL (power (Rl V)) x) :
    M.f (Homstar M.H) = M.G.chkEmb (power (Rl V)) := by
  have h71 := (theorem7_1 M.lim M.H).1
  refine SetModel.ext fun B => ?_
  rw [M.f.mem_map, M.G.chkEmb.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨A', rfl⟩ : ∃ A' : DerivedM M.H, (A' : M.H.Ext) = A := ⟨⟨A, (inL_right _ _).mem hA⟩, rfl⟩
    obtain ⟨D, hD, h1⟩ := exists_chkEmb_eq_of_wadgeClosed hL M.G M.dm M.dm_ord h71.ad h71.dc M.dm_Rl
      (fun D hD => by
        obtain ⟨A, hA, h1⟩ := M.hom D hD
        exact ⟨⟨A, (inL_right _ _).mem hA⟩, h1⟩) (subset_Rl_of_mem_Homstar M.lim hA)
    exact ⟨D, mem_power.2 hD, h1⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨A, hA, h1⟩ := M.hom D (mem_power.1 hD)
    exact ⟨A, hA, h1.symm⟩

/-- **`V` is a derived model of `N`.** The isomorphism sends the reals to `ℝ*` and the sets of reals to `Hom*`. -/
theorem exists_equiv_derivedM (hL : ∀ x : V, InL (power (Rl V)) x) :
    ∃ F : V ≃[L] DerivedM M.H, ((F (Rl V) : DerivedM M.H) : M.H.Ext) = Rstar M.H ∧
      ((F (power (Rl V)) : DerivedM M.H) : M.H.Ext) = Homstar M.H := by
  have h1 : M.G.chkEmb (opair (Rl V) (power (Rl V))) = M.f (opair (Rstar M.H) (Homstar M.H)) := by
    rw [M.G.chkEmb.map_opair, M.f.map_opair, M.real_eq, M.homstar_eq hL]
  obtain ⟨F, hF⟩ := exists_outer_equiv M.G.chkEmb M.f (fun α hα => M.G.exists_eq_chk_of_isOrd hα) M.ord_f h1
  have h2 : ∀ x : V, InL (opair (Rl V) (power (Rl V))) x := fun x => InL.trans (inL_right _ _) (hL x)
  refine ⟨F.comp (classTop h2).symm, M.f.inj ?_, M.f.inj ?_⟩
  · exact (hF ((classTop h2).symm (Rl V))).trans M.real_eq.symm
  · exact (hF ((classTop h2).symm (power (Rl V)))).trans (M.homstar_eq hL).symm

end HomModel

/-- **A model of `AD⁺` in which all sets of reals are Suslin and `Θ` is singular is a derived model** (Woodin; Steel,
Trang, Theorem 3). -/
theorem exists_derivedM_of_singular [Countable V] (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {θ f : V} (hθ : IsTheta θ) (hf : IsFunc f (Rl V) θ)
    (hfu : ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : IsZFC N) (_ : Countable N) (l : N) (H : Generic (levyCol l)),
      IsLimWoodin l ∧ ∃ F : V ≃[L] DerivedM H, ((F (Rl V) : DerivedM H) : H.Ext) = Rstar H ∧
        ((F (power (Rl V)) : DerivedM H) : H.Ext) = Homstar H := by
  obtain ⟨M⟩ := exists_homModel hV hL hS hθ hf hfu
  exact ⟨M.N, inferInstance, inferInstance, inferInstance, M.l, M.H, M.lim, M.exists_equiv_derivedM hL⟩

end DerivedModel
