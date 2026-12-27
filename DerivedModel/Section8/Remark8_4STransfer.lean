module

public import SetModel.HODWoodin.WoodinModel

/-!
# Inner models of an extension with the same small sets as a model of definable sets

Let `P` be a set in a generic extension of `V`, and let `N = HM P` be the model of the sets of the
extension that are hereditarily ordinal definable from `P`. Let `K = HM ⟨Y, p⟩` be the model of the
sets of `V` that are hereditarily ordinal definable from `Y` and a finite sequence `p` of degrees
relative to `Y`.

* `SmEq G P Y p`: the elements of `K` belong to `N`, and the subsets of the countable ordinal
  `thP Y p` that belong to `N` are in `K`.
* `SmEq.mem_RP_iff`: then the level of `N` of the height `etP Y p` is the set `RP Y p` of `V`.
* `SmEq.isWoodinB`: a Woodin cardinal `dlP Y p` of `K` is a Woodin cardinal of `N`.
* `SmEq.generic`: each real of the model of the last degree of `p` is given by a filter that is
  generic over `N`.
* `SmEq.exists_capture`: if a subset `S` of an element `W` of `K` is ordinal definable from such a
  real `z` and an element of `V` that is ordinal definable from `Y` and `p`, then `S` is given by
  the same filter and a function in `N`.

The first statements are proved as for the model `L(X)` of the theorem of Koellner and Woodin in the
library (`StG.mem_RP_iff`, `StG.isWoodinB`, `StG.generic`), whose hypotheses fix the forcing notion
and the inner model. Here `K` is embedded in `N` (`SmEq.emb`), and the two models have the same sets
of rank below `etP Y p`. For the last statement, `S` is defined by a code `c` from `z` and `u`. The
function sends `t ∈ W` to the index `voX`, in the enumeration `voI`, of the set of the reals `z'`
such that `t` is in the set with the code `c` that is defined from `z'` and `u`. The filter is the
one of `z` (`SmEq.genIn_voG`).

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Lemma 6.19 and Theorem 6.20, for
  the Woodin cardinals.
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 20, 25 and 29 (b).

Steel and Trang add a subset of `κ_σ`, or a bounded subset of `Θ_σ`, to the model by the algebra of
Vopěnka in `HOD_{σ ∪ {σ}}` (see `Remark8_4SModel.lean`). Here only a real is added, by the algebra
for the reals of the model of a degree, and `SmEq.exists_capture` gives the sets that are definable
from this real, in particular the sequences of ordinals that are needed for the trees.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V} {G : Generic ℙ} {P : G.Ext} {Y p l : V}

/-- The model of the sets that are hereditarily ordinal definable from `P` contains the sets of `V`
that are hereditarily ordinal definable from `Y` and `p`, and it has no further subsets of the
ordinal `thP Y p`. -/
structure SmEq (G : Generic ℙ) (P : G.Ext) (Y p : V) : Prop where
  up : ∀ x, HD (opair Y p) x → HD P (G.chkEmb x)
  down : ∀ a : G.Ext, IsOD P a → a ⊆ G.chkEmb (thP Y p) → ∃ a', IsOD (opair Y p) a' ∧ G.chkEmb a' = a

/-- A set of the model with the rank below `etP Y p` belongs to `RP Y p`. The set of the codes of
its elements is a subset of the ordinal `thP Y p` that is ordinal definable from `P`. -/
theorem SmEq.mem_RP (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) {x : G.Ext} (hx : HD P x)
    (hr : rk x ∈ G.chkEmb (etP Y p)) : x ∈ G.chkEmb (RP Y p) := by
  have hη := (h.etP_spec hl Y p).1.1.1
  obtain ⟨h1, -, -, hb, -⟩ := h.thP_spec hl Y p
  have hbK := (h.isBP hl Y p).1
  revert hx hr
  refine mem_induction (P := fun x => HD P x → rk x ∈ G.chkEmb (etP Y p) → x ∈ G.chkEmb (RP Y p))
    (by prove_def) (fun u ih hu hr => ?_) x
  have h2 : u ⊆ G.chkEmb (RP Y p) :=
    fun x hx => ih x hx (hu.mem hx) ((G.chkEmb.isOrd_iff.2 hη).trans (rk_mem hx) hr)
  -- the set of the codes of the elements of `u`
  have h3 : ∀ {α}, α ∈ sep (G.chkEmb (thP Y p)) (fun α => app (G.chkEmb (bP Y p)) α ∈ u) ↔
      α ∈ G.chkEmb (thP Y p) ∧ app (G.chkEmb (bP Y p)) α ∈ u := mem_sep
  obtain ⟨c, hc, h5⟩ := hA.down _
    (.op₃ (F := fun _ θ b u => sep θ fun α => app b α ∈ u) (by prove_up)
      (.ord (G.chkEmb.isOrd_iff.2 h1)) (hA.up _ hbK).isOD hu.isOD) fun α hα => (h3.1 hα).1
  have hc1 : c ⊆ thP Y p := G.chkEmb.subset_iff.1 (h5 ▸ fun α hα => (h3.1 hα).1)
  have hc2 : HD (opair Y p) c := .of_subset hc fun α hα => .ord (h1.mem (hc1 α hα))
  -- `u` is the image of this set
  have h6 : u = G.chkEmb (repl c (app (bP Y p))) := SetModel.ext fun x => by
    rw [G.chkEmb.mem_map]
    constructor
    · intro hx
      obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 (h2 x hx)
      obtain ⟨α, hα, rfl⟩ := hb.2 x hx'
      refine ⟨_, (mem_repl).2 ⟨α, G.chkEmb.mem_iff.1 ?_, rfl⟩, rfl⟩
      rw [h5]; exact h3.2 ⟨G.chkEmb.mem_iff.2 hα, by rwa [← G.chkEmb.map_app]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨α, hα, rfl⟩ := (mem_repl).1 hx
      rw [G.chkEmb.map_app]
      exact (h3.1 (h5 ▸ G.chkEmb.mem_iff.2 hα)).2
  rw [h6] at hr ⊢
  rw [← G.chkEmb.map_rk, G.chkEmb.mem_iff] at hr
  refine G.chkEmb.mem_iff.2 ((SetModel.mem_RP hη).2 ⟨hr, .of_subset
    (.op₂ (F := fun _ c b => repl c (app b)) (by prove_up) hc hbK.isOD) fun x hx => ?_⟩)
  obtain ⟨α, hα, rfl⟩ := (mem_repl).1 hx
  exact ((SetModel.mem_RP hη).1 (hb.1.app_mem (hc1 α hα))).2

/-- **The levels of the model below the height of `RP Y p`.** -/
theorem SmEq.mem_RP_iff (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) {x : G.Ext} :
    x ∈ G.chkEmb (RP Y p) ↔ HD P x ∧ rk x ∈ G.chkEmb (etP Y p) := by
  refine ⟨fun hx => ?_, fun hx => hA.mem_RP h hl hx.1 hx.2⟩
  obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
  obtain ⟨h1, h2⟩ := (SetModel.mem_RP (h.etP_spec hl Y p).1.1.1).1 hx'
  refine ⟨hA.up x h2, ?_⟩
  rw [← G.chkEmb.map_rk]
  exact G.chkEmb.mem_iff.2 h1

/-- The inclusion of the model of the sets that are hereditarily ordinal definable from `Y` and
`p`. -/
noncomputable def SmEq.emb (hA : SmEq G P Y p) : EndEmb (HM (opair Y p)) (HM P) where
  toFun x := ⟨G.chkEmb x, hA.up x x.property⟩
  mem_iff' x y := by
    have h1 : (⟨G.chkEmb x, hA.up x x.property⟩ : HM P) ∈ (⟨G.chkEmb y, hA.up y y.property⟩ : HM P) ↔
      G.chkEmb x ∈ G.chkEmb y := SetModel.coe_mem_coe.symm
    rw [h1, G.chkEmb.mem_iff, SetModel.coe_mem_coe]
  inj x y h1 := Subtype.ext (G.chkEmb.inj (congrArg (fun z : HM P => (z : G.Ext)) h1))
  exists_eq' x u hu := by
    obtain ⟨y, hy, h1⟩ := G.chkEmb.mem_map.1 (SetModel.coe_mem_coe.2 hu)
    exact ⟨⟨y, x.property.mem hy⟩, Subtype.ext h1⟩

/-- **Woodin cardinals of the model.** The two models have the same subsets of the sets of rank
below `etP Y p`, so they agree on the Woodin cardinals below this ordinal. -/
theorem SmEq.isWoodinB (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l)
    (hw : relP (HD (opair Y p)) (fun _ (c : Fin 1 → _) => IsWoodinB (c 0)) ![dlP Y p]) :
    IsWoodinB (⟨G.chkEmb (dlP Y p), .ord (G.chkEmb.isOrd_iff.2 (hl.1.mem (h.dlP_mem hl Y p)))⟩ : HM P) := by
  obtain ⟨⟨hη, -, hδ, -⟩, -⟩ := h.etP_spec hl Y p
  have hηM : IsLim (⟨etP Y p, .ord hη.1⟩ : HM (opair Y p)) := (HM.emb _).isLim_iff.1 hη
  have hδM : (⟨dlP Y p, .ord (hη.1.mem hδ)⟩ : HM (opair Y p)) ∈
      (⟨etP Y p, .ord hη.1⟩ : HM (opair Y p)) := SetModel.coe_mem_coe.1 hδ
  have h1 : hA.emb.FullOn (Vs ⟨etP Y p, .ord hη.1⟩) := fun w hw u hu => by
    have h2 : (u : G.Ext) ⊆ G.chkEmb w :=
      fun x hx => SetModel.coe_mem_coe.2 (hu ⟨x, u.property.mem hx⟩ (SetModel.coe_mem_coe.1 hx))
    have h3 : rk (w : V) ∈ etP Y p := (mem_Vs hη.1).1 (((HM.emb (opair Y p)).mem_Vs_iff hηM.1).2 hw)
    have h4 : rk (u : G.Ext) ∈ G.chkEmb (etP Y p) :=
      (isOrd_rk _).mem_of_subset_of_mem (G.chkEmb.isOrd_iff.2 hη.1) (rk_mono h2) (by
        rw [← G.chkEmb.map_rk]; exact G.chkEmb.mem_iff.2 h3)
    obtain ⟨u', hu', h5⟩ := G.chkEmb.mem_map.1 (hA.mem_RP h hl u.property h4)
    exact ⟨⟨u', ((SetModel.mem_RP hη.1).1 hu').2⟩, Subtype.ext h5⟩
  obtain ⟨_, h2⟩ := hw
  exact (h1.isWoodinB_iff hηM hδM).2 h2

/-! ### The reals of the model of the last degree -/

/-- The set of the reals of the model of the last degree of `p` is ordinal definable from `Y` and
`p`.
-/
theorem isOD_Rd_lstE (Y p : V) : IsOD (opair Y p) (Rd Y (lstE p)) :=
  .op₂ (F := fun _ Y p => Rd Y (lstE p)) (by prove_up) (.of_opair_left (.self Y))
    (.of_opair_right (.self p))

/-- **The filter of a real `z` of the model of the last degree of `p` is generic over the model**,
for the forcing notion of the sets of such reals that are ordinal definable from `Y` and `p`. -/
theorem SmEq.genIn_voG (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) {z : V}
    (hz : z ∈ Rd Y (lstE p)) :
    GenIn (G.chkEmb (voN (opair Y p) (Rd Y (lstE p)))) (G.chkEmb (voR (opair Y p) (Rd Y (lstE p))))
      (sep (power (G.chkEmb (voN (opair Y p) (Rd Y (lstE p))))) (HD P))
      (G.chkEmb (voG (opair Y p) (Rd Y (lstE p)) z)) := by
  obtain ⟨⟨hη, -, -, hν⟩, -⟩ := h.etP_spec hl Y p
  refine ⟨fun x hx => ?_, fun x hx y h1 => ?_, fun x hx y hy => ?_, fun D hD hDd => ?_⟩
  · exact G.chkEmb.subset_iff.2 (fun ξ hξ => (mem_voG.1 hξ).1) x hx
  · obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨η, -, rfl⟩ := G.chkEmb.mem_map.1 h1.2.1
    exact G.chkEmb.mem_iff.2 (voG_up hξ (G.chkEmb.le_iff.1 h1))
  · obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨η, hη, rfl⟩ := G.chkEmb.mem_map.1 hy
    obtain ⟨ζ, h1, h2, h3⟩ := voG_dir hξ hη
    exact ⟨_, G.chkEmb.mem_iff.2 h1, G.chkEmb.le_iff.2 h2, G.chkEmb.le_iff.2 h3⟩
  · obtain ⟨h1, h2⟩ := (mem_sep).1 hD
    have h3 : D ∈ G.chkEmb (RP Y p) := hA.mem_RP h hl h2 (by
      refine (isOrd_rk _).mem_of_subset_of_mem (G.chkEmb.isOrd_iff.2 hη.1)
        (rk_mono (mem_power.1 h1)) ?_
      rw [← G.chkEmb.map_rk, rk_ord (isOrd_voN _ _)]
      exact G.chkEmb.mem_iff.2 hν)
    obtain ⟨D, hD', rfl⟩ := G.chkEmb.mem_map.1 h3
    obtain ⟨ξ, h4, h5⟩ := voG_meets (isOD_Rd_lstE Y p) hz ((SetModel.mem_RP hη.1).1 hD').2.isOD
        fun ξ hξ => by
      obtain ⟨x, hx, h4⟩ := hDd _ (G.chkEmb.mem_iff.2 hξ)
      obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
      exact ⟨x, hx', G.chkEmb.le_iff.1 h4⟩
    exact ⟨_, G.chkEmb.mem_iff.2 h4, G.chkEmb.mem_iff.2 h5⟩

/-- **Generic reals.** Each real of the model of the last degree of `p` is given by a filter on a
countable ordinal that is generic over the model. -/
theorem SmEq.generic (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) {z : V}
    (hz : z ∈ Rd Y (lstE p)) :
    ∃ ν ro en g : V, ν ∈ l ∧ IsPoset ν ro ∧ HD P (G.chkEmb ro) ∧ HD P (G.chkEmb en) ∧ g ⊆ ν ∧
      GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (HD P)) (G.chkEmb g) ∧
        ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
          (app z n = m ↔ ∃ ξ, ξ ∈ g ∧ opair (opair n m) ξ ∈ en) := by
  have hR := isOD_Rd_lstE Y p
  exact ⟨_, _, voE (opair Y p) (Rd Y (lstE p)), _, h.nuP_mem hl Y p,
    isPoset_vo hR (nonempty_iff.2 ⟨z, hz⟩), hA.up _ (.voR hR), hA.up _ (.voE hR),
    fun ξ hξ => (mem_voG.1 hξ).1, hA.genIn_voG h hl hz, fun n m hn hm => mem_voG_iff hR hz hn hm⟩

/-- The index of the set `B` of reals of `R` in the enumeration `voI P R`, and the length of the
enumeration if `B` has no index. -/
noncomputable def voX {V : Type u} [L.Structure V] [IsZF V] (P R B : V) : V :=
  lst fun ξ => ξ = voN P R ∨ ξ ∈ voN P R ∧ voI P R ξ = B

@[defn] protected theorem DT.voX {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
    {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) :
    DT fun c => voX (f c) (g c) (k c) := by unfold voX; prove_def

@[defnu] protected theorem UT.voX {n : ℕ} {f g k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hk : UT k) : UT fun A c => voX (f A c) (g A c) (k A c) := by unfold voX; prove_up

/-- The index of a set `B ⊆ R` that is ordinal definable from `P` is in the filter of `z` if and
only if `z` is in `B`. -/
theorem voX_mem_voG {P R B z : V} (hB : B ⊆ R) (h : IsOD P B) :
    voX P R B ∈ voG P R z ↔ z ∈ B := by
  obtain ⟨-, h1, h2⟩ := lst_spec (P := fun ξ => ξ = voN P R ∨ ξ ∈ voN P R ∧ voI P R ξ = B)
    (isOrd_voN P R) (.inl rfl)
  change voX P R B = _ ∨ voX P R B ∈ _ ∧ voI P R (voX P R B) = B at h1
  rcases h1 with h1 | ⟨h1, h3⟩
  · rw [h1, mem_voG]
    refine iff_of_false (fun h4 => mem_irrefl _ h4.1) fun h4 => ?_
    obtain ⟨ξ, hξ, h5⟩ := exists_voI hB (nonempty_iff.2 ⟨z, h4⟩) h
    refine h2 ξ (?_ : ξ ∈ voX P R B) (.inr ⟨hξ, h5⟩)
    rwa [h1]
  · rw [mem_voG, h3, and_iff_right h1]

/-- **Sets that are defined from a generic real.** Let `S ⊆ W` be ordinal definable from a real `z`
of the model of the last degree of `p` and from a set `u` that is ordinal definable from `Y` and
`p`. Then there are a function `I` in the model and a filter `g` on a countable ordinal, generic
over the model, such that `S` is the set of the `t ∈ W` with `I(t) ∈ g`. -/
theorem SmEq.exists_capture (hA : SmEq G P Y p) (h : AD V) (hl : IsOmega1 l) {z u S W : V}
    (hz : z ∈ Rd Y (lstE p)) (hu : IsOD (opair Y p) u) (hW : HD (opair Y p) W)
    (hS : IsOD (opair z u) S) :
    ∃ ν ro g I : V, ν ∈ l ∧ IsPoset ν ro ∧ HD P (G.chkEmb ro) ∧ HD P (G.chkEmb I) ∧ g ⊆ ν ∧
      GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (HD P)) (G.chkEmb g) ∧
        ∀ t, t ∈ W → (t ∈ S ↔ app I t ∈ g) := by
  have hR := isOD_Rd_lstE Y p
  obtain ⟨α, β, n, hα, hβ, hn, rfl⟩ := hS.exists_odc
  -- the set of the reals `z'` such that `t` is in the set with the same code for `z'` and `u`
  let B : V → V := fun t => sep (Rd Y (lstE p)) fun z' => t ∈ odc (opair z' u) α β n
  have h1 : ∀ {t x}, x ∈ B t ↔ x ∈ Rd Y (lstE p) ∧ t ∈ odc (opair x u) α β n := mem_sep
  have hI : HD (opair Y p) (lam W fun t => voX (opair Y p) (Rd Y (lstE p)) (B t)) := by
    refine .of_subset (IsOD.of_UT (f := fun _ (c : Fin 7 → _) => lam (c 0) fun t =>
      voX (c 1) (c 2) (sep (c 2) fun z' => t ∈ odc (opair z' (c 3)) (c 4) (c 5) (c 6)))
      (by prove_up) (c := ![W, opair Y p, Rd Y (lstE p), u, α, β, n]) fun i => ?_) fun w hw => ?_
    · fin_cases i
      exacts [hW.isOD, .self _, hR, hu, .ord hα, .ord hβ, .ord (isOrd_of_mem_omega hn)]
    · obtain ⟨t, ht, rfl⟩ := (mem_lam).1 hw
      exact (hW.mem ht).opair (.ord (isOrd_lst _))
  refine ⟨_, _, _, _, h.nuP_mem hl Y p, isPoset_vo hR (nonempty_iff.2 ⟨z, hz⟩), hA.up _ (.voR hR),
    hA.up _ hI, fun ξ hξ => (mem_voG.1 hξ).1, hA.genIn_voG h hl hz, fun t ht => ?_⟩
  rw [app_lam ht, voX_mem_voG (fun x hx => (h1.1 hx).1), h1, and_iff_right hz]
  exact IsOD.of_UT (f := fun _ (c : Fin 6 → _) =>
    sep (c 0) fun z' => c 5 ∈ odc (opair z' (c 1)) (c 2) (c 3) (c 4)) (by prove_up)
    (c := ![Rd Y (lstE p), u, α, β, n, t]) fun i => by
      fin_cases i
      exacts [hR, hu, .ord hα, .ord hβ, .ord (isOrd_of_mem_omega hn), (hW.mem ht).isOD]

end DerivedModel
