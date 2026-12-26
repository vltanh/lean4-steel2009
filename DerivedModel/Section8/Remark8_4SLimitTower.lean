module

public import DerivedModel.Section8.Remark8_4SLimitCollapse

/-!
# The towers below a limit of Woodin cardinals, inside a larger tower

Let `κ < θ`, where `κ` is a limit of Woodin cardinals and `θ` is a Woodin cardinal. By Sublemma 7.7, the set of the
countable `X ⊆ V_κ` that capture the maximal antichains `A ∈ X` of the towers `ℚ_{<δ}` at the successor Woodin cardinals
`δ < κ` is a condition of the countable tower at `θ`. Let `K` be a generic filter on `ℚ_{<θ}` that contains it.

* `towerAt`: the filter `K ∩ ℚ_{<δ}` is generic for every successor Woodin cardinal `δ < κ`.
* `limitUF`: the set `G = K ∩ ℚ_{<κ}` is an ultrafilter on the tower `ℚ_{<κ}`. It need not be generic. The ultrapower
  `Ult(V, G)` is the direct limit of the ultrapowers `Ult(V, K ∩ ℚ_{<δ})`.
* `exists_limitTower`: such a filter exists, `V[K]` contains the collapse `ρ` of `Ult(V, G)`, and the reals of the
  collapse are the reals of the models `V[K ∩ ℚ_{<δ}]`, `δ < κ`.

The paper takes the direct limit of the ultrapowers at the Woodin cardinals below `κ`. The construction shows that it is
well-founded: it embeds in the ultrapower by the tower at `θ`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, statement (16.1).
* J. R. Steel, *The derived model theorem*, Sublemma 7.7 and Lemma 7.6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ θ b η : V} {hθ : IsLim θ}

/-- Two conditions of the filter `K` that belong to `V_η` have a common refinement in `K` that belongs to `V_η`. -/
theorem exists_refinement (K : Generic (towerQ θ hθ)) (hη : IsLim η) (hηθ : η ∈ θ) {a c : V} (ha : a ∈ K)
    (haη : a ∈ Vs η) (hc : c ∈ K) (hcη : c ∈ Vs η) : ∃ d, d ∈ K ∧ d ∈ Vs η ∧ Pr d a ∧ Pr d c := by
  let U : V := sUnion a ∪ sUnion c
  let d : V := sep (power U) fun x => x ≼ᶜ omega ∧ x ∩ sUnion a ∈ a ∧ x ∩ sUnion c ∈ c
  have hm : ∀ x, x ∈ d ↔ x ⊆ U ∧ x ≼ᶜ omega ∧ x ∩ sUnion a ∈ a ∧ x ∩ sUnion c ∈ c := fun x => by
    rw [mem_sep, mem_power]
  have haU : sUnion a ⊆ U := fun z hz => mem_union.2 (.inl hz)
  have hcU : sUnion c ⊆ U := fun z hz => mem_union.2 (.inr hz)
  obtain ⟨r, hr, hra, hrc⟩ := K.dir ha hc
  have h1 := (le_towerRel.1 hra).2.2
  have h2 := (le_towerRel.1 hrc).2.2
  have h3 : ∀ x, x ∈ r → x ∩ U ∈ d := fun x hx => (hm _).2 ⟨fun z hz => (mem_inter.1 hz).2,
    (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans ((mem_condQ.1 (K.mem_P hr)).2.2 x hx),
    by rw [inter_inter_of haU]; exact h1.2 x hx, by rw [inter_inter_of hcU]; exact h2.2 x hx⟩
  have h4 : sUnion d = U := SetModel.ext fun z => ⟨fun hz => by
    obtain ⟨x, hx, hz⟩ := mem_sUnion.1 hz
    exact ((hm x).1 hx).1 z hz, fun hz => by
    obtain ⟨x, hx, hzx⟩ := mem_sUnion.1 ((mem_union.1 hz).elim (h1.1 z) (h2.1 z))
    exact mem_sUnion.2 ⟨_, h3 x hx, mem_inter.2 ⟨hzx, hz⟩⟩⟩
  have h5 : d ∈ Vs η := isTrans_mem_Vs hη (fun x hx => mem_power.2 ((hm x).1 hx).1)
    (power_mem_Vs hη (union_mem_Vs hη (sUnion_mem_Vs hη haη) (sUnion_mem_Vs hη hcη)))
  refine ⟨d, K.mem_of_pr hr (Vs_mono hη.1 hθ.1 (hθ.1.1 _ hηθ) _ h5) (fun x hx => ((hm x).1 hx).2.1)
    ⟨by rw [h4]; exact fun z hz => (mem_union.1 hz).elim (h1.1 z) (h2.1 z), fun x hx => by rw [h4]; exact h3 x hx⟩, h5,
    ⟨by rw [h4]; exact haU, fun x hx => ((hm x).1 hx).2.2.1⟩, by rw [h4]; exact hcU, fun x hx => ((hm x).1 hx).2.2.2⟩

/-- **Genericity at the successor Woodin cardinals.** Let the filter `K` on `ℚ_{<θ}` contain the set of Sublemma 7.7 for
`κ < θ`, and let `η < κ` be a successor Woodin cardinal. Then `K` contains an element of every dense subset of `ℚ_{<η}`:
the elements of the set of Sublemma 7.7 that contain a maximal antichain `A` capture it, and by normality one element of
`A` is captured by stationarily many of them. -/
theorem exists_mem_dense (hκ : IsLimWoodin κ) (hκθ : κ ∈ θ) (hb : b ∈ condQ κ) {K : Generic (towerQ θ hθ)}
    (hK : goodHulls κ b ∈ K) (hg : GoodWd κ b η) {D : V}
    (hD : ∀ p, p ∈ condQ η → ∃ d, d ∈ D ∧ Le (condQ η) (towerRel (condQ η)) d p) :
    ∃ d, d ∈ D ∧ d ∈ K ∧ d ∈ condQ η := by
  have hη := hg.isLim
  have hO := hκ.1.1
  have hsub : ∀ {x}, x ∈ Vs κ → x ∈ Vs θ := fun h => Vs_mono hO hθ.1 (hθ.1.1 _ hκθ) _ h
  obtain ⟨A, hAD, hA⟩ := exists_isMaxAntichain (P := condQ η) (R := towerRel (condQ η)) (D := D ∩ condQ η)
    (fun d hd => (mem_inter.1 hd).2) (fun p hp => by
      obtain ⟨d, h1, h2⟩ := hD p hp
      exact ⟨d, mem_inter.2 ⟨h1, h2.1⟩, h2⟩) (towerQ η hη).isPoset
  have hAκ : A ∈ Vs κ := isTrans_mem_Vs hκ.1 (fun d hd => (mem_condQ.1 (hA.1 d hd)).1) (Vs_mem_Vs hκ.1 hg.1)
  have hηκ : η ∈ Vs κ := ord_mem_Vs hκ.1 hg.1
  obtain ⟨r, hr, hr1, hr2⟩ := K.exists_mem_and hK (hsub hAκ)
  obtain ⟨s, hs, hs1, hs2⟩ := K.exists_mem_and hr (hsub hηκ)
  have hU := (sublemma7_7 hκ hb).2
  have hpr : ∀ {q x}, Pr q s → x ∈ q → A ∈ x ∩ Vs κ ∧ η ∈ x ∩ Vs κ ∧ x ∩ Vs κ ∈ goodHulls κ b := fun {q x} hq hx => by
    refine ⟨mem_inter.2 ⟨?_, hAκ⟩, mem_inter.2 ⟨(mem_inter.1 (hs2 _ (hq.2 x hx))).1, hηκ⟩, ?_⟩
    · exact (mem_inter.1 (hr2 _ ((hq.trans hs1).2 x hx))).1
    · rw [← hU]; exact ((hq.trans hs1).trans hr1).2 x hx
  obtain ⟨t, ht, hts, a, ha⟩ := K.meets_below (D := fun r => ∃ a, ∀ x, x ∈ r → a ∈ A ∧ x ∩ sUnion a ∈ a)
    (by prove_def) hs fun p hp => by
      have h2 := (le_towerRel.1 hp).2.2
      obtain ⟨a, d, hd, hda, hdU, h3⟩ := exists_condQ_const hθ hp.1 (R := fun a x => a ∈ A ∧ x ∩ sUnion a ∈ a)
        (by prove_def) fun x hx => by
          obtain ⟨h4, h5, h6⟩ := hpr h2 hx
          obtain ⟨a, h7, h8, h9⟩ := (mem_goodHulls.1 h6).2.2.2 η A h5 h4 hg.2.1 hg.2.2 hA
          refine ⟨a, .inl (mem_inter.1 h7).1, h8, ?_⟩
          rwa [inter_inter_of fun z hz => ?_] at h9
          exact Vs_mono hη.1 hO (hO.1 _ hg.1) _ (isTrans_Vs hη.1 _ (sUnion_mem_Vs hη (mem_condQ.1 (hA.1 a h8)).1) z hz)
      exact ⟨d, le_towerRel.2 ⟨hd, hp.1, .of_subset hda hdU⟩, a, h3⟩
  obtain ⟨x, hx⟩ := (mem_condQ.1 (K.mem_P ht)).2.1.nonempty
  have haA := (ha x hx).1
  have haQ := hA.1 a haA
  refine ⟨a, (mem_inter.1 (hAD a haA)).1, ?_, haQ⟩
  obtain ⟨haV, -, haω⟩ := mem_condQ.1 haQ
  have haκ := Vs_mono hη.1 hO (hO.1 _ hg.1) _ haV
  refine K.mem_of_pr ht (hsub haκ) haω ⟨fun z hz => ?_, fun x hx => (ha x hx).2⟩
  refine ((((le_towerRel.1 hts).2.2.trans hs1).trans hr1)).1 z ?_
  rw [hU]
  exact isTrans_Vs hO _ (sUnion_mem_Vs hκ.1 haκ) z hz

/-- **The towers at the successor Woodin cardinals below `κ`.** The filter `K ∩ ℚ_{<η}` is generic. -/
noncomputable def towerAt (hκ : IsLimWoodin κ) (hκθ : κ ∈ θ) (hb : b ∈ condQ κ) {K : Generic (towerQ θ hθ)}
    (hK : goodHulls κ b ∈ K) (hg : GoodWd κ b η) : Generic (towerQ η hg.isLim) where
  carrier := {a | a ∈ K ∧ a ∈ condQ η}
  mem_P ha := ha.2
  up := fun {a c} ha hac => by
    obtain ⟨-, h1, h2⟩ := le_towerRel.1 hac
    obtain ⟨h3, -, h4⟩ := mem_condQ.1 h1
    have hηθ : η ∈ θ := hθ.1.trans hg.1 hκθ
    exact ⟨K.mem_of_pr ha.1 (Vs_mono hg.isLim.1 hθ.1 (hθ.1.1 _ hηθ) _ h3) h4 h2, h1⟩
  dir := fun {a c} ha hc => by
    obtain ⟨d, h1, h2, h3, h4⟩ := exists_refinement K hg.isLim (hθ.1.trans hg.1 hκθ) ha.1 (mem_condQ.1 ha.2).1 hc.1
      (mem_condQ.1 hc.2).1
    have h5 : d ∈ condQ η := mem_condQ.2 ⟨h2, (mem_condQ.1 (K.mem_P h1)).2⟩
    exact ⟨d, ⟨h1, h5⟩, le_towerRel.2 ⟨h5, ha.2, h3⟩, le_towerRel.2 ⟨h5, hc.2, h4⟩⟩
  meets D hD := exists_mem_dense hκ hκθ hb hK hg hD

/-- **The limit of the towers below `κ`.** The set `K ∩ ℚ_{<κ}` is an ultrafilter on the tower `ℚ_{<κ}`. -/
noncomputable def limitUF (hκ : IsLimWoodin κ) (hκθ : κ ∈ θ) (hb : b ∈ condQ κ) {K : Generic (towerQ θ hθ)}
    (hK : goodHulls κ b ∈ K) : TowerUF V where
  J := {a | a ∈ condQ κ ∧ a ∈ K}
  exists_mem := by
    obtain ⟨η, -, hg⟩ := exists_goodWd hκ (mem_condQ.1 hb).1 (empty_mem_lim hκ.1)
    obtain ⟨a, ha⟩ := (towerAt hκ hκθ hb hK hg).exists_mem
    exact ⟨a, condQ_sub hκ.1.1 hg.1 ha.2, ha.1⟩
  empty_notMem h0 := by
    obtain ⟨x, hx⟩ := (mem_condQ.1 h0.1).2.1.nonempty
    exact notMem_empty x hx
  dir a c ha hc := by
    obtain ⟨d, h1, h2, h3, h4⟩ := exists_refinement K hκ.1 hκθ ha.2 (mem_condQ.1 ha.1).1 hc.2 (mem_condQ.1 hc.1).1
    exact ⟨d, ⟨mem_condQ.2 ⟨h2, (mem_condQ.1 (K.mem_P h1)).2⟩, h1⟩, h3, h4⟩
  ultra a ha D := by
    obtain ⟨η, hg, h1⟩ := exists_goodWd_condQ hκ hb ha.1
    obtain ⟨d, h2, h3, h4⟩ := ((towerAt hκ hκθ hb hK hg).uf (.countable hg.isLim)).ultra a ⟨ha.2, h1⟩ D
    exact ⟨d, ⟨condQ_sub hκ.1.1 hg.1 h2.2, h2.1⟩, h3, h4⟩

/-- **The limit of the generic ultrapowers below `κ`.** Let `κ` be a limit of Woodin cardinals and let `θ > κ` be a
Woodin cardinal. There are a generic filter `K` on `ℚ_{<θ}` and an ultrafilter `G = K ∩ ℚ_{<κ}` that is generic at
cofinally many Woodin cardinals below `κ`, such that `V[K]` contains the collapse `ρ` of `Ult(V, G)`. The range of `ρ`
has the ordinals of `V[K]`, and `ρ` is the identity on the reals. -/
theorem exists_limitTower [Countable V] (hκ : IsLimWoodin κ) (hθ : IsWoodin θ) (hκθ : κ ∈ θ) :
    ∃ (ℍ : ForcingNotion V) (K : Generic ℍ) (G : TowerUF V) (ρ : EndEmb G.Ult K.Ext) (g : K.Ext),
      TowerReals G κ K.chkEmb g (ρ (Rl G.Ult)) ∧ (∀ α : K.Ext, IsOrd α → ∃ d, ρ d = α) ∧
        ∀ d, d ∈ Rl G.Ult → RealOf G K.chkEmb d (ρ d) := by
  have hl : IsLim θ := hθ.1.isLim
  have hb : upair ∅ ∅ ∈ condQ κ := mem_condQ.2 ⟨one_mem_Vs hκ.1, isStat_one, fun x hx => by
    rw [mem_upair, or_self] at hx
    exact hx ▸ leC_of_subset fun z hz => (notMem_empty z hz).elim⟩
  have h1 : goodHulls κ (upair ∅ ∅) ∈ condQ θ := mem_condQ.2 ⟨isTrans_mem_Vs hl
    (fun X hX => mem_power.2 (mem_goodHulls.1 hX).1) (power_mem_Vs hl (Vs_mem_Vs hl hκθ)), (sublemma7_7 hκ hb).1,
      fun X hX => (mem_goodHulls.1 hX).2.1⟩
  obtain ⟨K, hK⟩ := exists_generic (towerQ θ hl) h1
  obtain ⟨π, hπ⟩ := Generic.exists_isCollapse hl hθ.hasStrongEmb K
  let G : TowerUF V := limitUF hκ hκθ hb hK
  have hG : G.J ⊆ (K.uf (.countable hl)).J := fun a ha => ha.2
  obtain ⟨ρ, h2, h3⟩ := exists_limit_collapse hπ hG (P := condQ κ) fun a => Iff.rfl
  have hR : ∀ d, d ∈ Rl G.Ult → RealOf G K.chkEmb d (ρ d) := fun d hd => by
    refine ⟨hd, ρ.mem_Rl_iff.2 hd, fun n m hn hm => ?_⟩
    have h4 : app (π (TowerUF.incl hG d)) (π (TowerUF.incl hG (G.j n))) =
        π (app (TowerUF.incl hG d) (TowerUF.incl hG (G.j n))) := (hπ.emb.map_app _ _).symm
    rw [h3 d hd, ← hπ.j_omega hn, ← hπ.j_omega hm, ← TowerUF.incl_j hG, ← TowerUF.incl_j hG, h4]
    refine (hπ.emb.eq_iff (x := app (TowerUF.incl hG d) (TowerUF.incl hG (G.j n)))
      (y := TowerUF.incl hG (G.j m))).trans ?_
    exact TowerUF.up_incl_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) hG ![d, G.j n, G.j m]
  refine ⟨_, K, G, ρ, K.gen, ⟨fun a => and_congr_right fun _ => K.chk_mem_gen.symm, fun β hβ => ?_,
    fun d hd => ⟨_, hR d hd⟩, fun x hx => ⟨?_, fun h => ?_⟩⟩, h2, hR⟩
  · obtain ⟨δ, h4, hg⟩ := exists_goodWd hκ (mem_condQ.1 hb).1 hβ
    refine ⟨δ, hg.1, h4, exists_towerStage hg.isWoodin hg.isLim (J := towerAt hκ hκθ hb hK hg) fun a => ?_⟩
    exact ⟨fun h => ⟨⟨condQ_sub hκ.1.1 hg.1 h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  · rintro ⟨d, hd⟩
    rw [hd.unique (hR d hd.1)]
    exact ρ.mem_iff.2 hd.1
  · obtain ⟨d, hd, rfl⟩ := ρ.mem_map.1 h
    exact ⟨d, hR d hd⟩

end DerivedModel
