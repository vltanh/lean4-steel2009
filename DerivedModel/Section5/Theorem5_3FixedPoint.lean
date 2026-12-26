module

public import DerivedModel.Section2.MeasureLemmas
public import DerivedModel.Section5.Defs

/-!
# Fixed points of the generic embedding of the countable tower

Let `δ` be an inaccessible cardinal and `j : V → M ⊆ V[J]` the generic embedding for the countable
tower `ℚ_{<δ}`. The proof of Theorem 5.3 of J. R. Steel, *The derived model theorem*, takes a strong
limit cardinal `γ` of cofinality greater than `δ` and uses that `j(γ) = γ`.

* `TowerFix.exists_strongLimit`: there are arbitrarily large strong limit cardinals of cofinality
  greater than a given infinite cardinal.
* `TowerFix.not_chk_leC_chk`: a cardinal `γ` that is larger than the poset and than a set `S` does
  not inject into `S` in the generic extension.
* `TowerFix.chk_subset_towJ`: `α ⊆ j(α)` for ordinals `α`.
* `TowerFix.Vs_leC_self`: `|V_δ| = δ` for an inaccessible cardinal `δ`.
* `TowerFix.towJ_mem_chk`: `j(β) < γ` for `β < γ`, since the ordinals below `j(β)` are represented
  by functions from conditions to `β`, and there are fewer than `γ` of them.
* `TowerFix.towJ_eq_chk`: `j(γ) = γ`, since a function from a condition to `γ` is bounded below `γ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ γ β α S : V}

/-! ### Strong limit cardinals of large cofinality -/

/-- There are arbitrarily large strong limit cardinals `γ` of cofinality greater than `δ`: every
subset of `γ` of size at most `δ` is bounded in `γ`. -/
theorem TowerFix.exists_strongLimit (hω : omega ≼ᶜ δ) (hδ : IsOrd δ) {α₀ : V} (hα₀ : IsOrd α₀) :
    ∃ γ, IsCard γ ∧ (∀ α, α ∈ γ → SizeLt (power α) γ) ∧ α₀ ∈ γ ∧
      ∀ s, s ⊆ γ → s ≼ᶜ δ → ∃ β, β ∈ γ ∧ s ⊆ β := by
  obtain ⟨μ, hμ, hμδ⟩ := exists_succCard hω
  let G : V → V := fun α => lst fun κ => ¬ κ ≼ᶜ power α
  have hG : ∀ α, IsOrd (G α) ∧ ¬ G α ≼ᶜ power α := fun α => by
    obtain ⟨κ, hκ, h⟩ := exists_hartogs (power α)
    exact ⟨isOrd_lst _, (lst_spec (P := fun κ => ¬ κ ≼ᶜ power α) hκ.1
      fun h1 => mem_irrefl κ ((h κ).2 ⟨hκ.1, h1⟩)).2.1⟩
  obtain ⟨γ, hγ, h1, h2, h3⟩ := exists_closed_stage hμ.1 hα₀ (G := G) (by prove_def)
    fun α _ => (hG α).1
  refine ⟨γ, ⟨hγ.1, fun α hα h => ?_⟩, fun α hα => ⟨G α, h2 α hα, ?_⟩, h1, fun s hs hsδ => ?_⟩
  · exact (hG α).2 ((leC_of_subset (hγ.1.1 _ (h2 α hα))).trans (h.trans
      (leC_of_subset (y := power α) fun z hz => mem_power.2 ((hγ.1.mem hα).1 z hz))))
  · exact (leC_total _ _).resolve_right (hG α).2
  · have h4 := h3 s (fun z hz => (mem_Vs hγ.1).2 (by
        rw [rk_ord (hγ.1.mem (hs z hz))]; exact hs z hz))
      ⟨δ, (hμδ δ).2 ⟨hδ, .refl _⟩, hsδ⟩
    refine ⟨rk s, (mem_Vs hγ.1).1 h4, fun z hz => ?_⟩
    have h5 := rk_mem hz
    rwa [rk_ord (hγ.1.mem (hs z hz))] at h5

/-! ### Cardinals of a small extension -/

/-- Let `γ` be an uncountable cardinal that is larger than the poset and than the set `S`. In the
generic extension `γ` does not inject into `S`. -/
theorem TowerFix.not_chk_leC_chk {ℙ : ForcingNotion V} (G : Generic ℙ) (hγ : IsCard γ)
    (hω : omega ∈ γ) (hP : SizeLt ℙ.P γ) (hS : SizeLt S γ) : ¬ G.chkEmb γ ≼ᶜ G.chkEmb S := by
  obtain ⟨α, hα, hPα⟩ := hP
  obtain ⟨β, hβ, f, hf⟩ := hS
  -- the successor `μ` of an infinite cardinal `ν < γ` that is at least the two sizes
  let ν : V := (α ∪ β) ∪ omega
  have hν : ν ∈ γ := hγ.1.union_mem (hγ.1.union_mem hα hβ) hω
  have hνω : omega ≼ᶜ ν := leC_of_subset fun z hz => mem_union.2 (.inr hz)
  obtain ⟨μ, hμ, h1⟩ := exists_succCard hνω
  have hνμ : ν ∈ μ := (h1 ν).2 ⟨hγ.1.mem hν, .refl _⟩
  have hμγ : μ ⊆ γ := fun ξ hξ => by
    obtain ⟨h2, h3⟩ := (h1 ξ).1 hξ
    exact (h2.mem_or_subset hγ.1).resolve_right fun h4 =>
      hγ.2 ν hν ((leC_of_subset h4).trans h3)
  have hreg := (Generic.isReg_chk G hμ ⟨ν, hνμ, hPα.trans
    (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz))))⟩).isCard
  intro h
  refine hreg.2 (G.chkEmb ν) (G.chkEmb.mem_iff.2 hνμ)
    ((leC_of_subset (G.chkEmb.subset_iff.2 hμγ)).trans (h.trans ?_))
  exact LeC.trans ⟨G.chkEmb f, G.chkEmb.isInj_iff.2 hf⟩
    (leC_of_subset (G.chkEmb.subset_iff.2 fun z hz =>
      mem_union.2 (.inl (mem_union.2 (.inr hz)))))

/-- For an inaccessible cardinal `δ`, the set `V_δ` has size `δ`. -/
theorem TowerFix.Vs_leC_self (hδ : IsInacc δ) : Vs δ ≼ᶜ δ := by
  have h1 : Vs δ ⊆ bigU δ fun ξ => Vs ξ := fun z hz =>
    (mem_bigU).2 ⟨_, hδ.1.1.2.2 _ ((mem_Vs hδ.1.1.1).1 hz), mem_Vs_succ_rk z⟩
  refine (leC_of_subset h1).trans ((bigU_leC (l := δ) (by prove_def) fun ξ hξ => ?_).trans
    (square_leC_ord hδ.1.1.1 fun z hz => hδ.1.1.1.trans hz hδ.2.1))
  obtain ⟨ζ, hζ, h2⟩ := hδ.sizeLt_Vs hξ
  exact h2.trans (leC_of_subset (hδ.1.1.1.1 _ hζ))

/-! ### The embedding on the ordinals -/

section Tower

variable {hl : IsLim δ} {J : Generic (towerQ δ hl)}
  {π : (J.uf (.countable hl)).Ult → J.Ext}

theorem TowerFix.isOrd_towJ (hπ : J.IsCollapse (.countable hl) π) (hα : IsOrd α) :
    IsOrd (towJ J π α) :=
  hπ.emb.isOrd_iff.2
    ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (J.uf (.countable hl)) ![α]).2 hα)

/-- The generic embedding does not decrease ordinals. -/
theorem TowerFix.chk_subset_towJ (hπ : J.IsCollapse (.countable hl) π) (hα : IsOrd α) :
    J.chkEmb α ⊆ towJ J π α := by
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap (succ α)
  have key : ∀ u, IsOrd u → u ∈ J.chkEmb (succ α) → u ⊆ app c u := fun u hu => by
    refine IsOrd.induction (P := fun u => u ∈ J.chkEmb (succ α) → u ⊆ app c u)
      (fun u hu ih hus w hw => ?_) hu
    obtain ⟨ξ, hξ, rfl⟩ := J.chkEmb.mem_map.1 hus
    obtain ⟨ζ, hζ, rfl⟩ := J.chkEmb.mem_map.1 hw
    have hζ' := hα.succ.trans hζ hξ
    have h1 := ih _ hw (J.chkEmb.mem_iff.2 hζ')
    rw [hc ζ hζ'] at h1
    rw [hc ξ hξ]
    exact (hu.mem hw).mem_of_subset_of_mem (TowerFix.isOrd_towJ hπ (hα.succ.mem hξ)) h1
      (hπ.mem_j.2 hζ)
  have h := key _ (J.chkEmb.isOrd_iff.2 hα) (J.chkEmb.mem_iff.2 (mem_succ.2 (.inr rfl)))
  rwa [hc α (mem_succ.2 (.inr rfl))] at h

/-- An element of `j(x)` is represented by a function from a condition of the tower to `x`. -/
theorem TowerFix.exists_cls_of_mem_j {x : V} {y : (J.uf (.countable hl)).Ult}
    (hy : y ∈ (J.uf (.countable hl)).j x) : ∃ f : (J.uf (.countable hl)).Fnc,
      y = (J.uf (.countable hl)).cls f ∧ f.dm ∈ Vs δ ∧ IsFunc f.val f.dm x := by
  obtain ⟨f, rfl⟩ := (J.uf (.countable hl)).cls_surjective y
  obtain ⟨c, hc, h1, h2, h3⟩ := TowerUF.cls_mem.1 hy
  let g := (J.uf (.countable hl)).fnOf c hc (fun z => f.ev z) (f.ev_def (.var 0))
  have hg : g.dm = c := (J.uf (.countable hl)).fnOf_dm hc _
  refine ⟨g, TowerUF.cls_eq.2 ⟨c, hc, h1, by rw [hg]; exact .refl c, fun z hz => ?_⟩, ?_, ?_⟩
  · rw [(J.uf (.countable hl)).fnOf_ev hc _ (.refl c) hz, f.ev_inter h1]
  · rw [hg]; exact (mem_condQ.1 (J.mem_P hc)).1
  · refine g.isFn.isFunc fun z hz => ?_
    rw [hg] at hz
    have h4 := h3 z hz
    rw [(J.uf (.countable hl)).cst_ev x h2 hz] at h4
    rwa [← g.ev_eq (hg.symm ▸ hz), (J.uf (.countable hl)).fnOf_ev hc _ (.refl c) hz,
      f.ev_inter h1]

/-- **The embedding below a strong limit cardinal.** For a strong limit cardinal `γ > δ` and
`β < γ`, `j(β) < γ`. The elements of `j(β)` are represented by functions from conditions of the
tower to `β`. These functions form a set of size less than `γ`, and `γ` is a cardinal in `V[J]`. -/
theorem TowerFix.towJ_mem_chk (hδ : IsInacc δ) (hπ : J.IsCollapse (.countable hl) π) (hγ : IsCard γ)
    (hs : ∀ α, α ∈ γ → SizeLt (power α) γ) (hδγ : δ ∈ γ) (hβ : β ∈ γ) :
    towJ J π β ∈ J.chkEmb γ := by
  have hωγ : omega ∈ γ := hγ.1.trans hδ.2.1 hδγ
  have hβo := hγ.1.mem hβ
  -- an infinite ordinal `μ < γ` that is at least `δ` and `β`
  let μ : V := δ ∪ β
  have hμ : μ ∈ γ := hγ.1.union_mem hδγ hβ
  have hμo := hγ.1.mem hμ
  have hδμ : δ ⊆ μ := fun z hz => mem_union.2 (.inl hz)
  have hωμ : omega ⊆ μ := fun z hz => hδμ z (hδ.1.1.1.trans hz hδ.2.1)
  have hVδ : Vs δ ≼ᶜ μ := (TowerFix.Vs_leC_self hδ).trans (leC_of_subset hδμ)
  -- the set of the functions from conditions to `β`
  let S : V := power (prod (Vs δ) β)
  have hS : SizeLt S γ := SizeLt.mono (power_leC ((prod_leC hVδ (leC_of_subset fun z hz =>
    mem_union.2 (.inr hz))).trans (square_leC_ord hμo hωμ))) (hs μ hμ)
  have hP : SizeLt (towerQ δ hl).P γ :=
    ⟨μ, hμ, (leC_of_subset fun z hz => (mem_condQ.1 hz).1).trans hVδ⟩
  obtain ⟨g, hg⟩ := hπ.amenable S
  have h1 : towJ J π β ≼ᶜ J.chkEmb S := by
    refine leC_of_surj (F := fun s => app g s) fun z hz => ?_
    obtain ⟨y, rfl⟩ := hπ.trans _ _ hz
    obtain ⟨f, rfl, hf, hfβ⟩ := TowerFix.exists_cls_of_mem_j ((hπ.mem_iff _ _).1 hz)
    have hfS : f.val ∈ S := mem_power.2 fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hfβ.1 p hp)
      exact opair_mem_prod.2 ⟨isTrans_Vs hδ.1.1.1 _ hf a ha, hb⟩
    refine ⟨J.chkEmb f.val, J.chkEmb.mem_iff.2 hfS, SetModel.ext fun w => ?_⟩
    have h2 : ∀ y, opair (J.chkEmb f.val) y ∈ g ↔ y = π ((J.uf (.countable hl)).cls f) := hg f hfS
    rw [app, mem_sUnion]
    constructor
    · rintro ⟨v, hv, hw⟩
      rwa [← (h2 v).1 ((mem_sep).1 hv).2]
    · exact fun hw => ⟨_, (mem_sep).2 ⟨mem_ran.2 ⟨_, (h2 _).2 rfl⟩, (h2 _).2 rfl⟩, hw⟩
  refine ((TowerFix.isOrd_towJ hπ hβo).mem_or_subset
    (J.chkEmb.isOrd_iff.2 hγ.1)).resolve_right fun h2 => ?_
  exact TowerFix.not_chk_leC_chk J hγ hωγ hP hS ((leC_of_subset h2).trans h1)

/-- **Fixed points of the generic embedding**. Let `γ > δ` be a strong limit
cardinal in which every subset of size less than `δ` is bounded. Then `j(γ) = γ`. -/
theorem TowerFix.towJ_eq_chk (hδ : IsInacc δ) (hπ : J.IsCollapse (.countable hl) π) (hγ : IsCard γ)
    (hs : ∀ α, α ∈ γ → SizeLt (power α) γ) (hδγ : δ ∈ γ)
    (hcof : ∀ s, s ⊆ γ → SizeLt s δ → ∃ β, β ∈ γ ∧ s ⊆ β) : towJ J π γ = J.chkEmb γ := by
  have hγ' := J.chkEmb.isOrd_iff.2 hγ.1
  refine Subset.antisymm (fun z hz => ?_) (TowerFix.chk_subset_towJ hπ hγ.1)
  obtain ⟨y, rfl⟩ := hπ.trans _ _ hz
  obtain ⟨f, rfl, hf, hfγ⟩ := TowerFix.exists_cls_of_mem_j ((hπ.mem_iff _ _).1 hz)
  obtain ⟨β, hβ, h1⟩ := hcof (repl f.dm fun z => app f.val z)
    (fun w hw => by obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hw; exact hfγ.app_mem ha)
    (SizeLt.repl hδ.1.1.1 (hδ.sizeLt_of_mem hf))
  refine hγ'.trans ?_ (TowerFix.towJ_mem_chk hδ hπ hγ hs hδγ hβ)
  refine (hπ.mem_iff _ _).2 ?_
  obtain ⟨c, hc, h2, h3⟩ := (J.uf (.countable hl)).dir _ _ f.dm_mem
    ((J.uf (.countable hl)).cst β).dm_mem
  refine TowerUF.cls_mem.2 ⟨c, hc, h2, h3, fun x hx => ?_⟩
  rw [(J.uf (.countable hl)).cst_ev β h3 hx]
  exact h1 _ (mem_repl_of_mem (F := fun z => app f.val z) (h2.2 x hx))

end Tower

end DerivedModel
