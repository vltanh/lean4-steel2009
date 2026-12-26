module

public import DerivedModel.Section6.HCTransfer
public import DerivedModel.Section7.Reflection

/-!
# The derived model theorem

Theorem 7.1 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- In a model of ZF every real is hereditarily countable. -/
theorem isHC_of_mem_Rl_of_isZF {W : Type u} [L.Structure W] [IsZF W] {x : W} (hx : x ∈ Rl W) :
    IsHC x := by
  obtain ⟨p, hp0⟩ : ∃ p : W, p = repl (prod omega omega) fun z => upair (pfst z) (psnd z) := ⟨_, rfl⟩
  have hpc : p ≼ᶜ omega := by
    rw [hp0]; exact (repl_leC_of_leC_ord isOrd_omega omega_prod_leC).trans omega_prod_leC
  have hp : ∀ {a b : W}, a ∈ (omega : W) → b ∈ (omega : W) → upair a b ∈ p := fun {a b} ha hb => by
    rw [hp0]
    exact (mem_repl).2 ⟨opair a b, opair_mem_prod.2 ⟨ha, hb⟩, by rw [pfst_opair, psnd_opair]⟩
  refine isHC_of_subset (t := omega ∪ (p ∪ prod omega omega)) (fun z hz w hw => ?_)
    (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr ((mem_Rl.1 hx).1 z hz)))))
    (union_leC_omega (.refl _) (union_leC_omega hpc omega_prod_leC))
  rcases mem_union.1 hz with hz | hz
  · exact mem_union.2 (.inl (isOrd_omega.1 z hz w hw))
  rcases mem_union.1 hz with hz | hz
  · rw [hp0] at hz
    obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hz
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hq
    rw [pfst_opair, psnd_opair, mem_upair] at hw
    exact mem_union.2 (.inl (hw.elim (fun h => h ▸ ha) fun h => h ▸ hb))
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
    rw [opair, mem_upair] at hw
    exact mem_union.2 (.inr (mem_union.2 (.inl (hw.elim (fun h => h ▸ hp ha ha) fun h => h ▸ hp ha hb))))

/-- The reals of the derived model are the elements of `ℝ*`. -/
theorem coe_mem_Rl_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) (x : DerivedM G) :
    x ∈ Rl (DerivedM G) ↔ (x : G.Ext) ∈ Rstar G := by
  rw [mem_Rstar hl.1.1, ← (InL.emb (opair (Rstar G) (Homstar G))).mem_Rl_iff]
  refine ⟨fun hx => ⟨hx, ?_⟩, fun hx => hx.1⟩
  have hx' := (InL.emb (opair (Rstar G) (Homstar G))).mem_Rl_iff.1 hx
  obtain ⟨α, hα, K, h, y, hy⟩ := exists_hc_ext hl ⟨x, isHC_of_mem_Rl_of_isZF hx'⟩
  exact ⟨α, hα, (IsImg.inExt_iff h).2 ⟨y.1, hy⟩⟩

/-- **Theorem 7.1** (`thm:7.1`) (Woodin, the derived model theorem). Let `l` be a limit of Woodin cardinals, and
let `L(ℝ*, Hom*)` be a derived model at `l`. Then `L(ℝ*, Hom*)` satisfies `AD⁺`, and `Hom*` is the set
of the sets `A ⊆ ℝ*` that are Suslin and co-Suslin in `L(ℝ*, Hom*)`. -/
theorem theorem7_1 (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ADPlus (DerivedM G) ∧ ∀ A : G.Ext, A ∈ Homstar G ↔
      ∃ B : DerivedM G, (B : G.Ext) = A ∧ B ⊆ Rl (DerivedM G) ∧ SCS B := by
  sorry

end DerivedModel
