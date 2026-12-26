module

public import DerivedModel.Section4.StrongPull
public import SetModel.Reflection.WoodinModelTrees

/-!
# Intermediate generic extensions

* `Generic.exists_intermediate`: let the power set of the forcing notion `ℙ` of `V` be countable in
  `V[G]`. Then there is a `V`-generic filter `g` on `ℙ` in `V[G]`, and `V[G]` is a generic extension
  of `V[g]`.
* `Generic.power_leC`: the power set of a set of `V` in `V[G]` is no larger than a power set of `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

namespace Generic

/-- **An intermediate extension.** -/
theorem exists_intermediate [Countable V] {ℚ : ForcingNotion V} (G : Generic ℚ) (ℙ : ForcingNotion V)
    (hc : G.chkEmb (power ℙ.P) ≼ᶜ omega) : ∃ (g : Generic ℙ) (𝕋 : ForcingNotion g.Ext)
      (G' : Generic 𝕋) (E : EndEmb G'.Ext G.Ext), Function.Surjective E ∧
        ∀ x, E (G'.chkEmb (g.chkEmb x)) = G.chkEmb x := by
  obtain ⟨p₀, hp₀⟩ := ℙ.isPoset.1
  have hPc : ℙ.P ≼ᶜ power ℙ.P := leC_of (F := fun p => upair p p)
    (fun p hp => mem_power.2 fun z hz => (mem_upair.1 hz).elim (· ▸ hp) (· ▸ hp))
    fun p q _ _ h => (mem_upair.1 (h ▸ mem_upair.2 (.inl rfl) : p ∈ upair q q)).elim id id
  obtain ⟨s, -, hs⟩ := exists_genIn (P := G.chkEmb ℙ.P) (R := G.chkEmb ℙ.R)
    (G.chkEmb.isPoset_iff.2 ℙ.isPoset) ((G.chkEmb.leC hPc).trans hc) hc (G.chkEmb.mem_iff.2 hp₀)
  obtain ⟨g, hg⟩ := G.chkEmb.genIn_iff.1 hs
  obtain ⟨𝕋, -, G', hG'⟩ := G.exists_quotient g hg
  let e : EndEmb g.Ext G.Ext := evEmb (G := g) G.chkEmb (g := s) fun q => by
    rw [hg]
    exact ⟨fun ⟨q', h, h1⟩ => G.chkEmb.eq_iff.1 h1 ▸ h, fun h => ⟨q, h, rfl⟩⟩
  have he : ∀ x, e (g.chkEmb x) = G.chkEmb x := fun x => evEmb_chk (G := g) G.chkEmb _ x
  let E : EndEmb G'.Ext G.Ext := evEmb (G := G') e (g := G.gen) fun q => by
    rw [G.mem_gen, hG']
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [← e.eq_iff, he]; rfl
  have hE : ∀ x, E (G'.chkEmb x) = e x := fun x => evEmb_chk (G := G') e _ x
  refine ⟨g, 𝕋, G', E, surjective_of E (fun x => ⟨G'.chkEmb (g.chkEmb x), by rw [hE, he]⟩)
    ⟨G'.gen, E.eq_of fun u => ?_⟩, fun x => by rw [hE, he]⟩
  rw [G.mem_gen]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨G'.chkEmb (g.chkEmb p), G'.chk_mem_gen.2 ((hG' _).2 ⟨p, hp, rfl⟩), by rw [hE, he]; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq, rfl⟩ := G'.mem_gen.1 hx
    obtain ⟨p, hp, rfl⟩ := (hG' q).1 hq
    exact ⟨p, hp, (hE _).trans (he p)⟩

/-- A subset of a set `X` of `V` has a name in `P(X × P)`. -/
theorem power_leC {ℙ : ForcingNotion V} (G : Generic ℙ) (X : V) :
    power (G.chkEmb X) ≼ᶜ G.chkEmb (power (prod X ℙ.P)) := by
  refine leC_of_surj (F := fun t => sep (G.chkEmb X) fun x => ∃ p, p ∈ G.gen ∧ opair x p ∈ t)
    fun y hy => ?_
  obtain ⟨τ, hτ, rfl⟩ := G.exists_sel_eq (mem_power.1 hy)
  refine ⟨G.chkEmb τ, G.chkEmb.mem_iff.2 (mem_power.2 hτ), SetModel.ext fun z => ?_⟩
  rw [mem_sep, G.mem_sel]
  constructor
  · rintro ⟨hz, p, hp, h⟩
    obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
    obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 hz
    refine ⟨x, p, ?_, hp', rfl⟩
    rw [← G.chkEmb.mem_iff, G.chkEmb.map_opair]; exact h
  · rintro ⟨x, p, h, hp, rfl⟩
    refine ⟨G.chkEmb.mem_iff.2 (opair_mem_prod.1 (hτ _ h)).1, _, G.chk_mem_gen.2 hp, ?_⟩
    rw [← G.chkEmb.mem_iff, G.chkEmb.map_opair] at h; exact h

/-- If `P(P(κ))` is countable in an extension of `V[g]`, for an infinite set `κ` that is at least as
large as the forcing notion, then so is the set `P(P(κ))` of `V[g]`. -/
theorem power_power_leC {ℙ : ForcingNotion V} (G : Generic ℙ) {κ : V} (hP : ℙ.P ≼ᶜ κ)
    (hω : omega ≼ᶜ κ) :
    power (power (G.chkEmb κ)) ≼ᶜ G.chkEmb (power (power κ)) := by
  have h1 : κ ≼ᶜ power κ := leC_of (F := fun p => upair p p)
    (fun p hp => mem_power.2 fun z hz => (mem_upair.1 hz).elim (· ▸ hp) (· ▸ hp))
    fun p q _ _ h => (mem_upair.1 (h ▸ mem_upair.2 (.inl rfl) : p ∈ upair q q)).elim id id
  have h2 : prod κ ℙ.P ≼ᶜ κ := (prod_leC (.refl κ) hP).trans (square_leC hω)
  have h3 : prod (power (prod κ ℙ.P)) ℙ.P ≼ᶜ power κ :=
    (prod_leC (SetModel.power_leC h2) (hP.trans h1)).trans (square_leC (hω.trans h1))
  exact ((SetModel.power_leC (G.power_leC κ)).trans (G.power_leC _)).trans
    (G.chkEmb.leC (SetModel.power_leC h3))

end Generic

end SetModel
