module

public import DerivedModel.Section4.StrongTypes
public import DerivedModel.Section4.StrongTree
public import DerivedModel.Section4.StrongClass

/-!
# Martin-Solovay trees for `Π¹₂` sets

* `IsNrm.exists_msCompl`: let `U` be a normal ultrafilter on `κ` and `T` a tree on `ω × (ω × κ)` that
  depends only on the types of its sequences. Then there is a tree with the complementing projection in
  the extensions by the forcing notions in `V_κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

open StrongMS

/-- **The Martin-Solovay tree.** Let `U` be a normal ultrafilter on `κ` and `T` a tree on `ω × (ω × κ)`
that depends only on the types of its sequences. There is a tree `S` whose projection is the complement
of the projection of `T` in all extensions by forcing notions in `V_κ`. -/
theorem IsNrm.exists_msCompl {V : Type u} [L.Structure V] [IsZFC V] {κ U T : V} (h : IsNrm κ U)
    (hT : IsTreeOn T (prod omega κ))
    (hTs : ∀ s t t', opair s t ∈ T → IsFunc t' (dom t) (prod omega κ) → SmTy t t' → opair s t' ∈ T) :
    ∃ S θ : V, IsTreeOn S θ ∧ ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs κ →
      ∀ (G : Generic ℙ) (x : G.Ext), IsFunc x omega omega →
        (x ∈ proj (G.chkEmb S) (G.chkEmb θ) ↔ x ∉ proj (G.chkEmb T) (G.chkEmb (prod omega κ))) := by
  have hκ := h.inacc.isLim
  have hω := h.inacc.2.1
  obtain ⟨χ, hχ, hκχ, β, hβ, hκβ⟩ := exists_smallCard_above (Vs κ) (power κ)
  have hκχ' : κ ∈ χ := by
    refine (h.isOrd.mem_or_subset hχ.isOrd).resolve_right fun h1 => ?_
    exact not_power_leC κ (hκβ.trans (leC_of_subset (h.isOrd.1 _ (h1 _ hβ))))
  let θ : V := jS (Vs κ) χ (cms κ (Vs κ))
  -- the measures of the types
  let Q : V := repl (FinSeq (prod omega κ)) (tyD κ U)
  have hQ : ∀ u, u ∈ Q → u ∈ cms κ (Vs κ) := fun u hu => by
    obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hu
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom ht
    exact h.tyD_mem_cms h1 h2
  have hQ' : ∀ {t n}, n ∈ (omega : V) → IsFunc t n (prod omega κ) → tyD κ U t ∈ Q := fun hn ht =>
    (mem_repl).2 ⟨_, mem_FinSeq.2 ⟨_, hn, ht⟩, rfl⟩
  have hcC : prod omega Q ≼ᶜ omega := (prod_leC (.refl _) h.tyD_leC).trans (square_leC (.refl _))
  obtain ⟨m, hm, hm1⟩ := exists_enum_often hcC ⟨opair ∅ (tyD κ U ∅), opair_mem_prod.2
    ⟨empty_mem_omega, hQ' empty_mem_omega ⟨fun z hz => (notMem_empty z hz).elim,
      fun a ha => (notMem_empty a ha).elim⟩⟩⟩
  have hm2 : ∀ k, k ∈ (omega : V) → ∃ n u, n ∈ (omega : V) ∧ u ∈ Q ∧ app m k = opair n u :=
    fun k hk => by
      obtain ⟨n, u, hn, hu, e⟩ := mem_prod.1 (hm.app_mem hk)
      exact ⟨n, u, hn, hu, e⟩
  refine ⟨msT m (lkS κ T) (rjS κ χ) θ, θ, isTreeOn_msT _ _ _ _, fun ℙ hP G x hx =>
    ⟨fun hxS hxT => ?_, fun hxT => ?_⟩⟩
  · -- the projections are disjoint
    obtain ⟨z, hz1, hz2⟩ := (G.chkEmb.disjoint_proj (isTreeOn_msT _ _ _ _) hT).1 ⟨x, hxS, hxT⟩
    obtain ⟨hz, y, hy, hyb⟩ := mem_proj.1 hz2
    let u : V := lam omega fun n => tyD κ U (rst y n)
    have hu : ∀ n, n ∈ (omega : V) → app u n = tyD κ U (rst y n) := fun n hn => app_lam hn
    have hyn : ∀ n, n ∈ (omega : V) → IsFunc (rst y n) n (prod omega κ) := fun n hn =>
      hy.rst (mem_omega_subset hn)
    have hu0 : ∀ n, n ∈ (omega : V) → app u n ∈ Q := fun n hn => by rw [hu n hn]; exact hQ' hn (hyn n hn)
    have hsec : ∀ n, n ∈ (omega : V) → sep (Vs κ) (fun v => opair (rst z n) v ∈ T) ∈ app u n :=
      fun n hn => by
        rw [hu n hn, mem_tyD]
        refine ⟨fun w hw => ((mem_sep).1 hw).1, κ, h.self, Subset.refl _, fun t' ht' hs => ?_⟩
        rw [(hyn n hn).dom_eq] at ht'
        exact (mem_sep).2 ⟨h.fin_mem_Vs (Subset.refl _) hn ht',
          hTs _ _ _ (hyb n hn) (by rwa [(hyn n hn).dom_eq]) hs⟩
    have hu1 : ∀ n, n ∈ (omega : V) →
        opair (rst z (succ n)) (opair (app u n) (app u (succ n))) ∈ lkS κ T := fun n hn => by
      have hn1 := succ_mem_omega hn
      refine (mem_lkS (hz.rst (mem_omega_subset hn1)) hn).2 ⟨⟨hQ _ (hu0 n hn), hQ _ (hu0 _ hn1)⟩, ?_,
        hsec _ hn1, fun X hX => ?_⟩
      · rw [rst_rst (subset_succ_self n)]; exact hsec n hn
      · rw [hu n hn] at hX; rw [hu _ hn1]; exact h.tyD_tower hy hn hX
    obtain ⟨β', hβ'⟩ := exists_desc_of_msT hz1 hu1 fun n k hn hk =>
      hm1 _ k (opair_mem_prod.2 ⟨hn, hu0 n hn⟩) hk
    refine not_desc_of_cc₀ hκ hω hχ.isOrd (ν := u) (β := β') (fun n hn => hQ _ (hu0 n hn))
      (fun n hn X hX => ?_) (h.tyD_cc hy) hβ'
    rw [hu n hn] at hX; rw [hu _ (succ_mem_omega hn)]; exact h.tyD_tower hy hn hX
  · -- the projections cover the reals
    obtain ⟨F, hF1, hF2⟩ := exists_msFun G hκ hω hP hχ hκχ hκχ' hT hx hxT
    refine mem_proj_msT G.chkEmb (F := F) hx (fun k hk => ?_) (fun k hk => ?_) fun n u u' hn hL => ?_
    · obtain ⟨n, u, -, -, e⟩ := hm2 k hk
      exact ⟨n, u, e⟩
    · obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
      obtain ⟨n, u, hn, hu, e⟩ := hm2 k hk'
      rw [← EndEmb.map_app, e, EndEmb.map_opair]
      exact hF1 _ _ (G.chkEmb.mem_omega_iff.2 hn) (G.chkEmb.mem_iff.2 (hQ u hu))
    · exact hF2 n u u' hn hL

end DerivedModel
