module

public import DerivedModel.Section4.StrongTypes
public import DerivedModel.Section4.StrongTree
public import DerivedModel.Section4.StrongClass

/-!
# Martin-Solovay trees for `Π¹₂` sets

* `IsNrm.exists_msCompl`: let `U` be a normal ultrafilter on `κ` and `T` a tree on `ω × (ω × κ)`
  that depends only on the types of its sequences. Then there is a tree with the complementing
  projection in the extensions by the forcing notions in `V_κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

open StrongMS

/-- **The Martin-Solovay tree.** Let `U` be a normal ultrafilter on `κ` and `T` a tree on
`ω × (ω × κ)` that depends only on the types of its sequences. There is a tree `S` whose projection
is the complement of the projection of `T` in all extensions by forcing notions in `V_κ`. -/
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
  -- the measures of the types, with their dimensions
  let C : V := repl (FinSeq (prod omega κ)) fun t => opair (dom t) (tyD κ U t)
  have hC : ∀ {t n}, n ∈ (omega : V) → IsFunc t n (prod omega κ) → opair n (tyD κ U t) ∈ C :=
    fun hn ht => (mem_repl).2 ⟨_, mem_FinSeq.2 ⟨_, hn, ht⟩, by rw [ht.dom_eq]⟩
  have hC' : ∀ {c}, c ∈ C → ∃ n u, n ∈ (omega : V) ∧ u ∈ cms κ (Vs κ) ∧ c = opair n u := fun hc => by
    obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hc
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom ht
    exact ⟨_, _, h1, h.tyD_mem_cms h1 h2, rfl⟩
  have hcC : C ≼ᶜ omega := (leC_of_subset fun c hc => by
    obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hc
    exact opair_mem_prod.2 ⟨(mem_FinSeq_dom ht).1, (mem_repl).2 ⟨t, ht, rfl⟩⟩).trans
      ((prod_leC (.refl _) (tyD_leC _ _)).trans (square_leC (.refl _)))
  obtain ⟨m, hm, hm1, hm2, hm3⟩ := exists_enum_dim hcC
    (fun c hc => by obtain ⟨n, u, hn, -, rfl⟩ := hC' hc; rwa [pfst_opair]) fun n hn =>
      ⟨_, hC hn (t := lam n fun _ => opair ∅ ∅) ((isFn_lam _).isFunc fun i hi => by
        rw [app_lam hi]; exact opair_mem_prod.2 ⟨empty_mem_omega, empty_mem_lim hκ⟩), pfst_opair _ _⟩
  refine ⟨msT m (lkS κ T) (rjS κ χ) θ, θ, isTreeOn_msT _ _ _ _, fun ℙ hP G x hx =>
    ⟨fun hxS hxT => ?_, fun hxT => ?_⟩⟩
  · -- the projections are disjoint
    obtain ⟨z, hz1, hz2⟩ := (MS.exists_mem_proj_iff G.chkEmb (isTreeOn_msT _ _ _ _) hT).1
      ⟨x, hxS, hxT⟩
    obtain ⟨hz, y, hy, hyb⟩ := mem_proj.1 hz2
    let u : V := lam omega fun n => tyD κ U (rst y n)
    have hu : ∀ n, n ∈ (omega : V) → app u n = tyD κ U (rst y n) := fun n hn => app_lam hn
    have hyn : ∀ n, n ∈ (omega : V) → IsFunc (rst y n) n (prod omega κ) := fun n hn =>
      hy.rst (mem_omega_subset hn)
    have hu0 : ∀ n, n ∈ (omega : V) → app u n ∈ cms κ (Vs κ) := fun n hn => by
      rw [hu n hn]; exact h.tyD_mem_cms hn (hyn n hn)
    have hsec : ∀ n, n ∈ (omega : V) → sep (Vs κ) (fun v => opair (rst z n) v ∈ T) ∈ app u n :=
      fun n hn => by
        rw [hu n hn, mem_tyD]
        refine ⟨fun w hw => ((mem_sep).1 hw).1, κ, h.self, Subset.refl _, fun t' ht' hs => ?_⟩
        rw [(hyn n hn).dom_eq] at ht'
        exact (mem_sep).2 ⟨h.fin_mem_Vs (Subset.refl _) hn ht',
          hTs _ _ _ (hyb n hn) (by rwa [(hyn n hn).dom_eq]) hs⟩
    have htw : ∀ n n', n' ∈ (omega : V) → n ∈ n' → ∀ X, X ∈ app u n →
        sep (Vs κ) (fun v => rst v n ∈ X) ∈ app u n' := fun n n' hn' hn X hX => by
      rw [hu n (mem_omega_subset hn' _ hn)] at hX
      rw [hu _ hn']; exact h.tyD_tower hy hn' hn hX
    obtain ⟨a, β', hβ'⟩ := exists_desc_of_msT hz1 (u := u) (fun n n' hn' hn =>
      (mem_lkS (hz.rst (mem_omega_subset hn')) hn').2 ⟨⟨mem_omega_subset hn' _ hn,
        hu0 _ (mem_omega_subset hn' _ hn), hu0 _ hn'⟩, hsec _ hn', (isOrd_of_mem_omega hn').1 _ hn,
          htw n n' hn' hn⟩) hm3 fun n hn => hm1 _ (by rw [hu n hn]; exact hC hn (hyn n hn))
    refine not_desc_of_cc hκ hω hχ.isOrd (ν := u) hu0 htw (h.tyD_cc hy)
      ⟨lam omega fun k => opair (app a k) (app β' k), isFn_lam _, fun k hk => ?_⟩
    rw [app_lam hk, app_lam (succ_mem_omega hk)]
    exact mem_twR.2 (hβ' k hk).2
  · -- the projections cover the reals
    obtain ⟨F, hF1, hF2⟩ := exists_msFun G hκ hω hP hχ hκχ hκχ' hT hx hxT
    refine mem_proj_msT G.chkEmb (F := F) hx (fun k hk => ?_) hm2 (fun k hk => ?_) hF2
    · obtain ⟨n, u, hn, -, e⟩ := hC' (hm.app_mem hk)
      have h1 := hm3 k hk
      rw [e, pfst_opair] at h1
      exact ⟨n, u, e, hn, h1⟩
    · obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
      obtain ⟨n, u, hn, hu, e⟩ := hC' (hm.app_mem hk')
      rw [← EndEmb.map_app, e, EndEmb.map_opair]
      exact hF1 _ _ (G.chkEmb.mem_omega_iff.2 hn) (G.chkEmb.mem_iff.2 hu)

end DerivedModel
