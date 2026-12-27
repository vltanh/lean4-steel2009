module

public import DerivedModel.Section8.Theorem8_1Level

/-!
# Hull pairs in a stage that reflects all formulas

The library obtains hull pairs of submodels of `V_μ` for an inaccessible cardinal `μ`
(`exists_hullPair`). This file obtains them for a stage `V_Θ` that is an elementary submodel of the
universe and contains its subsets of a given size, so that no inaccessible cardinal is needed. Every
countable model of ZFC has an elementary extension with such a stage
(`SetModel.exists_reflecting_extension`).

* `exists_hullPair_stage`: the hull pair, for Woodin cardinals `δ_0 < δ_1 < …` with the supremum
  `l`.
* `stgEmb`: the stage as an elementary submodel.
* `not_symCt_symR`: over a countable model of ZFC with Woodin cardinals below `l`, in which the
  trees satisfy `HullHyp` and `ParHyp`, no symmetric extension by `Col(ω, <l)` satisfies `SymCt`.

## References

* J. R. Steel, *The derived model theorem*, Section 6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Exists

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **A hull pair from a countable submodel**, for a stage `V_μ` that contains its subsets of size
less than `χ`. Let `X` be a countable elementary submodel of `V_Λ` that captures the predense sets
in `X` of the countable towers at the `δ_n`, with `V_μ ∈ X`. Its trace on `V_μ` is the first
submodel of a hull pair of submodels of `V_μ`. The proof is that of
`SetModel.exists_hullPair_of`. -/
theorem exists_hullPair_stage_of {μ χ : V} (hμl : IsLim μ)
    (hcl : ∀ s, s ⊆ Vs μ → SizeLt s χ → s ∈ Vs μ) [IsZF (setSub (Vs μ))] {δ l b c₀ :
    setSub (Vs μ)} {Λ g c X : V} (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c) (hX : IsElem (Vs Λ) g c X)
    (hXω : X ≼ᶜ omega) (hpX : opair (opair (δ : V) l) (opair (Vs μ) (opair (b : V) c₀)) ∈ X)
    (hXb : X ∩ sUnion (b : V) ∈ (b : V))
    (hcap : ∀ n, n ∈ (omega : V) → CapturesAll (condQ (app (δ : V) n)) X)
    (hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ⊆ app (δ : V) (succ n)) (hl : IsLim (l : V))
    (hωl : omega ∈ (l : V)) (hpχ : ∀ w, w ∈ Vs (l : V) → SizeLt (power w) χ) (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n) :
    ∃ P : HullPair (setEmb (isTrans_Vs hμl.1)) δ l,
    b ∈ P.X ∧ c₀ ∈ P.X ∧ P.tr (sUnion b) ∈ b := by
  have hT := isTrans_Vs hμl.1
  have he : (setEmb hT).Full := full_setEmb_Vs hμl
  have hlO := hl.1
  have hlO' : IsOrd l := (setEmb hT).isOrd_iff.1 hlO
  have hsk := isElem_iff.1 hX
  have h1 := hsk.fst hB hpX
  have h2 := hsk.snd hB hpX
  simp only [pfst_opair, psnd_opair] at h1 h2
  have hδX : (δ : V) ∈ X := by simpa using hsk.fst hB h1
  have hlX : (l : V) ∈ X := by simpa using hsk.snd hB h1
  have hMX : Vs μ ∈ X := by simpa using hsk.fst hB h2
  have h3 := hsk.snd hB h2
  simp only [psnd_opair] at h3
  have hbX : (b : V) ∈ X := by simpa using hsk.fst hB h3
  have hcX : (c₀ : V) ∈ X := by simpa using hsk.snd hB h3
  have h0X : ∅ ∈ X := by
    have h := hsk.skF (F := fun _ => ∅)
      (SkF.of_graph hB (fun _ _ => ord_mem_Vs hΛ (empty_mem_lim hΛ))
        ((by prove_sk : SkP (Vs Λ) g c fun z => ∀ w, w ∈ Vs Λ → ¬ w ∈ psnd z).congr fun z hz =>
        ⟨fun h w _ => by rw [h]; exact notMem_empty w,
          fun h => eq_empty_iff.2 fun w hw => h w (hB.trans _ (hB.psnd_mem hz) w hw) hw⟩)) hδX
    exact h
  have hY := isElem_hul_traces hΛ hl hB hX h0X
  let Z : V := repl (prod X (X ∩ Vs l)) fun p => opair (pfst p) (X ∩ psnd p)
  have hZ : ∀ {q w}, q ∈ X → w ∈ X → w ∈ Vs (l : V) → opair q (X ∩ w) ∈ Z := fun {q w} hq hw hwl =>
    (mem_repl).2 ⟨opair q w, opair_mem_prod.2 ⟨hq, mem_inter.2 ⟨hw, hwl⟩⟩, by simp⟩
  have hZsub : Z ⊆ Vs Λ := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
    obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 hp
    simp only [pfst_opair, psnd_opair]
    exact hB.opair_mem _ _ (hX.1 q hq)
      (isTrans_mem_Vs hΛ (fun u hu => (mem_inter.1 hu).2) (hX.1 w (mem_inter.1 hw).1))
  have hskY := isElem_iff.1 hY
  change SkClosed (Vs Λ) g c fun x => x ∈ hul (Vs Λ) g c X Z at hskY
  have hXY : X ⊆ hul (Vs Λ) g c X Z :=
    subset_hul_left hB hX.1 hZsub ⟨_, hZ h0X h0X (ord_mem_Vs hl (empty_mem_lim hl))⟩
  have hYω : hul (Vs Λ) g c X Z ≼ᶜ omega := by
    obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
    have hXs := hω₁.sizeLt_iff.2 hXω
    exact hω₁.sizeLt_iff.1
      (sizeLt_hul hω₁.smallCard hXs
        (SmallCard.repl (by prove_def)
          (hω₁.smallCard.prod hXs (SmallCard.subset (fun u hu => (mem_inter.1 hu).1) hXs))))
  have htr : ∀ w : setSub (Vs μ), X ∩ (w : V) ∈ Vs μ :=
    fun w => isTrans_mem_Vs hμl (fun u hu => (mem_inter.1 hu).2) w.property
  have hVsl : ∀ w : setSub (Vs μ), w ∈ Vs l ↔ (w : V) ∈ Vs (l : V) := fun w => by
    have := he.map_Vs hlO'
    rw [setEmb_apply, setEmb_apply] at this
    rw [← this]; exact SetModel.coe_mem_coe.symm
  have hωc : ∀ n : setSub (Vs μ), n ∈ (omega : setSub (Vs μ)) → (n : V) ∈ (omega : V) :=
      fun n hn => by
    have := (setEmb hT).map_omega
    rw [setEmb_apply] at this
    rw [← this]; exact SetModel.coe_mem_coe.2 hn
  have happ : ∀ f x : setSub (Vs μ), ((app f x : setSub (Vs μ)) : V) = app (f : V) (x : V) :=
    fun f x => (setEmb hT).map_app f x
  have hsucc : ∀ x : setSub (Vs μ), ((succ x : setSub (Vs μ)) : V) = succ (x : V) :=
    fun x => (setEmb hT).map_succ x
  have hsU : ∀ x : setSub (Vs μ), ((sUnion x : setSub (Vs μ)) : V) = sUnion (x : V) :=
    fun x => (setEmb hT).map_sUnion x
  have hlim' : ∀ n : setSub (Vs μ), n ∈ (omega : setSub (Vs μ)) → IsLim (app δ n) :=
      fun n hn => (setEmb hT).isLim_iff.1 (by
    rw [setEmb_apply, happ]; exact hlim _ (hωc n hn))
  refine ⟨{ X := hsk.trace hB hMX, Y := hskY.trace hB (hXY _ hMX), x := X ∩ Vs μ,
              y := hul (Vs Λ) g c X Z ∩ Vs μ, tr := fun w => ⟨X ∩ (w : V), htr w⟩,
            mem_x := fun {a} => by
              rw [setEmb_apply, mem_inter, and_iff_left (show (a : V) ∈ Vs μ from a.property)]; rfl
            mem_y := fun {a} => by
              rw [setEmb_apply, mem_inter, and_iff_left (show (a : V) ∈ Vs μ from a.property)]; rfl
            of_mem_x := fun u hu => ⟨⟨u, (mem_inter.1 hu).2⟩, rfl⟩
            of_mem_y := fun u hu => ⟨⟨u, (mem_inter.1 hu).2⟩, rfl⟩
            ctbl_x := (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hXω
            ctbl_y := (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hYω
            le := fun {a} ha => hXY _ ha
            δ_mem := hδX, l_mem := hlX, lim := hlim'
            inc := fun n hn => (setEmb hT).subset_iff.1 (by
                rw [setEmb_apply, setEmb_apply, happ, happ, hsucc]; exact hinc _ (hωc n hn))
            omega_mem_l := SetModel.coe_mem_coe.1 (by
                have := (setEmb hT).map_omega; rw [setEmb_apply] at this; rwa [this])
            sup := fun ξ => ?_
            mem_tr := fun {w z} =>
              SetModel.coe_mem_coe.symm.trans
                (mem_inter.trans (and_comm.trans (and_congr SetModel.coe_mem_coe Iff.rfl)))
            ctbl_tr := fun w => he.leC_iff.1 (by
                rw [(setEmb hT).map_omega]
                exact (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hXω)
            tr_mem := fun w hw hwl => ?_
            rep := fun z hz => ?_
            capture := fun n hn D hD hDp => ?_ }, hbX, hcX, SetModel.coe_mem_coe.1 (by
              change X ∩ ((sUnion b : setSub (Vs μ)) : V) ∈ (b : V)
              rw [hsU]; exact hXb)⟩
  · rw [← SetModel.coe_mem_coe, hsup, ← (setEmb hT).map_omega, (setEmb hT).exists_mem]
    simp only [setEmb_apply, ← happ, SetModel.coe_mem_coe]
  · have h := subset_hul_right hB hX.1 hZsub ⟨_, h0X⟩ _ (hZ h0X hw ((hVsl w).1 hwl))
    have h' := hskY.snd hB h
    simp only [psnd_opair] at h'
    exact h'
  · obtain ⟨f, hf, p, hp, y, hy, hz⟩ := mem_hul.1 (show (z : V) ∈ hul (Vs Λ) g c X Z from hz)
    obtain ⟨r, hr, rfl⟩ := (mem_repl).1 hy
    obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 hr
    simp only [pfst_opair, psnd_opair] at hz
    obtain ⟨hwX, hwl⟩ := mem_inter.1 hw
    have hlμ : (l : V) ∈ μ := by have h := (mem_Vs hμl.1).1 l.property; rwa [rk_ord hlO] at h
    have hwμ : w ∈ Vs μ := Vs_mono hlO hμl.1 (hμl.1.1 _ hlμ) w hwl
    obtain ⟨f', hf', h⟩ :=
      SkF.app hB hf (G := fun x => opair (pfst (pfst x)) (opair (psnd (pfst x)) (psnd x)))
        (by prove_sk)
    have hpq := hsk.opair _ _ hp hq
    have hwΛ : X ∩ w ∈ Vs Λ := isTrans_mem_Vs hΛ (fun u hu => (mem_inter.1 hu).2) (hX.1 w hwX)
    have hz' : (z : V) = app f' (opair (opair p q) (X ∩ w)) := by
      rw [← h _ (hB.opair_mem _ _ (hX.1 _ hpq) hwΛ), hz]; simp
    have hpw : power w ∈ Vs μ := power_mem_Vs hμl hwμ
    have hF1 : cut f' (opair (opair p q) (opair (power w) (Vs μ))) ⊆ prod (power w) (Vs μ) :=
      cut_subset _ _ _ _
    have hF2 : cut f' (opair (opair p q) (opair (power w) (Vs μ))) ∈ Vs μ := by
      refine hcl _ (fun u hu => ?_)
        (SmallCard.subset (y := repl (power w) fun u => opair u (app f' (opair (opair p q) u)))
          (fun u hu => ?_) (SmallCard.repl (by prove_def) (hpχ w hwl)))
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hF1 u hu)
        exact opair_mem_Vs hμl (hT _ hpw a ha) hb
      · obtain ⟨v, hv, -, rfl⟩ := mem_cut.1 hu
        exact (mem_repl).2 ⟨v, hv, rfl⟩
    refine ⟨⟨_, hF2⟩, ⟨w, hwμ⟩, hsk.cut hB hf' hpq (hsk.skF (SkF.power hΛ hB .id) hwX) hMX, hwX,
      (hVsl _).2 hwl, Subtype.ext ?_⟩
    rw [happ]
    change (z : V) = app (cut f' (opair (opair p q) (opair (power w) (Vs μ)))) (X ∩ w)
    rw [app_cut (mem_power.2 fun u hu => (mem_inter.1 hu).2) (hz' ▸ z.property), hz']
  · have h4 := (setEmb hT).predense_iff.2 hDp
    rw [he.map_condQ (hlim' n hn).1, setEmb_apply, setEmb_apply, happ] at h4
    obtain ⟨a, haD, haX, ha⟩ := hcap _ (hωc n hn) _ hD h4
    refine ⟨⟨a, hT _ D.property a haD⟩, SetModel.coe_mem_coe.1 haD, haX, SetModel.coe_mem_coe.1 ?_⟩
    change X ∩ ((sUnion (⟨a, _⟩ : setSub (Vs μ)) : setSub (Vs μ)) : V) ∈ a
    rw [hsU]; exact ha

/-- **Hull pairs exist** in a stage `V_μ` that contains its subsets of size less than `χ`, if the
power sets of the elements of `V_l` have size less than `χ`. -/
theorem exists_hullPair_stage {μ χ : V} (hμl : IsLim μ)
    (hcl : ∀ s, s ⊆ Vs μ → SizeLt s χ → s ∈ Vs μ) [IsZF (setSub (Vs μ))] {δ l b c₀ : setSub (Vs μ)}
    (hpχ : ∀ w, w ∈ Vs (l : V) → SizeLt (power w) χ)
    (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ∈ app (δ : V) (succ n))
    (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n)
    (hb : (b : V) ∈ condQ (app (δ : V) ∅)) : ∃ P : HullPair (setEmb (isTrans_Vs hμl.1)) δ l,
    b ∈ P.X ∧ c₀ ∈ P.X ∧ P.tr (sUnion b) ∈ b := by
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n) := fun n hn => (hδ n hn).1.1.1
  obtain ⟨Λ, hΛ, hμΛ, -⟩ := exists_add_omega hμl.1
  obtain ⟨g, c, X, hB, hX, hpX, hXω, hXb, hcap⟩ :=
    exists_captureChain hδ hinc hΛ (Vs_mono hμl.1 hΛ.1 (hΛ.1.1 _ hμΛ) _ δ.property) hb
      (hullPair_param_mem hμl hΛ hμΛ δ l b c₀)
  have h0 := empty_mem_omega (V := V)
  exact exists_hullPair_stage_of hμl hcl hΛ hB hX hXω hpX hXb hcap hlim
    (fun n hn => (hlim _ (succ_mem_omega hn)).1.1 _ (hinc n hn)) (isLim_of_sup hlim hinc hsup)
    ((hsup _).2 ⟨_, h0, (hδ _ h0).1.smallCard.2.1⟩) hpχ hsup

end Exists

/-! ### The stage as an elementary submodel -/

section Stage

variable {V : Type u} [L.Structure V]

/-- The inclusion of a stage that reflects all formulas is elementary. -/
noncomputable def stgEmb [IsZF V] {Θ : V} (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) :
    setSub (Vs Θ) ↪ₑ[L] V :=
  elemOf (fun x => (x : V)) fun n φ x => (hr n φ _ fun i => (x i).property).symm.trans (rIn_iff φ x)

theorem isZFC_stage [IsZFC V] {Θ : V} (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) :
    IsZFC (setSub (Vs Θ)) := by
  have : setSub (Vs Θ) ⊨ ZFC := ((stgEmb hr).theory_model_iff ZFC).2 models_ZFC
  infer_instance

/-- **No symmetric extension satisfies `SymCt`.** Let `M` be a countable model of ZFC with Woodin
cardinals `δ_0 < δ_1 < …` with the supremum `l`, in which the trees satisfy `HullHyp` and `ParHyp`.
Then the class over the trees and the reals of a symmetric extension by `Col(ω, <l)` does not
satisfy `Ctx`. -/
theorem not_symCt_symR {M : Type u} [L.Structure M] [IsZFC M] [Countable M] {e : Fin 5 → ℕ} {ψ : RF 0}
    {δ l κ T κ' S x₀ ρ : M} (hδ : ∀ n, n ∈ (omega : M) → IsWoodin (app δ n))
    (hinc : ∀ n, n ∈ (omega : M) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : M) ∧ ξ ∈ app δ n) (hyp : HullHyp e l κ T κ' S x₀ ρ)
    (hpar : ParHyp l κ T x₀) (H : Generic (levyCol l)) : ¬ SymCt e ψ (H.chkEmb κ) (H.chkEmb T)
      (H.chkEmb κ') (H.chkEmb S) (H.chkEmb x₀) (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) := by
  intro hc
  obtain ⟨q, -, hq⟩ := exists_symFc H hc
  have hlim : ∀ n, n ∈ (omega : M) → IsLim (app δ n) := fun n hn => (hδ n hn).hasStrongEmb.1.1.1
  -- drop the terms below `ρ`
  obtain ⟨n, hn, hρn⟩ := (hsup _).1 hyp.mem
  obtain ⟨δ', -, h2, h3, h4, h5⟩ := exists_shift hinc (fun n hn => (hlim n hn).1) hsup hn
  have hδ' : ∀ m, m ∈ (omega : M) → IsWoodin (app δ' m) := fun m hm => by
    obtain ⟨k, hk, h6⟩ := h3 m hm; exact h6 ▸ hδ k hk
  -- the ordinal `l` is a strong limit
  have hs : ∀ α, α ∈ l → SizeLt (Vs α) l := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hsup _).1 hα
    obtain ⟨β, hβ, h6⟩ := (hδ n hn).hasStrongEmb.1.sizeLt_Vs hαn
    exact ⟨β, (hsup _).2 ⟨n, hn, hβ⟩, h6⟩
  -- the missed sets form a condition
  have hb : missP T κ ρ ∈ condQ (app δ' ∅) := by
    refine mem_condQ.2 ⟨?_, hyp.stat, fun x hx => (mem_missP.1 hx).2.1⟩
    rw [h2]
    have h6 : Vs (succ ρ) ∈ Vs (app δ n) := Vs_mem_Vs (hlim n hn) ((hlim n hn).2.2 _ hρn)
    exact isTrans_mem_Vs (hlim n hn) (fun x hx => mem_power.2 (mem_missP.1 hx).1) (power_mem_Vs (hlim n hn) h6)
  have hl : IsLim l := isLim_of_sup hlim hinc hsup
  -- the extension with the reflecting stage
  obtain ⟨χ, hχ, hlχ, -⟩ := exists_smallCard_above (Vs l) (∅ : M)
  have hpχ : ∀ w, w ∈ Vs l → SizeLt (power w) χ := fun w hw =>
    SmallCard.subset (fun z hz => isTrans_Vs hl.1 _ (power_mem_Vs hl hw) z hz) hlχ
  obtain ⟨N, _, _, _, g, Θ, hΘ, hgΘ, hcl, hr⟩ := exists_reflecting_extension hχ.1
    (opair (opair δ' l) (opair (opair (opair κ T) (opair κ' S)) (opair (opair x₀ ρ) q)))
  have hZ : IsZFC (setSub (Vs Θ)) := isZFC_stage hr
  have : Countable (setSub (Vs Θ)) := inferInstanceAs (Countable {x // x ∈ setSub (Vs Θ)})
  have ho : ∀ a b : M, g (opair a b) = opair (g a) (g b) := fun a b =>
    UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) g ![a, b]
  simp only [ho] at hgΘ
  obtain ⟨h6, h7⟩ := mem_of_opair_mem_Vs hΘ hgΘ
  obtain ⟨mδ, ml⟩ := mem_of_opair_mem_Vs hΘ h6
  obtain ⟨h6, h7⟩ := mem_of_opair_mem_Vs hΘ h7
  obtain ⟨h6, h8⟩ := mem_of_opair_mem_Vs hΘ h6
  obtain ⟨mκ, mT⟩ := mem_of_opair_mem_Vs hΘ h6
  obtain ⟨mκ', mS⟩ := mem_of_opair_mem_Vs hΘ h8
  obtain ⟨h6, mq⟩ := mem_of_opair_mem_Vs hΘ h7
  obtain ⟨mx, mρ⟩ := mem_of_opair_mem_Vs hΘ h6
  -- the stage satisfies the same formulas
  have key : ∀ {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop}, UP P → ∀ (c : Fin k → M)
      (c₀ : Fin k → setSub (Vs Θ)), (∀ i, (c₀ i : N) = g (c i)) → P ⟨M⟩ c → P ⟨setSub (Vs Θ)⟩ c₀ :=
    fun {k P} hP c c₀ h h9 => by
      refine (UP.map_iff hP (stgEmb hr) c₀).1 ?_
      have h10 : (fun i => stgEmb hr (c₀ i)) = fun i => g (c i) := funext h
      rw [h10]
      exact (UP.map_iff hP g c).2 h9
  obtain ⟨δA, hδA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g δ' := ⟨⟨_, mδ⟩, rfl⟩
  obtain ⟨lA, hlA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g l := ⟨⟨_, ml⟩, rfl⟩
  obtain ⟨κA, hκA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g κ := ⟨⟨_, mκ⟩, rfl⟩
  obtain ⟨TA, hTA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g T := ⟨⟨_, mT⟩, rfl⟩
  obtain ⟨κA', hκA'⟩ : ∃ a : setSub (Vs Θ), (a : N) = g κ' := ⟨⟨_, mκ'⟩, rfl⟩
  obtain ⟨SA, hSA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g S := ⟨⟨_, mS⟩, rfl⟩
  obtain ⟨xA, hxA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g x₀ := ⟨⟨_, mx⟩, rfl⟩
  obtain ⟨ρA, hρA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g ρ := ⟨⟨_, mρ⟩, rfl⟩
  obtain ⟨qA, hqA⟩ : ∃ a : setSub (Vs Θ), (a : N) = g q := ⟨⟨_, mq⟩, rfl⟩
  have hypA : HullHyp e lA κA TA κA' SA xA ρA := key (UP.hullHyp e) ![l, κ, T, κ', S, x₀, ρ]
    ![lA, κA, TA, κA', SA, xA, ρA] (by intro i; fin_cases i <;> assumption) hyp
  have hparA : ParHyp lA κA TA xA := key UP.parHyp ![l, κ, T, x₀] ![lA, κA, TA, xA]
    (by intro i; fin_cases i <;> assumption) hpar
  have hqF : SymFc e ψ qA κA TA κA' SA xA lA := key (UP.symFc e ψ) ![q, κ, T, κ', S, x₀, l]
    ![qA, κA, TA, κA', SA, xA, lA] (by intro i; fin_cases i <;> assumption) hq
  have hsA : ∀ α, α ∈ lA → SizeLt (Vs α) lA := key (P := fun B (c : Fin 1 → B) => ∀ α, α ∈ c 0 →
    SizeLt (Vs α) (c 0)) (by prove_up) ![l] ![lA] (by intro i; fin_cases i; assumption) hs
  have hincA : ∀ n, n ∈ (omega : setSub (Vs Θ)) → app δA n ∈ app δA (succ n) :=
    key (P := fun B (c : Fin 1 → B) => ∀ n, n ∈ (omega : B) → app (c 0) n ∈ app (c 0) (succ n)) (by prove_up)
      ![δ'] ![δA] (by intro i; fin_cases i; assumption) h4
  have hbA : missP TA κA ρA ∈ condQ (app δA ∅) := key (P := fun B (c : Fin 4 → B) => missP (c 0) (c 1) (c 2) ∈
    condQ (app (c 3) ∅)) (by prove_up) ![T, κ, ρ, δ'] ![TA, κA, ρA, δA]
      (by intro i; fin_cases i <;> assumption) hb
  have hbN : ((missP TA κA ρA : setSub (Vs Θ)) : N) ∈ condQ (app (δA : N) ∅) :=
    (UP.map_iff (P := fun B (c : Fin 2 → B) => c 0 ∈ condQ (app (c 1) ∅)) (by prove_up) (stgEmb hr)
      ![missP TA κA ρA, δA]).2 hbA
  have hWN : ∀ n, n ∈ (omega : N) → IsWoodin (app (δA : N) n) := by
    rw [hδA]
    exact (UP.map_iff (P := fun B (c : Fin 1 → B) => ∀ n, n ∈ (omega : B) → IsWoodin (app (c 0) n))
      (by unfold IsWoodin; prove_up) g ![δ']).2 hδ'
  have hincN : ∀ n, n ∈ (omega : N) → app (δA : N) n ∈ app (δA : N) (succ n) := by
    rw [hδA]
    exact (UP.map_iff (P := fun B (c : Fin 1 → B) => ∀ n, n ∈ (omega : B) → app (c 0) n ∈ app (c 0) (succ n))
      (by prove_up) g ![δ']).2 h4
  have hsupN : ∀ ξ, ξ ∈ (lA : N) ↔ ∃ n, n ∈ (omega : N) ∧ ξ ∈ app (δA : N) n := by
    rw [hδA, hlA]
    exact (UP.map_iff (P := fun B (c : Fin 2 → B) => ∀ ξ, ξ ∈ c 1 ↔ ∃ n, n ∈ (omega : B) ∧ ξ ∈ app (c 0) n)
      (by prove_up) g ![δ', l]).2 h5
  have hpN : ∀ w, w ∈ Vs (lA : N) → SizeLt (power w) (g χ) := by
    rw [hlA]
    exact (UP.map_iff (P := fun B (c : Fin 2 → B) => ∀ w, w ∈ Vs (c 0) → SizeLt (power w) (c 1))
      (by prove_up) g ![l, χ]).2 hpχ
  obtain ⟨P, -, hP, hPb⟩ := exists_hullPair_stage hΘ hcl (δ := δA) (l := lA) (b := missP TA κA ρA)
    (c₀ := opair (opair (opair κA TA) (opair κA' SA)) (opair (opair xA ρA) qA)) hpN
    (fun n hn => (hWN n hn).hasStrongEmb) hincN hsupN hbN
  have hfst : ∀ {x}, x ∈ P.X → pfst x ∈ P.X :=
    fun {x} hx => UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) P.X ![x] fun i => by
      fin_cases i; exact hx
  have hsnd : ∀ {x}, x ∈ P.X → psnd x ∈ P.X :=
    fun {x} hx => UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) P.X ![x] fun i => by
      fin_cases i; exact hx
  have q1 := hfst (hfst (hfst hP))
  have q2 := hsnd (hfst (hfst hP))
  have q3 := hfst (hsnd (hfst hP))
  have q4 := hsnd (hsnd (hfst hP))
  have q5 := hfst (hfst (hsnd hP))
  have q6 := hsnd (hfst (hsnd hP))
  have q7 := hsnd (hsnd hP)
  simp only [pfst_opair, psnd_opair] at q1 q2 q3 q4 q5 q6 q7
  rw [hypA.sup] at hPb
  have hypX : HullHyp e P.lX (⟨κA, q1⟩ : P.X) ⟨TA, q2⟩ ⟨κA', q3⟩ ⟨SA, q4⟩ ⟨xA, q5⟩ ⟨ρA, q6⟩ :=
    (UP.map_iff (UP.hullHyp e) (Sub.inc P.X) ![P.lX, ⟨κA, q1⟩, ⟨TA, q2⟩, ⟨κA', q3⟩, ⟨SA, q4⟩, ⟨xA, q5⟩,
      ⟨ρA, q6⟩]).1 hypA
  have hparX : ParHyp P.lX (⟨κA, q1⟩ : P.X) ⟨TA, q2⟩ ⟨xA, q5⟩ :=
    (UP.map_iff UP.parHyp (Sub.inc P.X) ![P.lX, ⟨κA, q1⟩, ⟨TA, q2⟩, ⟨xA, q5⟩]).1 hparA
  have hqX : SymFc e ψ (⟨qA, q7⟩ : P.X) ⟨κA, q1⟩ ⟨TA, q2⟩ ⟨κA', q3⟩ ⟨SA, q4⟩ ⟨xA, q5⟩ P.lX :=
    (UP.map_iff (UP.symFc e ψ) (Sub.inc P.X) ![⟨qA, q7⟩, ⟨κA, q1⟩, ⟨TA, q2⟩, ⟨κA', q3⟩, ⟨SA, q4⟩,
      ⟨xA, q5⟩, P.lX]).1 hqF
  exact not_symFc_of_hullPair P hincA hsA hypX hparX hPb hqX

end Stage

end DerivedModel
