module

public import DerivedModel.Section8.Remark8_4SLarge
public import DerivedModel.Section8.Remark8_4SPreserve
public import DerivedModel.Section8.Remark8_4STransfer

/-!
# The models of the entries of the generic sequence

Let `G` be a generic filter on the Prikry forcing with the ultrafilters `entU θ E`, and let
`P = parP G E` be the triple of the generic sequence, `E` and the set of the sets of reals of `V`.
The model with Woodin cardinals is `HM P`, computed in the extension.

* `NPrikry.exists_entry`: a property of almost all entries holds for the entries of the generic
  sequence after all sufficiently long initial segments.
* `IsEnt G θ E s v x`: the entry of the generic sequence after its initial segment `s` is `(v, x)`,
  and it has the properties `GdE`.
* `exists_smEq`: for all sufficiently long initial segments, the model `HM P` has the same subsets
  of countable ordinals as the models of the initial segments of `x`, in the sense of `SmEq`. By the
  preservation theorem such a subset is ordinal definable from `E`, `s` and `(v, x)`, and by `GdE`
  it is ordinal definable from the initial segment of `x`.
* `exists_isEnt`: some entry of the generic sequence has a property that almost all entries have.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 24 and 29 (a).
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Lemma 6.19.

The two lemmas of Steel and Trang compare the subsets of one ordinal in `N` and in the model of an
initial segment of the generic sequence. Here an entry contains a sequence of degrees (see
`Remark8_4SModel.lean`), so the comparison has a second step, from the entry to the initial segments
of its sequence of degrees (`GdE`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {D U θ E s v x d l : V}

/-! ### Entries of the generic sequence -/

/-- A property of almost all one-point extensions of the long finite sequences holds for the terms
of the generic sequence after all sufficiently long initial segments. -/
theorem NPrikry.exists_entry {hU : IsNodeUlt D U} (G : Generic (npk hU)) {R : V → V → Prop}
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1)) {m₀ : V} (hm₀ : m₀ ∈ (omega : V))
    (h : ∀ s, s ∈ FinSeq D → m₀ ⊆ dom s → sep D (R s) ∈ app U s) :
    ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ⊆ k → ∃ s d, s ∈ FinSeq D ∧ dom s = k ∧ d ∈ D ∧ R s d ∧
      rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb s ∧
        rst (prkSeq G.gen) (G.chkEmb (succ k)) = G.chkEmb (snoc s d) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  have hQ : ∀ q, q ∈ sep (FinSeq D) (fun q => ∃ s d, s ∈ FinSeq D ∧ d ∈ D ∧ q = snoc s d ∧ (m₀ ⊆ dom s → R s d)) ↔
      q ∈ FinSeq D ∧ ∃ s d, s ∈ FinSeq D ∧ d ∈ D ∧ q = snoc s d ∧ (m₀ ⊆ dom s → R s d) := fun q => mem_sep
  obtain ⟨m, hm, h1⟩ := NPrikry.exists_segment_of_ae G (Q := sep (FinSeq D) fun q => ∃ s d, s ∈ FinSeq D ∧ d ∈ D ∧
    q = snoc s d ∧ (m₀ ⊆ dom s → R s d)) fun s hs => by
      by_cases hms : m₀ ⊆ dom s
      · exact (hU s hs).up _ _ (h s hs hms) (fun d hd => (mem_sep).2 ⟨((mem_sep).1 hd).1, (hQ _).2
          ⟨snoc_mem_FinSeq hs ((mem_sep).1 hd).1, s, d, hs, ((mem_sep).1 hd).1, rfl, fun _ => ((mem_sep).1 hd).2⟩⟩)
            fun d hd => ((mem_sep).1 hd).1
      · exact (hU s hs).up _ _ (hU s hs).top_mem (fun d hd => (mem_sep).2 ⟨hd, (hQ _).2
          ⟨snoc_mem_FinSeq hs hd, s, d, hs, hd, rfl, fun h => (hms h).elim⟩⟩) fun d hd => ((mem_sep).1 hd).1
  obtain ⟨N, hN, hmN, hmN'⟩ := exists_omega_max hm₀ hm
  refine ⟨N, hN, fun k hk hNk => ?_⟩
  have hk' := succ_mem_omega hk
  obtain ⟨q, hq, h2⟩ := h1 _ hk' (mem_succ.2 (.inl (hNk m hmN')))
  obtain ⟨-, s, d, hs, hd, rfl, h3⟩ := (hQ q).1 hq
  obtain ⟨p, Φ, hG, hpk⟩ := NPrikry.exists_dom G hk'
  have hp := (NPrikry.mem_FinSeq_of_mem hG).1
  have hpd := isOrd_of_mem_omega (mem_FinSeq_dom hp).1
  have hkp : succ k ⊆ dom p := hpd.1 _ hpk
  have hkk : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
  have h4 : snoc s d = rst p (succ k) := G.chkEmb.inj (h2.symm.trans (NPrikry.rst_seq hG hkp))
  have h5 : succ (dom s) = succ k := by
    rw [← dom_snoc hs hd, h4]; exact (rst_mem_FinSeq_of_subset hp hk' hkp).2
  have h6 : dom s = k := by
    rw [← sUnion_succ (isOrd_of_mem_omega (mem_FinSeq_dom hs).1).1, h5, sUnion_succ (isOrd_of_mem_omega hk).1]
  refine ⟨s, d, hs, h6, hd, h3 (h6 ▸ fun z hz => hNk z (hmN z hz)), ?_, h2⟩
  rw [NPrikry.rst_seq hG fun z hz => hkp z (hkk z hz), ← rst_rst hkk, ← h4,
    rst_snoc_of_subset hs hd (h6 ▸ Subset.refl _), ← h6]
  exact congrArg G.chkEmb (rst_dom_of_subset hs hs (Subset.refl _)).symm ▸ rfl

/-- The parameter from which the model is defined: the generic sequence, `E` and the sets of reals
of `V`. -/
noncomputable def parP {ℙ : ForcingNotion V} (G : Generic ℙ) (E : V) : G.Ext :=
  opair (prkSeq G.gen) (opair (G.chkEmb E) (G.chkEmb (power (Rl V))))

theorem isOD_parP_seq {ℙ : ForcingNotion V} (G : Generic ℙ) (E : V) : IsOD (parP G E) (prkSeq G.gen) :=
  .of_opair_left (.self _)

theorem isOD_parP_E {ℙ : ForcingNotion V} (G : Generic ℙ) (E : V) : IsOD (parP G E) (G.chkEmb E) :=
  .of_opair_right (.of_opair_left (.self _))

theorem isOD_parP_power {ℙ : ForcingNotion V} (G : Generic ℙ) (E : V) :
    IsOD (parP G E) (G.chkEmb (power (Rl V))) := .of_opair_right (.of_opair_right (.self _))

/-- The entry of the generic sequence after its initial segment `s` is `(v, x)`, and it has the
properties `GdE`. -/
structure IsEnt {ℙ : ForcingNotion V} (G : Generic ℙ) (θ E s v x : V) : Prop where
  mem : s ∈ FinSeq (entS θ)
  ent : opair v x ∈ entS θ
  seq : rst (prkSeq G.gen) (G.chkEmb (succ (dom s))) = G.chkEmb (snoc s (opair v x))
  gd : GdE E s v x

/-! ### The countable sets for the preservation theorem -/

/-- The function that gives for a finite sequence `s ⌢ (v, x)` of entries the union of the ordinals
`thP Y (x ↾ n)`. -/
noncomputable def thC (θ E : V) : V := lam (FinSeq (entS θ)) fun q => bigU omega fun n =>
  thP (entY E (rst q (sUnion (dom q))) (pfst (lstE q))) (rst (psnd (lstE q)) n)

theorem isOD_thC (hθ : IsOrd θ) : IsOD E (thC θ E) :=
  IsOD.of_UT (f := fun A (c : Fin 2 → A) => thC (c 0) (c 1)) (by unfold thC; prove_up) (c := ![θ, E]) fun i => by
    fin_cases i
    exacts [.ord hθ, .self E]

theorem thC_leC (h : AD V) (hl : IsOmega1 l) (hs : s ∈ FinSeq (entS θ)) : app (thC θ E) s ≼ᶜ omega := by
  rw [thC, app_lam hs]
  have hreg := h.isReg_omega1 hl
  have h1 : ∀ n : V, thP (entY E (rst s (sUnion (dom s))) (pfst (lstE s))) (rst (psnd (lstE s)) n) ∈ l := fun n =>
    (h.thP_spec hl _ _).2.2.1
  obtain ⟨β, hβ, h2⟩ := hreg.2 omega ((hl.2 _).2 ⟨isOrd_omega, .refl _⟩) (lam omega fun n =>
    thP (entY E (rst s (sUnion (dom s))) (pfst (lstE s))) (rst (psnd (lstE s)) n))
      ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact h1 n)
  refine (leC_of_subset fun z hz => ?_).trans ((hl.2 _).1 hβ).2
  obtain ⟨n, hn, hz⟩ := (mem_bigU).1 hz
  have h3 := h2 n hn
  rw [app_lam hn] at h3
  exact (hl.1.mem hβ).trans hz h3

theorem subset_thC (hs : s ∈ FinSeq (entS θ)) (hd : opair v x ∈ entS θ) (hn : d ∈ (omega : V)) :
    thP (entY E s v) (rst x d) ⊆ app (thC θ E) (snoc s (opair v x)) := by
  have h1 := mem_FinSeq_dom hs
  have h2 : rst (snoc s (opair v x)) (sUnion (dom (snoc s (opair v x)))) = s := by
    rw [dom_snoc hs hd, sUnion_succ (isOrd_of_mem_omega h1.1).1, h1.2.rst_snoc hd]
  rw [thC, app_lam (snoc_mem_FinSeq hs hd), h2, lstE_snoc hs hd, pfst_opair, psnd_opair]
  exact fun z hz => (mem_bigU).2 ⟨d, hn, hz⟩

/-! ### The models of an entry -/

section Entry

variable {ℙ : ForcingNotion V} {G : Generic ℙ}

theorem IsEnt.dom_mem (hs : IsEnt G θ E s v x) : dom s ∈ (omega : V) := (mem_FinSeq_dom hs.mem).1

/-- The initial segment that ends with the entry defines the entry. -/
theorem IsEnt.isOD_entY (hs : IsEnt G θ E s v x) (hn : d ∈ (omega : V)) :
    IsOD (opair E (snoc s (opair v x))) (opair (entY E s v) (rst x d)) := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs.mem
  have h3 : opair (entY E s v) (rst x d) = opair (entY E (rst (snoc s (opair v x)) (dom s))
      (pfst (app (snoc s (opair v x)) (dom s)))) (rst (psnd (app (snoc s (opair v x)) (dom s))) d) := by
    rw [h2.rst_snoc hs.ent, app_snoc_last h2 hs.ent, pfst_opair, psnd_opair]
  rw [h3]
  refine IsOD.of_UT (f := fun A (c : Fin 4 → A) => opair (entY (c 0) (rst (c 1) (c 2)) (pfst (app (c 1) (c 2))))
    (rst (psnd (app (c 1) (c 2))) (c 3))) (by prove_up) (c := ![E, snoc s (opair v x), dom s, d]) fun i => ?_
  fin_cases i
  exacts [.of_opair_left (.self E), .of_opair_right (.self _), .ord (isOrd_of_mem_omega h1),
    .ord (isOrd_of_mem_omega hn)]

/-- The entry defines the initial segment that ends with it. -/
theorem isOD_snoc_of_entY (E s v x : V) :
    IsOD (opair (entY E s v) x) (opair E (snoc s (opair v x))) :=
  .opair (.of_opair_left (.of_opair_left (.self E)))
    (IsOD.op₂ (F := fun _ s d => snoc s d) (by prove_up)
      (.of_opair_left (.of_opair_right (.of_opair_left (.self s))))
        (.opair (.of_opair_left (.of_opair_right (.of_opair_right (.self v)))) (.of_opair_right (.self x))))

theorem IsEnt.isOD_chk (hs : IsEnt G θ E s v x) :
    IsOD (parP G E) (G.chkEmb (opair E (snoc s (opair v x)))) := by
  rw [G.chkEmb.map_opair, ← hs.seq]
  exact (isOD_parP_E G E).opair (IsOD.op₂ (F := fun _ a b => rst a b) (by prove_up) (isOD_parP_seq G E)
    (.ord (G.chkEmb.isOrd_iff.2 (isOrd_of_mem_omega (succ_mem_omega hs.dom_mem)))))

/-- The definable sets of the models of the entry belong to the model `HM (parP G E)`. -/
theorem IsEnt.hD_chk (hs : IsEnt G θ E s v x) (hL : ∀ y : V, InL (power (Rl V)) y) (hn : d ∈ (omega : V)) {y : V}
    (hy : HD (opair (entY E s v) (rst x d)) y) : HD (parP G E) (G.chkEmb y) :=
  HD.chk hL (isOD_parP_power G E) (IsOD.chk hL (isOD_parP_power G E) hs.isOD_chk (hs.isOD_entY hn)) hy

end Entry

/-- **The small sets of the model.** For all sufficiently long initial segments `s` of the generic
sequence, the model `HM (parP G E)` and the models of the initial segments of the degrees of the
entry after `s` have the same subsets of the ordinals `thP`. -/
theorem exists_smEq (h : AD V) (hl : IsOmega1 l) (hθ : IsTheta θ) (hL : ∀ y : V, InL (power (Rl V)) y)
    {hU : IsNodeUlt (entS θ) (entU θ E)} (G : Generic (npk hU)) :
    ∃ m, m ∈ (omega : V) ∧ ∀ s v x, IsEnt G θ E s v x → m ⊆ dom s → ∀ d, d ∈ (omega : V) →
      SmEq G (parP G E) (entY E s v) (rst x d) := by
  have hc : CtblNode (entS θ) (entU θ E) := fun s hs => h.ctblCompl (hU s hs)
  obtain ⟨m, hm, h1⟩ := NPrikry.exists_isOD (E := E) (X := power (Rl V)) (C := thC θ E) hU hc G
    (fun s hs => thC_leC h hl hs) (IsOD.op₁ (F := fun _ θ => entS θ) (by prove_up) (.ord hθ.isOrd))
      (isOD_entU hθ)
        (IsOD.op₁ (F := fun _ _ => power (Rl _)) (by prove_up) (.self E)) (isOD_thC hθ.isOrd)
  refine ⟨m, hm, fun s v x hs hms d hd => ⟨fun y hy => hs.hD_chk hL hd hy, fun a ha hat => ?_⟩⟩
  have hsub := subset_thC (E := E) hs.mem hs.ent hd
  have h2 : m ∈ succ (dom s) :=
    ((isOrd_of_mem_omega hm).mem_succ_iff (isOrd_of_mem_omega hs.dom_mem)).2 hms
  obtain ⟨a', -, h3, rfl⟩ := h1 _ (succ_mem_omega hs.dom_mem) h2 _ hs.seq a ha
    fun z hz => G.chkEmb.subset_iff.2 hsub z (hat z hz)
  exact ⟨a', hs.gd.2.1 d hd a' (G.chkEmb.subset_iff.1 hat) ((isOD_snoc_of_entY E s v x).trans h3), rfl⟩

/-- **Entries with a given property.** If almost all entries after the long finite sequences have
the property `R`, then some entry of the generic sequence after a given position has the property.
-/
theorem exists_isEnt (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E)
    (hθ : IsTheta θ) (hE : IsStemFn θ E) (hl : IsOmega1 l) {hU : IsNodeUlt (entS θ) (entU θ E)}
    (G : Generic (npk hU)) {R : V → V → V → Prop} (hP : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2)) {m₀ m₁ : V}
    (hm₀ : m₀ ∈ (omega : V)) (hm₁ : m₁ ∈ (omega : V)) (h1 : ∀ s, s ∈ FinSeq (entS θ) → m₀ ⊆ dom s →
      sep (entS θ) (fun e => R s (pfst e) (psnd e)) ∈ app (entU θ E) s) :
    ∃ s v x, IsEnt G θ E s v x ∧ m₁ ⊆ dom s ∧ R s v x := by
  have hP' : ∀ {n : ℕ} {f g k : (Fin n → V) → V}, DT f → DT g → DT k → DP fun c => R (f c) (g c) (k c) :=
    fun hf hg hk => DP.comp₃ hP hf hg hk
  obtain ⟨m, hm, h2⟩ := NPrikry.exists_entry G (R := fun s e => GdE E s (pfst e) (psnd e) ∧ R s (pfst e) (psnd e))
    (by prove_def) hm₀ fun s hs hms => (hU s hs).up _ _ ((hU s hs).inter _ _
      (gdE_mem_entU h hdc hR hS hθ hE hl hs) (h1 s hs hms)) (fun e he => by
        obtain ⟨h3, h4⟩ := mem_inter.1 he
        exact (mem_sep).2 ⟨((mem_sep).1 h3).1, ((mem_sep).1 h3).2, ((mem_sep).1 h4).2⟩)
          fun e he => ((mem_sep).1 he).1
  obtain ⟨N, hN, hmN, hmN'⟩ := exists_omega_max hm hm₁
  obtain ⟨s, e, hs, hk, he, ⟨h3, h4⟩, -, h5⟩ := h2 N hN hmN
  obtain ⟨v, x, -, -, rfl⟩ := mem_prod.1 he
  rw [pfst_opair, psnd_opair] at h3 h4
  exact ⟨s, v, x, ⟨hs, he, hk ▸ h5, h3⟩, hk ▸ (isOrd_of_mem_omega hN).1 _ hmN', h4⟩

end DerivedModel
