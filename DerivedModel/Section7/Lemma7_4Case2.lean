module

public import DerivedModel.Section7.Lemma7_4Claim4
public import DerivedModel.Section8.Remark8_4Level

/-!
# Lemma 7.4, Case 2

The end of the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem* (p. 314), in the case
that no model `L(C, ℝ*)`, `C ∈ Hom*`, has a `φ`-witness. The minimal `φ`-witness of the derived
model is defined over all small extensions `N[g]` from `Hom_{<λ}`, a set `C ∈ Hom_{<λ}` and a real,
by `GoodD.claim`. By the tree production lemma the definition gives a set in `Hom_{<λ}`.

* `exists_isOD_of_inL_family`: every set in `L(ℝ, P)`, for a family `P` of sets of reals with joins,
  is ordinal definable from `P`, an element of `P` and a real.
* `exists_isOD_homD`: this holds for the derived model and the family `Hom*`.
* `GoodD.absolute`, `GoodD.tower`: the hypotheses of the tree production lemma. The second one uses
  Claim 4.
* `GoodD.exists_witness`: there is a `φ`-witness for `p[T]` in `Hom_{<l}`.
* `lemma7_4_case2`: Case 2 of Lemma 7.4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Definability from an element of the family and a real -/

section Family

variable {V : Type u} [L.Structure V] [IsZF V] {P z : V}

/-- The set `z` is ordinal definable from `(ℝ, P)`, an element of `P` and a real. -/
def ODP (P z : V) : Prop :=
  ∃ C, C ∈ P ∧ ∃ r, r ∈ Rl V ∧ IsOD (opair (opair (Rl V) P) (opair C r)) z

namespace ODP

theorem of_isOD (h0 : ∃ C, C ∈ P) (h : IsOD (opair (Rl V) P) z) : ODP P z :=
  let ⟨C, hC⟩ := h0; ⟨C, hC, cstR ∅, cstR_mem empty_mem_omega, .of_opair_left h⟩

/-- One element of `P` and one real serve for finitely many sets. -/
theorem exists_common (h0 : ∃ C, C ∈ P) (hj : ∀ C, C ∈ P → ∀ D, D ∈ P → ∃ E, E ∈ P ∧ IsOD E C ∧ IsOD E D) :
    ∀ {k : ℕ} {c : Fin k → V}, (∀ i, ODP P (c i)) →
      ∃ C, C ∈ P ∧ ∃ r, r ∈ Rl V ∧ ∀ i, IsOD (opair (opair (Rl V) P) (opair C r)) (c i)
  | 0, _, _ => let ⟨C, hC⟩ := h0; ⟨C, hC, cstR ∅, cstR_mem empty_mem_omega, fun i => i.elim0⟩
  | k + 1, c, h => by
      obtain ⟨C, hC, r, hr, h1⟩ := exists_common h0 hj (c := Fin.init c) fun i => h i.castSucc
      obtain ⟨D, hD, s, hs, h2⟩ := h (Fin.last k)
      obtain ⟨E, hE, h3, h4⟩ := hj C hC D hD
      let q : V := opair (opair (Rl V) P) (opair E (jn r s))
      have hq : IsOD q (opair (Rl V) P) := .of_opair_left (.self _)
      have hE' : IsOD q E := .of_opair_right (.of_opair_left (.self _))
      have hrs : IsOD q (jn r s) := .of_opair_right (.of_opair_right (.self _))
      have hr' : IsOD q r := by
        simpa [evn_jn hr hs] using IsOD.op₁ (F := fun _ x => evn x) (by prove_up) hrs
      have hs' : IsOD q s := by
        simpa [odd_jn hr hs] using IsOD.op₁ (F := fun _ x => odd x) (by prove_up) hrs
      exact ⟨E, hE, jn r s, jn_mem hr hs, Fin.lastCases ((hq.opair ((hE'.trans h4).opair hs')).trans h2) fun i =>
        (hq.opair ((hE'.trans h3).opair hr')).trans (h1 i)⟩

end ODP

/-- **Definability in `L(ℝ, P)`.** Let `P` be a nonempty family of sets of reals, such that any two
elements of `P` are ordinal definable from a third one. Then every set in `L(ℝ, P)` is ordinal
definable from `(ℝ, P)`, an element of `P` and a real. -/
theorem exists_isOD_of_inL_family (hP : ∀ C, C ∈ P → C ⊆ Rl V) (h0 : ∃ C, C ∈ P)
    (hj : ∀ C, C ∈ P → ∀ D, D ∈ P → ∃ E, E ∈ P ∧ IsOD E C ∧ IsOD E D) (h : InL (opair (Rl V) P) z) : ODP P z := by
  have hod : ∀ {z : V}, IsOD (opair (Rl V) P) z → ODP P z := fun h => .of_isOD h0 h
  have hR : IsOD (opair (Rl V) P) (Rl V) := .of_opair_left (.self _)
  have hP' : IsOD (opair (Rl V) P) P := .of_opair_right (.self _)
  have hD : DP fun c : Fin 1 → V => ODP P (c 0) := by unfold ODP; prove_def
  refine InL.closed_induction (D := ODP P) (fun hf c hc => ?_) (fun α hα => hod (.ord hα))
    (fun z hz => hod (.of_mem_Vs_omega hz)) (fun z hz => ?_) h hD
  · obtain ⟨C, hC, r, hr, h1⟩ := ODP.exists_common h0 hj hc
    exact ⟨C, hC, r, hr, .of_UT hf h1⟩
  · let T : V := upair (opair (Rl V) P) (opair (Rl V) P) ∪
      (opair (Rl V) P ∪ (upair (Rl V) P ∪ (P ∪ (Rl V ∪ Vs omega))))
    have hT : ∀ z, z ∈ T ↔ z = opair (Rl V) P ∨ (z = upair (Rl V) (Rl V) ∨ z = upair (Rl V) P) ∨
        (z = Rl V ∨ z = P) ∨ z ∈ P ∨ z ∈ Rl V ∨ z ∈ Vs (omega : V) := fun z => by
      simp only [T, mem_union, mem_upair, or_self, opair]
    have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_)
      (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
    · rcases (hT z).1 h1 with rfl | (rfl | rfl) | (rfl | rfl) | h | h | h
      · exact hod (.self _)
      · exact hod (hR.upair hR)
      · exact hod (hR.upair hP')
      · exact hod hR
      · exact hod hP'
      · exact ⟨z, h, cstR ∅, cstR_mem empty_mem_omega, .of_opair_right (.of_opair_left (.self _))⟩
      · obtain ⟨C, hC⟩ := h0
        exact ⟨C, hC, z, h, .of_opair_right (.of_opair_right (.self _))⟩
      · exact hod (.of_mem_Vs_omega h)
    · rw [hT] at hy ⊢
      rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy | hy
      · unfold opair at hw; rw [mem_upair] at hw; tauto
      · rw [mem_upair, or_self] at hw; tauto
      · rw [mem_upair] at hw; tauto
      · exact .inr (.inr (.inr (.inr (.inl hw))))
      · exact .inr (.inr (.inr (.inl hw)))
      · exact .inr (.inr (.inr (.inr (.inl (hP y hy w hw)))))
      · exact .inr (.inr (.inr (.inr (.inr (Rl_subset_Vs_omega hy w hw)))))
      · exact .inr (.inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))))

end Family

section Case2

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {ℙ : ForcingNotion V} {φ : (LP 2).BoundedFormula Empty 0} {a : V}

/-- **Definability in the derived model.** Every set in `L(ℝ*, Hom*)` is ordinal definable from
`(ℝ*, Hom*)`, one set in `Hom*` and one real. -/
theorem exists_isOD_homD (hl : IsLimWoodin l) (z : DerivedM G) : ODP (homD G) z := by
  have hjoin : ∀ C, C ∈ homD G → ∀ D, D ∈ homD G → ∃ E, E ∈ homD G ∧ IsOD E C ∧ IsOD E D := fun C hC D hD => by
    obtain ⟨E, hE, rfl, rfl, -⟩ := exists_join_Homstar hl (empty_mem_lim hl.1) (mem_homD.1 hC) (mem_homD.1 hD)
    exact ⟨E, mem_homD.2 hE, .op₁ (F := fun _ E => tsec 0 E) (by prove_up) (.self E),
      .op₁ (F := fun _ E => tsec 1 E) (by prove_up) (.self E)⟩
  refine exists_isOD_of_inL_family (fun C hC => subset_Rl_of_mem_Homstar hl (mem_homD.1 hC)) ?_ hjoin (inL_homD hl z)
  have h0 := empty_mem_lim hl.1
  obtain ⟨K, h⟩ := exists_isRestr G (hl.1.1.mem h0) (hl.1.1.1 _ h0)
  obtain ⟨C, hC, -⟩ := exists_isStar hl h0 h
    (singleton_mem_HomLt (hl.ext (sizeLt_levyCol hl h0) K) (cstR_mem empty_mem_omega))
  exact ⟨C, mem_homD.2 hC⟩

/-! ### The minimal witness is in `Hom_{<l}` -/

namespace GoodD

variable (h : GoodD φ l a)

include h

/-- **Generic absoluteness of the definition of the minimal witness**: the first hypothesis of the
tree production lemma. The derived models of `V` and of a small extension `V[g]` are the same, and
both `V` and `V[g]` define the minimal witness there. -/
theorem absolute (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (g : Generic ℙ) {u : V} (hu : u ∈ Rl V) :
    InDef φ (Rl V) (HomLt l omega) a u ↔
      InDef φ (Rl g.Ext) (HomLt (g.chkEmb l) omega) (g.chkEmb a) (g.chkEmb u) := by
  have hlg := hl.ext hℙ g
  obtain ⟨J, -⟩ := exists_generic (levyCol (g.chkEmb l)) (empty_mem_colP (g.chkEmb l))
  obtain ⟨ℍ, K, H, e, hp⟩ := exists_symPair hl hℙ g J
  rw [(h.claim hl H).2 u hu, ((h.ext hl hℙ g).claim hlg J).2 _ (g.chkEmb.mem_Rl_iff.2 hu)]
  refine (hp.hasDef_iff hl hℙ (fun β hβ => ?_) h.trP).2.1 u
  obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hβ
  obtain ⟨β, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hβ)
  obtain ⟨b, rfl⟩ := g.exists_eq_chk_of_isOrd (J.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hβ))
  exact ⟨b, hp.chk b⟩

/-- **Stationary tower correctness of the definition of the minimal witness**: the second hypothesis
of the tree production lemma. The generic ultrapower `M` of the tower `ℚ_{<δ}` has the reals and the
ordinals of `V[J]`, and by Claim 4 it has the same `Hom_{<l}`. -/
theorem tower (hl : IsLimWoodin l) {δ : V} (hδ : IsWoodin δ) (hδl : δ ∈ l) {hlim : IsLim δ}
    {J : Generic (towerQ δ hlim)} {π : (J.uf (.countable hlim)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hlim) π)
    (d : (J.uf (.countable hlim)).Ult) :
    InDef φ (Rl J.Ext) (HomLt (J.chkEmb l) omega) (J.chkEmb a) (hπ.emb d) ↔
      InDef φ (Rl _) ((J.uf (.countable hlim)).j (HomLt l omega)) ((J.uf (.countable hlim)).j a) d := by
  obtain ⟨h1, h2, h3⟩ := isCollapse_parameter hδ hδl hπ h.left h.right h.real
  have hR := isCollapse_Rl hδ hπ
  have h4 : hπ.emb ((J.uf (.countable hlim)).j (HomLt l omega)) = HomLt (J.chkEmb l) omega := claim7_4_4 hl h hδ hδl hπ
  simp only [InDef, inter_eq_left_of (trA_subset _), inter_eq_left_of (trC_subset _)]
  rw [← h1, ← h2, ← h3, ← h4, ← hR, ← hπ.emb.map_opair, ← hπ.emb.map_opair, ← hπ.emb.map_opair]
  exact inWit_iff hπ.emb hπ.exists_eq_of_isOrd

/-- **The end of Case 2.** The definition of the minimal witness gives a `φ`-witness for `p[T]` in
`Hom_{<l}`. -/
theorem exists_witness (hl : IsLimWoodin l) : ∃ B, B ∈ HomLt l omega ∧ HCSat ![trA a, B] φ ![] := by
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 2 → A) =>
      InDef φ (Rl A) (HomLt (psnd (c 1)) omega) (pfst (c 1)) (c 0) :=
    up_inDef φ (by prove_up) (by prove_up) (by prove_up) (.var _)
  have h1 := mem_HomLt_of_correct hl χ (opair a l) (fun ℙ hℙ G ℚ hℚ H x hx => by
      rw [← hχ ⟨G.Ext⟩, ← hχ ⟨H.Ext⟩]
      change InDef φ _ (HomLt (psnd (G.chkEmb (opair a l))) omega) (pfst (G.chkEmb (opair a l))) x ↔
        InDef φ _ (HomLt (psnd (H.chkEmb (G.chkEmb (opair a l)))) omega) (pfst (H.chkEmb (G.chkEmb (opair a l)))) _
      simp only [EndEmb.map_opair, pfst_opair, psnd_opair]
      exact (h.ext hl hℙ G).absolute (hl.ext hℙ G) hℚ H hx) fun κ hκ => by
    obtain ⟨δ, hδl, hκδ, hδ⟩ := hl.2 κ hκ
    refine ⟨δ, hδl, hκδ, hδ, fun hlim J π hπ d _ => ?_⟩
    rw [← hχ ⟨J.Ext⟩, ← hχ ⟨_⟩]
    have h2 : (J.uf (.countable hlim)).j (opair a l) = opair ((J.uf (.countable hlim)).j a)
        ((J.uf (.countable hlim)).j l) :=
      (up_j_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) (J.uf (.countable hlim))
        ![opair a l, a, l]).2 rfl
    have h3 : HomLt ((J.uf (.countable hlim)).j l) omega = (J.uf (.countable hlim)).j (HomLt l omega) :=
      (up_j_iff (P := fun _ c => HomLt (c 0) omega = c 1) (by prove_up) (J.uf (.countable hlim))
        ![l, HomLt l omega]).2 rfl
    change InDef φ _ (HomLt (psnd (J.chkEmb (opair a l))) omega) (pfst (J.chkEmb (opair a l))) _ ↔
      InDef φ _ (HomLt (psnd ((J.uf (.countable hlim)).j (opair a l))) omega)
        (pfst ((J.uf (.countable hlim)).j (opair a l))) d
    rw [h2]
    simp only [EndEmb.map_opair, pfst_opair, psnd_opair]
    rw [h3]
    exact h.tower hl hδ hδl hπ d
  refine ⟨_, h1, ?_⟩
  obtain ⟨H, -⟩ := exists_generic (levyCol l) (empty_mem_colP l)
  obtain ⟨β, B, hB⟩ := (h.claim hl H).1
  have h2 : sep (Rl V) (fun x => χ.Realize Empty.elim ![x, opair a l]) = B := by
    have h3 : ∀ x, χ.Realize Empty.elim ![x, opair a l] ↔ x ∈ B := fun x => by
      rw [← hχ ⟨V⟩]
      change InDef φ _ (HomLt (psnd (opair a l)) omega) (pfst (opair a l)) x ↔ _
      rw [pfst_opair, psnd_opair]
      exact ⟨fun ⟨_, _, h1, h2⟩ => (h1.unique hB).2 ▸ h2, fun hx => ⟨_, _, hB, hx⟩⟩
    simp only [h3]
    exact SetModel.ext fun x => by rw [mem_sep]; exact and_iff_right_of_imp fun hx => hB.subset x hx
  have h4 := hB.witV
  rw [inter_eq_left_of (trA_subset a)] at h4
  rw [h2]
  exact (witV_iff (trA_subset a) hB.subset).1 h4

end GoodD

/-! ### Case 2 -/

variable {K : Generic (levyCol α)}

/-- **Lemma 7.4, Case 2.** Let `A ∈ Hom_{<l}` of `V[G ↾ α]`, `α < l`. If the derived model has a
`φ`-witness for `A*`, and no model `L(C, ℝ*)`, `C ∈ Hom*`, has one, then `(HC, ∈, A, B) ⊨ φ` in
`V[G ↾ α]` for some `B ∈ Hom_{<l}` of `V[G ↾ α]`. -/
theorem lemma7_4_case2 (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext} {A' : DerivedM G}
    (hA' : IsStar h A A') (hc : Case2 φ A') :
    ∃ B, B ∈ HomLt (K.chkEmb l) (omega : K.Ext) ∧ HCSat ![A, B] φ ![] := by
  have hlO := hl.1.1
  let i : EndEmb (DerivedM G) G.Ext := InL.emb (opair (Rstar G) (Homstar G))
  have hR : i (Rl (DerivedM G)) = Rstar G := coe_Rl_derivedM hl G
  have hX : i (opair (Rl (DerivedM G)) (homD G)) = opair (Rstar G) (Homstar G) :=
    (i.map_opair _ _).trans (congrArg (opair · (Homstar G)) hR)
  have hAR : A' ⊆ Rl (DerivedM G) := by
    refine (subset_iff_of_emb i hR).1 ?_
    obtain ⟨_, _, -, -, h1⟩ := hA'
    change (A' : G.Ext) ⊆ _
    rw [h1]; exact fun x hx => (mem_inter.1 hx).2
  -- the minimal witness, with a set `C ∈ Hom*` and a real as parameters
  obtain ⟨B, hBR, hφ⟩ := hc.wit
  obtain ⟨C, hC, r, hr, hOD⟩ := exists_isOD_homD hl B
  obtain ⟨β', α', ξ, m, h1⟩ := exists_lvDef_of_isOD (inL_homD hl) hOD
  have hd : D1 fun (A : ZModel.{u}) (c : Fin 7 → A) => LvDef (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) :=
    .lvDef (.var _) (.var _) (.var _) (.var _) (.var _) (.var _) (.var _)
  have h2 : LvDef (i (opair (Rl (DerivedM G)) (homD G))) (i (opair (opair (Rl (DerivedM G)) (homD G)) (opair C r)))
      (i β') (i α') (i ξ) (i m) (i B) := (hd.endEmb_iff i ![_, _, β', α', ξ, m, B]).2 h1
  rw [i.map_opair (opair _ _), i.map_opair C, hX] at h2
  have hw : HasWit φ (Rstar G) (A' : G.Ext) (opair (Rstar G) (Homstar G))
      (opair (opair (Rstar G) (Homstar G)) (opair (C : G.Ext) (i r))) :=
    exists_canWit ⟨h2, (subset_iff_of_emb i hR).2 hBR, (hcSat_iff_of_emb i hR hAR hBR).1 hφ⟩
  have hlow : NoLow φ (Rstar G) (Homstar G) (A' : G.Ext) := fun D hD E hi hE h3 => by
    let D' : DerivedM G := ⟨D, (inL_right _ _).mem hD⟩
    let E' : DerivedM G := ⟨E, (InL.opair_mem D'.property (inL_left _ _)).trans hi⟩
    have hE' : E' ⊆ Rl (DerivedM G) := (subset_iff_of_emb i hR).1 hE
    exact hc.not_wit D' E' hD ((inL_derivedM_iff hl).1 hi) hE' ((hcSat_iff_of_emb i hR hAR hE').2 h3)
  have hx₀ : i r ∈ Rstar G := hR ▸ i.mem_iff.2 hr
  obtain ⟨β, hβ, K₁, h₁, Z, S, hS, hCS⟩ := (mem_Homstar hlO G).1 (mem_homD.1 hC)
  obtain ⟨Y, T, hT, rfl, hAT⟩ := hA'
  rw [hCS, hAT] at hw
  rw [hAT] at hlow
  -- a model that contains the trees and the real
  obtain ⟨γ₀, hγ₀, K₀, h₀, x, hx, hxr⟩ := exists_stage hlO hx₀
  rw [hxr] at hw
  obtain ⟨γ₁, hγ₁, hαγ₁, hβγ₁, -, -⟩ := exists_later G hlO hα hβ
  obtain ⟨γ, hγ, hγγ₁, hγ₀γ, K₂, h₂⟩ := exists_later G hlO hγ₁ hγ₀
  have hαγ : α ⊆ γ := fun z hz => hγγ₁ z (hαγ₁ z hz)
  have hβγ : β ⊆ γ := fun z hz => hγγ₁ z (hβγ₁ z hz)
  have hl₂ := hl.ext (sizeLt_levyCol hl hγ) K₂
  let a : K₂.Ext := opair (opair (h.step h₂ hαγ T) (h.step h₂ hαγ Y))
    (opair (opair (h₁.step h₂ hβγ S) (h₁.step h₂ hβγ Z)) (h₀.step h₂ hγ₀γ x))
  have hT₂ := hT.step hl hα hγ h h₂ hαγ
  have hS₂ := hS.step hl hβ hγ h₁ h₂ hβγ
  have ha : TrP a := by
    obtain ⟨_, _, h3⟩ := hT₂
    obtain ⟨_, _, h4⟩ := hS₂
    simpa only [TrP, a, pfst_opair, psnd_opair] using And.intro h3.left h4.left
  have hwG : HasDef φ (Rstar G) (Homstar G) (h₂.emb a) := by
    simp only [HasDef, trA_map, trC_map, ← map_prX]
    simp only [prX, a, pfst_opair, psnd_opair, h.emb_step, h₁.emb_step, h₀.emb_step, projM_omega]
    exact hw
  have hlowG : NoLow φ (Rstar G) (Homstar G) (trA (h₂.emb a) ∩ Rstar G) := by
    simp only [trA_map]
    simp only [a, pfst_opair, psnd_opair, h.emb_step, projM_omega]
    exact hlow
  have hgood : GoodD φ (K₂.chkEmb l) a := by
    obtain ⟨ℍ, M, J, e, hp, he⟩ := h₂.exists_symPair hl hγ
    have hO : ∀ β : M.Ext, IsOrd β → ∃ b, M.chkEmb (G.chkEmb b) = β := fun β hβ => by
      obtain ⟨β, rfl⟩ := M.exists_eq_chk_of_isOrd hβ
      obtain ⟨b, rfl⟩ := G.exists_eq_chk_of_isOrd (M.chkEmb.isOrd_iff.1 hβ)
      exact ⟨b, rfl⟩
    have hO₁ : ∀ β : M.Ext, IsOrd β → ∃ β', M.chkEmb β' = β := fun β hβ => let ⟨b, hb⟩ := hO β hβ; ⟨_, hb⟩
    have hO₂ : ∀ β : M.Ext, IsOrd β → ∃ β', e β' = β := fun β hβ =>
      let ⟨b, hb⟩ := hO β hβ; ⟨_, (hp.chk b).symm.trans hb⟩
    have h3 := ((ha.map h₂.emb).hasDef_iff (φ := φ) (R := Rstar G) (P := Homstar G) M.chkEmb hO₁).2 hwG
    have h4 := ((ha.map h₂.emb).noLow_iff (φ := φ) (R := Rstar G) (P := Homstar G) M.chkEmb hO₁).2 hlowG
    rw [← he, hp.rstar hlO, hp.homstar hl (sizeLt_levyCol hl hγ)] at h3 h4
    have h5 := ((ha.map J.chkEmb).hasDef_iff e hO₂).1 h3
    have h6 := ((ha.map J.chkEmb).noLow_iff e hO₂).1 h4
    refine ⟨by simpa only [a, pfst_opair, psnd_opair] using hT₂, by simpa only [a, pfst_opair, psnd_opair] using hS₂,
      by simpa only [prX, a, psnd_opair] using (h₀.step h₂ hγ₀γ).mem_Rl_iff.2 hx,
      fun J' => (goodD_generic hl₂.1 J J' a).1.1 h5, fun J' => (goodD_generic hl₂.1 J J' a).2.1 h6⟩
  have h3 := hgood.exists_witness hl₂
  simp only [trA, a, pfst_opair, psnd_opair] at h3
  rw [← projM_omega]
  exact h.exists_witness_down hl hα hγ h₂ hαγ hT h3

end Case2

end DerivedModel
