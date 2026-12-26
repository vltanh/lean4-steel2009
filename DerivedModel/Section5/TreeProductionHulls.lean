module

public import DerivedModel.Basic.UniformEvaluation
public import DerivedModel.Section5.TreeProductionLift
public import SetModel.StationaryTower.WoodinCapturing

/-!
# Countable elementary submodels and generic correctness

* `exists_elementary_of_isStat`: a stationary set of countable sets is captured by a countable
  elementary submodel of the universe with a given parameter, in an elementary extension.
  `exists_countable_elementary` is the version without a stationary set.
* `Correct.holdsAt_iff`, `correct_of_holdsAt_iff`: let `Y` be a countable elementary submodel of the
  universe that contains `κ`, `M`, `σ` and `a`. Then `σ''(Y ∩ M)` is generically correct if and only
  if the truth of `φ(x, a)` in `Y[G]` and in the universe agree, for all generic filters `G` over
  the collapse of `Y` and all reals `x ∈ Y[G]` with a name in `M`.
* `Sub.finSeq_mem`, `Sub.colEmb_nat`, `Sub.colEmb_real`: a countable elementary submodel contains
  the finite sequences of its elements, and its collapse fixes the natural numbers and the reals.
* `ClubCorrect φ a κ M σ F`: condition (1) of Lemma 5.1 of J. R. Steel, *The derived model theorem*,
  with the function `F` as a witness. `UP.correct` and `UP.clubCorrect` say that one formula defines
  generic correctness, and this condition, in all models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

/-- **Countable elementary submodels.** A stationary set `S` of countable sets is captured by a
countable elementary submodel of the universe, with a given parameter, in an elementary
extension. -/
theorem exists_elementary_of_isStat {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {S : V}
    (hS : IsStat S) (hω : ∀ x, x ∈ S → x ≼ᶜ omega) (a : V) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W) (e : V ↪ₑ[L] W)
      (Y : L.ElementarySubstructure W) (y : W), (∀ z, z ∈ y ↔ z ∈ Y) ∧ y ≼ᶜ omega ∧
        y ∩ e (sUnion S) ∈ e S ∧ e a ∈ Y := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  obtain ⟨W, _, _, _, e, Θ, hΘ, hΛΘ, -, hr⟩ :=
    exists_reflecting_extension (isReg_omega (V := V)) (opair S a)
  refine ⟨W, inferInstance, inferInstance, inferInstance, e, ?_⟩
  have h1 : e (opair S a) = opair (e S) (e a) :=
    (UP.map_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) e ![opair S a, S, a]).2 rfl
  have hU : e (sUnion S) = sUnion (e S) :=
    (UP.map_iff (P := fun _ c => c 0 = sUnion (c 1)) (by prove_up) e ![sUnion S, S]).2 rfl
  have hst : IsStat (e S) := (UP.map_iff (P := fun _ c => IsStat (c 0)) (by prove_up) e ![S]).2 hS
  have hSω : ∀ x, x ∈ e S → x ≼ᶜ omega :=
    (UP.map_iff (P := fun _ c => ∀ x, x ∈ c 0 → x ≼ᶜ omega) (by prove_up) e ![S]).2 hω
  rw [h1] at hΛΘ
  obtain ⟨hSΘ, haΘ⟩ := (isTrans_Vs hΘ.1).of_opair_mem hΛΘ
  obtain ⟨Λ, g, hΛ, hcΛ, hB⟩ := exists_isAlg_mem (opair (Vs Θ) (opair (e S) (e a)))
  obtain ⟨hΘΛ, hc1⟩ := (isTrans_Vs hΛ.1).of_opair_mem hcΛ
  obtain ⟨hSΛ, haΛ⟩ := (isTrans_Vs hΛ.1).of_opair_mem hc1
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := W)
  set c := opair (Vs Θ) (opair (e S) (e a)) with hc
  obtain ⟨N, hN, hcN, hNω, hNd⟩ :=
    hst.exists_isElem hB hω₁.smallCard (fun x hx => hω₁.sizeLt_iff.2 (hSω x hx))
      (hB.trans _ (sUnion_mem_Vs hΛ hSΛ)) (S := upair c c)
      (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hcΛ) ⟨c, by simp⟩
      (fins_leC_omega (singleton_mem_fins (X := upair c c) (by simp)))
  have hNsk := isElem_iff.1 hN
  have hcN : c ∈ N := hcN c (by simp)
  have hΘs : SkF (Vs Λ) g c fun _ => Vs Θ := (SkF.fst hB .const).congr fun x _ => by simp [hc]
  refine ⟨hNsk.elementary hB hΘs hr, N ∩ Vs Θ, fun z => ?_, ?_, ?_, ?_⟩
  · rw [mem_inter]; exact (hNsk.mem_elementary hB hΘs hr).symm
  · exact (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans (hω₁.sizeLt_iff.1 hNω)
  · rw [hU]
    rwa [show N ∩ Vs Θ ∩ sUnion (e S) = N ∩ sUnion (e S) from SetModel.ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, isTrans_Vs hΘ.1 _ (sUnion_mem_Vs hΘ hSΘ) _ h.2⟩,
        h.2⟩⟩]
  · have h2 : opair (e S) (e a) ∈ N := by simpa [hc] using hNsk.snd hB hcN
    exact (hNsk.mem_elementary hB hΘs hr).2 ⟨by simpa using hNsk.snd hB h2, haΘ⟩

/-- **Countable elementary submodels.** In an elementary extension, there is a countable elementary
submodel of the universe with a given parameter. -/
theorem exists_countable_elementary {V : Type u} [L.Structure V] [Countable V] [IsZFC V] (a : V) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W) (e : V ↪ₑ[L] W)
      (Y : L.ElementarySubstructure W) (y : W), (∀ z, z ∈ y ↔ z ∈ Y) ∧ y ≼ᶜ omega ∧ e a ∈ Y := by
  obtain ⟨ρ, -, hρ, hω, -⟩ := exists_isAlg_mem (omega : V)
  obtain ⟨-, h1, h2⟩ := mem_condQ.1 (countable_subsets_mem_condQ hρ hω).1
  obtain ⟨W, i1, i2, i3, e, Y, y, h3, h4, -, h5⟩ := exists_elementary_of_isStat h1 h2 a
  exact ⟨W, i1, i2, i3, e, Y, y, h3, h4, h5⟩

section Hull

variable {U : Type u} [L.Structure U] [IsZFC U] {Y : L.ElementarySubstructure U} {y : U}
  (hy : ∀ x, x ∈ y ↔ x ∈ Y) {n : ℕ} {κ M σ a b : Y} (h : HullEmb n κ M σ) (hb : b ∈ M)
  (hba : app σ b = a) {φ : L.BoundedFormula Empty 2}

include h hb hba

/-- The truth in the extension of the collapse of `Y ∩ M` and the truth in the extension of `Y`. -/
theorem rIn_collapse_iff (hφ : IsSigmaF n φ) {ℙ : ForcingNotion Y} (hP : InHk κ ℙ.P) (hR : ℙ.R ∈ M)
    {G : Generic ℙ} {g : U} (hg : IsImg (Sub.colEmb y hy) G g) {τ : Y} (hτ : τ ∈ M)
    (hx : G.val τ ∈ Rl G.Ext) :
    RIn (repl (Sub.colEmb y hy M) (ev g)) φ ![hg.emb (G.val τ), Sub.colEmb y hy b] ↔
      HoldsAt φ (G.val τ) (G.chkEmb a) := by
  have h1 : hg.emb (G.sExt M) = repl (Sub.colEmb y hy M) (ev g) := SetModel.ext fun z => by
    rw [hg.emb.mem_map, mem_repl]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, hc, rfl⟩ := G.mem_sExt.1 hw
      exact ⟨_, (Sub.colEmb y hy).mem_iff.2 hc, hg.emb_val c⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (Sub.colEmb y hy).mem_map.1 hd
      exact ⟨_, G.mem_sExt.2 ⟨c, hc, rfl⟩, (hg.emb_val c).symm⟩
  have h2 := h.rIn_iff G hP hR hφ hτ hx hb
  rw [hba, ← hg.emb.rIn_iff, h1] at h2
  rw [← h2]
  refine iff_of_eq (congrArg _ ?_)
  funext i; fin_cases i
  · rfl
  · exact (hg.emb_chk b).symm

omit h hb hba in
theorem app_coe (w : Y) : app (σ : U) (w : U) = (app σ w : Y) :=
  ((UP.map_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) (Sub.inc Y)
    ![app σ w, σ, w]).2 rfl).symm

omit h hb hba in
include hy in
/-- The elements of the image of `Y ∩ M` under `σ`. -/
theorem mem_hullImage {u : U} : u ∈ repl (y ∩ (M : U)) (app (σ : U)) ↔
    ∃ w : Y, w ∈ M ∧ u = app (σ : U) w := by
  rw [mem_repl]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    exact ⟨⟨z, (hy z).1 h1⟩, Sub.coe_mem.1 h2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, mem_inter.2 ⟨(hy _).2 w.property, Sub.coe_mem.2 hw⟩, rfl⟩

omit hb hba in
/-- The image of `Y ∩ M` under `σ` has the same collapse as `M` in `Y`. -/
theorem exists_hullCollapse : ∃ c : U,
    IsFunc c (repl (y ∩ (M : U)) (app (σ : U))) (Sub.colEmb y hy M) ∧
      ∀ w : Y, w ∈ M → app c (app (σ : U) w) = Sub.colEmb y hy w := by
  have hU : HullEmb n (κ : U) (M : U) (σ : U) := (HullEmb.map_iff (Sub.inc Y)).2 h
  have hX := fun {u} => mem_hullImage hy (M := M) (σ := σ) (u := u)
  have hc : ∀ w : Y, w ∈ M → app (lam (repl (y ∩ (M : U)) (app (σ : U))) fun u =>
      col y (sUnion (sep (y ∩ (M : U)) fun z => app (σ : U) z = u))) (app (σ : U) w) =
        Sub.colEmb y hy w := fun w hw => by
    rw [app_lam (hX.2 ⟨w, hw, rfl⟩)]
    refine congrArg (col y) (SetModel.ext fun z => ?_)
    rw [mem_sUnion]
    constructor
    · rintro ⟨v, hv, hz⟩
      obtain ⟨hv, h1⟩ := (mem_sep).1 hv
      rwa [← hU.elem.inj (mem_inter.1 hv).2 (Sub.coe_mem.2 hw) h1]
    · exact fun hz => ⟨w, (mem_sep).2 ⟨mem_inter.2 ⟨(hy _).2 w.property, Sub.coe_mem.2 hw⟩, rfl⟩, hz⟩
  refine ⟨_, (isFn_lam _).isFunc fun u hu => ?_, hc⟩
  obtain ⟨w, hw, rfl⟩ := hX.1 hu
  rw [hc w hw]; exact (Sub.colEmb y hy).mem_iff.2 hw

/-- **Generically correct hulls.** Let `Y` be an elementary submodel of the universe `U` that
contains `κ`, `M`, `σ` and `a`. If the image under `σ` of `Y ∩ M` is generically correct, then
the truth of `φ(x, a)` in `Y[G]` and in `U` agree, for all generic filters `G ∈ U` over the
collapse of `Y` and all reals `x` of `Y[G]` with a name in `M`. -/
theorem Correct.holdsAt_iff (hcor : Correct φ (a : U) (κ : U) (repl (y ∩ (M : U)) (app (σ : U))))
    (hφ : IsSigmaF n φ) {ℙ : ForcingNotion Y} (hP : InHk κ ℙ.P) (hR : ℙ.R ∈ M) {G : Generic ℙ} {g : U}
    (hg : IsImg (Sub.colEmb y hy) G g) {τ : Y} (hτ : τ ∈ M) (hx : G.val τ ∈ Rl G.Ext) :
    HoldsAt φ (G.val τ) (G.chkEmb a) ↔ HoldsAt φ (hg.emb (G.val τ)) (a : U) := by
  have hU : HullEmb n (κ : U) (M : U) (σ : U) := (HullEmb.map_iff (Sub.inc Y)).2 h
  have hX := fun {u} => mem_hullImage hy (M := M) (σ := σ) (u := u)
  have hcoe : ∀ {z}, z ∈ y ∩ (M : U) ↔ ∃ w : Y, w ∈ M ∧ z = w := fun {z} => by
    rw [mem_inter, hy]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨z, h1⟩, Sub.coe_mem.1 h2, rfl⟩,
      fun ⟨w, h1, h2⟩ => h2 ▸ ⟨w.property, Sub.coe_mem.2 h1⟩⟩
  have hσκ : app (σ : U) (κ : U) = κ := hU.app_κ
  have hσb : app (σ : U) (b : U) = a := by rw [app_coe, hba]
  have hσm : ∀ {v w : Y}, v ∈ M → w ∈ M → (app (σ : U) v ∈ app (σ : U) w ↔ v ∈ w) :=
    fun {v w} hv hw => (hU.elem.mem_app_iff (Sub.coe_mem.2 hv) (Sub.coe_mem.2 hw)).trans Sub.coe_mem
  obtain ⟨-, -, -, N, c, hN, hc, hcs, hcm, hcor⟩ := hcor
  set e := Sub.colEmb y hy with he
  -- the collapse is the collapse of `Y`
  have h1 : ∀ w : Y, w ∈ M → app c (app (σ : U) w) = e w := by
    have h2 : ∀ z : U, ∀ w : Y, z = w → w ∈ M → app c (app (σ : U) z) = col y z := by
      intro z
      refine mem_induction (P := fun z => z ∈ y ∩ (M : U) → app c (app (σ : U) z) = col y z)
        (by prove_def) (fun z ih hz => ?_) z |> fun h3 w hw hwM => h3 (hcoe.2 ⟨w, hwM, hw⟩)
      obtain ⟨w, hw, rfl⟩ := hcoe.1 hz
      have hwX := hX.2 ⟨w, hw, rfl⟩
      refine SetModel.ext fun v => ?_
      rw [mem_col]
      constructor
      · intro hv
        obtain ⟨x, hx, rfl⟩ := hcs v (hN _ (hc.app_mem hwX) v hv)
        obtain ⟨x, hxM, rfl⟩ := hX.1 hx
        have h4 : x ∈ w := (hσm hxM hw).1 ((hcm _ _ hx hwX).2 hv)
        exact ⟨x, Sub.coe_mem.2 h4, (hy _).2 x.property,
          ih _ (Sub.coe_mem.2 h4) (hcoe.2 ⟨x, hxM, rfl⟩)⟩
      · rintro ⟨x, hxw, hxy, rfl⟩
        obtain ⟨x, rfl⟩ : ∃ x' : Y, x = x' := ⟨⟨x, (hy x).1 hxy⟩, rfl⟩
        have h4 : x ∈ w := Sub.coe_mem.1 hxw
        have hxM : x ∈ M := h.trans w hw x h4
        rw [← ih _ hxw (hcoe.2 ⟨x, hxM, rfl⟩)]
        exact (hcm _ _ (hX.2 ⟨x, hxM, rfl⟩) hwX).1 ((hσm hxM hw).2 h4)
    exact fun w hw => h2 _ w rfl hw
  have hNe : N = e M := SetModel.ext fun z => by
    rw [e.mem_map]
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := hcs z hz
      obtain ⟨w, hw, rfl⟩ := hX.1 hx
      exact ⟨w, hw, h1 w hw⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← h1 w hw]; exact hc.app_mem (hX.2 ⟨w, hw, rfl⟩)
  subst hNe
  have hPM := h.hk _ hP
  obtain ⟨f, α, hf, hα, hfi⟩ := h.exists_inj (h.hk _ (show InHk κ (tc ℙ.P) by
    unfold InHk; exact .mono (leC_of_subset (tc_subset (isTrans_tc _) (Subset.refl _))) hP)) hP
  have h2 := hcor (e ℙ.P) (e ℙ.R) g
    (by rw [← e.map_opair]; exact e.mem_iff.2 (h.app_opair hPM hR).1) (e.isPoset_iff.2 ℙ.isPoset)
    ⟨e f, e α, e.mem_iff.2 hf, by rw [← hσκ, h1 κ h.mem]; exact e.mem_iff.2 hα, by
      rw [← e.map_tc]; exact e.isInj_iff.2 hfi⟩
    ⟨fun u hu => by obtain ⟨q, hq, rfl⟩ := (hg u).1 hu; exact e.mem_iff.2 (G.mem_P hq),
      fun p q hp hpq => by
        obtain ⟨p, hp', rfl⟩ := (hg p).1 hp
        obtain ⟨q, -, rfl⟩ := e.mem_map.1 hpq.2.1
        exact (hg _).2 ⟨q, G.up hp' (e.le_iff.1 hpq), rfl⟩,
      fun p q hp hq => by
        obtain ⟨p, hp', rfl⟩ := (hg p).1 hp
        obtain ⟨q, hq', rfl⟩ := (hg q).1 hq
        obtain ⟨r, hr, h3, h4⟩ := G.dir hp' hq'
        exact ⟨e r, (hg _).2 ⟨r, hr, rfl⟩, e.le_iff.2 h3, e.le_iff.2 h4⟩,
      fun D hD hd => by
        obtain ⟨D, -, rfl⟩ := e.mem_map.1 hD
        obtain ⟨d, hdD, hdG⟩ := G.meets D fun p hp => by
          obtain ⟨d, hd', h3⟩ := hd (e p) (e.mem_iff.2 hp)
          obtain ⟨d, hd'', rfl⟩ := e.mem_map.1 hd'
          exact ⟨d, hd'', e.le_iff.1 h3⟩
        exact ⟨e d, e.mem_iff.2 hdD, (hg _).2 ⟨d, hdG, rfl⟩⟩⟩
    (hg.emb (G.val τ)) (mem_Rl.2 (hg.emb.isReal_iff.2 (mem_Rl.1 hx)))
    ((mem_repl).2 ⟨e τ, e.mem_iff.2 hτ, hg.emb_val τ⟩)
  rw [show app c (a : U) = e b by rw [← hσb, h1 b hb] ] at h2
  exact (rIn_collapse_iff hy h hb hba hφ hP hR hg hτ hx).symm.trans h2

/-- The image under `σ` of `Y ∩ M` is generically correct if the truth of `φ(x, a)` in `Y[G]` and in
the universe agree, for all generic filters over the collapse of `Y` and all reals with a name in
`M`. -/
theorem correct_of_holdsAt_iff (hyω : y ≼ᶜ omega) (hφ : IsSigmaF n φ)
    (H : ∀ (ℙ : ForcingNotion Y), InHk κ ℙ.P → ℙ.R ∈ M → ∀ (G : Generic ℙ) (g : U)
      (hg : IsImg (Sub.colEmb y hy) G g) (τ : Y), τ ∈ M → G.val τ ∈ Rl G.Ext →
        (HoldsAt φ (G.val τ) (G.chkEmb a) ↔ HoldsAt φ (hg.emb (G.val τ)) (a : U))) :
    Correct φ (a : U) (κ : U) (repl (y ∩ (M : U)) (app (σ : U))) := by
  have hU : HullEmb n (κ : U) (M : U) (σ : U) := (HullEmb.map_iff (Sub.inc Y)).2 h
  have hX := fun {u} => mem_hullImage hy (M := M) (σ := σ) (u := u)
  have hσκ : app (σ : U) (κ : U) = κ := hU.app_κ
  have hσb : app (σ : U) (b : U) = a := by rw [app_coe, hba]
  have hσm : ∀ {v w : Y}, v ∈ M → w ∈ M → (app (σ : U) v ∈ app (σ : U) w ↔ v ∈ w) :=
    fun {v w} hv hw => (hU.elem.mem_app_iff (Sub.coe_mem.2 hv) (Sub.coe_mem.2 hw)).trans Sub.coe_mem
  obtain ⟨c, hcf, hc⟩ := exists_hullCollapse hy h
  set e := Sub.colEmb y hy with he
  have h0 : y ∩ (M : U) ≼ᶜ omega := (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hyω
  have hd : DT fun c : Fin 1 → U => app (σ : U) (c 0) := by prove_def
  have h1 : repl (y ∩ (M : U)) (app (σ : U)) ≼ᶜ omega :=
    (repl_leC_of_leC_ord isOrd_omega h0 hd).trans h0
  have h2 : (κ : U) ∈ repl (y ∩ (M : U)) (app (σ : U)) := hX.2 ⟨κ, h.mem, hσκ.symm⟩
  have h3 : (a : U) ∈ repl (y ∩ (M : U)) (app (σ : U)) := hX.2 ⟨b, hb, hσb.symm⟩
  have h4 : IsTrans (e M) := e.isTrans_iff.2 h.trans
  refine ⟨h1, h2, h3, e M, c, h4, hcf, fun z hz => ?_, fun u v hu hv => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hz
    exact ⟨_, hX.2 ⟨w, hw, rfl⟩, hc w hw⟩
  · obtain ⟨w, hw, rfl⟩ := hX.1 hu
    obtain ⟨v, hv', rfl⟩ := hX.1 hv
    rw [hc w hw, hc v hv', hσm hw hv', e.mem_iff]
  · rintro P R g hPR hpo ⟨f, α, hf, hα, hfi⟩ ⟨hg1, hg2, hg3, hg4⟩ x hxR hx
    obtain ⟨q, hq, h1⟩ := e.mem_map.1 hPR
    obtain ⟨P, R, rfl, rfl, rfl⟩ := e.opair_eq h1.symm
    obtain ⟨hPM, hRM⟩ := h.trans.of_opair_mem hq
    obtain ⟨f, hf, rfl⟩ := e.mem_map.1 hf
    rw [← hσκ, hc κ h.mem] at hα
    obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    rw [← e.map_tc, e.isInj_iff] at hfi
    have hP : InHk κ P := ⟨α, hα', f, hfi⟩
    obtain ⟨ℙ, rfl, rfl⟩ : ∃ ℙ : ForcingNotion Y, ℙ.P = P ∧ ℙ.R = R :=
      ⟨⟨P, R, e.isPoset_iff.1 hpo⟩, rfl, rfl⟩
    let G : Generic ℙ := {
      carrier := {p | e p ∈ g}
      mem_P := fun {p} hp => e.mem_iff.1 (hg1 _ hp)
      up := fun {p q} hp hpq => hg2 _ _ hp (e.le_iff.2 hpq)
      dir := fun {p q} hp hq => by
        obtain ⟨r, hr, h1, h2⟩ := hg3 _ _ hp hq
        obtain ⟨r, -, rfl⟩ := e.mem_map.1 h1.1
        exact ⟨r, hr, e.le_iff.1 h1, e.le_iff.1 h2⟩
      meets := fun D hD => by
        have h2 : D ∩ ℙ.P ∈ M := h.mem_of_subset hPM
          (.mono (leC_of_subset (subset_tc ℙ.P)) hP) fun z hz => (mem_inter.1 hz).2
        obtain ⟨d, hd, hdg⟩ := hg4 (e (D ∩ ℙ.P)) (e.mem_iff.2 h2) fun p hp => by
          obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
          obtain ⟨d, hd, h3⟩ := hD p hp'
          exact ⟨e d, e.mem_iff.2 (mem_inter.2 ⟨hd, h3.1⟩), e.le_iff.2 h3⟩
        obtain ⟨d, hd', rfl⟩ := e.mem_map.1 hd
        exact ⟨d, (mem_inter.1 hd').1, hdg⟩ }
    have hg : IsImg e G g := fun u => by
      constructor
      · intro hu
        obtain ⟨p, -, rfl⟩ := e.mem_map.1 (hg1 u hu)
        exact ⟨p, hu, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact hp
    obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hx
    obtain ⟨τ, hτ, rfl⟩ := e.mem_map.1 ht
    rw [← hg.emb_val τ] at hxR ⊢
    have hx' : G.val τ ∈ Rl G.Ext := mem_Rl.2 (hg.emb.isReal_iff.1 (mem_Rl.1 hxR))
    rw [show app c (a : U) = e b by rw [← hσb, hc b hb] ]
    have h5 := rIn_collapse_iff hy h hb hba hφ (G := G) hP hRM hg hτ hx'
    have h6 := H ℙ hP hRM G g hg τ hτ hx'
    exact h5.trans h6

end Hull

section Submodel

variable {U : Type u} [L.Structure U] [IsZFC U] {Y : L.ElementarySubstructure U} {y : U}

/-- The components of a pair in an elementary submodel. -/
theorem Sub.of_opair_mem {u v : U} (h : opair u v ∈ Y) : u ∈ Y ∧ v ∈ Y :=
  ⟨by simpa using Sub.mem_of₁ (M := Y) (F := pfst) (F' := pfst) (by unfold pfst; prove_same) h,
    by simpa using Sub.mem_of₁ (M := Y) (F := psnd) (F' := psnd) (by unfold psnd; prove_same) h⟩

/-- The collapse of an elementary submodel fixes the natural numbers. -/
theorem Sub.colEmb_nat (hy : ∀ x, x ∈ y ↔ x ∈ Y) {k : Y} (hk : (k : U) ∈ (omega : U)) :
    Sub.colEmb y hy k = k :=
  col_eq_self isOrd_omega.1 (fun x hx => (hy x).2 (Sub.nat_mem hx hy)) (isOrd_omega.1 _ hk)

/-- The finite sequences of elements of a subset of an elementary submodel belong to it. -/
theorem Sub.finSeq_mem (hy : ∀ x, x ∈ y ↔ x ∈ Y) {X s : U} (hX : X ⊆ y) (hs : s ∈ FinSeq X) :
    s ∈ Y := by
  rw [← hy]
  refine FinSeq_induction (M := X) (Q := fun s => s ∈ y) ((hy _).2 Sub.empty_mem)
    (fun s x hx ih => (hy _).2 ?_) hs
  exact Sub.mem_of₂ (F := snoc) (F' := snoc) (by unfold snoc; prove_same) ((hy _).1 ih)
    ((hy _).1 (hX x hx))

/-- The collapse of an elementary submodel fixes the reals. -/
theorem Sub.colEmb_real (hy : ∀ x, x ∈ y ↔ x ∈ Y) {x : Y} (hx : IsFunc x omega omega) :
    Sub.colEmb y hy x = x := by
  set e := Sub.colEmb y hy with he
  have hup : ∀ {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (_ : UP P) (c : Fin m → Y),
      P ⟨U⟩ (fun i => (c i : U)) ↔ P ⟨Y⟩ c := fun hP c => hP.map_iff (Sub.inc Y) c
  have hnat : ∀ {k : Y}, k ∈ (omega : Y) → e k = k := fun {k} hk =>
    Sub.colEmb_nat hy ((hup (P := fun _ c => c 0 ∈ omega) (by prove_up) ![k]).2 hk)
  have h1 : IsFunc (x : U) omega omega :=
    (hup (P := fun _ c => IsFunc (c 0) omega omega) (by prove_up) ![x]).2 hx
  refine (e.isReal_iff.2 hx).ext h1 fun k hk => ?_
  obtain ⟨k, rfl⟩ : ∃ l : Y, k = l := ⟨⟨k, Sub.nat_mem hk hy⟩, rfl⟩
  have hk' : k ∈ (omega : Y) := (hup (P := fun _ c => c 0 ∈ omega) (by prove_up) ![k]).1 hk
  conv_lhs => rw [← hnat hk', ← e.map_app, hnat (hx.app_mem hk')]
  exact (hup (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) ![app x k, x, k]).2 rfl

end Submodel

section Uniform

/-- One formula defines the truth of `φ` in a transitive set, at two points. -/
@[defnu] theorem UP.rIn_pair (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => RIn (f A c) φ ![g A c, h A c] :=
  (UP.rIn φ (v := ![g, h]) hf fun i => by fin_cases i <;> assumption).congr fun A c =>
    iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))

/-- One formula defines the truth of `φ` in all models, at two points. -/
@[defnu] theorem UP.realize_pair (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => φ.Realize Empty.elim ![f A c, g A c] :=
  (UP.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩ (t := ![f, g])
    fun i => by fin_cases i <;> assumption).congr fun A c =>
      iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))

/-- One formula defines generic correctness in all models. -/
@[defnu] theorem UP.correct (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => Correct φ (f A c) (g A c) (h A c) := by
  unfold DerivedModel.Correct DerivedModel.IsGenOver
  prove_up

/-- Closure of a hull under the function `F` gives generic correctness. -/
def ClubCorrect {V : Type u} [L.Structure V] [IsZF V] (φ : L.BoundedFormula Empty 2)
    (a κ M σ F : V) : Prop :=
  IsFunc F (FinSeq M) M ∧ ∀ X, X ⊆ M → X ≼ᶜ omega → κ ∈ X → (∃ b, b ∈ X ∧ app σ b = a) →
    (∀ s, s ∈ FinSeq X → app F s ∈ X) → Correct φ a κ (repl X (app σ))

@[defnu] theorem UP.clubCorrect (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃)
    (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => ClubCorrect φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.ClubCorrect; prove_up

end Uniform

end DerivedModel
