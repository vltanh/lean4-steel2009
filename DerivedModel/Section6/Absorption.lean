module

public import DerivedModel.Basic.UniformEvaluation

/-!
# Absorption of a small extension in a generic extension

* `exists_isImg_of_dense`: suppose that for every condition `p` of `ℙ` some extension by `ℚ`
  contains a `V`-generic filter on `ℙ` with the element `p`. Then every `V`-generic filter on `ℙ`
  belongs to an extension of `V` by `ℚ`.
* `exists_isImg_towerQ`: if `δ` is a Woodin cardinal and `ℙ ∈ V_δ`, then every `V`-generic filter on
  `ℙ` belongs to `V[J]` for some generic filter `J` on the countable tower `ℚ_{<δ}`.
* `exists_quotient_equiv`: if a `V`-generic filter `G` belongs to `V[J]`, then `V[J]` is a generic
  extension of `V[G]`.
* `UP.iff_equiv`: an isomorphism preserves the predicates that one formula defines in all models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- An isomorphism preserves the predicates that one formula defines in all models. -/
theorem UP.iff_equiv {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P)
    {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : W ≃[L] U)
    (c : Fin n → W) : P ⟨U⟩ (fun i => e (c i)) ↔ P ⟨W⟩ c := by
  obtain ⟨φ, hφ⟩ := hP
  exact (hφ ⟨U⟩ _).trans ((realize_equiv e φ c).trans (hφ ⟨W⟩ c).symm)

/-- An isomorphism as an end embedding. -/
def equivEmb {W U : Type u} [L.Structure W] [L.Structure U] (e : W ≃[L] U) : EndEmb W U where
  toFun := e
  mem_iff' _ _ := mem_equiv e
  inj := e.injective
  exists_eq' _ u _ := ⟨e.symm u, (e.apply_symm_apply u).symm⟩

@[simp] theorem equivEmb_apply {W U : Type u} [L.Structure W] [L.Structure U] (e : W ≃[L] U)
    (x : W) : equivEmb e x = e x := rfl

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **The quotient as an extension.** If the `V`-generic filter `G` belongs to `V[J]`, then `V[J]`
is a generic extension of `V[G]`, by a subset of the conditions for `J`. -/
theorem exists_quotient_equiv [Countable V] {ℙ ℚ : ForcingNotion V} {G : Generic ℙ} {J : Generic ℚ}
    {s : J.Ext} (hs : IsImg J.chkEmb G s) :
    ∃ 𝕋 : ForcingNotion G.Ext, 𝕋.P ⊆ G.chkEmb ℚ.P ∧ ∃ (J' : Generic 𝕋) (e : J'.Ext ≃[L] J.Ext),
      (∀ x, e (J'.chkEmb x) = IsImg.emb hs x) ∧ ∀ x, e (J'.chkEmb (G.chkEmb x)) = J.chkEmb x := by
  obtain ⟨𝕋, h𝕋, J', hJ'⟩ := J.exists_quotient G hs
  have hi : IsImg (IsImg.emb hs) J' J.gen := fun u => by
    rw [J.mem_gen]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨G.chkEmb p, (hJ' _).2 ⟨p, hp, rfl⟩, (IsImg.emb_chk hs p).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hJ' q).1 hq
      exact ⟨p, hp, IsImg.emb_chk hs p⟩
  let E := IsImg.emb hi
  have hE : ∀ x, E (J'.chkEmb x) = IsImg.emb hs x := fun x => IsImg.emb_chk hi x
  have hsurj : Function.Surjective E := fun y => by
    obtain ⟨a, rfl⟩ := J.val_surjective y
    refine ⟨J'.val (G.chkEmb a), ?_⟩
    rw [IsImg.emb_val hi, IsImg.emb_chk hs, J.ev_gen]
  refine ⟨𝕋, h𝕋, J', equivOfMem (Equiv.ofBijective E ⟨E.inj, hsurj⟩) fun x y => E.mem_iff, hE,
    fun x => (hE _).trans (IsImg.emb_chk hs x)⟩

/-- The names of the subsets of `A` in extensions by posets with the conditions `P`. -/
noncomputable def sNames (A P : V) : V := repl (power (prod A P)) selN

/-- **Absorption.** Suppose that for every condition `p` of `ℙ` some extension by `ℚ` contains a
`V`-generic filter on `ℙ` with the element `p`. Then every `V`-generic filter on `ℙ` belongs to an
extension of `V` by `ℚ`. -/
theorem exists_isImg_of_dense [Countable V] {ℙ ℚ : ForcingNotion V}
    (h : ∀ p, p ∈ ℙ.P → ∃ (J : Generic ℚ) (H : Generic ℙ) (s : J.Ext), p ∈ H ∧ IsImg J.chkEmb H s)
    (G : Generic ℙ) : ∃ (J : Generic ℚ) (s : J.Ext), IsImg J.chkEmb G s := by
  -- the statement that some set is a filter on `ℚ` in whose extension the given filter is
  have h1 : UP.{u} fun _ (c : Fin 5 → _) => ∃ s, GenIn (c 0) (c 1) (c 2) s ∧
      ∃ a, a ∈ c 3 ∧ c 4 = ev s a := by
    have : UP.{u} fun _ (c : Fin 5 → _) => ∃ s, GenIn (c 0) (c 1) (c 2) s ∧
      ∃ a, a ∈ c 3 ∧ c 4 = ev s a := by unfold GenIn; prove_up
    exact this
  obtain ⟨χ, hχ⟩ := h1
  -- some forcing notion of the extension forces this statement
  have h2 : UP.{u} fun _ (c : Fin 5 → _) => ∃ P R q, IsPoset P R ∧
      Forces P R χ q fun i => chk (c i) := by
    refine .ex (.ex (.ex (.and (by prove_up) (UP.forces χ (.var _) (.var _) (.var _) fun i => ?_))))
    exact UT.chk (.var _)
  let v : Fin 5 → V := ![chk ℚ.P, chk ℚ.R, chk (power ℚ.P), chk (sNames ℙ.P ℚ.P), genN ℙ.P]
  have hv : ∀ H : Generic ℙ, (fun i => H.val (v i)) = ![H.chkEmb ℚ.P, H.chkEmb ℚ.R,
      H.chkEmb (power ℚ.P), H.chkEmb (sNames ℙ.P ℚ.P), H.gen] := fun H => by
    ext i; fin_cases i <;> rfl
  have key : ∃ P R q : G.Ext, IsPoset P R ∧ Forces P R χ q fun i => chk (G.val (v i)) := by
    by_contra hcon
    obtain ⟨p, hp, h3⟩ := h2.not.exists_forced G v hcon
    obtain ⟨J, H, s, hpH, hs⟩ := h p (G.mem_P hp)
    refine h3 H hpH ?_
    obtain ⟨𝕋, -, J', e, he, he'⟩ := exists_quotient_equiv hs
    obtain ⟨t, ht, hst⟩ := IsImg.exists_selN (e := J.chkEmb) (k := J) (x := J.gen) (y := s)
      (A := ℙ.P) (fun u => by rw [J.mem_gen]; rfl)
      (by obtain ⟨a, rfl⟩ := J.val_surjective s; exact ⟨a, (J.ev_gen a).symm⟩)
      (fun u hu => by obtain ⟨q, hq, rfl⟩ := (hs u).1 hu; exact J.chkEmb.mem_iff.2 (H.mem_P hq))
    have h4 : ∃ s : J'.Ext, GenIn (J'.chkEmb (H.chkEmb ℚ.P)) (J'.chkEmb (H.chkEmb ℚ.R))
        (J'.chkEmb (H.chkEmb (power ℚ.P))) s ∧
        ∃ a, a ∈ J'.chkEmb (H.chkEmb (sNames ℙ.P ℚ.P)) ∧ J'.chkEmb H.gen = ev s a := by
      refine ⟨e.symm J.gen, ?_, J'.chkEmb (H.chkEmb (selN t)), ?_, ?_⟩
      · refine ((J'.chkEmb.comp H.chkEmb).genIn_iff (ℚ := ℚ)).2 ⟨J, fun x => ?_⟩
        have h5 : x ∈ e.symm J.gen ↔ e x ∈ J.gen := by
          rw [← mem_equiv e, e.apply_symm_apply]
        rw [h5, J.mem_gen]
        refine exists_congr fun q => and_congr_right fun _ => ?_
        change e x = J.chkEmb q ↔ x = J'.chkEmb (H.chkEmb q)
        rw [← he' q]
        exact e.injective.eq_iff
      · exact J'.chkEmb.mem_iff.2 (H.chkEmb.mem_iff.2 ((mem_repl).2 ⟨t, ht, rfl⟩))
      · refine e.injective ?_
        have h6 : e (ev (e.symm J.gen) (J'.chkEmb (H.chkEmb (selN t)))) =
            ev J.gen (J.chkEmb (selN t)) := by
          have := (equivEmb e).map_ev (e.symm J.gen) (J'.chkEmb (H.chkEmb (selN t)))
          rw [equivEmb_apply, equivEmb_apply, equivEmb_apply, e.apply_symm_apply, he'] at this
          exact this
        rw [h6, he, IsImg.emb_gen hs, hst, J.chkEmb.map_selN]
    obtain ⟨q, hq⟩ := J'.exists_mem
    have h5 : χ.Realize Empty.elim fun i => J'.val (chk (H.val (v i))) := by
      refine (hχ ⟨J'.Ext⟩ _).1 ?_
      have : (fun i => J'.val (chk (H.val (v i)))) = ![J'.chkEmb (H.chkEmb ℚ.P),
          J'.chkEmb (H.chkEmb ℚ.R), J'.chkEmb (H.chkEmb (power ℚ.P)),
          J'.chkEmb (H.chkEmb (sNames ℙ.P ℚ.P)), J'.chkEmb H.gen] := by
        ext i; fin_cases i <;> rfl
      rw [this]; exact h4
    obtain ⟨q, -, h6⟩ := (J'.realize_iff χ _).1 h5
    exact ⟨𝕋.P, 𝕋.R, q, 𝕋.isPoset, h6⟩
  obtain ⟨P, R, q, hPR, hq⟩ := key
  let 𝕋 : ForcingNotion G.Ext := ⟨P, R, hPR⟩
  obtain ⟨T, hT⟩ := exists_generic 𝕋 hq.mem
  have h3 := (hχ ⟨T.Ext⟩ _).2 ((T.realize_iff χ _).2 ⟨q, hT, hq⟩)
  have h4 : (fun i => T.val (chk (G.val (v i)))) = ![T.chkEmb (G.chkEmb ℚ.P),
      T.chkEmb (G.chkEmb ℚ.R), T.chkEmb (G.chkEmb (power ℚ.P)),
      T.chkEmb (G.chkEmb (sNames ℙ.P ℚ.P)), T.chkEmb G.gen] := by
    ext i; fin_cases i <;> rfl
  rw [h4] at h3
  obtain ⟨s, h5, a, ha, h6⟩ := h3
  obtain ⟨J, hJ⟩ := ((T.chkEmb.comp G.chkEmb).genIn_iff (ℚ := ℚ)).1 h5
  obtain ⟨b, -, rfl⟩ := (T.chkEmb.comp G.chkEmb).mem_map.1 ha
  have hJ' : IsImg (T.chkEmb.comp G.chkEmb) J s := hJ
  refine ⟨J, J.val b, ?_⟩
  have h7 : T.chkEmb G.gen = ev s ((T.chkEmb.comp G.chkEmb) b) := h6
  refine IsImg.pull hJ' fun u => ?_
  rw [IsImg.emb_val hJ', ← h7, T.chkEmb.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, rfl⟩ := G.mem_gen.1 hw
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, G.chk_mem_gen.2 hq, rfl⟩

/-- **Absorption in the countable tower.** If `δ` is a Woodin cardinal and `ℙ ∈ V_δ`, then every
`V`-generic filter on `ℙ` belongs to `V[J]` for a generic filter `J` on `ℚ_{<δ}`. -/
theorem exists_isImg_towerQ [Countable V] {δ : V} (hδ : HasStrongEmb δ) (hl : IsLim δ)
    {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs δ) (G : Generic ℙ) :
    ∃ (J : Generic (towerQ δ hl)) (s : J.Ext), IsImg J.chkEmb G s := by
  refine exists_isImg_of_dense (fun p hp => ?_) G
  obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) (towerQ δ hl).isPoset.1.choose_spec
  obtain ⟨s, hps, hs⟩ := exists_genIn (P := J.chkEmb ℙ.P) (R := J.chkEmb ℙ.R)
    (𝒟 := J.chkEmb (power ℙ.P)) (q := J.chkEmb p) (J.chkEmb.isPoset_iff.2 ℙ.isPoset)
    (J.chk_leC_omega hδ hP) (J.chk_leC_omega hδ (power_mem_Vs hl hP)) (J.chkEmb.mem_iff.2 hp)
  obtain ⟨H, hH⟩ := J.chkEmb.genIn_iff.1 hs
  exact ⟨J, H, s, IsImg.mem_iff (e := J.chkEmb) hH |>.1 hps, hH⟩

end DerivedModel
