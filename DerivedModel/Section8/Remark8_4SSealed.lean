module

public import DerivedModel.Section4.StrongIter
public import DerivedModel.Section7.Lemma7_4Case2
public import DerivedModel.Section8.Remark8_4SDefs
public import DerivedModel.Section8.Theorem8_1Level

/-!
# Sealing in isomorphic models and in small extensions

Let `N` be a countable model of ZFC and let `l` be a limit of Woodin cardinals.

* `SealedTow l`: the embeddings by the countable towers of `N` at the Woodin cardinals below `l`
  send `Hom_{<l}` to `Hom_{<l}` of the extension by the tower. `SealedTow.map`: this is invariant
  under isomorphisms.
* `SealedLt.tow`, `SealedLt.ext`: if `Hom_{<l}` is sealed, then `SealedTow` holds in `N`, and
  `Hom_{<l}` is sealed in the extensions of `N` by forcing notions of size less than `l`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Definition 30.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Sealing in isomorphic models and in small extensions -/

section Transport

variable {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B]

/-- The embeddings by the countable towers at the Woodin cardinals below `l` send `Hom_{<l}` to
`Hom_{<l}` of the extension by the tower. -/
def SealedTow (l : A) : Prop :=
  ∀ (δ : A) (hδ : IsLim δ), IsWoodin δ → δ ∈ l → ∀ (J : Generic (towerQ δ hδ)) (π : (J.uf (.countable hδ)).Ult → J.Ext),
    J.IsCollapse (.countable hδ) π → towJ J π (HomLt l omega) = HomLt (J.chkEmb l) omega

/-- A generic filter over an isomorphic model gives a generic filter, and the extensions are
isomorphic. -/
theorem exists_generic_of_map (e : EndEmb A B) (he : Function.Surjective e) {ℙ : ForcingNotion A}
    {ℙ' : ForcingNotion B} (h : ℙ' = e.mapF ℙ) (K : Generic ℙ') :
    ∃ (G : Generic ℙ) (E : EndEmb G.Ext K.Ext), (∀ p, p ∈ G ↔ e p ∈ K) ∧ Function.Surjective E ∧
      ∀ x, E (G.chkEmb x) = K.chkEmb (e x) := by
  subst h
  obtain ⟨E, -, hE⟩ := K.exists_pullExt e
  refine ⟨K.pull e, E, fun p => Iff.rfl, Generic.surjective_of E (fun x => ?_) ⟨(K.pull e).gen, ?_⟩, hE⟩
  · obtain ⟨y, rfl⟩ := he x
    exact ⟨_, hE y⟩
  · refine E.eq_of fun u => ?_
    rw [K.mem_gen]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨p, rfl⟩ := he p
      exact ⟨_, (K.pull e).chk_mem_gen.2 hp, (hE p).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (K.pull e).mem_gen.1 hw
      exact ⟨e p, hp, hE p⟩

/-- **Sealing in isomorphic models.** -/
theorem SealedTow.map (e : EndEmb A B) (he : Function.Surjective e) {l : A} (h : SealedTow l) : SealedTow (e l) := by
  intro δ' hδ' hW hδl J' π' hπ'
  obtain ⟨δ, rfl⟩ := he δ'
  have hδ : IsLim δ := e.isLim_iff.1 hδ'
  have hW' : IsWoodin δ := (e.uP_iff he UP.isWoodin ![δ]).1 hW
  have hF : towerQ (e δ) hδ' = e.mapF (towerQ δ hδ) := by
    have h1 : e (condQ δ) = condQ (e δ) :=
      e.uT_eq he (f := fun _ c => condQ (c 0)) (by unfold condQ; prove_up) ![δ]
    have h2 : e (towerRel (condQ δ)) = towerRel (condQ (e δ)) :=
      e.uT_eq he (f := fun _ c => towerRel (condQ (c 0))) (by unfold towerRel condQ; prove_up) ![δ]
    unfold towerQ EndEmb.mapF
    congr 1
    · exact h1.symm
    · exact h2.symm
  obtain ⟨J, E, hJ, hE, hEx⟩ := exists_generic_of_map e he hF J'
  -- the collapse on the functions of the first model
  have hfn : ∀ {f}, IsFnOn J.carrier f ↔ IsFnOn J'.carrier (e f) := fun {f} => by
    constructor
    · rintro ⟨a, ha, hf⟩
      exact ⟨e a, (hJ a).1 ha, e.isFn_iff.2 hf⟩
    · rintro ⟨a, ha, hf⟩
      obtain ⟨a, rfl⟩ := he a
      exact ⟨a, (hJ a).2 ha, e.isFn_iff.1 hf⟩
  classical
  let π₁ : B → J'.Ext := fun f => if hf : IsFnOn J'.carrier f then π' (ucls J' (.countable hδ') hf) else ∅
  have hπ₁ : ∀ f (hf : IsFnOn J'.carrier f), π₁ f = π' (ucls J' (.countable hδ') hf) := fun f hf => dite_eq_left hf
  have hU := hπ'.isUltMap (W := J'.Ext) (i := J'.chkEmb) (.refl L _) (fun _ => rfl) (π := π₁) hπ₁
  have hU' : IsUltMap J.carrier (fun x => J'.chkEmb (e x)) fun f => π₁ (e f) := by
    refine ⟨fun f g hf hg => ?_, fun f g hf hg => ?_, fun f hf z hz => ?_, fun S => ?_⟩
    · rw [hU.mem_iff _ _ (hfn.1 hf) (hfn.1 hg)]
      have h1 : ∀ c, (Pr (e c) (dom (e f)) ∧ Pr (e c) (dom (e g)) ∧ ∀ x, x ∈ e c →
          app (e f) (x ∩ sUnion (dom (e f))) ∈ app (e g) (x ∩ sUnion (dom (e g)))) ↔
          (Pr c (dom f) ∧ Pr c (dom g) ∧ ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈ app g (x ∩ sUnion (dom g))) :=
        fun c => e.uP_iff he (P := fun _ c => Pr (c 0) (dom (c 1)) ∧ Pr (c 0) (dom (c 2)) ∧ ∀ x, x ∈ c 0 →
          app (c 1) (x ∩ sUnion (dom (c 1))) ∈ app (c 2) (x ∩ sUnion (dom (c 2)))) (by unfold Pr; prove_up) ![c, f, g]
      constructor
      · rintro ⟨c, hc, h2⟩
        obtain ⟨c, rfl⟩ := he c
        exact ⟨c, (hJ c).2 hc, (h1 c).1 h2⟩
      · rintro ⟨c, hc, h2⟩
        exact ⟨e c, (hJ c).1 hc, (h1 c).2 h2⟩
    · rw [hU.eq_iff _ _ (hfn.1 hf) (hfn.1 hg)]
      have h1 : ∀ c, (Pr (e c) (dom (e f)) ∧ Pr (e c) (dom (e g)) ∧ ∀ x, x ∈ e c →
          app (e f) (x ∩ sUnion (dom (e f))) = app (e g) (x ∩ sUnion (dom (e g)))) ↔
          (Pr c (dom f) ∧ Pr c (dom g) ∧ ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) = app g (x ∩ sUnion (dom g))) :=
        fun c => e.uP_iff he (P := fun _ c => Pr (c 0) (dom (c 1)) ∧ Pr (c 0) (dom (c 2)) ∧ ∀ x, x ∈ c 0 →
          app (c 1) (x ∩ sUnion (dom (c 1))) = app (c 2) (x ∩ sUnion (dom (c 2)))) (by unfold Pr; prove_up) ![c, f, g]
      constructor
      · rintro ⟨c, hc, h2⟩
        obtain ⟨c, rfl⟩ := he c
        exact ⟨c, (hJ c).2 hc, (h1 c).1 h2⟩
      · rintro ⟨c, hc, h2⟩
        exact ⟨e c, (hJ c).1 hc, (h1 c).2 h2⟩
    · obtain ⟨g, hg, h1⟩ := hU.trans _ (hfn.1 hf) z hz
      obtain ⟨g, rfl⟩ := he g
      exact ⟨g, hfn.2 hg, h1⟩
    · obtain ⟨g, hg⟩ := hU.amenable (e S)
      exact ⟨g, fun f hf hfS y => hg _ (hfn.1 hf) (e.mem_iff.2 hfS) y⟩
  obtain ⟨ρ, hρ, h1⟩ := hU'.exists_isCollapse (hℙ := .countable hδ) (E.equivOf hE) hEx
  -- the values of the two embeddings
  have h2 : ∀ x, E (towJ J ρ x) = towJ J' π' (e x) := fun x => by
    obtain ⟨a, ha⟩ := J.exists_mem
    obtain ⟨h3, h4⟩ := ucls_const (hℙ := .countable hδ) (x := x) ha
    obtain ⟨h5, h6⟩ := ucls_const (hℙ := .countable hδ') (x := e x) ((hJ a).1 ha)
    have h7 : e (lam a fun _ => x) = lam (e a) fun _ => e x :=
      e.uT_eq he (f := fun _ c => lam (c 0) fun _ => c 1) (by prove_up) ![a, x]
    have h8 := h1 _ h3
    simp only [h7] at h8
    rw [hπ₁ _ h5, h6, h4] at h8
    exact h8.symm
  have h3 : e (HomLt l omega) = HomLt (e l) omega :=
    e.uT_eq he (f := fun _ c => HomLt (c 0) omega) (by prove_up) ![l]
  have h4 : E (HomLt (J.chkEmb l) omega) = HomLt (E (J.chkEmb l)) omega :=
    E.uT_eq hE (f := fun _ c => HomLt (c 0) omega) (by prove_up) ![J.chkEmb l]
  rw [← h3, ← h2, h δ hδ hW' (e.mem_iff.1 hδl) J ρ hρ, h4, hEx]

end Transport

section Small

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l : N}

omit [Countable N] in
/-- An extension by a forcing notion of size less than `l` is an extension by a forcing notion in
`V_l`. -/
theorem exists_copy_mem_Vs (hl : IsLim l) {ℙ : ForcingNotion N} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) :
    ∃ (ℙ' : ForcingNotion N) (G' : Generic ℙ') (e : G'.Ext ≃[L] G.Ext), ℙ'.P ∈ Vs l ∧
      ∀ x, e (G'.chkEmb x) = G.chkEmb x := by
  obtain ⟨α, hα, h1⟩ := hℙ
  obtain ⟨ℙ', G', e, h2, -, he⟩ := exists_small_copy h1 G
  exact ⟨ℙ', G', e, isTrans_mem_Vs hl h2 (ord_mem_Vs hl hα), he⟩

omit [Countable N] in
theorem SealedLt.tow_ext (hl : IsLim l) (hs : SealedLt l) {ℙ : ForcingNotion N} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) :
    SealedTow (G.chkEmb l) := by
  obtain ⟨ℙ', G', e, h1, he⟩ := exists_copy_mem_Vs hl hℙ G
  rw [← he]
  exact SealedTow.map (equivEmb e) e.surjective (hs ℙ' h1 G')

omit [Countable N] in
/-- If `Hom_{<l}` is sealed, then the embeddings by the countable towers of `N` send `Hom_{<l}` to
`Hom_{<l}`. -/
theorem SealedLt.tow (hl : IsLim l) (hs : SealedLt l) : SealedTow l := by
  obtain ⟨ℙ, G, e, hP, he⟩ := exists_trivial_generic (V := N)
  have h1 : ℙ.P ∈ Vs l := hP ▸ one_mem_Vs hl
  rw [← he l]
  exact SealedTow.map (equivEmb e) e.surjective (hs ℙ h1 G)

omit [Countable N] in
/-- **Sealing in isomorphic models**, for all small extensions. -/
theorem SealedLt.map {M : Type u} [L.Structure M] [IsZFC M] (e : EndEmb N M) (he : Function.Surjective e)
    (hs : SealedLt l) : SealedLt (e l) := by
  intro ℚ hℚ H
  obtain ⟨ℚ', hℚ'⟩ := Generic.exists_mapF e ℚ (he _) (he _)
  obtain ⟨H', E, -, hE, hEx⟩ := exists_generic_of_map e he hℚ'.symm H
  have h1 : ℚ'.P ∈ Vs l := by
    refine (e.uP_iff he (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) ![ℚ'.P, l]).1 ?_
    change e ℚ'.P ∈ Vs (e l)
    rwa [← hℚ'] at hℚ
  change SealedTow (H.chkEmb (e l))
  rw [← hEx]
  exact SealedTow.map E hE (hs ℚ' h1 H')

/-- **Sealing in small extensions.** If `Hom_{<l}` is sealed, then it is sealed in the extensions by
forcing notions of size less than `l`. -/
theorem SealedLt.ext (hl : IsLimWoodin l) (hs : SealedLt l) {ℙ : ForcingNotion N} (hℙ : SizeLt ℙ.P l)
    (G : Generic ℙ) : SealedLt (G.chkEmb l) := by
  obtain ⟨ℙ', G', e, h1, he⟩ := exists_copy_mem_Vs hl.1 hℙ G
  have hℙ' := IsLimWoodin.sizeLt_of_mem_Vs hl h1
  rw [← he]
  refine SealedLt.map (equivEmb e) e.surjective fun ℚ hℚ H => ?_
  obtain ⟨ℝ, h3, -, h4⟩ := G'.exists_iteration_small hl.1 h1
    (IsLimWoodin.sizeLt_of_mem_Vs (hl.ext hℙ' G') hℚ)
  obtain ⟨K, E, hE, hE'⟩ := h4 H
  have h5 : SealedTow (K.chkEmb l) := hs ℝ h3 K
  have h6 : (E.equivOf hE').symm (K.chkEmb l) = H.chkEmb (G'.chkEmb l) := by
    rw [← hE]; exact (E.equivOf hE').symm_apply_apply _
  change SealedTow (H.chkEmb (G'.chkEmb l))
  rw [← h6]
  exact SealedTow.map (equivEmb (E.equivOf hE').symm) (E.equivOf hE').symm.surjective h5

end Small

end DerivedModel
