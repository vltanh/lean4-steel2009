module

public import DerivedModel.Section4.StrongIter
public import DerivedModel.Section7.Lemma7_4Case2
public import DerivedModel.Section8.Remark8_4SDefs
public import DerivedModel.Section8.Theorem8_1Level

/-!
# The sets of reals in `L(Hom_{<l})`

Let `N` be a countable model of ZFC, let `l` be a limit of limits of Woodin cardinals, and let `Hom_{<l}` be sealed.

* `SealedTow l`: the embeddings by the countable towers of `N` at the Woodin cardinals below `l` send `Hom_{<l}` to
  `Hom_{<l}` of the extension by the tower. `SealedTow.map`: this is invariant under isomorphisms.
* `SealedLt.tow`, `SealedLt.ext`: if `Hom_{<l}` is sealed, then `SealedTow` holds in `N`, and `Hom_{<l}` is sealed in
  the extensions of `N` by forcing notions of size less than `l`.
* `InNew P C r u`: the real `u` belongs to the first set of reals outside `P` that is ordinal definable from `P`, `C`
  and `r`.
* `mem_homLt_of_inL_of_absolute`: if small extensions do not change the properties of `L(Hom_{<l})`, then every set of
  reals in `L(Hom_{<l})` belongs to `Hom_{<l}`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Sealing in isomorphic models and in small extensions -/

section Transport

variable {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B]

/-- The embeddings by the countable towers at the Woodin cardinals below `l` send `Hom_{<l}` to `Hom_{<l}` of the
extension by the tower. -/
def SealedTow (l : A) : Prop :=
  ∀ (δ : A) (hδ : IsLim δ), IsWoodin δ → δ ∈ l → ∀ (J : Generic (towerQ δ hδ)) (π : (J.uf (.countable hδ)).Ult → J.Ext),
    J.IsCollapse (.countable hδ) π → towJ J π (HomLt l omega) = HomLt (J.chkEmb l) omega

/-- A generic filter over an isomorphic model gives a generic filter, and the extensions are isomorphic. -/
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
/-- A limit of limits of Woodin cardinals remains one in the extensions by smaller posets. -/
theorem isLimLimWoodin_ext (hl : IsLimLimWoodin l) {ℙ : ForcingNotion N} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) :
    IsLimLimWoodin (G.chkEmb l) := by
  refine ⟨G.chkEmb.isLim_iff.2 hl.1, fun α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
  obtain ⟨β, hβ, h1⟩ := hℙ
  have hO := hl.1.1
  obtain ⟨κ, hκ, h2, h3⟩ := hl.2 _ (hO.union_mem hα hβ)
  have hsub : ∀ {γ}, γ ∈ l → γ ⊆ α ∪ β → γ ∈ κ := fun hγ h =>
    (hO.mem hγ).mem_of_subset_of_mem h3.1.1 h h2
  exact ⟨_, G.chkEmb.mem_iff.2 hκ, G.chkEmb.mem_iff.2 (hsub hα fun x hx => mem_union.2 (.inl hx)),
    h3.ext ⟨β, hsub hβ fun x hx => mem_union.2 (.inr hx), h1⟩ G⟩

omit [Countable N] in
/-- The elements of `V_l` have size less than `l`. -/
theorem sizeLt_of_mem_Vs_lim {X : N} (hl : IsLimWoodin l) (hX : X ∈ Vs l) : SizeLt X l := by
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hX
  obtain ⟨α, hα, h2⟩ := IsBeth.sizeLt_Vs hl.isBeth hξ
  exact ⟨α, hα, (leC_of_subset h1).trans h2⟩

omit [Countable N] in
/-- An extension by a forcing notion of size less than `l` is an extension by a forcing notion in `V_l`. -/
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
/-- If `Hom_{<l}` is sealed, then the embeddings by the countable towers of `N` send `Hom_{<l}` to `Hom_{<l}`. -/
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

/-- **Sealing in small extensions.** If `Hom_{<l}` is sealed, then it is sealed in the extensions by forcing notions of
size less than `l`. -/
theorem SealedLt.ext (hl : IsLimWoodin l) (hs : SealedLt l) {ℙ : ForcingNotion N} (hℙ : SizeLt ℙ.P l)
    (G : Generic ℙ) : SealedLt (G.chkEmb l) := by
  obtain ⟨ℙ', G', e, h1, he⟩ := exists_copy_mem_Vs hl.1 hℙ G
  have hℙ' := sizeLt_of_mem_Vs_lim hl h1
  rw [← he]
  refine SealedLt.map (equivEmb e) e.surjective fun ℚ hℚ H => ?_
  obtain ⟨ℝ, h3, -, h4⟩ := G'.exists_iteration_small hl.1 h1
    (sizeLt_of_mem_Vs_lim (hl.ext hℙ' G') hℚ)
  obtain ⟨K, E, hE, hE'⟩ := h4 H
  have h5 : SealedTow (K.chkEmb l) := hs ℝ h3 K
  have h6 : (E.equivOf hE').symm (K.chkEmb l) = H.chkEmb (G'.chkEmb l) := by
    rw [← hE]; exact (E.equivOf hE').symm_apply_apply _
  change SealedTow (H.chkEmb (G'.chkEmb l))
  rw [← h6]
  exact SealedTow.map (equivEmb (E.equivOf hE').symm) (E.equivOf hE').symm.surjective h5

end Small

/-! ### The first new set of reals -/

section New

variable {V : Type u} [L.Structure V] [IsZF V] {P E : V}

/-- The real `u` belongs to the first set of reals outside `P` that is ordinal definable from `P`, `C` and `r`. -/
def InNew (P C r u : V) : Prop :=
  u ∈ pick (opair (opair (Rl V) P) (opair C r)) fun B => B ⊆ Rl V ∧ B ∉ P

theorem up_inNew : UP.{u} fun A (c : Fin 3 → A) => InNew (c 0) (c 1) (evn (c 2)) (odd (c 2)) := by
  unfold InNew; prove_up

/-- If every set is in `L(P)`, for a family `P` of sets of reals with joins, and `P` does not contain all sets of reals,
then a set of reals outside `P` has a definition from `P`, an element of `P` and a real. -/
theorem exists_inNew (hL : ∀ z : V, InL P z) (hP : ∀ C, C ∈ P → C ⊆ Rl V) (h0 : ∃ C, C ∈ P)
    (hj : ∀ C, C ∈ P → ∀ D, D ∈ P → ∃ F, F ∈ P ∧ IsOD F C ∧ IsOD F D) (hE : E ⊆ Rl V) (hEP : E ∉ P) :
    ∃ C, C ∈ P ∧ ∃ r, r ∈ Rl V ∧ ∃ B, B ⊆ Rl V ∧ B ∉ P ∧ ∀ u, InNew P C r u ↔ u ∈ B := by
  obtain ⟨C, hC, r, hr, h1⟩ := exists_isOD_of_inL_family hP h0 hj ((inL_right (Rl V) P).trans (hL E))
  obtain ⟨⟨h2, h3⟩, -⟩ := pick_spec (P := opair (opair (Rl V) P) (opair C r)) (𝒜 := fun B => B ⊆ Rl V ∧ B ∉ P)
    ⟨E, h1, hE, hEP⟩
  exact ⟨C, hC, r, hr, _, h2, h3, fun u => Iff.rfl⟩

/-- The real `u` belongs to the first new set of reals of `L(Hom_{<l})`, for the parameters `p[T]` and `r`. -/
def NewL (T Y r l u : V) : Prop :=
  relP (InL (HomLt l omega)) (fun _ (c : Fin 3 → _) => InNew (c 0) (c 1) (evn (c 2)) (odd (c 2)))
    ![HomLt l omega, proj T Y, jn r u]

theorem up_newL : UP.{u} fun A (c : Fin 5 → A) => NewL (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold NewL
  refine UP.relP_InL up_inNew (by prove_up) fun i => ?_
  fin_cases i
  · exact (by prove_up : UT fun A (c : Fin 5 → A) => HomLt (c 3) omega)
  · exact (by prove_up : UT fun A (c : Fin 5 → A) => proj (c 0) (c 1))
  · exact (by prove_up : UT fun A (c : Fin 5 → A) => jn (c 2) (c 4))

end New

/-! ### The sets of reals in `L(Hom_{<l})` -/

section Main

variable {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {l : N}

/-- Small extensions do not change the properties of `Hom_{<l}`, the projection of an `l`-absolutely complemented tree
and a real in `L(Hom_{<l})`. -/
def AbsInL (l : N) : Prop :=
  ∀ {Φ : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop}, UP Φ → ∀ {Y T r : N}, IsAbsCompl l omega Y T → r ∈ Rl N →
    ∀ {ℙ : ForcingNotion N}, ℙ.P ∈ Vs l → ∀ G : Generic ℙ,
      (relP (InL (HomLt l omega)) Φ ![HomLt l omega, proj T Y, r] ↔ relP (InL (HomLt (G.chkEmb l) omega)) Φ
        ![HomLt (G.chkEmb l) omega, proj (G.chkEmb T) (G.chkEmb Y), G.chkEmb r])

omit [Countable N] in
/-- **Hypothesis (1) of Theorem 5.2** for the definition of the new set of reals. -/
theorem AbsInL.newL_iff (h : AbsInL l) (hl : IsLim l) {Y T r u : N} (hT : IsAbsCompl l omega Y T) (hr : r ∈ Rl N)
    (hu : u ∈ Rl N) {ℙ : ForcingNotion N} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) :
    NewL T Y r l u ↔ NewL (G.chkEmb T) (G.chkEmb Y) (G.chkEmb r) (G.chkEmb l) (G.chkEmb u) := by
  obtain ⟨ℙ', G', e, h1, he⟩ := exists_copy_mem_Vs hl hℙ G
  have h2 := h up_inNew hT (jn_mem hr hu) h1 G'
  rw [G'.chkEmb.map_jn hr hu] at h2
  refine h2.trans ?_
  have h3 := (up_newL.{u}.map_iff e.toElementaryEmbedding
    ![G'.chkEmb T, G'.chkEmb Y, G'.chkEmb r, G'.chkEmb l, G'.chkEmb u]).symm
  change NewL (G'.chkEmb T) (G'.chkEmb Y) (G'.chkEmb r) (G'.chkEmb l) (G'.chkEmb u) ↔
    NewL (e (G'.chkEmb T)) (e (G'.chkEmb Y)) (e (G'.chkEmb r)) (e (G'.chkEmb l)) (e (G'.chkEmb u)) at h3
  rwa [he, he, he, he, he] at h3

omit [Countable N] in
/-- **Hypothesis (2) of Theorem 5.2** for the definition of the new set of reals. The generic ultrapower has the
ordinals of the extension `N[J]`, and the embedding sends `Hom_{<l}` to `Hom_{<l}` of `N[J]`, so both have the same
class `L(Hom_{<l})`. -/
theorem SealedTow.newL_iff (h : SealedTow l) {δ : N} (hδ : IsWoodin δ) (hδl : δ ∈ l) {hlim : IsLim δ}
    {J : Generic (towerQ δ hlim)} {π : (J.uf (.countable hlim)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hlim) π)
    {Y T r : N} (hT : IsAbsCompl l omega Y T) (hr : r ∈ Rl N) (d : (J.uf (.countable hlim)).Ult) :
    NewL (J.chkEmb T) (J.chkEmb Y) (J.chkEmb r) (J.chkEmb l) (hπ.emb d) ↔
      NewL ((J.uf (.countable hlim)).j T) ((J.uf (.countable hlim)).j Y) ((J.uf (.countable hlim)).j r)
        ((J.uf (.countable hlim)).j l) d := by
  have h1 : hπ.emb (HomLt ((J.uf (.countable hlim)).j l) omega) = HomLt (J.chkEmb l) omega := by
    rw [← h δ hlim hδ hδl J π hπ]
    exact congrArg hπ.emb ((up_j_iff (P := fun _ c => HomLt (c 0) omega = c 1) (by prove_up) (J.uf (.countable hlim))
      ![l, HomLt l omega]).2 rfl)
  have h2 : hπ.emb (proj ((J.uf (.countable hlim)).j T) ((J.uf (.countable hlim)).j Y)) =
      proj (J.chkEmb T) (J.chkEmb Y) := by
    rw [← projM_omega (T := J.chkEmb T)]
    refine Eq.trans ?_ (Continues.eq_towJ hδ hδl hπ ⟨Y, T, hT, rfl, rfl⟩).symm
    rw [← projM_omega]
    exact congrArg hπ.emb ((up_j_iff (P := fun _ c => projM (c 0) omega (c 1) = c 2) (by prove_up)
      (J.uf (.countable hlim)) ![T, Y, projM T omega Y]).2 rfl)
  have h3 : hπ.emb (jn ((J.uf (.countable hlim)).j r) d) = jn (J.chkEmb r) (hπ.emb d) := by
    rw [hπ.emb.map_jn_all, isCollapse_j_real hπ hr]
  have h4 := relP_inL_iff hπ.emb hπ.exists_eq_of_isOrd up_inNew.{u} (HomLt ((J.uf (.countable hlim)).j l) omega)
    ![HomLt ((J.uf (.countable hlim)).j l) omega, proj ((J.uf (.countable hlim)).j T) ((J.uf (.countable hlim)).j Y),
      jn ((J.uf (.countable hlim)).j r) d]
  have h5 : (fun i => hπ.emb (![HomLt ((J.uf (.countable hlim)).j l) omega,
      proj ((J.uf (.countable hlim)).j T) ((J.uf (.countable hlim)).j Y),
        jn ((J.uf (.countable hlim)).j r) d] i)) =
      ![HomLt (J.chkEmb l) omega, proj (J.chkEmb T) (J.chkEmb Y), jn (J.chkEmb r) (hπ.emb d)] := by
    funext i; fin_cases i
    exacts [h1, h2, h3]
  rw [h5, h1] at h4
  exact h4

/-- **The sets of reals in `L(Hom_{<l})`** (Steel, Trang, Lemma 32). Let `l` be a limit of limits of Woodin cardinals,
let `Hom_{<l}` be sealed, and suppose that small extensions do not change the properties of `L(Hom_{<l})`. Then every
set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`.

Suppose that there is another set of reals in `L(Hom_{<l})`. The first one that is ordinal definable there from
`Hom_{<l}`, a certain `C ∈ Hom_{<l}` and a real `r` has a definition from `Hom_{<l}`, `C` and `r` (`InNew`), and `C` is
the projection of an `l`-absolutely complemented tree. This definition satisfies the hypotheses of the tree production
lemma (Theorem 5.2) at every Woodin cardinal below `l`: generic absoluteness by the hypothesis for the small extensions
of `N` (`AbsInL.newL_iff`), and stationary tower correctness because `Hom_{<l}` is sealed (`SealedTow.newL_iff`). So the
new set is in `Hom_{<l}`.

Steel and Trang take a new set in the least level of `L(Hom_{<l})` that contains one, with a definition from trees.
Ordinal definability in `L(Hom_{<l})` serves the same purpose, and no level has to be named. -/
theorem mem_homLt_of_inL_of_absolute (habs : ∀ {A : Type u} [L.Structure A] [IsZFC A] [Countable A] {l : A},
    IsLimLimWoodin l → SealedLt l → AbsInL l) (hl : IsLimLimWoodin l) (hs : SealedLt l) {E : N} (hE : E ⊆ Rl N)
    (h : InL (HomLt l omega) E) : E ∈ HomLt l omega := by
  have hlw := hl.lim
  by_contra hEn
  let i : EndEmb (classSub (InL (HomLt l omega))) N := InL.emb (HomLt l omega)
  let P : classSub (InL (HomLt l omega)) := InL.base (HomLt l omega)
  have hmem : ∀ C : classSub (InL (HomLt l omega)), C ∈ P ↔ (C : N) ∈ HomLt l omega := fun C => i.mem_iff.symm
  -- the class contains the reals
  have hR : i (Rl _) = Rl N := i.map_Rl_eq fun x hx =>
    ⟨⟨x, ((inL_self _).mem (HomLt.singleton hlw hx)).mem (by simp)⟩, rfl⟩
  have hP : ∀ C, C ∈ P → C ⊆ Rl (classSub (InL (HomLt l omega))) := fun C hC =>
    (subset_iff_of_emb i hR).1 (HomLt.subset ((hmem C).1 hC))
  have h0 : ∃ C, C ∈ P :=
    ⟨⟨_, (inL_self _).mem (HomLt.singleton hlw (cstR_mem empty_mem_omega))⟩, (hmem _).2
      (HomLt.singleton hlw (cstR_mem empty_mem_omega))⟩
  have hj : ∀ C, C ∈ P → ∀ D, D ∈ P → ∃ F, F ∈ P ∧ IsOD F C ∧ IsOD F D := fun C hC D hD => by
    obtain ⟨F, hF, h1, h2⟩ := exists_join_HomLt hlw ((hmem C).1 hC) ((hmem D).1 hD)
    let F' : classSub (InL (HomLt l omega)) := ⟨F, (inL_self _).mem hF⟩
    have h3 : tsec 0 F' = C := i.inj ((map_tsec_of_eq hR 0 F').trans h1)
    have h4 : tsec 1 F' = D := i.inj ((map_tsec_of_eq hR 1 F').trans h2)
    refine ⟨F', (hmem F').2 hF, ?_, ?_⟩
    · rw [← h3]; exact .op₁ (F := fun _ F => tsec 0 F) (by prove_up) (.self F')
    · rw [← h4]; exact .op₁ (F := fun _ F => tsec 1 F) (by prove_up) (.self F')
  -- the first new set
  let E' : classSub (InL (HomLt l omega)) := ⟨E, h⟩
  obtain ⟨C, hC, r, hr, B, hB, hBP, hnew⟩ := exists_inNew (InL.forall_base _) hP h0 hj (E := E')
    ((subset_iff_of_emb i hR).1 (show i E' ⊆ Rl N from hE)) fun h1 => hEn ((hmem E').1 h1)
  have hUB : ∀ X, X ∈ HomLt l omega → X ∈ UBk l := fun X hX => by rwa [homLt_eq_uBk hlw] at hX
  obtain ⟨Y, T, hT, hCT⟩ := mem_UBk.1 (hUB C ((hmem C).1 hC))
  have hr' : i r ∈ Rl N := i.mem_Rl_iff.2 hr
  -- its definition as a formula
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 2 → A) =>
      NewL (pfst (pfst (c 1))) (psnd (pfst (c 1))) (pfst (psnd (c 1))) (psnd (psnd (c 1))) (c 0) :=
    up_newL.subst (t := ![fun _ c => pfst (pfst (c 1)), fun _ c => psnd (pfst (c 1)), fun _ c => pfst (psnd (c 1)),
      fun _ c => psnd (psnd (c 1)), fun _ c => c 0]) fun i => by
        fin_cases i <;> [exact (by prove_up : UT fun A (c : Fin 2 → A) => pfst (pfst (c 1)));
          exact (by prove_up : UT fun A (c : Fin 2 → A) => psnd (pfst (c 1)));
          exact (by prove_up : UT fun A (c : Fin 2 → A) => pfst (psnd (c 1)));
          exact (by prove_up : UT fun A (c : Fin 2 → A) => psnd (psnd (c 1))); exact .var _]
  have hχ' : ∀ {A : Type u} [L.Structure A] [IsZF A] {T Y r l x : A},
      χ.Realize Empty.elim ![x, opair (opair T Y) (opair r l)] ↔ NewL T Y r l x := fun {A _ _ T Y r l x} => by
    rw [← hχ ⟨A⟩]
    change NewL (pfst (pfst (opair (opair T Y) (opair r l)))) (psnd (pfst (opair (opair T Y) (opair r l))))
      (pfst (psnd (opair (opair T Y) (opair r l)))) (psnd (psnd (opair (opair T Y) (opair r l)))) x ↔ _
    simp only [pfst_opair, psnd_opair]
  have h1 := mem_HomLt_of_correct hlw χ (opair (opair T Y) (opair (i r) l)) (fun ℙ hℙ G ℚ hℚ H x hx => by
      simp only [EndEmb.map_opair, hχ']
      have h2 := hT.ext hlw hℙ G
      rw [G.chkEmb.map_omega] at h2
      exact AbsInL.newL_iff (habs (isLimLimWoodin_ext hl hℙ G) (hs.ext hlw hℙ G)) (hlw.ext hℙ G).1 h2
        (G.chkEmb.mem_Rl_iff.2 hr') hx hℚ H)
    fun κ hκ => by
      obtain ⟨δ, hδl, hκδ, hδ⟩ := hlw.2 κ hκ
      refine ⟨δ, hδl, hκδ, hδ, fun hlim J π hπ d _ => ?_⟩
      have hjo : ∀ a b : N, (J.uf (.countable hlim)).j (opair a b) =
          opair ((J.uf (.countable hlim)).j a) ((J.uf (.countable hlim)).j b) := fun a b =>
        (up_j_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) (J.uf (.countable hlim))
          ![opair a b, a, b]).2 rfl
      simp only [EndEmb.map_opair, hjo, hχ']
      exact (hs.tow hl.1).newL_iff hδ hδl hπ hT hr' d
  -- it is the new set
  refine hBP ((hmem B).2 ?_)
  convert h1 using 1
  simp only [hχ']
  refine SetModel.ext fun u => ?_
  rw [mem_sep (((up_newL.{u}.dp ⟨N⟩).subst (t := ![fun _ => T, fun _ => Y, fun _ => i r, fun _ => l, fun c => c 0])
    fun k => by fin_cases k <;> first | exact .const _ | exact .var _ :
      DP fun c : Fin 1 → N => NewL T Y (i r) l (c 0)))]
  have h2 : ∀ u' : classSub (InL (HomLt l omega)), u' ∈ Rl (classSub (InL (HomLt l omega))) →
      (NewL T Y (i r) l (i u') ↔ u' ∈ B) := fun u' hu' => by
    rw [← hnew u']
    have h3 := relP_coe (N := InL (HomLt l omega))
      (Φ := fun _ (c : Fin 3 → _) => InNew (c 0) (c 1) (evn (c 2)) (odd (c 2))) ![P, C, jn r u']
    have h4 : (fun k => ((![P, C, jn r u'] k : classSub (InL (HomLt l omega))) : N)) =
        ![HomLt l omega, proj T Y, jn (i r) (i u')] := by
      funext k; fin_cases k
      · rfl
      · change (C : N) = _
        rw [hCT, projM_omega]; rfl
      · exact i.map_jn hr hu'
    rw [h4] at h3
    refine h3.trans ?_
    change InNew P C (evn (jn r u')) (odd (jn r u')) ↔ _
    rw [evn_jn hr hu', odd_jn hr hu']
  constructor
  · intro hu
    obtain ⟨u', hu', rfl⟩ := i.mem_map.1 (show u ∈ i B from hu)
    exact ⟨i.mem_Rl_iff.2 (hB u' hu'), (h2 u' (hB u' hu')).2 hu'⟩
  · rintro ⟨hu, h3⟩
    rw [← hR] at hu
    obtain ⟨u', hu', rfl⟩ := i.mem_map.1 hu
    exact i.mem_iff.2 ((h2 u' hu').1 h3)

end Main

end DerivedModel
