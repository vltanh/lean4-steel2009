module

public import DerivedModel.Section8.Remark8_4SLimit

/-!
# The sets of reals in `L(Hom_{<l})`

Let `N` be a countable model of ZFC, let `l` be a limit of limits of Woodin cardinals, and let
`Hom_{<l}` be sealed.

* `InNew P C r u`: the real `u` belongs to the first set of reals outside `P` that is ordinal
  definable from `P`, `C` and `r`. `NewL T Y r l u`: this statement in `L(Hom_{<l})`, for the
  parameters `p[T]` and `r`.
* `SealedLt.newL_iff`, `SealedTow.newL_iff`: the two hypotheses of the tree production lemma
  (Theorem 5.2) for this definition.
* `SealedLt.mem_homLt_of_inL`: every set of reals in `L(Hom_{<l})` belongs to `Hom_{<l}`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 32.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The first new set of reals -/

section New

variable {V : Type u} [L.Structure V] [IsZF V] {P E : V}

/-- The real `u` belongs to the first set of reals outside `P` that is ordinal definable from `P`,
`C` and `r`. -/
def InNew (P C r u : V) : Prop :=
  u ∈ pick (opair (opair (Rl V) P) (opair C r)) fun B => B ⊆ Rl V ∧ B ∉ P

theorem up_inNew : UP.{u} fun A (c : Fin 3 → A) => InNew (c 0) (c 1) (evn (c 2)) (odd (c 2)) := by
  unfold InNew; prove_up

/-- If every set is in `L(P)`, for a family `P` of sets of reals with joins, and `P` does not
contain all sets of reals, then a set of reals outside `P` has a definition from `P`, an element of
`P` and a real. -/
theorem exists_inNew (hL : ∀ z : V, InL P z) (hP : ∀ C, C ∈ P → C ⊆ Rl V) (h0 : ∃ C, C ∈ P)
    (hj : ∀ C, C ∈ P → ∀ D, D ∈ P → ∃ F, F ∈ P ∧ IsOD F C ∧ IsOD F D) (hE : E ⊆ Rl V) (hEP : E ∉ P) :
    ∃ C, C ∈ P ∧ ∃ r, r ∈ Rl V ∧ ∃ B, B ⊆ Rl V ∧ B ∉ P ∧ ∀ u, InNew P C r u ↔ u ∈ B := by
  obtain ⟨C, hC, r, hr, h1⟩ := exists_isOD_of_inL_family hP h0 hj ((inL_right (Rl V) P).trans (hL E))
  obtain ⟨⟨h2, h3⟩, -⟩ := pick_spec (P := opair (opair (Rl V) P) (opair C r)) (𝒜 := fun B => B ⊆ Rl V ∧ B ∉ P)
    ⟨E, h1, hE, hEP⟩
  exact ⟨C, hC, r, hr, _, h2, h3, fun u => Iff.rfl⟩

/-- The real `u` belongs to the first new set of reals of `L(Hom_{<l})`, for the parameters `p[T]`
and `r`. -/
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

/-- **Hypothesis (1) of Theorem 5.2** for the definition of the new set of reals. -/
theorem SealedLt.newL_iff (hl : IsLimLimWoodin l) (hs : SealedLt l) {Y T r u : N}
    (hT : IsAbsCompl l omega Y T) (hr : r ∈ Rl N) (hu : u ∈ Rl N) {ℙ : ForcingNotion N} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) :
    NewL T Y r l u ↔ NewL (G.chkEmb T) (G.chkEmb Y) (G.chkEmb r) (G.chkEmb l) (G.chkEmb u) := by
  obtain ⟨ℙ', G', e, h1, he⟩ := exists_copy_mem_Vs hl.1 hℙ G
  have h2 := hs.relP_iff hl up_inNew hT (jn_mem hr hu) h1 G'
  rw [G'.chkEmb.map_jn hr hu] at h2
  refine h2.trans ?_
  have h3 := (up_newL.{u}.map_iff e.toElementaryEmbedding
    ![G'.chkEmb T, G'.chkEmb Y, G'.chkEmb r, G'.chkEmb l, G'.chkEmb u]).symm
  change NewL (G'.chkEmb T) (G'.chkEmb Y) (G'.chkEmb r) (G'.chkEmb l) (G'.chkEmb u) ↔
    NewL (e (G'.chkEmb T)) (e (G'.chkEmb Y)) (e (G'.chkEmb r)) (e (G'.chkEmb l)) (e (G'.chkEmb u)) at h3
  rwa [he, he, he, he, he] at h3

omit [Countable N] in
/-- **Hypothesis (2) of Theorem 5.2** for the definition of the new set of reals. The generic
ultrapower has the ordinals of the extension `N[J]`, and the embedding sends `Hom_{<l}` to
`Hom_{<l}` of `N[J]`, so both have the same class `L(Hom_{<l})`. -/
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

/-- **The sets of reals in `L(Hom_{<l})`** (Steel, Trang, Lemma 32). Let `l` be a limit of limits of
Woodin cardinals, and let `Hom_{<l}` be sealed. Then every set of reals in `L(Hom_{<l})` belongs to
`Hom_{<l}`.

Suppose that there is another set of reals in `L(Hom_{<l})`. The first one that is ordinal definable
there from `Hom_{<l}`, a certain `C ∈ Hom_{<l}` and a real `r` has a definition from `Hom_{<l}`, `C`
and `r` (`InNew`), and `C` is the projection of an `l`-absolutely complemented tree. This definition
satisfies the hypotheses of the tree production lemma (Theorem 5.2) at every Woodin cardinal below
`l`: generic absoluteness by `SealedLt.relP_iff` for the small extensions of `N`
(`SealedLt.newL_iff`), and stationary tower correctness because `Hom_{<l}` is sealed
(`SealedTow.newL_iff`). So the new set is in `Hom_{<l}`.

Steel and Trang take a new set in the least level of `L(Hom_{<l})` that contains one, with a
definition from trees. Ordinal definability in `L(Hom_{<l})` serves the same purpose, and no level
has to be named. -/
theorem SealedLt.mem_homLt_of_inL (hl : IsLimLimWoodin l) (hs : SealedLt l) {E : N} (hE : E ⊆ Rl N)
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
      exact SealedLt.newL_iff (hl.chkEmb hℙ G) (hs.ext hlw hℙ G) h2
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
