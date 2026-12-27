module

public import DerivedModel.Basic.HCTransfer
public import DerivedModel.Section5.Corollary5_6
public import DerivedModel.Section5.HomogeneityTower
public import DerivedModel.Section6.Continuation

/-!
# The generic embedding and `(HC, ∈, A)`

Let `δ` be a Woodin cardinal below the limit `l` of Woodin cardinals, `J` generic for `ℚ_{<δ}`, and
`j : V → M` the generic embedding.

* `sizeLt_towerQ`: the countable tower at `δ` has size less than `l`.
* `Continues.eq_towJ`: `A^{V[J]} = j(A)` for `A ∈ Hom_{<l}`.
* `exists_hcSat_of_towJ`: if some `B ∈ j(Hom_{<l})` satisfies `(HC, ∈, j(A), B) ⊨ φ` in `V[J]`, then
  some `B ∈ Hom_{<l}` satisfies `(HC, ∈, A, B) ⊨ φ` in `V`.
* `Continues.of_equiv`: continuations and isomorphic extensions.
* `theorem6_1`: Theorem 6.1, from the two directions `sigHom_ext` and `sigHom_of_ext`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l δ A : V}

/-- The countable tower at a Woodin cardinal below `l` has size less than `l`. -/
theorem sizeLt_towerQ (hδ : IsWoodin δ) (hδl : δ ∈ l) (hl : IsLim δ) : SizeLt (towerQ δ hl).P l :=
  ⟨δ, hδl, LeC.trans (leC_of_subset fun _ ha => (mem_condQ.1 ha).1) hδ.1.Vs_leC⟩

variable {hlim : IsLim δ} {J : Generic (towerQ δ hlim)}
  {π : (J.uf (.countable hlim)).Ult → J.Ext}

/-- The reals of `V[J]` belong to the generic ultrapower. -/
theorem exists_real_of_isCollapse (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hlim) π)
    {r : J.Ext} (hr : r ∈ Rl J.Ext) : ∃ x, hπ.emb x = r := by
  rw [← hπ.j_Rl hδ.hasStrongEmb] at hr
  obtain ⟨y, hy⟩ := hπ.trans _ _ hr
  exact ⟨y, hy.symm⟩

section Trees

variable {V : Type u} [L.Structure V] [IsZF V] {Y α T : V}

theorem IsTr.isTreeOn (hT : IsTr omega Y T) (h : Y ⊆ α) : IsTreeOn T α := by
  refine ⟨fun z hz => ?_, hT.2⟩
  obtain ⟨n, hn, s, t, hs, ht, e⟩ := hT.1 z hz
  exact ⟨n, hn, s, t, hs, ht.isFn.isFunc fun i hi => h _ (ht.app_mem hi), e⟩

/-- The projection of a tree on `ω × Y` does not change if `Y` is enlarged. -/
theorem IsTr.projM_eq (hT : IsTr omega Y T) (h : Y ⊆ α) : projM T omega α = projM T omega Y := by
  refine SetModel.ext fun x => ?_
  rw [mem_projM, mem_projM]
  refine and_congr_right fun _ => exists_congr fun b => ⟨fun ⟨hb, h1⟩ => ⟨?_, h1⟩,
    fun ⟨hb, h1⟩ => ⟨hb.isFn.isFunc fun i hi => h _ (hb.app_mem hi), h1⟩⟩
  refine hb.isFn.isFunc fun i hi => ?_
  have hi' := succ_mem_omega hi
  have h2 := (hT.of_mem (h1 _ hi')).2.1
  have h3 : i ∈ dom (rst b (succ i)) := by
    rw [dom_rst_branch hb hi']; exact mem_succ.2 (.inr rfl)
  have h4 := (isFunc_of_mem_FinSeq h2).app_mem h3
  rwa [hb.app_rst (isOrd_omega.1 _ hi') (mem_succ.2 (.inr rfl))] at h4

end Trees

variable [Countable V]

omit [Countable V] in
/-- **The generic embedding and continuations**: `j(A) = A^{V[J]}` for the sets with `l`-absolutely
complemented trees. -/
theorem Continues.eq_towJ (hδ : IsWoodin δ) (hδl : δ ∈ l) (hπ : J.IsCollapse (.countable hlim) π)
    {A'' : J.Ext} (h : Continues l J A A'') : A'' = towJ J π A := by
  obtain ⟨Y, T, ⟨Z, U, h1⟩, rfl, rfl⟩ := h
  have hs := sizeLt_towerQ hδ hδl hlim
  have h2 := h1.ground (sizeLt_one hs)
  have h3 := h1.generic _ hs J
  rw [J.chkEmb.map_omega] at h3
  have hY : Y ⊆ Y ∪ Z := fun x hx => mem_union.2 (.inl hx)
  have hZ : Z ⊆ Y ∪ Z := fun x hx => mem_union.2 (.inr hx)
  have hT := J.chkEmb.isTr h1.left
  have hU := J.chkEmb.isTr h1.right
  rw [J.chkEmb.map_omega] at hT hU
  have h4 := hT.projM_eq (J.chkEmb.subset_iff.2 hY)
  have h5 := hU.projM_eq (J.chkEmb.subset_iff.2 hZ)
  refine Eq.trans ?_ (hπ.j_eq_proj (hπ.j_Rl hδ.hasStrongEmb) (h1.left.isTreeOn hY)
    (h1.right.isTreeOn hZ) (A := projM T omega Y) ?_ ?_ fun x hx => ?_).symm
  · rw [← projM_omega, h4]
  · rw [← projM_omega, h1.left.projM_eq hY]
  · rw [← projM_omega, h1.right.projM_eq hZ, h2]
    exact (sdiff_sdiff_of_subset projM_subset).symm
  · rw [← projM_omega, ← projM_omega, h4, h5, h3]
    by_cases h6 : x ∈ projM (J.chkEmb U) omega (J.chkEmb Z)
    · exact .inr h6
    · exact .inl (mem_sdiff.2 ⟨hx, h6⟩)

omit [Countable V] in
/-- **Elementarity for `(HC, ∈, A, B)`.** If some `B ∈ j(S)` satisfies `φ` with `j(A)` in `V[J]`,
then some `B ∈ S` satisfies `φ` with `A` in `V`. -/
theorem exists_hcSat_of_towJ (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hlim) π) {S : V}
    (φ : (LP 2).BoundedFormula Empty 0) {B : J.Ext} (hB : B ∈ towJ J π S)
    (h : HCSat ![towJ J π A, B] φ ![]) : ∃ B, B ∈ S ∧ HCSat ![A, B] φ ![] := by
  obtain ⟨b, rfl⟩ := hπ.trans _ _ hB
  have h1 : HCSat ![(J.uf (.countable hlim)).j A, b] φ ![] :=
    (HCSat.iff_of_emb hπ.emb (fun r hr => exists_real_of_isCollapse hδ hπ hr)
      (B := ![towJ J π A, π b]) (fun i x _ => by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hπ.mem_iff _ _
        · refine Fin.cases ?_ (fun i => i.elim0) i
          exact hπ.mem_iff _ _) φ ![] ![] fun i => i.elim0).2 h
  have h2 : UP.{u} fun M (c : Fin 2 → M) => ∃ b, b ∈ c 0 ∧ HCSatR ![c 1, b] φ ![] := by
    refine .ex (.and (by prove_up) ?_)
    refine (UP.hcSat φ (A := ![fun M c => c 1, fun M c => c (Fin.last 2)]) (x := ![])
      (fun i => ?_) fun i => i.elim0).congr fun M c => ?_
    · refine Fin.cases (.var _) (fun i => ?_) i
      refine Fin.cases (.var _) (fun i => i.elim0) i
    · refine iff_of_eq (congrArg₂ (fun A x => HCSatR A φ x) (funext fun i => ?_)
        (funext fun i => i.elim0))
      refine Fin.cases rfl (fun i => ?_) i
      exact Fin.cases rfl (fun i => i.elim0) i
  have h4 := (up_j_iff h2 (J.uf (.countable hlim)) ![S, A]).1
    ⟨b, (hπ.mem_iff _ _).1 hB, ![], fun i => i.elim0, h1⟩
  obtain ⟨B, hB', x, -, h3⟩ := h4
  exact ⟨B, hB', by
    have hx : x = ![] := funext fun i => i.elim0
    exact hx ▸ h3⟩

/-! ### Isomorphic extensions -/

section Equiv

variable {ℙ ℚ : ForcingNotion V} {G : Generic ℙ} {G' : Generic ℚ} (e : G'.Ext ≃[L] G.Ext)
  (he : ∀ x, e (G'.chkEmb x) = G.chkEmb x)

include he

omit [Countable V] in
/-- A continuation in an extension that is isomorphic over `V`. -/
theorem Continues.of_equiv {A' : G.Ext} (h : Continues l G A A') :
    Continues l G' A (e.symm A') := by
  obtain ⟨Y, T, h1, h2, rfl⟩ := h
  refine ⟨Y, T, h1, h2, e.injective ?_⟩
  rw [e.apply_symm_apply]
  have h4 : UP.{u} fun _ (c : Fin 3 → _) => c 0 = projM (c 1) omega (c 2) := by prove_up
  have h5 := (UP.iff_equiv h4 e ![projM (G'.chkEmb T) omega (G'.chkEmb Y), G'.chkEmb T,
    G'.chkEmb Y]).2 rfl
  change e _ = projM (e (G'.chkEmb T)) omega (e (G'.chkEmb Y)) at h5
  rw [he, he] at h5
  exact h5.symm

end Equiv

section Iso

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : W ≃[L] U)

include e

theorem mem_HomLt_equiv {B m : W} : e B ∈ HomLt (e m) omega ↔ B ∈ HomLt m omega :=
  UP.iff_equiv (P := fun _ c => c 0 ∈ HomLt (c 1) omega) (by prove_up) e ![B, m]

theorem hcSat_equiv {A B : W} {φ : (LP 2).BoundedFormula Empty 0} :
    HCSat ![A, B] φ ![] ↔ HCSat ![e A, e B] φ ![] :=
  HCSat.iff_of_emb (equivEmb e) (fun r _ => ⟨e.symm r, e.apply_symm_apply r⟩) (fun i x _ => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact mem_equiv e
    · refine Fin.cases ?_ (fun i => i.elim0) i
      exact mem_equiv e) φ ![] ![] fun i => i.elim0

end Iso

/-! ### The two directions of Theorem 6.1 -/

variable {ℙ : ForcingNotion V}

/-- **Theorem 6.1, from `V` to `V[G]`.** The witness in `V[G]` is `B^{V[G]}`, by Theorem 3.6 for the
pair of `A` and `B`. -/
theorem sigHom_ext (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ)
    {A' : G.Ext} (hA' : Continues l G A A') (φ : (LP 2).BoundedFormula Empty 0)
    (h : ∃ B, B ∈ HomLt l omega ∧ HCSat ![A, B] φ ![]) :
    ∃ B, B ∈ HomLt (G.chkEmb l) omega ∧ HCSat ![A', B] φ ![] := by
  obtain ⟨B, hB, h1⟩ := h
  obtain ⟨B', hB'⟩ := exists_continues hl hB G
  refine ⟨B', hB'.mem_HomLt hl hℙ, ?_⟩
  have h2 := (theorem3_6_params hl (A := ![A, B]) (B := ![A', B']) (x := ![]) (fun i => by
    refine Fin.cases hA (fun i => ?_) i
    exact Fin.cases hB (fun i => i.elim0) i) hℙ G (fun i => by
    refine Fin.cases hA' (fun i => ?_) i
    exact Fin.cases hB' (fun i => i.elim0) i) φ fun i => i.elim0).1
      ⟨![], fun i => i.elim0, h1⟩
  obtain ⟨c, -, h3⟩ := h2
  have hc : c = ![] := funext fun i => i.elim0
  exact hc ▸ h3

/-- **Theorem 6.1, from `V[G]` to `V`,** if the conditions of `ℙ` belong to `V_δ` for a Woodin
cardinal `δ < l`: the filter `G` belongs to `V[J]` for a generic filter `J` on `ℚ_{<δ}`, a witness
in `V[G]` gives one in `V[J]`, which belongs to `j(Hom_{<l})` by Corollary 5.6, and `j` is
elementary. -/
theorem sigHom_of_ext (hl : IsLimWoodin l) (hδ : IsWoodin δ) (hδl : δ ∈ l) (hP : ℙ.P ∈ Vs δ)
    (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {A' : G.Ext} (hA' : Continues l G A A')
    (φ : (LP 2).BoundedFormula Empty 0)
    (h : ∃ B, B ∈ HomLt (G.chkEmb l) omega ∧ HCSat ![A', B] φ ![]) :
    ∃ B, B ∈ HomLt l omega ∧ HCSat ![A, B] φ ![] := by
  have hlim : IsLim δ := hδ.1.1.1
  obtain ⟨J, s, hs⟩ := exists_isImg_towerQ hδ.hasStrongEmb hlim hP G
  obtain ⟨𝕋, h𝕋, J', e, -, he⟩ := exists_quotient_equiv hs
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hlim hδ.hasStrongEmb
  obtain ⟨A₁, hA₁, hA₂⟩ := hA'.exists_step hl hℙ J J' e he
  have h𝕋' : SizeLt 𝕋.P (G.chkEmb l) := by
    obtain ⟨α, hα, f, hf⟩ := sizeLt_towerQ hδ hδl hlim
    exact ⟨G.chkEmb α, G.chkEmb.mem_iff.2 hα,
      LeC.trans (leC_of_subset h𝕋) ⟨G.chkEmb f, G.chkEmb.isInj_iff.2 hf⟩⟩
  obtain ⟨B₁, hB₁, h1⟩ := sigHom_ext (hl.ext hℙ G) (hA'.mem_HomLt hl hℙ) h𝕋' J' hA₁ φ h
  have h2 : e B₁ ∈ HomLt (J.chkEmb l) omega := by
    rw [← he]; exact (mem_HomLt_equiv e).2 hB₁
  have h3 := (hcSat_equiv e).1 h1
  rw [hA₂.eq_towJ hδ hδl hπ] at h3
  exact exists_hcSat_of_towJ hδ hπ φ ((corollary5_6_2 hδ hπ hl hδl).1 _ h2) h3

/-- **Theorem 6.1** (`thm:6.1`) (Woodin). Let `l` be a limit of Woodin cardinals, `A ∈ Hom_{<l}`,
and `G` a `<l`-generic filter. For every sentence `φ` with two additional predicate symbols, there
is a `B ∈ Hom_{<l}` with `(HC, ∈, A, B) ⊨ φ` in `V` if and only if there is one for `A^{V[G]}` in
`V[G]`.

In the direction from `V[G]` to `V` the generic filter for the tower comes from an isomorphic copy of
the poset, whose conditions are ordinals and which belongs to `V_δ` for a Woodin cardinal `δ < l`. -/
theorem theorem6_1 (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {A' : G.Ext} (hA' : Continues l G A A')
    (φ : (LP 2).BoundedFormula Empty 0) :
    (∃ B, B ∈ HomLt l omega ∧ HCSat ![A, B] φ ![]) ↔
      ∃ B, B ∈ HomLt (G.chkEmb l) omega ∧ HCSat ![A', B] φ ![] := by
  refine ⟨sigHom_ext hl hA hℙ G hA' φ, fun h => ?_⟩
  obtain ⟨α, hα, h1⟩ := hℙ
  obtain ⟨ℙ', G', e, hP, -, he⟩ := exists_small_copy h1 G
  obtain ⟨δ, hδl, hαδ, -, hδ⟩ := hl.exists_above hα hα
  have hlim : IsLim δ := hδ.1.1.1
  have hℙ' : SizeLt ℙ'.P l := ⟨α, hα, leC_of_subset hP⟩
  refine sigHom_of_ext hl hδ hδl (isTrans_mem_Vs hlim hP (ord_mem_Vs hlim hαδ)) hℙ' G'
    (hA'.of_equiv e he) φ ?_
  obtain ⟨B, hB, h2⟩ := h
  refine ⟨e.symm B, (mem_HomLt_equiv e).1 ?_, (hcSat_equiv e).2 ?_⟩
  · rwa [e.apply_symm_apply, he]
  · rwa [e.apply_symm_apply, e.apply_symm_apply]

end DerivedModel
