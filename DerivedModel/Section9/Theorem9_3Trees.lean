module

public import DerivedModel.Section4.Strong
public import DerivedModel.Section4.StrongIter
public import DerivedModel.Section4.StrongPairs
public import DerivedModel.Section4.WoodinSums
public import DerivedModel.Section5.Theorem5_3
public import DerivedModel.Section6.Correctness
public import DerivedModel.Section7.Theorem7_1Converse
public import DerivedModel.Section8.Lemma8_2Formulas
public import DerivedModel.Section9.Defs

/-!
# Complements for trees of `Σ²₁` sets, from strong cardinals

The main step in the proof of Theorem 9.3 of J. R. Steel, *The derived model theorem*, for a ground
model `V`. Let `l` be a limit of Woodin cardinals, let `κ < l` be `<l`-strong, and let `T` be a tree
whose projection in every extension of `V` by a poset of size less than `l` is the set of the reals
`x` with `(HC, ∈, p[S], B) ⊨ φ[x]` for some `B ∈ Hom_{<l}` (`SigTree`). Then `T` is `l`-absolutely
complemented in `V[g]`, for `g` generic on `Col(ω, 2^(2^κ))` (`SigTree.isAbsCompl`).

* `IsAbsCompl.of_forall_mem`: the amalgamation of the `η`-absolute complements `S_η` of `T`, `η <
  l`.
* `CtblLevels.absCompl`: trees that complement each other on the reals of a model in which the
  levels `V_ξ`, `ξ < l`, are countable are `l`-absolute complements.
* `sigHom_iff_ext_real`: Theorem 6.1 with a real parameter.
* `AbsCompl.of_endEmb`: absolute complements of an inner model that agrees with the universe up to
  `δ`.
* `SigTree.map`: elementary embeddings preserve the condition `SigTree`.
* `StrongAt.mem_proj_of_sigTree`: a real of `V[K]` in `p[J(T)]` is in `p[T]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Amalgamation

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l X Y T : V}

/-- **Amalgamation of the complements of one tree.** Let `l` be a limit ordinal, and let `T` have an
`η`-absolute complement `S_η` for each `η < l`. Then the sum of the trees `S_η` is an `l`-absolute
complement of `T`. -/
theorem IsAbsCompl.of_forall_mem (hl : IsLim l) (h : ∀ η, η ∈ l → IsAbsCompl η X Y T) : IsAbsCompl l X Y T := by
  have h2 : succ (succ ∅) ∈ l := hl.2.2 _ (hl.2.2 _ (empty_mem_lim hl))
  have h1 : ∀ κ : V, SizeLt (upair ∅ ∅) (κ ∪ succ (succ ∅)) := fun κ =>
    ⟨succ ∅, mem_union.2 (.inr (mem_succ.2 (.inr rfl))), leC_of_subset fun z hz => by
      rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)⟩
  obtain ⟨q, -, hq⟩ := exists_fn (R := fun κ q => AbsCompl (κ ∪ succ (succ ∅)) X Y (pfst q) T (psnd q)) l
    fun κ hκ => by
      obtain ⟨Z, S, h3⟩ := h _ (hl.1.union_mem hκ h2)
      exact ⟨opair Z S, by simpa using h3⟩
  let W : V := bigU l fun κ => pfst (app q κ)
  let Q : V := lam l fun κ => psnd (app q κ)
  have h3 : ∀ κ, κ ∈ l → AbsCompl (κ ∪ succ (succ ∅)) X Y W T (app Q κ) := fun κ hκ => by
    rw [show app Q κ = psnd (app q κ) from app_lam (F := fun κ => psnd (app q κ)) hκ]
    exact (hq κ hκ).enlarge (Subset.refl _) fun z hz => (mem_bigU).2 ⟨κ, hκ, hz⟩
  have hT := (h3 _ h2).left
  have hS : IsTr X (prod l W) (sumT X W l Q) := isTr_sumT fun κ hκ => (h3 κ hκ).right
  have h4 : ∀ x, x ∈ projM T X Y → x ∉ projM (sumT X W l Q) X (prod l W) := fun x hx hx' => by
    obtain ⟨κ, hκ, hx'⟩ := mem_projM_sumT (fun κ hκ => (h3 κ hκ).right) hx'
    rw [(h3 κ hκ).ground (h1 κ)] at hx
    exact (mem_sdiff.1 hx).2 hx'
  refine ⟨_, _, hT, hS, fun ℙ hℙ G => SetModel.ext fun x => ⟨fun hx => mem_sdiff.2
    ⟨projM_subset _ hx, projM_disjoint_ext hT hS h4 G x hx⟩, fun hx => ?_⟩⟩
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  obtain ⟨α, hα, hℙα⟩ := hℙ
  have hκ := hl.2.2 α hα
  rw [(h3 _ hκ).generic ℙ ⟨α, mem_union.2 (.inl (mem_succ.2 (.inr rfl))), hℙα⟩ G]
  exact mem_sdiff.2 ⟨hx, fun h7 => hx' (mem_projM_map_sumT G.chkEmb (h3 _ hκ).right hκ h7)⟩

end Amalgamation

section Levels

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZFC N] [IsZF W] [IsZF U]
  [Countable N] {e : EndEmb N U} {i : EndEmb W U} {l : N}

/-- **Trees that complement each other on the reals of a larger model.** Let the levels of `N` below
`l` be countable sets of `W`. Trees of `N` with disjoint projections that cover the reals of `W` are
`l`-absolute complements in `N`: a poset of size less than `l` has generic filters in `W` below any
condition. -/
theorem _root_.SetModel.CtblLevels.absCompl (h : CtblLevels e i l) {Y Z T S : N} (hT : IsTreeOn T Y)
    (hS : IsTreeOn S Z) (hd : ∀ x, x ∈ proj T Y → x ∉ proj S Z)
    (hc : ∀ z, z ∈ Rl W → i z ∈ proj (e T) (e Y) ∨ i z ∈ proj (e S) (e Z)) : AbsCompl l omega Y Z T S := by
  have hcov : ∀ {ℚ : ForcingNotion N}, ℚ.P ∈ Vs l → ∀ (G : Generic ℚ) (x : G.Ext), IsFunc x omega omega →
      x ∈ proj (G.chkEmb T) (G.chkEmb Y) ∨ x ∈ proj (G.chkEmb S) (G.chkEmb Z) := fun {ℚ} hQ G x hx => by
    by_contra hcon
    obtain ⟨a, rfl⟩ := G.val_surjective x
    have hU : UP.{u} fun _ (c : Fin 5 → _) =>
        IsFunc (c 0) omega omega ∧ ¬ (c 0 ∈ proj (c 1) (c 2) ∨ c 0 ∈ proj (c 3) (c 4)) := by prove_up
    obtain ⟨q, hq, h1⟩ := hU.exists_forced G ![a, chk T, chk Y, chk S, chk Z] ⟨hx, hcon⟩
    obtain ⟨k, s, hk, hs⟩ := h.exists_generic hQ (G.mem_P hq)
    obtain ⟨h2, h3⟩ : IsFunc (k.val a) omega omega ∧
      ¬ (k.val a ∈ proj (k.chkEmb T) (k.chkEmb Y) ∨ k.val a ∈ proj (k.chkEmb S) (k.chkEmb Z)) := h1 k hk
    obtain ⟨z, hz, h4⟩ :=
      h.exists_real_of_inExt hQ hs (hs.emb.mem_Rl_iff.2 (mem_Rl.2 h2)) (hs.inExt_iff.2 ⟨_, rfl⟩)
    refine h3 ((hc z hz).imp ?_ ?_) <;> rw [← h4, ← hs.emb_chk, ← hs.emb_chk]
    · exact (hs.emb.mem_proj_iff (k.chkEmb.isTreeOn hT)).1
    · exact (hs.emb.mem_proj_iff (k.chkEmb.isTreeOn hS)).1
  refine ⟨hT, hS, fun ℙ ⟨γ, hγ, hℙ⟩ J => ?_⟩
  obtain ⟨ℙ', J', e', h1, -, h2⟩ := exists_small_copy hℙ J
  have h3 : ℙ'.P ∈ Vs l := isTrans_mem_Vs h.isLim h1 (ord_mem_Vs h.isLim hγ)
  let i' := equivEmb e'
  have h6 : ∀ x, i' (J'.chkEmb x) = J.chkEmb x := h2
  refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨projM_subset _ hx, projM_disjoint_ext hT hS hd J x hx⟩,
    fun hx => ?_⟩
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  obtain ⟨y, rfl⟩ : ∃ y, i' y = x := e'.surjective x
  rw [J.chkEmb.map_omega] at hx hx' ⊢
  rw [projM_omega, ← h6, ← h6] at hx' ⊢
  rw [i'.mem_proj_iff (J'.chkEmb.isTreeOn hS)] at hx'
  rw [i'.mem_proj_iff (J'.chkEmb.isTreeOn hT)]
  exact (hcov h3 J' y (i'.isReal_iff.1 (mem_funcs.1 hx))).resolve_right hx'

end Levels

section Correctness

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l A : V} {ℙ : ForcingNotion V}

/-- **Theorem 6.1 with a real parameter.** The parameter `x` is coded in the predicate, as the set
`{x}`. -/
theorem sigHom_iff_ext_real (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ)
    {A' : G.Ext} (hA' : Continues l G A A') (φ : (LP 2).BoundedFormula Empty 1) {x : V} (hx : x ∈ Rl V) :
    (∃ B, B ∈ HomLt l omega ∧ HCSatR ![A, B] φ ![x]) ↔
      ∃ B, B ∈ HomLt (G.chkEmb l) omega ∧ HCSatR ![A', B] φ ![G.chkEmb x] := by
  obtain ⟨χ, hχ⟩ : HP.{u} fun M (E : Fin 2 → M) (_ : Fin 0 → HC M) => ∃ y : HC M,
      y.1 ∈ secR (E 0) (num 1) ∧ HCSat ![secR (E 0) (num 0), E 1] φ ![y] := by
    refine .ex (.and (.mem_secR 0 1 (Fin.last 0)) ?_)
    refine (HP.subst φ (fun M E => ![secR (E 0) (num 0), E 1]) fun i {m} j => ?_).congr
      fun M E c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))
    fin_cases i
    · exact .mem_secR 0 0 j
    · exact .pred 1 j
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {E D B x : W}, secR E (num 0) = D →
      secR E (num 1) = upair x x → (HCSat ![E, B] χ ![] ↔ HCSatR ![D, B] φ ![x]) := by
    intro W _ _ E D B x h0 h1
    rw [← hχ ⟨W⟩ ![E, B] ![] ]
    change (∃ y : HC W, y.1 ∈ secR E (num 1) ∧ HCSat ![secR E (num 0), B] φ ![y]) ↔ _
    rw [h0, h1]
    constructor
    · rintro ⟨y, hy, h1⟩
      rw [mem_upair, or_self] at hy
      exact ⟨![y], fun i => by fin_cases i; exact hy, h1⟩
    · rintro ⟨c, hc, h1⟩
      refine ⟨c 0, by rw [mem_upair, or_self]; exact hc 0, ?_⟩
      rwa [show ![c 0] = c from funext fun i => by fin_cases i; rfl]
  have h0 : ∀ i, IsExtn l G ((![A, upair x x] : Fin 2 → V) i)
      ((![A', upair (G.chkEmb x) (G.chkEmb x)] : Fin 2 → G.Ext) i) := fun i => by
    fin_cases i
    exacts [.of_continues hl hℙ hA hA', .singleton hl hℙ G hx]
  obtain ⟨E, E', h1, h2, h3⟩ := exists_isExtn_sct hl hℙ h0
  obtain ⟨E'', h4⟩ := exists_continues hl h1.1 G
  obtain rfl := h1.unique (.of_continues hl hℙ h1.1 h4) hl
  have h5 := sigHom_iff_ext hl h1.1 hℙ G h4 χ
  refine (exists_congr fun B => and_congr_right fun _ => ?_).trans (h5.trans
    (exists_congr fun B => and_congr_right fun _ => ?_))
  · exact (key (h2 0) (h2 1)).symm
  · exact key (h3 0) (h3 1)

end Correctness

section Transfer

/-- **Absolute complements in a larger model.** Let `A` be an inner model of `B` that contains the
sets of `V_δ` of `B`, for a limit ordinal `δ`. Trees of `A` that are `l`-absolute complements in
`A`, where `δ ⊆ l`, are `δ`-absolute complements in `B`: a filter that is generic over `B` is
generic over `A`, and the reals of its extension of `B` have names in `V_δ`. -/
theorem AbsCompl.of_endEmb {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B] [Countable B]
    (e : EndEmb A B) {δ : B} (hδ : IsLim δ) (hω : omega ∈ δ) (hcov : ∀ x, x ∈ Vs δ → ∃ a, e a = x) {l : A}
    (hl : δ ⊆ e l) {Y Z T U : A} (h : AbsCompl l omega Y Z T U) : AbsCompl δ omega (e Y) (e Z) (e T) (e U) := by
  have hT := e.isTr h.left
  have hU := e.isTr h.right
  rw [e.map_omega] at hT hU
  refine ⟨hT, hU, fun ℙ ⟨α, hα, hℙ⟩ G => ?_⟩
  obtain ⟨ℚ, H, E, h1, h2, h3⟩ := exists_small_copy hℙ G
  have hαV := ord_mem_Vs hδ hα
  have hQ : ℚ.P ∈ Vs δ := isTrans_mem_Vs hδ h1 hαV
  obtain ⟨ℚ, rfl⟩ := Generic.exists_mapF e ℚ (hcov _ hQ)
    (hcov _ (isTrans_mem_Vs hδ h2 (prod_mem_Vs hδ hαV hαV)))
  obtain ⟨F, -, hF⟩ := H.exists_pullExt e
  have hs : SizeLt ℚ.P l := by
    obtain ⟨α, hα', rfl⟩ := e.mem_map.1 (hl _ hα)
    exact ⟨α, hα', leC_of_subset (e.subset_iff.1 h1)⟩
  have h4 := h.generic ℚ hs (H.pull e)
  let i := equivEmb E
  have h5 : ∀ a, i (F ((H.pull e).chkEmb a)) = G.chkEmb (e a) := fun a => by rw [hF]; exact h3 _
  refine SetModel.ext fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, i y = x := E.surjective x
  by_cases hy : IsFunc y omega omega
  · obtain ⟨z, rfl⟩ := H.exists_eq_pullExt e hF hδ hcov hQ
      (prod_mem_Vs hδ (ord_mem_Vs hδ hω) (ord_mem_Vs hδ hω))
      (by rw [H.chkEmb.map_prod, H.chkEmb.map_omega]; exact hy.1)
    have h6 : ∀ {T Y : A}, IsTr omega Y T → (i (F z) ∈ projM (G.chkEmb (e T)) omega (G.chkEmb (e Y)) ↔
        z ∈ projM ((H.pull e).chkEmb T) omega ((H.pull e).chkEmb Y)) := fun {T Y} hT => by
      have hT' : IsTreeOn ((H.pull e).chkEmb T) ((H.pull e).chkEmb Y) := (H.pull e).chkEmb.isTreeOn hT
      rw [projM_omega, projM_omega, ← h5, ← h5, i.mem_proj_iff (F.isTreeOn hT'), F.mem_proj_iff hT']
    rw [(H.pull e).chkEmb.map_omega] at h4
    rw [G.chkEmb.map_omega, h6 h.left, mem_sdiff, h6 h.right, h4, mem_sdiff, mem_funcs, mem_funcs,
      i.isReal_iff, F.isReal_iff]
  · have hx : ¬ IsFunc (i y) omega omega := fun h => hy (i.isReal_iff.1 h)
    rw [G.chkEmb.map_omega]
    exact iff_of_false (fun h => hx (mem_projM.1 h).1) fun h => hx (mem_funcs.1 (mem_sdiff.1 h).1)

theorem hcSatR_real_iff {W : Type u} [L.Structure W] [IsZF W] {k : ℕ} {E : Fin k → W}
    {φ : (LP k).BoundedFormula Empty 1} {x : W} (hx : x ∈ Rl W) :
    HCSatR E φ ![x] ↔ HCSat E φ fun _ => ⟨x, isHC_of_real hx⟩ := by
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ⟨_, fun i => by fin_cases i; rfl, h⟩⟩
  rwa [show c = fun _ => ⟨x, isHC_of_real hx⟩ from funext fun i => by
    fin_cases i; exact Subtype.ext (hc 0)] at h

/-- Satisfaction in `(HC, ∈, A, B)` at a real, for two models with the same reals. -/
theorem hcSatR_iff_of_emb {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (e : EndEmb A B)
    (hR : ∀ r, r ∈ Rl B → ∃ x, e x = r) {C D : A} {C' D' : B} (hC : ∀ x, e x ∈ C' ↔ x ∈ C)
    (hD : ∀ x, e x ∈ D' ↔ x ∈ D) (φ : (LP 2).BoundedFormula Empty 1) {x : A} (hx : x ∈ Rl A) :
    HCSatR ![C, D] φ ![x] ↔ HCSatR ![C', D'] φ ![e x] := by
  rw [hcSatR_real_iff hx, hcSatR_real_iff (e.mem_Rl_iff.2 hx)]
  refine HCSat.iff_of_emb e hR (fun i x _ => ?_) φ _ _ fun _ => rfl
  fin_cases i
  exacts [hC x, hD x]

end Transfer

section SigTree

variable {V : Type u} [L.Structure V]

/-- The projection of the tree `T` on `ω × γ` is the set of the reals `x` for which there is a `B ∈
Hom_{<l}` with `(HC, ∈, p[S], B) ⊨ φ[x]`, where `S` is a tree on `ω × Y`. -/
def SigAt [IsZF V] (φ : (LP 2).BoundedFormula Empty 1) (l Y S γ T : V) : Prop :=
  ∀ x, x ∈ Rl V → (x ∈ proj T γ ↔ ∃ B, B ∈ HomLt l omega ∧ HCSatR ![proj S Y, B] φ ![x])

/-- The condition `SigAt φ` holds in every generic extension of the universe by a forcing notion in
`V_l`: there `p[T]` is the set of the reals `x` with `(HC, ∈, p[S], B) ⊨ φ[x]` for some `B ∈
Hom_{<l}`.

In the proof of Theorem 9.3 of the paper this is the statement about `M[g][h]` that is "phrased as a
statement about the collapse up to `λ`", with the witnesses `B` in `Hom_{<l}` that Lemma 7.4 gives.
-/
def SigTree [IsZF V] (φ : (LP 2).BoundedFormula Empty 1) (l Y S γ T : V) : Prop :=
  ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs l → ∀ H : Generic ℙ,
    SigAt φ (H.chkEmb l) (H.chkEmb Y) (H.chkEmb S) (H.chkEmb γ) (H.chkEmb T)

theorem UP.sigAt (φ : (LP 2).BoundedFormula Empty 1) :
    UP.{u} fun _ (c : Fin 5 → _) => SigAt φ (c 0) (c 1) (c 2) (c 3) (c 4) := by
  have h1 : UP.{u} fun M (c : Fin 7 → M) => HCSat' ![proj (c 2) (c 1), c 6] φ ![c 5] :=
    (UP.hcSat φ (A := ![fun M c => proj (c 2) (c 1), fun M c => c 6]) (x := ![fun M c => c 5])
      (Fin.forall_fin_two.2 ⟨show UT fun M c => proj (c 2) (c 1) by prove_up, UT.var _⟩)
      fun i => by fin_cases i; exact UT.var _).congr fun M c => by
        refine iff_of_eq ?_
        congr 1
        · funext i; fin_cases i <;> rfl
        · funext i; fin_cases i; rfl
  have h2 : UP.{u} fun M (c : Fin 7 → M) => c 6 ∈ HomLt (c 0) omega := by prove_up
  have h3 : UP.{u} fun M (c : Fin 6 → M) => ∃ B, B ∈ HomLt (c 0) omega ∧
      HCSat' ![proj (c 2) (c 1), B] φ ![c 5] := .ex (h2.and h1)
  have h4 : UP.{u} fun M (c : Fin 6 → M) => c 5 ∈ proj (c 4) (c 3) := by prove_up
  have h5 : UP.{u} fun M (c : Fin 6 → M) => c 5 ∈ Rl M := by prove_up
  exact .all (h5.imp (h4.iff h3))

/-- One formula defines the condition `SigTree φ` in all countable models. -/
theorem exists_formula_sigTree (φ : (LP 2).BoundedFormula Empty 1) : ∃ χ : L.BoundedFormula Empty 5,
    ∀ (V : Type u) [L.Structure V] [IsZF V] [Countable V] (c : Fin 5 → V),
      SigTree φ (c 0) (c 1) (c 2) (c 3) (c 4) ↔ χ.Realize Empty.elim c := by
  obtain ⟨ψ, hψ⟩ := UP.sigAt.{u} φ
  have h : UP.{u} fun M (c : Fin 5 → M) => ∀ P R, IsPoset P R → P ∈ Vs (c 0) → ∀ p, p ∈ P →
      Forces P R ψ p fun i : Fin 5 => chk (c i) := by
    refine UP.all (UP.all (UP.imp (by prove_up) (UP.imp (by prove_up) (UP.all (UP.imp (by prove_up)
      (UP.forces ψ (by prove_up) (by prove_up) (by prove_up) fun i => ?_))))))
    fin_cases i <;> prove_up
  obtain ⟨χ, hχ⟩ := h
  refine ⟨χ, fun V _ _ _ c => Iff.trans ?_ (hχ ⟨V⟩ c)⟩
  have key : ∀ (ℙ : ForcingNotion V) (H : Generic ℙ),
      SigAt φ (H.chkEmb (c 0)) (H.chkEmb (c 1)) (H.chkEmb (c 2)) (H.chkEmb (c 3)) (H.chkEmb (c 4)) ↔
        ψ.Realize Empty.elim fun i : Fin 5 => H.val (chk (c i)) :=
    fun ℙ H => hψ ⟨H.Ext⟩ fun i => H.val (chk (c i))
  constructor
  · exact fun h1 P R hP hs p hp => (forces_iff (ℙ := ⟨P, R, hP⟩)).2
      ⟨hp, fun H _ => (key ⟨P, R, hP⟩ H).1 (h1 ⟨P, R, hP⟩ hs H)⟩
  · intro h1 ℙ hs G
    obtain ⟨p, hp⟩ := G.exists_mem
    exact (key ℙ G).2 ((forces_iff.1 (h1 ℙ.P ℙ.R ℙ.isPoset hs p (G.mem_P hp))).2 G hp)

/-- Elementary embeddings preserve the condition `SigTree φ`. -/
theorem SigTree.map [IsZF V] [Countable V] {W : Type u} [L.Structure W] [IsZF W] [Countable W] (J : V ↪ₑ[L] W)
    {φ : (LP 2).BoundedFormula Empty 1} {l Y S γ T : V} (h : SigTree φ l Y S γ T) :
    SigTree φ (J l) (J Y) (J S) (J γ) (J T) := by
  obtain ⟨χ, hχ⟩ := exists_formula_sigTree.{u} φ
  have h1 := (J.map_boundedFormula χ Empty.elim ![l, Y, S, γ, T]).2 ((hχ V _).1 h)
  refine (hχ W ![J l, J Y, J S, J γ, J T]).2 ?_
  convert h1 using 1
  funext i; fin_cases i <;> rfl

end SigTree

section Main

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V]

omit [Countable V] in
theorem IsLimWoodin.sizeLt_of_mem_Vs {l X : V} (hl : IsLimWoodin l) (hX : X ∈ Vs l) : SizeLt X l := by
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hX
  obtain ⟨α, hα, h2⟩ := IsBeth.sizeLt_Vs (IsLimWoodin.isBeth hl) hξ
  exact ⟨α, hα, (leC_of_subset h1).trans h2⟩

/-- **The main claim in the proof of Theorem 9.3.** Let `J : V → W` witness that `κ` is `δ`-strong,
`κ < δ < l`, and let the tree `T` satisfy `SigTree φ`. Let `V[K]` be an extension by a forcing
notion in `V_δ` in which `Hom_{γ₀} = Hom_{<l}`, and let there be Woodin cardinals `γ₀ < δ₀ < δ₁ <
δ`, where `δ₀` is greater than the size of the forcing notion. A real `x` of `V[K]` in `p[J(T)]` is
in `p[T]`.

As `J` is elementary, `W[K]` has a `B ∈ Hom_{<J(l)}` with `(HC, ∈, p[J(S)], B) ⊨ φ[x]`. The models
`W[K]` and `V[K]` agree up to `δ`, so `B` is `δ`-universally Baire in `V[K]`. By the two Woodin
cardinals `B` is in `Hom_{γ₀} = Hom_{<l}` of `V[K]`. In `V[K]` the trees `J(S)` and `S` have the
same projection, so `(HC, ∈, p[S], B) ⊨ φ[x]` in `V[K]`, and `x ∈ p[T]`.

The paper takes the collapse up to `λ` over `M[g][h]`, which presupposes `j(λ) = λ`. Here `B` is
only `J(l)`-universally Baire in `W[K]`, and `δ < J(l)` is enough. -/
theorem StrongAt.mem_proj_of_sigTree {W : Type u} [L.Structure W] [IsZFC W] {i : EndEmb W V} {J : V ↪ₑ[L] W}
    {φ : (LP 2).BoundedFormula Empty 1} {l κ δ Y S γ T : V} (hs : StrongAt κ δ i J) (hl : IsLimWoodin l)
    (hδ : IsWoodin δ) (hκδ : κ ∈ δ) (hδl : δ ∈ l) (hS : IsAbsCompl l omega Y S) (hT : IsTreeOn T γ)
    (h : SigTree φ l Y S γ T) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) (K : Generic ℙ)
    {γ₀ δ₀ δ₁ : V} (hγ₀ : Hom (K.chkEmb γ₀) omega = HomLt (K.chkEmb l) omega) (hδ₀ : IsWoodin δ₀)
    (hγδ : γ₀ ∈ δ₀) (hPδ : SizeLt ℙ.P δ₀) (hδ₁ : IsWoodin δ₁) (hδδ : δ₀ ∈ δ₁) (hδδ' : δ₁ ∈ δ) {x : K.Ext}
    (hx : x ∈ proj (K.chkEmb (i (J T))) (K.chkEmb (i (J γ)))) : x ∈ proj (K.chkEmb T) (K.chkEmb γ) := by
  have : Countable W := Function.Injective.countable (f := i) fun a b h => i.eq_iff.1 h
  have hlim : IsLim δ := hδ.1.1.1
  have hlO : IsOrd l := hl.1.1
  have hω : omega ∈ δ := hδ.1.2.1
  have hsub : Vs δ ⊆ Vs l := Vs_mono hlim.1 hlO (hlO.1 _ hδl)
  have hPl := hl.sizeLt_of_mem_Vs (hsub _ hP)
  obtain ⟨Z, U, hSU⟩ := hS
  obtain ⟨ℙ, rfl⟩ := Generic.exists_mapF i ℙ (hs.sub _ hP) (hs.sub _ hR)
  obtain ⟨E, hE1, hE⟩ := K.exists_pullExt i
  -- the models `W[K]` and `V[K]` agree up to `δ`
  have hcov : ∀ x, x ∈ Vs (K.chkEmb δ) → ∃ a, E a = x := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := K.exists_name_of_isReg hδ.1.1 hP hx
    obtain ⟨w, rfl⟩ := hs.sub c hc
    exact ⟨_, hE1 w⟩
  have hlimK : IsLim (K.chkEmb δ) := K.chkEmb.isLim_iff.2 hlim
  have hωK : omega ∈ K.chkEmb δ := by rw [← K.chkEmb.map_omega]; exact K.chkEmb.mem_iff.2 hω
  have hRl : ∀ r, r ∈ Rl K.Ext → ∃ a, E a = r := fun r hr => hcov r
    (isTrans_mem_Vs hlimK (mem_Rl.1 hr).1 (prod_mem_Vs hlimK (ord_mem_Vs hlimK hωK) (ord_mem_Vs hlimK hωK)))
  obtain ⟨x, rfl⟩ := hRl x (mem_Rl.2 (mem_proj.1 hx).1)
  have hxR : x ∈ Rl (K.pull i).Ext := E.mem_Rl_iff.1 (mem_Rl.2 (mem_proj.1 hx).1)
  have hTJ : IsTreeOn (J T) (J γ) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T, γ]).2 hT
  rw [← hE, ← hE, E.mem_proj_iff ((K.pull i).chkEmb.isTreeOn hTJ)] at hx
  -- the elementarity of `J`
  have hlJ : IsLimWoodin (J l) := (UP.map_iff (P := fun _ c => IsLimWoodin (c 0)) (by prove_up) J ![l]).2 hl
  have hPJ : ℙ.P ∈ Vs (J l) := Vs_mono hs.isOrd_J hlJ.1.1
    (hlJ.1.1.1 _ ((emb_mem_iff J).2 (hlO.trans hκδ hδl))) _ (hs.mem_VsJ hP)
  obtain ⟨B, hB, hφ⟩ := (h.map J ℙ hPJ (K.pull i) x hxR).1 hx
  rw [homLt_eq_uBk (hlJ.ext (hlJ.sizeLt_of_mem_Vs hPJ) (K.pull i))] at hB
  obtain ⟨YB, TB, ⟨ZB, UB, hBt⟩, rfl⟩ := mem_UBk.1 hB
  -- `B` is in `Hom_{<l}` of `V[K]`
  have h1 : AbsCompl (K.chkEmb δ) omega (E YB) (E ZB) (E TB) (E UB) := by
    refine hBt.of_endEmb E hlimK hωK hcov ?_
    rw [hE, K.chkEmb.subset_iff]
    refine (i.isOrd_iff.2 hlJ.1.1).1 _ ?_
    exact (i.isOrd_iff.2 hlJ.1.1).trans hs.l_mem (i.mem_iff.2 ((emb_mem_iff J).2 (hlO.trans hκδ hδl)))
  have hPδ₁ : SizeLt (i.mapF ℙ).P δ₁ := let ⟨α, hα, h2⟩ := hPδ; ⟨α, hδ₁.1.1.1.1.trans hα hδδ, h2⟩
  have hδ₁K := hδ₁.chkEmb hPδ₁ K
  obtain ⟨δ', hδ', hδ'δ⟩ := Leftmost.exists_isPlus hδ₁K.1
  have hPδ' : SizeLt (i.mapF ℙ).P δ := let ⟨α, hα, h2⟩ := hPδ₁; ⟨α, hlim.1.trans hα hδδ', h2⟩
  have h2 : projM (E TB) omega (E YB) ∈ HomLt (K.chkEmb l) omega :=
    mem_homLt_of_isUBk hγ₀ (hδ₀.chkEmb hPδ K) (K.chkEmb.mem_iff.2 hγδ) hδ₁K (K.chkEmb.mem_iff.2 hδδ) hδ'
      ⟨_, _, ⟨_, _, h1.mono (hlimK.1.1 _ (hδ'δ _ (hδ.chkEmb hPδ' K).1 (K.chkEmb.mem_iff.2 hδδ')))⟩, rfl⟩
  refine (h (i.mapF ℙ) (hsub _ hP) K (E x) (E.mem_Rl_iff.2 hxR)).2 ⟨_, h2, ?_⟩
  refine (hcSatR_iff_of_emb E hRl (fun y => ?_) (fun y => ?_) φ hxR).1 hφ
  · have hSJ : IsTreeOn (J S) (J Y) :=
      (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![S, Y]).2 hSU.left
    have h3 := hSU.generic (i.mapF ℙ) hPl K
    rw [K.chkEmb.map_omega] at h3
    rw [← hs.mem_proj_J_iff hlim hω K hP hR (hSU.mono (hlO.1 _ (hlO.trans hκδ hδl))) h3, ← hE, ← hE,
      E.mem_proj_iff ((K.pull i).chkEmb.isTreeOn hSJ)]
  · exact E.mem_proj_iff hBt.left

/-- **The tree has a complement in the extension by `Col(ω, 2^(2^κ))`.** Let `l` be a limit of
Woodin cardinals and let `κ < l` be `<l`-strong. A tree `T` that satisfies `SigTree φ` for an
`l`-absolutely complemented tree `S` is `l`-absolutely complemented in `V[g]`, for every generic
filter `g` on `Col(ω, 2^(2^κ))`.

For each Woodin cardinal `η < l` above `κ` the `η`-absolute complement of `T` is the `δ`-absolute
complement `S_η` of `J(T)` of Theorem 4.5, where `J : V → M` witnesses that `κ` is `δ`-strong for a
large `δ < l`. The trees `S_η` are amalgamated (`IsAbsCompl.of_forall_mem`).

Departure from the paper: the paper chooses `γ` such that every condition of `Col(ω, η)` forces
`Hom_γ = Hom_{<l}` over `V[g]`. Here `γ` is chosen for one extension `V[g][H]`, for a filter `H` on
`Col(ω, η)`. That is enough, since the posets of size less than `η` have generic filters in
`V[g][H]` below any condition (`CtblLevels.absCompl`). -/
theorem SigTree.isAbsCompl {φ : (LP 2).BoundedFormula Empty 1} {l κ μ Y S γ T : V} (h : SigTree φ l Y S γ T)
    (hl : IsLimWoodin l) (hκ : IsLtStrong l κ) (hμ : IsCardOf (power (power κ)) μ) (hS : IsAbsCompl l omega Y S)
    (hT : IsTreeOn T γ) (g : Generic (colOm μ)) :
    IsAbsCompl (g.chkEmb l) omega (g.chkEmb γ) (g.chkEmb T) := by
  have hlO : IsOrd l := hl.1.1
  have hμl : ∀ {δ}, IsWoodin δ → κ ∈ δ → μ ∈ δ := fun hδ h => mem_of_leC_Vs hδ.1.1.1 hδ.1.Vs_leC
    (power_mem_Vs hδ.1.1.1 (power_mem_Vs hδ.1.1.1 (ord_mem_Vs hδ.1.1.1 h))) hμ.1 hμ.2.2
  refine .of_forall_mem (g.chkEmb.isLim_iff.2 hl.1) fun η' hη' => ?_
  obtain ⟨η₀, hη₀, rfl⟩ := g.chkEmb.mem_map.1 hη'
  obtain ⟨η, hηl, h0η, hκη, hη⟩ := hl.exists_above hη₀ hκ.1
  have hlimη : IsLim η := hη.1.1.1
  have hμη := hμl hη hκη
  have hgη : (colOm μ).P ∈ Vs η := omP_mem_Vs hlimη hη.1.2.1 hμη
  have hηg : IsWoodin (g.chkEmb η) := hη.chkEmb (sizeLt_of_mem_Vs hlimη hη.1.Vs_leC hgη) g
  suffices h1 : IsAbsCompl (g.chkEmb η) omega (g.chkEmb γ) (g.chkEmb T) from
    let ⟨_, _, h2⟩ := h1; ⟨_, _, h2.mono (g.chkEmb.subset_iff.2 (hlimη.1.1 _ h0η))⟩
  -- a filter `H` on `Col(ω, η)` that is generic over `V[g]`, and the forcing notion of the two steps
  have hgl : (colOm μ).P ∈ Vs l := Vs_mono hlimη.1 hlO (hlO.1 _ hηl) _ hgη
  have hl' : IsLimWoodin (g.chkEmb l) := hl.ext (hl.sizeLt_of_mem_Vs hgl) g
  have hHl : (colOm (g.chkEmb η)).P ∈ Vs (g.chkEmb l) :=
    omP_mem_Vs hl'.1 hl'.omega_mem (g.chkEmb.mem_iff.2 hηl)
  obtain ⟨ℙ, hP, hR, hℙ⟩ := Generic.exists_iteration_small g hl.1 hgl (hl'.sizeLt_of_mem_Vs hHl)
  obtain ⟨H, -⟩ := exists_generic (colOm (g.chkEmb η)) (colOm (g.chkEmb η)).isPoset.1.choose_spec
  obtain ⟨K, E, hE, hEs⟩ := hℙ H
  obtain ⟨γ₀, hγ₀, h2⟩ := theorem3_7 (hl.ext (hl.sizeLt_of_mem_Vs hP) K)
  obtain ⟨γ₀, hγ₀l, rfl⟩ := K.chkEmb.mem_map.1 hγ₀
  -- the Woodin cardinals `δ₀ < δ₁ < δ`
  obtain ⟨ξ₁, hξ₁, h3⟩ := mem_Vs'.1 hP
  obtain ⟨ξ₂, hξ₂, h4⟩ := mem_Vs'.1 hR
  obtain ⟨δ₂, hδ₂l, hξ₁δ, hξ₂δ, hδ₂⟩ := hl.exists_above hξ₁ hξ₂
  obtain ⟨δ₀, hδ₀l, hγδ₀, hδ₂₀, hδ₀⟩ := hl.exists_above hγ₀l hδ₂l
  obtain ⟨δ₁, hδ₁l, hδ₀₁, hηδ₁, hδ₁⟩ := hl.exists_above hδ₀l hηl
  obtain ⟨δ, hδl, hδ₁δ, -, hδ⟩ := hl.exists_above hδ₁l hδ₁l
  have hlim : IsLim δ := hδ.1.1.1
  have hPδ₀ : ℙ.P ∈ Vs δ₀ := mem_Vs'.2 ⟨ξ₁, hδ₀.1.1.1.1.trans hξ₁δ hδ₂₀, h3⟩
  have hδ₀δ : δ₀ ∈ δ := hlim.1.trans hδ₀₁ hδ₁δ
  have hP' : ℙ.P ∈ Vs δ := mem_Vs'.2 ⟨ξ₁, hlim.1.trans (hδ₀.1.1.1.1.trans hξ₁δ hδ₂₀) hδ₀δ, h3⟩
  have hR' : ℙ.R ∈ Vs δ := mem_Vs'.2 ⟨ξ₂, hlim.1.trans (hδ₀.1.1.1.1.trans hξ₂δ hδ₂₀) hδ₀δ, h4⟩
  have hηδ : η ∈ δ := hlim.1.trans hηδ₁ hδ₁δ
  have hκδ : κ ∈ δ := hlim.1.trans hκη hηδ
  -- the tree of Theorem 4.5 for an embedding that witnesses that `κ` is `δ`-strong
  obtain ⟨M, J, hJ⟩ := hκ.2.2 δ hδl
  have : IsZFC (classSub M) := isZFC_of_emb hJ.emb
  have hs := hJ.strongAt
  obtain ⟨Z, U, hU⟩ := theorem4_5 ⟨hδ.1.1.isCard, hδ.1.Vs_leC, leC_of_subset fun α hα => ord_mem_Vs hlim hα⟩
    hκδ hJ hT hμ g
  have hlimg : IsLim (g.chkEmb δ) := g.chkEmb.isLim_iff.2 hlim
  have hωg : omega ∈ g.chkEmb δ := by rw [← g.chkEmb.map_omega]; exact g.chkEmb.mem_iff.2 hδ.1.2.1
  -- the levels of `V[g]` below `η` are countable in `V[g][H]`
  let e : EndEmb g.Ext K.Ext := E.comp H.chkEmb
  have he : ∀ x, e (g.chkEmb x) = K.chkEmb x := hE
  have hlev : CtblLevels e (EndEmb.id K.Ext) (g.chkEmb η) := by
    refine ⟨hηg.1.1.1, hηg.1.2.1, fun ξ hξ => ⟨e (Vs ξ), ?_, rfl⟩⟩
    obtain ⟨α, hα, h5⟩ := sizeLt_of_mem_Vs hηg.1.1.1 hηg.1.Vs_leC (Vs_mem_Vs hηg.1.1.1 hξ)
    have h6 : H.chkEmb (Vs ξ) ≼ᶜ omega := (H.chkEmb.leC (h5.trans (leC_of_subset
      (hηg.1.1.1.1.1 _ hα)))).trans (countable_of_colOm H)
    have h7 := E.leC h6
    rwa [E.map_omega] at h7
  refine ⟨Z, U, hlev.absCompl (g.chkEmb.isTreeOn hT) hU.right (fun x hx hx' => ?_) fun z hz => ?_⟩
  · have h5 : x ∈ projM (g.chkEmb (J T)) omega (g.chkEmb (J γ)) := hs.proj_subset hT g.chkEmb hx
    rw [hU.ground ⟨omega, hωg, leC_of_subset fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ empty_mem_omega⟩] at h5
    exact (mem_sdiff.1 h5).2 hx'
  · refine or_iff_not_imp_right.2 fun h5 => ?_
    change z ∈ proj (e (g.chkEmb T)) (e (g.chkEmb γ))
    rw [he, he]
    refine hs.mem_proj_of_sigTree hl hδ hκδ hδl hS hT h hP' hR' K h2 hδ₀ hγδ₀
      (sizeLt_of_mem_Vs hδ₀.1.1.1 hδ₀.1.Vs_leC hPδ₀) hδ₁ hδ₀₁ hδ₁δ ?_
    obtain ⟨y, rfl⟩ := hEs z
    have hδg : IsWoodin (g.chkEmb δ) := hδ.chkEmb (sizeLt_of_mem_Vs hlim hδ.1.Vs_leC
      (Vs_mono hlimη.1 hlim.1 (hlim.1.1 _ hηδ) _ hgη)) g
    have h6 := hU.generic (colOm (g.chkEmb η)) (sizeLt_of_mem_Vs hlimg hδg.1.Vs_leC
      (omP_mem_Vs hlimg hωg (g.chkEmb.mem_iff.2 hηδ))) H
    rw [H.chkEmb.map_omega, projM_omega, projM_omega] at h6
    have hTJ : IsTreeOn (H.chkEmb (g.chkEmb (J T))) (H.chkEmb (g.chkEmb (J γ))) := H.chkEmb.isTreeOn hU.left
    change E y ∈ proj (K.chkEmb (J T)) (K.chkEmb (J γ))
    rw [← he, ← he]
    refine (E.mem_proj_iff hTJ).2 ?_
    rw [h6]
    exact mem_sdiff.2 ⟨mem_funcs.2 (E.isReal_iff.1 (mem_Rl.1 hz)), fun h7 => h5
      ((E.mem_proj_iff (H.chkEmb.isTreeOn hU.right)).2 h7)⟩

end Main

end DerivedModel
