module

public import DerivedModel.Section4.Strong
public import DerivedModel.Section4.StrongSig
public import DerivedModel.Section4.StrongFormulas
public import Mathlib.Data.Finset.Sort

/-!
# Absoluteness from strong cardinals

Corollaries 4.7 and 4.8 of J. R. Steel, *The derived model theorem*.

* `sigU V n` is the universal `Σ¹_{n+1}` set: the real `z` codes the pair of a code `e` and a real `x`,
  and `e` codes a closed set of pairs of reals by a continuous function (`cf`). Every `Σ¹_{n+1}` set of
  reals, with real parameters, is a section of `sigU V n`.
* `IsStrongCard κ`: the cardinal `κ` is `l`-strong for arbitrarily large `l`, by embeddings in classes
  that are closed under `ω`-sequences.
* `HasStrongs n κ`: there are `n` strong cardinals that are at most `κ`.
* `IsInfUB A`: the set `A` of reals is `κ`-universally Baire for all `κ`.

The proofs follow the induction of the paper. The Shoenfield tree and the Martin-Solovay tree of a
strong cardinal give a pair of trees for the universal `Σ¹₂` set and all small extensions (`HasTr.sig`).
Each strong cardinal, in increasing order, adds one real quantifier (`HasTr.of_prj`), so there are pairs
of trees for the universal `Σ¹_{n+3}` set in the extension (`HasStrongs.hasTr`), and trees for the
universal `Σ¹_{n+4}` set. Projections of trees are absolute between models with a common inner model
that contains the tree and the real.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

section Defs

variable (V : Type u) [L.Structure V] [IsZF V]

/-- The universal `Σ¹_{n+1}` set of reals. -/
noncomputable def sigU : ℕ → V
  | 0 => sep (Rl V) fun z => ∃ y, y ∈ Rl V ∧ ∀ k, k ∈ (omega : V) →
      app (cf (evn z) (jn (odd z) y)) k = ∅
  | n + 1 => sep (Rl V) fun z => ∃ y, y ∈ Rl V ∧ jn (evn z) (jn (odd z) y) ∉ sigU n

variable {V}

/-- The set `A` of reals is `Σ¹_{n+1}` in a real parameter. -/
def IsSig (n : ℕ) (A : V) : Prop :=
  ∃ e, e ∈ Rl V ∧ A = sep (Rl V) fun x => jn e x ∈ sigU V n

/-- The set `A` of reals is `∞`-universally Baire. -/
def IsInfUB (A : V) : Prop := ∀ κ, IsCard κ → IsUBk κ omega A

/-- The cardinal `κ` is strong. -/
def IsStrongCard (κ : V) : Prop := IsCard κ ∧ ∀ α, IsOrd α → ∃ l, α ∈ l ∧ IsCardOf (Vs l) l ∧
  ∃ (M : V → Prop) (J : V → V), WitnessesStrong κ l M J ∧ OmegaClosed M

/-- There are `n` strong cardinals that are at most `κ`. -/
def HasStrongs (n : ℕ) (κ : V) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, IsStrongCard (f i) ∧ f i ⊆ κ

end Defs

/-! ### The universal sets -/

theorem mem_sigU_zero {V : Type u} [L.Structure V] [IsZF V] {z : V} : z ∈ sigU V 0 ↔ z ∈ Rl V ∧
    ∃ y, y ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → app (cf (evn z) (jn (odd z) y)) k = ∅ := mem_sep

theorem mem_sigU_succ {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {z : V} : z ∈ sigU V (n + 1) ↔
    z ∈ Rl V ∧ ∃ y, y ∈ Rl V ∧ jn (evn z) (jn (odd z) y) ∉ sigU V n := mem_sep

/-- The sets `sigR n` are the universal sets. -/
theorem sigR_S {V : Type u} [L.Structure V] [IsZF V] : ∀ n, (sigR n).S ⟨V⟩ = sigU V (n + 1)
  | 0 => SetModel.ext fun z => by
    refine evP.mem_sigS.trans ?_
    rw [mem_sigU_succ]
    refine and_congr_right fun hz => exists_congr fun y => and_congr_right fun hy => ?_
    have h1 := jn_mem (evn_mem hz) (jn_mem (odd_mem hz) hy)
    rw [mem_sigU_zero, and_iff_right h1, evn_jn (evn_mem hz) (jn_mem (odd_mem hz) hy),
      odd_jn (evn_mem hz) (jn_mem (odd_mem hz) hy)]
    push Not
    exact forall_congr' fun y' => imp_congr_right fun hy' => exists_evP_iff hz hy hy'
  | n + 1 => SetModel.ext fun z => by rw [mem_sigR_succ, mem_sigU_succ, sigR_S n]

/-! ### The trees -/

section Strongs

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem IsStrongCard.isStr {κ : V} (h : IsStrongCard κ) : IsStr κ := fun α hα => by
  obtain ⟨l, hl, hlV, M, J, hJ, -⟩ := h.2 (α ∪ omega) (hα.union isOrd_omega)
  have hlt : ∀ {γ}, IsOrd γ → γ ⊆ α ∪ omega → γ ∈ l := fun hγ h2 =>
    ((hγ.subset_iff (hα.union isOrd_omega)).1 h2).elim (fun h3 => hlV.1.1.trans h3 hl)
      fun h3 => h3 ▸ hl
  exact ⟨l, hlt hα fun z hz => mem_union.2 (.inl hz), isLim_of_isCard_omega hlV.1
    (hlt isOrd_omega fun z hz => mem_union.2 (.inr hz)), _, _, isZFC_of_emb hJ.emb, _, _, hJ.strongAt⟩

/-- Finitely many ordinals can be listed in increasing order. -/
theorem exists_sorted {m : ℕ} (f : Fin m → V) (hf : Function.Injective f) (hO : ∀ i, IsOrd (f i)) :
    ∃ g : ℕ → V, (∀ i, i < m → ∃ k, g i = f k) ∧ ∀ i j, i < j → j < m → g i ∈ g j := by
  classical
  let O := {x : V // IsOrd x}
  let r : O → O → Prop := fun a b => a.1 ∈ b.1
  have : IsStrictTotalOrder O r :=
    { irrefl := fun a h => mem_irrefl _ h
      trans := fun a b c h h' => c.2.trans h h'
      trichotomous := fun a b h h' => ((a.2.trichotomy b.2).resolve_left h).elim Subtype.ext
        fun h => (h' h).elim }
  let _ : LinearOrder O := linearOrderOfSTO r
  let F : Fin m → O := fun i => ⟨f i, hO i⟩
  have hF : Function.Injective F := fun i j h => hf (congrArg Subtype.val h)
  let s : Finset O := Finset.univ.image F
  have hs : s.card = m := by rw [Finset.card_image_of_injective _ hF, Finset.card_fin]
  let e := s.orderEmbOfFin hs
  refine ⟨fun i => if h : i < m then (e ⟨i, h⟩).1 else ∅, fun i hi => ?_, fun i j hij hj => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (s.orderEmbOfFin_mem hs ⟨i, hi⟩)
    exact ⟨k, by simp only [dite_eq_left hi]; exact (congrArg Subtype.val hk).symm⟩
  · simp only [dite_eq_left (hij.trans hj), dite_eq_left hj]
    exact e.strictMono (show (⟨i, hij.trans hj⟩ : Fin m) < ⟨j, hj⟩ from hij)

/-- There are trees for the sets of depth `n` in the extensions in which the sets `P(P(κ_i))` are
countable, for `n` strong cardinals `κ_i`. -/
theorem hasTr_of_strongs [Countable V] {n : ℕ} (g : ℕ → V) (hg : ∀ i, i < n + 1 → IsStrongCard (g i))
    (hlt : ∀ i j, i < j → j < n + 1 → g i ∈ g j) {ℚ : ForcingNotion V} (G : Generic ℚ)
    (hc : ∀ i, i < n + 1 → G.chkEmb (power (power (g i))) ≼ᶜ omega) {B : RSet.{u} → Prop}
    (hB : ∀ D, B D → ∃ Q : LPred.{u}, D = Q.sig) {D : RSet.{u}} (hD : Prj B (n + 1) D) :
    HasTr G.Ext D :=
  HasTr.of_prj (fun D hD => by
    obtain ⟨Q, rfl⟩ := hB D hD
    exact .sig (hg 0 n.succ_pos).isStr (hg 0 n.succ_pos).1.1 Q) g (n + 1)
      (fun i hi => ⟨(hg i hi).isStr, (hg i hi).1.1⟩) hlt G hc D hD

/-- The tree for the real quantifier. -/
theorem TrPair.proj_exTree {η Y Z T U : V} {D : RSet.{u}} (h : TrPair D η Y Z T U)
    {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P η) (G : Generic ℙ) :
    proj (G.chkEmb (exTree T Y)) (G.chkEmb (prod omega Y)) = D.ex.S ⟨G.Ext⟩ :=
  SetModel.ext fun x => by
    refine (G.chkEmb.mem_proj_exTree h.left).trans ?_
    rw [(h.gen ℙ hℙ G).1, show D.ex.S ⟨G.Ext⟩ = exR (D.S ⟨G.Ext⟩) from rfl, exR, mem_sep]

/-- A pair of trees for the set `D` projects to `D` and to its complement in `V`. -/
theorem TrPair.ground {η Y Z T U : V} {D : RSet.{u}} (h : TrPair D η Y Z T U)
    (hη : SizeLt (upair ∅ ∅) η) : proj T Y = D.S ⟨V⟩ := by
  obtain ⟨ℙ, G, e, hP, he⟩ := exists_trivial_generic (V := V)
  have hs : ∀ y, G.chkEmb (e y) = y := fun y => e.injective (he (e y))
  have h1 := (h.gen ℙ (hP ▸ hη) G).1
  rw [proj_of_range G.chkEmb (fun x _ => ⟨_, hs x⟩) h.left, ← D.inv (A := ⟨V⟩) (B := ⟨G.Ext⟩) G.chkEmb
    fun x _ => ⟨_, hs x⟩, G.chkEmb.eq_iff] at h1
  exact h1

/-- **Sections.** A pair of trees for the set `D` gives absolute complements for each section of `D`. -/
theorem TrPair.sect {η Y Z T U e : V} {D : RSet.{u}} (h : TrPair (D.cps DMap.id.odd) η Y Z T U)
    (he : e ∈ Rl V) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P η) (G : Generic ℙ) {x : G.Ext}
    (hx : x ∈ Rl G.Ext) :
    (x ∈ proj (G.chkEmb (sctT ∅ e T Y)) (G.chkEmb Y) ↔ jn (G.chkEmb e) x ∈ D.S ⟨G.Ext⟩) ∧
      (x ∈ proj (G.chkEmb (sctT ∅ e U Z)) (G.chkEmb Z) ↔ jn (G.chkEmb e) x ∉ D.S ⟨G.Ext⟩) := by
  have he' := G.chkEmb.mem_Rl_iff.2 he
  have h0 : (∅ : G.Ext) ∈ (omega : G.Ext) := empty_mem_omega
  have h1 := mk_mem h0 (jn_mem he' hx)
  have h2 : SetModel.mk ∅ (jn (G.chkEmb e) x) ∈ (D.cps DMap.id.odd).S ⟨G.Ext⟩ ↔
      jn (G.chkEmb e) x ∈ D.S ⟨G.Ext⟩ := by
    refine (mem_sep (P := fun w => DerivedModel.cps w (DMap.id.odd.a ⟨G.Ext⟩) ∈ D.S ⟨G.Ext⟩)).trans ?_
    rw [and_iff_right h1, cps_odd, cps_id h1, odd_mk h0 (jn_mem he' hx)]
  obtain ⟨h3, h4⟩ := h.gen ℙ hℙ G
  rw [G.chkEmb.mem_proj_sctT empty_mem_omega he hx, G.chkEmb.mem_proj_sctT empty_mem_omega he hx,
    G.chkEmb.map_empty, h3, h4, mem_sdiff, and_iff_right h1, h2]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Strongs

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {κ l μ : V}

/-- The pairs of trees for the universal `Σ¹_{n+3}` set. -/
theorem HasStrongs.hasTr {n : ℕ} (h : HasStrongs (n + 1) κ) (hμ : IsCardOf (power (power κ)) μ)
    (G : Generic (colOm μ)) : HasTr G.Ext (sigR (n + 1)) := by
  obtain ⟨f, hf, h1⟩ := h
  obtain ⟨g, hg, hlt⟩ := exists_sorted f hf fun i => (h1 i).1.1.1
  refine hasTr_of_strongs g (fun i hi => ?_) hlt G (fun i hi => ?_) (fun D hD => ⟨evP, hD⟩)
    (prj_sigR (n + 1))
  · obtain ⟨k, hk⟩ := hg i hi
    rw [hk]; exact (h1 k).1
  · obtain ⟨k, hk⟩ := hg i hi
    rw [hk]
    exact (G.chkEmb.leC ((SetModel.power_leC (SetModel.power_leC (leC_of_subset (h1 k).2))).trans
      hμ.2.1)).trans (countable_of_colOm G)

set_option linter.unusedVariables false in
/-- **Corollary 4.7(a)** (`cor:4.7a`) (Woodin). Let there be `n + 1` strong cardinals that are at most `κ`. In
`V^{Col(ω, 2^(2^κ))}` there is for every `η` a tree `T` that projects to the universal `Σ¹_{n+4}` set
in every `<η`-generic extension. -/
theorem corollary4_7a {n : ℕ} (hκ : IsCard κ) (h : HasStrongs (n + 1) κ)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) (η : G.Ext) (hη : IsCard η) :
    ∃ Y T : G.Ext, IsTr omega Y T ∧ ∀ (ℙ : ForcingNotion G.Ext), SizeLt ℙ.P η →
      ∀ H : Generic ℙ, projM (H.chkEmb T) omega (H.chkEmb Y) = sigU H.Ext (n + 3) := by
  obtain ⟨Y, Z, T, U, h1⟩ := ((h.hasTr hμ G).compl.cps shD) η hη.1
  refine ⟨_, _, isTreeOn_exTree T Y, fun ℙ hℙ H => ?_⟩
  rw [projM_omega, h1.proj_exTree hℙ H]
  exact sigR_S (V := H.Ext) (n + 2)

set_option linter.unusedVariables false in
/-- **Corollary 4.7(b)** (`cor:4.7b`) (Woodin). In `V^{Col(ω, 2^(2^κ))}` all `Σ¹_{n+3}` sets are `∞`-universally
Baire, if there are `n + 1` strong cardinals that are at most `κ`. -/
theorem corollary4_7b {n : ℕ} (hκ : IsCard κ) (h : HasStrongs (n + 1) κ)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) (A : G.Ext)
    (hA : IsSig (n + 2) A) : IsInfUB A := by
  intro η hη
  obtain ⟨e, he, rfl⟩ := hA
  obtain ⟨Y, Z, T, U, h1⟩ := ((h.hasTr hμ G).cps DMap.id.odd) (η ∪ omega) (hη.1.union isOrd_omega)
  have hsub : η ⊆ η ∪ omega := fun z hz => mem_union.2 (.inl hz)
  refine ⟨Y, sctT ∅ e T Y, ⟨Z, sctT ∅ e U Z, isTreeOn_sctT empty_mem_omega he h1.left,
    isTreeOn_sctT empty_mem_omega he h1.right, fun ℙ ⟨α, hα, hℙ⟩ H => SetModel.ext fun x => ?_⟩, ?_⟩
  · rw [H.chkEmb.map_omega, projM_omega, projM_omega, mem_sdiff, mem_funcs, ← mem_Rl]
    by_cases hx : x ∈ Rl H.Ext
    · obtain ⟨h2, h3⟩ := h1.sect he ⟨α, hsub α hα, hℙ⟩ H hx
      rw [h2, h3, and_iff_right hx, not_not]
    · exact iff_of_false (fun h => hx (mem_Rl.2 (mem_proj.1 h).1)) fun h => hx h.1
  · have h2 : SizeLt (upair ∅ ∅) (η ∪ omega) := ⟨succ ∅, mem_union.2 (.inr (succ_mem_omega
      empty_mem_omega)), leC_of_subset fun z hz => by
        rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)⟩
    refine SetModel.ext fun x => ?_
    rw [projM_omega, mem_proj_sctT empty_mem_omega he, h1.ground h2, mem_gsc, mem_sep]
    refine and_congr_right fun hx => ?_
    have h3 := mk_mem empty_mem_omega (jn_mem he hx)
    refine Iff.symm ((mem_sep (P := fun w => DerivedModel.cps w (DMap.id.odd.a ⟨G.Ext⟩) ∈
      (sigR (n + 1)).S ⟨G.Ext⟩)).trans ?_)
    rw [and_iff_right h3, cps_odd, cps_id h3, odd_mk empty_mem_omega (jn_mem he hx), sigR_S]

/-- One tree for the universal `Σ¹_{n+4}` set and two forcing notions. -/
theorem HasStrongs.exists_tree {n : ℕ} (hκ : IsCard κ) (h : HasStrongs (n + 1) κ)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) (ℙ ℚ : ForcingNotion G.Ext) :
    ∃ Y T : G.Ext, IsTreeOn T Y ∧
      (∀ H : Generic ℙ, proj (H.chkEmb T) (H.chkEmb Y) = sigU H.Ext (n + 3)) ∧
        ∀ K : Generic ℚ, proj (K.chkEmb T) (K.chkEmb Y) = sigU K.Ext (n + 3) := by
  obtain ⟨η, hη, hP, hQ⟩ := exists_smallCard_above ℙ.P ℚ.P
  obtain ⟨Y, T, hT, h1⟩ := corollary4_7a hκ h hμ G η hη.1.isCard
  exact ⟨Y, T, hT, fun H => by rw [← projM_omega, h1 ℙ hP H], fun K => by rw [← projM_omega, h1 ℚ hQ K]⟩

/-- **Corollary 4.7(c)** (`cor:4.7c`) (Woodin). Two generic extensions `V[G][H]` and `V[G][K]` of
`V[G] = V^{Col(ω, 2^(2^κ))}` satisfy the same `Σ¹_{n+4}` formulas at their common reals, if there are `n + 1`
strong cardinals that are at most `κ`.

A common real is an element `z` of a model `N` of ZF that contains `V[G]` and has end embeddings into
both extensions, which agree on `V[G]`. The models need not be well-founded, and it is not enough that a
real of `V[G][H]` and a real of `V[G][K]` have the same digits: one of them can code a wellorder and the
other an ill-founded order. -/
theorem corollary4_7c {n : ℕ} (hκ : IsCard κ) (h : HasStrongs (n + 1) κ)
    (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ)) {ℙ ℚ : ForcingNotion G.Ext}
    (H : Generic ℙ) (K : Generic ℚ) {N : Type v} [L.Structure N] [IsZF N] (E : EndEmb G.Ext N)
    (E₁ : EndEmb N H.Ext) (E₂ : EndEmb N K.Ext) (h₁ : ∀ a, E₁ (E a) = H.chkEmb a)
    (h₂ : ∀ a, E₂ (E a) = K.chkEmb a) (z : N) :
    E₁ z ∈ sigU H.Ext (n + 3) ↔ E₂ z ∈ sigU K.Ext (n + 3) := by
  obtain ⟨Y, T, hT, h3, h4⟩ := h.exists_tree hκ hμ G ℙ ℚ
  obtain ⟨γ, hγ, hY, -⟩ := exists_card Y
  have hY' : WellOrderable (E Y) := ⟨E γ, E.isOrd_iff.2 hγ.1, E.leC hY⟩
  rw [← h3 H, ← h4 K, ← h₁, ← h₁, ← h₂, ← h₂, E₁.mem_proj_iff_of_ord (E.isTreeOn hT) hY',
    E₂.mem_proj_iff_of_ord (E.isTreeOn hT) hY']

section WellFounded

variable {A : Type u} [L.Structure A] [IsZFC A]

/-- The generic extensions of a well-founded model are well-founded. -/
theorem wf_ext (hA : WellFounded fun a b : A => a ∈ b) {ℙ : ForcingNotion A} (G : Generic ℙ) :
    WellFounded fun a b : G.Ext => a ∈ b := by
  choose ρ hρ using fun x : G.Ext => G.exists_eq_chk_of_isOrd (isOrd_rk x)
  exact Subrelation.wf (fun {a b} (h : a ∈ b) => (G.chkEmb.mem_iff.1 (by
    rw [hρ, hρ]; exact rk_mem h) : ρ a ∈ ρ b)) (InvImage.wf ρ hA)

/-- In a well-founded model a relation with a descending sequence has a descending sequence in the
model. -/
theorem desc_of_wf (hA : WellFounded fun a b : A => a ∈ b) {r : A} (t : ℕ → A)
    (ht : ∀ n, opair (t (n + 1)) (t n) ∈ r) : Desc r := by
  by_contra hcon
  obtain ⟨c, hc⟩ := exists_collapse_of_not_desc hcon
  obtain ⟨-, ⟨n, rfl⟩, hn⟩ := hA.has_min (Set.range fun n => app c (t n)) ⟨_, 0, rfl⟩
  exact hn _ ⟨n + 1, rfl⟩ (hc _ _ (ht n))

/-- Let `x` and `y` be reals with the same digits in two outer models of `A`, of which the second is
well-founded. If `x` is in the projection of a tree of `A`, then so is `y`. -/
theorem mem_proj_of_digits {B C : Type u} [L.Structure B] [L.Structure C] [IsZF B] [IsZFC C]
    (e₁ : EndEmb A B) (e₂ : EndEmb A C) (hC : WellFounded fun a b : C => a ∈ b) {T Y : A}
    (hT : IsTreeOn T Y) {x : B} {y : C} (hy : y ∈ Rl C)
    (hxy : ∀ n m : A, n ∈ (omega : A) → m ∈ (omega : A) → (app x (e₁ n) = e₁ m ↔ app y (e₂ n) = e₂ m))
    (h : x ∈ proj (e₁ T) (e₁ Y)) : y ∈ proj (e₂ T) (e₂ Y) := by
  have hy' := mem_Rl.1 hy
  obtain ⟨hx', b, hb, h1⟩ := mem_proj.1 h
  let st : ℕ → A := fun k => Nat.rec ∅ (fun _ => succ) k
  have hst : ∀ k, st k ∈ (omega : A) := fun k => by
    induction k with
    | zero => exact empty_mem_omega
    | succ k ih => exact succ_mem_omega ih
  have key : ∀ k : ℕ, ∃ t, IsFunc t (succ (st k)) Y ∧ e₁ t = rst b (succ (e₁ (st k))) ∧
      opair (rst y (succ (e₂ (st k)))) (e₂ t) ∈ e₂ T := fun k => by
    have hk1 := succ_mem_omega (hst k)
    obtain ⟨t, ht, h2⟩ := e₁.exists_rst hb (hst k)
    obtain ⟨s, hs, h3⟩ := e₁.exists_rst_real hx' (hst k)
    rw [e₁.map_succ] at h2 h3
    refine ⟨t, ht, h2, ?_⟩
    have h4 : opair s t ∈ T := by
      rw [← e₁.mem_iff, e₁.map_opair, h2, h3]
      exact h1 _ (succ_mem_omega (e₁.mem_omega_iff.2 (hst k)))
    have h5 : e₂ s = rst y (succ (e₂ (st k))) := by
      have h6 := e₂.mem_omega_iff.2 hk1
      rw [e₂.map_succ] at h6
      have h7 := e₂.isFunc_iff.2 hs
      rw [e₂.map_succ, e₂.map_omega] at h7
      refine h7.ext (hy'.rst (mem_omega_subset h6)) fun i hi => ?_
      rw [← e₂.map_succ] at hi
      obtain ⟨i, hi', rfl⟩ := e₂.mem_map.1 hi
      have hiω := mem_omega_subset hk1 i hi'
      rw [hy'.app_rst (mem_omega_subset h6) (by rw [← e₂.map_succ]; exact hi), ← e₂.map_app]
      refine ((hxy i (app s i) hiω (hs.app_mem hi')).1 ?_).symm
      rw [e₁.map_app, h3, hx'.app_rst (mem_omega_subset (by
        rw [← e₁.map_succ]; exact e₁.mem_omega_iff.2 hk1)) (by
          rw [← e₁.map_succ]; exact e₁.mem_iff.2 hi')]
    rw [← h5, ← e₂.map_opair, e₂.mem_iff]; exact h4
  choose t ht h2 h3 using key
  refine (mem_proj_iff_desc (e₂.isTreeOn hT) hy').2 (desc_of_wf hC (fun k => e₂ (t k)) fun k => ?_)
  have hd : ∀ k, dom (e₂ (t k)) = succ (e₂ (st k)) := fun k => by
    rw [← e₂.map_dom, (ht k).dom_eq, e₂.map_succ]
  have hs : e₂ (st (k + 1)) = succ (e₂ (st k)) := e₂.map_succ _
  refine mem_stepR.2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact succ_mem_omega (e₂.mem_omega_iff.2 (hst k))
  · rw [hd, hd, hs]
  · rw [← e₂.map_dom, ← e₂.map_rst, e₂.eq_iff, (ht k).dom_eq, ← e₁.eq_iff, e₁.map_rst, h2, h2,
      show e₁ (st (k + 1)) = succ (e₁ (st k)) from e₁.map_succ _,
      rst_rst (subset_succ_self _)]
  · rw [hd]; exact h3 k
  · rw [hd]; exact h3 (k + 1)

end WellFounded

/-- **Corollary 4.7(c) for well-founded models** (`cor:4.7c-wf`) (Woodin). Let the membership relation of
`V` be well-founded, and let there be `n + 1` strong cardinals that are at most `κ`. If a real `x` of a
generic extension of `V^{Col(ω, 2^(2^κ))}` and a real `y` of another one have the same digits, then `x` and
`y` satisfy the same `Σ¹_{n+4}` formulas. -/
theorem corollary4_7c_wf (hV : WellFounded fun a b : V => a ∈ b) {n : ℕ} (hκ : IsCard κ)
    (h : HasStrongs (n + 1) κ) (hμ : IsCardOf (power (power κ)) μ) (G : Generic (colOm μ))
    {ℙ ℚ : ForcingNotion G.Ext} (H : Generic ℙ) (K : Generic ℚ) {x : H.Ext} {y : K.Ext}
    (hx : x ∈ Rl H.Ext) (hy : y ∈ Rl K.Ext)
    (hxy : ∀ n m : G.Ext, n ∈ (omega : G.Ext) → m ∈ (omega : G.Ext) →
      (app x (H.chkEmb n) = H.chkEmb m ↔ app y (K.chkEmb n) = K.chkEmb m)) :
    x ∈ sigU H.Ext (n + 3) ↔ y ∈ sigU K.Ext (n + 3) := by
  obtain ⟨Y, T, hT, h3, h4⟩ := h.exists_tree hκ hμ G ℙ ℚ
  have hG := wf_ext hV G
  rw [← h3 H, ← h4 K]
  exact ⟨mem_proj_of_digits H.chkEmb K.chkEmb (wf_ext hG K) hT hy hxy,
    mem_proj_of_digits K.chkEmb H.chkEmb (wf_ext hG H) hT hx fun n m hn hm => (hxy n m hn hm).symm⟩

/-- **Corollary 4.8** (`cor:4.8`). If there are infinitely many strong cardinals below `l`, then in
`V^{Col(ω, l)}` projective formulas are absolute for all further set forcing. -/
theorem corollary4_8 (hl : IsCard l)
    (h : ∀ n : ℕ, ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, IsStrongCard (f i) ∧ f i ∈ l)
    (G : Generic (colOm l)) {ℙ : ForcingNotion G.Ext} (H : Generic ℙ) {n : ℕ} (φ : RF n)
    (x : Fin n → G.Ext) (hx : ∀ i, x i ∈ Rl G.Ext) :
    φ.Real ∅ x ↔ φ.Real ∅ fun i => H.chkEmb (x i) := by
  obtain ⟨N, D, hD, hDφ⟩ := exists_prj.{u} φ
  -- the strong cardinals
  obtain ⟨f, hf, h1⟩ := h (N + 2)
  obtain ⟨g, hg, hlt⟩ := exists_sorted f hf fun i => (h1 i).1.1.1
  have hg1 : ∀ i, i < N + 2 → IsStrongCard (g i) ∧ g i ∈ l := fun i hi => by
    obtain ⟨k, hk⟩ := hg i hi
    rw [hk]; exact h1 k
  have hT : HasTr G.Ext D := by
    refine hasTr_of_strongs (n := N) g (fun i hi => (hg1 i (hi.trans (Nat.lt_succ_self _))).1)
      (fun i j hij hj => hlt i j hij (hj.trans (Nat.lt_succ_self _))) G (fun i hi => ?_)
        (fun D hD => hD) hD.mono
    have hi' : i + 1 < N + 2 := Nat.succ_lt_succ hi
    obtain ⟨h2, h3⟩ := hg1 (i + 1) hi'
    have hin := h2.isStr.isInacc h2.1.1
    have hl' := hin.isLim
    have h4 : power (power (g i)) ≼ᶜ l := ((leC_of_subset (isTrans_Vs hl'.1 _
      (power_mem_Vs hl' (power_mem_Vs hl' (ord_mem_Vs hl' (hlt i _ (Nat.lt_succ_self i) hi')))))).trans
        hin.Vs_leC).trans (leC_of_subset (hl.1.1 _ h3))
    exact (G.chkEmb.leC h4).trans (countable_of_colOm G)
  -- the truth of the formula is given by a tree
  obtain ⟨z, hz, rfl⟩ := exists_vals x hx
  obtain ⟨η, hη, hP, h1η⟩ := exists_smallCard_above ℙ.P (upair ∅ ∅)
  obtain ⟨Y, Z, T, U, h2⟩ := hT η hη.isOrd
  have h3 : φ.Real ∅ (vals n z) ↔ z ∈ D.S ⟨G.Ext⟩ := by
    rw [hDφ G.Ext, mem_rfS, and_iff_right hz]
  have h4 : (φ.Real ∅ fun i => H.chkEmb (vals n z i)) ↔ H.chkEmb z ∈ D.S ⟨H.Ext⟩ := by
    rw [hDφ H.Ext, mem_rfS, and_iff_right (H.chkEmb.mem_Rl_iff.2 hz)]
    simp only [map_vals]
  rw [h3, h4, ← h2.ground h1η, ← (h2.gen ℙ hP H).1, H.chkEmb.mem_proj_iff h2.left]

end DerivedModel
