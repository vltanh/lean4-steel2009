module

public import DerivedModel.Section3.ClosureExt

/-!
# Sums of trees

The disjoint sum of a family of trees, for the equality of `Hom_{<λ}` and `UB_λ` in Section 4 of
J. R. Steel, *The derived model theorem*: a set of reals that is `κ`-universally Baire for all
`κ < λ` is `λ`-universally Baire for a limit ordinal `λ`.

* `WT.projM_enlarge`, `AbsCompl.enlarge`: the second factor of a tree can be made larger.
* `sumT X W I Q`: the disjoint sum of the trees `Q_i` on `X × W`, `i ∈ I`, a tree on `X × (I × W)`.
  `mem_projM_sumT`: its projection is contained in the union of the projections of the trees `Q_i`.
  `mem_projM_map_sumT`: the projections of the trees `Q_i` are contained in the projection of the
  sum, also in end extensions.
* `isUBk_of_forall`: the amalgamation of absolute complements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {X Z W I Q T s t x n i : V}

/-- A tree on `X × Z` has the same projection as a tree on `X × W`, for `Z ⊆ W`. -/
theorem WT.projM_enlarge (hT : IsTr X Z T) (hZ : Z ⊆ W) : projM T X W = projM T X Z :=
  SetModel.ext fun x => by
    rw [mem_projM, mem_projM]
    refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ => ⟨y, hy.isFn.isFunc fun n hn => ?_, h⟩,
      fun ⟨y, hy, h⟩ => ⟨y, hy.isFn.isFunc fun n hn => hZ _ (hy.app_mem hn), h⟩⟩
    have hn' := succ_mem_omega hn
    have hs : n ∈ succ n := mem_succ.2 (.inr rfl)
    have h1 := isFunc_of_mem_FinSeq (hT.of_mem (h _ hn')).2.1
    rw [dom_rst_branch hy hn'] at h1
    rw [← hy.app_rst (mem_omega_subset hn') hs]
    exact h1.app_mem hs

theorem IsTr.enlarge (hT : IsTr X Z T) (hZ : Z ⊆ W) : IsTr X W T :=
  ⟨fun z hz => let ⟨n, hn, s, t, hs, ht, h⟩ := hT.1 z hz
    ⟨n, hn, s, t, hs, ht.isFn.isFunc fun _ hk => hZ _ (ht.app_mem hk), h⟩, hT.2⟩

/-- The sequence of the second coordinates. -/
noncomputable def sndF (t : V) : V := lam (dom t) fun k => psnd (app t k)

@[defn] protected theorem DT.sndF {n : ℕ} {f : (Fin n → V) → V} (h : DT f) :
    DT fun c => sndF (f c) := by unfold DerivedModel.sndF; prove_def

/-- The disjoint sum of the trees `Q_i` on `X × W`: the pairs `(s, t)` for which the first
coordinates of `t` have one value `i`, and the second coordinates form a sequence `u` with
`(s, u) ∈ Q_i`. -/
noncomputable def sumT (X W I Q : V) : V := sep (prod (FinSeq X) (FinSeq (prod I W))) fun p =>
  dom (pfst p) = dom (psnd p) ∧ ∀ k, k ∈ dom (psnd p) →
    (∀ m, m ∈ dom (psnd p) → pfst (app (psnd p) m) = pfst (app (psnd p) k)) ∧
      opair (pfst p) (sndF (psnd p)) ∈ app Q (pfst (app (psnd p) k))

theorem opair_mem_sumT : opair s t ∈ sumT X W I Q ↔ (s ∈ FinSeq X ∧ t ∈ FinSeq (prod I W)) ∧
    dom s = dom t ∧ ∀ k, k ∈ dom t → (∀ m, m ∈ dom t → pfst (app t m) = pfst (app t k)) ∧
      opair s (sndF t) ∈ app Q (pfst (app t k)) := by
  rw [sumT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem isTr_sumT (hQ : ∀ i, i ∈ I → IsTr X W (app Q i)) :
    IsTr X (prod I W) (sumT X W I Q) := by
  refine ⟨fun z hz => ?_, fun s t n h hn => ?_⟩
  · obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := opair_mem_sumT.1 hz
    exact ⟨dom s, dom_mem_omega h1, s, t, isFunc_of_mem_FinSeq h1, h3 ▸ isFunc_of_mem_FinSeq h2,
      rfl⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := opair_mem_sumT.1 h
    have hs := isFunc_of_mem_FinSeq h1
    have ht := isFunc_of_mem_FinSeq h2
    rcases omega_total hn (dom_mem_omega h2) with h5 | h5
    · have h6 : dom (rst t n) = n := (ht.rst h5).isFn.dom_eq
      have h7 : dom (rst s n) = n := (hs.rst (h3 ▸ h5)).isFn.dom_eq
      refine opair_mem_sumT.2 ⟨⟨rst_mem_FinSeq_of_mem_omega h1 hn,
        rst_mem_FinSeq_of_mem_omega h2 hn⟩, h7.trans h6.symm, fun k hk => ?_⟩
      rw [h6] at hk ⊢
      obtain ⟨h8, h9⟩ := h4 k (h5 k hk)
      rw [ht.app_rst h5 hk]
      refine ⟨fun m hm => by rw [ht.app_rst h5 hm]; exact h8 m (h5 m hm), ?_⟩
      obtain ⟨i, w, hi, -, h10⟩ := mem_prod.1 (ht.app_mem (h5 k hk))
      rw [h10, pfst_opair] at h9 ⊢
      rw [show sndF (rst t n) = rst (sndF t) n from by
        have h11 : IsFn (sndF t) (dom t) := isFn_lam _
        refine (isFn_lam (F := fun k => psnd (app (rst t n) k)) (dom (rst t n))).ext
          (h6.symm ▸ h11.rst h5) fun m hm => ?_
        rw [app_lam hm]
        rw [h6] at hm
        rw [h11.app_rst h5 hm, ht.app_rst h5 hm, sndF, app_lam (h5 m hm)] ]
      exact (hQ i hi).2 _ _ _ h9 hn
    · rwa [rst_eq_self_of_subset h1 (h3 ▸ h5), rst_eq_self_of_subset h2 h5]

theorem WT.empty_mem_succ (hn : n ∈ (omega : V)) : ∅ ∈ succ n := by
  rcases (isOrd_empty (V := V)).trichotomy (isOrd_of_mem_omega hn) with h | h | h
  · exact mem_succ.2 (.inl h)
  · exact mem_succ.2 (.inr h)
  · exact (notMem_empty _ h).elim

/-- The projection of the sum is contained in the union of the projections. -/
theorem mem_projM_sumT (hQ : ∀ i, i ∈ I → IsTr X W (app Q i))
    (h : x ∈ projM (sumT X W I Q) X (prod I W)) : ∃ i, i ∈ I ∧ x ∈ projM (app Q i) X W := by
  obtain ⟨hx, y, hy, h1⟩ := mem_projM.1 h
  have hv : ∀ n, n ∈ (omega : V) → pfst (app y n) ∈ I ∧ psnd (app y n) ∈ W := fun n hn => by
    obtain ⟨i, w, hi, hw, h2⟩ := mem_prod.1 (hy.app_mem hn)
    rw [h2, pfst_opair, psnd_opair]; exact ⟨hi, hw⟩
  have h0 := empty_mem_omega (V := V)
  refine ⟨pfst (app y ∅), (hv _ h0).1, mem_projM.2 ⟨hx, lam omega fun n => psnd (app y n),
    isFunc_lam fun n hn => (hv n hn).2, fun n hn => ?_⟩⟩
  have hn' := succ_mem_omega hn
  have hns := mem_omega_subset hn'
  have hd : dom (rst y (succ n)) = succ n := (hy.rst hns).isFn.dom_eq
  have h2 := (opair_mem_sumT.1 (h1 _ hn')).2.2 ∅ (by
    rw [hd]; exact WT.empty_mem_succ hn)
  rw [hy.app_rst hns (WT.empty_mem_succ hn)] at h2
  have h3 := (hQ _ (hv _ h0).1).2 _ _ n h2.2 hn
  have hsub : n ⊆ succ n := subset_succ n
  rw [rst_rst hsub] at h3
  have h4 : IsFn (sndF (rst y (succ n))) (succ n) := by
    have h5 : IsFn (sndF (rst y (succ n))) (dom (rst y (succ n))) := isFn_lam _
    rwa [hd] at h5
  have h5 : IsFunc (lam omega fun n => psnd (app y n)) omega W := isFunc_lam fun n hn => (hv n hn).2
  rwa [(h4.rst hsub).ext (h5.rst (mem_omega_subset hn)).isFn fun k hk => by
    rw [h4.app_rst hsub hk, h5.app_rst (mem_omega_subset hn) hk, app_lam (mem_omega_subset hn k hk),
      sndF, app_lam (hd.symm ▸ hsub k hk), hy.app_rst hns (hsub k hk)] ] at h3

end ZF

/-- The projections of the trees `Q_i` are contained in the projection of the sum, in every end
extension. -/
theorem mem_projM_map_sumT {A : Type u} {B : Type v} [L.Structure A] [L.Structure B] [IsZF A]
    [IsZF B] (e : EndEmb A B) {X W I Q i : A} {x : B} (hQ : IsTr X W (app Q i)) (hi : i ∈ I)
    (h : x ∈ projM (e (app Q i)) (e X) (e W)) :
    x ∈ projM (e (sumT X W I Q)) (e X) (e (prod I W)) := by
  obtain ⟨hx, y, hy, h1⟩ := mem_projM.1 h
  have hy' : IsFunc (lam omega fun n => opair (e i) (app y n)) omega (e (prod I W)) :=
    isFunc_lam fun n hn => by
      rw [e.map_prod]; exact opair_mem_prod.2 ⟨e.mem_iff.2 hi, hy.app_mem hn⟩
  refine mem_projM.2 ⟨hx, _, hy', fun n hn => ?_⟩
  obtain ⟨s, t, h2, h3, h4⟩ := e.opair_mem.1 (h1 n hn)
  obtain ⟨hs, ht, hst⟩ := hQ.of_mem h2
  obtain ⟨m, hm, rfl⟩ := e.exists_omega hn
  have hyr := hy.rst (mem_omega_subset hn)
  have hdt : dom t = m := e.eq_iff.1 (by rw [e.map_dom, ← h4]; exact hyr.isFn.dom_eq)
  have htf := isFunc_of_mem_FinSeq ht
  let t' : A := lam (dom t) fun k => opair i (app t k)
  have ht' : ∀ k, k ∈ dom t → app t' k = opair i (app t k) := fun k hk => app_lam hk
  have hd' : dom t' = dom t := (isFn_lam _).dom_eq
  have h5 : opair s t' ∈ sumT X W I Q := by
    refine opair_mem_sumT.2 ⟨⟨hs, mem_FinSeq.2 ⟨dom t, dom_mem_omega ht, isFunc_lam fun k hk =>
      opair_mem_prod.2 ⟨hi, htf.app_mem hk⟩⟩⟩, hst.symm.trans hd'.symm, fun k hk => ?_⟩
    rw [hd'] at hk ⊢
    refine ⟨fun m hm => by rw [ht' m hm, ht' k hk, pfst_opair, pfst_opair], ?_⟩
    rw [ht' k hk, pfst_opair, show sndF t' = t from
      (by rw [sndF, hd']; exact isFn_lam _ : IsFn (sndF t') (dom t)).ext htf.isFn fun m hm => by
        rw [sndF, app_lam (hd'.symm ▸ hm), ht' m hm, psnd_opair] ]
    exact h2
  refine e.opair_mem.2 ⟨s, t', h5, h3, ?_⟩
  have hns := mem_omega_subset hn
  rw [e.map_lam (F' := fun k => opair (e i) (app (e t) k)) (fun k _ => by simp), hdt, ← h4]
  refine (hy'.rst hns).isFn.ext (isFn_lam _) fun k hk => ?_
  rw [app_lam hk, hy'.app_rst hns hk, app_lam (hns k hk), hy.app_rst hns hk]


section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {l κ X Y Y' Z Z' T U A : V}

/-- Absolute complements on `X × Z` and `X × Z'` are absolute complements on larger products. -/
theorem AbsCompl.enlarge (h : AbsCompl κ X Y Z T U) (hY : Y ⊆ Y') (hZ : Z ⊆ Z') :
    AbsCompl κ X Y' Z' T U :=
  ⟨h.left.enlarge hY, h.right.enlarge hZ, fun ℙ hℙ G => by
    rw [WT.projM_enlarge (MS.isTr_map G.chkEmb h.left) (G.chkEmb.subset_iff.2 hY),
      WT.projM_enlarge (MS.isTr_map G.chkEmb h.right) (G.chkEmb.subset_iff.2 hZ)]
    exact h.generic ℙ hℙ G⟩

/-- **Amalgamation of absolute complements.** Let `l` be a limit ordinal. A subset of `X^ω` that is
`κ`-universally Baire for all `κ < l` is `l`-universally Baire: the sums of the trees for all
`κ < l` are `l`-absolute complements. -/
theorem isUBk_of_forall [Countable V] (hl : IsLim l) (h : ∀ κ, κ ∈ l → IsUBk κ X A) :
    IsUBk l X A := by
  have h2 : succ (succ ∅) ∈ l := hl.2.2 _ (hl.2.2 _ (empty_mem_lim hl))
  have hm : ∀ κ, κ ∈ l → κ ∪ succ (succ ∅) ∈ l := fun κ hκ => hl.1.union_mem hκ h2
  have h1 : ∀ κ : V, SizeLt (upair ∅ ∅) (κ ∪ succ (succ ∅)) := fun κ =>
    ⟨succ ∅, mem_union.2 (.inr (mem_succ.2 (.inr rfl))), leC_of_subset fun z hz => by
      rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)⟩
  obtain ⟨q, -, hq⟩ := exists_fn (R := fun κ q => AbsCompl (κ ∪ succ (succ ∅)) X (pfst (pfst q))
      (pfst (psnd q)) (psnd (pfst q)) (psnd (psnd q)) ∧
        A = projM (psnd (pfst q)) X (pfst (pfst q))) l fun κ hκ => by
      obtain ⟨Y, T, ⟨Z, U, h3⟩, h4⟩ := h _ (hm κ hκ)
      exact ⟨opair (opair Y T) (opair Z U), by simpa using ⟨h3, h4⟩⟩
  -- the trees on a common set
  let W : V := bigU l fun κ => pfst (pfst (app q κ)) ∪ pfst (psnd (app q κ))
  let P : V := lam l fun κ => psnd (pfst (app q κ))
  let Q : V := lam l fun κ => psnd (psnd (app q κ))
  have hP : ∀ κ, κ ∈ l → app P κ = psnd (pfst (app q κ)) := fun κ hκ => app_lam hκ
  have hQ : ∀ κ, κ ∈ l → app Q κ = psnd (psnd (app q κ)) := fun κ hκ => app_lam hκ
  have hW : ∀ κ, κ ∈ l → pfst (pfst (app q κ)) ⊆ W ∧ pfst (psnd (app q κ)) ⊆ W := fun κ hκ =>
    ⟨fun z hz => (mem_bigU).2 ⟨κ, hκ, mem_union.2 (.inl hz)⟩,
      fun z hz => (mem_bigU).2 ⟨κ, hκ, mem_union.2 (.inr hz)⟩⟩
  have h3 : ∀ κ, κ ∈ l → AbsCompl (κ ∪ succ (succ ∅)) X W W (app P κ) (app Q κ) := fun κ hκ => by
    rw [hP κ hκ, hQ κ hκ]; exact (hq κ hκ).1.enlarge (hW κ hκ).1 (hW κ hκ).2
  have h4 : ∀ κ, κ ∈ l → projM (app P κ) X W = A := fun κ hκ => by
    rw [(hq κ hκ).2, hP κ hκ]; exact WT.projM_enlarge (hq κ hκ).1.left (hW κ hκ).1
  have hPT : IsTr X (prod l W) (sumT X W l P) := isTr_sumT fun κ hκ => (h3 κ hκ).left
  have hQT : IsTr X (prod l W) (sumT X W l Q) := isTr_sumT fun κ hκ => (h3 κ hκ).right
  -- the projections in `V`
  have h5 : ∀ x, x ∈ projM (sumT X W l P) X (prod l W) → x ∈ A := fun x hx => by
    obtain ⟨κ, hκ, hx⟩ := mem_projM_sumT (fun κ hκ => (h3 κ hκ).left) hx
    exact h4 κ hκ ▸ hx
  have h6 : ∀ x, x ∈ projM (sumT X W l Q) X (prod l W) → x ∉ A := fun x hx hxA => by
    obtain ⟨κ, hκ, hx⟩ := mem_projM_sumT (fun κ hκ => (h3 κ hκ).right) hx
    rw [← h4 κ hκ, (h3 κ hκ).ground (h1 κ)] at hxA
    exact (mem_sdiff.1 hxA).2 hx
  refine ⟨_, _, ⟨_, _, hPT, hQT, fun ℙ hℙ G => SetModel.ext fun x => ⟨fun hx => mem_sdiff.2
    ⟨projM_subset _ hx, projM_disjoint_ext hPT hQT (fun y hy hy' => h6 y hy' (h5 y hy)) G x hx⟩,
      fun hx => ?_⟩⟩, SetModel.ext fun x => ⟨fun hx => ?_, h5 x⟩⟩
  · obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
    obtain ⟨α, hα, hℙα⟩ := hℙ
    have hκ := hl.2.2 α hα
    refine mem_projM_map_sumT G.chkEmb (h3 _ hκ).left hκ ?_
    rw [(h3 _ hκ).generic ℙ ⟨α, mem_union.2 (.inl (mem_succ.2 (.inr rfl))), hℙα⟩ G]
    exact mem_sdiff.2 ⟨hx, fun h7 => hx' (mem_projM_map_sumT G.chkEmb (h3 _ hκ).right hκ h7)⟩
  · have h0 := empty_mem_lim hl
    rw [← h4 _ h0] at hx
    let e : EndEmb V V := ⟨id, fun _ _ => Iff.rfl, fun _ _ h => h, fun _ w _ => ⟨w, rfl⟩⟩
    exact mem_projM_map_sumT e (h3 _ h0).left h0 hx

end ZFC

end DerivedModel
