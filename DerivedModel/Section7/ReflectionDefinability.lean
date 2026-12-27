module

public import DerivedModel.Section7.ReflectionHomogeneity

/-!
# Definability in the derived model

Let `G` be a generic filter on `Col(ω, <l)`, `l` a limit ordinal, and `X = (ℝ*, Hom*)`.

* `IsODStage G z`: the set `z` is ordinal definable in `V[G]` from `X` and an element of some
  `V[G ↾ α]`, `α < l`. Every element of `L(ℝ*, Hom*)` has this property (`isODStage_of_inL`).
* `exists_inter_stage`: for every `z ∈ L(ℝ*, Hom*)` there is `α < l` such that `z ∩ b ∈ V[G ↾ β]`
  for all `b ∈ V[G ↾ β]` and `α ≤ β < l`, by the homogeneity of the collapse.
* `mem_Rstar_iff_inL`, `mem_Rl_derivedM_iff`: the reals of `L(ℝ*, Hom*)` are the elements of `ℝ*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α β : V}

/-- The set `z` is ordinal definable in `V[G]` from `(ℝ*, Hom*)` and an element of some `V[G ↾ α]`,
`α < l`. -/
def IsODStage (G : Generic (levyCol l)) (z : G.Ext) : Prop :=
  ∃ α, α ∈ l ∧ ∃ y, InExt G.chkEmb (gRestr G α) y ∧
    IsOD (opair (opair (Rstar G) (Homstar G)) y) z

/-- The elements of a set of `V[G]` that satisfy `IsODStage G` form a set of `V[G]`. -/
theorem exists_sep_isODStage (hl : IsOrd l) (G : Generic (levyCol l)) (b : G.Ext) :
    ∃ d : G.Ext, ∀ x, x ∈ d ↔ x ∈ b ∧ IsODStage G x := by
  have hU : UP.{u} fun _ (c : Fin 6 → _) =>
      IsOD (opair (opair (c 0) (c 1)) (ev (c 2 ∩ c 3) (c 4))) (c 5) := by prove_up
  have h1 : Decided (levyCol l) fun G (c : Fin 1 → V) => ∃ α, α ∈ l ∧ ∃ a ρ η, G.val ρ = Rstar G ∧
      G.val η = Homstar G ∧ IsOD (opair (opair (G.val ρ) (G.val η))
        (ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk a)))) (G.val (c 0)) := by
    refine .ex (.and (.dp ?_) (.ex (.ex (.ex (.and (.eq_Rstar hl ?_) (.and (.eq_Homstar hl ?_) ?_))))))
    · prove_def
    · exact .var (Fin.last _).castSucc
    · exact .var _
    · refine .up hU (t := ![_, _, _, _, _, _]) fun i => ?_
      fin_cases i
      · exact .var (Fin.last _).castSucc
      · exact .var _
      · exact .const _
      · exact .chk (.colP (.var (Fin.last _).castSucc.castSucc.castSucc))
      · exact .chk (.var (Fin.last _).castSucc.castSucc)
      · exact .var 0
  refine Decided.exists_sep b (n := 0) h1 Fin.elim0 fun σ => ?_
  have h0 : (Fin.snoc Fin.elim0 σ : Fin 1 → V) 0 = σ := rfl
  constructor
  · rintro ⟨α, hα, y, ⟨a, rfl⟩, h⟩
    obtain ⟨ρ, hρ⟩ := G.val_surjective (Rstar G)
    obtain ⟨η, hη⟩ := G.val_surjective (Homstar G)
    exact ⟨α, hα, a, ρ, η, hρ, hη, by rw [hρ, hη]; exact h⟩
  · rintro ⟨α, hα, a, ρ, η, hρ, hη, h⟩
    rw [hρ, hη] at h
    exact ⟨α, hα, _, ⟨a, rfl⟩, h⟩

namespace IsODStage

variable {G : Generic (levyCol l)} {x y z : G.Ext}

omit [Countable V] in
theorem of_isOD (hl : IsLim l) (h : IsOD (opair (Rstar G) (Homstar G)) z) : IsODStage G z :=
  ⟨∅, empty_mem_lim hl, G.chkEmb ∅, ⟨chk ∅, by rw [G.chkEmb.map_chk, ev_chk]⟩, .of_opair_left h⟩

omit [Countable V] in
/-- Two sets are definable from one element of one model `V[G ↾ γ]`. -/
theorem exists_common (hl : IsLim l) (hx : IsODStage G x) (hy : IsODStage G y) : ∃ α, α ∈ l ∧ ∃ w,
    InExt G.chkEmb (gRestr G α) w ∧ IsOD (opair (opair (Rstar G) (Homstar G)) w) x ∧
      IsOD (opair (opair (Rstar G) (Homstar G)) w) y := by
  obtain ⟨α, hα, a, ha, h1⟩ := hx
  obtain ⟨β, hβ, b, hb, h2⟩ := hy
  have hγ := hl.1.union_mem hα hβ
  have hγO := hl.1.mem hγ
  have hγl := hl.1.1 _ hγ
  obtain ⟨K, h⟩ := exists_isRestr G hγO hγl
  have h : IsImg G.chkEmb K (gRestr G (α ∪ β)) := h
  -- the smaller restrictions belong to the larger model
  have key : ∀ {δ}, δ ⊆ α ∪ β → InExt G.chkEmb (gRestr G (α ∪ β)) (gRestr G δ) := fun {δ} hδ => by
    have h3 := h.inExt_inter (colP δ)
    have h4 : gRestr G (α ∪ β) ∩ G.chkEmb (colP δ) = gRestr G δ := by
      refine SetModel.ext fun u => ?_
      rw [gRestr, gRestr, mem_inter, mem_inter, mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, G.chkEmb.subset_iff.2 (colP_mono hδ) _ h.2⟩, h.2⟩⟩
    rwa [h4] at h3
  obtain ⟨a, rfl⟩ := h.inExt_iff.1 (h.trans (key fun z hz => mem_union.2 (.inl hz)) ha)
  obtain ⟨b, rfl⟩ := h.inExt_iff.1 (h.trans (key fun z hz => mem_union.2 (.inr hz)) hb)
  have h5 : IsOD (opair (h.emb a) (h.emb b)) (h.emb a) := .of_opair_left (.self _)
  have h6 : IsOD (opair (h.emb a) (h.emb b)) (h.emb b) := .of_opair_right (.self _)
  refine ⟨_, hγ, h.emb (opair a b), h.inExt_iff.2 ⟨_, rfl⟩, ?_, ?_⟩ <;> rw [h.emb.map_opair]
  · exact ((IsOD.of_opair_left (.self _)).opair (.of_opair_right h5)).trans h1
  · exact ((IsOD.of_opair_left (.self _)).opair (.of_opair_right h6)).trans h2

omit [Countable V] in
/-- One element of one model serves for finitely many sets. -/
theorem exists_common_fin (hl : IsLim l) : ∀ {k : ℕ} {c : Fin k → G.Ext}, (∀ i, IsODStage G (c i)) →
    ∃ w : G.Ext, IsODStage G w ∧ ∀ i, IsOD (opair (opair (Rstar G) (Homstar G)) w) (c i)
  | 0, _, _ => ⟨∅, of_isOD hl .empty, fun i => i.elim0⟩
  | k + 1, c, h => by
      obtain ⟨w, hw, h1⟩ := exists_common_fin hl (c := Fin.init c) fun i => h i.castSucc
      obtain ⟨α, hα, v, hv, h2, h3⟩ := exists_common hl hw (h (Fin.last k))
      refine ⟨v, ⟨α, hα, v, hv, .of_opair_right (.self v)⟩, Fin.lastCases h3 fun i => ?_⟩
      exact ((IsOD.of_opair_left (.self _)).opair h2).trans (h1 i)

omit [Countable V] in
/-- **Closure under uniformly definable functions.** -/
theorem of_UT (hl : IsLim l) {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f)
    {c : Fin k → G.Ext} (hc : ∀ i, IsODStage G (c i)) : IsODStage G (f ⟨G.Ext⟩ c) := by
  obtain ⟨w, ⟨α, hα, y, hy, h1⟩, h2⟩ := exists_common_fin hl hc
  exact ⟨α, hα, y, hy, ((IsOD.of_opair_left (.self _)).opair h1).trans (.of_UT hf h2)⟩

omit [Countable V] in
theorem op₂ (hl : IsLim l) {F : ∀ A : ZModel.{u}, A → A → A}
    (hF : UT fun A (c : Fin 2 → A) => F A (c 0) (c 1)) (hx : IsODStage G x) (hy : IsODStage G y) :
    IsODStage G (F ⟨G.Ext⟩ x y) :=
  of_UT hl hF (c := ![x, y]) fun i => by fin_cases i <;> [exact hx; exact hy]

omit [Countable V] in
/-- The elements of the models `V[G ↾ α]`. -/
theorem of_stage (hα : α ∈ l) (h : InExt G.chkEmb (gRestr G α) z) : IsODStage G z :=
  ⟨α, hα, z, h, .of_opair_right (.self z)⟩

/-- Finite sequences of sets with the property. -/
theorem of_mem_FinSeq (hl : IsLim l) {M s : G.Ext} (hM : ∀ x, x ∈ M → IsODStage G x) (hs : s ∈ FinSeq M) :
    IsODStage G s := by
  obtain ⟨d, hd⟩ := exists_sep_isODStage hl.1 G (FinSeq M)
  refine ((hd s).1 ?_).2
  refine (FinSeq_induction (M := M) (Q := fun s => s ∈ FinSeq M ∧ s ∈ d) ?_ (fun s x hx ih => ?_) hs).2
  · exact ⟨empty_mem_FinSeq M, (hd _).2 ⟨empty_mem_FinSeq M, of_isOD hl .empty⟩⟩
  · have h1 := snoc_mem_FinSeq ih.1 hx
    exact ⟨h1, (hd _).2 ⟨h1, op₂ hl (F := fun _ s x => snoc s x) (by prove_up) ((hd s).1 ih.2).2
      (hM x hx)⟩⟩

end IsODStage

/-- **Every element of `L(ℝ*, Hom*)`** is ordinal definable in `V[G]` from `(ℝ*, Hom*)` and an
element of some `V[G ↾ α]`, `α < l`. -/
theorem isODStage_of_inL (hl : IsLim l) (G : Generic (levyCol l)) {z : G.Ext}
    (h : InL (opair (Rstar G) (Homstar G)) z) : IsODStage G z := by
  let R : G.Ext := Rstar G
  let H : G.Ext := Homstar G
  let X : G.Ext := opair R H
  have hX : IsODStage G X := .of_isOD hl (.self _)
  have hR : IsODStage G R := .of_isOD hl (.of_opair_left (.self _))
  have hH : IsODStage G H := .of_isOD hl (.of_opair_right (.self _))
  have hreal : ∀ x, x ∈ R → IsODStage G x := fun x hx => by
    obtain ⟨-, α, hα, h1⟩ := (mem_Rstar hl.1 G).1 hx
    exact .of_stage hα h1
  have hhom : ∀ A, A ∈ H → IsODStage G A ∧ A ⊆ R := fun A hA => by
    obtain ⟨α, hα, K, h, Y, T, -, rfl⟩ := (mem_Homstar hl.1 G).1 hA
    refine ⟨?_, fun x hx => (mem_inter.1 hx).2⟩
    refine IsODStage.of_UT hl (f := fun _ c => proj (c 0) (c 1) ∩ c 2) (by prove_up)
      (c := ![h.emb T, h.emb Y, Rstar G]) fun i => ?_
    fin_cases i
    · exact .of_stage hα ((IsImg.inExt_iff h).2 ⟨T, rfl⟩)
    · exact .of_stage hα ((IsImg.inExt_iff h).2 ⟨Y, rfl⟩)
    · exact hR
  -- the transitive closure of the pair
  have hbase : ∀ z, z ∈ tc (upair X X) → IsODStage G z := fun z hz => by
    let T : G.Ext := upair X X ∪ (X ∪ (upair R H ∪ (H ∪ (R ∪ Vs omega))))
    have hT : ∀ z, z ∈ T ↔ z = X ∨ (z = upair R R ∨ z = upair R H) ∨
        (z = R ∨ z = H) ∨ z ∈ H ∨ z ∈ R ∨ z ∈ Vs (omega : G.Ext) := fun z => by
      simp only [T, X, mem_union, mem_upair, or_self, opair]
    have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_)
      (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
    · rcases (hT z).1 h1 with rfl | (rfl | rfl) | (rfl | rfl) | h | h | h
      · exact hX
      · exact .op₂ hl (F := fun _ x y => upair x y) (by prove_up) hR hR
      · exact .op₂ hl (F := fun _ x y => upair x y) (by prove_up) hR hH
      · exact hR
      · exact hH
      · exact (hhom _ h).1
      · exact hreal _ h
      · exact .of_isOD hl (.of_mem_Vs_omega h)
    · rw [hT] at hy ⊢
      rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy | hy
      · simp only [X] at hw; unfold opair at hw; rw [mem_upair] at hw; tauto
      · rw [mem_upair, or_self] at hw; tauto
      · rw [mem_upair] at hw; tauto
      · exact .inr (.inr (.inr (.inr (.inl hw))))
      · exact .inr (.inr (.inr (.inl hw)))
      · exact .inr (.inr (.inr (.inr (.inl ((hhom _ hy).2 w hw)))))
      · obtain ⟨a, b, ha, hb, rfl⟩ :=
          mem_prod.1 ((mem_Rl.1 ((mem_Rstar hl.1 G).1 hy).1).1 w hw)
        exact .inr (.inr (.inr (.inr (.inr (opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha)
          (ord_mem_Vs isLim_omega hb))))))
      · exact .inr (.inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))))
  obtain ⟨α, hα, hz⟩ := h
  obtain ⟨d, hd⟩ := exists_sep_isODStage hl.1 G (Lv X α)
  have key : α ⊆ α → ∀ z, z ∈ Lv X α → z ∈ d := by
    refine IsOrd.induction (P := fun β => β ⊆ α → ∀ z, z ∈ Lv X β → z ∈ d)
      (fun β hβ ih hβα z hz => (hd z).2 ⟨Lv_mono hβα z hz, ?_⟩) hα (by prove_def)
    rcases mem_Lv.1 hz with hz | ⟨γ, hγ, hz⟩
    · exact hbase z hz
    · obtain ⟨hzM, c, hc, s, hs, h1⟩ := mem_PDef.1 hz
      have h2 : z = sep (Lv X γ) fun x => snoc s x ∈ Sat (Lv X γ) c := SetModel.ext fun x => by
        rw [mem_sep]
        exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩
      rw [h2]
      refine IsODStage.of_UT hl (f := fun _ d =>
        sep (Lv (d 0) (d 1)) fun x => snoc (d 2) x ∈ Sat (Lv (d 0) (d 1)) (d 3)) (by prove_up)
        (c := ![X, γ, s, c]) fun i => ?_
      fin_cases i
      · exact hX
      · exact .of_isOD hl (.ord (hβ.mem hγ))
      · exact .of_mem_FinSeq hl (fun x hx =>
          ((hd x).1 (ih γ hγ (fun w hw => hβα w (hβ.trans hw hγ)) x hx)).2) hs
      · exact .of_isOD hl (.of_mem_Vs_omega hc)
  exact ((hd z).1 (key (Subset.refl _) z hz)).2

/-- **The derived model in the models `V[G ↾ β]`.** For every `z ∈ L(ℝ*, Hom*)` there is `α < l`
such that the intersection of `z` with a set of `V[G ↾ β]`, `α ≤ β < l`, belongs to `V[G ↾ β]`. -/
theorem exists_inter_stage (hl : IsLim l) (G : Generic (levyCol l)) {z : G.Ext}
    (hz : InL (opair (Rstar G) (Homstar G)) z) : ∃ α, α ∈ l ∧ ∀ β, β ∈ l → α ⊆ β →
      ∀ (K : Generic (levyCol β)) (h : IsRestr G K) (b : K.Ext),
        ∃ d : K.Ext, h.emb d = z ∩ h.emb b := by
  obtain ⟨α, hα, y, hy, h1⟩ := isODStage_of_inL hl G hz
  obtain ⟨ζ, ξ, n, hζ, hξ, hn, h2⟩ := h1.exists_odc
  obtain ⟨ζ, rfl⟩ := G.exists_eq_chk_of_isOrd hζ
  obtain ⟨ξ, rfl⟩ := G.exists_eq_chk_of_isOrd hξ
  obtain ⟨n, -, rfl⟩ := G.chkEmb.exists_omega hn
  refine ⟨α, hα, fun β hβ hαβ K h b => ?_⟩
  obtain ⟨K₀, h₀⟩ := exists_isRestr G (hl.1.mem hα) (hl.1.1 _ hα)
  have hi : IsImg G.chkEmb K (gRestr G β) := h
  have h3 : InExt G.chkEmb (gRestr G β) (gRestr G α) := by
    have h3 := hi.inExt_inter (colP α)
    have h4 : gRestr G β ∩ G.chkEmb (colP α) = gRestr G α := by
      refine SetModel.ext fun u => ?_
      rw [gRestr, gRestr, mem_inter, mem_inter, mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, G.chkEmb.subset_iff.2 (colP_mono hαβ) _ h.2⟩, h.2⟩⟩
    rwa [h4] at h3
  obtain ⟨y, rfl⟩ := hi.inExt_iff.1 (hi.trans h3 hy)
  have hQ : UP.{u} fun _ (c : Fin 4 → _) => c 0 ∈ odc (opair (opair (c 2) (c 3)) (pfst (c 1)))
      (pfst (psnd (c 1))) (pfst (psnd (psnd (c 1)))) (psnd (psnd (psnd (c 1)))) := by prove_up
  obtain ⟨d, hd⟩ := exists_sep_stage hl.1 hβ h hQ b
    (opair y (opair (K.chkEmb ζ) (opair (K.chkEmb ξ) (K.chkEmb n))))
  refine ⟨d, SetModel.ext fun u => ?_⟩
  have h5 : ∀ w : K.Ext, h.emb w ∈ z ↔ (fun c : Fin 4 → G.Ext => c 0 ∈ odc
      (opair (opair (c 2) (c 3)) (pfst (c 1))) (pfst (psnd (c 1))) (pfst (psnd (psnd (c 1))))
      (psnd (psnd (psnd (c 1))))) ![h.emb w, h.emb (opair y (opair (K.chkEmb ζ) (opair (K.chkEmb ξ)
        (K.chkEmb n)))), Rstar G, Homstar G] := fun w => by
    have h6 : ∀ x, h.emb (K.chkEmb x) = G.chkEmb x := fun x => IsImg.emb_chk h x
    change _ ↔ h.emb w ∈ odc (opair (opair (Rstar G) (Homstar G)) (pfst (h.emb _)))
      (pfst (psnd (h.emb _))) (pfst (psnd (psnd (h.emb _)))) (psnd (psnd (psnd (h.emb _))))
    rw [h.emb.map_opair, h.emb.map_opair, h.emb.map_opair, h6, h6, h6]
    simp only [pfst_opair, psnd_opair]
    exact iff_of_eq (congrArg (h.emb w ∈ ·) h2)
  rw [mem_inter]
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := h.emb.mem_map.1 hu
    obtain ⟨h6, h7⟩ := (hd w).1 hw
    exact ⟨(h5 w).2 h7, h.emb.mem_iff.2 h6⟩
  · rintro ⟨h6, h7⟩
    obtain ⟨w, hw, rfl⟩ := h.emb.mem_map.1 h7
    exact h.emb.mem_iff.2 ((hd w).2 ⟨hw, (h5 w).1 h6⟩)

/-- A subset of a set of `V` that belongs to `L(ℝ*, Hom*)` belongs to some `V[G ↾ α]`, `α < l`. -/
theorem exists_stage_of_inL (hl : IsLim l) (G : Generic (levyCol l)) {z : G.Ext}
    (hz : InL (opair (Rstar G) (Homstar G)) z) {b : V} (hb : z ⊆ G.chkEmb b) :
    ∃ α, α ∈ l ∧ InExt G.chkEmb (gRestr G α) z := by
  obtain ⟨α, hα, h1⟩ := exists_inter_stage hl G hz
  obtain ⟨K, h⟩ := exists_isRestr G (hl.1.mem hα) (hl.1.1 _ hα)
  obtain ⟨d, hd⟩ := h1 α hα (Subset.refl _) K h (K.chkEmb b)
  refine ⟨α, hα, (IsImg.inExt_iff h).2 ⟨d, ?_⟩⟩
  have h2 : h.emb (K.chkEmb b) = G.chkEmb b := IsImg.emb_chk h b
  have h3 : h.emb d = z := by
    rw [hd, h2]
    exact SetModel.ext fun x => mem_inter.trans (and_iff_left_of_imp (hb x))
  exact h3.symm

/-- **The reals of the derived model.** -/
theorem mem_Rstar_iff_inL (hl : IsLim l) (G : Generic (levyCol l)) {x : G.Ext} :
    x ∈ Rstar G ↔ x ∈ Rl G.Ext ∧ InL (opair (Rstar G) (Homstar G)) x := by
  constructor
  · exact fun h => ⟨((mem_Rstar hl.1 G).1 h).1, (inL_left _ _).mem h⟩
  · rintro ⟨h1, h2⟩
    refine (mem_Rstar hl.1 G).2 ⟨h1, exists_stage_of_inL hl G h2 (b := prod omega omega) ?_⟩
    rw [G.chkEmb.map_prod, G.chkEmb.map_omega]
    exact (mem_Rl.1 h1).1

/-- The reals of the derived model are the elements of `ℝ*`. -/
theorem mem_Rl_derivedM_iff (hl : IsLim l) (G : Generic (levyCol l)) (x : DerivedM G) :
    x ∈ Rl (DerivedM G) ↔ (x : G.Ext) ∈ Rstar G := by
  rw [mem_Rstar_iff_inL hl]
  exact ((InL.emb (opair (Rstar G) (Homstar G))).mem_Rl_iff (x := x)).symm.trans
    (and_iff_left x.property).symm

end DerivedModel
