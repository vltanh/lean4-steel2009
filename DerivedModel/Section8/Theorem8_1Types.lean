module

public import SetModel

/-!
# Comparison with a set that codes a scale, without levels

Let `Q` be a transitive submodel of `P` with the same reals, such that `Q` satisfies AD and contains
a tree `T` on `ω × κ` for which the complement of `p[T]` is not Suslin in `Q`. Let `C` be a set of
reals of `P` that is not in `Q`. This file gives a property of `C`, stated in `P`, from which it
follows that every set of reals of `Q` is Wadge reducible to `C`, and which holds for every set `C`
of reals of `Q`. So the property can be moved by an elementary embedding from sets in `Q` to a set
outside `Q`. No level of `L(C, ℝ)` is mentioned.

* `TDet T κ C`: there is a sequence of types over `T`, all Wadge reducible to `C`, whose functions
  form a semiscale on the complement of `p[T]`, or every type over `T` is comparable with `C`.
* `tDet_of_mem`: `TDet T κ C` holds in `P` if `C` belongs to `Q`.
* `wLe_of_tDet`: if `C` does not belong to `Q`, then `TDet T κ C` implies that every set of reals of
  `Q` is Wadge reducible to `C`.
* `cU C`, `tOf C φ κ d`: the set on whose complement `C` codes a scale, and the tree that is coded
  by `C`, a norm `φ` on `cU C` and a real `d`.
* `TDetAll a C`: `TDet` for all trees that are coded in this way. `tDetAll_of_mem`: it holds for the
  sets in `Q`. `exists_rd_of_tDetAll`: it implies the reduction for a good tree of `Q`.

The theorem that is used is `EndEmb.types_wadge` of the library: the Wadge game of two types over a
tree of a model of AD is determined in every larger model of dependent choice with the same reals.

## References

* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of
  California, Berkeley, 2012, Sections 3.2, 3.6 and 3.7. Theorem 3.6.5 gives semiscales with norms
  in the envelope, and Theorem 3.7.1 is the comparison of two models. Types over a tree take the
  place of the envelope here.
-/

@[expose] public section

open SetModel

namespace DerivedModel

universe u v

/-! ### Types that are comparable with a set -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {T κ C φ d : V}

/-- There is a sequence of types over `T`, all Wadge reducible to `C`, whose functions form a
semiscale on the complement of `p[T]`, or every type over `T` is comparable with `C` in the Wadge
order. -/
def TDet (T κ C : V) : Prop :=
  (∃ F, IsTSq T κ F ∧ ∀ i, i ∈ (omega : V) → WLe (app F i) C) ∨
    ∀ C', IsType T κ C' → WLe C' C ∨ WLe C C'

@[defn] protected theorem DP.tDet {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => TDet (f c) (g c) (h c) := by unfold DerivedModel.TDet; prove_def

/-- The reals `z` that are not in the set on which `C` codes a scale. -/
noncomputable def cU (C : V) : V := sep (Rl V) fun z => ¬ ScLe C ∅ z z

@[defn] protected theorem DT.cU {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cU (f c) := by
  unfold DerivedModel.cU; prove_def

theorem mem_cU {z : V} : z ∈ cU C ↔ z ∈ Rl V ∧ ¬ ScLe C ∅ z z := mem_sep

/-- The set of pairs of finite sequences that is coded by a norm `φ` of `cU C` onto `κ` and a real
`d`. -/
noncomputable def tOf (C φ κ d : V) : V := sqT κ (cds (seqOrd κ) (sqN (cU C) φ κ) d)

@[defn] protected theorem DT.tOf {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DT fun c => tOf (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.tOf; prove_def

/-- The function `φ` is a norm of `cU C` onto `κ`, and its prewellorder is the relation with the
number `a` that is coded by `cU C`. -/
def IsCUNorm (a C φ κ : V) : Prop := IsNm (cU C) φ κ ∧
  ∀ x, x ∈ cU C → ∀ y, y ∈ cU C → (LeN a (cU C) ∅ x y ↔ app φ x ⊆ app φ y)

@[defn] protected theorem DP.isCUNorm {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃)
    (h₄ : DT f₄) : DP fun c => IsCUNorm (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.IsCUNorm; prove_def

/-- `TDet T κ C` holds for all trees `T` that are coded by `C`, a norm of `cU C`, and a real. -/
def TDetAll (a C : V) : Prop := ∀ φ κ d, IsCUNorm a C φ κ → d ∈ Rl V → IsTreeOn (tOf C φ κ d) κ →
  TDet (tOf C φ κ d) κ C

@[defn] protected theorem DP.tDetAll {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => TDetAll (f c) (g c) := by unfold DerivedModel.TDetAll; prove_def

end Defs

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UP.tDet {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UP fun A c => TDet (f A c) (g A c) (h A c) := by
  unfold DerivedModel.TDet; prove_up

@[defnu] protected theorem UT.cU {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => cU (f A c) := by unfold DerivedModel.cU; prove_up

@[defnu] protected theorem UT.tOf {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => tOf (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.tOf; prove_up

@[defnu] protected theorem UP.isCUNorm {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => IsCUNorm (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold DerivedModel.IsCUNorm; prove_up

@[defnu] protected theorem UP.tDetAll {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => TDetAll (f A c) (g A c) := by unfold DerivedModel.TDetAll; prove_up

end Uniform

/-! ### Sets in the submodel and sets outside it -/

section Models

variable {Q : Type u} {P : Type v} [L.Structure Q] [L.Structure P] [IsZF Q] [IsZF P] (e : EndEmb Q P)
  {T κ C : Q}

theorem _root_.SetModel.IsType.subset {V : Type u} [L.Structure V] [IsZF V] {T κ C : V} (h : IsType T κ C) :
    C ⊆ Rl V := let ⟨_, _, h⟩ := h; h.1

/-- Two types over a tree of `Q` are comparable in `P`. -/
theorem wLe_or_of_isType (hR : e (Rl Q) = Rl P) (hA : AD Q) (hD : DCon (Rl P)) (hκ : IsOrd κ)
    (hT : IsTreeOn T κ) {C C' : P} (hC : IsType (e T) (e κ) C) (hC' : IsType (e T) (e κ) C') :
    WLe C C' ∨ WLe C' C :=
  (e.types_wadge hR hA hD hκ hT hC hC').imp (fun ⟨f, hf, h⟩ => ⟨f, hf, .inl h⟩) fun ⟨f, hf, h⟩ =>
    ⟨f, hf, .inr h⟩

/-- **The property holds for the sets in the submodel.** -/
theorem tDet_of_mem (hR : e (Rl Q) = Rl P) (hA : AD Q) (hD : DCon (Rl P)) (hκ : IsOrd κ)
    (hT : IsTreeOn T κ) (hC : C ⊆ Rl Q) : TDet (e T) (e κ) (e C) := by
  have hDQ : DCon (Rl Q) := e.dcon_Rl_of_eq hR hD
  by_cases h : ∃ C₁, IsType T κ C₁ ∧ WLe C C₁
  · obtain ⟨C₁, h1, h2⟩ := h
    refine .inr fun C' hC' => ?_
    rcases wLe_or_of_isType e hR hA hD hκ hT ((e.isType_iff hR hκ hT).2 h1) hC' with h3 | h3
    · exact .inr (((e.wLe_iff hR).2 h2).trans h3)
    · obtain ⟨C', h4, rfl⟩ := e.exists_eq_of_wLe hR h3
      exact (hA.wLe_total h4 hC).imp (e.wLe_iff hR).2 (e.wLe_iff hR).2
  · obtain ⟨F, hF, h1⟩ := hA.exists_isTSq_of_not_wLe hDQ hκ hT hC fun C₁ h1 h2 => h ⟨C₁, h1, h2⟩
    refine .inl ⟨e F, (e.isTSq_iff hR hκ hT).2 hF, fun i hi => ?_⟩
    obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    rw [← e.map_app]
    exact (e.wLe_iff hR).2 (h1 i hi').1

/-- **The property for a set outside the submodel.** Let the complement of `p[T]` not be Suslin in
`Q`, and let `C` be a set of reals of `P` that is not in `Q`. Then every set of reals of `Q` is
Wadge reducible to `C`. -/
theorem wLe_of_tDet (hR : e (Rl Q) = Rl P) (hA : AD Q) (hD : DCon (Rl P)) (hκ : IsOrd κ)
    (hT : IsTreeOn T κ) (hs : ¬ IsSuslin (Rl Q \ proj T κ)) {C : P} (hn : ∀ C' : Q, e C' ≠ C)
    (h : TDet (e T) (e κ) C) {E : Q} (hE : E ⊆ Rl Q) : WLe (e E) C := by
  have hDQ : DCon (Rl Q) := e.dcon_Rl_of_eq hR hD
  obtain ⟨C₀, hC₀, hEC⟩ := hA.exists_wLe_isType hDQ hκ hT hs hE
  refine ((e.wLe_iff hR).2 hEC).trans ?_
  have hC₀' : IsType (e T) (e κ) (e C₀) := (e.isType_iff hR hκ hT).2 hC₀
  rcases h with ⟨F, hF, h1⟩ | h
  swap
  · refine (h _ hC₀').resolve_right fun h1 => ?_
    obtain ⟨C', -, h2⟩ := e.exists_eq_of_wLe hR h1
    exact hn C' h2.symm
  by_contra hcon
  -- all types of the sequence are reducible to `C₀`
  have h2 : ∀ i, i ∈ (omega : P) → WLe (app F i) (e C₀) := fun i hi =>
    (wLe_or_of_isType e hR hA hD hκ hT (hF.1 i hi) hC₀').resolve_right fun h2 => hcon (h2.trans (h1 i hi))
  obtain ⟨f, hf, h3⟩ := hD.ccRl.exists_seq (P := fun i c => app F i = rd (e C₀) c) fun i hi =>
    let ⟨c, hc, _, h4⟩ := (h2 i hi).exists_rd; ⟨c, hc, h4⟩
  obtain ⟨r, hr, h4⟩ := exists_row hf
  rw [← hR] at hr
  obtain ⟨r, -, rfl⟩ := e.mem_map.1 hr
  have h5 : IsTSq (e T) (e κ) (e (lam omega fun i => rd C₀ (row i r))) := by
    refine hF.congr fun i hi => ?_
    rw [e.map_lam (F' := fun i => rd (e C₀) (row i (e r))) fun i _ => by rw [e.map_rd hR, e.map_row],
      e.map_omega, app_lam hi, h4 i hi, h3 i hi]
  exact hs (((e.isTSq_iff hR hκ hT).1 h5).isSuslin hκ hT hDQ)

theorem map_cU (hR : e (Rl Q) = Rl P) (C : Q) : e (cU C) = cU (e C) := by
  rw [cU, cU, e.map_sep (P' := fun z => ¬ ScLe (e C) ∅ z z) fun z hz => ?_, hR]
  unfold ScLe
  rw [← e.map_jn hz hz, ← e.map_empty, ← e.map_mk empty_mem_omega (jn_mem hz hz), e.mem_iff]

theorem cU_subset {V : Type u} [L.Structure V] [IsZF V] (C : V) : cU C ⊆ Rl V := fun _ h => (mem_cU.1 h).1

theorem map_tOf (hR : e (Rl Q) = Rl P) {φ d : Q} (hφ : IsNm (cU C) φ κ) (hd : d ∈ Rl Q) :
    e (tOf C φ κ d) = tOf (e C) (e φ) (e κ) (e d) := by
  have hκ := hφ.1
  have h1 := (isNm_sqN (cU_subset C) hφ).2.1.dom_eq
  rw [tOf, tOf, e.map_sqT hκ, e.map_cds hR (h1 ▸ fun _ h => ((mem_sqD).1 h).1) hd, e.map_sqN hR _ _ hκ,
    map_cU e hR, (e.map_seqIso hκ).2]

/-- **The property for all coded trees holds for the sets in the submodel.** -/
theorem tDetAll_of_mem (hR : e (Rl Q) = Rl P) (hA : AD Q) (hD : DCon (Rl P)) (a : ℕ) {C : Q}
    (hC : C ⊆ Rl Q) : TDetAll (num a) (e C) := by
  rintro φ κ d ⟨hφ, h1⟩ hd hT
  rw [← map_cU e hR] at hφ h1
  have h0 := empty_mem_omega (V := Q)
  obtain ⟨φ, κ, h2, rfl, rfl⟩ := e.exists_isNm (R := fun x y => LeN (num a) (cU C) ∅ x y) hφ
    fun x y hx hy => by
      rw [← h1 _ (e.mem_iff.2 hx) _ (e.mem_iff.2 hy), ← e.map_num, ← e.map_empty,
        e.leN_iff (num_mem_omega _) h0 (cU_subset C x hx) (cU_subset C y hy)]
  rw [← hR] at hd
  obtain ⟨d, hd', rfl⟩ := e.mem_map.1 hd
  rw [← map_tOf e hR h2 hd'] at hT ⊢
  exact tDet_of_mem e hR hA hD h2.1 (e.isTreeOn_iff.1 hT) hC

/-- Under AD every tree on `ω × κ` is coded by a norm onto `κ` and a real. -/
theorem _root_.SetModel.AD.exists_sqT_eq (hA : AD Q) {X φ : Q} (hX : X ⊆ Rl Q) (hφ : IsNm X φ κ)
    (hω : omega ⊆ κ) (hT : IsTreeOn T κ) : ∃ d, d ∈ Rl Q ∧ T = sqT κ (cds (seqOrd κ) (sqN X φ κ) d) := by
  have hκ := hφ.1
  have h1 := isNm_sqN hX hφ
  let F : Q → Q := fun z => app (seqIso κ) (snoc (psnd z) (cs (pfst z)))
  have hF : DT fun c : Fin 1 → Q => F (c 0) := by prove_def
  have h4 : ∀ {s t}, s ∈ FinSeq (omega : Q) → t ∈ FinSeq κ → snoc t (cs s) ∈ FinSeq κ :=
    fun hs ht => snoc_mem_FinSeq ht (hω _ (cs_mem hs))
  have h5 : ∀ {z}, z ∈ T → ∃ s t, s ∈ FinSeq (omega : Q) ∧ t ∈ FinSeq κ ∧ z = opair s t := fun hz => by
    obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := hT.1 _ hz
    exact ⟨s, t, mem_FinSeq.2 ⟨m, hm, hs⟩, mem_FinSeq.2 ⟨m, hm, ht⟩, rfl⟩
  obtain ⟨d, hd, h2⟩ := hA.exists_cds (S := repl T F) (fun _ h => ((mem_sep).1 h).1) h1.1 h1.2.1 h1.2.2
    fun η hη => by
      obtain ⟨z, hz, rfl⟩ := (mem_repl).1 hη
      obtain ⟨s, t, hs, ht, rfl⟩ := h5 hz
      change app (seqIso κ) _ ∈ _
      rw [pfst_opair, psnd_opair]
      exact (isFunc_seqIso hκ).app_mem (h4 hs ht)
  refine ⟨d, hd, ?_⟩
  rw [h2]
  have h6 : ∀ {s t}, s ∈ FinSeq (omega : Q) → t ∈ FinSeq κ →
      (app (seqIso κ) (snoc t (cs s)) ∈ repl T F ↔ opair s t ∈ T) := fun {s t} hs ht => by
    refine (mem_repl).trans ⟨fun ⟨z, hz, h⟩ => ?_,
      fun h => ⟨_, h, by change _ = app (seqIso κ) _; rw [pfst_opair, psnd_opair]⟩⟩
    obtain ⟨s', t', hs', ht', rfl⟩ := h5 hz
    have h7 : app (seqIso κ) (snoc t (cs s)) = app (seqIso κ) (snoc t' (cs s')) := by
      rw [h]; change app (seqIso κ) _ = _; rw [pfst_opair, psnd_opair]
    have h8 := seqIso_inj hκ (h4 hs ht) (h4 hs' ht') h7
    obtain ⟨h9, h10⟩ := snoc_inj ht ht' (hω _ (cs_mem hs)) (hω _ (cs_mem hs')) h8
    rwa [h9, cs_inj hs hs' h10]
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨s, t, hs, ht, rfl⟩ := h5 hz
    exact (mem_sep).2 ⟨opair_mem_prod.2 ⟨hs, ht⟩, by rw [pfst_opair, psnd_opair]; exact (h6 hs ht).2 hz⟩
  · obtain ⟨hz, h7⟩ := (mem_sep).1 hz
    obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 hz
    rw [pfst_opair, psnd_opair] at h7
    exact (h6 hs ht).1 h7

/-- **Reduction to a set that codes a scale.** Let `C` be a set of reals of `P` that codes a scale
on the complement of the projection of a good tree `T` of `Q`, such that `C` is not in `Q`. If the
complement is not Suslin in `Q`, and `TDetAll` holds for `C`, then every set of reals of `Q` has the
form `rd C r`. -/
theorem exists_rd_of_tDetAll (hR : e (Rl Q) = Rl P) (hA : AD Q) (hD : DCon (Rl P)) {a : Fin 5 → ℕ} {Ξ : Q}
    (hG : IsGT a κ T Ξ) (hs : ¬ IsSuslin (Rl Q \ proj T κ)) {C : P}
    (hS : ScaleOn C (Rl P \ e (proj T κ))) (h : TDetAll (num (a 0)) C) (hn : ∀ C' : Q, e C' ≠ C) {E : Q}
    (hE : E ⊆ Rl Q) : ∃ r, r ∈ Rl P ∧ IsCts (lam (Rl P) (cf (odd r))) ∧ e E = rd C r := by
  have h0 := empty_mem_omega (V := P)
  have hp : proj T κ ⊆ Rl Q := fun x hx => mem_Rl.2 (mem_proj.1 hx).1
  have hU : cU C = e (proj T κ) := SetModel.ext fun z => by
    have h1 : z ∈ e (proj T κ) → z ∈ Rl P := fun h => by rw [← hR]; exact e.subset_iff.2 hp z h
    rw [mem_cU]
    refine ⟨fun ⟨h, h2⟩ => ?_, fun h =>
      ⟨h1 h, fun h2 => (mem_sdiff.1 ((hS.mem_iff h0 (h1 h)).1 h2)).2 h⟩⟩
    by_contra h3
    exact h2 ((hS.mem_iff h0 h).2 (mem_sdiff.2 ⟨h, h3⟩))
  obtain ⟨φ, hφ⟩ := hG.norms
  have hN := hφ.isNm hG.ord
  obtain ⟨d, hd, hd'⟩ := hA.exists_sqT_eq hp hN hG.inf hG.tree
  have h1 : tOf C (e (app φ ∅)) (e κ) (e d) = e T := by
    have h2 := (isNm_sqN hp hN).2.1.dom_eq
    conv_rhs => rw [hd']
    rw [tOf, hU, e.map_sqT hG.ord, e.map_cds hR (h2 ▸ fun _ h => ((mem_sqD).1 h).1) hd,
      e.map_sqN hR _ _ hG.ord, (e.map_seqIso hG.ord).2]
  have h2 : IsCUNorm (num (a 0)) C (e (app φ ∅)) (e κ) := by
    refine ⟨by rw [hU]; exact e.isNm_iff.2 hN, ?_⟩
    rw [hU, e.forall_mem]
    intro x hx
    rw [e.forall_mem]
    intro y hy
    rw [← e.map_num, ← e.map_empty, e.leN_iff (num_mem_omega _) empty_mem_omega (hp x hx) (hp y hy),
      hφ.le ∅ x y empty_mem_omega (hp x hx) (hp y hy), ← e.map_app, ← e.map_app, e.subset_iff]
    exact ⟨fun h => h.2.resolve_left fun h => h hy, fun h => ⟨hx, .inr h⟩⟩
  have h3 := h _ _ (e d) h2 (e.mem_Rl_iff.2 hd) (by rw [h1]; exact e.isTreeOn_iff.2 hG.tree)
  rw [h1] at h3
  exact (wLe_of_tDet e hR hA hD hG.ord hG.tree hs hn h3 hE).exists_rd

end Models

end DerivedModel
