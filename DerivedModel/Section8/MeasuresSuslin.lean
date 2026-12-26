module

public import DerivedModel.Section8.PartitionFlip

/-!
# The Martin-Solovay tree of a homogeneity system

The direction from left to right of Theorem 8.5 of J. R. Steel, *The derived model theorem*: a homogeneous
set of reals is Suslin and co-Suslin.

* `msT κ l θ μ`: the Martin-Solovay tree of a homogeneity system `μ` over `ω` with support `κ`. The second
  coordinates of a node over `s` are ordinals `α_0, …, α_n`, with `α_i` in the ultrapower of `l` by
  `μ_{s ↾ i}`, and with `α_{i+1}` below the image of `α_i` in the ultrapower by `μ_{s ↾ (i+1)}`.
* `proj_msT`: the projection of this tree is the complement of the set `S_μ` of the system. `AD.proj_msT`:
  this holds under `AD` and dependent choice for the reals for every cardinal `l` with `κ < l < Θ`.
* `isTreeOn_of_isTr`, `isTr_of_isTreeOn`: trees on `ω × κ` in the two senses.
* `AD.isSuslin_compl_homS`: under `AD` and dependent choice for the reals, the complement of the set `S_μ`
  of a homogeneity system `μ` over `ω` with support `κ < Θ` is Suslin.
* `IsHomogFor.scs`: the projection of a homogeneous tree on `ω × κ`, `κ < Θ`, is Suslin and co-Suslin.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {κ l θ k T μ x : V}

/-! ### Trees in the two senses -/

theorem isTreeOn_of_isTr (hT : IsTr omega κ T) : IsTreeOn T κ := hT

theorem isTr_of_isTreeOn (hT : IsTreeOn T κ) : IsTr omega κ T := hT

/-! ### The tree -/

/-- The condition on the last node of an initial segment of the Martin-Solovay tree. -/
def MsC (κ l μ k s t : V) : Prop :=
  app t k ∈ jO (FinSeq κ) l (app μ (rst s k)) ∧
    ∀ i, i ∈ k → succ i = k → app t k ∈
      jj (FinSeq κ) l (app μ (rst s i)) (app μ (rst s k)) i (app t i)

/-- **The Martin-Solovay tree** of the homogeneity system `μ` over `ω` with support `κ`. -/
noncomputable def msT (κ l θ μ : V) : V := iniTree θ (MsC κ l μ)

theorem dp_msC : DP fun c : Fin 3 → V => MsC κ l μ (c 0) (c 1) (c 2) := by
  unfold DerivedModel.MsC; prove_def

theorem isTreeOn_msT : IsTreeOn (msT κ l θ μ) θ := isTreeOn_iniTree dp_msC

theorem mem_proj_msT : x ∈ proj (msT κ l θ μ) θ ↔ IsFunc x omega omega ∧ ∃ y, IsFunc y omega θ ∧
    ∀ i, i ∈ (omega : V) → app y i ∈ jO (FinSeq κ) l (app μ (rst x i)) ∧
      app y (succ i) ∈ jj (FinSeq κ) l (app μ (rst x i)) (app μ (rst x (succ i))) i (app y i) := by
  constructor
  · intro hx
    have hxf := (mem_proj.1 hx).1
    obtain ⟨y, hy, h1⟩ := exists_of_mem_proj_iniTree dp_msC hx
    refine ⟨hxf, y, hy, fun i hi => ?_⟩
    have hs := succ_mem_omega hi
    have h2 := (h1 i hi).1
    have h3 := (h1 _ hs).2 i (mem_succ.2 (.inr rfl)) rfl
    have hi1 : i ∈ succ i := mem_succ.2 (.inr rfl)
    have hi2 : i ∈ succ (succ i) := mem_succ.2 (.inl hi1)
    have hs1 : succ i ∈ succ (succ i) := mem_succ.2 (.inr rfl)
    rw [hy.app_rst (mem_omega_subset hs) hi1, rst_rst fun z hz => mem_succ.2 (.inl hz)] at h2
    rw [hy.app_rst (mem_omega_subset (succ_mem_omega hs)) hs1,
      hy.app_rst (mem_omega_subset (succ_mem_omega hs)) hi2,
      rst_rst fun z hz => mem_succ.2 (.inl hz), rst_rst fun z hz => mem_succ.2 (.inl (mem_succ.2 (.inl hz)))] at h3
    exact ⟨h2, h3⟩
  · rintro ⟨hx, y, hy, h⟩
    refine (EndEmb.id V).mem_proj_iniTree dp_msC hx hy fun k s t hk hs ht h1 h2 => ?_
    change s = rst x (succ k) at h1
    change t = rst y (succ k) at h2
    subst h1 h2
    have hs := succ_mem_omega hk
    have hk1 : k ∈ succ k := mem_succ.2 (.inr rfl)
    refine ⟨?_, fun i hi hik => ?_⟩
    · rw [hy.app_rst (mem_omega_subset hs) hk1, rst_rst fun z hz => mem_succ.2 (.inl hz)]
      exact (h k hk).1
    · subst hik
      have hi' := mem_omega_of_mem hk hi
      rw [hy.app_rst (mem_omega_subset hs) hk1,
        hy.app_rst (mem_omega_subset hs) (mem_succ.2 (.inl hi)),
        rst_rst fun z hz => mem_succ.2 (.inl hz), rst_rst fun z hz => mem_succ.2 (.inl (mem_succ.2 (.inl hz)))]
      exact (h i hi').2

/-- **The projection of the Martin-Solovay tree** is the complement of the set of the system. The hypotheses
on the cardinal `l > κ` are that the functions from `κ^{<ω}` to `l` are prewellordered modulo every ultrafilter
on `κ^{<ω}`, that the ordinals that they represent are in `θ`, and dependent choice for these functions. -/
theorem proj_msT (hu : ∀ U, IsUltOn (FinSeq κ) U → IsUlp (FinSeq κ) l U)
    (hbd : ∀ U, IsUltOn (FinSeq κ) U → jO (FinSeq κ) l U ⊆ θ) (hdF : DCon (prod omega (funcs (FinSeq κ) l)))
    (hκ : IsOrd κ) (hl : IsCard l) (hκl : κ ∈ l) (hω : omega ⊆ κ) (hμ : IsHomog k omega κ μ) :
    proj (msT κ l θ μ) θ = Rl V \ homS omega μ := by
  refine SetModel.ext fun x => ?_
  rw [mem_proj_msT, mem_sdiff, mem_Rl, mem_homS]
  refine and_congr_right fun hx => ?_
  rw [and_iff_right hx]
  have ht := hμ.isTower hx
  have hat : ∀ m, m ∈ (omega : V) → app (twr μ x) m = app μ (rst x m) := fun m hm => app_twr hm
  rw [ht.ctblComplete_iff_cc]
  have hU : ∀ m, m ∈ (omega : V) → IsUlp (FinSeq κ) l (app (twr μ x) m) := fun m hm =>
    hu _ (ht.isUltOn hm)
  constructor
  · rintro ⟨y, hy, h1⟩ hc
    refine ht.isCohSeq.not_descending hU hdF hc (a := y) fun m hm => ?_
    rw [hat m hm, hat _ (succ_mem_omega hm)]
    exact (h1 m hm).2
  · intro hc
    obtain ⟨a, ha, h1⟩ := ht.isCohSeq.exists_descending hU hκ hω hl hκl hc
    refine ⟨a, ha.isFunc fun m hm => hbd _ (ht.isUltOn hm) _ (h1 m hm).1, fun i hi => ?_⟩
    have h2 := h1 i hi
    rwa [hat i hi, hat _ (succ_mem_omega hi)] at h2

theorem FlipHyp.proj_msT (h : FlipHyp κ l θ) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hμ : IsHomog k omega κ μ) :
    proj (msT κ l θ μ) θ = Rl V \ homS omega μ :=
  DerivedModel.proj_msT h.ulp h.bd h.dcF hκ h.pc.2.2.1 h.mem hω hμ

/-- **The projection of the Martin-Solovay tree** under `AD` and dependent choice for the reals, for a cardinal
`l` with `κ < l < Θ`. -/
theorem AD.proj_msT (hA : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ)
    (hl : IsCard l) (hκl : κ ∈ l) (hlθ : l ∈ θ) (hμ : IsHomog k omega κ μ) :
    proj (msT κ l θ μ) θ = Rl V \ homS omega μ := by
  have h0 : ∅ ∈ l := hl.1.trans (hω _ empty_mem_omega) hκl
  exact DerivedModel.proj_msT (fun U hU => AD.isUlp_of_mem_theta hA hdc hθ hκ hlθ h0 hU)
    (fun U hU => AD.jO_subset_theta hA hdc hθ hκ hlθ h0 hU)
    ((isImR_omega.prod (AD.isImR_funcs_of_mem_theta hA hθ hκ hlθ h0)).dcon hdc) (hθ.isOrd.mem hκ) hl hκl hω hμ

/-- A homogeneity system over `ω` with a countable support defines the set of all reals. -/
theorem homS_of_countable (hμ : IsHomog k omega κ μ) (hκ : κ ≼ᶜ omega) : homS omega μ = Rl V :=
  SetModel.ext fun x => by
    rw [mem_homS, mem_Rl]
    exact and_iff_left_of_imp fun hx => (hμ.isTower hx).ctblComplete_of_countable hκ

/-- **The complement of a homogeneous set is Suslin.** It is the projection of the Martin-Solovay tree with
ordinals in the ultrapowers of `κ⁺`, the cardinal of the ordinals that inject into `κ`. -/
theorem AD.isSuslin_compl_homS (hA : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hμ : IsHomog k omega κ μ) : IsSuslin (Rl V \ homS omega μ) := by
  have hκO := hθ.isOrd.mem hκ
  by_cases hω : omega ⊆ κ
  · obtain ⟨l, hl, hm⟩ := exists_hartogs κ
    exact ⟨_, θ, hθ.isOrd, isTreeOn_msT, (AD.proj_msT hA hdc hθ hκ hω hl ((hm κ).2 ⟨hκO, .refl _⟩)
      (hA.hartogs_mem_theta hθ hκ hω hl.1 hm) hμ).symm⟩
  · have h1 : κ ≼ᶜ omega := leC_of_subset ((isOrd_omega.trichotomy hκO).elim
      (fun h => (hω (hκO.1 _ h)).elim) fun h => h.elim (fun h => h ▸ Subset.refl _) (isOrd_omega.1 _))
    rw [homS_of_countable hμ h1]
    refine ⟨∅, ∅, isOrd_empty, ⟨fun z hz => (notMem_empty _ hz).elim, fun s t n h =>
      (notMem_empty _ h).elim⟩, SetModel.ext fun x => ?_⟩
    rw [mem_sdiff, mem_proj]
    constructor
    · exact fun h => (h.2 h.1).elim
    · rintro ⟨-, y, -, h2⟩
      exact (notMem_empty _ (h2 _ empty_mem_omega)).elim

/-- **Theorem 8.5, from left to right.** Under `AD` and dependent choice for the reals, the projection of
a homogeneous tree on `ω × κ` for `κ < Θ` is Suslin and co-Suslin. -/
theorem IsHomogFor.scs (hμ : IsHomogFor k omega κ T μ) (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ)
    (hκ : κ ∈ θ) : SCS (proj T κ) := by
  refine ⟨⟨T, κ, hθ.isOrd.mem hκ, hμ.tree, rfl⟩, ?_⟩
  have h1 : proj T κ = homS omega μ := hμ.proj_eq
  rw [h1]
  exact AD.isSuslin_compl_homS h hdc hθ hκ hμ.sys

end DerivedModel
