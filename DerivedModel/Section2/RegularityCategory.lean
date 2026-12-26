module

public import DerivedModel.Section2.RegularityForcing

/-!
# The property of Baire for universally Baire sets

The poset is the countable set of the basic open sets of reals (`nbF`), and the ideal is that of the
meager sets (`IsMgR`). Trees with complementary projections in the extensions by this poset have
projections with the property of Baire (`hasBP_of_trees`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-- The set `N` of reals is meager: it is covered by the elements of a countable set of nowhere dense
sets. -/
def IsMgR [IsZF V] (N : V) : Prop :=
  ∃ S, S ≼ᶜ omega ∧ (∀ A, A ∈ S → IsNwd (opR V) A) ∧ N ⊆ sUnion S

@[defn] protected theorem _root_.SetModel.DP.isMgR [IsZF V] {n : ℕ} {f : (Fin n → V) → V}
    (hf : DT f) : DP fun c => IsMgR (f c) := by
  unfold DerivedModel.IsMgR SetModel.opR; prove_def

variable [IsZFC V]

variable (V) in
/-- The set of the basic open sets of reals. -/
noncomputable def nbP : V := repl (FinSeq omega) nb

theorem mem_nbP {U : V} : U ∈ nbP V ↔ ∃ s, s ∈ FinSeq (omega : V) ∧ U = nb s := by
  rw [nbP, mem_repl]

theorem nbP_leC : nbP V ≼ᶜ omega := (repl_leC _).trans FinSeq_omega_leC

theorem empty_mem_FinSeq_omega : (∅ : V) ∈ FinSeq (omega : V) :=
  mem_FinSeq.2 ⟨∅, empty_mem_omega, (isFn_lam (F := fun _ => (∅ : V)) ∅).isFunc
    (fun k hk => (notMem_empty k hk).elim) |> fun h => by
      rwa [show lam (∅ : V) (fun _ => (∅ : V)) = ∅ from SetModel.ext fun z =>
        ⟨fun hz => by
          obtain ⟨a, b, ha, -, -⟩ := mem_prod.1 (h.1 z hz)
          exact (notMem_empty a ha).elim, fun hz => (notMem_empty z hz).elim⟩] at h⟩

variable (V) in
/-- The poset of the basic open sets of reals. -/
noncomputable def nbF : ForcingNotion V :=
  subF (nbP V) ⟨_, mem_nbP.2 ⟨∅, empty_mem_FinSeq_omega, rfl⟩⟩

theorem rst_mem_FinSeq_omega {x n : V} (hx : x ∈ Rl V) (hn : n ∈ (omega : V)) :
    rst x n ∈ FinSeq (omega : V) ∧ dom (rst x n) = n :=
  have h := (mem_Rl.1 hx).rst (mem_omega_subset hn)
  ⟨mem_FinSeq.2 ⟨n, hn, h⟩, h.dom_eq⟩

/-- A real in a basic open set `U` has a basic neighborhood inside `U` whose elements have the same
first `n` digits. -/
theorem exists_nb_subset {U x n : V} (hU : U ∈ opR V) (hx : x ∈ U) (hn : n ∈ (omega : V)) :
    ∃ Z, Z ∈ nbP V ∧ Z ⊆ U ∧ x ∈ Z ∧ ∀ z, z ∈ Z → rst z n = rst x n := by
  have hxR := (mem_opR.1 hU).1 x hx
  obtain ⟨m, hm, h1⟩ := (mem_opR.1 hU).2 x hx
  obtain ⟨M, hM, hmM, hnM⟩ := exists_omega_max hm hn
  obtain ⟨h2, h3⟩ := rst_mem_FinSeq_omega hxR hM
  have h4 : ∀ z, z ∈ nb (rst x M) → z ∈ Rl V ∧ rst z M = rst x M := fun z hz => by
    obtain ⟨h5, h6⟩ := mem_nb.1 hz
    rw [h3] at h6
    exact ⟨mem_Rl.2 h5, h6⟩
  refine ⟨_, mem_nbP.2 ⟨_, h2, rfl⟩, fun z hz => ?_, mem_nb.2 ⟨mem_Rl.1 hxR, by rw [h3]⟩,
    fun z hz => ?_⟩
  · obtain ⟨h5, h6⟩ := h4 z hz
    exact h1 z h5 (by rw [← rst_rst hmM, h6, rst_rst hmM])
  · have hnM' := (isOrd_of_mem_omega hM).1 _ hnM
    rw [← rst_rst hnM', (h4 z hz).2, rst_rst hnM']

theorem nbP_sub {U : V} (hU : U ∈ nbP V) : U ∈ opR V := by
  obtain ⟨s, hs, rfl⟩ := mem_nbP.1 hU; exact nb_mem_opR hs

theorem isRealForcing_nbF : IsRealForcing (nbF V) where
  sub U hU := (mem_opR.1 (nbP_sub hU)).1
  ne U hU := by obtain ⟨s, hs, rfl⟩ := mem_nbP.1 hU; exact exists_mem_nb hs
  le_iff := subF_le
  const U n hU hn := by
    obtain ⟨s, hs, rfl⟩ := mem_nbP.1 hU
    obtain ⟨x, hx⟩ := exists_mem_nb hs
    obtain ⟨Z, h1, h2, -, h3⟩ := exists_nb_subset (nb_mem_opR hs) hx hn
    exact ⟨Z, h1, h2, _, h3⟩

theorem isNwd_empty (τ : V) : IsNwd τ (∅ : V) := fun W hW hx =>
  ⟨W, hW, hx, Subset.refl _, fun x _ => notMem_empty x⟩

theorem isSmallIdeal_nbF : IsSmallIdeal (nbF V) IsMgR where
  dp := by prove_def
  mono A B hAB := fun ⟨S, h1, h2, h3⟩ => ⟨S, h1, h2, fun x hx => h3 x (hAB x hx)⟩
  union J hJ h := by
    obtain ⟨g, -, hg⟩ := exists_fn (R := fun A S : V => S ≼ᶜ omega ∧
      (∀ B, B ∈ S → IsNwd (opR V) B) ∧ A ⊆ sUnion S) J (fun A hA => h A hA) (by unfold SetModel.opR; prove_def)
    refine ⟨bigU J (app g), (bigU_leC (l := omega) (by prove_def) fun A hA => (hg A hA).1).trans
      ((prod_leC hJ (LeC.refl _)).trans omega_prod_leC), fun B hB => ?_, fun x hx => ?_⟩
    · obtain ⟨A, hA, h1⟩ := (mem_bigU).1 hB
      exact (hg A hA).2.1 B h1
    · obtain ⟨A, hA, h1⟩ := mem_sUnion.1 hx
      obtain ⟨B, hB, h2⟩ := mem_sUnion.1 ((hg A hA).2.2 x h1)
      exact mem_sUnion.2 ⟨B, (mem_bigU).2 ⟨A, hA, hB⟩, h2⟩
  compat U W hU hW h := by
    by_cases h1 : ∃ x, x ∈ U ∩ W
    · obtain ⟨x, hx⟩ := h1
      obtain ⟨Z, h2, h3, -⟩ := exists_nb_subset
        (isTop_opR.2.2.1 U W (nbP_sub hU) (nbP_sub hW)) hx empty_mem_omega
      exact ⟨Z, h2, h3⟩
    · exact (h ⟨∅, leC_of_subset fun z hz => (notMem_empty z hz).elim,
        fun A hA => (notMem_empty A hA).elim, fun x hx => (h1 ⟨x, hx⟩).elim⟩).elim
  exhaust D U hD hU h := by
    refine ⟨D, Subset.refl _, (leC_of_subset hD).trans nbP_leC, upair (U \ sUnion D) (U \ sUnion D),
      singleton_leC_omega _, fun A hA => ?_, fun x hx => mem_sUnion.2 ⟨_, by simp, hx⟩⟩
    rw [mem_upair, or_self] at hA
    subst hA
    have hUo : U ∈ opR V := hU.elim nbP_sub fun h => h ▸ isTop_opR.2.1
    intro O hO ⟨x, hx⟩
    by_cases hxU : ∃ y, y ∈ O ∩ U
    · obtain ⟨y, hy⟩ := hxU
      obtain ⟨Z, h1, h2, -⟩ := exists_nb_subset (isTop_opR.2.2.1 O U hO hUo) hy empty_mem_omega
      obtain ⟨Z', h3, h4⟩ := h Z h1 fun z hz => (mem_inter.1 (h2 z hz)).2
      exact ⟨Z', nbP_sub (hD Z' h3), isRealForcing_nbF.ne Z' (hD Z' h3),
        fun z hz => (mem_inter.1 (h2 z (h4 z hz))).1, fun z hz hz' =>
          (mem_sdiff.1 hz').2 (mem_sUnion.2 ⟨Z', h3, hz⟩)⟩
    · exact ⟨O, hO, ⟨x, hx⟩, Subset.refl _, fun z hz hz' =>
        hxU ⟨z, mem_inter.2 ⟨hz, (mem_sdiff.1 hz').1⟩⟩⟩

/-- Trees with complementary projections in the extensions by the poset of the basic open sets project to
sets with the property of Baire. -/
theorem hasBP_of_trees [Countable V] {T₀ Y₀ T₁ Y₁ : V} (h₀ : IsTreeOn T₀ Y₀) (h₁ : IsTreeOn T₁ Y₁)
    (h : ∀ G : Generic (nbF V), proj (G.chkEmb T₀) (G.chkEmb Y₀) =
      Rl G.Ext \ proj (G.chkEmb T₁) (G.chkEmb Y₁)) : HasBP (Rl V) (opR V) (proj T₀ Y₀) := by
  obtain ⟨M, N, hM, -, ⟨S, hS, hSn, hNS⟩, h1⟩ :=
    isRealForcing_nbF.exists_countable_decision isSmallIdeal_nbF h₀ h₁ h
  exact HasBP.of_cover (N := fun A => A) (.var 0) hS
    (isTop_opR.2.2.2 M fun U hU => nbP_sub (hM U hU)) hSn fun x hx h2 => h1 x hx fun hxN => by
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 (hNS x hxN)
      exact h2 A hA hxA

end DerivedModel
