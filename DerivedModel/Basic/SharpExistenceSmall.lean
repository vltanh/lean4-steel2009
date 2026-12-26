module

public import DerivedModel.Section8.Lemma8_3Scale
public import SetModel.Determinacy.Theta
public import SetModel.OrdinalDefinability.NoMeasure

/-!
# Small sets in `L(X)` below a cardinal above `Θ`

Let every set be in `L(X)`, for example for the pair `X = (C, ℝ)` with a set `C` of reals, let every
set be definable from one fixed set, a real and ordinals, let `κ` be a regular cardinal above `Θ`
that does not inject into the power set of a smaller ordinal, and let the Wadge order be a
prewellorder (`Sharp.IsAbv`). A set is small (`Sharp.IsSml`) if it is covered by the values of a
function on `ρ × ℝ`, for some `ρ < κ`. The small sets have the closure properties of the sets of
size less than an inaccessible cardinal, although the axiom of choice fails. Choices are made by the
sets that are definable from that set, a given real and ordinals.

* `Sharp.IsAbv.sizeLt_repl_Rl`: a function from a set of size at most `κ` to the sets of reals has
  fewer than `κ` values. For the function `α ↦ {x : α ∉ A_x}` this gives the completeness for
  families indexed by the reals in the sketch of J. R. Steel, *The derived model theorem*, p. 313,
  footnote 15.
* `Sharp.IsAbv.bounded`: a function from a small set to `κ` is bounded.
* `Sharp.IsAbv.sml_bigU`: the union of a small family of small sets is small.
* `Sharp.IsAbv.sml_Lv`: the levels `L_γ(X)` with `γ < κ` are small.
* `Sharp.IsAbv.sizeLt_repl`: a function from a set of size at most `κ` to a small set has fewer than
  `κ` values.
* `Sharp.IsAbv.not_leC_power`: `κ` does not inject into the power set of a small set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {X κ θ Y Z I S T a b : V}

/-- Every set is in `L(X)` and definable from one fixed set, a real and ordinals; the set `X`
belongs to a transitive image of the reals; the Wadge order is a prewellorder; and `κ` is an
uncountable regular cardinal above `Θ` that does not inject into the power set of a smaller ordinal.
The case of interest is the pair `X = (C, ℝ)` for a set `C` of reals (`IsAbv.of_inL`). -/
structure IsAbv (X κ : V) : Prop where
  base : ∃ T : V, IsTrans T ∧ X ∈ T ∧ IsImR T
  all : ∀ z : V, InL X z
  od : ∃ P : V, ∀ z : V, ∃ r, r ∈ Rl V ∧ IsOD (opair P r) z
  wo : IsWadgeWo V
  small : SmallCard κ
  theta : ∃ θ, IsTheta θ ∧ θ ∈ κ
  pow : ∀ γ, γ ∈ κ → ¬ κ ≼ᶜ power γ

/-- The set `Y` is covered by the values of a function on `ρ × ℝ`, for some `ρ ∈ κ`. -/
def IsSml (κ Y : V) : Prop :=
  ∃ ρ g, ρ ∈ κ ∧ ∀ y, y ∈ Y → ∃ ζ x, ζ ∈ ρ ∧ x ∈ Rl V ∧ y = app g (opair ζ x)

@[defn] protected theorem _root_.SetModel.DP.isSml {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsSml (f c) (g c) := by unfold IsSml; prove_def

/-- A cover by a definable operation on `I × ℝ`, for a set `I` of size less than `κ`. -/
theorem IsSml.of_index (hI : SizeLt I κ) {F : V → V}
    (h : ∀ y, y ∈ Y → ∃ i x, i ∈ I ∧ x ∈ Rl V ∧ y = F (opair i x))
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsSml κ Y := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨α, hα, j, hj, hinj⟩ := hI
  have h1 : ∀ i, i ∈ I → sUnion (sep I fun i' => app j i' = app j i) = i := fun i hi => SetModel.ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨i', hi', hz⟩
      obtain ⟨h2, h3⟩ := (mem_sep).1 hi'
      exact hinj i' i h2 hi h3 ▸ hz
    · exact fun hz => ⟨i, (mem_sep).2 ⟨hi, rfl⟩, hz⟩
  refine ⟨α, lam (prod α (Rl V)) fun p =>
    F (opair (sUnion (sep I fun i' => app j i' = pfst p)) (psnd p)), hα, fun y hy => ?_⟩
  obtain ⟨i, x, hi, hx, rfl⟩ := h y hy
  exact ⟨app j i, x, hj.app_mem hi, hx, by
    rw [app_lam (opair_mem_prod.2 ⟨hj.app_mem hi, hx⟩), pfst_opair, psnd_opair, h1 i hi]⟩

theorem IsSml.cover (hY : IsSml κ Y) {F : V → V} (h : ∀ z, z ∈ Z → ∃ y, y ∈ Y ∧ z = F y)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsSml κ Z := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨ρ, g, hρ, hg⟩ := hY
  refine .of_index (F := fun p => F (app g p)) ⟨ρ, hρ, .refl _⟩ fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := h z hz
  obtain ⟨ζ, x, hζ, hx, rfl⟩ := hg y hy
  exact ⟨ζ, x, hζ, hx, rfl⟩

theorem IsSml.subset (hY : IsSml κ Y) (h : Z ⊆ Y) : IsSml κ Z :=
  hY.cover (F := fun z => z) (fun z hz => ⟨z, h z hz, rfl⟩) (.var 0)

theorem IsSml.of_sizeLt (hY : SizeLt Y κ) : IsSml κ Y :=
  .of_index (F := pfst) hY fun y hy => ⟨y, cstR ∅, hy, cstR_mem empty_mem_omega, (pfst_opair _ _).symm⟩

theorem IsAbv.of_inL {C : V} (hC : C ⊆ Rl V) (hX : ∀ z : V, InL (opair C (Rl V)) z) (hw : IsWadgeWo V)
    (hκ : SmallCard κ) (hθ : ∃ θ, IsTheta θ ∧ θ ∈ κ) (hp : ∀ γ, γ ∈ κ → ¬ κ ≼ᶜ power γ) :
    IsAbv (opair C (Rl V)) κ :=
  ⟨exists_trans_isImR hC, hX, ⟨C, fun z => isODR_of_inL hC (hX z)⟩, hw, hκ, hθ, hp⟩

namespace IsAbv

variable (h : IsAbv X κ)
include h

theorem isOrd : IsOrd κ := h.small.isOrd

theorem empty_mem : (∅ : V) ∈ κ := h.isOrd.trans empty_mem_omega h.small.2.1

theorem sml_of_isImR (hY : IsImR Y) : IsSml κ Y := by
  obtain ⟨g, -, hg⟩ := hY
  refine .of_index (F := fun p => app g (psnd p)) (h.small.singleton ∅) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hg y hy
  exact ⟨∅, x, by simp, hx, by rw [psnd_opair]⟩

/-- A subset of `κ` that is an image of the reals is bounded. -/
theorem bounded_of_isImR (hS : S ⊆ κ) (hSR : IsImR S) : ∃ ζ, ζ ∈ κ ∧ ∀ s, s ∈ S → s ∈ ζ := by
  obtain ⟨θ, hθ, hθκ⟩ := h.theta
  have hSO : ∀ s, s ∈ S → IsOrd s := fun s hs => h.isOrd.mem (hS s hs)
  have ho : col S S ∈ θ :=
    hθ.mem_of_isImR (isOrd_otp hSO) (hSR.image (F := col S) (fun s hs => col_mem_col hs hs) fun t ht => by
      obtain ⟨s, hs, -, rfl⟩ := mem_col.1 ht
      exact ⟨s, hs, rfl⟩)
  refine h.small.bounded (F := fun s => s) ⟨_, h.isOrd.trans ho hθκ, leC_of (F := col S)
    (fun s hs => col_mem_col hs hs) fun s t hs ht h1 => ?_⟩ (.var 0) hS
  rcases (hSO s hs).trichotomy (hSO t ht) with h2 | h2 | h2
  · exact (mem_irrefl _ (h1 ▸ col_mem_col h2 hs)).elim
  · exact h2
  · exact (mem_irrefl _ (h1 ▸ col_mem_col h2 ht)).elim

/-- **A function from a small set to `κ` is bounded.** -/
theorem bounded (hY : IsSml κ Y) {F : V → V} (hFκ : ∀ y, y ∈ Y → F y ∈ κ)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : ∃ β, β ∈ κ ∧ ∀ y, y ∈ Y → F y ∈ β := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨ρ, g, hρ, hg⟩ := hY
  let Q : V → V → Prop := fun ζ β => β ∈ κ ∧ ∀ x, x ∈ Rl V → app g (opair ζ x) ∈ Y → F (app g (opair ζ x)) ∈ β
  have h1 : ∀ ζ, ∃ β, Q ζ β := fun ζ => by
    let S : V := sep κ fun s => ∃ x, x ∈ Rl V ∧ app g (opair ζ x) ∈ Y ∧ s = F (app g (opair ζ x))
    have hS : ∀ s, s ∈ S ↔ s ∈ κ ∧ ∃ x, x ∈ Rl V ∧ app g (opair ζ x) ∈ Y ∧ s = F (app g (opair ζ x)) :=
      fun s => mem_sep
    by_cases h0 : ∃ s, s ∈ S
    · obtain ⟨β, hβ, h2⟩ := h.bounded_of_isImR (fun s hs => ((hS s).1 hs).1)
        (isImR_Rl.of_cover h0 (F := fun x => F (app g (opair ζ x))) fun s hs => by
          obtain ⟨-, x, hx, -, rfl⟩ := (hS s).1 hs
          exact ⟨x, hx, rfl⟩)
      exact ⟨β, hβ, fun x hx hy => h2 _ ((hS _).2 ⟨hFκ _ hy, x, hx, hy, rfl⟩)⟩
    · exact ⟨∅, h.empty_mem, fun x hx hy => (h0 ⟨_, (hS _).2 ⟨hFκ _ hy, x, hx, hy, rfl⟩⟩).elim⟩
  have h2 : ∀ ζ, Q ζ (lst (Q ζ)) := fun ζ =>
    let ⟨β, hβ⟩ := h1 ζ; (lst_spec (P := Q ζ) (h.isOrd.mem hβ.1) hβ).2.1
  obtain ⟨β, hβ, h3⟩ := h.small.bounded ⟨ρ, hρ, .refl _⟩ (F := fun ζ => lst (Q ζ)) (by prove_def)
    fun ζ _ => (h2 ζ).1
  refine ⟨β, hβ, fun y hy => ?_⟩
  obtain ⟨ζ, x, hζ, hx, rfl⟩ := hg y hy
  exact (h.isOrd.mem hβ).trans ((h2 ζ).2 x hx hy) (h3 ζ hζ)

/-- **Functions to the sets of reals.** A function from a set of size at most `κ` to the sets of
reals has fewer than `κ` values. The values of one Wadge rank form an image of the reals, and there
are fewer than `κ` ranks. -/
theorem sizeLt_repl_Rl (hI : I ≼ᶜ κ) {T : V → V} (hT : ∀ u, u ∈ I → T u ⊆ Rl V)
    (hTd : DT fun c : Fin 1 → V => T (c 0) := by prove_def) : SizeLt (repl I T) κ := by
  obtain ⟨θ, hθ, hθκ⟩ := h.theta
  have hm : ∀ A, A ∈ repl I T ↔ ∃ u, u ∈ I ∧ A = T u := fun A => mem_repl
  have hP : ∀ A, A ∈ repl I T → A ⊆ Rl V := fun A hA => by
    obtain ⟨u, hu, rfl⟩ := (hm A).1 hA; exact hT u hu
  set P := repl I T with hPd
  obtain ⟨j, hj, hinj⟩ := (repl_leC_of_leC_ord h.isOrd hI hTd).trans hI
  let Q : V → V → Prop := fun a β => β ∈ κ ∧ ∀ A, A ∈ P → wr A = a → app j A ∈ β
  have h1 : ∀ a, ∃ β, Q a β := fun a => by
    by_cases h0 : ∃ A, A ∈ P ∧ wr A = a
    · obtain ⟨A₀, hA₀, rfl⟩ := h0
      have hS : ∀ s, s ∈ repl (sep P fun A => wr A = wr A₀) (app j) ↔ ∃ A, (A ∈ P ∧ wr A = wr A₀) ∧ s = app j A :=
        fun s => by rw [mem_repl]; exact exists_congr fun A => and_congr_left fun _ => mem_sep
      obtain ⟨β, hβ, h2⟩ := h.bounded_of_isImR (S := repl (sep P fun A => wr A = wr A₀) (app j)) (fun s hs => by
        obtain ⟨A, ⟨hA, -⟩, rfl⟩ := (hS s).1 hs; exact hj.app_mem hA)
        ((h.wo.isImR_wadge_below (hP _ hA₀)).of_cover ⟨_, (hS _).2 ⟨A₀, ⟨hA₀, rfl⟩, rfl⟩⟩ (F := app j)
          fun s hs => by
            obtain ⟨A, ⟨hA, h2⟩, rfl⟩ := (hS s).1 hs
            exact ⟨A, (mem_sep).2 ⟨mem_power.2 (hP _ hA), h2 ▸ Subset.refl _⟩, rfl⟩)
      exact ⟨β, hβ, fun A hA h3 => h2 _ ((hS _).2 ⟨A, ⟨hA, h3⟩, rfl⟩)⟩
    · exact ⟨∅, h.empty_mem, fun A hA h3 => (h0 ⟨A, hA, h3⟩).elim⟩
  have h2 : ∀ a, Q a (lst (Q a)) := fun a =>
    let ⟨β, hβ⟩ := h1 a; (lst_spec (P := Q a) (h.isOrd.mem hβ.1) hβ).2.1
  obtain ⟨β, hβ, h3⟩ := h.small.bounded ⟨θ, hθκ, .refl _⟩ (F := fun a => lst (Q a)) (by prove_def)
    fun a _ => (h2 a).1
  exact ⟨β, hβ, leC_of (F := app j) (fun A hA => (h.isOrd.mem hβ).trans ((h2 _).2 A hA rfl)
    (h3 _ (h.wo.wr_mem_theta hθ (hP A hA)))) fun A B hA hB => hinj A B hA hB⟩

/-! ### Closure properties of the small sets -/

theorem sml_prod (hY : IsSml κ Y) (hZ : IsSml κ Z) : IsSml κ (prod Y Z) := by
  obtain ⟨ρ, g, hρ, hg⟩ := hY
  obtain ⟨σ, k, hσ, hk⟩ := hZ
  refine .of_index (I := prod ρ σ) (h.small.prod ⟨ρ, hρ, .refl _⟩ ⟨σ, hσ, .refl _⟩)
    (F := fun p => opair (app g (opair (pfst (pfst p)) (evn (psnd p))))
      (app k (opair (psnd (pfst p)) (odd (psnd p))))) fun p hp => ?_
  obtain ⟨y, z, hy, hz, rfl⟩ := mem_prod.1 hp
  obtain ⟨ζ, x, hζ, hx, rfl⟩ := hg y hy
  obtain ⟨ξ, w, hξ, hw, rfl⟩ := hk z hz
  exact ⟨opair ζ ξ, jn x w, opair_mem_prod.2 ⟨hζ, hξ⟩, jn_mem hx hw, by
    simp only [pfst_opair, psnd_opair, evn_jn hx hw, odd_jn hx hw]⟩

theorem sml_union (hY : IsSml κ Y) (hZ : IsSml κ Z) : IsSml κ (Y ∪ Z) := by
  classical
  by_cases hY0 : ∃ y, y ∈ Y
  swap
  · exact hZ.subset fun z hz => (mem_union.1 hz).resolve_left fun h1 => hY0 ⟨z, h1⟩
  by_cases hZ0 : ∃ z, z ∈ Z
  swap
  · exact hY.subset fun z hz => (mem_union.1 hz).resolve_right fun h1 => hZ0 ⟨z, h1⟩
  obtain ⟨y₀, hy₀⟩ := hY0
  obtain ⟨z₀, hz₀⟩ := hZ0
  refine (h.sml_prod (h.sml_prod hY hZ) (h.sml_of_isImR isImR_omega)).cover (Z := Y ∪ Z)
    (F := fun p => if psnd p = ∅ then pfst (pfst p) else psnd (pfst p)) (fun z hz => ?_)
      (.ite (by prove_def) (by prove_def) (by prove_def))
  rcases mem_union.1 hz with hz | hz
  · exact ⟨opair (opair z z₀) ∅, opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hz, hz₀⟩, empty_mem_omega⟩, by
      rw [psnd_opair, ite_eq_left rfl, pfst_opair, pfst_opair]⟩
  · refine ⟨opair (opair y₀ z) (succ ∅), opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hy₀, hz⟩,
      succ_mem_omega empty_mem_omega⟩, ?_⟩
    rw [psnd_opair, ite_eq_right (succ_ne_empty _), pfst_opair, psnd_opair]

/-- The finite sequences of the elements of a small set form a small set. -/
theorem sml_FinSeq (hY : IsSml κ Y) : IsSml κ (FinSeq Y) := by
  obtain ⟨ρ, g, hρ, hg⟩ := hY
  have hρω : SizeLt (FinSeq ρ) κ := by
    have h1 := h.isOrd.union_mem hρ h.small.2.1
    exact SmallCard.subset (FinSeq_mono fun z hz => mem_union.2 (.inl hz))
      ⟨_, h1, FinSeq_leC_ord (h.isOrd.mem h1) fun z hz => mem_union.2 (.inr hz)⟩
  refine .of_index (I := FinSeq ρ) hρω (F := fun p => lam (dom (pfst p)) fun i =>
    app g (opair (app (pfst p) i) (row i (psnd p)))) fun s hs => ?_
  obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
  have hρO := h.isOrd.mem hρ
  let Q : V → V → Prop := fun i ζ => ζ ∈ ρ ∧ ∃ x, x ∈ Rl V ∧ app s i = app g (opair ζ x)
  have h1 : ∀ i, i ∈ n → Q i (lst (Q i)) := fun i hi => by
    obtain ⟨ζ, x, hζ, hx, h2⟩ := hg _ (hs.app_mem hi)
    exact (lst_spec (P := Q i) (hρO.mem hζ) ⟨hζ, x, hx, h2⟩).2.1
  obtain ⟨r, hr, h2⟩ := exists_row_fin (R := fun i x => app s i = app g (opair (lst (Q i)) x)) hn
    fun i hi => (h1 i hi).2
  have hd : DT fun c : Fin 1 → V => lst (Q (c 0)) := by prove_def
  refine ⟨lam n fun i => lst (Q i), r, mem_FinSeq.2 ⟨n, hn, (isFn_lam _ hd).isFunc fun i hi => by
    rw [app_lam hi hd]; exact (h1 i hi).1⟩, hr, ?_⟩
  rw [pfst_opair, psnd_opair, (isFn_lam _ hd).dom_eq]
  exact hs.isFn.ext (isFn_lam _) fun i hi => by rw [app_lam hi, app_lam hi hd]; exact h2 i hi

/-- **The union of a small family of small sets is small.** For each member the covers are chosen by
the sets that are definable from the fixed set, a real and ordinals. -/
theorem sml_bigU (hY : IsSml κ Y) {F : V → V} (hFs : ∀ y, y ∈ Y → IsSml κ (F y))
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsSml κ (bigU Y F) := by
  classical
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨P, hP⟩ := h.od
  obtain ⟨ρ, g, hρ, hg⟩ := hY
  let Q : V → V → Prop := fun y p => pfst p ∈ κ ∧ ∀ z, z ∈ F y →
    ∃ ζ x, ζ ∈ pfst p ∧ x ∈ Rl V ∧ z = app (psnd p) (opair ζ x)
  have hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  let K : V → V → V := fun y r => pick (opair P r) (Q y)
  have hK : DT fun c : Fin 2 → V => K (c 0) (c 1) := by prove_def
  have hK' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => K (f c) (g c) :=
    fun hf hg => hK.subst (t := ![_, _]) fun j => by fin_cases j; exacts [hf, hg]
  have h1 : ∀ y, y ∈ Y → ∃ r, r ∈ Rl V ∧ Q y (K y r) := fun y hy => by
    obtain ⟨σ, k, hσ, hk⟩ := hFs y hy
    obtain ⟨r, hr, h2⟩ := hP (opair σ k)
    exact ⟨r, hr, (pick_spec (P := opair P r) (𝒜 := Q y) ⟨_, h2, by rwa [pfst_opair], by
      rw [pfst_opair, psnd_opair]; exact hk⟩).1⟩
  obtain ⟨β, hβ, h2⟩ := h.bounded (h.sml_prod ⟨ρ, g, hρ, hg⟩ (h.sml_of_isImR isImR_Rl))
    (F := fun p => if Q (pfst p) (K (pfst p) (psnd p)) then pfst (K (pfst p) (psnd p)) else ∅) (fun p _ => by
      split_ifs with h3
      · exact h3.1
      · exact h.empty_mem) (.ite (by prove_def) (by prove_def) (by prove_def))
  refine .of_index (I := prod ρ β) (h.small.prod ⟨ρ, hρ, .refl _⟩ ⟨β, hβ, .refl _⟩)
    (F := fun p => app (psnd (K (app g (opair (pfst (pfst p)) (evn (psnd p)))) (evn (odd (psnd p)))))
      (opair (psnd (pfst p)) (odd (odd (psnd p))))) fun z hz => ?_
  obtain ⟨y, hy, hz⟩ := (mem_bigU).1 hz
  obtain ⟨r, hr, h3⟩ := h1 y hy
  obtain ⟨ξ, w, hξ, hw, rfl⟩ := h3.2 z hz
  have h4 := h2 (opair y r) (opair_mem_prod.2 ⟨hy, hr⟩)
  simp only [pfst_opair, psnd_opair, ite_eq_left h3] at h4
  obtain ⟨ζ, x, hζ, hx, rfl⟩ := hg y hy
  refine ⟨opair ζ ξ, jn x (jn r w), opair_mem_prod.2 ⟨hζ, (h.isOrd.mem hβ).trans hξ h4⟩,
    jn_mem hx (jn_mem hr hw), ?_⟩
  simp only [pfst_opair, psnd_opair, evn_jn hx (jn_mem hr hw), odd_jn hx (jn_mem hr hw), evn_jn hr hw,
    odd_jn hr hw]

/-- The set of the definable subsets of a small set is small. -/
theorem sml_PDef (hY : IsSml κ Y) : IsSml κ (PDef Y) := by
  refine (h.sml_prod (h.sml_of_isImR isImR_Vs_omega) (h.sml_FinSeq hY)).cover
    (F := fun p => sep Y fun x => snoc (psnd p) x ∈ Sat Y (pfst p)) fun D hD => ?_
  obtain ⟨hD, c, hc, s, hs, h1⟩ := mem_PDef.1 hD
  refine ⟨opair c s, opair_mem_prod.2 ⟨hc, hs⟩, SetModel.ext fun z => ?_⟩
  rw [mem_sep, pfst_opair, psnd_opair]
  exact ⟨fun hz => ⟨hD z hz, (h1 z (hD z hz)).1 hz⟩, fun hz => (h1 z hz.1).2 hz.2⟩

/-- **The levels `L_γ(X)` with `γ < κ` are small.** -/
theorem sml_Lv {γ : V} (hγ : γ ∈ κ) : IsSml κ (Lv X γ) := by
  refine mem_induction (P := fun γ => γ ∈ κ → IsSml κ (Lv X γ)) (by prove_def)
    (fun γ ih hγ => ?_) γ hγ
  obtain ⟨T, hT, hX, hTR⟩ := h.base
  rw [Lv_eq]
  refine h.sml_union ((h.sml_of_isImR hTR).subset (tc_subset hT fun z hz => ?_))
    (h.sml_bigU (.of_sizeLt ⟨γ, hγ, .refl _⟩) fun δ hδ => h.sml_PDef (ih δ hδ (h.isOrd.trans hδ hγ)))
  rw [mem_upair, or_self] at hz
  exact hz ▸ hX

/-! ### Counting -/

/-- **Functions into small sets.** A function from a set of size at most `κ` to a small set has
fewer than `κ` values. -/
theorem sizeLt_repl (hI : I ≼ᶜ κ) (hY : IsSml κ Y) {F : V → V} (hFY : ∀ u, u ∈ I → F u ∈ Y)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : SizeLt (repl I F) κ := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨ρ, g, hρ, hg⟩ := hY
  have hρO := h.isOrd.mem hρ
  let Q : V → V → Prop := fun u ζ => ζ ∈ ρ ∧ ∃ x, x ∈ Rl V ∧ F u = app g (opair ζ x)
  have h1 : ∀ u, u ∈ I → Q u (lst (Q u)) := fun u hu => by
    obtain ⟨ζ, x, hζ, hx, h2⟩ := hg _ (hFY u hu)
    exact (lst_spec (P := Q u) (hρO.mem hζ) ⟨hζ, x, hx, h2⟩).2.1
  let T : V → V := fun u => sep (Rl V) fun x => F u = app g (opair (lst (Q u)) x)
  have hTm : ∀ u x, x ∈ T u ↔ x ∈ Rl V ∧ F u = app g (opair (lst (Q u)) x) := fun u x => mem_sep
  have hTd : DT fun c : Fin 1 → V => T (c 0) := by prove_def
  have h2 := h.sizeLt_repl_Rl hI (fun u _ x hx => ((hTm u x).1 hx).1) hTd
  have h3 := h.small.prod ⟨ρ, hρ, .refl _⟩ h2
  refine SmallCard.subset (fun z hz => ?_) (h3.repl h.isOrd
    (F := fun p => sUnion (repl (psnd p) fun x => app g (opair (pfst p) x))))
  obtain ⟨u, hu, rfl⟩ := (mem_repl).1 hz
  obtain ⟨h4, x, hx, h5⟩ := h1 u hu
  refine (mem_repl).2 ⟨opair (lst (Q u)) (T u), opair_mem_prod.2 ⟨h4, (mem_repl hTd).2 ⟨u, hu, rfl⟩⟩, ?_⟩
  rw [pfst_opair, psnd_opair]
  refine SetModel.ext fun z => ?_
  rw [mem_sUnion]
  constructor
  · exact fun hz => ⟨F u, (mem_repl).2 ⟨x, (hTm u x).2 ⟨hx, h5⟩, h5⟩, hz⟩
  · rintro ⟨w, hw, hz⟩
    obtain ⟨x', hx', rfl⟩ := (mem_repl).1 hw
    rwa [((hTm u x').1 hx').2]

/-- **The cardinal `κ` does not inject into the power set of a small set.** -/
theorem not_leC_power (hY : IsSml κ Y) : ¬ κ ≼ᶜ power Y := by
  rintro ⟨e, he, hinj⟩
  obtain ⟨ρ, g, hρ, hg⟩ := hY
  let T : V → V → V := fun ζ ξ => sep (Rl V) fun x => app g (opair ζ x) ∈ app e ξ
  have hTm : ∀ ζ ξ x, x ∈ T ζ ξ ↔ x ∈ Rl V ∧ app g (opair ζ x) ∈ app e ξ := fun ζ ξ x => mem_sep
  -- the least index with the same section
  let r : V → V → V := fun ζ ξ => lst fun η => T ζ η = T ζ ξ
  have hr : ∀ ζ ξ, ξ ∈ κ → IsOrd (r ζ ξ) ∧ T ζ (r ζ ξ) = T ζ ξ ∧ r ζ ξ ∈ κ := fun ζ ξ hξ => by
    have hξO := h.isOrd.mem hξ
    obtain ⟨h1, h2, -⟩ := lst_spec (P := fun η => T ζ η = T ζ ξ) hξO rfl
    exact ⟨h1, h2, h1.mem_of_subset_of_mem h.isOrd (lst_subset (P := fun η => T ζ η = T ζ ξ) hξO rfl) hξ⟩
  have h1 : ∀ ζ, ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ κ → r ζ ξ ∈ β := fun ζ => by
    have h2 := h.sizeLt_repl_Rl (.refl κ) (T := T ζ) (fun ξ _ x hx => ((hTm ζ ξ x).1 hx).1) (by prove_def)
    obtain ⟨β, hβ, h3⟩ := h.small.bounded h2 (F := fun A => lst fun η => T ζ η = A) (by prove_def)
      fun A hA => by
        obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by prove_def)).1 hA
        exact (hr ζ ξ hξ).2.2
    exact ⟨β, hβ, fun ξ hξ => h3 _ (mem_repl_of_mem hξ (by prove_def))⟩
  let Q : V → V → Prop := fun ζ β => β ∈ κ ∧ ∀ ξ, ξ ∈ κ → r ζ ξ ∈ β
  have h2 : ∀ ζ, Q ζ (lst (Q ζ)) := fun ζ =>
    let ⟨β, hβ⟩ := h1 ζ; (lst_spec (P := Q ζ) (h.isOrd.mem hβ.1) hβ).2.1
  obtain ⟨β, hβ, h3⟩ := h.small.bounded ⟨ρ, hρ, .refl _⟩ (F := fun ζ => lst (Q ζ)) (by prove_def)
    fun ζ _ => (h2 ζ).1
  obtain ⟨γ, hγ, h4⟩ := h.small.prod ⟨ρ, hρ, .refl _⟩ ⟨β, hβ, .refl _⟩
  refine h.pow γ hγ (LeC.trans ?_ (power_leC h4))
  have hSm : ∀ ξ p, p ∈ sep (prod ρ β) (fun p => psnd p = r (pfst p) ξ) ↔ p ∈ prod ρ β ∧ psnd p = r (pfst p) ξ :=
    fun ξ p => mem_sep
  refine leC_of (F := fun ξ => sep (prod ρ β) fun p => psnd p = r (pfst p) ξ)
    (fun ξ _ => mem_power.2 fun p hp => ((hSm ξ p).1 hp).1) fun ξ η hξ hη h5 => hinj ξ η hξ hη ?_
  have key : ∀ {ξ η}, ξ ∈ κ → η ∈ κ → sep (prod ρ β) (fun p => psnd p = r (pfst p) ξ) =
      sep (prod ρ β) (fun p => psnd p = r (pfst p) η) → app e ξ ⊆ app e η := fun {ξ η} hξ hη h5 y hy => by
    obtain ⟨ζ, x, hζ, hx, rfl⟩ := hg y (mem_power.1 (he.app_mem hξ) y hy)
    have h6 : opair ζ (r ζ ξ) ∈ sep (prod ρ β) fun p => psnd p = r (pfst p) ξ := (hSm ξ _).2
      ⟨opair_mem_prod.2 ⟨hζ, (h.isOrd.mem hβ).trans ((h2 ζ).2 ξ hξ) (h3 ζ hζ)⟩, by rw [psnd_opair, pfst_opair]⟩
    rw [h5] at h6
    have h7 := ((hSm η _).1 h6).2
    rw [psnd_opair, pfst_opair] at h7
    have h8 : T ζ ξ = T ζ η := by rw [← (hr ζ ξ hξ).2.1, h7, (hr ζ η hη).2.1]
    have h9 := (hTm ζ ξ x).2 ⟨hx, hy⟩
    rw [h8] at h9
    exact ((hTm ζ η x).1 h9).2
  exact Subset.antisymm (key hξ hη h5) (key hη hξ h5.symm)

end IsAbv

end Sharp

end DerivedModel
