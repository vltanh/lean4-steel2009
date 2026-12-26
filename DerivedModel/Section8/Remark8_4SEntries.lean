module

public import DerivedModel.Section9.Theorem9_1Measure
public import DerivedModel.Section8.Remark8_4SDegrees

/-!
# The ultrafilters for the entries of the generic sequence

An entry is a pair `(u, D)` of a countable set `u` of ordinals below `Θ` and an `ω`-sequence `D` of
sets of reals. For a function `E` that gives an ordinal `E(s) < Θ` for each finite sequence `s` of
entries, and for a finite sequence `s`, a set `A` of entries is large if for almost all countable
`u ⊆ E(s)`, for almost all sequences `D` of degrees relative to `Y = ⟨E, ⟨s, u⟩⟩`, the pair `(u, D)`
is in `A`. The first quantifier is by the measure `Lg`, the second one by the ultrafilter `trf`.

* `entS θ`: the set of the entries.
* `entY E s u`: the set `⟨E, ⟨s, u⟩⟩`.
* `entU θ E`: the function that gives the ultrafilter for each finite sequence of entries.
* `IsStemFn θ E`: the ordinals `E(s)` admit the measure `Lg`, and for each `β < Θ`, for all
  sufficiently long `s`, almost all entries `e` satisfy `β < E(s ⌢ e)`.
* `isNodeUlt_entU`, `isOD_entU`: the sets `entU θ E s` are ultrafilters, and the function is ordinal
  definable from `E`.
* `stE θ b`: the least ordinal below `Θ` that admits the measure `Lg` and is above the elements of
  the bounded set `b`.
* `exists_isStemFn`: there is such a function `E`, if a function from the reals to `Θ` is unbounded.

For `cof(Θ) = ω` the ordinal `E(s)` is above the first terms of a sequence that is cofinal in `Θ`,
so it depends on the length of `s` only. Otherwise `E(s)` is above the values of the given function
`f` at the odd parts of the elements of the first degree `D(0)` of the last entry of `s`. These are
countably many reals, so the values are bounded in `Θ`. For `β < Θ` let `f(r)` be at least `β`. For
all `z` in the cone of `r` the real `r` is the odd part of an element of the degree of `z`. So
`f(r) < E(s ⌢ e)` for almost all entries `e`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, the sets `T` of finite sequences in the two cases, and
  Lemma 19.

The entries take the place of the countable sets of sets of ordinals of Steel and Trang, and the function
`E` gives the ordinal for the next entry for both cofinalities of `Θ` (see `Remark8_4SModel.lean`). The
function for uncountable cofinality is not taken from a source.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {θ E s v A e f : V}

/-- The set of the entries. -/
noncomputable def entS (θ : V) : V := prod (power θ) (funcs omega (power (Rl V)))

@[defn] protected theorem DT.entS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => entS (f c) := by
  unfold DerivedModel.entS; prove_def

@[defnu] protected theorem UT.entS {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => entS (f A c) := by unfold DerivedModel.entS; prove_up

/-- The set from which the degrees of the entry after `s` are defined. -/
noncomputable def entY (E s v : V) : V := opair E (opair s v)

@[defn] protected theorem DT.entY {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => entY (f c) (g c) (h c) := by unfold DerivedModel.entY; prove_def

@[defnu] protected theorem UT.entY {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UT fun A c => entY (f A c) (g A c) (h A c) := by unfold DerivedModel.entY; prove_up

/-- The ultrafilters for the entries. -/
noncomputable def entU (θ E : V) : V := lam (FinSeq (entS θ)) fun s => sep (power (entS θ)) fun A =>
  Lg (app E s) fun v => sep (funcs omega (𝔻 (entY E s v))) (fun D => opair v D ∈ A) ∈
    trf (𝔻 (entY E s v)) (cnU (entY E s v))

@[defn] protected theorem DT.entU {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => entU (f c) (g c) := by unfold DerivedModel.entU; prove_def

theorem mem_app_entU (hs : s ∈ FinSeq (entS θ)) : A ∈ app (entU θ E) s ↔ A ⊆ entS θ ∧
    Lg (app E s) fun v => sep (funcs omega (𝔻 (entY E s v))) (fun D => opair v D ∈ A) ∈
      trf (𝔻 (entY E s v)) (cnU (entY E s v)) := by
  rw [entU, app_lam hs, mem_sep, mem_power]

/-- The ordinals `E(s)` for the finite sequences of entries. -/
structure IsStemFn (θ E : V) : Prop where
  func : IsFunc E (FinSeq (entS θ)) θ
  ne : ∀ s, s ∈ FinSeq (entS θ) → ∃ a, a ∈ app E s
  lms : ∀ s, s ∈ FinSeq (entS θ) → ∃ b, IsLms (app E s) b
  unbdd : ∀ β, β ∈ θ → ∃ m, m ∈ (omega : V) ∧ ∀ s, s ∈ FinSeq (entS θ) → m ⊆ dom s → ∀ v, v ⊆ θ → ∀ Y,
    sep (funcs omega (𝔻 Y)) (fun D => β ∈ app E (snoc s (opair v D))) ∈ trf (𝔻 Y) (cnU Y)

/-! ### The ultrafilters -/

theorem 𝔻_subset_power (Y : V) : 𝔻 Y ⊆ power (Rl V) := fun d hd => by
  obtain ⟨x, -, rfl⟩ := mem_𝔻.1 hd
  exact mem_power.2 fun z hz => (mem_dgr.1 hz).1

theorem opair_mem_entS {Y D : V} (hv : v ⊆ θ) (hD : D ∈ funcs omega (𝔻 Y)) : opair v D ∈ entS θ :=
  opair_mem_prod.2 ⟨mem_power.2 hv, mem_funcs.2 ((mem_funcs.1 hD).isFn.isFunc fun _ hk =>
    𝔻_subset_power Y _ ((mem_funcs.1 hD).app_mem hk))⟩

/-- The sets `entU θ E s` are ultrafilters on the set of the entries. -/
theorem isNodeUlt_entU (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E)
    (hθ : IsTheta θ) (hE : IsStemFn θ E) : IsNodeUlt (entS θ) (entU θ E) := by
  intro s hs
  have hEs := hE.func.app_mem hs
  have hl : LgHyp (app E s) := ⟨h, hdc, fun A hA => ⟨hS A hA, hS _ fun z hz => (mem_sdiff.1 hz).1⟩,
    ⟨θ, hθ, hEs⟩, hE.ne s hs, hE.lms s hs⟩
  have hT := fun v => isUltOn_trf h hdc hR (entY E s v)
  have hsub : ∀ A v : V, sep (funcs omega (𝔻 (entY E s v))) (fun D => opair v D ∈ A) ⊆
      funcs omega (𝔻 (entY E s v)) := fun A v D hD => ((mem_sep).1 hD).1
  have hv : ∀ v, v ∈ Pc (app E s) → v ⊆ θ := fun v hv z hz =>
    hθ.isOrd.trans ((mem_Pc.1 hv).1 z hz) hEs
  refine ⟨fun Z hZ => ((mem_app_entU hs).1 hZ).1, fun Z Z' hZ hZZ' hZ' => ?_, fun Z Z' hZ hZ' => ?_,
    fun Z hZ => ?_, fun h1 => ?_⟩
  · exact (mem_app_entU hs).2 ⟨hZ', ((mem_app_entU hs).1 hZ).2.mono fun v _ h1 =>
      (hT v).up _ _ h1 (fun D hD => (mem_sep).2 ⟨((mem_sep).1 hD).1, hZZ' _ ((mem_sep).1 hD).2⟩) (hsub _ _)⟩
  · obtain ⟨h0, h1⟩ := (mem_app_entU hs).1 hZ
    obtain ⟨-, h2⟩ := (mem_app_entU hs).1 hZ'
    refine (mem_app_entU hs).2 ⟨fun z hz => h0 z (mem_inter.1 hz).1, (h1.and hl h2).mono fun v _ h3 =>
      (hT v).up _ _ ((hT v).inter _ _ h3.1 h3.2) (fun D hD => ?_) (hsub _ _)⟩
    obtain ⟨h4, h5⟩ := mem_inter.1 hD
    exact (mem_sep).2 ⟨((mem_sep).1 h4).1, mem_inter.2 ⟨((mem_sep).1 h4).2, ((mem_sep).1 h5).2⟩⟩
  · refine (Lg.dich hl (P := fun v => sep (funcs omega (𝔻 (entY E s v))) (fun D => opair v D ∈ Z) ∈
      trf (𝔻 (entY E s v)) (cnU (entY E s v)))).imp (fun h1 => (mem_app_entU hs).2 ⟨hZ, h1⟩) fun h1 =>
        (mem_app_entU hs).2 ⟨fun z hz => (mem_sdiff.1 hz).1, h1.mono fun v hv' h2 => ?_⟩
    refine (hT v).up _ _ (((hT v).dich _ (hsub Z v)).resolve_left h2) (fun D hD => ?_) (hsub _ _)
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hD
    exact (mem_sep).2 ⟨h3, mem_sdiff.2 ⟨opair_mem_entS (hv v hv') h3, fun h5 => h4 ((mem_sep).2 ⟨h3, h5⟩)⟩⟩
  · obtain ⟨v, -, h2⟩ := ((mem_app_entU hs).1 h1).2.exists hl
    refine (hT v).ne ?_
    rwa [eq_empty_iff.2 fun D hD => notMem_empty _ ((mem_sep).1 hD).2] at h2

/-! ### Definability -/

section Uniform

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.trf (hf : UT f) (hg : UT g) : UT fun A c => trf (f A c) (g A c) := by
  unfold DerivedModel.trf; prove_up

@[defnu] protected theorem UT.cnU (hf : UT f) : UT fun A c => cnU (f A c) := by
  unfold DerivedModel.cnU; prove_up

@[defnu] protected theorem UT.entU (hf : UT f) (hg : UT g) : UT fun A c => entU (f A c) (g A c) := by
  unfold DerivedModel.entU; prove_up

end Uniform

/-- The function that gives the ultrafilters is ordinal definable from `E`. -/
theorem isOD_entU (hθ : IsTheta θ) : IsOD E (entU θ E) :=
  IsOD.op₂ (F := fun _ a b => entU a b) (by prove_up) (.ord hθ.isOrd) (.self E)

/-! ### The existence of the function `E` -/

/-- The sequences of degrees whose first term is in a set of the cone measure form a large set. -/
theorem mem_trf_of_first {Y U C : V} (hU : U ∈ μD Y) (hC : C ⊆ funcs omega (𝔻 Y))
    (h1 : ∀ x, x ∈ funcs omega (𝔻 Y) → app x ∅ ∈ U → x ∈ C) : C ∈ trf (𝔻 Y) (cnU Y) := by
  have h2 : ∀ s, s ∈ FinSeq (𝔻 Y) → app (lam (FinSeq (𝔻 Y)) fun _ => U) s = U := fun s hs =>
    app_lam (F := fun _ => U) hs
  refine mem_trf.2 ⟨hC, lam (FinSeq (𝔻 Y)) fun _ => U, (isFn_lam _).isFunc fun s hs => ?_, fun s hs => ?_,
    fun x hx h3 => h1 x (mem_funcs.2 hx) ?_⟩
  · rw [h2 s hs]; exact mem_power.2 (mem_μD.1 hU).1
  · rw [h2 s hs, app_cnU hs]; exact hU
  · have h4 := h3 ∅ empty_mem_omega
    rwa [h2 _ (hx.rst_mem_FinSeq empty_mem_omega)] at h4

/-- The least ordinal below `Θ` that admits the measure `Lg` and is above the elements of `b`, if
`b` is bounded in `Θ`. -/
noncomputable def stE (θ b : V) : V := lst fun l => l ∈ θ ∧ (∃ c, IsLms l c) ∧ (∃ a, a ∈ l) ∧
  ((∃ γ, γ ∈ θ ∧ b ⊆ γ) → b ⊆ l)

@[defn] protected theorem DT.stE {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => stE (f c) (g c) := by unfold DerivedModel.stE; prove_def

theorem stE_spec (h : AD V) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E) (hθ : IsTheta θ) (b : V) :
    stE θ b ∈ θ ∧ (∃ c, IsLms (stE θ b) c) ∧ (∃ a, a ∈ stE θ b) ∧
      ((∃ γ, γ ∈ θ ∧ b ⊆ γ) → b ⊆ stE θ b) := by
  -- an ordinal with these properties above a given one
  have h1 : ∀ γ, γ ∈ θ → ∃ l, l ∈ θ ∧ (∃ c, IsLms l c) ∧ (∃ a, a ∈ l) ∧ γ ⊆ l := fun γ hγ => by
    obtain ⟨l, c, hl, hγl, hc⟩ := exists_isLms h hS hθ (hθ.isLim.2.2 γ hγ)
    exact ⟨l, hl, ⟨c, hc⟩, ⟨γ, hγl _ (mem_succ.2 (.inr rfl))⟩, fun z hz => hγl _ (mem_succ.2 (.inl hz))⟩
  obtain ⟨l, hl, h2⟩ : ∃ l, l ∈ θ ∧ (∃ c, IsLms l c) ∧ (∃ a, a ∈ l) ∧
      ((∃ γ, γ ∈ θ ∧ b ⊆ γ) → b ⊆ l) := by
    by_cases h2 : ∃ γ, γ ∈ θ ∧ b ⊆ γ
    · obtain ⟨γ, hγ, h3⟩ := h2
      obtain ⟨l, hl, hc, ha, h4⟩ := h1 γ hγ
      exact ⟨l, hl, hc, ha, fun _ z hz => h4 z (h3 z hz)⟩
    · obtain ⟨l, hl, hc, ha, -⟩ := h1 omega hθ.omega_mem
      exact ⟨l, hl, hc, ha, fun h3 => (h2 h3).elim⟩
  exact (lst_spec (P := fun l => l ∈ θ ∧ (∃ c, IsLms l c) ∧ (∃ a, a ∈ l) ∧
    ((∃ γ, γ ∈ θ ∧ b ⊆ γ) → b ⊆ l)) (hθ.isOrd.mem hl) ⟨hl, h2⟩).2.1

/-- A function `E` exists if there is a definable function `B` on the finite sequences of entries
such that for each `β < Θ`, for all sufficiently long `s`, the set `B(s ⌢ e)` is bounded in `Θ` and
has an element that is not below `β`, for almost all entries `e`. -/
theorem exists_isStemFn_of (h : AD V) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E) (hθ : IsTheta θ) {B : V → V}
    (hB : ∀ β, β ∈ θ → ∃ m, m ∈ (omega : V) ∧ ∀ s, s ∈ FinSeq (entS θ) → m ⊆ dom s → ∀ v, v ⊆ θ → ∀ Y : V,
      ∃ U, U ∈ μD Y ∧ ∀ D, D ∈ funcs omega (𝔻 Y) → app D ∅ ∈ U →
        (∃ γ, γ ∈ θ ∧ B (snoc s (opair v D)) ⊆ γ) ∧ ∃ ξ, ξ ∈ B (snoc s (opair v D)) ∧ ξ ∉ β)
    (hd : DT fun c : Fin 1 → V => B (c 0) := by prove_def) : ∃ E, IsStemFn θ E := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => B (f c) := fun hf =>
    hd.subst (t := fun _ => _) fun _ => hf
  have h1 : ∀ s, s ∈ FinSeq (entS θ) → app (lam (FinSeq (entS θ)) fun s => stE θ (B s)) s = stE θ (B s) :=
    fun s hs => app_lam hs
  refine ⟨lam (FinSeq (entS θ)) fun s => stE θ (B s), (isFn_lam _).isFunc fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun β hβ => ?_⟩
  · rw [h1 s hs]; exact (stE_spec h hS hθ _).1
  · rw [h1 s hs]; exact (stE_spec h hS hθ _).2.2.1
  · rw [h1 s hs]; exact (stE_spec h hS hθ _).2.1
  · obtain ⟨m, hm, h2⟩ := hB β hβ
    refine ⟨m, hm, fun s hs hms v hv Y => ?_⟩
    obtain ⟨U, hU, h3⟩ := h2 s hs hms v hv Y
    refine mem_trf_of_first hU (fun D hD => ((mem_sep).1 hD).1) fun D hD h4 => (mem_sep).2 ⟨hD, ?_⟩
    obtain ⟨h5, ξ, hξ, h6⟩ := h3 D hD h4
    rw [h1 _ (snoc_mem_FinSeq hs (opair_mem_entS hv hD))]
    obtain ⟨h7, -, -, h8⟩ := stE_spec h hS hθ (B (snoc s (opair v D)))
    exact ((hθ.isOrd.mem hβ).mem_or_subset (hθ.isOrd.mem h7)).resolve_right fun h9 => h6 (h9 _ (h8 h5 ξ hξ))

/-- The first terms of a sequence of ordinals below `Θ` are bounded. -/
theorem exists_bound_of_omega (hθ : IsTheta θ) {g k : V} (hg : IsFunc g omega θ) (hk : k ∈ (omega : V)) :
    ∃ γ, γ ∈ θ ∧ ∀ i, i ∈ k → app g i ∈ γ := by
  refine omega_induction (P := fun k => k ⊆ (omega : V) → ∃ γ, γ ∈ θ ∧ ∀ i, i ∈ k → app g i ∈ γ)
    (by prove_def)
    (fun _ => ⟨omega, hθ.omega_mem, fun i hi => (notMem_empty i hi).elim⟩) (fun k hk ih _ => ?_) hk
      (mem_omega_subset hk)
  obtain ⟨γ, hγ, h1⟩ := ih (mem_omega_subset hk)
  refine ⟨γ ∪ succ (app g k), hθ.isOrd.union_mem hγ (hθ.isLim.2.2 _ (hg.app_mem hk)), fun i hi => ?_⟩
  rcases mem_succ.1 hi with hi | rfl
  · exact mem_union.2 (.inl (h1 i hi))
  · exact mem_union.2 (.inr (mem_succ.2 (.inr rfl)))

/-- Every degree is a countable set of reals. -/
theorem _root_.SetModel.AD.countable_dgr (h : AD V) {Y d : V} (hd : d ∈ 𝔻 Y) : d ≼ᶜ omega := by
  obtain ⟨x, hx, rfl⟩ := mem_𝔻.1 hd
  exact (leC_of_subset fun z hz => (mem_Rd_dgr hx).2 ⟨(mem_dgr.1 hz).1, (mem_dgr.1 hz).2.1⟩).trans
    (h.countable_Rd Y _)

/-- **The function `E` exists**, if `Θ` is singular in the sense that a function from the reals to
`Θ` is unbounded. -/
theorem exists_isStemFn (h : AD V) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E)
    (hθ : IsTheta θ) (hf : IsFunc f (Rl V) θ) (hfu : ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β) :
    ∃ E, IsStemFn θ E := by
  by_cases hc : ∃ g, IsFunc g omega θ ∧ ∀ β, β ∈ θ → ∃ k, k ∈ (omega : V) ∧ app g k ∉ β
  · -- the cofinality of `Θ` is `ω`
    obtain ⟨g, hg, hgu⟩ := hc
    refine exists_isStemFn_of h hS hθ (B := fun s => repl (dom s) (app g)) fun β hβ => ?_
    obtain ⟨k, hk, h1⟩ := hgu β hβ
    refine ⟨succ k, succ_mem_omega hk, fun s hs hks v hv Y => ⟨𝔻 Y, (h.isUltOn_μD Y).top_mem,
      fun D hD _ => ?_⟩⟩
    rw [dom_snoc hs (opair_mem_entS hv hD)]
    obtain ⟨γ, hγ, h2⟩ := exists_bound_of_omega hθ hg (succ_mem_omega (mem_FinSeq_dom hs).1)
    refine ⟨⟨γ, hγ, fun z hz => ?_⟩, app g k, mem_repl_of_mem
      (mem_succ.2 (.inl (hks k (mem_succ.2 (.inr rfl))))), h1⟩
    obtain ⟨i, hi, rfl⟩ := (mem_repl).1 hz
    exact h2 i hi
  · -- every countable set of ordinals below `Θ` is bounded
    push Not at hc
    refine exists_isStemFn_of h hS hθ (B := fun s => repl (app (psnd (app s (sUnion (dom s)))) ∅)
      fun x => app f (odd x)) fun β hβ => ⟨∅, empty_mem_omega, fun s hs _ v hv Y => ?_⟩
    obtain ⟨r, hr, h1⟩ := hfu β hβ
    refine ⟨sep (𝔻 Y) fun d => ∃ x, x ∈ d ∧ app f (odd x) ∉ β, (sep_mem_μD).2 ⟨r, hr, fun z hz hrz => ?_⟩,
      fun D hD h2 => ?_⟩
    · refine ⟨jn z r, mem_dgr.2 ⟨jn_mem hz hr, (DY.refl Y z).jn hrz, ?_⟩, by rwa [odd_jn hz hr]⟩
      have := (DY.refl Y (jn z r)).evn
      rwa [evn_jn hz hr] at this
    · obtain ⟨hd, x, hx, h3⟩ := (mem_sep).1 h2
      have he := opair_mem_entS hv hD
      have h4 := (mem_FinSeq_dom hs).1
      simp only [dom_snoc hs he, sUnion_succ (isOrd_of_mem_omega h4).1,
        app_snoc_last (mem_FinSeq_dom hs).2 he, psnd_opair]
      refine ⟨?_, _, mem_repl_of_mem hx, h3⟩
      -- the degree is a countable set of reals
      obtain ⟨e, -, h5, h6⟩ := exists_enum_omega x (h.countable_dgr hd)
      have h7 : ∀ k, k ∈ (omega : V) → app e k ∈ app D ∅ := fun k hk => (h5 k hk).elim id fun h => h ▸ hx
      have h8 : ∀ k, k ∈ (omega : V) →
          app (lam omega fun k => app f (odd (app e k))) k = app f (odd (app e k)) := fun k hk => app_lam hk
      obtain ⟨γ, hγ, h9⟩ := hc (lam omega fun k => app f (odd (app e k))) ((isFn_lam _).isFunc fun k hk => by
        rw [h8 k hk]; exact hf.app_mem (odd_mem (dgr_eq_of_mem_𝔻 hd (h7 k hk)).1))
      refine ⟨γ, hγ, fun z hz => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hz
      obtain ⟨k, hk, rfl⟩ := h6 y hy
      have := h9 k hk
      rwa [h8 k hk] at this

end DerivedModel
