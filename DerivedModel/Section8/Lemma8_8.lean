module

public import DerivedModel.Section8.Lemma8_8Stages

/-!
# Continuous propagation of homogeneity systems

Lemma 8.8 of J. R. Steel, *The derived model theorem*. The definitions of `H^k_Y`, `h^k_Y`, `π*` and
of good functions are in `DerivedModel/Section8/Lemma8_8Defs.lean`. The language `L*` is given by
the real formulas `RF n`. The recursive relations, for which `L*` has symbols, are definable with
quantifiers over the reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {κ Y : W}

/-! ### The topology on the systems -/

/-- The set `O` of functions from `M` to `Z` is open in the topology of the paper on `Z^M`, the
product of discrete spaces: for each `μ ∈ O` there is a finite `d ⊆ M` such that `O` contains every
function that agrees with `μ` on `d`. For a countable infinite set `M` this is the topology that
each enumeration of `M` carries over from the Baire space `Z^ω`. -/
def IsOpenFn (M Z O : W) : Prop := O ⊆ funcs M Z ∧ ∀ μ, μ ∈ O → ∃ d, d ∈ fins M ∧
  ∀ ν, ν ∈ funcs M Z → rst ν d = rst μ d → ν ∈ O

/-- The set `C` of functions from `M` to `Z` is closed in the topology of `IsOpenFn`. -/
def IsClosedFn (M Z C : W) : Prop := C ⊆ funcs M Z ∧ IsOpenFn M Z (funcs M Z \ C)

theorem isClosedFn_of {M Z C : W} (h : C ⊆ funcs M Z) (h1 : ∀ μ, μ ∈ funcs M Z →
    (∀ d, d ∈ fins M → ∃ ν, ν ∈ C ∧ rst ν d = rst μ d) → μ ∈ C) : IsClosedFn M Z C :=
  ⟨h, fun _ hx => (mem_sdiff.1 hx).1, fun μ hμ => by
    by_contra h2
    push Not at h2
    refine (mem_sdiff.1 hμ).2 (h1 μ (mem_sdiff.1 hμ).1 fun d hd => ?_)
    obtain ⟨ν, hν, h3, h4⟩ := h2 d hd
    exact ⟨ν, by_contra fun h5 => h4 (mem_sdiff.2 ⟨hν, h5⟩), h3⟩⟩

theorem app_eq_of_rst_eq {M μ ν d s : W} (hμ : IsFn μ M) (hν : IsFn ν M) (hd : d ⊆ M)
    (h : rst ν d = rst μ d) (hs : s ∈ d) : app ν s = app μ s := by
  have h1 : opair s (app ν s) ∈ rst μ d := h ▸ mem_rst_iff.2 ⟨(hν.opair_mem_iff (hd s hs)).2 rfl,
    s, hs, _, rfl⟩
  exact (hμ.opair_mem_iff (hd s hs)).1 (mem_rst_iff.1 h1).1

theorem HSys_subset {k : W} : HSys k κ Y ⊆ funcs (FinSeq (funcs k omega)) (meas₁ κ) := fun _ hμ =>
  mem_funcs.2 (mem_HSys.1 hμ).2.func

/-- **The set `H^k_Y` is closed** (`text:hsys-closed`). In the space of the functions from the
finite sequences of `k`-tuples of natural numbers to the measures on `κ^{<ω}`, with the topology of
the paper, the homogeneity systems over `ω^k` with values in `Y` form a closed set. For
`Y = meas₁ κ` this is the set of all homogeneity systems over `ω^k` with support `κ`. -/
theorem isClosed_HSys (k κ Y : W) : IsClosedFn (FinSeq (funcs k omega)) (meas₁ κ) (HSys k κ Y) := by
  refine isClosedFn_of HSys_subset fun μ hμ h => ?_
  have hf := mem_funcs.1 hμ
  -- for two nodes a system has the same values as `μ`
  have h1 : ∀ s t, s ∈ FinSeq (funcs k omega) → t ∈ FinSeq (funcs k omega) →
      ∃ ν, ν ∈ HSys k κ Y ∧ app ν s = app μ s ∧ app ν t = app μ t := fun s t hs ht => by
    have hd : upair s s ∪ upair t t ∈ fins (FinSeq (funcs k (omega : W))) :=
      union_mem_fins (singleton_mem_fins hs) (singleton_mem_fins ht)
    obtain ⟨ν, hν, h2⟩ := h _ hd
    have hν' := (mem_HSys.1 hν).1.isFn
    exact ⟨ν, hν, app_eq_of_rst_eq hf.isFn hν' (fins_subset hd) h2 (mem_union.2 (.inl (by simp))),
      app_eq_of_rst_eq hf.isFn hν' (fins_subset hd) h2 (mem_union.2 (.inr (by simp)))⟩
  refine mem_HSys.2 ⟨hf.isFn.isFunc fun s hs => ?_, hf, fun s hs => ?_, fun s hs => ?_,
    fun s t hs ht hst => ?_⟩
  · obtain ⟨ν, hν, h2, -⟩ := h1 s s hs hs
    exact h2 ▸ (mem_HSys.1 hν).1.app_mem hs
  · obtain ⟨ν, hν, h2, -⟩ := h1 s s hs hs
    exact h2 ▸ (mem_HSys.1 hν).2.compl s hs
  · obtain ⟨ν, hν, h2, -⟩ := h1 s s hs hs
    exact h2 ▸ (mem_HSys.1 hν).2.dim s hs
  · obtain ⟨ν, hν, h2, h3⟩ := h1 s t hs ht
    exact h2 ▸ h3 ▸ (mem_HSys.1 hν).2.proj s t hs ht hst

/-- **The sets `N_h`.** For a finite partial system `h ∈ h^k_Y` the set `N_h` of the systems in
`H^k_Y` that extend `h` is clopen in `H^k_Y`, and these sets generate the topology of `H^k_Y`. -/
theorem HSys_topology {k : W} (hk : k ∈ (omega : W)) :
    (∀ h, h ∈ hSys k κ Y →
      IsClosedFn (FinSeq (funcs k omega)) (meas₁ κ) (sep (HSys k κ Y) fun μ => h ⊆ μ) ∧
      ∃ O, IsOpenFn (FinSeq (funcs k omega)) (meas₁ κ) O ∧ sep (HSys k κ Y) (fun μ => h ⊆ μ) =
        O ∩ HSys k κ Y) ∧
    ∀ O μ, IsOpenFn (FinSeq (funcs k omega)) (meas₁ κ) O → μ ∈ O → μ ∈ HSys k κ Y →
      ∃ h, h ∈ hSys k κ Y ∧ h ⊆ μ ∧ ∀ ν, ν ∈ HSys k κ Y → h ⊆ ν → ν ∈ O := by
  have key : ∀ h μ ν, h ∈ hSys k κ Y → μ ∈ funcs (FinSeq (funcs k omega)) (meas₁ κ) →
      ν ∈ funcs (FinSeq (funcs k omega)) (meas₁ κ) → rst ν (dom h) = rst μ (dom h) →
        h ⊆ μ → h ⊆ ν :=
      fun h μ ν hh hμ hν h1 h2 p hp => by
    obtain ⟨s, hs, rfl⟩ := (mem_hSys.1 hh).2.1.isFn.mem_iff.1 hp
    exact (mem_rst_iff.1 (h1 ▸ mem_rst_iff.2 ⟨h2 _ hp, s, hs, _, rfl⟩ : _ ∈ rst ν (dom h))).1
  refine ⟨fun h hh => ⟨isClosedFn_of (fun μ hμ => HSys_subset μ ((mem_sep).1 hμ).1) fun μ
    hμ h1 => ?_,
    sep (funcs (FinSeq (funcs k omega)) (meas₁ κ)) fun μ => h ⊆ μ, ⟨fun μ hμ => ((mem_sep).1 hμ).1,
      fun μ hμ => ⟨dom h, dom_mem_fins hh, fun ν hν h1 => (mem_sep).2
        ⟨hν, key h μ ν hh ((mem_sep).1 hμ).1 hν h1
        ((mem_sep).1 hμ).2⟩⟩⟩, SetModel.ext fun μ => ?_⟩, fun O μ hO hμO hμ => ?_⟩
  · refine (mem_sep).2 ⟨?_, ?_⟩
    · by_contra h2
      obtain ⟨d, hd, h3⟩ := (isClosed_HSys k κ Y).2.2 μ (mem_sdiff.2 ⟨hμ, h2⟩)
      obtain ⟨ν, hν, h4⟩ := h1 d hd
      have hν' := ((mem_sep).1 hν).1
      exact (mem_sdiff.1 (h3 ν (HSys_subset ν hν') h4)).2 hν'
    · obtain ⟨ν, hν, h4⟩ := h1 _ (dom_mem_fins hh)
      exact key h ν μ hh (HSys_subset ν ((mem_sep).1 hν).1) hμ h4.symm ((mem_sep).1 hν).2
  · rw [mem_inter, mem_sep, mem_sep]
    exact ⟨fun h1 => ⟨⟨HSys_subset μ h1.1, h1.2⟩, h1.1⟩, fun h1 => ⟨h1.2, h1.1.2⟩⟩
  · obtain ⟨d, hd, h1⟩ := hO.2 μ hμO
    obtain ⟨N, hN, h2⟩ := exists_bound_nodes hk hd
    refine ⟨_, (rst_mem_hSys hμ hN).1, rst_subset, fun ν hν h3 => h1 ν (HSys_subset ν hν) ?_⟩
    have hf := (mem_HSys.1 hμ).1.isFn
    have hg := (mem_HSys.1 hν).1.isFn
    have hd' := fins_subset hd
    have h4 : ∀ s, s ∈ d → app ν s = app μ s := fun s hs =>
      ((hg.opair_mem_iff (hd' s hs)).1 (h3 _ (mem_rst_iff.2 ⟨(hf.opair_mem_iff (hd' s hs)).2 rfl, s,
        mem_inter.2 ⟨hd' s hs, h2 s hs⟩, _, rfl⟩))).symm
    refine SetModel.ext fun p => ?_
    rw [mem_rst_iff, mem_rst_iff]
    constructor
    · rintro ⟨hp, s, hs, y, rfl⟩
      exact ⟨(hf.opair_mem_iff (hd' s hs)).2 (((hg.opair_mem_iff (hd' s hs)).1 hp).trans (h4 s hs)),
        s, hs, y, rfl⟩
    · rintro ⟨hp, s, hs, y, rfl⟩
      exact ⟨(hg.opair_mem_iff (hd' s hs)).2 (((hf.opair_mem_iff (hd' s hs)).1 hp).trans
        (h4 s hs).symm),
        s, hs, y, rfl⟩

/-! ### The lemma -/

set_option linter.unusedVariables false in
/-- **Lemma 8.8** (`lem:8.8`) (Steel). Assume `AD` and dependent choice for the reals. Let `φ` be a
formula of `L*` with `n` free variables, and let `Y` be a set of measures on `κ^{<ω}`, `κ < Θ`,
`|Y| < Θ`, for which `H^1_Y` is nonempty. There are `β < Θ`, a set `Z` of measures on `β^{<ω}` with
`|Z| < Θ`, and a good `π : h^1_Y → h^n_Z` such that `φ^{S_μ} = S_{π*(μ)}` for all `μ ∈ H^1_Y`. If
`Y` is ordinal definable, then `Z`, `π` and `π*` can be chosen to be ordinal definable.

The proof is the induction on `φ` of the paper, in `DerivedModel/Section8/Lemma8_8Stages.lean`. A
negation is given by the function `F` of Lemma 8.7: `σ(h)(s) = F(π(h)(s))`, with one `β` for all the
measures in the set `Z` of the induction hypothesis. For the quantifier over the reals, let the
systems `ν` define the complement of the set for the matrix, by the step for negations. In the paper
`ν*_{(s,t)} = F(ν_{(s,t)})`, and `μ_s` is the image of a strong partition measure `σ_W` under
`f ↦ ⟨[f_{u_1}], …, [f_{u_k}]⟩`, where `[f_u]` is the ordinal of `f_u` in the ultrapower by
`ν*_{(s ↾ |u|, u)}`: it concentrates on the attempts to prove continuously that all towers
`ν*_{(x,y)}` are ill-founded. The operator `nex` of the library defines the same image of the
partition measure, for a system `ν` on `ω` and a closed relation `R` between the reals `x` and the
witnesses `y`. The nodes `t` are those with a code below the length of `s` that are compatible with
`s` in `R`.

Departures from the paper.
* The induction runs over systems on `ω`, and the free variables of `φ` are the first sections of
  one real. The passage from `x` to the `n`-tuple of its sections is a last step. So one closed
  relation, the equality of the first sections, serves for the quantifier.
* The atomic formulas of `RF` other than `x_i ∈ E` define closed relations. The function for such a
  formula is constant, as in the paper for a recursive relation. Its value, a system for the closed
  relation, is given by the operator `nex` and a negation, instead of a homogeneous tree for a
  recursive set.
* For the atomic formula `x_i ∈ E` the paper perturbs the identity. Here the system comes from the
  given one by a negation and the operator `nex` for the closed relation "`y` is the section `i` of
  `x`", so that one operator serves for all formulas.
* The paper leaves the conjunction to the reader and remarks that it can be subsumed under the
  quantifier. The latter is done here: `ψ ∧ ρ` is a quantifier over a real whose first digit chooses
  `ψ` or `ρ`.
* The function `π` is built last, from a function `E` on `H^1_Y` for which each value `E(μ)_s`
  depends on finitely many values of `μ`. The composition of such functions is easier to state than
  that of good functions, and each of them is `π*` for a good `π` (`starF_piF`).
* The countable choices in the proof are made in images of the reals, for which dependent choice
  follows from dependent choice for the reals. -/
theorem lemma8_8 (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) {n : ℕ} (φ : RF n)
    (hκ : κ ∈ θ) (hY : Y ⊆ meas₁ κ) (hY' : SizeLt Y θ) (hne : ∃ μ, μ ∈ HSys (num 1 : W) κ Y) :
    ∃ β Z π, β ∈ θ ∧ Z ⊆ meas₁ β ∧ SizeLt Z θ ∧ IsGoodF (num 1) κ Y (num n) β Z π ∧
      (∀ μ, μ ∈ HSys (num 1 : W) κ Y → ∀ z, z ∈ funcs omega (funcs (num n : W) omega) →
        (z ∈ homS (funcs (num n : W) omega) (starF (num 1) κ Y π μ) ↔
          φ.Real (repl (homS (funcs (num 1 : W) omega) μ) fun z => tupR 1 z 0) (tupR n z))) ∧
      (IsOD ∅ Y → IsOD ∅ Z ∧ IsOD ∅ π ∧ IsOD ∅ (starFn (num 1) κ Y π)) := by
  obtain ⟨β, E, ⟨hβ, hω⟩, hE, h1, hl, hOD⟩ := StgF.real (p := ∅) h hdc hθ hκ hY' hne
    (StgF.base hθ hκ) φ
  have he : DT fun c : Fin 1 → W => enS (c 0) := by prove_def
  have hn : (num n : W) ∈ (omega : W) := num_mem_omega n
  have hH : ∀ μ, μ ∈ HSys (num 1) κ Y → IsHomog omega (funcs (num n) omega) β
      (pbS enS (FinSeq (funcs (num n) omega)) (app E μ)) := fun μ hμ =>
    isHomog_pbS he enS_spec (isHomog_of_isSys h (h1 μ hμ).1 (h1 μ hμ).2.1)
  -- the local function to the systems over the `n`-tuples
  have hG : IsFn (lam (HSys (num 1) κ Y) fun μ => lam (FinSeq (funcs (num n) omega)) fun s =>
    app (app E μ) (enS s))
      (HSys (num 1) κ Y) := isFn_lam _
  generalize hGE : lam (HSys (num 1) κ Y) (fun μ => lam (FinSeq (funcs (num n) omega)) fun s =>
    app (app E μ) (enS s)) = G at hG
  have hGa : ∀ μ, μ ∈ HSys (num 1) κ Y → app G μ = pbS enS (FinSeq (funcs (num n) omega))
    (app E μ) :=
    fun μ hμ => by rw [← hGE, app_lam hμ]; rfl
  have hGl : IsLocal (HSys (num 1) κ Y) (FinSeq (funcs (num 1) omega))
    (FinSeq (funcs (num n) omega)) G := by
    rw [← hGE]
    refine hl.comp (G := fun ν => lam (FinSeq (funcs (num n) omega)) fun s => app ν (enS s))
      (by prove_def)
      fun s hs => ⟨_, singleton_mem_fins (enS_spec s hs).1, fun μ μ' _ _ h2 => ?_⟩
    rw [app_lam hs, app_lam hs, h2 _ (by simp)]
  have hZ : ∀ μ, μ ∈ HSys (num 1) κ Y →
      app G μ ∈ HSys (num n) β (valsE (HSys (num 1) κ Y) (FinSeq (funcs (num n) omega)) G) :=
        fun μ hμ => by
    refine mem_HSys.2 ⟨?_, hGa μ hμ ▸ hH μ hμ⟩
    have h2 := (hGa μ hμ ▸ hH μ hμ).func
    exact h2.isFn.isFunc fun s hs => mem_valsE.2 ⟨μ, hμ, s, hs, rfl⟩
  have hst := fun μ hμ => starF_piF hZ (num_mem_omega 1) hn hGl (μ := μ) hμ
  refine ⟨β, valsE (HSys (num 1) κ Y) (FinSeq (funcs (num n) omega)) G,
    piF (num 1) κ Y (num n) (valsE (HSys (num 1) κ Y) (FinSeq (funcs (num n) omega)) G) G, hβ,
      fun U hU => ?_,
    hGl.sizeLt_vals hθ (nodes_sizeLt hθ (num_mem_omega 1)) (nodes_sizeLt hθ hn) hY'
      fun _ hμ => (mem_HSys.1 hμ).1, isGoodF_piF hZ (num_mem_omega 1) hn hGl, fun μ hμ z hz => ?_,
        fun hY1 => ?_⟩
  · obtain ⟨μ, hμ, s, hs, rfl⟩ := mem_valsE.1 hU
    rw [hGa μ hμ]; exact (hH μ hμ).func.app_mem hs
  · obtain ⟨y, hy, h2, h3⟩ := exists_enS_branch (mem_funcs.1 hz)
    rw [hst μ hμ, hGa μ hμ, mem_homS_pbS he (mem_funcs.1 hz) (mem_Rl.1 hy) h2,
      ← mem_SS_iff_homS (isHomog_of_isSys h (h1 μ hμ).1 (h1 μ hμ).2.1), (h1 μ hμ).2.2 y hy]
    exact iff_of_eq (congrArg _ (funext h3))
  · have hH1 := isOD_HSys (hθ.isOrd.mem hκ) hY1
    have hG1 : IsOD ∅ G := hGE ▸ .op₂ (F := fun _ H E => lam H fun μ =>
      lam (FinSeq (funcs (num n) omega))
      fun s => app (app E μ) (enS s)) (by prove_up) hH1 (hOD hY1)
    have hZ1 : IsOD ∅ (valsE (HSys (num 1) κ Y) (FinSeq (funcs (num n) omega)) G) :=
      .op₂ (F := fun _ H G => valsE H (FinSeq (funcs (num n) omega)) G) (by prove_up) hH1 hG1
    have hκ1 : IsOD ∅ κ := .ord (hθ.isOrd.mem hκ)
    have hp : IsOD ∅ (piF (num 1) κ Y (num n) (valsE (HSys (num 1) κ Y)
      (FinSeq (funcs (num n) omega)) G) G) :=
      .op₄ (F := fun _ κ Y Z G => piF (num 1) κ Y (num n) Z G) (by prove_up) hκ1 hY1 hZ1 hG1
    exact ⟨hZ1, hp, .op₃ (F := fun _ κ Y π => starFn (num 1) κ Y π) (by prove_up) hκ1 hY1 hp⟩

end DerivedModel
