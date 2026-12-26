module

public import DerivedModel.Section8.Lemma8_8Defs

/-!
# Local operators on homogeneity systems and good functions

This file supports Lemma 8.8 of J. R. Steel, *The derived model theorem*. The function `π*` of a
good function `π` is continuous: each value of `π*(μ)` is a value of some `π(h)` for a finite
`h ⊆ μ`. The converse is the way in which the good functions of Lemma 8.8 are given here.

* `IsLocal HS N M E`: the function `E` on the set `HS` of functions on `N` is local: for each
  `s ∈ M` the value of `E(μ)` at `s` depends only on the values of `μ` at finitely many elements of
  `N`. `IsLocal.fin`: the same holds for finitely many `s`. `IsLocal.comp`: compositions.
* `valsE HS M E`: the set of the values of the functions `E(μ)` on `M`. `IsLocal.sizeLt_vals`: if
  the functions in `HS` have values in a set of size less than `Θ` and `E` is local, then
  `valsE HS M E` has size less than `Θ`.
* `piF k κ Y n Z E`: the function `h ↦ {(s, U) : E(μ)_s = U for all systems μ ⊇ h}` on finite
  partial systems, with a bound on `s` that is given by `h`. `isGoodF_piF`, `starF_piF`: if `E` is a
  local function from `H^k_Y` to `H^n_Z`, then `piF` is good, and `π*` is `E`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Definitions -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The function `E` on the set `HS` of functions on `N` is local: for each `s ∈ M` there is a
finite subset `d` of `N` such that the value of `E(μ)` at `s` depends only on the values of `μ` at
the elements of `d`. -/
def IsLocal (HS N M E : V) : Prop := ∀ s, s ∈ M → ∃ d, d ∈ fins N ∧ ∀ μ μ', μ ∈ HS → μ' ∈ HS →
  (∀ u, u ∈ d → app μ u = app μ' u) → app (app E μ) s = app (app E μ') s

/-- The set of the values of the functions `E(μ)`, `μ ∈ HS`, at the elements of `M`. -/
noncomputable def valsE (HS M E : V) : V := bigU HS fun μ => repl M (app (app E μ))

/-- The function on the finite partial systems over `ω^k` that a local function `E` from `H^k_Y` to
`H^n_Z` gives: `(s, U)` is in the value at `h` if `h` is contained in a system, `E(μ)_s = U` for all
systems `μ ⊇ h`, and `s` is in `V_m`, where `m` is the largest length of an element of the domain of
`h`. -/
noncomputable def piF (k κ Y n Z E : V) : V := lam (hSys k κ Y) fun h =>
  sep (prod (FinSeq (funcs n omega)) Z) fun p => pfst p ∈ Vs (bigU (dom h) dom) ∧
    (∃ μ, μ ∈ HSys k κ Y ∧ h ⊆ μ) ∧
      ∀ μ, μ ∈ HSys k κ Y → h ⊆ μ → app (app E μ) (pfst p) = psnd p

variable {n : ℕ}

@[defn] protected theorem DP.isLocal {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => IsLocal (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.IsLocal; prove_def

@[defn] protected theorem DT.valsE {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => valsE (f₁ c) (f₂ c) (f₃ c) := by
  unfold DerivedModel.valsE; prove_def

@[defn] protected theorem DT.HSys {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => HSys (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.HSys; prove_def

@[defn] protected theorem DT.hSys {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => hSys (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.hSys; prove_def

@[defn] protected theorem DT.starF {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => starF (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.starF; prove_def

@[defn] protected theorem DT.starFn {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => starFn (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold DerivedModel.starFn; prove_def

@[defn] protected theorem DT.piF {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => piF (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold DerivedModel.piF; prove_def

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.valsE (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => valsE (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.valsE; prove_up

@[defnu] protected theorem UT.HSys (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => HSys (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.HSys; prove_up

@[defnu] protected theorem UT.hSys (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => hSys (f₁ A c) (f₂ A c) (f₃ A c) := by unfold DerivedModel.hSys; prove_up

@[defnu] protected theorem UT.starF (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UT fun A c => starF (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.starF; prove_up

@[defnu] protected theorem UT.starFn (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => starFn (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold DerivedModel.starFn; prove_up

@[defnu] protected theorem UT.piF (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => piF (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold DerivedModel.piF; prove_up

end Uniform

variable {V : Type u} [L.Structure V] [IsZF V] {HS N M K E Y Z X θ k n κ β μ h s d : V}

/-! ### Local functions -/

theorem mem_valsE {U : V} : U ∈ valsE HS M E ↔ ∃ μ, μ ∈ HS ∧ ∃ s, s ∈ M ∧ U = app (app E μ) s := by
  rw [valsE, mem_bigU]
  exact exists_congr fun μ => and_congr_right fun _ => mem_repl

/-- The values at finitely many places depend on finitely many values. -/
theorem IsLocal.fin (h : IsLocal HS N M E) (hd : d ∈ fins M) : ∃ d', d' ∈ fins N ∧
    ∀ μ μ', μ ∈ HS → μ' ∈ HS → (∀ u, u ∈ d' → app μ u = app μ' u) →
      ∀ s, s ∈ d → app (app E μ) s = app (app E μ') s := by
  refine fins_induction (P := fun d => ∃ d', d' ∈ fins N ∧
    ∀ μ μ', μ ∈ HS → μ' ∈ HS → (∀ u, u ∈ d' → app μ u = app μ' u) →
      ∀ s, s ∈ d → app (app E μ) s = app (app E μ') s)
    ⟨∅, empty_mem_fins _, fun _ _ _ _ _ s hs => (notMem_empty s hs).elim⟩ (fun d x _ hx ih => ?_) hd
  obtain ⟨d₁, hd₁, h1⟩ := ih
  obtain ⟨d₂, hd₂, h2⟩ := h x hx
  refine ⟨d₁ ∪ d₂, union_mem_fins hd₁ hd₂, fun μ μ' hμ hμ' h3 s hs => ?_⟩
  rcases mem_union.1 hs with hs | hs
  · exact h1 μ μ' hμ hμ' (fun u hu => h3 u (mem_union.2 (.inl hu))) s hs
  · rw [mem_upair, or_self] at hs
    exact hs ▸ h2 μ μ' hμ hμ' fun u hu => h3 u (mem_union.2 (.inr hu))

/-- The composition of a local function and an operation `G` that is local on its values. -/
theorem IsLocal.comp (h : IsLocal HS N M E) {G : V → V} (hG : DT fun c : Fin 1 → V => G (c 0))
    (h1 : ∀ s, s ∈ K → ∃ d, d ∈ fins M ∧ ∀ μ μ', μ ∈ HS → μ' ∈ HS →
      (∀ u, u ∈ d → app (app E μ) u = app (app E μ') u) → app (G (app E μ)) s = app
        (G (app E μ')) s) :
    IsLocal HS N K (lam HS fun μ => G (app E μ)) := fun s hs => by
  have hG' : DT fun c : Fin 1 → V => G (app E (c 0)) := hG.subst (t := fun _ c => app E (c 0))
    fun _ => by prove_def
  obtain ⟨d, hd, h2⟩ := h1 s hs
  obtain ⟨d', hd', h3⟩ := h.fin hd
  refine ⟨d', hd', fun μ μ' hμ hμ' h4 => ?_⟩
  rw [app_lam hμ hG', app_lam hμ' hG']
  exact h2 μ μ' hμ hμ' (h3 μ μ' hμ hμ' h4)

/-- A set that injects into an ordinal and is empty or an image of the reals has size less than
`Θ`. -/
theorem sizeLt_theta (hθ : IsTheta θ) (hX : WellOrderable X) (hI : (∃ x, x ∈ X) → IsImR X) :
    SizeLt X θ := by
  by_cases h0 : ∃ x, x ∈ X
  · obtain ⟨α, hα, f, hf, hinj⟩ := hX
    have hA : ∀ x, x ∈ repl X (app f) → IsOrd x := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hx; exact hα.mem (hf.app_mem hy)
    have hext := isExt_of_isOrd hA
    refine ⟨col (repl X (app f)) (repl X (app f)), hθ.mem_of_isImR (isOrd_otp hA)
      ((hI h0).image (F := fun x => col (repl X (app f)) (app f x)) (fun x hx =>
        col_mem_col (mem_repl_of_mem hx) (mem_repl_of_mem hx)) fun z hz => ?_), ?_⟩
    · obtain ⟨y, hy, -, rfl⟩ := mem_col.1 hz
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hy
      exact ⟨x, hx, rfl⟩
    · refine leC_of (F := fun x => col (repl X (app f)) (app f x)) (fun x hx =>
        col_mem_col (mem_repl_of_mem hx) (mem_repl_of_mem hx)) fun x y hx hy h => ?_
      exact hinj x y hx hy (hext.col_inj (mem_repl_of_mem hx) (mem_repl_of_mem hy) h)
  · exact ⟨∅, (hθ.2 ∅).2 ⟨isOrd_empty, .inl rfl⟩, leC_of_subset fun x hx => (h0 ⟨x, hx⟩).elim⟩

theorem _root_.SetModel.SizeLt.wellOrderable (h : SizeLt X θ) (hθ : IsOrd θ) : WellOrderable X :=
  let ⟨α, hα, h⟩ := h; ⟨α, hθ.mem hα, h⟩

theorem _root_.SetModel.SizeLt.isImR (h : SizeLt X θ) (hθ : IsTheta θ) (h0 : ∃ x, x ∈ X) :
    IsImR X := by
  obtain ⟨α, hα, f, hf, hinj⟩ := h
  have h1 : IsImR α := (((hθ.2 α).1 hα).2).resolve_left fun h => by
    obtain ⟨x, hx⟩ := h0; exact notMem_empty _ (h ▸ hf.app_mem hx)
  refine h1.of_cover h0 (F := fun a => sUnion (sep X fun x => app f x = a)) fun x hx =>
    ⟨app f x, hf.app_mem hx, SetModel.ext fun z => ?_⟩
  rw [mem_sUnion]
  constructor
  · rintro ⟨w, hw, hz⟩
    obtain ⟨hw, h2⟩ := (mem_sep).1 hw
    exact hinj w x hw hx h2 ▸ hz
  · exact fun hz => ⟨x, (mem_sep).2 ⟨hx, rfl⟩, hz⟩

/-- The image of a set of size less than `Θ` has size less than `Θ`. -/
theorem _root_.SetModel.SizeLt.of_cover (hX : SizeLt X θ) (hθ : IsOrd θ) {T : V} {F : V → V}
    (h : ∀ t, t ∈ T → ∃ x, x ∈ X ∧ F x = t) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    SizeLt T θ := by
  obtain ⟨α, hα, h1⟩ := hX
  refine ⟨α, hα, LeC.trans (leC_of_subset fun t ht => ?_)
    ((repl_leC_of_leC_ord (hθ.mem hα) h1 hF).trans h1)⟩
  obtain ⟨x, hx, rfl⟩ := h t ht
  exact mem_repl_of_mem hx hF

theorem _root_.SetModel.SizeLt.subset' {T : V} (hX : SizeLt X θ) (h : T ⊆ X) : SizeLt T θ :=
  let ⟨α, hα, h1⟩ := hX; ⟨α, hα, (leC_of_subset h).trans h1⟩

theorem _root_.SetModel.SizeLt.prod_theta {T : V} (hX : SizeLt X θ) (hT : SizeLt T θ)
    (hθ : IsTheta θ) :
    SizeLt (prod X T) θ :=
  sizeLt_theta hθ ((hX.wellOrderable hθ.1).prod (hT.wellOrderable hθ.1)) fun ⟨p, hp⟩ => by
    obtain ⟨a, b, ha, hb, -⟩ := mem_prod.1 hp
    exact (hX.isImR hθ ⟨a, ha⟩).prod (hT.isImR hθ ⟨b, hb⟩)

theorem _root_.SetModel.SizeLt.finSeq_theta (hX : SizeLt X θ) (hθ : IsTheta θ) :
    SizeLt (FinSeq X) θ := by
  by_cases h0 : ∃ x, x ∈ X
  · exact sizeLt_theta hθ (hX.wellOrderable hθ.1).finSeq fun _ => (hX.isImR hθ h0).FinSeq
  · refine ⟨omega, hθ.omega_mem, LeC.trans (leC_of_subset (FinSeq_mono fun x hx =>
      (h0 ⟨x, hx⟩).elim))
      (leC_of_surj_ord isOrd_omega (F := hfe) fun b hb => exists_hfe (FinSeq_subset_Vs_omega hb))⟩

theorem _root_.SetModel.SizeLt.fins_theta (hX : SizeLt X θ) (hθ : IsTheta θ) : SizeLt (fins X) θ :=
  (hX.finSeq_theta hθ).of_cover hθ.1 (F := ran) fun s hs => by
    obtain ⟨k, hk, f, hf, h1⟩ := exists_fin_enum hs
    refine ⟨f, mem_FinSeq.2 ⟨k, hk, hf.isFn.isFunc fun i hi => fins_subset hs _ ?_⟩, h1⟩
    rw [← h1]; exact mem_ran.2 ⟨i, (hf.opair_mem_iff hi).2 rfl⟩

/-- **The values of a local function on systems with values in a small set form a small set.** -/
theorem IsLocal.sizeLt_vals (h : IsLocal HS N M E) (hθ : IsTheta θ) (hN : SizeLt N θ)
    (hM : SizeLt M θ)
    (hY : SizeLt Y θ) (hHS : ∀ μ, μ ∈ HS → IsFunc μ N Y) : SizeLt (valsE HS M E) θ := by
  refine (hM.prod_theta ((hN.prod_theta hY hθ).fins_theta hθ) hθ).of_cover hθ.1
    (F := fun p => sUnion (sep (valsE HS M E) fun U => ∃ μ, μ ∈ HS ∧ psnd p ⊆ μ ∧
      U = app (app E μ) (pfst p))) fun U hU => ?_
  obtain ⟨μ, hμ, s, hs, rfl⟩ := mem_valsE.1 hU
  obtain ⟨d, hd, h1⟩ := h s hs
  have hμf := hHS μ hμ
  refine ⟨opair s (repl d fun u => opair u (app μ u)), opair_mem_prod.2
    ⟨hs, repl_mem_fins hd fun u hu =>
    opair_mem_prod.2 ⟨fins_subset hd u hu, hμf.app_mem (fins_subset hd u hu)⟩⟩,
      SetModel.ext fun z => ?_⟩
  rw [mem_sUnion]
  simp only [pfst_opair, psnd_opair]
  constructor
  · rintro ⟨w, hw, hz⟩
    obtain ⟨-, μ', hμ', h2, rfl⟩ := (mem_sep).1 hw
    rwa [h1 μ μ' hμ hμ' fun u hu => ((hHS μ' hμ').opair_mem_iff (fins_subset hd u hu)).1
      (h2 _ (mem_repl_of_mem (F := fun u => opair u (app μ u)) hu))]
  · refine fun hz => ⟨_, (mem_sep).2 ⟨hU, μ, hμ, fun p hp => ?_, rfl⟩, hz⟩
    obtain ⟨u, hu, rfl⟩ := (mem_repl).1 hp
    exact (hμf.opair_mem_iff (fins_subset hd u hu)).2 rfl

/-! ### The nodes -/

/-- The nodes `s ∈ (ω^k)^{<ω}` are hereditarily finite. -/
theorem nodes_subset (hk : k ∈ (omega : V)) : FinSeq (funcs k omega) ⊆ Vs (omega : V) := fun s hs =>
  FinSeq_subset_Vs_omega (FinSeq_mono (fun f hf => by
    have hf := mem_funcs.1 hf
    refine mem_Vs_omega_of_fins (fins_mono (fun z hz => ?_) _ (hf.mem_fins hk))
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
    exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega (mem_omega_subset hk a ha))
      (ord_mem_Vs isLim_omega hb)) s hs)

theorem nodes_sizeLt (hθ : IsTheta θ) (hk : k ∈ (omega : V)) :
    SizeLt (FinSeq (funcs k (omega : V))) θ := by
  refine ⟨omega, hθ.omega_mem, LeC.trans (leC_of_subset (nodes_subset hk)) ?_⟩
  exact leC_of_surj_ord isOrd_omega (F := hfe) fun b hb => exists_hfe hb

/-- The restriction of the function `μ` to the nodes in `V_N`. -/
theorem fin_nodes (hN : N ∈ (omega : V)) :
    FinSeq (funcs k omega) ∩ Vs N ∈ fins (FinSeq (funcs k (omega : V))) :=
  mem_fins_of_subset (fins_of_subset (Vs_mem_fins hN) fun _ hx => (mem_inter.1 hx).2)
    fun _ hx => (mem_inter.1 hx).1

/-- A finite set of nodes is contained in some `V_N`, `N ∈ ω`. -/
theorem exists_bound_nodes (hk : k ∈ (omega : V)) (hd : d ∈ fins (FinSeq (funcs k (omega : V)))) :
    ∃ N, N ∈ (omega : V) ∧ d ⊆ Vs N := by
  have h1 := mem_Vs_omega_of_fins (fins_mono (nodes_subset hk) d hd)
  obtain ⟨N, hN, h2⟩ := mem_Vs'.1 h1
  exact ⟨N, hN, h2⟩

theorem mem_Vs_of_subset {a b : V} (hb : b ∈ Vs N) (h : a ⊆ b) : a ∈ Vs N := by
  obtain ⟨β, hβ, h1⟩ := mem_Vs'.1 hb
  exact mem_Vs'.2 ⟨β, hβ, fun z hz => h1 z (h z hz)⟩

theorem mem_HSys : μ ∈ HSys k κ Y ↔ IsFunc μ (FinSeq (funcs k omega)) Y ∧
    IsHomog omega (funcs k omega) κ μ := by rw [HSys, mem_sep, mem_funcs]

theorem mem_hSys : h ∈ hSys k κ Y ↔ h ∈ fins (prod (FinSeq (funcs k omega)) Y) ∧
    IsFunc h (dom h) Y ∧ (∀ s i, s ∈ dom h → i ∈ (omega : V) → rst s i ∈ dom h) ∧
    (∀ s, s ∈ dom h → IsDim κ (app h s) (dom s)) ∧
      ∀ s i, s ∈ dom h → i ∈ (omega : V) → Projects κ (app h s) (app h (rst s i)) := by
  rw [hSys, mem_sep]

theorem dom_mem_fins (hh : h ∈ hSys k κ Y) : dom h ∈ fins (FinSeq (funcs k (omega : V))) := by
  have h1 := (mem_hSys.1 hh).1
  have h2 : dom h = repl h pfst := SetModel.ext fun s => by
    rw [mem_dom, mem_repl]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨_, hy, (pfst_opair _ _).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (fins_subset h1 p hp)
      exact ⟨b, by rwa [pfst_opair]⟩
  rw [h2]
  refine repl_mem_fins h1 fun p hp => ?_
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (fins_subset h1 p hp)
  rwa [pfst_opair]

/-- The lengths of the elements of a finite set of finite sequences have a largest one. -/
theorem bigU_dom_mem_omega (hd : d ∈ fins (FinSeq X)) : bigU d dom ∈ (omega : V) := by
  refine fins_induction (P := fun d => bigU d dom ∈ (omega : V)) ?_ (fun d x _ hx ih => ?_) hd
  · rw [show bigU (∅ : V) dom = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := (mem_bigU).1 hz; exact notMem_empty _ hy]
    exact empty_mem_omega
  · have h1 : bigU (d ∪ upair x x) dom = bigU d dom ∪ dom x := SetModel.ext fun z => by
      rw [mem_bigU, mem_union, mem_bigU]
      constructor
      · rintro ⟨y, hy, hz⟩
        rcases mem_union.1 hy with hy | hy
        · exact .inl ⟨y, hy, hz⟩
        · rw [mem_upair, or_self] at hy; exact .inr (hy ▸ hz)
      · rintro (⟨y, hy, hz⟩ | hz)
        · exact ⟨y, mem_union.2 (.inl hy), hz⟩
        · exact ⟨x, mem_union.2 (.inr (by simp)), hz⟩
    have h2 := dom_mem_omega hx
    rw [h1]
    rcases omega_total ih h2 with h3 | h3
    · rwa [show bigU d dom ∪ dom x = dom x from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h => h.elim (h3 z) id, .inr⟩]
    · rwa [show bigU d dom ∪ dom x = bigU d dom from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h => h.elim id (h3 z), .inl⟩]

/-- The restriction of a system to the nodes in `V_N` is a finite partial system. -/
theorem rst_mem_hSys (hμ : μ ∈ HSys k κ Y) (hN : N ∈ (omega : V)) :
    rst μ (FinSeq (funcs k omega) ∩ Vs N) ∈ hSys k κ Y ∧
      dom (rst μ (FinSeq (funcs k omega) ∩ Vs N)) = FinSeq (funcs k omega) ∩ Vs N := by
  obtain ⟨hf, hH⟩ := mem_HSys.1 hμ
  have hs : FinSeq (funcs k omega) ∩ Vs N ⊆ FinSeq (funcs k (omega : V)) :=
    fun x hx => (mem_inter.1 hx).1
  have h1 := hf.rst hs
  have h2 := h1.dom_eq
  have h3 : ∀ s, s ∈ FinSeq (funcs k omega) ∩ Vs N → app (rst μ (FinSeq (funcs k omega) ∩ Vs N))
    s = app μ s :=
    fun s hs' => hf.app_rst hs hs'
  have h4 : ∀ s i, s ∈ FinSeq (funcs k omega) ∩ Vs N → i ∈ (omega : V) →
      rst s i ∈ FinSeq (funcs k omega) ∩ Vs N := fun s i hs' hi =>
    mem_inter.2 ⟨rst_mem_FinSeq_of_mem_omega (hs s hs') hi,
      mem_Vs_of_subset (mem_inter.1 hs').2 rst_subset⟩
  refine ⟨mem_hSys.2 ⟨?_, by rwa [h2], ?_, ?_, ?_⟩, h2⟩
  · rw [show rst μ (FinSeq (funcs k omega) ∩ Vs N) =
      repl (FinSeq (funcs k omega) ∩ Vs N) fun u => opair u (app μ u) from SetModel.ext fun p => by
        rw [h1.isFn.mem_iff, mem_repl]
        exact exists_congr fun u => and_congr_right fun hu => by rw [h3 u hu] ]
    exact repl_mem_fins (fin_nodes hN) fun u hu => opair_mem_prod.2 ⟨hs u hu, hf.app_mem (hs u hu)⟩
  · rw [h2]; exact h4
  · rw [h2]; exact fun s hs' => by rw [h3 s hs']; exact hH.dim s (hs s hs')
  · rw [h2]; exact fun s i hs' hi => by
      rw [h3 s hs', h3 _ (h4 s i hs' hi)]; exact hH.proj_rst (hs s hs') hi

/-! ### The good function of a local function -/

section Good

variable (hE : ∀ μ, μ ∈ HSys k κ Y → app E μ ∈ HSys n β Z)

theorem mem_app_piF {p : V} (hh : h ∈ hSys k κ Y) : p ∈ app (piF k κ Y n Z E) h ↔
    p ∈ prod (FinSeq (funcs n omega)) Z ∧ pfst p ∈ Vs (bigU (dom h) dom) ∧
    (∃ μ, μ ∈ HSys k κ Y ∧ h ⊆ μ) ∧
      ∀ μ, μ ∈ HSys k κ Y → h ⊆ μ → app (app E μ) (pfst p) = psnd p := by
  rw [piF, app_lam hh, mem_sep]

include hE

theorem app_piF_subset (hh : h ∈ hSys k κ Y) (hμ : μ ∈ HSys k κ Y) (h1 : h ⊆ μ) :
    app (piF k κ Y n Z E) h ⊆ app E μ := fun p hp => by
  obtain ⟨h2, -, -, h3⟩ := (mem_app_piF hh).1 hp
  obtain ⟨s, U, hs, hU, rfl⟩ := mem_prod.1 h2
  have h4 := h3 μ hμ h1
  rw [pfst_opair, psnd_opair] at h4
  exact ((mem_HSys.1 (hE μ hμ)).1.opair_mem_iff hs).2 h4.symm

/-- The values of `piF` are finite partial systems. -/
theorem app_piF_mem (hh : h ∈ hSys k κ Y) : app (piF k κ Y n Z E) h ∈ hSys n β Z := by
  by_cases h0 : ∃ μ, μ ∈ HSys k κ Y ∧ h ⊆ μ
  · obtain ⟨μ, hμ, h1⟩ := h0
    obtain ⟨hf, hH⟩ := mem_HSys.1 (hE μ hμ)
    have hs := app_piF_subset hE hh hμ h1
    have hm := bigU_dom_mem_omega (dom_mem_fins hh)
    -- the domain, and the values
    have hd : ∀ s, s ∈ dom (app (piF k κ Y n Z E) h) ↔ s ∈ FinSeq (funcs n (omega : V)) ∧
        s ∈ Vs (bigU (dom h) dom) ∧
          ∀ μ', μ' ∈ HSys k κ Y → h ⊆ μ' → app (app E μ') s = app (app E μ) s := fun s => by
      rw [mem_dom]
      constructor
      · rintro ⟨U, hU⟩
        obtain ⟨h2, h3, -, h4⟩ := (mem_app_piF hh).1 hU
        rw [pfst_opair] at h3 h4
        rw [psnd_opair] at h4
        exact ⟨(opair_mem_prod.1 h2).1, h3, fun μ' hμ' h5 => (h4 μ' hμ' h5).trans (h4 μ hμ h1).symm⟩
      · rintro ⟨h2, h3, h4⟩
        refine ⟨app (app E μ) s, (mem_app_piF hh).2 ⟨opair_mem_prod.2 ⟨h2, hf.app_mem h2⟩, ?_,
          ⟨μ, hμ, h1⟩, ?_⟩⟩
        · rwa [pfst_opair]
        · rwa [pfst_opair, psnd_opair]
    have hv : ∀ s U, opair s U ∈ app (piF k κ Y n Z E) h → U = app (app E μ) s := fun s U hU =>
      (hf.opair_mem_iff (opair_mem_prod.1 ((mem_app_piF hh).1 hU).1).1).1 (hs _ hU)
    have hF : IsFunc (app (piF k κ Y n Z E) h) (dom (app (piF k κ Y n Z E) h)) Z := by
      refine ⟨fun p hp => ?_, fun s hs' => ?_⟩
      · obtain ⟨s, U, hs', hU, rfl⟩ := mem_prod.1 ((mem_app_piF hh).1 hp).1
        exact opair_mem_prod.2 ⟨mem_dom.2 ⟨U, hp⟩, hU⟩
      · obtain ⟨U, hU⟩ := mem_dom.1 hs'
        exact ⟨U, hU, fun U' hU' => (hv s U' hU').trans (hv s U hU).symm⟩
    have hap : ∀ s, s ∈ dom (app (piF k κ Y n Z E) h) →
        app (app (piF k κ Y n Z E) h) s = app (app E μ) s := fun s hs' =>
      hv s _ ((hF.opair_mem_iff hs').2 rfl)
    have hr : ∀ s i, s ∈ dom (app (piF k κ Y n Z E) h) → i ∈ (omega : V) →
        rst s i ∈ dom (app (piF k κ Y n Z E) h) := fun s i hs' hi => by
      obtain ⟨h2, h3, h4⟩ := (hd s).1 hs'
      have h5 := rst_mem_FinSeq_of_mem_omega h2 hi
      refine (hd _).2 ⟨h5, mem_Vs_of_subset h3 rst_subset, fun μ' hμ' h6 => ?_⟩
      have hH' := (mem_HSys.1 (hE μ' hμ')).2
      have h7 := hH'.proj_rst h2 hi
      rw [h4 μ' hμ' h6] at h7
      exact h7.unique (hH.app_mem h2).ult (hH'.app_mem h5).ult (hH.app_mem h5).ult
        (hH.proj_rst h2 hi)
        (hH'.dim _ h5) (hH.dim _ h5)
    refine mem_hSys.2 ⟨?_, hF, hr, fun s hs' => ?_, fun s i hs' hi => ?_⟩
    · have hfin : FinSeq (funcs n omega) ∩ Vs (bigU (dom h) dom) ∈ fins
        (FinSeq (funcs n (omega : V))) :=
        fin_nodes hm
      refine fins_of_subset (repl_mem_fins (Y := prod (FinSeq (funcs n omega)) Z) hfin
        (F := fun s => opair s (app (app E μ) s)) fun s hs' => ?_) fun p hp => ?_
      · exact opair_mem_prod.2 ⟨(mem_inter.1 hs').1, hf.app_mem (mem_inter.1 hs').1⟩
      · obtain ⟨h2, h3, -⟩ := (mem_app_piF hh).1 hp
        obtain ⟨s, U, hs', hU, rfl⟩ := mem_prod.1 h2
        rw [pfst_opair] at h3
        exact (mem_repl).2 ⟨s, mem_inter.2 ⟨hs', h3⟩, by rw [hv s U hp]⟩
    · rw [hap s hs']; exact hH.dim s ((hd s).1 hs').1
    · rw [hap s hs', hap _ (hr s i hs' hi)]; exact hH.proj_rst ((hd s).1 hs').1 hi
  · have h1 : app (piF k κ Y n Z E) h = ∅ := eq_empty_iff.2 fun p hp =>
      h0 ((mem_app_piF hh).1 hp).2.2.1
    have h2 : dom (∅ : V) = ∅ := eq_empty_iff.2 fun s hs => by
      obtain ⟨y, hy⟩ := mem_dom.1 hs; exact notMem_empty _ hy
    rw [h1]
    refine mem_hSys.2 ⟨empty_mem_fins _, ?_, ?_⟩ <;> rw [h2]
    · exact ⟨fun p hp => (notMem_empty _ hp).elim, fun s hs => (notMem_empty _ hs).elim⟩
    · exact ⟨fun s _ hs => (notMem_empty _ hs).elim, fun s hs => (notMem_empty _ hs).elim,
        fun s _ hs => (notMem_empty _ hs).elim⟩

variable (hk : k ∈ (omega : V)) (hn : n ∈ (omega : V))
  (hl : IsLocal (HSys k κ Y) (FinSeq (funcs k omega)) (FinSeq (funcs n omega)) E)
include hk hn hl

/-- **A local function is given by a good function.** -/
theorem starF_piF (hμ : μ ∈ HSys k κ Y) : starF k κ Y (piF k κ Y n Z E) μ = app E μ := by
  obtain ⟨hf, hH⟩ := mem_HSys.1 (hE μ hμ)
  refine SetModel.ext fun p => ?_
  rw [starF, mem_bigU]
  constructor
  · rintro ⟨h, hh, hp⟩
    obtain ⟨hh, h1⟩ := (mem_sep).1 hh
    exact app_piF_subset hE hh hμ h1 p hp
  · intro hp
    obtain ⟨s, hs, rfl⟩ := hf.isFn.mem_iff.1 hp
    obtain ⟨d, hd, h1⟩ := hl s hs
    obtain ⟨N, hN, h2⟩ := exists_bound_nodes hk hd
    -- a node with a length above the rank of `s`
    obtain ⟨K, hK, h3⟩ := mem_Vs'.1 (nodes_subset hn s hs)
    have hz : lam (succ K) (fun _ => lam k fun _ => ∅) ∈ FinSeq (funcs k (omega : V)) :=
      mem_FinSeq.2 ⟨succ K, succ_mem_omega hK, isFunc_lam fun _ _ => mem_funcs.2
        (isFunc_lam fun _ _ => empty_mem_omega)⟩
    obtain ⟨M, hM, h4⟩ := exists_bound_nodes hk (singleton_mem_fins hz)
    obtain ⟨L, hL, h5, h6⟩ := exists_omega_max hN hM
    have hLo := isOrd_of_mem_omega hL
    have h6 := hLo.1 M h6
    obtain ⟨h7, h8⟩ := rst_mem_hSys hμ hL
    have hsub : ∀ {A}, A ⊆ L → A ∈ (omega : V) → Vs A ⊆ Vs L := fun hA hA' =>
      Vs_mono (isOrd_of_mem_omega hA') hLo hA
    refine ⟨_, (mem_sep).2 ⟨h7, rst_subset⟩, (mem_app_piF h7).2
      ⟨opair_mem_prod.2 ⟨hs, hf.app_mem hs⟩,
      ?_, ⟨μ, hμ, rst_subset⟩, fun μ' hμ' h9 => ?_⟩⟩
    · rw [pfst_opair, h8]
      refine mem_Vs'.2 ⟨K, (mem_bigU).2 ⟨_, mem_inter.2 ⟨hz, hsub h6 hM _ (h4 _ (by simp))⟩, ?_⟩,
        h3⟩
      rw [(isFn_lam _).dom_eq]; exact mem_succ.2 (.inr rfl)
    · rw [pfst_opair, psnd_opair]
      refine h1 μ' μ hμ' hμ fun u hu => ?_
      have hu' := fins_subset hd u hu
      have hu2 : u ∈ FinSeq (funcs k omega) ∩ Vs L := mem_inter.2 ⟨hu', hsub h5 hN _ (h2 u hu)⟩
      have h10 : opair u (app μ u) ∈ rst μ (FinSeq (funcs k omega) ∩ Vs L) := mem_rst_iff.2
        ⟨((mem_HSys.1 hμ).1.opair_mem_iff hu').2 rfl, u, hu2, _, rfl⟩
      exact (((mem_HSys.1 hμ').1.opair_mem_iff hu').1 (h9 _ h10)).symm

theorem isGoodF_piF : IsGoodF k κ Y n β Z (piF k κ Y n Z E) :=
  ⟨(isFn_lam _).isFunc fun _ hh => app_piF_mem hE hh, fun μ hμ => by
    rw [starF_piF hE hk hn hl hμ]; exact hE μ hμ⟩

end Good

end DerivedModel
