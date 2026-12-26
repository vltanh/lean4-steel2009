module

public import DerivedModel.Section8.Lemma8_3Coding
public import DerivedModel.Section8.Remark8_4Hull
public import SetModel.Determinacy.CodingStep
public import SetModel.Determinacy.ElementaryHulls
public import SetModel.SetTheory.LevyLevels
public import SetModel.SetTheory.WoodinEmbeddings
public import SetModel.SetTheory.ConstructibleChoice

/-!
# Reflection of `Σ₁` statements if `Θ` is regular for functions on the reals

* `InL.closed_induction`: a class that contains the ordinals, the hereditarily finite sets and the transitive
  closure of `{X}`, and is closed under uniformly definable functions, contains `L(X)`.
* `exists_isOD_of_inL_power`: every element of `L(P(ℝ))` is definable from a set of reals and ordinals.
* `exists_level_collapse`: a formula that holds in a level `L_ζ(X)` holds in a level `L_ζ(Y)` with `ζ < Θ`, where `Y` is
  the image of `X` in the collapse of a hull that is an image of the reals.
* `sigma1_reflection_of_bounded`: assume that the Wadge order is a prewellorder and that every function
  from the reals to `Θ` is bounded. A `Σ₁` formula that holds at a set `A` of reals and `P(ℝ)` in
  `L(P(ℝ))` holds at `A` and `P_β(ℝ)` in `L_α(P_β(ℝ))` for some `α, β < Θ`. The level is the collapse of
  a hull of `exists_hull_of_bounded` in a level of `L(P(ℝ))`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 12.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Definability from sets of reals in `L(P(ℝ))` -/

/-- The set `z` is definable from a set of reals and ordinals. -/
def ODSet (z : V) : Prop := ∃ C, C ⊆ Rl V ∧ IsOD C z

@[defn] protected theorem _root_.SetModel.DP.oDSet {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => ODSet (f c) := by unfold DerivedModel.ODSet; prove_def

namespace ODSet

theorem of_empty {z : V} (h : IsOD ∅ z) : ODSet z := ⟨∅, fun z hz => (notMem_empty z hz).elim, h⟩

theorem self {C : V} (hC : C ⊆ Rl V) : ODSet C := ⟨C, hC, .self C⟩

theorem real {x : V} (hx : x ∈ Rl V) : ODSet x :=
  ⟨upair x x, fun z hz => by rwa [show z = x by simpa using hz], by
    have h := (IsOD.self (upair x x)).sUnion
    rwa [show sUnion (upair x x) = x from
      SetModel.ext fun z => by simp [mem_sUnion] ] at h⟩

/-- Two sets of reals are definable from one set of reals. -/
theorem exists_join {C D : V} (hC : C ⊆ Rl V) (hD : D ⊆ Rl V) :
    ∃ E, E ⊆ Rl V ∧ IsOD E C ∧ IsOD E D := by
  have h0 := empty_mem_omega (V := V)
  have h1 := succ_mem_omega h0
  let E : V := sep (Rl V) fun w => (tg w = ∅ ∧ odd w ∈ C) ∨ (tg w = succ ∅ ∧ odd w ∈ D)
  have hE : ∀ w, w ∈ E ↔ w ∈ Rl V ∧ ((tg w = ∅ ∧ odd w ∈ C) ∨ (tg w = succ ∅ ∧ odd w ∈ D)) :=
    fun w => mem_sep
  refine ⟨E, fun w hw => ((hE w).1 hw).1, ?_, ?_⟩
  · rw [show C = sep (Rl V) fun x => mk ∅ x ∈ E from SetModel.ext fun x => by
      rw [mem_sep, hE]
      refine ⟨fun hx => ⟨hC x hx, mk_mem h0 (hC x hx), .inl ?_⟩, ?_⟩
      · rw [tg_mk h0 (hC x hx), odd_mk h0 (hC x hx)]; exact ⟨rfl, hx⟩
      · rintro ⟨hx, -, h | h⟩
        · rw [odd_mk h0 hx] at h; exact h.2
        · rw [tg_mk h0 hx] at h; exact (succ_ne_empty _ h.1.symm).elim]
    exact IsOD.op₁ (F := fun A E => sep (Rl A) fun x => mk ∅ x ∈ E) (by prove_up) (.self E)
  · rw [show D = sep (Rl V) fun x => mk (succ ∅) x ∈ E from SetModel.ext fun x => by
      rw [mem_sep, hE]
      refine ⟨fun hx => ⟨hD x hx, mk_mem h1 (hD x hx), .inr ?_⟩, ?_⟩
      · rw [tg_mk h1 (hD x hx), odd_mk h1 (hD x hx)]; exact ⟨rfl, hx⟩
      · rintro ⟨hx, -, h | h⟩
        · rw [tg_mk h1 hx] at h; exact (succ_ne_empty _ h.1).elim
        · rw [odd_mk h1 hx] at h; exact h.2]
    exact IsOD.op₁ (F := fun A E => sep (Rl A) fun x => mk (succ ∅) x ∈ E) (by prove_up) (.self E)

/-- One set of reals serves for finitely many sets. -/
theorem exists_common : ∀ {k : ℕ} {c : Fin k → V}, (∀ i, ODSet (c i)) →
    ∃ C, C ⊆ Rl V ∧ ∀ i, IsOD C (c i)
  | 0, _, _ => ⟨∅, fun z hz => (notMem_empty z hz).elim, fun i => i.elim0⟩
  | k + 1, c, h => by
      obtain ⟨C, hC, h1⟩ := exists_common (c := Fin.init c) fun i => h i.castSucc
      obtain ⟨D, hD, h2⟩ := h (Fin.last k)
      obtain ⟨E, hE, h3, h4⟩ := exists_join hC hD
      exact ⟨E, hE, Fin.lastCases (h4.trans h2) fun i => h3.trans (h1 i)⟩

/-- Closure under uniformly definable functions. -/
theorem of_UT {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → V}
    (hc : ∀ i, ODSet (c i)) : ODSet (f ⟨V⟩ c) :=
  let ⟨C, hC, h⟩ := exists_common hc; ⟨C, hC, .of_UT hf h⟩

end ODSet

/-- Let `D` be a class that is closed under uniformly definable functions and contains the ordinals and the
hereditarily finite sets. If `D` contains the transitive closure of `{X}`, then it contains `L(X)`. -/
theorem _root_.SetModel.InL.closed_induction {X : V} {D : V → Prop}
    (hf : ∀ {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A}, UT f → ∀ {c : Fin k → V},
      (∀ i, D (c i)) → D (f ⟨V⟩ c)) (ho : ∀ α, IsOrd α → D α) (hω : ∀ z, z ∈ Vs (omega : V) → D z)
    (hX : ∀ z, z ∈ tc (upair X X) → D z) {z : V} (h : InL X z)
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) : D z := by
  have hD' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => D (f c) := fun hf => DP.comp₁ hD hf
  have hs : ∀ {M s : V}, (∀ x, x ∈ M → D x) → s ∈ FinSeq M → D s := fun hM hs =>
    FinSeq_induction (Q := D) (ho _ isOrd_empty) (fun s x hx ih => by
      have h1 := hf (f := fun _ (d : Fin 2 → _) => snoc (d 0) (d 1)) (by prove_up) (c := ![s, x])
        fun i => by fin_cases i <;> [exact ih; exact hM x hx]
      exact h1) hs
  have hX0 : D X := hX X (subset_tc _ _ (by simp))
  obtain ⟨α, hα, hz⟩ := h
  refine IsOrd.induction (P := fun α => ∀ z, z ∈ Lv X α → D z) (fun α hα ih z hz => ?_) hα
    (by prove_def) z hz
  rcases mem_Lv.1 hz with hz | ⟨β, hβ, hz⟩
  · exact hX z hz
  · obtain ⟨hzM, c, hc, s, hs', h1⟩ := mem_PDef.1 hz
    have h2 : z = sep (Lv X β) fun x => snoc s x ∈ Sat (Lv X β) c := SetModel.ext fun x => by
      rw [mem_sep]
      exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩
    rw [h2]
    refine hf (f := fun _ d =>
      sep (Lv (d 0) (d 1)) fun x => snoc (d 2) x ∈ Sat (Lv (d 0) (d 1)) (d 3)) (by prove_up)
      (c := ![X, β, s, c]) fun i => ?_
    fin_cases i
    · exact hX0
    · exact ho _ (hα.mem hβ)
    · exact hs (ih β hβ) hs'
    · exact hω _ hc

/-- **Every element of `L(P(ℝ))` is definable from a set of reals and ordinals.** -/
theorem exists_isOD_of_inL_power {z : V} (h : InL (power (Rl V)) z) : ODSet z := by
  have hX : ODSet (power (Rl V)) :=
    .of_empty (IsOD.of_UT (f := fun A (_ : Fin 0 → A) => power (Rl A)) (by prove_up)
      (c := Fin.elim0) fun i => i.elim0)
  refine InL.closed_induction (D := ODSet) (fun hf _ hc => .of_UT hf hc) (fun α hα => .of_empty (.ord hα))
    (fun z hz => .of_empty (.of_mem_Vs_omega hz)) (fun z hz => ?_) h
  let T : V := upair (power (Rl V)) (power (Rl V)) ∪ (power (Rl V) ∪ (Rl V ∪ Vs omega))
  have hT : ∀ z, z ∈ T ↔ z = power (Rl V) ∨ z ⊆ Rl V ∨ z ∈ Rl V ∨ z ∈ Vs (omega : V) :=
    fun z => by simp only [T, mem_union, mem_upair, or_self, mem_power]
  have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_)
    (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
  · rcases (hT z).1 h1 with rfl | h | h | h
    · exact hX
    · exact .self h
    · exact .real h
    · exact .of_empty (.of_mem_Vs_omega h)
  · rw [hT] at hy ⊢
    rcases hy with rfl | hy | hy | hy
    · exact .inr (.inl (mem_power.1 hw))
    · exact .inr (.inr (.inl (hy w hw)))
    · exact .inr (.inr (.inr (Rl_subset_Vs_omega hy w hw)))
    · exact .inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))

/-! ### `Σ₁` formulas in large transitive sets -/

/-- A `Σ₁` formula that is true is true in all transitive sets that contain a certain element. -/
theorem _root_.SetModel.IsSigma1.exists_rIn {φ : L.BoundedFormula Empty n} (hφ : IsSigma1 φ) :
    ∀ c : Fin n → V, φ.Realize Empty.elim c →
      ∃ t, ∀ N, IsTrans N → (∀ i, c i ∈ N) → t ∈ N → RIn N φ c := by
  induction hφ with
  | delta0 h => exact fun c hc => ⟨∅, fun N hN h1 _ => (rIn_iff_of_delta0 hN h h1).2 hc⟩
  | ex _ ih =>
    intro c hc
    obtain ⟨x, hx⟩ := BoundedFormula.realize_ex.1 hc
    obtain ⟨t, ht⟩ := ih _ hx
    refine ⟨upair x t, fun N hN h1 h2 => ?_⟩
    have hxN := hN _ h2 x (by simp)
    exact rIn_ex.2 ⟨x, hxN, ht N hN (Fin.lastCases (by simpa using hxN) fun i => by simpa using h1 i)
      (hN _ h2 t (by simp))⟩

/-- The statement that `φ` holds at `a` and `p` in the level `L_γ(p)`, as a relation of `a`, `p`, `γ`. -/
theorem s1_level (φ : L.BoundedFormula Empty 2) : S1.{u} fun A (c : Fin 3 → A) =>
    IsOrd (c 2) ∧ RIn (Lv (c 1) (c 2)) φ ![c 0, c 1] := by
  have h1 : D1 fun A (c : Fin 3 → A) => RIn (Lv (c 1) (c 2)) φ fun i =>
      (![fun _ c => c 0, fun _ c => c 1] : Fin 2 → ∀ A : ZModel.{u}, (Fin 3 → A) → A) i A c :=
    D1.rIn φ (by prove_s1) fun i => by
      fin_cases i
      · exact S1T.var 0
      · exact S1T.var 1
  have h2 : D1 fun A (c : Fin 3 → A) => RIn (Lv (c 1) (c 2)) φ ![c 0, c 1] :=
    h1.congr fun A c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  exact (D1.and (D1.isOrd (f := fun _ c => c 2) (S1T.var 2)) h2).1

/-! ### The reflection -/

section Main

variable {A θ : V}

/-- Finitely many elements of `L(X)` are in one level. -/
theorem _root_.SetModel.InL.exists_level_of_fin {X : V} : ∀ {k : ℕ} (c : Fin k → V), (∀ i, InL X (c i)) →
    ∃ γ, IsOrd γ ∧ ∀ i, c i ∈ Lv X γ
  | 0, _, _ => ⟨∅, isOrd_empty, fun i => i.elim0⟩
  | k + 1, c, h => by
    obtain ⟨α, hα, h1⟩ := exists_level_of_fin (fun i : Fin k => c i.castSucc) fun i => h _
    obtain ⟨β, hβ, h2⟩ := h (Fin.last k)
    exact ⟨α ∪ β, hα.union hβ, Fin.lastCases (Lv_mono (fun z hz => mem_union.2 (.inr hz)) _ h2)
      fun i => Lv_mono (fun z hz => mem_union.2 (.inl hz)) _ (h1 i)⟩

/-- **The collapse of a hull of a level.** Let a level `L_ζ(X)` satisfy `χ` at `A` and `X`. Then there are a transitive
set `N ⊆ L(X)`, which contains `A`, `X` and a given element `E` of `L(X)`, and `γ ∈ N` as follows. If `H ⊆ N` is an image
of the reals that contains `A`, `X` and `γ` and satisfies the same formulas as `N`, and `Y` is the image of `X` in the
collapse of `H`, then `L_ζ(Y)` satisfies `χ` at the images of `A` and `X` for some `ζ < Θ`. -/
theorem exists_level_collapse {X A E : V} {χ : L.BoundedFormula Empty 2} (hA : InL X A) (hE : InL X E)
    (h : ∃ ζ, IsOrd ζ ∧ RIn (Lv X ζ) χ ![A, X]) :
    ∃ N γ : V, IsTrans N ∧ (∀ y : V, y ∈ N → InL X y) ∧ A ∈ N ∧ X ∈ N ∧ E ∈ N ∧ γ ∈ N ∧
      ∀ θ : V, IsTheta θ → ∀ H : V, H ⊆ N → IsImR H →
        (∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq H → (s ∈ Sat H c ↔ s ∈ Sat N c)) → A ∈ H → X ∈ H → γ ∈ H →
          ∃ ζ, ζ ∈ θ ∧ RIn (Lv (col H X) ζ) χ ![col H A, col H X] := by
  let e := InL.emb X
  have hL := InL.forall_base X
  obtain ⟨a, ha⟩ : ∃ a, e a = A := ⟨⟨A, hA⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, e b = E := ⟨⟨E, hE⟩, rfl⟩
  obtain ⟨γ, hγ, h1⟩ : ∃ γ, IsOrd γ ∧ RIn (Lv (InL.base X) γ) χ ![a, InL.base X] := by
    obtain ⟨ζ, hζ, h1⟩ := h
    obtain ⟨γ, rfl⟩ := InL.exists_ord X hζ
    refine ⟨γ, e.isOrd_iff.1 hζ, (e.rIn_iff χ _).1 ?_⟩
    rw [e.map_Lv]
    change RIn (Lv X (e γ)) χ _
    convert h1 using 1
    funext i; fin_cases i <;> [exact ha; rfl]
  -- a level `N` in which this is expressed by a formula `ψ`
  obtain ⟨ψ, -, -, hψ, hψ'⟩ := (s1_level χ).exists_rIn
  obtain ⟨t, ht⟩ := hψ' ⟨classSub (InL X)⟩ ![a, InL.base X, γ] ⟨hγ, h1⟩
  obtain ⟨ν, hν, h3⟩ := InL.exists_level_of_fin (X := InL.base X) ![a, InL.base X, γ, t, b] fun i => hL _
  have h4 := ht _ (isTrans_Lv (InL.base X) ν)
    (fun i => by fin_cases i <;> [exact h3 0; exact h3 1; exact h3 2]) (h3 3)
  obtain ⟨N, hNe⟩ : ∃ N : V, N = Lv X (e ν) := ⟨_, rfl⟩
  have he : e (Lv (InL.base X) ν) = N := by rw [EndEmb.map_Lv, hNe]; rfl
  have hN : IsTrans N := hNe ▸ isTrans_Lv _ _
  have h5 : RIn N ψ ![A, X, e γ] := by
    have h6 := (e.rIn_iff ψ _).2 h4
    rw [he] at h6
    convert h6 using 1
    funext i; fin_cases i <;> [exact ha.symm; rfl; rfl]
  have hm : ∀ {x : classSub (InL X)}, x ∈ Lv (InL.base X) ν → e x ∈ N :=
    fun {x} hx => by rw [← he]; exact e.mem_iff.2 hx
  refine ⟨N, e γ, hN, fun y hy => ⟨e ν, e.isOrd_iff.2 hν, hNe ▸ hy⟩, ha ▸ hm (h3 0), hm (h3 1), hb ▸ hm (h3 4),
    hm (h3 2), fun θ hθ H hHN hHI hS hAH hXH hγH => ?_⟩
  -- the collapse
  have h6 : RIn (clp H) ψ ![col H A, col H X, col H (e γ)] := by
    have h7 := ((TV.of_sat hHN hHI.nonempty hS).rIn hN ψ (c := ![A, X, e γ])
      fun i => by fin_cases i <;> [exact hAH; exact hXH; exact hγH]).2 h5
    convert h7 using 1
    funext i; fin_cases i <;> rfl
  have hc : ∀ {x}, x ∈ H → col H x ∈ clp H := fun hx => mem_clp.2 ⟨_, hx, rfl⟩
  obtain ⟨h7, h8⟩ := hψ ⟨V⟩ (clp H) ![col H A, col H X, col H (e γ)] (isTrans_clp H)
    (fun i => by fin_cases i <;> [exact hc hAH; exact hc hXH; exact hc hγH]) h6
  have hcI : IsImR (clp H) := hHI.image (F := col H) (fun z hz => mem_clp.2 ⟨z, hz, rfl⟩)
    fun y hy => let ⟨z, hz, h⟩ := mem_clp.1 hy; ⟨z, hz, h.symm⟩
  refine ⟨col H (e γ), (hθ.2 _).2 ⟨h7, ?_⟩, h8⟩
  by_cases h9 : col H (e γ) = ∅
  · exact .inl h9
  · exact .inr (hcI.of_subset (isTrans_clp H _ (hc hγH)) (nonempty_iff.1 h9))

/-- **Reflection of `Σ₁` statements if `Θ` is regular for functions on the reals.** If the Wadge order is
a prewellorder and every function from the reals to `Θ` is bounded, then a `Σ₁` formula that holds at a
set `A` of reals and `P(ℝ)` in `L(P(ℝ))` holds at `A` and `P` in `L_α(P)`, where `α < Θ` and `P` is the
set of the sets of reals of rank less than some `β < Θ`. -/
theorem sigma1_reflection_of_bounded (hW : IsWadgeWo V) (hθ : IsTheta θ)
    (hb : ∀ h, IsFunc h (Rl V) θ → ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl V → app h x ∈ β) (hA : A ⊆ Rl V)
    {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ)
    (h : ∃ a p : classSub (InL (power (Rl V))), (a : V) = A ∧ (p : V) = power (Rl V) ∧
      φ.Realize Empty.elim ![a, p]) :
    ∃ α P, α ∈ θ ∧ P ⊆ power (Rl V) ∧ P ≠ power (Rl V) ∧
      (∀ B C, C ∈ P → B ⊆ Rl V → WLe B C → B ∈ P) ∧ A ∈ P ∧ RIn (Lv P α) φ ![A, P] := by
  obtain ⟨a, p, rfl, hp, h⟩ := h
  obtain rfl : p = InL.base (power (Rl V)) := Subtype.ext hp
  let e := InL.emb (power (Rl V))
  have hL := InL.forall_base (power (Rl V))
  -- a level `L_γ(P(ℝ))` in which the formula holds
  obtain ⟨t, ht⟩ := hφ.exists_rIn _ h
  obtain ⟨γ, hγ, h1⟩ := InL.exists_level_of_fin ![a, InL.base (power (Rl V)), t] fun i => hL _
  have h2 := (e.rIn_iff φ _).2 (ht (Lv (InL.base (power (Rl V))) γ) (isTrans_Lv _ _)
    (fun i => by fin_cases i <;> [exact h1 0; exact h1 1]) (h1 2))
  obtain ⟨N, δ, hN, hNL, haN, hYN, hωN, hδN, h3⟩ := exists_level_collapse (E := Vs omega) (χ := φ) a.property
    (e.map_Vs_omega ▸ (Vs omega : classSub (InL (power (Rl V)))).property) ⟨e γ, e.isOrd_iff.2 hγ, by
      rw [e.map_Lv] at h2
      change RIn (Lv (power (Rl V)) (e γ)) φ _ at h2
      convert h2 using 1
      funext i; fin_cases i <;> rfl⟩
  have hRN : Rl V ∈ N := hN _ hYN _ (mem_power.2 (Subset.refl _))
  -- the hull
  let D : V := (Vs omega ∪ Rl V) ∪ (upair (a : V) (power (Rl V)) ∪ upair δ δ)
  have hD : ∀ z, z ∈ D ↔ (z ∈ Vs (omega : V) ∨ z ∈ Rl V) ∨ (z = a ∨ z = power (Rl V)) ∨ z = δ :=
    fun z => by simp only [D, mem_union, mem_upair, or_self]
  obtain ⟨β, H, hβ, hDH, hHN, hHI, hHr, hS⟩ := exists_hull_of_bounded (P := D) hW hθ hb
    (fun x hx => exists_isOD_of_inL_power (hNL x hx))
    ((isImR_Vs_omega.union isImR_Rl).union ((isImR_upair _ _).union (isImR_singleton _)))
    (fun z hz => by
      rcases (hD z).1 hz with (h | h) | (rfl | rfl) | rfl
      exacts [hN _ hωN z h, hN _ hRN z h, haN, hYN, hδN]) (hN _ hYN)
    (hN _ hωN _ (ord_mem_Vs isLim_omega empty_mem_omega))
  have haH : (a : V) ∈ H := hDH _ ((hD _).2 (.inr (.inl (.inl rfl))))
  obtain ⟨α, hα, h4⟩ := h3 θ hθ H hHN hHI hS haH (hDH _ ((hD _).2 (.inr (.inl (.inr rfl)))))
    (hDH _ ((hD _).2 (.inr (.inr rfl))))
  have hTH : Vs (omega : V) ∪ Rl V ⊆ H := fun z hz => hDH _ ((hD _).2 (.inl (mem_union.1 hz)))
  have hcol : ∀ B, B ⊆ Rl V → col H B = B := fun B hB =>
    col_eq_self isTrans_HF_union_Rl hTH fun z hz => mem_union.2 (.inr (hB z hz))
  let P : V := sep (power (Rl V)) fun B => wr B ∈ β
  have hP : ∀ B, B ∈ P ↔ B ⊆ Rl V ∧ wr B ∈ β := fun B => by rw [mem_sep, mem_power]
  have hcY : col H (power (Rl V)) = P := SetModel.ext fun z => by
    rw [mem_col, hP]
    constructor
    · rintro ⟨B, hB, hBH, rfl⟩
      rw [mem_power] at hB
      rw [hcol B hB]; exact ⟨hB, (hHr B hB).1 hBH⟩
    · rintro ⟨h6, h7⟩
      exact ⟨z, mem_power.2 h6, (hHr z h6).2 h7, (hcol z h6).symm⟩
  rw [hcY, hcol _ hA] at h4
  refine ⟨α, P, hα, fun B hB => mem_power.2 ((hP B).1 hB).1, fun h9 => ?_,
    fun B C hC hB hBC => (hP B).2 ⟨hB, ?_⟩, (hP _).2 ⟨hA, (hHr _ hA).1 haH⟩, h4⟩
  · obtain ⟨B, hB, rfl⟩ := (hW.range_wr hθ).1 hβ
    exact mem_irrefl _ ((hP B).1 (h9 ▸ mem_power.2 hB)).2
  · exact (isOrd_wr B).mem_of_subset_of_mem (hθ.1.mem hβ)
      ((hW.wr_subset_iff hB ((hP C).1 hC).1).2 hBC) ((hP C).1 hC).2

end Main

end DerivedModel
