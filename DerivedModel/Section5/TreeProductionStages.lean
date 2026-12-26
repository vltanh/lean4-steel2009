module

public import DerivedModel.Section5.TreeProductionReflect
public import SetModel.HODWoodin.BoundedWoodin

/-!
# Stages that are `Σ_m`-elementary in the universe

* `IsStages m D`: the class `D` of limit ordinals is definable, closed and unbounded, and
  `V_Θ ≺_{Σ_m} V` for `Θ` in `D`. `exists_isStages`: there is such a class for every `m`.
* `exists_sigmaHull`: let `μ < δ` be cardinals, `δ` inaccessible. There are a transitive set
  `M ∈ V_δ` that contains `H_μ` and a `Σ_m`-elementary embedding `σ : M → V` that is the identity on
  `H_μ` and has a given set in its range.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Stages

variable {V : Type u} [L.Structure V] [IsZF V] {m : ℕ} {D : V → Prop}

/-- Induction on the `Σ_{m+1}` formulas. -/
theorem IsSigmaF.succ_induction {m : ℕ} {C : ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop}
    (h1 : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), IsSigmaF m φ → C φ.not)
    (h2 : ∀ {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)), C φ → C φ.ex) {k : ℕ}
    {φ : L.BoundedFormula Empty k} (h : IsSigmaF (m + 1) φ) : C φ := by
  generalize hn : m + 1 = n at h
  induction h with
  | zero _ => omega
  | neg h _ => obtain rfl := Nat.succ.inj hn; exact h1 _ h
  | ex _ ih => exact h2 _ (ih hn)

/-- The class `D` is a definable closed unbounded class of limit ordinals `Θ` with
`V_Θ ≺_{Σ_m} V`. -/
structure IsStages (m : ℕ) (D : V → Prop) : Prop where
  dp : DP fun c : Fin 1 → V => D (c 0)
  lim : ∀ Θ, D Θ → IsLim Θ
  refl : ∀ Θ, D Θ → ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), IsSigmaF m φ → Reflects φ Θ
  closed : ∀ Θ, IsLim Θ → (∀ α, α ∈ Θ → ∃ Λ, Λ ∈ Θ ∧ α ∈ Λ ∧ D Λ) → D Θ
  unbdd : ∀ α, IsOrd α → ∃ Λ, α ∈ Λ ∧ D Λ

/-- The `Σ_{m+1}` formulas are preserved from `V_Λ` to `V_Θ`. -/
theorem IsStages.rIn_up (h : IsStages m D) {Λ Θ : V} (hΛ : D Λ) (hΘ : D Θ) (hs : Λ ⊆ Θ) {k : ℕ}
    {φ : L.BoundedFormula Empty k} (hφ : IsSigmaF (m + 1) φ) : ∀ c : Fin k → V, (∀ i, c i ∈ Vs Λ) →
      RIn (Vs Λ) φ c → RIn (Vs Θ) φ c := by
  have hV : Vs Λ ⊆ Vs Θ := Vs_mono (h.lim _ hΛ).1 (h.lim _ hΘ).1 hs
  refine IsSigmaF.succ_induction (C := fun φ => ∀ c, (∀ i, c i ∈ Vs Λ) → RIn (Vs Λ) φ c →
    RIn (Vs Θ) φ c) (fun φ hφ c hc h1 h2 => h1 ?_) (fun φ ih c hc h1 => ?_) hφ
  · exact (h.refl _ hΛ φ hφ c hc).2 ((h.refl _ hΘ φ hφ c fun i => hV _ (hc i)).1 h2)
  · obtain ⟨x, hx, h2⟩ := rIn_ex.1 h1
    exact rIn_ex.2 ⟨x, hV _ hx, ih _ (Fin.lastCases (by simpa using hx) fun i => by
      simpa using hc i) h2⟩

/-- The `Σ_{m+1}` formulas are preserved from `V_Λ` to the universe. -/
theorem IsStages.realize_up (h : IsStages m D) {Λ : V} (hΛ : D Λ) {k : ℕ}
    {φ : L.BoundedFormula Empty k} (hφ : IsSigmaF (m + 1) φ) : ∀ c : Fin k → V, (∀ i, c i ∈ Vs Λ) →
      RIn (Vs Λ) φ c → φ.Realize Empty.elim c := by
  refine IsSigmaF.succ_induction (C := fun φ => ∀ c, (∀ i, c i ∈ Vs Λ) → RIn (Vs Λ) φ c →
    φ.Realize Empty.elim c) (fun φ hφ c hc h1 => ?_) (fun φ ih c hc h1 => ?_) hφ
  · rw [BoundedFormula.realize_not]
    exact fun h2 => h1 ((h.refl _ hΛ φ hφ c hc).2 h2)
  · obtain ⟨x, hx, h2⟩ := rIn_ex.1 h1
    exact BoundedFormula.realize_ex.2 ⟨x, ih _ (Fin.lastCases (by simpa using hx) fun i => by
      simpa using hc i) h2⟩

/-- A `Σ_{m+1}` formula that is true in the universe is true in the sufficiently large stages. -/
theorem IsStages.exists_bound (h : IsStages m D) {k : ℕ} {φ : L.BoundedFormula Empty k}
    (hφ : IsSigmaF (m + 1) φ) : ∀ c : Fin k → V, φ.Realize Empty.elim c → ∃ β, IsOrd β ∧
      ∀ Λ, D Λ → β ∈ Λ → (∀ i, c i ∈ Vs Λ) → RIn (Vs Λ) φ c := by
  refine IsSigmaF.succ_induction (C := fun φ => ∀ c, φ.Realize Empty.elim c → ∃ β, IsOrd β ∧
    ∀ Λ, D Λ → β ∈ Λ → (∀ i, c i ∈ Vs Λ) → RIn (Vs Λ) φ c) (fun φ hφ c h1 => ?_)
      (fun φ ih c h1 => ?_) hφ
  · exact ⟨∅, isOrd_empty, fun Λ hΛ _ hc h2 =>
      BoundedFormula.realize_not.1 h1 ((h.refl _ hΛ φ hφ c hc).1 h2)⟩
  · obtain ⟨x, h2⟩ := BoundedFormula.realize_ex.1 h1
    obtain ⟨β, hβ, h3⟩ := ih _ h2
    refine ⟨β ∪ rk x, hβ.union (isOrd_rk x), fun Λ hΛ hβΛ hc => ?_⟩
    have hO := (h.lim _ hΛ).1
    have hx : x ∈ Vs Λ := (mem_Vs hO).2 ((isOrd_rk x).mem_of_subset_of_mem hO
      (fun z hz => mem_union.2 (.inr hz)) hβΛ)
    exact rIn_ex.2 ⟨x, hx, h3 Λ hΛ (hβ.mem_of_subset_of_mem hO (fun z hz => mem_union.2 (.inl hz)) hβΛ)
      (Fin.lastCases (by simpa using hx) fun i => by simpa using hc i)⟩

/-- A finite sequence of elements of `V_Θ` is a sequence of elements of an earlier stage. -/
theorem exists_mem_FinSeq_Vs {Θ s : V} (hΘ : IsLim Θ) (hs : s ∈ FinSeq (Vs Θ)) :
    ∃ α, α ∈ Θ ∧ s ∈ FinSeq (Vs α) := by
  refine FinSeq_induction (M := Vs Θ) (Q := fun s => ∃ α, α ∈ Θ ∧ s ∈ FinSeq (Vs α))
    (by
      obtain ⟨α, hα⟩ := hΘ.2.1
      exact ⟨α, hα, empty_mem_FinSeq _⟩) (fun s x hx ⟨α, hα, h1⟩ => ?_) hs
  obtain ⟨β, hβ, h2⟩ := mem_Vs'.1 hx
  have h3 : succ β ∈ Θ := hΘ.2.2 _ hβ
  have h4 : x ∈ Vs (succ β) := by rw [Vs_succ (hΘ.1.mem hβ)]; exact mem_power.2 h2
  have hO := hΘ.1.mem hα
  have hO' := hΘ.1.mem h3
  refine ⟨α ∪ succ β, hΘ.1.union_mem hα h3, snoc_mem_FinSeq (FinSeq_mono (Vs_mono hO (hO.union hO')
    fun z hz => mem_union.2 (.inl hz)) _ h1) (Vs_mono hO' (hO.union hO')
      (fun z hz => mem_union.2 (.inr hz)) _ h4)⟩

/-- **Stages that are `Σ_m`-elementary in the universe.** For every `m` there is a definable closed
unbounded class of ordinals `Θ` with `V_Θ ≺_{Σ_m} V`. The class for `m + 1` consists of the closure
points of the class `D` for `m`: a formula that is true of elements of `V_Θ` in a stage of `D` is
true in a stage of `D` below `Θ`. -/
theorem exists_isStages : ∀ m : ℕ, ∃ D : V → Prop, IsStages m D
  | 0 => ⟨IsLim, by prove_def, fun _ h => h, fun Θ hΘ {k} φ hφ c hc => by
      cases hφ with
      | zero h => exact rIn_iff_of_delta0 (isTrans_Vs hΘ.1) h hc,
      fun _ h _ => h, fun α hα => by
        obtain ⟨Λ, h1, h2, -⟩ := exists_closed_stage isReg_omega hα (G := fun x => x) (.var 0)
          fun _ h => h
        exact ⟨Λ, h2, h1⟩⟩
  | m + 1 => by
    obtain ⟨D, h⟩ := exists_isStages m
    have hD : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => D (f c) := fun hf => DP.comp₁ h.dp hf
    refine ⟨fun Θ => IsLim Θ ∧ (∀ α, α ∈ Θ → ∃ Λ, Λ ∈ Θ ∧ α ∈ Λ ∧ D Λ) ∧ ∀ d, d ∈ Vs (omega : V) →
      ∀ s, s ∈ FinSeq (Vs Θ) → (∃ Λ, D Λ ∧ s ∈ Sat (Vs Λ) d) → ∃ Λ, Λ ∈ Θ ∧ D Λ ∧ s ∈ Sat (Vs Λ) d,
        by prove_def, fun _ h => h.1, fun Θ hΘ {k} φ hφ c hc => ?_, fun Θ hΘ h1 => ?_, fun α hα => ?_⟩
    · have hDΘ := h.closed Θ hΘ.1 hΘ.2.1
      refine ⟨h.realize_up hDΘ hφ c hc, fun h1 => ?_⟩
      obtain ⟨β, hβ, h2⟩ := h.exists_bound hφ c h1
      obtain ⟨Λ, hΛ, hDΛ⟩ := h.unbdd (β ∪ Θ) (hβ.union hΘ.1.1)
      have hO := (h.lim _ hDΛ).1
      have hV : Vs Θ ⊆ Vs Λ := Vs_mono hΘ.1.1 hO fun z hz => hO.1 _ hΛ z (mem_union.2 (.inr hz))
      have h3 := h2 Λ hDΛ (hβ.mem_of_subset_of_mem hO (fun z hz => mem_union.2 (.inl hz)) hΛ)
        fun i => hV _ (hc i)
      obtain ⟨Λ', hΛ', hDΛ', h4⟩ := hΘ.2.2 (code φ) (code_mem_Vs φ) _ (sq_mem_FinSeq hc)
        ⟨Λ, hDΛ, (sq_mem_Sat φ fun i => hV _ (hc i)).2 h3⟩
      have h5 : ∀ i, c i ∈ Vs Λ' := fun i => by
        obtain ⟨n, hn, h6⟩ := mem_FinSeq.1 (Sat_subset _ _ _ h4)
        have h7 := (isFunc_sq hc).dom_eq
        rw [h6.dom_eq] at h7
        rw [← app_sq hc i]
        exact h6.app_mem (h7 ▸ num_mem_num i.isLt)
      exact h.rIn_up hDΛ' hDΘ (hΘ.1.1.1 _ hΛ') hφ c h5 ((sq_mem_Sat φ h5).1 h4)
    · refine ⟨hΘ, fun α hα => ?_, fun d hd s hs hE => ?_⟩
      · obtain ⟨Λ, h2, h3, h4⟩ := h1 α hα
        exact ⟨Λ, h2, h3, h.closed Λ h4.1 h4.2.1⟩
      · obtain ⟨α, hα, h2⟩ := exists_mem_FinSeq_Vs hΘ hs
        obtain ⟨Λ, h3, h4, h5⟩ := h1 α hα
        obtain ⟨Λ', h6, h7, h8⟩ := h5.2.2 d hd s (FinSeq_mono (Vs_mono (hΘ.1.mem hα) h5.1.1
          (h5.1.1.1 _ h4)) _ h2) hE
        exact ⟨Λ', hΘ.1.trans h6 h3, h7, h8⟩
    · let G : V → V := fun β => lst (fun Λ => β ∈ Λ ∧ D Λ) ∪
        bigU (prod (Vs omega) (FinSeq (Vs β))) fun p => lst fun Λ => D Λ ∧ psnd p ∈ Sat (Vs Λ) (pfst p)
      have hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def
      have hGo : ∀ β, IsOrd (G β) := fun β => (isOrd_lst _).union (isOrd_sUnion fun α hα => by
        obtain ⟨p, -, rfl⟩ := (mem_repl).1 hα
        exact isOrd_lst _)
      obtain ⟨Θ, hΘ, hαΘ, h1, -⟩ := exists_closed_stage isReg_omega hα hG fun β _ => hGo β
      refine ⟨Θ, hαΘ, hΘ, fun β hβ => ?_, fun d hd s hs ⟨Λ, hΛ, h2⟩ => ?_⟩
      · obtain ⟨Λ, h2, h3⟩ := h.unbdd β (hΘ.1.mem hβ)
        obtain ⟨h4, h5, -⟩ := lst_spec (P := fun Λ => β ∈ Λ ∧ D Λ) (h.lim _ h3).1 ⟨h2, h3⟩
        exact ⟨_, h4.mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inl hz)) (h1 β hβ), h5⟩
      · obtain ⟨β, hβ, h3⟩ := exists_mem_FinSeq_Vs hΘ hs
        have h7 : DP fun c : Fin 1 → V => D (c 0) ∧ s ∈ Sat (Vs (c 0)) d := by prove_def
        obtain ⟨h4, h5, -⟩ := lst_spec (P := fun Λ => D Λ ∧ s ∈ Sat (Vs Λ) d) (h.lim _ hΛ).1 ⟨hΛ, h2⟩ h7
        refine ⟨_, h4.mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inr ?_)) (h1 β hβ), h5⟩
        refine (mem_bigU (by prove_def)).2 ⟨opair d s, opair_mem_prod.2 ⟨hd, h3⟩, ?_⟩
        simpa using hz

end Stages

section Hull

/-- **Hulls.** The trace of an elementary submodel `X` of an algebra on an element `N` of `X` is an
elementary submodel of `N`. -/
theorem _root_.SetModel.IsElem.elemSub {V : Type u} [L.Structure V] [IsZF V] {B g c X N : V}
    (hB : IsAlg B g c) (hX : IsElem B g c X) (hN : N ∈ X) : ElemSub (X ∩ N) N := by
  refine ⟨fun z hz => (mem_inter.1 hz).2, fun {k} φ => ?_⟩
  have hX' := isElem_iff.1 hX
  induction φ with
  | falsum => exact fun _ _ => Iff.rfl
  | equal _ _ => exact fun _ _ => Iff.rfl
  | rel _ _ => exact fun _ _ => Iff.rfl
  | imp φ ψ ih1 ih2 => exact fun d hd => imp_congr (ih1 d hd) (ih2 d hd)
  | @all k φ ih =>
    intro d hd
    have hs : ∀ x, x ∈ X ∩ N → ∀ i, (Fin.snoc d x : Fin (k + 1) → V) i ∈ X ∩ N := fun x hx =>
      Fin.lastCases (by simpa using hx) fun i => by simpa using hd i
    constructor
    · intro h x hx
      by_contra h1
      obtain ⟨v, hv, hv'⟩ := exists_tup_proj hB N k
      obtain ⟨u, hu, h2, h3⟩ := hX'.exists_mem hB
        (P := fun x u => u ∈ pfst x ∧ ¬ RIn (pfst x) φ (Fin.snoc (fun i => v i (psnd x)) u))
          (SkP.and hB (SkP.mem hB (SkF.snd hB .id) (SkF.fst hB (SkF.fst hB .id)))
            (SkP.not hB ((SkP.rIn hB φ (A := fun z => pfst (pfst z))
              (v := Fin.snoc (fun i z => v i (psnd (pfst z))) psnd) (SkF.fst hB (SkF.fst hB .id))
                fun i => by
              refine Fin.lastCases ?_ (fun i => ?_) i
              · simpa using SkF.snd hB .id
              · simpa using SkF.comp hB (hv i) (SkF.snd hB (SkF.fst hB .id))).congr fun z _ =>
                iff_of_eq (congrArg _ (funext fun i => by
                  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)))))
          (x := opair N (tup N d)) (hX'.opair _ _ hN (hX'.tup hN d fun i => (mem_inter.1 (hd i)).1))
            ⟨x, hB.trans _ (hX.1 _ hN) _ hx, by simpa using hx, by simpa only [pfst_opair, psnd_opair, hv'] using h1⟩
      simp only [pfst_opair, psnd_opair, hv'] at h2 h3
      have h4 := mem_inter.2 ⟨hu, h2⟩
      exact h3 ((ih _ (hs u h4)).1 (h u h4))
    · exact fun h x hx => (ih _ (hs x hx)).2 (h x (mem_inter.1 hx).2)

variable {V : Type u} [L.Structure V] [IsZFC V] {δ μ : V}

/-- The elements of `H_μ` belong to `V_μ`. -/
theorem InHk.mem_Vs (hμ : SmallCard μ) {x : V} (hx : InHk μ x) : x ∈ Vs μ :=
  mem_induction (P := fun x => InHk μ x → x ∈ Vs μ) (by unfold InHk; prove_def) (fun x ih hx =>
    hμ.mem_Vs (.mono (leC_of_subset (subset_tc x)) hx) fun y hy =>
      ih y hy (.mono (leC_of_subset (tc_mono (subset_tc x y hy))) hx)) x hx

/-- **Hulls of `Σ_m`-elementary stages.** Let `μ` be an ordinal below the inaccessible cardinal `δ`,
and `a` a set. There are a transitive set `M ∈ V_δ` with `V_μ ⊆ M` and a `Σ_m`-elementary embedding
`σ : M → V` that is the identity on `V_μ` and has `a` in its range: `M` is the collapse of a hull of
`V_μ ∪ {a}` in a stage `V_Θ ≺_{Σ_m} V`. -/
theorem exists_sigmaHull (hδ : IsInacc δ) (hμ : μ ∈ δ) (a : V) (m : ℕ) : ∃ M σ, IsTrans M ∧ M ∈ Vs δ ∧
    SigmaElem m M σ ∧ (∃ b, b ∈ M ∧ app σ b = a) ∧ ∀ x, x ∈ Vs μ → x ∈ M ∧ app σ x = x := by
  obtain ⟨D, hD⟩ := exists_isStages (V := V) m
  have hμO := hδ.1.1.1.mem hμ
  obtain ⟨Θ, hΘ, hDΘ⟩ := hD.unbdd (μ ∪ rk a) (hμO.union (isOrd_rk a))
  have hΘO := (hD.lim _ hDΘ).1
  have hμV : Vs μ ⊆ Vs Θ := Vs_mono hμO hΘO fun z hz => hΘO.1 _ hΘ z (mem_union.2 (.inl hz))
  have haΘ : a ∈ Vs Θ := (SetModel.mem_Vs hΘO).2 ((isOrd_rk a).mem_of_subset_of_mem hΘO
    (fun z hz => mem_union.2 (.inr hz)) hΘ)
  -- the hull
  obtain ⟨l, g, hl, hΘl, hB⟩ := exists_isAlg_mem (Vs Θ)
  let S : V := Vs μ ∪ upair a a
  have hSΘ : S ⊆ Vs Θ := fun z hz => by
    rcases mem_union.1 hz with h | h
    · exact hμV z h
    · rw [mem_upair, or_self] at h; exact h ▸ haΘ
  have haS : a ∈ S := mem_union.2 (.inr (by simp))
  have hX₀ := isElem_Hull hB (S := S) (fun z hz => hB.trans _ hΘl z (hSΘ z hz)) ⟨a, haS⟩
  have hsz : SizeLt (Hull (Vs l) g (Vs Θ) S) δ := sizeLt_Hull hδ.smallCard
    (hδ.smallCard.union (hδ.sizeLt_Vs hμ) (hδ.smallCard.singleton a))
  have hX := hX₀.elemSub hB (isElem_iff.1 hX₀).const
  have hSX : S ⊆ Hull (Vs l) g (Vs Θ) S ∩ Vs Θ := fun z hz =>
    mem_inter.2 ⟨subset_Hull z hz, hSΘ z hz⟩
  have hszX : SizeLt (Hull (Vs l) g (Vs Θ) S ∩ Vs Θ) δ :=
    .mono (leC_of_subset fun z hz => (mem_inter.1 hz).1) hsz
  generalize Hull (Vs l) g (Vs Θ) S ∩ Vs Θ = X at hX hSX hszX
  have hext := hX.isExt (isTrans_Vs hΘO)
  have hM : IsTrans (repl X (col X)) := fun x hx y hy => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hx
    obtain ⟨z, -, hz, rfl⟩ := mem_col.1 hy
    exact (mem_repl).2 ⟨z, hz, rfl⟩
  -- the inverse of the collapse
  obtain ⟨σ, hσ, hσ'⟩ := exists_fn (R := fun z y => ∀ w, w ∈ X → col X w = z → y = w)
    (repl X (col X)) fun z hz => by
      obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
      exact ⟨w, fun w' hw' h1 => (hext.col_inj hw' hw h1).symm⟩
  have hσc : ∀ w, w ∈ X → col X w ∈ repl X (col X) ∧ app σ (col X w) = w := fun w hw =>
    have h1 := (mem_repl (by prove_def)).2 ⟨_, hw, rfl⟩
    ⟨h1, hσ' _ h1 _ hw rfl⟩
  refine ⟨repl X (col X), σ, hM, hδ.mem_Vs_of_isTrans hM (SmallCard.repl (by prove_def) hszX),
    ⟨hσ, fun {k} φ hφ d hd => ?_⟩, ⟨_, hσc a (hSX a haS)⟩, fun x hx => ?_⟩
  · choose w hw hw' using fun i => (mem_repl).1 (hd i)
    obtain rfl : d = fun i => col X (w i) := funext hw'
    rw [rIn_col_iff hext φ hw, hX.2 φ w hw, hD.refl _ hDΘ φ hφ w fun i => hX.1 _ (hw i)]
    exact iff_of_eq (congrArg _ (funext fun i => ((hσc _ (hw i)).2).symm))
  · have h1 : Vs μ ⊆ X := fun z hz => hSX z (mem_union.2 (.inl hz))
    have h2 := hσc x (h1 x hx)
    rwa [col_eq_self (isTrans_Vs hμO) h1 (isTrans_Vs hμO x hx)] at h2

end Hull

end DerivedModel
