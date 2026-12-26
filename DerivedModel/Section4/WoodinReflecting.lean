module

public import SetModel

/-!
# Reflecting cardinals

The notion "`κ` is `A`-reflecting in `δ`" in the proofs of Section 4 of J. R. Steel, *The derived
model theorem*, as a formula of set theory.

* `ReflEmb A κ l θ N j`: `j : V_θ → N` is an elementary embedding with critical point `κ` that is
  `l`-strong for `A`. Elementarity is `IsElemEmb`, the notion in the definition of Woodin cardinals,
  which uses the satisfaction relation of the model. So the predicate is definable. The predicate
  `StrongEmb` of the library is a scheme for the formulas of the metalanguage.
* `Refl δ A κ`: `κ` is `A`-reflecting in `δ`, with `DP.refl`. `Refl.strong`: it gives the embeddings
  `StrongEmb`. `exists_refl`: below a Woodin cardinal `δ` there are arbitrarily large `κ` with this
  property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V]

/-- `j` is an elementary embedding of `V_θ` in the transitive set `N` with critical point `κ`, where
`θ` does not inject into `κ`, such that `l < j(κ)`, `V_l ⊆ j(V_κ)` and
`j(A ∩ V_κ) ∩ V_l = A ∩ V_l`. -/
def ReflEmb (A κ l θ N j : V) : Prop := ¬ θ ≼ᶜ κ ∧ IsTrans N ∧ IsElemEmb j (Vs θ) N ∧
  IsCrit j κ ∧ l ∈ app j κ ∧ Vs l ⊆ app j (Vs κ) ∧ app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

/-- `κ` is `A`-reflecting in `δ`: for all `l < δ` there is an elementary embedding with critical
point `κ` that is `l`-strong for `A`. -/
def Refl (δ A κ : V) : Prop := ∀ l, l ∈ δ → ∃ θ, θ ∈ δ ∧ ∃ N j, ReflEmb A κ l θ N j

@[defn] protected theorem DP.refl {n : ℕ} {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => Refl (f₁ c) (f₂ c) (f₃ c) := by
  unfold Refl ReflEmb; prove_def

end Defs

variable [IsZFC V]

/-- An `A`-reflecting cardinal has the embeddings `StrongEmb` of the library, which are elementary
for the formulas of the metalanguage. -/
theorem Refl.strong {δ A κ : V} (h : Refl δ A κ) (hδ : IsOrd δ) (hκ : κ ∈ δ) :
    ∀ l, l ∈ δ → ∃ μ N j, StrongEmb A κ l μ N j := fun l hl => by
  obtain ⟨θ, hθ, N₀, j₀, hc, hN₀, hj₀, hcr, hlj, hVl, hag⟩ := h l hl
  obtain ⟨μ, N, j, hμ, hκμ, hκl, hωκ, hN, hj, -, hjj⟩ :=
    hj₀.setEmb.exists_restrict (hδ.mem hθ) (hδ.mem hκ) hc hN₀ hcr
  have hμl := hμ.1.1
  have hκV : κ ∈ Vs μ := ord_mem_Vs hμl hκμ
  have hWV : Vs κ ∈ Vs μ := Vs_mem_Vs hμl hκμ
  have hA : A ∩ Vs κ ∈ Vs μ := isTrans_mem_Vs hμl (fun z hz => (mem_inter.1 hz).2) hWV
  exact ⟨μ, N, j, hμ, hκμ, hκl, hωκ, hN, hj, ⟨fun α hα => by
    rw [hjj _ (isTrans_Vs hμl.1 κ hκV α hα)]; exact hcr.1 α hα, by rw [hjj _ hκV]; exact hcr.2⟩,
    by rw [hjj _ hκV]; exact hlj, by rw [hjj _ hWV]; exact hVl, by rw [hjj _ hA]; exact hag⟩

/-- Below a Woodin cardinal `δ` there are arbitrarily large cardinals that are `A`-reflecting in
`δ`. The definition of Woodin cardinals is applied to a code of `A`, of `V_δ` and of an ordinal
above `α`. -/
theorem exists_refl {δ A α : V} (hδ : IsWoodin δ) (hα : α ∈ δ) :
    ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ Refl δ A κ := by
  unfold Refl
  have hlδ : IsLim δ := hδ.1.1.1
  have hδO := hlδ.1
  have hωδ : omega ∈ δ := hδ.1.2.1
  let o : V := succ ∅
  let t : V := succ (succ ∅)
  have hot : o ≠ t := fun h => by
    have h1 : o ∈ t := mem_succ.2 (.inr rfl)
    rw [← h] at h1
    exact mem_irrefl o h1
  have h0o : (∅ : V) ≠ o := (succ_ne_empty _).symm
  have h0t : (∅ : V) ≠ t := (succ_ne_empty _).symm
  let β : V := succ (α ∪ omega)
  have hβδ : β ∈ δ := hlδ.2.2 _ (hδO.union_mem hα hωδ)
  have hβO := hδO.mem hβδ
  let A' : V := sep (Vs δ) fun p => (∃ x, p = opair ∅ x) ∨ (∃ x, x ∈ A ∧ p = opair o x) ∨
    ∃ x, x ∈ β ∧ p = opair t x
  have hA' : ∀ p, p ∈ A' ↔
      p ∈ Vs δ ∧ ((∃ x, p = opair ∅ x) ∨ (∃ x, x ∈ A ∧ p = opair o x) ∨
        ∃ x, x ∈ β ∧ p = opair t x) :=
    fun p => mem_sep
  have h0 : ∀ x, opair ∅ x ∈ A' ↔ opair ∅ x ∈ Vs δ := fun x => by
    rw [hA', and_iff_left (.inl ⟨x, rfl⟩)]
  have h1 : ∀ x, opair o x ∈ A' ↔ opair o x ∈ Vs δ ∧ x ∈ A := fun x => by
    rw [hA']
    refine and_congr_right fun _ => ⟨?_, fun h => .inr (.inl ⟨x, h, rfl⟩)⟩
    rintro (⟨y, h⟩ | ⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact (h0o (opair_inj.1 h).1.symm).elim
    · rwa [(opair_inj.1 h).2]
    · exact (hot (opair_inj.1 h).1).elim
  have h2 : ∀ x, opair t x ∈ A' ↔ opair t x ∈ Vs δ ∧ x ∈ β := fun x => by
    rw [hA']
    refine and_congr_right fun _ => ⟨?_, fun h => .inr (.inr ⟨x, h, rfl⟩)⟩
    rintro (⟨y, h⟩ | ⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact (h0t (opair_inj.1 h).1.symm).elim
    · exact (hot (opair_inj.1 h).1.symm).elim
    · rwa [(opair_inj.1 h).2]
  obtain ⟨κ, hκδ, hκ⟩ := hδ.2 A' fun p hp => ((hA' p).1 hp).1
  have hκO := hδO.mem hκδ
  -- the embedding for a limit ordinal above `l` and `β`
  have key : ∀ l, l ∈ δ → β ∈ κ ∧ ∃ θ, θ ∈ δ ∧ ∃ N j, ReflEmb A κ l θ N j := fun l hl => by
    have hlO := hδO.mem hl
    obtain ⟨l', hl'δ, hl', hll', -⟩ := hδ.1.smallCard.exists_isLim (hδO.union_mem hl hβδ)
    have hll : l ∈ l' := hlO.mem_of_subset_of_mem hl'.1 (fun z hz => mem_union.2 (.inl hz)) hll'
    have hβl : β ∈ l' := hβO.mem_of_subset_of_mem hl'.1 (fun z hz => mem_union.2 (.inr hz)) hll'
    have hωl : omega ∈ l' :=
      isOrd_omega.mem_of_subset_of_mem hl'.1 (fun z hz => mem_succ.2 (.inl (mem_union.2 (.inr hz))))
        hβl
    obtain ⟨θ, hθ, hθc, N₀, j₀, hN₀, hj₀, hcr₀, hlj₀, hVl₀, hagr₀⟩ := hκ l' hl'δ
    obtain ⟨μ, N, j, hμ, hκμ, hκl, hωκ, hN, hj, hμθ, hjj⟩ :=
      hj₀.setEmb.exists_restrict (hδO.mem hθ) hκO hθc hN₀ hcr₀
    have hμl := hμ.1.1
    have hμO := hμl.1
    have hT := isTrans_Vs hμO
    have : IsZT (setSub (Vs μ)) := isZT_Vs hμl hμ.2.1
    have hκV : κ ∈ Vs μ := ord_mem_Vs hμl hκμ
    have hWV : Vs κ ∈ Vs μ := Vs_mem_Vs hμl hκμ
    have hsV : ∀ X : V, X ∩ Vs κ ∈ Vs μ :=
      fun X => isTrans_mem_Vs hμl (fun z hz => (mem_inter.1 hz).2) hWV
    have hκκ : ∀ α, α ∈ κ → app j α = α := fun α hα => by
      rw [hjj _ (hT κ hκV α hα)]; exact hcr₀.1 α hα
    have hjκ : app j κ = app j₀ κ := hjj κ hκV
    have hagr : app j (A' ∩ Vs κ) ∩ Vs l' = A' ∩ Vs l' := by rw [hjj _ (hsV A')]; exact hagr₀
    have : IsZT (setSub N) := IsZT.of_emb hj.emb
    have hκO' : IsOrd (app j κ) :=
      (hj.iff_of (P := fun c : Fin 1 → V => IsOrd (c 0)) (PM := fun c => IsOrd (c 0))
        (PN := fun c => IsOrd (c 0)) (by unfold IsOrd; prove_same)
        (fun _ => (setEmb hT).isOrd_iff.symm) (fun _ => (setEmb hN).isOrd_iff.symm) ![κ]
        (by simpa using hκV)).2 hκO
    have hoκ : o ∈ κ := hωκ _ (succ_mem_omega empty_mem_omega)
    have htκ : t ∈ κ := hωκ _ (succ_mem_omega (succ_mem_omega empty_mem_omega))
    have hzκ : ∅ ∈ κ := hωκ _ empty_mem_omega
    have hpκ : ∀ {i x}, i ∈ κ → x ∈ Vs κ → opair i x ∈ Vs κ :=
      fun hi hx => opair_mem_Vs hκl (ord_mem_Vs hκl hi) hx
    have hpl : ∀ {i x}, i ∈ (omega : V) → x ∈ Vs l' → opair i x ∈ Vs l' := fun hi hx =>
      opair_mem_Vs hl' (ord_mem_Vs hl' (hl'.1.trans hi hωl)) hx
    have hlδV : Vs l' ⊆ Vs δ := Vs_mono hl'.1 hδO (hδO.1 _ hl'δ)
    have hκδV : Vs κ ⊆ Vs δ := Vs_mono hκO hδO (hδO.1 _ hκδ)
    -- the embedding on the three parts of the code
    have tr : ∀ {B C i : V},
        B ∈ Vs μ → C ∈ Vs μ → i ∈ κ →
          ((∀ x, opair i x ∈ app j B → x ∈ app j C) ↔ ∀ x, opair i x ∈ B → x ∈ C) :=
      fun {B C i} hB hC hi => by
        have h3 := hj.iff_of (P := fun c : Fin 3 → V => ∀ x, opair (c 2) x ∈ c 0 → x ∈ c 1)
          (PM := fun c => ∀ x, opair (c 2) x ∈ c 0 → x ∈ c 1)
          (PN := fun c => ∀ x, opair (c 2) x ∈ c 0 → x ∈ c 1) (by unfold opair; prove_same)
          (fun c =>
            (forall_congr' fun x => imp_congr_right fun _ => SetModel.coe_mem_coe.symm).trans
              (forall_opair_iff hT (c 2) (c 0) (Q := (· ∈ (c 1 : V)))))
              (fun c =>
                (forall_congr' fun x => imp_congr_right fun _ => SetModel.coe_mem_coe.symm).trans
                  (forall_opair_iff hN (c 2) (c 0) (Q := (· ∈ (c 1 : V))))) ![B, C, i]
                  (by simp [Fin.forall_fin_succ, hB, hC, hT κ hκV i hi])
        change (∀ x, opair (app j i) x ∈ app j B → x ∈ app j C) ↔ _ at h3
        rwa [hκκ i hi] at h3
    have tr' : ∀ {B C i : V},
        B ∈ Vs μ → C ∈ Vs μ → i ∈ κ →
          ((∀ x, x ∈ app j C → opair i x ∈ app j B) ↔ ∀ x, x ∈ C → opair i x ∈ B) :=
      fun {B C i} hB hC hi => by
        have key : ∀ {M : V} (hM : IsTrans M) [IsZT (setSub M)] (c : Fin 3 → setSub M),
            (∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0) ↔
              ∀ x, x ∈ (c 1 : V) → opair (c 2 : V) x ∈ (c 0 : V) := fun {M} hM _ c => by
          refine Iff.trans ?_ ((setEmb hM).forall_mem (x := c 1)
            (P := fun x => opair (c 2 : V) x ∈ (c 0 : V))).symm
          refine forall_congr' fun x => imp_congr_right fun _ => ?_
          rw [← (setEmb hM).mem_iff, (setEmb hM).map_opair]; rfl
        have h3 := hj.iff_of (P := fun c : Fin 3 → V => ∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0)
          (PM := fun c => ∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0)
          (PN := fun c => ∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0) (by unfold opair; prove_same) (key hT)
          (key hN) ![B, C, i] (by simp [Fin.forall_fin_succ, hB, hC, hT κ hκV i hi])
        change (∀ x, x ∈ app j C → opair (app j i) x ∈ app j B) ↔ _ at h3
        rwa [hκκ i hi] at h3
    suffices hS : β ∈ κ ∧ StrongEmb A κ l μ N j from
      ⟨hS.1, θ, hθ, N₀, j₀, hθc, hN₀, hj₀, hcr₀, hjj κ hκV ▸ hS.2.l_mem, hjj _ hWV ▸ hS.2.Vs_sub,
        hjj _ (hsV A) ▸ hS.2.agree⟩
    refine ⟨?_, hμ, hκμ, hκl, hωκ, hN, hj, ⟨hκκ, by rw [hjκ]; exact hcr₀.2⟩,
      ?_, fun x hx => ?_, SetModel.ext fun x => ?_⟩
    · by_contra hcon
      have hκβ : κ ⊆ β := (hβO.mem_or_subset hκO).resolve_left hcon
      have h3 := (tr' (hsV A') hκV htκ).2 fun x hx =>
        mem_inter.2 ⟨(h2 x).2 ⟨hκδV _ (hpκ htκ (ord_mem_Vs hκl hx)), hκβ x hx⟩,
          hpκ htκ (ord_mem_Vs hκl hx)⟩
      have h4 := h3 β (hκO'.trans hβl (hjκ ▸ hlj₀))
      have h5 := mem_inter.2 ⟨h4,
        hpl (succ_mem_omega (succ_mem_omega empty_mem_omega)) (ord_mem_Vs hl' hβl)⟩
      rw [hagr] at h5
      exact mem_irrefl β ((h2 β).1 (mem_inter.1 h5).1).2
    · exact hκO'.trans hll (hjκ ▸ hlj₀)
    · have hx' : x ∈ Vs l' := Vs_mono hlO hl'.1 (hl'.1.1 _ hll) x hx
      have h3 := hpl empty_mem_omega hx'
      have h4 := mem_inter.2 ⟨(h0 x).2 (hlδV _ h3), h3⟩
      rw [← hagr] at h4
      exact (tr (hsV A') hWV hzκ).2 (fun y hy =>
        ((isTrans_Vs hκO).of_opair_mem (mem_inter.1 hy).2).2) x (mem_inter.1 h4).1
    · have ho : o ∈ (omega : V) := succ_mem_omega empty_mem_omega
      rw [mem_inter, mem_inter]
      refine and_congr_left fun hx => ?_
      have hx' := hpl ho (Vs_mono hlO hl'.1 (hl'.1.1 _ hll) x hx)
      have h3 : x ∈ app j (A ∩ Vs κ) ↔ opair o x ∈ app j (A' ∩ Vs κ) := by
        refine ⟨fun h => (tr' (hsV A') (hsV A) hoκ).2 (fun y hy => ?_) x h,
          fun h => (tr (hsV A') (hsV A) hoκ).2 (fun y hy => ?_) x h⟩
        · obtain ⟨h4, h5⟩ := mem_inter.1 hy
          exact mem_inter.2 ⟨(h1 y).2 ⟨hκδV _ (hpκ hoκ h5), h4⟩, hpκ hoκ h5⟩
        · obtain ⟨h4, h5⟩ := mem_inter.1 hy
          exact mem_inter.2 ⟨((h1 y).1 h4).2, ((isTrans_Vs hκO).of_opair_mem h5).2⟩
      rw [h3]
      have h4 := congrArg (opair o x ∈ ·) hagr
      simp only [mem_inter, hx', and_true, eq_iff_iff] at h4
      rw [h4, h1, and_iff_right (hlδV _ hx')]
  obtain ⟨hβκ, -⟩ := key ∅ (empty_mem_lim hlδ)
  exact ⟨κ, hκδ, (hδO.mem hα).mem_of_subset_of_mem hκO
    (fun z hz => mem_succ.2 (.inl (mem_union.2 (.inl hz)))) hβκ, fun l hl => (key l hl).2⟩

end DerivedModel
