module

public import DerivedModel.Section6.HullSpan
public import DerivedModel.Section6.Indiscernibles

/-!
# Stretching an elementary submodel by indiscernibles

Let `U` be a normal ultrafilter on `κ`, let `M` be an elementary submodel of the universe with
`κ, U ∈ M`, and let `C ⊆ κ` be contained in all the elements of `U` in `M`. Then

`M[C] = {f(s) : f ∈ M, s ∈ [C]^{<ω}}`

is an elementary submodel of the universe that contains `M` and `C` (`directed_fins`,
`subset_span_fins`), and it has the same elements of `V_γ` as `M`, for `γ ∈ M ∩ κ`
(`mem_of_mem_span_fins`). If moreover `C ∈ U`, then the collapse of `M[C]` fixes `κ`
(`IsNrm.exists_col_eq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {M : L.ElementarySubstructure V} {m κ U C γ s v : V}

/-- The hereditarily finite sets belong to every elementary submodel that is a set. -/
theorem mem_of_mem_Vs_omega (hm : ∀ x, x ∈ m ↔ x ∈ M) (hv : v ∈ Vs (omega : V)) : v ∈ M :=
  Sub.subset_of_countable hm (Sub.Vs_mem Sub.omega_mem) Vs_omega_leC v hv

/-- The positions in `s` of the elements of a subset. -/
theorem sep_col_eq {t : V} (hs : ∀ a, a ∈ s → IsOrd a) (ht : t ⊆ s) :
    sep s (fun a => col s a ∈ repl t (col s)) = t := by
  have hE := isExt_of_isOrd hs
  refine SetModel.ext fun a => ?_
  rw [mem_sep, mem_repl]
  constructor
  · rintro ⟨ha, b, hb, h⟩
    rwa [hE.col_inj ha (ht b hb) h]
  · exact fun ha => ⟨ht a ha, a, ha, rfl⟩

/-- The finite subsets of a set of ordinals below `κ ∈ M` are directed under the functions of `M`:
two finite sets are determined by their union and by the positions of their elements in it. -/
theorem directed_fins (hm : ∀ x, x ∈ m ↔ x ∈ M) (hκ : IsOrd κ) (hκM : κ ∈ M) (hC : C ⊆ κ) :
    PtDir M (fins C) := by
  refine ⟨⟨∅, empty_mem_fins C⟩, fun p₁ p₂ hp₁ hp₂ => ?_⟩
  have hp := union_mem_fins hp₁ hp₂
  have hpκ : p₁ ∪ p₂ ∈ fins κ := fins_mono hC _ hp
  have ho : ∀ a, a ∈ p₁ ∪ p₂ → IsOrd a := fun a ha => ord_of_mem_fins hκ hpκ ha
  have hD : fins κ ∈ M := UT.mem_sub (f := fun _ c => fins (c 0)) (by prove_up) M ![κ]
    (by intro i; fin_cases i; exact hκM)
  have key : ∀ t, t ∈ fins C → t ⊆ p₁ ∪ p₂ → ∃ g, g ∈ M ∧ app g (p₁ ∪ p₂) = t := fun t htC ht => by
    have hω := osz_mem_omega ho hp
    have h1 : repl t (col (p₁ ∪ p₂)) ∈ Vs (omega : V) :=
      mem_Vs_omega_of_fins (repl_mem_fins htC fun a ha =>
        ord_mem_Vs isLim_omega (isOrd_omega.trans (col_mem_col (ht a ha) (ht a ha)) hω))
    refine ⟨lam (fins κ) fun s => sep s fun a => col s a ∈ repl t (col (p₁ ∪ p₂)), ?_, ?_⟩
    · exact UT.mem_sub (f := fun _ c => lam (c 0) fun s => sep s fun a => col s a ∈ c 1)
        (by prove_up) M ![fins κ, repl t (col (p₁ ∪ p₂))] (by
          intro i; fin_cases i
          · exact hD
          · exact mem_of_mem_Vs_omega hm h1)
    · rw [app_lam hpκ]; exact sep_col_eq ho ht
  exact ⟨_, fins κ, hp, hD, hpκ, key p₁ hp₁ fun z hz => mem_union.2 (.inl hz),
    key p₂ hp₂ fun z hz => mem_union.2 (.inr hz)⟩

section Fins

variable (h : PtDir M (fins C))

theorem subset_span_fins {α : V} (hα : α ∈ C) : α ∈ h.span := by
  have h1 := h.point_mem_span (singleton_mem_fins hα)
  have h2 := Sub.sUnion_mem h1
  rwa [show sUnion (upair α α) = α from SetModel.ext fun z => by simp [mem_sUnion, mem_upair] ] at h2

/-- The model `M[C]` has the same elements of `V_γ` as `M`, for `γ ∈ M ∩ κ`. -/
theorem mem_of_mem_span_fins (hm : ∀ x, x ∈ m ↔ x ∈ M) (hU : IsNrm κ U) (hUM : U ∈ M)
    (hC : C ⊆ κ) (hCU : ∀ Z, Z ∈ U → Z ∈ M → C ⊆ Z) (hγM : γ ∈ M) (hγ : γ ∈ κ) (hv : v ∈ h.span)
    (hvγ : v ∈ Vs γ) : v ∈ M := by
  classical
  obtain ⟨f, s, hf, hs, rfl⟩ := h.mem_span.1 hv
  have hsκ := fins_mono hC s hs
  have hso : ∀ a, a ∈ s → IsOrd a := fun a ha => ord_of_mem_fins hU.isOrd hsκ ha
  have hn := osz_mem_omega hso hs
  have hnM : osz s ∈ M := Sub.nat_mem hn hm
  have hlim := hU.inacc.isLim
  have hFd : DT fun c : Fin 1 → V => if app f (c 0) ∈ Vs γ then app f (c 0) else Vs γ :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  obtain ⟨Z, hZ, -, a, -, hZa⟩ := hU.exists_const_fins hn (A := Vs (succ γ))
    (Vs_mem_Vs hlim (hlim.2.2 γ hγ)) (F := fun s => if app f s ∈ Vs γ then app f s else Vs γ)
    (fun s _ _ => by
      have hγo := hlim.1.mem hγ
      split_ifs with h1
      · exact Vs_mono hγo hγo.succ (fun z hz => mem_succ.2 (.inl hz)) _ h1
      · rw [Vs_succ hγo]; exact mem_power.2 (Subset.refl _)) hFd
  let P : ∀ A : ZModel.{u}, (Fin 4 → A) → A → A → Prop := fun A c a Z => Z ∈ c 0 ∧
    ∀ s, s ∈ fins Z → osz s = c 1 → app (c 2) s ∈ Vs (c 3) → app (c 2) s = a
  have hc : ∀ i, (![U, osz s, f, γ] : Fin 4 → V) i ∈ M := by
    intro i; fin_cases i <;> assumption
  obtain ⟨a', ha'M, h1⟩ := exists_mem_of_UP (P := fun A c a => ∃ Z, P A c a Z) (by
    simp only [P]; prove_up) M ![U, osz s, f, γ] hc ⟨a, Z, hZ, fun s hs h2 h3 => by
      have h4 := hZa s hs h2
      rwa [ite_eq_left (show app f s ∈ Vs γ from h3)] at h4⟩
  obtain ⟨Z', hZ'M, hZ', h2⟩ := exists_mem_of_UP (P := fun A (c : Fin 5 → A) Z => Z ∈ c 0 ∧
    ∀ s, s ∈ fins Z → osz s = c 1 → app (c 2) s ∈ Vs (c 3) → app (c 2) s = c 4) (by prove_up) M
      ![U, osz s, f, γ, a'] (by intro i; fin_cases i <;> assumption) h1
  have h3 : app f s = a' := h2 s (fins_mono (hCU Z' hZ' hZ'M) s hs) rfl hvγ
  rw [h3]; exact ha'M

end Fins

end DerivedModel
