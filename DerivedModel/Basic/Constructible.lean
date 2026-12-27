module

public import SetModel

/-!
# Induction over the constructible closure of a set

* `InL.closed_induction`: a definable class that contains the ordinals and the transitive closure of
  `{X}`, and is closed under uniformly definable functions, contains `L(X)`.
* `mem_tc_opair_Rl`: the elements of the transitive closure of `{(ℝ, P)}`, for a set `P` of sets of
  reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {P X z : V}

/-- Let `D` be a definable class that is closed under uniformly definable functions and contains the
ordinals. If `D` contains the transitive closure of `{X}`, then it contains `L(X)`. -/
theorem _root_.SetModel.InL.closed_induction {D : V → Prop}
    (hf : ∀ {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A}, UT f → ∀ {c : Fin k → V},
      (∀ i, D (c i)) → D (f ⟨V⟩ c)) (ho : ∀ α, IsOrd α → D α)
    (hX : ∀ z, z ∈ tc (upair X X) → D z) (h : InL X z)
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) : D z := by
  have hD' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => D (f c) := fun hf => DP.comp₁ hD hf
  have hω : ∀ c, c ∈ Vs (omega : V) → D c := fun c hc => by
    obtain ⟨n, hn, rfl⟩ := exists_hfe hc
    exact hf (f := fun _ c => hfe (c 0)) (by prove_up) (c := ![n]) fun i => by
      fin_cases i; exact ho _ (isOrd_of_mem_omega hn)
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

/-- The elements of the transitive closure of `{(ℝ, P)}`, for a set `P` of sets of reals. -/
theorem mem_tc_opair_Rl (hP : ∀ C, C ∈ P → C ⊆ Rl V)
    (hz : z ∈ tc (upair (opair (Rl V) P) (opair (Rl V) P))) :
    z = opair (Rl V) P ∨ (z = upair (Rl V) (Rl V) ∨ z = upair (Rl V) P) ∨ (z = Rl V ∨ z = P) ∨
      z ∈ P ∨ z ∈ Rl V ∨ z ∈ Vs (omega : V) := by
  let T : V := upair (opair (Rl V) P) (opair (Rl V) P) ∪
    (opair (Rl V) P ∪ (upair (Rl V) P ∪ (P ∪ (Rl V ∪ Vs omega))))
  have hT : ∀ z, z ∈ T ↔ z = opair (Rl V) P ∨ (z = upair (Rl V) (Rl V) ∨ z = upair (Rl V) P) ∨
      (z = Rl V ∨ z = P) ∨ z ∈ P ∨ z ∈ Rl V ∨ z ∈ Vs (omega : V) := fun z => by
    simp only [T, mem_union, mem_upair, or_self, opair]
  refine (hT z).1 (tc_subset (fun y hy w hw => ?_)
    (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz)
  rw [hT] at hy ⊢
  rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy | hy
  · unfold opair at hw; rw [mem_upair] at hw; tauto
  · rw [mem_upair, or_self] at hw; tauto
  · rw [mem_upair] at hw; tauto
  · exact .inr (.inr (.inr (.inr (.inl hw))))
  · exact .inr (.inr (.inr (.inl hw)))
  · exact .inr (.inr (.inr (.inr (.inl (hP y hy w hw)))))
  · exact .inr (.inr (.inr (.inr (.inr (Rl_subset_Vs_omega hy w hw)))))
  · exact .inr (.inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))))

end DerivedModel
