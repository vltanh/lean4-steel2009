module

public import DerivedModel.Section2.Defs
public import DerivedModel.Section8.Defs
public import DerivedModel.Section8.MeasuresOrder
public import DerivedModel.Section8.MeasuresSuslin
public import DerivedModel.Section8.PartitionIndexed

/-!
# Measures under `AD`

Theorems 8.5 and 8.6 and Lemma 8.7 of J. R. Steel, *The derived model theorem*: homogeneous trees, the
ordinal definability of measures, and the function on measures that exchanges countably complete towers
with the others.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {A κ : W}

/-- The tree `T` on `ω × κ` is homogeneous: it is `ω₁`-homogeneous. -/
def IsHomogeneousTree (κ T : W) : Prop := ∃ μ, IsHomogFor omega omega κ T μ

/-- **Theorem 8.5** (`thm:8.5`) (Martin). Assume `AD` and dependent choice for the reals. A set of reals is the
projection of a homogeneous tree on `ω × κ` for some `κ < Θ` if and only if it is Suslin and
co-Suslin.

From left to right (`IsHomogFor.scs`) the complement is the projection of the Martin-Solovay tree, as the
paper says. The ordinals of its nodes are in the ultrapowers of a partition cardinal between `κ` and `Θ` by
the measures of the system. -/
theorem theorem8_5 (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) (hA : A ⊆ Rl W) :
    (∃ κ T, κ ∈ θ ∧ IsHomogeneousTree κ T ∧ A = proj T κ) ↔ SCS A := by
  refine ⟨?_, fun hE => ?_⟩
  · rintro ⟨κ, T, hκ, ⟨μ, hμ⟩, rfl⟩
    exact hμ.scs h hdc hθ hκ
  · sorry

/-- **Theorem 8.6** (`thm:8.6`) (Kunen). Assume `AD` and dependent choice for the reals. Every countably
complete ultrafilter on an ordinal `κ < Θ` is ordinal definable.

The proof is the one of the paper: by the Coding Lemma a function `f` on the degrees generates `μ`, and `μ`
is defined from the ordinal of `f` in the ultrapower by Martin's cone measure.

Departure from the paper: the paper takes the ordinal `[f]` of the ultrapower of `κ` by the cone measure.
Dependent choice for the reals gives the well-foundedness of this order on a set of functions that is an
image of the reals, and the functions from the degrees to `κ` need not form such a set. So the ordinal of
`f` is computed among the functions whose prewellorder has the same Wadge rank, and the Wadge rank comes
first in the order (`FLt`, `AD.isWellOn_ultR`). -/
theorem theorem8_6 (h : AD W) (hdc : DCon (Rl W)) {θ μ : W} (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hμ : IsMeas₁ κ μ) : IsOD ∅ μ :=
  AD.isOD_ultrafilter h hdc (hθ.isOrd.mem hκ) (hθ.isImR_of_isUltOn hκ hμ.ult) hμ.ult ∅

/-- **Lemma 8.7, the function of the paper** (`lem:8.7-bounded`) (Steel, after Martin). Assume `AD` and
dependent choice for the reals. For every `κ < Θ` the function `F` that the paper constructs from a strong
partition cardinal is ordinal definable. It sends each measure on `κ^{<ω}` to a measure on `Θ^{<ω}` that
concentrates on `β^{<ω}` for some `β < Θ`, and one `β` serves for all measures in a set `Y` of size less
than `Θ`: this is the bound that the proof of Lemma 8.8 uses. The function preserves the dimension. If `μ`
projects to `ν`, then `F(μ)` projects to `F(ν)`, which is the direction of clause (b) that the paper
proves. A tower `⟨μ_n⟩` is countably complete if and only if `⟨F(μ_n)⟩` is not.

The function is `flF κ l θ` for a partition cardinal `l` with `κ < l < Θ`. The partition relation is used
for the exponents below `l`. -/
theorem lemma8_7_bounded (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) (hκ : κ ∈ θ) :
    ∃ F, IsOD ∅ F ∧ IsFunc F (meas₁ κ) (meas₁ θ) ∧
      (∀ Y, Y ⊆ meas₁ κ → SizeLt Y θ → ∃ β, β ∈ θ ∧ ∀ μ, μ ∈ Y → FinSeq β ∈ app F μ) ∧
      (∀ μ n, μ ∈ meas₁ κ → (IsDim κ μ n ↔ IsDim θ (app F μ) n)) ∧
      (∀ μ ν, μ ∈ meas₁ κ → ν ∈ meas₁ κ → Projects κ μ ν → Projects θ (app F μ) (app F ν)) ∧
      ∀ t, IsFunc t omega (meas₁ κ) → IsTower κ omega t →
        (CtblComplete t ↔ ¬ CtblComplete (lam omega fun n => app F (app t n))) := by
  obtain ⟨l, hl, hκl, hpc, -⟩ := h.exists_isPC hθ hκ
  have hF := AD.flipHyp h hdc hθ hκ hl hpc hκl
  refine ⟨flF κ l θ, IsOD.op₃ (F := fun _ => flF) (by prove_up) (.ord (hθ.isOrd.mem hκ))
    (.ord (hθ.isOrd.mem hl)) (.ord hθ.isOrd), (isFn_lam _).isFunc fun μ hμ => ?_, fun Y hY hYs => ?_,
    fun μ n hμ => ?_, fun μ ν hμ hν hp => ?_, fun t ht ht' => ?_⟩
  · change app (flF κ l θ) μ ∈ meas₁ θ
    rw [app_flF hμ]; exact mem_meas₁.2 (hF.isMeas₁_flM (mem_meas₁.1 hμ))
  · obtain ⟨β, hβ, h1⟩ := AD.exists_flM_bound h hdc hθ hκ hl hpc hκl hY hYs
    exact ⟨β, hβ, fun μ hμ => by rw [app_flF (hY μ hμ)]; exact h1 μ hμ⟩
  · rw [app_flF hμ]; exact hF.isDim_flM_iff (mem_meas₁.1 hμ)
  · rw [app_flF hμ, app_flF hν]
    exact hF.projects_flM (mem_meas₁.1 hμ) (mem_meas₁.1 hν) hp
  · rw [lam_congr fun n hn => app_flF (ht.app_mem hn)]; exact hF.ctblComplete_iff ht'

/-- **Lemma 8.7** (`lem:8.7`) (Steel, after Martin). Assume `AD` and dependent choice for the reals. For every
`κ < Θ` there is an ordinal definable function `F` that sends each measure `μ` on `κ^{<ω}` to a measure on
`β^{<ω}` for some `β < Θ` that depends on `μ`, given as a measure on `Θ^{<ω}` that concentrates on
`β^{<ω}`. The function preserves the dimension and the projections, in both directions, and a tower
`⟨μ_n⟩` is countably complete if and only if `⟨F(μ_n)⟩` is not.

Departure from the paper: the function of the paper (`flF`, `lemma8_7_bounded`) does not satisfy clause
(b) from right to left. It sends all principal measures at sequences of length one to the same measure, and
a principal measure at `⟨α⟩` does not project to the one at `⟨β⟩` for `α ≠ β`. Here each coordinate `α_i`
is replaced by the code of the pair of `α_i` and the index of the projection `μ_i` in the ordinal definable
enumeration of the measures on `κ^{<ω}` that the proof of Theorem 8.6 gives (`ixF`). -/
theorem lemma8_7 (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) (hκ : κ ∈ θ) :
    ∃ F, IsOD ∅ F ∧ IsFunc F (meas₁ κ) (meas₁ θ) ∧
      (∀ μ, μ ∈ meas₁ κ → ∃ β, β ∈ θ ∧ FinSeq β ∈ app F μ) ∧
      (∀ μ n, μ ∈ meas₁ κ → (IsDim κ μ n ↔ IsDim θ (app F μ) n)) ∧
      (∀ μ ν, μ ∈ meas₁ κ → ν ∈ meas₁ κ →
        (Projects κ μ ν ↔ Projects θ (app F μ) (app F ν))) ∧
      ∀ t, IsFunc t omega (meas₁ κ) → IsTower κ omega t →
        (CtblComplete t ↔ ¬ CtblComplete (lam omega fun n => app F (app t n))) := by
  obtain ⟨l, hl, hκl, hpc, -⟩ := h.exists_isPC hθ hκ
  have hF := AD.flipHyp h hdc hθ hκ hl hpc hκl
  refine ⟨ixF κ l θ, IsOD.op₃ (F := fun _ => ixF) (by prove_up) (.ord (hθ.isOrd.mem hκ))
    (.ord (hθ.isOrd.mem hl)) (.ord hθ.isOrd), (isFn_lam _).isFunc fun μ hμ => ?_, fun μ hμ => ?_,
    fun μ n hμ => ?_, fun μ ν hμ hν => ?_, fun t ht ht' => ?_⟩
  · change app (ixF κ l θ) μ ∈ meas₁ θ
    rw [app_ixF hμ]; exact mem_meas₁.2 (AD.isMeas₁_ixM h hdc hθ hκ hF (mem_meas₁.1 hμ))
  · obtain ⟨β, hβ, h1⟩ := AD.exists_flM_bound h hdc hθ hκ hl hpc hκl (Y := upair μ μ)
      (fun ν hν => by rw [mem_upair, or_self] at hν; exact hν ▸ hμ)
      (sizeLt_singleton hθ.isOrd hθ.omega_mem μ)
    rw [app_ixF hμ]
    exact AD.exists_ixM_bound h hdc hθ hκ hF (mem_meas₁.1 hμ) hβ (h1 μ (mem_upair.2 (.inl rfl)))
  · rw [app_ixF hμ]; exact AD.isDim_ixM_iff h hdc hθ hκ hF (mem_meas₁.1 hμ)
  · rw [app_ixF hμ, app_ixF hν]
    exact AD.projects_ixM_iff h hdc hθ hκ hF (mem_meas₁.1 hμ) (mem_meas₁.1 hν)
  · rw [lam_congr fun n hn => app_ixF (ht.app_mem hn), AD.ctblComplete_ixM_iff h hdc hθ hκ hF ht']
    exact hF.ctblComplete_iff ht'

end DerivedModel
