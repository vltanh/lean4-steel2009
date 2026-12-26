module

public import DerivedModel.Section7.Lemma7_4Claim
public import DerivedModel.Section7.Lemma7_4Sharp

/-!
# Lemma 7.4, Case 2: the Wadge ranks of the sets in `Hom_{<l}` and in `Hom*`

Auxiliary facts for Claims 3 and 4 in the proof of Lemma 7.4 of J. R. Steel, *The derived model
theorem* (p. 313 to 314). The paper uses the Wadge ranks `|C|_w` of the sets `C ∈ Hom*`: the ordinal
`γ₀` is above all of them.

* `WFam P ρ`: the family `P` of sets of reals is an initial segment of the Wadge order, this order
  is total on `P`, and `ρ` is its rank function.
* `WFam.exists_min`: a nonempty subfamily has a least element.
* `exists_wFam_HomLt`, `exists_wFam_Homstar`: the families `Hom_{<l}` and `Hom*` have a rank
  function.
* `realV_join_span`: two models whose common initial part contains the reals and the sets of reals
  of one of them agree on real formulas about two sets of reals; `witV_span`, `wLeV_span` are the
  cases of `φ`-witnesses and of the Wadge order.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Families with a rank function -/

section Family

variable {V : Type u} [L.Structure V] [IsZF V] {P ρ A B S : V}

/-- The family `P` of sets of reals is closed under Wadge reducibility, the Wadge order is total on
`P`, and `ρ` is its rank function: `ρ(A) = {ρ(B) : B ∈ P, B <_w A}`. -/
structure WFam {V : Type u} [L.Structure V] [IsZF V] (P ρ : V) : Prop where
  sub : ∀ A, A ∈ P → A ⊆ Rl V
  total : ∀ A, A ∈ P → ∀ B, B ∈ P → WLe A B ∨ WLe B A
  down : ∀ A, A ∈ P → ∀ B, WLe B A → B ∈ P
  rk : ∀ A, A ∈ P → ∀ z, z ∈ app ρ A ↔ ∃ B, B ∈ P ∧ ¬ WLe A B ∧ z = app ρ B

theorem up_wFam : UP fun (A : ZModel.{u}) (c : Fin 2 → A) => WFam (c 0) (c 1) := by
  have h : ∀ (A : ZModel.{u}) (P ρ : A), WFam P ρ ↔ (∀ B, B ∈ P → B ⊆ Rl A) ∧
      (∀ A, A ∈ P → ∀ B, B ∈ P → WLe A B ∨ WLe B A) ∧ (∀ A, A ∈ P → ∀ B, WLe B A → B ∈ P) ∧
      ∀ A, A ∈ P → ∀ z, z ∈ app ρ A ↔ ∃ B, B ∈ P ∧ ¬ WLe A B ∧ z = app ρ B := fun _ P ρ =>
    ⟨fun h => ⟨h.sub, h.total, h.down, h.rk⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  simp only [h]
  prove_up

namespace WFam

variable (h : WFam P ρ)

include h

/-- A nonempty subfamily has a least element in the Wadge order. -/
theorem exists_min (hS : ∀ A, A ∈ S → A ∈ P) (h0 : ∃ A, A ∈ S) : ∃ C, C ∈ S ∧ ∀ D, D ∈ S → WLe C D := by
  obtain ⟨A, hA⟩ := h0
  obtain ⟨y, -, ⟨C, hC, rfl⟩, h1⟩ := exists_minimal (x := repl S (app ρ)) (P := fun y => ∃ C, C ∈ S ∧ app ρ C = y)
    ⟨_, mem_repl_of_mem (F := app ρ) hA, A, hA, rfl⟩
  refine ⟨C, hC, fun D hD => by_contra fun h2 => ?_⟩
  exact h1 (app ρ D) ((h.rk C (hS C hC) _).2 ⟨D, hS D hD, h2, rfl⟩) (mem_repl_of_mem (F := app ρ) hD) ⟨D, hD, rfl⟩

theorem not_wLe_trans {D : V} (hA : A ∈ P) (hB : B ∈ P) (h1 : ¬ WLe A B) (h2 : ¬ WLe B D) :
    ¬ WLe A D := fun h3 => h2 (((h.total A hA B hB).resolve_left h1).trans h3)

theorem isTrans_app (hA : A ∈ P) : IsTrans (app ρ A) := fun y hy z hz => by
  obtain ⟨B, hB, h1, rfl⟩ := (h.rk A hA y).1 hy
  obtain ⟨D, hD, h2, rfl⟩ := (h.rk B hB z).1 hz
  exact (h.rk A hA _).2 ⟨D, hD, h.not_wLe_trans hA hB h1 h2, rfl⟩

/-- The ranks are ordinals. -/
theorem isOrd_app (hA : A ∈ P) : IsOrd (app ρ A) :=
  ⟨h.isTrans_app hA, fun y hy => let ⟨_, hB, _, e⟩ := (h.rk A hA y).1 hy; e ▸ h.isTrans_app hB⟩

/-- The ranks form an ordinal. -/
theorem exists_height : ∃ θ : V, IsOrd θ ∧ ∀ z, z ∈ θ ↔ ∃ A, A ∈ P ∧ z = app ρ A := by
  have h1 : ∀ z, z ∈ repl P (app ρ) ↔ ∃ A, A ∈ P ∧ z = app ρ A := fun _ => mem_repl
  refine ⟨repl P (app ρ), ⟨fun y hy z hz => ?_, fun y hy => ?_⟩, h1⟩
  · obtain ⟨A, hA, rfl⟩ := (h1 y).1 hy
    obtain ⟨B, hB, -, rfl⟩ := (h.rk A hA z).1 hz
    exact (h1 _).2 ⟨B, hB, rfl⟩
  · obtain ⟨A, hA, rfl⟩ := (h1 y).1 hy
    exact h.isTrans_app hA

end WFam

/-- A total family that is closed under Wadge reducibility has a rank function if every nonempty
subfamily has a least element. -/
theorem exists_wFam (h1 : ∀ A, A ∈ P → A ⊆ Rl V) (h2 : ∀ A, A ∈ P → ∀ B, B ∈ P → WLe A B ∨ WLe B A)
    (h3 : ∀ A, A ∈ P → ∀ B, WLe B A → B ∈ P)
    (h4 : ∀ S : V, (∀ A, A ∈ S → A ∈ P) → (∃ A, A ∈ S) → ∃ C, C ∈ S ∧ ∀ D, D ∈ S → WLe C D) : ∃ ρ, WFam P ρ := by
  obtain ⟨ρ, hρ⟩ := exists_collapse (S := P) (R := fun B A => ¬ WLe A B) (by prove_def) fun S hS h0 =>
    let ⟨C, hC, h5⟩ := h4 S hS h0
    ⟨C, hC, fun D hD => not_not.2 (h5 D hD)⟩
  exact ⟨ρ, h1, h2, h3, hρ⟩

end Family

section Families

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

omit [Countable V] in
/-- The Wadge order of `Hom_{<l}` has a rank function. -/
theorem exists_wFam_HomLt (hl : IsLimWoodin l) : ∃ ρ, WFam (HomLt l omega) ρ :=
  exists_wFam (fun _ hA => (mem_HomLt.1 hA).1) (fun _ hA _ hB => HomLt.wLe_total hl hA hB)
    (fun _ hA _ h => HomLt.of_wLe hl hA h) fun _ hS h0 => HomLt.exists_wLe_min hl hS h0

/-- The Wadge order of `Hom*` has a rank function in the derived model. A subfamily has a least
element, since the sets below a given `E ∈ Hom*` belong to `L(E, ℝ*)`, which satisfies `AD` and
dependent choice for the reals. -/
theorem exists_wFam_Homstar (hl : IsLimWoodin l) (H : Generic (levyCol l)) : ∃ ρ, WFam (homD H) ρ := by
  refine exists_wFam (fun A hA => subset_Rl_of_mem_Homstar hl (mem_homD.1 hA))
    (fun A hA B hB => homstar_wLe_total hl (mem_homD.1 hA) (mem_homD.1 hB))
    (fun A hA B h => mem_homD.2 (mem_Homstar_of_wLe hl (mem_homD.1 hA) h)) fun S hS ⟨E, hE⟩ => ?_
  let e := InL.emb (opair E (Rl (DerivedM H)))
  have hE' := mem_homD.1 (hS E hE)
  have hR : e (Rl (LCD E)) = Rl (DerivedM H) := emb_Rl_LCD E
  have hw : IsWadgeWo (LCD E) := (ad_LCD hl hE').isWadgeWo (dcon_LCD hl hE')
  obtain ⟨C, hC, h1, h2⟩ := exists_wLe_min e hw (S := S) (A := InL.set E)
    ((subset_Rl_iff_of_emb e hR).1 (subset_Rl_of_mem_Homstar hl hE')) hE
  refine ⟨e C, h1, fun D hD => (homstar_wLe_total hl (mem_homD.1 (hS _ h1)) (mem_homD.1 (hS D hD))).elim id fun h3 => ?_⟩
  obtain ⟨a, ha, -, rfl⟩ := h3.exists_rd
  obtain ⟨a, rfl⟩ := InL.exists_real E ha
  have h4 : e (rd C a) = rd (e C) (e a) := e.map_rd hR _ _
  rw [← h4] at hD ⊢
  exact (e.wLe_iff hR).2 (h2 _ (rd_subset _ _) hD)

end Families

/-! ### Real formulas in two models with a common initial part -/

section Span

variable {D U E : Type u} [L.Structure D] [L.Structure U] [L.Structure E] [IsZF U] [IsZF E] {e₁ : EndEmb D U}
  {e₂ : EndEmb D E} {φ : (LP 2).BoundedFormula Empty 0} {o R A B : D}

/-- **Real formulas about two sets of reals** have the same truth value in two models whose common
initial part contains the reals and the sets of reals of `U`. -/
theorem realV_join_span (ψ : RF 0) (ho : e₁ o = omega) (hR : e₁ R = Rl U) (hR' : e₂ R ⊆ Rl E)
    (hD : ∀ u, u ⊆ Rl U → ∃ d, e₁ d = u) :
    ψ.realV (e₁ R) omega (join2 (e₁ R) (e₁ A) (e₁ B)) ![] ↔ ψ.realV (e₂ R) omega (join2 (e₂ R) (e₂ A) (e₂ B)) ![] := by
  have ho' : e₂ o = omega := (span_omega (e₁ := e₁) (e₂ := e₂)).1 ho
  obtain ⟨J, hJ⟩ := hD (join2 (Rl U) (e₁ A) (e₁ B)) join2_subset
  have h1 := d0_joinW.{u}.span e₁ e₂ ![o, R, A, B, J]
  change JoinW (e₁ o) (e₁ R) (e₁ A) (e₁ B) (e₁ J) ↔ JoinW (e₂ o) (e₂ R) (e₂ A) (e₂ B) (e₂ J) at h1
  rw [ho, ho', hR, hJ] at h1
  have h2 := (h1.1 joinW_join2).eq hR'
  have h3 := (D0.realV ψ (m := 3) (f := fun _ c => c 0) (g := fun _ c => c 1)
    (h := fun _ c => c 2) (t := fun i => i.elim0) ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
      fun i => i.elim0).span e₁ e₂ ![R, o, J]
  have h4 : ∀ {M : Type u} (f : Fin 0 → M), f = ![] := fun f => funext fun i => i.elim0
  rw [hR, ← hJ, ← h2, ← hR, ← ho, ← ho']
  rwa [h4 (fun i => _), h4 (fun i => _)] at h3

/-- The two models agree on `φ`-witnesses. -/
theorem witV_span (ho : e₁ o = omega) (hR : e₁ R = Rl U) (hR' : e₂ R ⊆ Rl E) (hD : ∀ u, u ⊆ Rl U → ∃ d, e₁ d = u) :
    WitV φ (e₁ R) (e₁ A) (e₁ B) ↔ WitV φ (e₂ R) (e₂ A) (e₂ B) := realV_join_span _ ho hR hR' hD

/-- The two models agree on the Wadge order. -/
theorem wLeV_span (ho : e₁ o = omega) (hR : e₁ R = Rl U) (hR' : e₂ R ⊆ Rl E) (hD : ∀ u, u ⊆ Rl U → ∃ d, e₁ d = u) :
    WLeV (e₁ R) (e₁ A) (e₁ B) ↔ WLeV (e₂ R) (e₂ A) (e₂ B) := realV_join_span _ ho hR hR' hD

end Span

end DerivedModel
