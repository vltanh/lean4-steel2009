module

public import DerivedModel.Section3.ClosureComb
public import DerivedModel.Section3.Theorem3_1
public import DerivedModel.Section2.WeakHomogeneity
public import DerivedModel.Section7.Defs

/-!
# The closure of `Hom_{<λ}`

The proofs of Corollary 3.4 and of projective determinacy from Corollary 3.3 of J. R. Steel, *The
derived model theorem*.

* `IsWHomK.sdiff`: Theorem 3.1 for sets: the complement of a `δ⁺`-weakly homogeneous subset of `Y^ω` is
  `κ`-homogeneous for all `κ < δ`, if `δ` is a Woodin cardinal and `|Y| < δ`.
* `IsLimWoodin.exists_isPlus`: below a limit `λ` of Woodin cardinals there are Woodin cardinals `δ`
  with `δ⁺ < λ` above every ordinal.
* `HomLt.isDet`, `IsProj.mem_HomLt`: the sets in `Hom_{<λ}` are determined, and the projective sets are
  among them. `HomLt.exists_code`: a countable sequence of sets in `Hom_{<λ}` is coded by one of them.
* `HomLt.sdiff`, `HomLt.pre`, `HomLt.exR`, `HomLt.inter`, `HomLt.union`, `HomLt.iInter`, `HomLt.clS`,
  `IsClp.mem_HomLt`, `HomLt.singleton`: the closure properties of `Hom_{<λ}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' l κ Y Z μ A B W f S x : V}

theorem _root_.SetModel.IsWoodin.isCard (hδ : IsWoodin δ) : IsCard δ := hδ.1.1.isCard

/-- An infinite ordinal has a cardinal successor. -/
theorem exists_isPlus (hδ : IsOrd δ) (hω : omega ⊆ δ) : ∃ δ', IsPlus δ δ' := by
  obtain ⟨μ, hμ, h1⟩ := exists_succCard (leC_of_subset hω)
  exact ⟨μ, ⟨hμ.isOrd, fun α hα h => mem_irrefl μ ((h1 μ).2 ⟨hμ.isOrd, h.trans ((h1 α).1 hα).2⟩)⟩,
    (h1 δ).2 ⟨hδ, .refl _⟩, fun α hα => ((h1 α).1 hα).2⟩

theorem IsPlus.subset (h : IsPlus δ δ') : δ ⊆ δ' := h.1.1.1 _ h.2.1

theorem IsPlus.mem_of_isInacc (h : IsPlus δ δ') (hl : IsInacc l) (hδ : δ ∈ l) : δ' ∈ l :=
  (h.1.1.mem_or_subset hl.1.1.1).resolve_right fun h2 => by
    obtain ⟨α, hα, h3⟩ := hl.2.2 δ hδ
    exact not_power_leC δ (h3.trans (h.2.2 α (h2 _ hα)))

/-- Theorem 3.1 for sets: the complement of a `δ⁺`-weakly homogeneous set is `<δ`-homogeneous. -/
theorem IsWHomK.sdiff (h : IsWHomK δ' Y W) (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ) :
    ∀ κ, κ ∈ δ → IsHomK κ Y (funcs omega Y \ W) := by
  have hY' : SizeLt Y δ' := let ⟨α, h1, h2⟩ := hY; ⟨α, hδ'.subset _ h1, h2⟩
  obtain ⟨Z, T, μ, h1, rfl⟩ := (isWHomK_iff_exists_tree hδ'.1 hY').1 h
  obtain ⟨θ₀, hθ₀, h2⟩ := theorem3_1 hδ hδ' hY h1.sys
  obtain ⟨θ₁, hθ₁, hθ₁'⟩ := exists_hartogs T
  have hO : IsOrd (θ₀ ∪ (θ₁ ∪ δ')) := hθ₀.union (hθ₁.1.union hδ'.1.1)
  have hT : ¬ (θ₀ ∪ (θ₁ ∪ δ')) ≼ᶜ T := fun h => mem_irrefl θ₁ ((hθ₁' θ₁).2 ⟨hθ₁.1, (leC_of_subset
    fun x hx => mem_union.2 (.inr (mem_union.2 (.inl hx)))).trans h⟩)
  have h3 := theorem2_20 hδ'.1 h1 hO hT fun x hx =>
    mem_union.2 (.inr (mem_union.2 (.inr hx)))
  have h4 := h3.symm.ground
    ⟨succ ∅, hδ'.subset _ (hδ.1.1.1.2.2 _ (hδ.1.1.1.1.1 _ hδ.1.2.1 _ empty_mem_omega)),
      leC_of_subset fun x hx => mem_succ.2 (.inr (by simpa using hx))⟩
  intro κ hκ
  obtain ⟨ν, h5⟩ := h2 _ hO (fun x hx => mem_union.2 (.inl hx)) κ hκ
  exact ⟨_, ν, h5.sys, by rw [← h5.proj_eq, h4]⟩

theorem IsLimWoodin.isOrd (hl : IsLimWoodin l) : IsOrd l := hl.1.1

/-- Above every ordinal below a limit `l` of Woodin cardinals there is a Woodin cardinal `δ` with
`δ⁺ < l`. -/
theorem IsLimWoodin.exists_isPlus (hl : IsLimWoodin l) (hκ : κ ∈ l) :
    ∃ δ δ', κ ∈ δ ∧ IsWoodin δ ∧ IsPlus δ δ' ∧ δ' ∈ l := by
  obtain ⟨δ, h1, h2, h3⟩ := hl.2 κ hκ
  obtain ⟨δ₁, h4, h5, h6⟩ := hl.2 δ h1
  obtain ⟨δ', h7⟩ := DerivedModel.exists_isPlus h3.isCard.1 (h3.isCard.1.1 _ h3.1.2.1)
  exact ⟨δ, δ', h2, h3, h7, hl.isOrd.1 _ h4 _ (h7.mem_of_isInacc h6.1 h5)⟩

theorem IsLimWoodin.omega_mem (hl : IsLimWoodin l) : omega ∈ l := by
  obtain ⟨α, hα⟩ := hl.1.2.1
  obtain ⟨δ, h1, -, h3⟩ := hl.2 α hα
  exact hl.isOrd.1 _ h1 _ h3.1.2.1

theorem HomLt.subset (hA : A ∈ HomLt l omega) : A ⊆ Rl V := (mem_HomLt.1 hA).1

theorem HomLt.of_isWHomK (hl : IsLimWoodin l) (h : ∀ κ, κ ∈ l → IsWHomK κ omega W) :
    Rl V \ W ∈ HomLt l omega := mem_HomLt.2 ⟨fun _ h => (mem_sdiff.1 h).1, fun κ hκ => by
  obtain ⟨δ, δ', h1, h2, h3, h4⟩ := hl.exists_isPlus hκ
  exact (h δ' h4).sdiff h2 h3 ⟨omega, h2.1.2.1, .refl _⟩ κ h1⟩

/-- `Hom_{<l}` is closed downward under continuous reducibility. -/
theorem HomLt.pre (hA : A ∈ HomLt l omega) (hf : IsCts f) : pre (Rl V) f A ∈ HomLt l omega :=
  mem_HomLt.2 ⟨fun _ h => (mem_pre.1 h).1, fun κ hκ =>
    ((mem_HomLt.1 hA).2 κ hκ).preimage ⟨hf.1, fun _ _ hx hk => hf.exists_rst hx hk⟩⟩

/-- Corollary 3.3 for `Hom_{<l}`. -/
theorem HomLt.sdiff_exR (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) :
    Rl V \ exR A ∈ HomLt l omega := mem_HomLt.2 ⟨fun _ h => (mem_sdiff.1 h).1, fun κ hκ => by
  obtain ⟨δ, δ', h1, h2, h3, h4⟩ := hl.exists_isPlus hκ
  exact mem_Hom.1 (corollary3_3 h2 h3 (mem_Hom.2 ((mem_HomLt.1 hA).2 δ' h4)) κ h1)⟩

/-- `Hom_{<l}` is closed under complements. -/
theorem HomLt.sdiff (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) : Rl V \ A ∈ HomLt l omega := by
  have h := HomLt.sdiff_exR hl (HomLt.pre hA isCts_evn)
  rwa [show exR (SetModel.pre (Rl V) (lam (Rl V) fun x => evn x) A) = A from
    SetModel.ext fun x => ?_] at h
  rw [exR, mem_sep]
  constructor
  · rintro ⟨hx, y, hy, h1⟩
    rw [mem_pre, app_lam (jn_mem hx hy), evn_jn hx hy] at h1
    exact h1.2
  · intro hx
    have h1 := HomLt.subset hA x hx
    exact ⟨h1, x, h1, by rw [mem_pre, app_lam (jn_mem h1 h1), evn_jn h1 h1]; exact ⟨jn_mem h1 h1, hx⟩⟩

theorem exR_subset : exR A ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

/-- `Hom_{<l}` is closed under `∃^ℝ`. -/
theorem HomLt.exR (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) : exR A ∈ HomLt l omega := by
  have h := HomLt.sdiff hl (HomLt.sdiff_exR hl hA)
  rwa [sdiff_sdiff_of_subset exR_subset] at h

/-- `Hom_{<l}` contains the closed sets of reals. -/
theorem HomLt.clS (hl : IsLimWoodin l) (S : V) : clS S ∈ HomLt l omega := by
  have h := HomLt.of_isWHomK hl (W := projM (opT S) omega omega) fun κ _ =>
    isWHomK_projM isTr_opT (.refl _)
  rwa [projM_opT, sdiff_sdiff_of_subset fun x hx => (mem_clS.1 hx).1] at h

/-- `Hom_{<l}` is closed under countable intersections. -/
theorem HomLt.iInter {F : V} (hF : IsFunc F omega (HomLt l omega)) :
    (sep (Rl V) fun x => ∀ n, n ∈ (omega : V) → x ∈ app F n) ∈ HomLt l omega :=
  mem_HomLt.2 ⟨fun _ h => ((mem_sep).1 h).1, fun κ hκ => IsHomK.iInter hF.isFn fun n hn =>
    (mem_HomLt.1 (hF.app_mem hn)).2 κ hκ⟩

theorem HomLt.inter (hA : A ∈ HomLt l omega) (hB : B ∈ HomLt l omega) :
    A ∩ B ∈ HomLt l omega := by
  have hF : IsFunc (lam (omega : V) fun n => sep (A ∪ B) fun x => (n = ∅ ∧ x ∈ A) ∨ (n ≠ ∅ ∧ x ∈ B))
      omega (HomLt l omega) := (isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]
    by_cases h : n = ∅
    · rwa [show sep (A ∪ B) (fun x => (n = ∅ ∧ x ∈ A) ∨ (n ≠ ∅ ∧ x ∈ B)) = A from
        SetModel.ext fun x => by rw [mem_sep, mem_union]; tauto]
    · rwa [show sep (A ∪ B) (fun x => (n = ∅ ∧ x ∈ A) ∨ (n ≠ ∅ ∧ x ∈ B)) = B from
        SetModel.ext fun x => by rw [mem_sep, mem_union]; tauto]
  have h := HomLt.iInter hF
  rwa [show (sep (Rl V) fun x => ∀ n, n ∈ (omega : V) → x ∈ app (lam (omega : V) fun n =>
    sep (A ∪ B) fun x => (n = ∅ ∧ x ∈ A) ∨ (n ≠ ∅ ∧ x ∈ B)) n) = A ∩ B from
      SetModel.ext fun x => ?_] at h
  rw [mem_sep, mem_inter]
  constructor
  · rintro ⟨-, h1⟩
    have h2 := h1 ∅ empty_mem_omega
    have h3 := h1 _ (succ_mem_omega empty_mem_omega)
    rw [app_lam empty_mem_omega, mem_sep] at h2
    rw [app_lam (succ_mem_omega empty_mem_omega), mem_sep] at h3
    refine ⟨by tauto, (h3.2.resolve_left fun h => ?_).2⟩
    exact absurd h.1 (succ_ne_empty _)
  · rintro ⟨h1, h2⟩
    refine ⟨HomLt.subset hA x h1, fun n hn => ?_⟩
    rw [app_lam hn, mem_sep, mem_union]
    tauto

/-- `Hom_{<l}` is closed under finite unions. -/
theorem HomLt.union (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (hB : B ∈ HomLt l omega) :
    A ∪ B ∈ HomLt l omega := by
  have h := HomLt.sdiff hl (HomLt.inter (HomLt.sdiff hl hA) (HomLt.sdiff hl hB))
  rwa [show Rl V \ ((Rl V \ A) ∩ (Rl V \ B)) = A ∪ B from SetModel.ext fun x => ?_] at h
  have h1 := HomLt.subset hA x
  have h2 := HomLt.subset hB x
  simp only [mem_sdiff, mem_inter, mem_union]
  tauto

/-- `Hom_{<l}` contains the clopen sets of reals. -/
theorem IsClp.mem_HomLt (hA : IsClp A) (hl : IsLimWoodin l) : A ∈ HomLt l omega :=
  clS_segs hA ▸ HomLt.clS hl _

/-- `Hom_{<l}` contains the singletons. -/
theorem HomLt.singleton (hl : IsLimWoodin l) (hx : x ∈ Rl V) : upair x x ∈ HomLt l omega := by
  have h := HomLt.clS hl (repl (omega : V) fun n => rst x n)
  rwa [show DerivedModel.clS (repl (omega : V) fun n => rst x n) = upair x x from
    SetModel.ext fun y => ?_] at h
  rw [mem_clS, mem_upair, or_self]
  constructor
  · rintro ⟨hy, h⟩
    refine (mem_Rl.1 hy).ext (mem_Rl.1 hx) fun k hk => ?_
    obtain ⟨n, hn, h1⟩ := (mem_repl).1 (h _ (succ_mem_omega hk))
    have h2 : succ k = n := by
      rw [← dom_rst_branch (mem_Rl.1 hy) (succ_mem_omega hk), h1, dom_rst_branch (mem_Rl.1 hx) hn]
    exact app_eq_of_rst hx hy hk (h2 ▸ h1)
  · rintro rfl
    exact ⟨hx, fun n hn => (mem_repl).2 ⟨n, hn, rfl⟩⟩

/-- A countable sequence of sets in `Hom_{<l}` is coded by one set in `Hom_{<l}`. -/
theorem HomLt.exists_code (hl : IsLimWoodin l) {F : V} (hF : IsFunc F omega (HomLt l omega)) :
    ∃ B, B ∈ HomLt l omega ∧ ∀ n x, n ∈ (omega : V) → x ∈ Rl V →
      (x ∈ app F n ↔ jn (cstR n) x ∈ B) := by
  have hG : ∀ n, n ∈ (omega : V) →
      sep (Rl V) (fun w => app w ∅ = n → odd w ∈ app F n) ∈ HomLt l omega := fun n hn => by
    have h1 : IsClp (sep (Rl V) fun w => app w ∅ ≠ n) := isClp_sep fun x hx =>
      ⟨succ ∅, succ_mem_omega empty_mem_omega, fun y hy h => by
        rw [app_eq_of_rst hx hy empty_mem_omega h]⟩
    have h2 := HomLt.union hl (h1.mem_HomLt hl) (HomLt.pre (hF.app_mem hn) isCts_odd)
    rwa [show sep (Rl V) (fun w => app w ∅ ≠ n) ∪
      SetModel.pre (Rl V) (lam (Rl V) fun x => odd x) (app F n) =
        sep (Rl V) (fun w => app w ∅ = n → odd w ∈ app F n) from SetModel.ext fun w => ?_] at h2
    rw [mem_union, mem_sep, mem_pre, mem_sep, ← and_or_left]
    refine and_congr_right fun hw => ?_
    rw [app_lam hw]
    tauto
  have hF' : IsFunc (lam (omega : V) fun n => sep (Rl V) fun w => app w ∅ = n → odd w ∈ app F n)
      omega (HomLt l omega) := (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hG n hn
  refine ⟨_, HomLt.iInter hF', fun n x hn hx => ?_⟩
  have h1 : app (jn (cstR n) x) ∅ = n := tg_mk hn hx
  rw [mem_sep, and_iff_right (jn_mem (cstR_mem hn) hx)]
  constructor
  · intro h k hk
    rw [app_lam hk, mem_sep, h1, odd_jn (cstR_mem hn) hx]
    exact ⟨jn_mem (cstR_mem hn) hx, fun h2 => h2 ▸ h⟩
  · intro h
    have h2 := h n hn
    rw [app_lam hn, mem_sep, h1, odd_jn (cstR_mem hn) hx] at h2
    exact h2.2 rfl

/-- The sets in `Hom_{<l}` are determined. -/
theorem HomLt.isDet (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) : IsDet omega evs A := by
  obtain ⟨κ, h1, h2⟩ := exists_succCard (V := V) (.refl omega)
  obtain ⟨δ, h3, h4, h5⟩ := hl.2 _ hl.omega_mem
  have h6 : κ ∈ δ := (h1.isOrd.mem_or_subset h5.isCard.1).resolve_right fun h => by
    obtain ⟨α, hα, h7⟩ := h5.1.2.2 omega h4
    exact not_power_leC omega (h7.trans ((h2 α).1 (h _ hα)).2)
  refine theorem2_7 (nonempty_iff.2 ⟨∅, empty_mem_omega⟩) ⟨⟨h1.isOrd, fun α hα h => ?_⟩, fun h => ?_,
    fun α hα => ((h2 α).1 hα).2⟩ ((mem_HomLt.1 hA).2 κ (hl.isOrd.1 _ h3 _ h6))
  · exact mem_irrefl κ ((h2 κ).2 ⟨h1.isOrd, h.trans ((h2 α).1 hα).2⟩)
  · exact mem_irrefl κ ((h2 κ).2 ⟨h1.isOrd, h⟩)

/-- The projective sets belong to `Hom_{<l}`. -/
theorem IsProj.mem_HomLt (hA : IsProj A) (hl : IsLimWoodin l) : A ∈ HomLt l omega :=
  hA _ (fun S => HomLt.clS hl S) (fun _ h => HomLt.sdiff hl h) fun _ h => HomLt.exR hl h

end DerivedModel
