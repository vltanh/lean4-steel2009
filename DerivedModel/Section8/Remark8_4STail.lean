module

public import DerivedModel.Section8.Remark8_4SEntries

/-!
# Definability from the initial segments of a sequence of degrees

For almost all sequences `D` of degrees relative to `Y`, in the sense of the ultrafilter `trf`, a
subset of a countable set that is defined from an initial segment of `D` is ordinal definable from
`Y` and `D` only if it is ordinal definable from `Y` and the initial segment.

* `ovt q x`: the sequence `x` with the first terms replaced by those of `q`.
* `exists_ovt_mem_trf`: if a set `C` of sequences is large, then there is a `q` of each length such
  that `ovt q x ∈ C` for almost all `x`.
* `trf_isOD_rst`: the theorem.

The proof fixes the length `n` and an initial segment `q` such that for almost all `x` there is a
new subset for the sequence `ovt q x`. The first one in the order of the definitions is the same set
for almost all `x`, since the ultrafilter is countably complete. So this set is ordinal definable
from `Y` and `q`, which is a contradiction. The operation `ovt` takes the place of sequences that
extend `q`, so that one ultrafilter is enough and no induction on `n` is needed.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 19, the preservation of the
  subsets of `θ_σ`.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Lemma 6.16.

Both sources show that one further term adds no new subset of a countable ordinal: the least new
subset is the same one for almost all terms, since the measure is countably complete, so it is
definable without the further term. The theorem here is about all further terms of a sequence at
once, for the ultrafilter `trf`. The argument with the operation `ovt` is not taken from a source.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {Y F : V}

/-! ### Sequences with a given initial segment -/

section Overwrite

variable {n : ℕ} {D a k q x C : V}

open Classical in
/-- The term with the number `k` of the sequence `q`, or of the sequence `x` if `q` is too short. -/
noncomputable def ovE (q x k : V) : V := if k ∈ dom q then app q k else app x k

@[defn] protected theorem DT.ovE {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => ovE (f c) (g c) (h c) := by
  classical
  unfold DerivedModel.ovE; exact .ite (by prove_def) (by prove_def) (by prove_def)

@[defnu] protected theorem UT.ovE {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UT fun A c => ovE (f A c) (g A c) (h A c) := by
  classical
  unfold DerivedModel.ovE; exact .ite (by prove_up) (by prove_up) (by prove_up)

/-- The sequence `x` with the terms `x(k)`, `k ∈ dom q`, replaced by `q(k)`. -/
noncomputable def ovt (q x : V) : V := lam (dom x) (ovE q x)

@[defn] protected theorem DT.ovt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ovt (f c) (g c) := by unfold DerivedModel.ovt; prove_def

@[defnu] protected theorem UT.ovt {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => ovt (f A c) (g A c) := by unfold DerivedModel.ovt; prove_up

theorem isFn_ovt : IsFn (ovt q x) (dom x) := isFn_lam _

theorem app_ovt_of_mem (hx : k ∈ dom x) (hq : k ∈ dom q) : app (ovt q x) k = app q k := by
  classical
  rw [ovt, app_lam hx, ovE, ite_eq_left hq]

theorem app_ovt_of_notMem (hx : k ∈ dom x) (hq : k ∉ dom q) : app (ovt q x) k = app x k := by
  classical
  rw [ovt, app_lam hx, ovE, ite_eq_right hq]

theorem isFunc_ovt (hq : q ∈ FinSeq D) (hx : IsFunc x a D) : IsFunc (ovt q x) a D := by
  have h1 : IsFn (ovt q x) a := by have := isFn_ovt (q := q) (x := x); rwa [hx.dom_eq] at this
  refine h1.isFunc fun k hk => ?_
  have hk' : k ∈ dom x := by rwa [hx.dom_eq]
  by_cases h : k ∈ dom q
  · rw [app_ovt_of_mem hk' h]; exact (mem_FinSeq_dom hq).2.app_mem h
  · rw [app_ovt_of_notMem hk' h]; exact hx.app_mem hk

theorem ovt_mem_FinSeq {s : V} (hq : q ∈ FinSeq D) (hs : s ∈ FinSeq D) : ovt q s ∈ FinSeq D :=
  let ⟨k, hk, h⟩ := mem_FinSeq.1 hs
  mem_FinSeq.2 ⟨k, hk, isFunc_ovt hq h⟩

theorem rst_ovt (hq : q ∈ FinSeq D) (hx : IsFunc x omega D) (hk : k ∈ (omega : V)) :
    rst (ovt q x) k = ovt q (rst x k) := by
  have hkω := mem_omega_subset hk
  have h1 := hx.rst hkω
  refine ((isFunc_ovt hq hx).rst hkω).ext (isFunc_ovt hq h1) fun j hj => ?_
  rw [(isFunc_ovt hq hx).app_rst hkω hj]
  have h2 : j ∈ dom x := by rw [hx.dom_eq]; exact hkω j hj
  have h3 : j ∈ dom (rst x k) := by rwa [h1.dom_eq]
  by_cases h : j ∈ dom q
  · rw [app_ovt_of_mem h2 h, app_ovt_of_mem h3 h]
  · rw [app_ovt_of_notMem h2 h, app_ovt_of_notMem h3 h, hx.app_rst hkω hj]

/-- The sequence `q` is an initial segment of `ovt q x`. -/
theorem rst_ovt_dom (hq : q ∈ FinSeq D) (hx : IsFunc x omega D) : rst (ovt q x) (dom q) = q := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hq
  have h3 := mem_omega_subset h1
  refine ((isFunc_ovt hq hx).rst h3).ext h2 fun j hj => ?_
  rw [(isFunc_ovt hq hx).app_rst h3 hj]
  exact app_ovt_of_mem (by rw [hx.dom_eq]; exact h3 j hj) hj

/-- **An initial segment for almost all further terms.** If a set `C` of sequences of degrees is
large, then for each `n` there is a sequence `q` of length `n` such that `ovt q x ∈ C` for almost
all `x`. -/
theorem exists_ovt_mem_trf (hdc : DCon (Rl V)) (hC : C ∈ trf (𝔻 Y) (cnU Y)) (hk : k ∈ (omega : V)) :
    ∃ q, q ∈ FinSeq (𝔻 Y) ∧ dom q = k ∧
      sep (funcs omega (𝔻 Y)) (fun x => ovt q x ∈ C) ∈ trf (𝔻 Y) (cnU Y) := by
  obtain ⟨-, Φ, h1, h2, h3⟩ := mem_trf.1 hC
  obtain ⟨w, hw, h4⟩ := exists_follow hdc fun s hs => app_cnU hs ▸ h2 s hs
  have hkω := mem_omega_subset hk
  have hq := hw.rst_mem_FinSeq hk
  have hqd : dom (rst w k) = k := (hw.rst hkω).dom_eq
  let Ψ : V := lam (FinSeq (𝔻 Y)) fun s => app Φ (ovt (rst w k) s)
  have hΨ : ∀ s, s ∈ FinSeq (𝔻 Y) → app Ψ s = app Φ (ovt (rst w k) s) := fun s hs => app_lam hs
  refine ⟨rst w k, hq, hqd, mem_trf.2 ⟨fun x hx => ((mem_sep).1 hx).1, Ψ,
    (isFn_lam _).isFunc fun s hs => ?_, fun s hs => ?_, fun x hx h5 => ?_⟩⟩
  · rw [hΨ s hs]; exact h1.app_mem (ovt_mem_FinSeq hq hs)
  · have h6 := ovt_mem_FinSeq hq hs
    rw [hΨ s hs, app_cnU hs, ← app_cnU h6]; exact h2 _ h6
  · refine (mem_sep).2 ⟨mem_funcs.2 hx, h3 _ (isFunc_ovt hq hx) fun j hj => ?_⟩
    have hj' : j ∈ dom x := by rwa [hx.dom_eq]
    by_cases h : j ∈ dom (rst w k)
    · -- the first terms are those of `w`
      have hjk : j ∈ k := by rwa [hqd] at h
      have h6 : rst (ovt (rst w k) x) j = rst w j := by
        have h7 : j ⊆ k := (isOrd_of_mem_omega hk).1 j hjk
        rw [← rst_rst h7, ← rst_rst (f := w) h7]
        exact congrArg (rst · j) (by have := rst_ovt_dom hq hx; rwa [hqd] at this)
      rw [app_ovt_of_mem hj' h, h6, hw.app_rst hkω hjk]
      exact h4 j hj
    · rw [app_ovt_of_notMem hj' h, rst_ovt hq hx hj, ← hΨ _ (hx.rst_mem_FinSeq hj)]
      exact h5 j hj

end Overwrite

/-! ### The theorem -/

/-- **No new subsets from the further terms.** Let `F` be a function on the finite sequences of
degrees whose values are countable sets, ordinal definable from `Y`. For almost all sequences `D` of
degrees and all `n`, each subset of `F(D ↾ n)` that is ordinal definable from `Y` and `D` is ordinal
definable from `Y` and `D ↾ n`. The argument with the operation `ovt` is not taken from a source. -/
theorem trf_isOD_rst (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hF : IsOD Y F)
    (hc : ∀ s, s ∈ FinSeq (𝔻 Y) → app F s ≼ᶜ omega) :
    sep (funcs omega (𝔻 Y)) (fun D => ∀ n, n ∈ (omega : V) → ∀ a, a ⊆ app F (rst D n) →
      IsOD (opair Y D) a → IsOD (opair Y (rst D n)) a) ∈ trf (𝔻 Y) (cnU Y) := by
  classical
  have hT := isUltOn_trf h hdc hR Y
  have hcc := ctblCompl_trf h hdc hR Y
  -- the lengths are countably many
  suffices key : ∀ n, n ∈ (omega : V) → sep (funcs omega (𝔻 Y)) (fun D => ∀ a, a ⊆ app F (rst D n) →
      IsOD (opair Y D) a → IsOD (opair Y (rst D n)) a) ∈ trf (𝔻 Y) (cnU Y) by
    refine hT.up _ _ (hcc.inter hT (LeC.refl omega) key) (fun D hD => ?_) fun D hD => ((mem_sep).1 hD).1
    obtain ⟨hD, h1⟩ := (mem_sep).1 hD
    exact (mem_sep).2 ⟨hD, fun n hn => ((mem_sep).1 (h1 n hn)).2⟩
  intro n hn
  refine (trf_dich h hdc hR fun D hD => ((mem_sep).1 hD).1).resolve_right fun h1 => ?_
  -- an initial segment `q` with a new subset for almost all further terms
  obtain ⟨q, hq, hqn, h2⟩ := exists_ovt_mem_trf hdc h1 hn
  let 𝒜 : V → Prop := fun a => a ⊆ app F q ∧ ¬ IsOD (opair Y q) a
  have h𝒜 : DP fun c : Fin 1 → V => 𝒜 (c 0) := by unfold 𝒜; prove_def
  let p : V → V := fun x => pick (opair Y (ovt q x)) 𝒜
  have hp : ∀ x, x ∈ sep (funcs omega (𝔻 Y)) (fun x => ovt q x ∈ funcs omega (𝔻 Y) \
      sep (funcs omega (𝔻 Y)) (fun D => ∀ a, a ⊆ app F (rst D n) →
        IsOD (opair Y D) a → IsOD (opair Y (rst D n)) a)) → 𝒜 (p x) := fun x hx => by
    obtain ⟨hx, h3⟩ := (mem_sep).1 hx
    obtain ⟨h4, h5⟩ := mem_sdiff.1 h3
    have h6 : rst (ovt q x) n = q := hqn ▸ rst_ovt_dom hq (mem_funcs.1 hx)
    by_contra h7
    refine h5 ((mem_sep).2 ⟨h4, fun a ha hao => by_contra fun hao' => h7 ?_⟩)
    rw [h6] at ha hao'
    exact (pick_spec ⟨a, hao, ha, hao'⟩ h𝒜).1
  -- the set of the elements that belong to the first new subset for almost all further terms
  let T : V → V := fun b => sep (funcs omega (𝔻 Y)) fun x => b ∈ p x
  let A : V := sep (app F q) fun b => T b ∈ trf (𝔻 Y) (cnU Y)
  have hTd : DT fun c : Fin 1 → V => T (c 0) := by unfold T p 𝒜; prove_def
  have hTd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => T (f c) :=
    fun hf => hTd.subst (t := fun _ => _) fun _ => hf
  have hA : ∀ b, b ∈ A ↔ b ∈ app F q ∧ T b ∈ trf (𝔻 Y) (cnU Y) := fun b => mem_sep (by prove_def)
  have hTx : ∀ b x, x ∈ T b ↔ x ∈ funcs omega (𝔻 Y) ∧ b ∈ p x := fun b x => mem_sep (by
    unfold p 𝒜; prove_def)
  let T' : V → V := fun b => if T b ∈ trf (𝔻 Y) (cnU Y) then T b else funcs omega (𝔻 Y) \ T b
  have hTd₁ : DT fun c : Fin 1 → V => T' (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  have hTd₂ : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => T' (f c) :=
    fun hf => hTd₁.subst (t := fun _ => _) fun _ => hf
  have h3 := hcc.inter hT (hc q hq) (F := T') (fun b _ => by
    by_cases h4 : T b ∈ trf (𝔻 Y) (cnU Y)
    · simpa only [T', ite_eq_left h4] using h4
    · simpa only [T', ite_eq_right h4] using (hT.dich _ fun x hx => ((hTx b x).1 hx).1).resolve_left h4) hTd₁
  -- this is the first new subset for almost all further terms
  obtain ⟨x, hx⟩ : ∃ x, x ∈ sep (funcs omega (𝔻 Y)) (fun x => ovt q x ∈ funcs omega (𝔻 Y) \
      sep (funcs omega (𝔻 Y)) (fun D => ∀ a, a ⊆ app F (rst D n) →
        IsOD (opair Y D) a → IsOD (opair Y (rst D n)) a)) ∩
          sep (funcs omega (𝔻 Y)) (fun x => ∀ b, b ∈ app F q → x ∈ T' b) := by
    by_contra h4
    exact hT.ne (eq_empty_iff.2 (fun x hx => h4 ⟨x, hx⟩) ▸ hT.inter _ _ h2 h3)
  obtain ⟨h4, h5⟩ := mem_inter.1 hx
  obtain ⟨h6, h7⟩ := hp x h4
  obtain ⟨hxf, h5⟩ := (mem_sep (by prove_def)).1 h5
  have h8 : p x = A := SetModel.ext fun b => Iff.trans ⟨fun hb => ⟨h6 b hb, by_contra fun h9 => by
    have h10 := h5 b (h6 b hb)
    simp only [T', ite_eq_right h9] at h10
    exact (mem_sdiff.1 h10).2 ((hTx b x).2 ⟨hxf, hb⟩)⟩, fun ⟨hb, h9⟩ => by
    have h10 := h5 b hb
    simp only [T', ite_eq_left h9] at h10
    exact ((hTx b x).1 h10).2⟩ (hA b).symm
  -- it is definable from `Y` and `q`
  refine h7 (h8 ▸ ?_)
  have hY : IsOD (opair Y q) Y := .of_opair_left (.self Y)
  exact IsOD.op₃ (F := fun _ Y q F => sep (app F q) fun b => sep (funcs omega (𝔻 Y)) (fun x =>
    b ∈ pick (opair Y (ovt q x)) fun a => a ⊆ app F q ∧ ¬ IsOD (opair Y q) a) ∈ trf (𝔻 Y) (cnU Y))
    (by prove_up) hY (.of_opair_right (.self q)) (hY.trans hF)

end DerivedModel
