module

public import DerivedModel.Section8.Lemma8_3Levels
public import DerivedModel.Section8.Lemma8_3Scale
public import DerivedModel.Section8.Remark8_4Level
public import DerivedModel.Section8.Theorem8_1Reflection

/-!
# Ordinal definability in the levels over initial segments of the Wadge order

* `exists_lvDef_power`: if every set is in `L(P(ℝ))`, then an ordinal definable set is defined from
  ordinals in a level `L_β(P(ℝ))`. This is a `Σ₁` statement about the set and `P(ℝ)`
  (`s1_exists_lvDef`).
* `exists_odIn_of_lvDef`: under `AD` and dependent choice for the reals, let `P` be a set of sets of
  reals that is closed under Wadge reducibility and is not all of `P(ℝ)`. A set that is defined from
  ordinals in a level `L_β(P)` is ordinal definable in `L(B, ℝ)` for some set `B` of reals. The set
  `B` codes a set `C ∉ P` and the reals `r` such that the preimage of `C` with the code `r` is in
  `P`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Levels

variable {V : Type u} [L.Structure V] [IsZF V] {A P q z : V}

/-- **Ordinal definable sets are defined in a level**, if every set is in `L(P(ℝ))`. -/
theorem exists_lvDef_power (hL : ∀ z : V, InL (power (Rl V)) z) (h : IsOD q z) :
    ∃ β α ξ m, LvDef (power (Rl V)) q β α ξ m z := by
  obtain ⟨α, ξ, m, hα, hξ, hm, hz⟩ := h.exists_odc
  obtain ⟨β, hβ, h1, h2, h3⟩ :=
    InL.exists_stage (X := power (Rl V)) odcFormula.{u} ![z, q, α, ξ, m] fun _ => hL _
  have h4 : ∀ {α : V}, IsOrd α → α ∈ Lv (power (Rl V)) β → α ∈ β := fun hα h => by
    rw [h1] at h
    have := (mem_Vs hβ.1).1 ((mem_sep).1 h).1
    rwa [rk_ord hα] at this
  refine ⟨β, α, ξ, m, hβ.1, h4 hα (h2 2), h4 hξ (h2 3), hm, h2 1, h2 0, fun y hy => ?_⟩
  rw [h3 ![y, q, α, ξ, m] fun i => by
    fin_cases i <;> [exact hy; exact h2 1; exact h2 2; exact h2 3; exact h2 4] ]
  rw [rC_of_forall hL, realize_odcFormula, ← hz]

/-- The statement that `a` is defined from ordinals in a level of the hierarchy over `p` is `Σ₁`. -/
theorem s1_exists_lvDef : S1.{u} fun A (c : Fin 2 → A) => ∃ β α ξ m, LvDef (c 1) ∅ β α ξ m (c 0) := by
  have h : S1.{u} fun A (c : Fin 6 → A) => LvDef (c 1) ∅ (c 2) (c 3) (c 4) (c 5) (c 0) :=
    (D1.lvDef (.var 1) (by prove_s1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 0)).pos
  exact .ex (.ex (.ex (.ex h)))

/-- A nonempty set of sets of reals that is closed under Wadge reducibility is a closed family. -/
theorem isClFam_of_wLe (hP : P ⊆ power (Rl V)) (hA : A ∈ P)
    (hW : ∀ B C, C ∈ P → B ⊆ Rl V → WLe B C → B ∈ P) : IsClFam P where
  sub B hB := mem_power.1 (hP B hB)
  univ := by
    refine hW _ A hA (Subset.refl _) (wLe_iff.2 ⟨Subset.refl _, ?_⟩)
    have h0 : cstR (∅ : V) ∈ Rl V := cstR_mem empty_mem_omega
    refine ⟨_, (isLip_const h0).isCts, ?_⟩
    by_cases h : cstR ∅ ∈ A
    · exact .inl fun x hx => by rw [app_lam hx]; exact iff_of_true hx h
    · exact .inr fun x hx => by rw [app_lam hx]; exact iff_of_true hx h
  compl B hB := hW _ B hB (fun x hx => (mem_sdiff.1 hx).1) (wLe_iff.2 ⟨fun x hx => (mem_sdiff.1 hx).1, _, isCts_id,
    .inr fun x hx => by rw [app_lam hx, mem_sdiff, and_iff_right hx]⟩)
  pre B f hB hf := hW _ B hB (pre_subset _ _ _) ⟨f, hf.isCts, .inl rfl⟩

/-- **From levels over an initial segment of the Wadge order to models `L(B, ℝ)`.** -/
theorem exists_odIn_of_lvDef (hAD : AD V) (hdc : DCon (Rl V)) (hP : P ⊆ power (Rl V)) (hPn : P ≠ power (Rl V))
    (hW : ∀ B C, C ∈ P → B ⊆ Rl V → WLe B C → B ∈ P) (hA : A ∈ P) {β α ξ m : V}
    (h : LvDef P ∅ β α ξ m A) : ∃ B, B ⊆ Rl V ∧ ODIn B ∅ A := by
  -- the sets in `P` are the preimages of one set `C` with the codes in a set `D` of reals
  obtain ⟨C, hC, hCP⟩ : ∃ C, C ⊆ Rl V ∧ C ∉ P := by
    by_contra hcon
    exact hPn (Subset.antisymm hP fun C hC => by_contra fun h1 => hcon ⟨C, mem_power.1 hC, h1⟩)
  obtain ⟨D, hD⟩ : ∃ D, D = sep (Rl V) fun r => rd C r ∈ P := ⟨_, rfl⟩
  have hDm : ∀ r, r ∈ D ↔ r ∈ Rl V ∧ rd C r ∈ P := fun r => by rw [hD, mem_sep]
  have hDR : D ⊆ Rl V := fun r hr => ((hDm r).1 hr).1
  have hPD : ∀ B, B ∈ P ↔ ∃ r, r ∈ D ∧ B = rd C r := fun B => by
    constructor
    · intro hB
      have hBR := mem_power.1 (hP B hB)
      have h1 : WLe B C := (hAD.wLe_total hBR hC).resolve_right fun h2 => hCP (hW _ _ hB hC h2)
      obtain ⟨r, hr, -, rfl⟩ := h1.exists_rd
      exact ⟨r, (hDm r).2 ⟨hr, hB⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact ((hDm r).1 hr).2
  obtain ⟨B, hB⟩ : ∃ B, B = jn2 C D := ⟨_, rfl⟩
  have hBR : B ⊆ Rl V := hB ▸ jn2_subset _ _
  refine ⟨B, hBR, ?_⟩
  -- the submodel `L(B, ℝ)` contains `P`
  obtain ⟨e, he⟩ : ∃ e, e = InL.emb (opair B (Rl V)) := ⟨_, rfl⟩
  have hR' : ∀ x, x ∈ Rl V → ∃ y, e y = x := fun x hx => he ▸ InL.exists_real B hx
  have hR : e (Rl _) = Rl V := e.map_Rl_eq hR'
  have hO : ∀ {γ : V}, IsOrd γ → ∃ γ', e γ' = γ := fun hγ => he ▸ InL.exists_ord _ hγ
  have heB : e (InL.set B) = B := by rw [he]; rfl
  obtain ⟨C', hC'⟩ : ∃ C', e C' = C :=
    ⟨DerivedModel.secR (InL.set B) (num 0), by rw [map_sct₂ e hR, heB, hB, sct_jn2_zero hC]⟩
  obtain ⟨D', hD'⟩ : ∃ D', e D' = D :=
    ⟨DerivedModel.secR (InL.set B) (num 1), by rw [map_sct₂ e hR, heB, hB, sct_jn2_one hDR]⟩
  obtain ⟨P', hP'⟩ : ∃ P', e P' = P := ⟨repl D' (rd C'), SetModel.ext fun z => by
    rw [hPD, e.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨r, hr, rfl⟩ := (mem_repl).1 hw
      exact ⟨e r, hD' ▸ e.mem_iff.2 hr, by rw [e.map_rd hR, hC']⟩
    · rintro ⟨r, hr, rfl⟩
      rw [← hD'] at hr
      obtain ⟨r', hr', rfl⟩ := e.mem_map.1 hr
      exact ⟨rd C' r', (mem_repl).2 ⟨r', hr', rfl⟩, by rw [e.map_rd hR, hC']⟩⟩
  -- the definition of `A` holds in the submodel
  have hcl : IsClFam P' := (e.isClFam_iff hR).1 (hP' ▸ isClFam_of_wLe hP hA hW)
  obtain ⟨A', -, hA'⟩ := e.mem_map.1 (hP' ▸ hA : A ∈ e P')
  have hβ := h.1
  obtain ⟨β', rfl⟩ := hO hβ
  obtain ⟨α', rfl⟩ := hO (hβ.mem h.2.1)
  obtain ⟨ξ', rfl⟩ := hO (hβ.mem h.2.2.1)
  obtain ⟨m', rfl⟩ := hO (isOrd_omega.mem h.2.2.2.1)
  have h1 : LvDef P' ∅ β' α' ξ' m' A' := by
    have h2 : D1.{u} fun A (c : Fin 7 → A) => LvDef (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) :=
      D1.lvDef (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
    refine (h2.endEmb_iff e ![P', ∅, β', α', ξ', m', A']).1 ?_
    change LvDef (e P') (e ∅) (e β') (e α') (e ξ') (e m') (e A')
    rwa [hP', e.map_empty, ← hA']
  have h2 := h1.isOD (e.ad hR' hAD) (e.dcon_Rl hR' hdc) hcl
  rw [he] at hA'
  exact ⟨∅, A', by rw [← InL.emb_apply, EndEmb.map_empty], hA'.symm, h2⟩

end Levels

end DerivedModel
