module

public import DerivedModel.Section6.HomWadge
public import DerivedModel.Section7.HomstarScales
public import DerivedModel.Section8.Lemma8_3Wadge

/-!
# The Wadge order of `Hom*`

Facts on the Wadge order of `Hom*` for the proof of Lemma 7.4 of J. R. Steel, *The derived model
theorem*. They hold for `Hom_{<l}` in the models `V[G ↾ α]`, and pass to the derived model by Lemma
7.3.

* `exists_common_isStar`: two sets in `Hom*` are `A*` and `B*` for sets `A` and `B` of the same
  model `V[G ↾ α]`.
* `exists_join_Homstar`: two sets in `Hom*` are the sections of one set in `Hom*`.
* `homstar_wLe_total`: the Wadge order of `Hom*` is total ("`Hom*` is semi-linearly ordered by `≤_w`
  by Lemma 7.3").
* `mem_Homstar_of_wLe`: `Hom*` is closed under Wadge reductions that are coded by reals in `ℝ*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α γ : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)} {K' : Generic (levyCol γ)}

/-- The set `A*` does not depend on the model in which `A` is considered. -/
theorem IsStar.step (hl : IsLimWoodin l) (hα : α ∈ l) (hγ : γ ∈ l) (h : IsRestr G K) (h' : IsRestr G K') (hαγ : α ⊆ γ)
    {A : K.Ext} {A' : G.Ext} (hA : IsStar h A A') :
    ∃ A₂ : K'.Ext, A₂ ∈ HomLt (K'.chkEmb l) omega ∧ IsStar h' A₂ A' := by
  obtain ⟨Y, T, hT, -, rfl⟩ := hA
  have h1 := hT.step hl hα hγ h h' hαγ
  refine ⟨proj (h.step h' hαγ T) (h.step h' hαγ Y), ?_, _, _, h1, rfl, by rw [h.emb_step, h.emb_step]⟩
  rw [homLt_eq_uBk (hl.ext (sizeLt_levyCol hl hγ) K')]
  exact mem_UBk.2 ⟨_, _, h1, rfl⟩

/-- Two sets in `Hom*` come from the same model `V[G ↾ γ]`. The index `γ` can be chosen above a
given `α`. -/
theorem exists_common_isStar (hl : IsLimWoodin l) (hα : α ∈ l) {A B : G.Ext} (hA : A ∈ Homstar G)
    (hB : B ∈ Homstar G) : ∃ γ, γ ∈ l ∧ α ⊆ γ ∧ ∃ (K' : Generic (levyCol γ)) (h' : IsRestr G K') (A₀ B₀ : K'.Ext),
      A₀ ∈ HomLt (K'.chkEmb l) omega ∧ B₀ ∈ HomLt (K'.chkEmb l) omega ∧ IsStar h' A₀ A ∧ IsStar h' B₀ B := by
  have hlO := hl.1.1
  obtain ⟨β₁, hβ₁, K₁, h₁, A₁, -, hA₁⟩ := (mem_Homstar_iff_exists_isStar hl _).1 hA
  obtain ⟨β₂, hβ₂, K₂, h₂, B₁, -, hB₁⟩ := (mem_Homstar_iff_exists_isStar hl _).1 hB
  obtain ⟨γ₁, hγ₁, h3, h4, -, -⟩ := exists_later G hlO hβ₁ hβ₂
  obtain ⟨γ, hγ, h5, h6, K', h'⟩ := exists_later G hlO hγ₁ hα
  obtain ⟨A₀, hA₀, hA₂⟩ := hA₁.step hl hβ₁ hγ h₁ h' fun z hz => h5 z (h3 z hz)
  obtain ⟨B₀, hB₀, hB₂⟩ := hB₁.step hl hβ₂ hγ h₂ h' fun z hz => h5 z (h4 z hz)
  exact ⟨γ, hγ, h6, K', h', A₀, B₀, hA₀, hB₀, hA₂, hB₂⟩

/-- Two sets in `Hom_{<l}` are the sections of one set in `Hom_{<l}`, by Corollary 3.4. -/
theorem exists_join_HomLt {W : Type u} [L.Structure W] [Countable W] [IsZFC W] {l A B : W} (hl : IsLimWoodin l)
    (hA : A ∈ HomLt l omega) (hB : B ∈ HomLt l omega) : ∃ E, E ∈ HomLt l omega ∧ tsec 0 E = A ∧ tsec 1 E = B := by
  obtain ⟨F, hF, h2⟩ := exists_fn_of_unique (R := fun m g => (m = ∅ ∧ g = A) ∨ (m ≠ ∅ ∧ g = B))
    (omega : W) (fun m _ => (em (m = ∅)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩)
    (by rintro m - g g' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩) <;>
          first | rfl | exact (h h').elim | exact (h' h).elim)
  obtain ⟨D, hD, h3⟩ := exists_code_HomLt hl (hF.isFunc fun m hm => by
    rcases h2 m hm with ⟨-, h4⟩ | ⟨-, h4⟩ <;> rw [h4]
    exacts [hA, hB])
  have h0 : app F (num 0) = A := (h2 ∅ empty_mem_omega).elim (fun h => h.2) fun h => (h.1 rfl).elim
  have h1 : app F (num 1) = B :=
    (h2 _ (num_mem_omega 1)).elim (fun h => (succ_ne_empty _ h.1).elim) fun h => h.2
  have key : ∀ (i : ℕ) (C : W), C ⊆ Rl W → app F (num i) = C → tsec i D = C := fun i C hC h4 =>
    SetModel.ext fun x => by
      rw [mem_tsec, SetModel.mk, cstR, ← h4]
      exact ⟨fun h5 => (h3 _ x (num_mem_omega i) h5.1).2 h5.2, fun h5 =>
        ⟨hC x (h4 ▸ h5), (h3 _ x (num_mem_omega i) (hC x (h4 ▸ h5))).1 h5⟩⟩
  exact ⟨D, hD, key 0 A (mem_HomLt.1 hA).1 h0, key 1 B (mem_HomLt.1 hB).1 h1⟩

/-- The sections of `E*` are the sets `(tsec i E)*`. -/
theorem IsStar.tsec_eq (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) (i : ℕ) {E : K.Ext} {E' A' : DerivedM G}
    (hE : IsStar h E E') (hA : IsStar h (tsec i E) A') (hA' : (A' : G.Ext) ∈ Homstar G) : tsec i E' = A' := by
  obtain ⟨φ, hφ⟩ := exists_formula_tsec.{u} i
  have h4 := (hφ ⟨DerivedM G⟩ ![E', A']).1 ((hcSat_isStar_pair hl hα h hE hA φ ![] ![] fun i => i.elim0).1
    ((hφ ⟨K.Ext⟩ ![E, tsec i E]).2 fun x _ => Iff.rfl))
  exact SetModel.ext fun x => ⟨fun hx => (h4 x (mem_tsec.1 hx).1).2 hx, fun hx =>
    (h4 x (subset_Rl_of_mem_Homstar hl hA' x hx)).1 hx⟩

/-- **Joins in `Hom*`.** Two sets in `Hom*` are the sections of one set in `Hom*`. Every statement
about sections of sets in `Hom_{<l}` of the models `V[G ↾ γ]` with quantifiers over the reals holds
for this set. -/
theorem exists_join_Homstar (hl : IsLimWoodin l) (hα : α ∈ l) {A B : DerivedM G} (hA : (A : G.Ext) ∈ Homstar G)
    (hB : (B : G.Ext) ∈ Homstar G) : ∃ E : DerivedM G, (E : G.Ext) ∈ Homstar G ∧ tsec 0 E = A ∧ tsec 1 E = B ∧
      ∃ γ, γ ∈ l ∧ α ⊆ γ ∧ ∃ (K' : Generic (levyCol γ)) (h' : IsRestr G K') (E₀ : K'.Ext),
        E₀ ∈ HomLt (K'.chkEmb l) omega ∧ IsStar h' E₀ E ∧ tsec 0 E₀ ∈ HomLt (K'.chkEmb l) omega ∧
          tsec 1 E₀ ∈ HomLt (K'.chkEmb l) omega := by
  obtain ⟨γ, hγ, hαγ, K', h', A₀, B₀, hA₀, hB₀, hA₁, hB₁⟩ := exists_common_isStar hl hα hA hB
  obtain ⟨E₀, hE₀, rfl, rfl⟩ := exists_join_HomLt (hl.ext (sizeLt_levyCol hl hγ) K') hA₀ hB₀
  obtain ⟨E, hE, hE₁⟩ := exists_isStar hl hγ h' hE₀
  exact ⟨E, hE, hE₁.tsec_eq hl hγ h' 0 hA₁ hA, hE₁.tsec_eq hl hγ h' 1 hB₁ hB, γ, hγ, hαγ, K', h', E₀, hE₀, hE₁,
    hA₀, hB₀⟩

local macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.mem_tsec ?_)

/-- The Wadge order of the sections of a set is given by a formula with quantifiers over the reals.
-/
theorem ur_wLe_tsec (i j : ℕ) : UR.{u} fun A E (_ : Fin 0 → A) => WLe (tsec i E) (tsec j E) := by
  have h : UR.{u} fun (A : ZModel.{u}) E (_ : Fin 0 → A) =>
      ∃ c, c ∈ Rl A ∧ CtsCode c ∧ ∀ x, x ∈ Rl A → (x ∈ tsec i E ↔ (app c ∅ = ∅ ↔ cf (odd c) x ∈ tsec j E)) := by
    unfold CtsCode
    prove_ur
  exact h.congr fun A E c _ => (wLe_iff_isRd (tsec_subset _ _)).symm

/-- **The Wadge order of `Hom*` is total.** The paper: "`Hom*` is semi-linearly ordered by `≤_w` by
Lemma 7.3". The continuous reductions are coded by reals in `ℝ*` (footnote 14). -/
theorem homstar_wLe_total (hl : IsLimWoodin l) {A B : DerivedM G} (hA : (A : G.Ext) ∈ Homstar G)
    (hB : (B : G.Ext) ∈ Homstar G) : WLe A B ∨ WLe B A := by
  obtain ⟨E, -, rfl, rfl, γ, hγ, -, K', h', E₀, hE₀, hE₁, h0, h1⟩ :=
    exists_join_Homstar hl (empty_mem_lim hl.1) hA hB
  exact (UR.isStar_iff₀ (P := fun _ E => WLe (tsec 0 E) (tsec 1 E) ∨ WLe (tsec 1 E) (tsec 0 E))
    ((ur_wLe_tsec 0 1).or (ur_wLe_tsec 1 0)) hl hγ h' hE₀ hE₁).1
      (HomLt.wLe_total (hl.ext (sizeLt_levyCol hl hγ) K') h0 h1)

/-- **`Hom*` is closed under Wadge reducibility.** The code of the reduction is in some `V[G ↾ γ]`,
and `Hom_{<l}` of this model is closed under Wadge reducibility. -/
theorem mem_Homstar_of_wLe (hl : IsLimWoodin l) {A B : DerivedM G} (hA : (A : G.Ext) ∈ Homstar G) (h : WLe B A) :
    (B : G.Ext) ∈ Homstar G := by
  obtain ⟨c, hc, hc', rfl⟩ := h.exists_rd
  obtain ⟨β, hβ, K₁, h₁, c₁, hc₁, hcc⟩ := exists_stage hl.1.1 ((mem_Rl_derivedM_iff hl.1 G c).1 hc)
  obtain ⟨γ, hγ, hβγ, K', h', A₀, -, hA₀, -, hA₁, -⟩ := exists_common_isStar hl hβ hA hA
  have hl' := hl.ext (sizeLt_levyCol hl hγ) K'
  have hc₂ : h₁.step h' hβγ c₁ ∈ Rl K'.Ext := (h₁.step h' hβγ).mem_Rl_iff.2 hc₁
  have hcc' : (c : G.Ext) = h'.emb (h₁.step h' hβγ c₁) := by rw [h₁.emb_step]; exact hcc
  generalize h₁.step h' hβγ c₁ = c₂ at hc₂ hcc'
  -- the reduction in `V[G ↾ γ]`
  have h2 : IsCts (lam (Rl K'.Ext) (cf (odd c₂))) := by
    have h3 : UR.{u} fun A (_ : A) (c : Fin 1 → A) => IsCts (lam (Rl A) (cf (odd (c 0)))) := UR.ctsCode
    refine (UR.isStar_iff h3 hl hγ h' hA₀ hA₁ (x := ![c₂]) (x' := ![c]) (fun i => ?_) fun i => ?_).2 hc'
    · fin_cases i; exact hc₂
    · fin_cases i; exact hcc'
  have hB₀ : rd A₀ c₂ ∈ HomLt (K'.chkEmb l) omega := HomLt.of_wLe hl' hA₀ (rd_wLe h2)
  obtain ⟨E₀, hE₀, h4, h5⟩ := exists_join_HomLt hl' hB₀ hA₀
  obtain ⟨E, -, hE⟩ := exists_isStar hl hγ h' hE₀
  obtain ⟨B', hB', hB₁⟩ := exists_isStar hl hγ h' hB₀
  have h6 : tsec 0 E = B' := hE.tsec_eq hl hγ h' 0 (h4 ▸ hB₁) hB'
  have h7 : tsec 1 E = A := hE.tsec_eq hl hγ h' 1 (h5 ▸ hA₁) hA
  have h8 : UR.{u} fun A E (c : Fin 1 → A) => ∀ x, x ∈ Rl A →
      (x ∈ tsec 0 E ↔ (tg (c 0) = ∅ ↔ cf (odd (c 0)) x ∈ tsec 1 E)) := by
    prove_ur
  have h9 := (UR.isStar_iff h8 hl hγ h' hE₀ hE (x := ![c₂]) (x' := ![c])
    (fun i => by fin_cases i; exact hc₂) fun i => by fin_cases i; exact hcc').1 fun x hx => by
      rw [h4, h5, mem_rd, and_iff_right hx]; rfl
  rw [h6, h7] at h9
  rw [show rd A c = B' from SetModel.ext fun x => by
    rw [mem_rd]
    exact ⟨fun h => (h9 x h.1).2 h.2, fun h => ⟨subset_Rl_of_mem_Homstar hl hB' x h,
      (h9 x (subset_Rl_of_mem_Homstar hl hB' x h)).1 h⟩⟩]
  exact hB'

end DerivedModel
