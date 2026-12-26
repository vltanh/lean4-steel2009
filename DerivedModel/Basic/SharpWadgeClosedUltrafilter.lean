module

public import DerivedModel.Basic.SharpWadgeClosedEmbedding
public import SetModel.Reflection.SectionTrees
public import SetModel.Determinacy.ExistsPartitionCardinals
public import SetModel.Determinacy.NotExists

/-!
# Ultrafilters that are complete over `L(P)`, under AD

Let `P` be the set of the sets of reals of `L(P)`, let `ℝ ∈ P`, and let `D` be a set of reals outside of `P`. Under
AD and dependent choice for the reals, some ordinal has an ultrafilter that is complete over `L(P)`
(`Sharp.PropCl.exists_isCplUlt`). The ordinal is a partition cardinal `κ` above `Θ` of `L(P)` and above the Wadge
rank of `D`, and the ultrafilter is the partition measure for the exponent `ω`.

The completeness for a family `⟨S_α : α < κ⟩` in `L(P)` of sets that meet `P` has two steps. The least Wadge rank of
an element of `S_α ∩ P` is constant almost everywhere, so there is one `A ∈ P` such that `S_α` has an element that is
reducible to `A`. The set `T_α` of the codes of these reductions is an element of `P`, its Wadge rank is constant
almost everywhere, and the least index of `T_α` in the sequence is given by a norm in `L(P)` on codes of reductions.
So the least index has fewer than `κ` values almost everywhere, and `T_α` is constant almost everywhere.

The step from Wadge ranks to one code is the completeness for families indexed by the reals of J. R. Steel, *The
derived model theorem*, p. 313, footnote 15, for `L(P)` in place of `L(C, ℝ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {κ μ P D S : V}

/-! ### The ultrafilter on a partition cardinal -/

section Lrg

variable {Q R : V → Prop} (hμ : IsUltOn κ μ)
include hμ

theorem lrg_and (hQ : Lrg μ Q) (hR : Lrg μ R) : Lrg μ fun α => Q α ∧ R α :=
  let ⟨X, hX, h1⟩ := hQ; let ⟨Y, hY, h2⟩ := hR
  ⟨X ∩ Y, hμ.inter X Y hX hY, fun α hα => ⟨h1 α (mem_inter.1 hα).1, h2 α (mem_inter.1 hα).2⟩⟩

theorem lrg_mono (hQ : Lrg μ Q) (h : ∀ α, α ∈ κ → Q α → R α) : Lrg μ R :=
  let ⟨X, hX, h1⟩ := hQ; ⟨X, hX, fun α hα => h α (hμ.sub X hX α hα) (h1 α hα)⟩

theorem exists_of_lrg (hQ : Lrg μ Q) : ∃ α, α ∈ κ ∧ Q α := by
  obtain ⟨X, hX, h1⟩ := hQ
  obtain ⟨α, hα⟩ := nonempty_iff.1 fun h => hμ.ne (h ▸ hX)
  exact ⟨α, hμ.sub X hX α hα, h1 α hα⟩

theorem lrg_iff_sep (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : Lrg μ Q ↔ sep κ Q ∈ μ := by
  have hm : ∀ α, α ∈ sep κ Q ↔ α ∈ κ ∧ Q α := fun α => mem_sep
  exact ⟨fun ⟨X, hX, h1⟩ => hμ.up X _ hX (fun α hα => (hm α).2 ⟨hμ.sub X hX α hα, h1 α hα⟩)
    fun α hα => ((hm α).1 hα).1, fun h => ⟨_, h, fun α hα => ((hm α).1 hα).2⟩⟩

theorem lrg_of (h : ∀ α, α ∈ κ → Q α) : Lrg μ Q := ⟨κ, hμ.top_mem, h⟩

end Lrg

/-- The ultrafilter `μ` on `κ` is `κ`-complete, for functions that are almost everywhere below an ordinal less than
`κ`, and contains no singleton. -/
structure IsCplOn (κ μ : V) : Prop where
  ult : IsUltOn κ μ
  const : ∀ ρ f : V, ρ ∈ κ → (Lrg μ fun α => app f α ∈ ρ) → ∃ ξ, ξ ∈ ρ ∧ Lrg μ fun α => app f α = ξ
  single : ∀ ξ, ξ ∈ κ → ¬ Lrg μ fun α => α = ξ

/-- A partition cardinal has a complete ultrafilter without singletons: the partition measure for the exponent `ω`. -/
theorem exists_isCplOn (hκ : IsPC κ) : ∃ μ, IsCplOn κ μ := by
  classical
  have hsm := hκ.smallCard
  have hκO := hsm.isOrd
  have h0ω := empty_mem_omega (V := V)
  have h1κ : succ (∅ : V) ∈ κ := hκO.trans (succ_mem_omega h0ω) hsm.2.1
  have h0 : ∅ ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
  have hR : IsWellOn (memR (succ (∅ : V))) (succ ∅) := isWellOn_memR (hκO.mem h1κ)
  have hS : SizeLt (succ (∅ : V)) κ := ⟨_, h1κ, .refl _⟩
  have hU := isUltOn_pm hκ hR hS
  have hUm := hU.map (Z' := κ) (F := fun k => app k ∅) (by prove_def) fun k hk => (mem_funcs.1 hk).app_mem h0
  have hm : ∀ X, X ∈ sep (power κ) (fun X => sep (funcs (succ ∅) κ) (fun k => app k ∅ ∈ X) ∈
      pm κ (memR (succ ∅)) (succ ∅)) ↔ X ⊆ κ ∧ sep (funcs (succ ∅) κ) (fun k => app k ∅ ∈ X) ∈
      pm κ (memR (succ ∅)) (succ ∅) := fun X => by rw [mem_sep, mem_power]
  refine ⟨_, hUm, fun ρ f hρ hf => ?_, fun ξ hξ h => ?_⟩
  · obtain ⟨α₀, -, h10⟩ := exists_of_lrg hUm hf
    have hd : DT fun c : Fin 1 → V => if app f (c 0) ∈ ρ then app f (c 0) else app f α₀ :=
      .ite (by prove_def) (by prove_def) (by prove_def)
    let F : V → V := fun α => if app f α ∈ ρ then app f α else app f α₀
    have hF : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
      hd.subst (t := fun _ => _) fun _ => hf
    have hFρ : ∀ α, F α ∈ ρ := fun α => by
      by_cases h : app f α ∈ ρ
      · simpa only [F, ite_eq_left h] using h
      · simpa only [F, ite_eq_right h] using h10
    obtain ⟨C, hC, h1⟩ := exists_constant hκ hR hS hρ (F := fun k => F (app k ∅)) (hF (by prove_def))
      fun k _ => hFρ _
    obtain ⟨k₀, hk₀⟩ := exists_ofType hsm hR hS hC
    have hm2 : ∀ α, α ∈ sep κ (fun α => F α = F (app k₀ ∅)) ↔ α ∈ κ ∧ F α = F (app k₀ ∅) := fun α =>
      mem_sep (DP.eq (hF (.var 0)) (.const _))
    have h2 : Lrg (sep (power κ) fun X => sep (funcs (succ ∅) κ) (fun k => app k ∅ ∈ X) ∈
        pm κ (memR (succ ∅)) (succ ∅)) fun α => F α = F (app k₀ ∅) := by
      refine ⟨sep κ fun α => F α = F (app k₀ ∅), (hm _).2 ⟨fun α hα => ((hm2 α).1 hα).1,
        mem_pm.2 ⟨fun k hk => ((mem_sep).1 hk).1, C, hC, fun k hk => ?_⟩⟩, fun α hα => ((hm2 α).1 hα).2⟩
      have hkf := hk.mem_funcs hsm hC.1
      exact (mem_sep).2 ⟨hkf, (hm2 _).2 ⟨(mem_funcs.1 hkf).app_mem h0, h1 k k₀ hk hk₀⟩⟩
    refine ⟨_, hFρ (app k₀ ∅), lrg_mono hUm (lrg_and hUm hf h2) fun α _ h => ?_⟩
    rw [← h.2]; exact (ite_eq_left h.1).symm
  · obtain ⟨X, hX, h1⟩ := h
    obtain ⟨-, C, hC, h2⟩ := mem_pm.1 ((hm X).1 hX).2
    obtain ⟨h, hh, h3⟩ := exists_incOn hsm hR hS hC (hsm.succ_mem hξ)
    have h4 := h1 _ ((mem_sep).1 (h2 _ ⟨h, hh, rfl⟩)).2
    have h5 : ξ ∈ app (bs (succ ∅) h) ∅ := (mem_app_bs h0).2
      ⟨∅, h0ω, h3 _ (opair_mem_prod.2 ⟨h0, h0ω⟩) ξ (mem_succ.2 (.inr rfl))⟩
    exact mem_irrefl _ (h4 ▸ h5 : ξ ∈ ξ)

/-! ### The least index of a set in a sequence -/

/-- Let `T` be a sequence of sets of reals of length `κ`. A norm of length less than `Θ` on the codes of the
reductions to `A` separates the codes of different sets of the sequence. -/
theorem exists_index {θ : V} (hθ : IsTheta θ) (κ T A : V) : ∃ g α, α ∈ θ ∧ IsFunc g (Rl V) α ∧
    ∀ c c' β β', c ∈ Rl V → c' ∈ Rl V → β ∈ κ → β' ∈ κ → IsOrd κ → app T β = rd A c → app T β' = rd A c' →
      app g c = app g c' → rd A c = rd A c' := by
  let h : V → V := fun c => lst fun β => β ∈ κ ∧ app T β = rd A c
  have hO : ∀ c, IsOrd (h c) := fun c => isOrd_lst _
  have hd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => h (f c) := fun hf => by prove_def
  obtain ⟨g, α, hg, h1⟩ := exists_norm (X := Rl V) (R := fun x y => h x ⊆ h y)
    (fun x y _ _ => ((hO x).mem_or_subset (hO y)).imp_left fun h2 => (hO y).1 _ h2)
    (fun x y z _ _ _ h2 h3 w hw => h3 w (h2 w hw)) (fun B _ ⟨x, hx⟩ => by
      obtain ⟨γ, -, ⟨y, hy, h2⟩, h3⟩ := (hO x).exists_least (P := fun γ => ∃ y, y ∈ B ∧ h y = γ) ⟨x, hx, rfl⟩
        (.ex (.and (.mem (.var _) (.const _)) (.eq (hd (.var _)) (.var _))))
      refine ⟨y, hy, fun z hz => ?_⟩
      rcases (hO z).mem_or_subset (hO y) with h4 | h4
      · exact (h3 _ (h2 ▸ h4) ⟨z, hz, rfl⟩).elim
      · exact h4) (DP.subset (hd (.var 0)) (hd (.var 1)))
  refine ⟨g, α, hg.mem_theta hθ, hg.2.1, fun c c' β β' hc hc' hβ hβ' hκ h2 h3 h4 => ?_⟩
  have h5 : h c = h c' := SetModel.ext fun z =>
    ⟨(h1 c c' hc hc').2 (h4 ▸ Subset.refl _) z, (h1 c' c hc' hc).2 (h4 ▸ Subset.refl _) z⟩
  have h6 := (lst_spec (P := fun β => β ∈ κ ∧ app T β = rd A c) (hκ.mem hβ) ⟨hβ, h2⟩).2.1.2
  have h7 := (lst_spec (P := fun β => β ∈ κ ∧ app T β = rd A c') (hκ.mem hβ') ⟨hβ', h3⟩).2.1.2
  change app T (h c) = _ at h6
  change app T (h c') = _ at h7
  rw [← h6, ← h7, h5]

/-! ### Proper classes of sets of reals -/

/-- `P` is the set of the sets of reals of `L(P)` and contains `ℝ`, and `D` is a set of reals that is not in `P`. -/
structure PropCl (P D : V) : Prop where
  sub : ∀ B, B ∈ P → B ⊆ Rl V
  mem : ∀ B, B ⊆ Rl V → InL P B → B ∈ P
  real : Rl V ∈ P
  sub_right : D ⊆ Rl V
  notMem : D ∉ P

namespace PropCl

theorem inL_of_mem {B : V} (hB : B ∈ P) : InL P B := (inL_self P).mem hB

variable (h : PropCl P D)
include h

theorem emb_Rl : InL.emb P (Rl _) = Rl V :=
  EndEmb.map_Rl_eq _ fun x hx => ⟨⟨x, (inL_of_mem h.real).mem hx⟩, rfl⟩

/-- `P` is closed under reductions with codes. -/
theorem rd_mem {A c : V} (hA : A ∈ P) (hc : c ∈ Rl V) : rd A c ∈ P := by
  let e := InL.emb P
  let A' : classSub (InL P) := ⟨A, inL_of_mem hA⟩
  let c' : classSub (InL P) := ⟨c, (inL_of_mem h.real).mem hc⟩
  have h1 : e (rd A' c') = rd A c := e.map_rd h.emb_Rl A' c'
  exact h.mem _ (rd_subset A c) (h1 ▸ (rd A' c').property)

theorem not_wLe {B : V} (hB : B ∈ P) : ¬ WLe D B := fun h1 => by
  obtain ⟨c, hc, -, h2⟩ := h1.exists_rd
  exact h.notMem (h2 ▸ h.rd_mem hB hc)

/-- **Completeness for families indexed by `P`.** -/
theorem exists_mem_of_family (hw : IsWadgeWo V) {θ : classSub (InL P)} (hθ : IsTheta θ) (hμ : IsCplOn κ μ)
    (hκ : IsOrd κ) (hθκ : (θ : V) ∈ κ) (hDκ : wr D ∈ κ) (hS : InL P S)
    (h0 : ∀ α, α ∈ κ → ∃ B, B ∈ P ∧ B ∈ app S α) : ∃ B, B ∈ P ∧ Lrg μ fun α => B ∈ app S α := by
  let e := InL.emb P
  have hR : e (Rl _) = Rl V := h.emb_Rl
  have hU := hμ.ult
  have hwD : ∀ {B}, B ∈ P → wr B ∈ wr D := fun hB =>
    (hw.wr_mem_iff (h.sub _ hB) h.sub_right).2 (h.not_wLe hB)
  -- one set `A` for the reductions
  obtain ⟨r, -, h1⟩ := hμ.const (wr D) (lam κ fun α => lst fun r => ∃ B, B ∈ P ∧ B ∈ app S α ∧ r = wr B) hDκ
    (lrg_of hU fun α hα => by
      obtain ⟨B, hB, h1⟩ := h0 α hα
      obtain ⟨-, ⟨B', hB', -, h2⟩, -⟩ := lst_spec (P := fun r => ∃ B, B ∈ P ∧ B ∈ app S α ∧ r = wr B)
        (isOrd_wr B) ⟨B, hB, h1, rfl⟩
      rw [app_lam hα, h2]; exact hwD hB')
  have h2 : Lrg μ fun α => ∃ B, B ∈ P ∧ B ∈ app S α ∧ r = wr B := lrg_mono hU h1 fun α hα h2 => by
    obtain ⟨B, hB, h3⟩ := h0 α hα
    obtain ⟨-, h4, -⟩ := lst_spec (P := fun r => ∃ B, B ∈ P ∧ B ∈ app S α ∧ r = wr B)
        (isOrd_wr B) ⟨B, hB, h3, rfl⟩
    rw [app_lam hα] at h2
    rwa [h2] at h4
  obtain ⟨α₀, -, A, hA, -, hrA⟩ := exists_of_lrg hU h2
  -- the sets of the codes of the reductions
  let κ' : classSub (InL P) := ⟨κ, InL.ord P hκ⟩
  let S' : classSub (InL P) := ⟨S, hS⟩
  let A' : classSub (InL P) := ⟨A, inL_of_mem hA⟩
  let T : classSub (InL P) := lam κ' fun α => sep (Rl _) fun c => rd A' c ∈ app S' α
  have hT : ∀ α, α ∈ κ → app (e T) α = sep (Rl V) fun c => rd A c ∈ app S α := fun α hα => by
    obtain ⟨α, hα', rfl⟩ := e.mem_map.1 (show α ∈ e κ' from hα)
    rw [← e.map_app, app_lam hα', e.map_sep (P' := fun c => rd A c ∈ app S (e α)) fun c _ => by
      rw [← e.mem_iff, e.map_rd hR, e.map_app]; rfl, hR]
  have hTP : ∀ α, α ∈ κ → app (e T) α ∈ P := fun α hα => h.mem _ (by
    rw [hT α hα]; exact fun c hc => ((mem_sep).1 hc).1) (by
    obtain ⟨α, -, rfl⟩ := e.mem_map.1 (show α ∈ e κ' from hα)
    rw [← e.map_app]; exact (app T α).property)
  -- one set `A₂` for the reductions of these sets
  obtain ⟨r', -, h3⟩ := hμ.const (wr D) (lam κ fun α => wr (app (e T) α)) hDκ (lrg_of hU fun α hα => by
    rw [app_lam hα]; exact hwD (hTP α hα))
  obtain ⟨α₁, hα₁, h4⟩ := exists_of_lrg hU h3
  let A₂ := app T ⟨α₁, InL.ord P (hκ.mem hα₁)⟩
  have hA₂ : e A₂ = app (e T) α₁ := e.map_app _ _
  have h5 : Lrg μ fun α => ∃ c, c ∈ Rl V ∧ app (e T) α = rd (e A₂) c := lrg_mono hU h3 fun α hα h5 => by
    rw [app_lam hα] at h5
    rw [app_lam hα₁] at h4
    obtain ⟨c, hc, -, h6⟩ := ((hw.wr_eq_iff (h.sub _ (hTP α hα)) (h.sub _ (hTP α₁ hα₁))).1
      (h5.trans h4.symm)).1.exists_rd
    exact ⟨c, hc, by rw [hA₂]; exact h6⟩
  -- the values of a norm in `L(P)` separate the sets
  obtain ⟨g, β, hβ, hg, h6⟩ := exists_index hθ κ' T A₂
  have h7 : ∀ c c' ξ ξ', c ∈ Rl V → c' ∈ Rl V → ξ ∈ κ → ξ' ∈ κ → app (e T) ξ = rd (e A₂) c →
      app (e T) ξ' = rd (e A₂) c' → app (e g) c = app (e g) c' → app (e T) ξ = app (e T) ξ' := by
    intro c c' ξ ξ' hc₁ hc₁' hξ₁ hξ₁' h8 h9 h10
    rw [← hR] at hc₁ hc₁'
    obtain ⟨c, hc, rfl⟩ := e.mem_map.1 hc₁
    obtain ⟨c', hc', rfl⟩ := e.mem_map.1 hc₁'
    obtain ⟨ξ, hξ, rfl⟩ := e.mem_map.1 (show ξ ∈ e κ' from hξ₁)
    obtain ⟨ξ', hξ', rfl⟩ := e.mem_map.1 (show ξ' ∈ e κ' from hξ₁')
    rw [h8, h9]
    rw [← e.map_app, ← e.map_rd hR, e.eq_iff] at h8 h9
    rw [← e.map_app, ← e.map_app, e.eq_iff] at h10
    rw [← e.map_rd hR, ← e.map_rd hR, e.eq_iff]
    exact h6 c c' ξ ξ' hc hc' hξ hξ' (e.isOrd_iff.1 hκ) h8 h9 h10
  have hg' : ∀ c, c ∈ Rl V → app (e g) c ∈ e β := fun c hc =>
    (e.isFunc_iff.2 hg).app_mem (by rw [hR]; exact hc)
  have hβO : IsOrd (e β) := e.isOrd_iff.2 (hθ.1.mem hβ)
  obtain ⟨ξ, -, h8⟩ := hμ.const (e β)
    (lam κ fun α => lst fun ξ => ∃ c, c ∈ Rl V ∧ app (e T) α = rd (e A₂) c ∧ ξ = app (e g) c)
    (hκ.trans (e.mem_iff.2 hβ) hθκ) (lrg_mono hU h5 fun α hα ⟨c, hc, h8⟩ => by
      obtain ⟨-, ⟨c', hc', -, h9⟩, -⟩ := lst_spec
        (P := fun ξ => ∃ c, c ∈ Rl V ∧ app (e T) α = rd (e A₂) c ∧ ξ = app (e g) c)
        (hβO.mem (hg' c hc)) ⟨c, hc, h8, rfl⟩
      rw [app_lam hα, h9]; exact hg' c' hc')
  have h9 : Lrg μ fun α => ∃ c, c ∈ Rl V ∧ app (e T) α = rd (e A₂) c ∧ ξ = app (e g) c :=
    lrg_mono hU (lrg_and hU h5 h8) fun α hα ⟨⟨c, hc, h9⟩, h10⟩ => by
      obtain ⟨-, h11, -⟩ := lst_spec
        (P := fun ξ => ∃ c, c ∈ Rl V ∧ app (e T) α = rd (e A₂) c ∧ ξ = app (e g) c)
        (hβO.mem (hg' c hc)) ⟨c, hc, h9, rfl⟩
      rw [app_lam hα] at h10
      rwa [h10] at h11
  -- one real for almost all indices
  obtain ⟨α₂, hα₂, ⟨B, hB, hBS, hrB⟩, c₂, hc₂, h10, h11⟩ := exists_of_lrg hU (lrg_and hU h2 h9)
  obtain ⟨c, hc, -, hBc⟩ := ((hw.wr_eq_iff (h.sub B hB) (h.sub A hA)).1 (hrB.symm.trans hrA)).1.exists_rd
  refine ⟨rd A c, h.rd_mem hA hc, lrg_mono hU h9 fun α hα ⟨c₃, hc₃, h12, h13⟩ => ?_⟩
  have h14 : c ∈ app (e T) α₂ := by
    rw [hT α₂ hα₂]; exact (mem_sep).2 ⟨hc, hBc ▸ hBS⟩
  rw [h7 c₂ c₃ α₂ α hc₂ hc₃ hα₂ hα h10 h12 (h11.symm.trans h13), hT α hα] at h14
  exact ((mem_sep).1 h14).2

/-- Every set of `L(P)` is definable in `L(P)` from an element of `P` and ordinals. -/
theorem exists_relT_odc {z : V} (hz : InL P z) : ∃ B α β n, B ∈ P ∧ IsOrd α ∧ IsOrd β ∧ IsOrd n ∧
    z = relT (InL P) (fun _ c => odc (c 0) (c 1) (c 2) (c 3)) ![B, α, β, n] := by
  let e := InL.emb P
  have hR : e (Rl _) = Rl V := h.emb_Rl
  have hP : InL.base P = power (Rl (classSub (InL P))) := SetModel.ext fun B => by
    rw [mem_power, ← e.mem_iff, ← e.subset_iff, hR]
    exact ⟨h.sub _, fun hB => h.mem _ hB B.property⟩
  obtain ⟨B, hB, h1⟩ := exists_isOD_of_inL_power (z := (⟨z, hz⟩ : classSub (InL P))) (hP ▸ InL.forall_base P _)
  obtain ⟨α, β, n, hα, hβ, hn, h2⟩ := h1.exists_odc
  refine ⟨e B, e α, e β, e n, h.mem _ (by rw [← hR]; exact e.subset_iff.2 hB) B.property, e.isOrd_iff.2 hα,
    e.isOrd_iff.2 hβ, e.isOrd_iff.2 (isOrd_of_mem_omega hn), ?_⟩
  have h3 := relT_coe (N := InL P) (F := fun _ c => odc (c 0) (c 1) (c 2) (c 3)) ![B, α, β, n]
  rw [show (fun i => ((![B, α, β, n] i : classSub (InL P)) : V)) = ![e B, e α, e β, e n] from
    funext fun i => by fin_cases i <;> rfl] at h3
  rw [h3]
  exact congrArg Subtype.val h2

variable (hAD : AD V)
include hAD

theorem wLe {B : V} (hB : B ∈ P) : WLe B D :=
  (hAD.wLe_total (h.sub B hB) h.sub_right).resolve_right (h.not_wLe hB)

/-- `P` is an image of the reals. -/
theorem isImR : IsImR P := isImR_Rl.of_cover ⟨_, h.real⟩ (F := fun c => rd D c) fun B hB => by
  obtain ⟨c, hc, -, h1⟩ := (h.wLe hAD hB).exists_rd
  exact ⟨c, hc, h1.symm⟩

/-- **`Θ` of `L(P)` is below `Θ`.** -/
theorem theta_mem {θ : V} (hθ : IsTheta θ) {θ' : classSub (InL P)} (hθ' : IsTheta θ') : (θ' : V) ∈ θ := by
  let e := InL.emb P
  have hR : e (Rl _) = Rl V := h.emb_Rl
  refine hθ.mem_of_isImR (e.isOrd_iff.2 hθ'.1) ((h.isImR hAD).of_cover (T := e θ')
    ⟨e omega, e.mem_iff.2 hθ'.omega_mem⟩ (F := fun Z => lst fun β => ∃ g, IsNm (Rl V) g (succ β) ∧ nmR g = Z)
    (e.forall_mem.2 fun β hβ => ?_))
  have hβ' := hθ'.isLim.2.2 β hβ
  obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm (hθ'.1.mem hβ')).1 (hθ'.isImR hβ' (succ_ne_empty β))
  have hg' := e.isNm_iff.2 hg
  rw [hR, e.map_succ] at hg'
  have h2 : e (nmR g) = nmR (e g) := by
    have h3 : e (nmR g) = sep (e (Rl _)) fun w => app (e g) (evn w) ⊆ app (e g) (odd w) :=
      e.map_sep fun w _ => by rw [← e.map_evn, ← e.map_odd, ← e.map_app, ← e.map_app, e.subset_iff]
    rwa [hR] at h3
  refine ⟨nmR (e g), h.mem _ (nmR_subset _) (h2 ▸ (nmR g).property), ?_⟩
  obtain ⟨-, ⟨g', hg₁, h4⟩, -⟩ := lst_spec (P := fun β => ∃ g', IsNm (Rl V) g' (succ β) ∧ nmR g' = nmR (e g))
    (e.isOrd_iff.2 (hθ'.1.mem hβ)) ⟨e g, hg', rfl⟩
  exact succ_inj (hg₁.unique_of_nmR hg' h4).2

/-- **Dependent choice** for the sets of elements of `L(P)`. -/
theorem dcon (hdc : DCon (Rl V)) {F : V} (hF : ∀ f, f ∈ F → InL P f) : DCon F := by
  let J : V → V → V := fun B ζ => relT (InL P) (fun _ c => odc (c 0) (c 1) (c 2) (c 3))
    ![B, app ζ ∅, app ζ (succ ∅), app ζ (succ (succ ∅))]
  have hJ : DT fun c : Fin 2 → V => J (c 0) (c 1) := by
    refine DT.relT_InL (by prove_up) (.const _) fun i => ?_
    fin_cases i
    · exact .var 0
    · exact (by prove_def : DT fun c : Fin 2 → V => app (c 1) ∅)
    · exact (by prove_def : DT fun c : Fin 2 → V => app (c 1) (succ ∅))
    · exact (by prove_def : DT fun c : Fin 2 → V => app (c 1) (succ (succ ∅)))
  have hJ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => J (f c) (g c) :=
    fun hf hg => hJ.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have h3 : ∀ f, f ∈ F → ∃ γ, IsOrd γ ∧ ∃ B ζ, B ∈ P ∧ ζ ∈ FinSeq γ ∧ J B ζ = f := fun f hf => by
    obtain ⟨B, α, β, n, hB, hα, hβ, hn, h1⟩ := h.exists_relT_odc (hF f hf)
    have hU := hα.union (hβ.union hn)
    have hm : ∀ {ξ}, IsOrd ξ → ξ ⊆ α ∪ (β ∪ n) → ξ ∈ succ (α ∪ (β ∪ n)) := fun h1 h2 => (h1.mem_succ_iff hU).2 h2
    have hα' := hm hα fun z hz => mem_union.2 (.inl hz)
    have hβ' := hm hβ fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
    have hn' := hm hn fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))
    have e0 : IsFunc (∅ : V) ∅ (succ (α ∪ (β ∪ n))) :=
      ⟨fun p hp => (notMem_empty p hp).elim, fun i hi => (notMem_empty i hi).elim⟩
    have e1 := isFunc_snoc e0 hα'
    have e2 := isFunc_snoc e1 hβ'
    have e3 := isFunc_snoc e2 hn'
    have h0 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
    have h01 : (∅ : V) ∈ succ (succ ∅) := mem_succ.2 (.inl h0)
    have h11 : succ (∅ : V) ∈ succ (succ ∅) := mem_succ.2 (.inr rfl)
    refine ⟨succ (α ∪ (β ∪ n)), hU.succ, B, snoc (snoc (snoc ∅ α) β) n, hB, ?_, ?_⟩
    · exact mem_FinSeq.2 ⟨_, succ_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega)), e3⟩
    · have k1 : app (snoc (snoc (snoc ∅ α) β) n) ∅ = α := by
        rw [app_snoc_of_mem e2 hn' h01, app_snoc_of_mem e1 hβ' h0, app_snoc_last e0 hα']
      have k2 : app (snoc (snoc (snoc ∅ α) β) n) (succ ∅) = β := by
        rw [app_snoc_of_mem e2 hn' h11, app_snoc_last e1 hβ']
      have k3 : app (snoc (snoc (snoc ∅ α) β) n) (succ (succ ∅)) = n := app_snoc_last e2 hn'
      simp only [J, k1, k2, k3]
      exact h1.symm
  obtain ⟨b, hb⟩ := exists_collection (F := fun f γ => IsOrd γ ∧ ∃ B ζ, B ∈ P ∧ ζ ∈ FinSeq γ ∧ J B ζ = f) F h3
    (.and (by prove_def) (.ex (.ex (.and (by prove_def) (.and (by prove_def) (.eq (hJ' (.var _) (.var _)) (.var _)))))))
  have hm : ∀ z, z ∈ sep b IsOrd ↔ z ∈ b ∧ IsOrd z := fun z => mem_sep
  refine DCon.of_codes (P := P) (κ := sUnion (sep b IsOrd)) ((h.isImR hAD).FinSeq.dcon hdc)
    (isOrd_sUnion fun α hα => ((hm α).1 hα).2) hJ fun f hf => ?_
  obtain ⟨γ, hγ, hγO, B, ζ, hB, hζ, h4⟩ := hb f hf
  exact ⟨B, hB, ζ, FinSeq_mono (fun z hz => mem_sUnion.2 ⟨γ, (hm γ).2 ⟨hγ, hγO⟩, hz⟩) _ hζ, h4⟩

/-- The ultrapower by the functions in `L(P)` has a rank function on each set of functions. -/
theorem exists_rank (hdc : DCon (Rl V)) (hμ : IsUltOn κ μ) {F : V} (hF : ∀ f, f ∈ F → InL P f) :
    ∃ r : V, ∀ f g, f ∈ F → g ∈ F → URel κ μ f g → app r f ∈ app r g := by
  obtain ⟨c, hc⟩ := exists_collapse (S := F) (R := URel κ μ) (by prove_def) fun B hB ⟨x, hx⟩ => by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, -, h1⟩ := (h.dcon hAD hdc fun f hf => hF f (hB f hf)).exists_seq
      (R := fun f g => URel κ μ g f) hx hcon
    have h2 := hAD.ult_inter (I := omega)
      (F := lam omega fun n => sep κ fun α => app (app s (succ n)) α ∈ app (app s n) α) hμ (.refl _)
      fun n hn => by rw [app_lam hn]; exact h1 n hn
    obtain ⟨α, hα⟩ := nonempty_iff.1 fun h3 => hμ.ne (h3 ▸ h2)
    refine not_descending_from (F := fun n => app (app s n) α) (by prove_def) empty_mem_omega fun n hn _ => ?_
    have h3 := ((mem_sep).1 hα).2 n hn
    rw [app_lam hn] at h3
    exact ((mem_sep).1 h3).2
  exact ⟨c, fun f g hf hg hfg => (hc g hg _).2 ⟨f, hf, hfg, rfl⟩⟩

/-- **Existence of a complete ultrafilter over `L(P)`** under AD and dependent choice for the reals, if some set of
reals is not in `P`. -/
theorem exists_isCplUlt (hdc : DCon (Rl V)) : ∃ κ μ, IsCplUlt κ P μ := by
  have hw := hAD.isWadgeWo hdc
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := V)
  obtain ⟨θ', hθ'⟩ := exists_isTheta (V := classSub (InL P))
  have h1 := h.theta_mem hAD hθ hθ'
  have h2 := hw.wr_mem_theta hθ h.sub_right
  obtain ⟨κ, -, hκθ, hκ, -⟩ := hAD.exists_isPC hθ (hθ.isOrd.union_mem h1 h2)
  have hκO := hκ.smallCard.isOrd
  have hs : ∀ {ξ}, ξ ∈ θ → ξ ⊆ (θ' : V) ∪ wr D → ξ ∈ κ := fun hξ h3 =>
    (hθ.isOrd.mem hξ).mem_of_subset_of_mem hκO h3 hκθ
  obtain ⟨μ, hμ⟩ := exists_isCplOn hκ
  have hU := hμ.ult
  refine ⟨κ, μ, hκO, fun X Y => hU.inter X Y, fun X Y hX hXY hY _ => hU.up X Y hX hXY hY, fun X hX _ => hU.dich X hX,
    hU.ne, fun ξ hξ h3 => hμ.single ξ hξ ((lrg_iff_sep hU).2 h3), fun ρ f hρ _ hf => ?_, fun S hS h0 => ?_,
    fun F hF => h.exists_rank hAD hdc hU hF⟩
  · obtain ⟨ξ, hξ, h3⟩ := hμ.const ρ f hρ (lrg_of hU hf)
    exact ⟨ξ, hξ, (lrg_iff_sep hU).1 h3⟩
  · obtain ⟨B, hB, h3⟩ := h.exists_mem_of_family hw hθ' hμ hκO (hs h1 fun z hz => mem_union.2 (.inl hz))
      (hs h2 fun z hz => mem_union.2 (.inr hz)) hS h0
    exact ⟨B, hB, (lrg_iff_sep hU).1 h3⟩

end PropCl

end Sharp

end DerivedModel
