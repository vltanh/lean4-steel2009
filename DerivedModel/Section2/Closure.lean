module

public import DerivedModel.Section2.ClosureSystems

/-!
# Closure properties of the homogeneous sets

The closure properties of `Hom^Y_κ` that are stated after Definition 2.4 of J. R. Steel, *The
derived model theorem*, and the remarks on models without measurable cardinals. The paper states
them without proof.

* `IsHomK.preimage`: preimages under continuous functions `f : X^ω → Y^ω`. For `s ∈ X^{<ω}` let
  `t(s)` be the longest sequence of length at most `dom s` that is an initial segment of `f(x)` for
  all `x ⊇ s` (`exists_longest`). The measures `μ_{t(s)}`, transferred to the length `dom s`, form a
  homogeneity system for the preimage (`IsSlow`).
* `IsHomK.iInter`, `IsHomK.inter`: countable and binary intersections, by the product measures of
  `interSys`.
* `IsMeasurable`: measurable cardinals, with `IsMeasurable.isInacc` and `IsMeasurable.map` (upward
  absoluteness for full end embeddings). `IsMeasOn₁.exists_eq_prin_of_no_measurable`,
  `IsHomK.eq_funcs_of_no_measurable`: without measurable cardinals all countably additive measures
  are principal, and `Y^ω` is the only homogeneous subset of `Y^ω`.
* `exists_not_closed_compl`: a model of ZFC without measurable cardinals is `V`, or `V_κ` for the
  least measurable cardinal `κ`. There the space of all reals is homogeneous and its complement,
  the empty set, is not.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Y X A : V}

/-- The function `f : X^ω → Y^ω` is continuous. -/
def IsCtsYX (X Y f : V) : Prop := IsFunc f (funcs omega X) (funcs omega Y) ∧
  ∀ x k, x ∈ funcs omega X → k ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ ∀ x', x' ∈ funcs omega X →
    rst x' m = rst x m → rst (app f x') k = rst (app f x) k

/-- Let `f : X^ω → Y^ω`. For `s ∈ X^{<ω}` there is a longest sequence `t(s) ∈ Y^{<ω}` of length
at most `dom s` that is an initial segment of `f(x)` for all `x ∈ X^ω` with `s ⊆ x`. -/
theorem exists_longest {f x₀ : V} (hf : IsFunc f (funcs omega X) (funcs omega Y))
    (hx₀ : IsFunc x₀ omega X) : ∃ t : V, ∀ s, s ∈ FinSeq X →
      (app t s ∈ FinSeq Y ∧ dom (app t s) ⊆ dom s ∧
        (∀ x, x ∈ funcs omega X → rst x (dom s) = s → rst (app f x) (dom (app t s)) = app t s)) ∧
      ∀ n, n ∈ (omega : V) → n ⊆ dom s → (∀ x x', x ∈ funcs omega X → x' ∈ funcs omega X →
        rst x (dom s) = s → rst x' (dom s) = s → rst (app f x) n = rst (app f x') n) →
          n ⊆ dom (app t s) := by
  obtain ⟨t, -, ht⟩ := exists_fn (R := fun s r => (r ∈ FinSeq Y ∧ dom r ⊆ dom s ∧
      (∀ x, x ∈ funcs omega X → rst x (dom s) = s → rst (app f x) (dom r) = r)) ∧
      ∀ n, n ∈ (omega : V) → n ⊆ dom s → (∀ x x', x ∈ funcs omega X → x' ∈ funcs omega X →
        rst x (dom s) = s → rst x' (dom s) = s → rst (app f x) n = rst (app f x') n) →
          n ⊆ dom r) (FinSeq X) fun s hs => by
    obtain ⟨n, hn, h1, h2, h3⟩ := exists_greatest (P := fun n =>
      ∀ x x', x ∈ funcs omega X → x' ∈ funcs omega X → rst x (dom s) = s → rst x' (dom s) = s →
        rst (app f x) n = rst (app f x') n) (dom_mem_omega hs) fun x x' _ _ _ _ => by
          rw [rst_empty, rst_empty]
    obtain ⟨y, hy, h4⟩ := exists_branch_extending hs hx₀
    have h5 := mem_funcs.1 (hf.app_mem (mem_funcs.2 hy))
    refine ⟨rst (app f y) n, ⟨h5.rst_mem_FinSeq hn, ?_, fun x hx h6 => ?_⟩, fun m hm h6 h7 => ?_⟩
    · rwa [dom_rst_branch h5 hn]
    · rw [dom_rst_branch h5 hn]; exact h2 x y hx (mem_funcs.2 hy) h6 h4
    · rw [dom_rst_branch h5 hn]; exact h3 m hm h6 h7
  exact ⟨t, ht⟩

/-- `Hom_κ` is closed downward under continuous reducibility. (`text:wadge`) -/
theorem IsHomK.preimage {f : V} (h : IsHomK κ Y A) (hf : IsCtsYX X Y f) :
    IsHomK κ X (pre (funcs omega X) f A) := by
  by_cases h0 : ∃ x₀, IsFunc x₀ omega X
  · obtain ⟨x₀, hx₀⟩ := h0
    obtain ⟨hf, hc⟩ := hf
    obtain ⟨Z, μ, hμ, rfl⟩ := h
    obtain ⟨t, ht⟩ := exists_longest hf hx₀
    have hl : ∀ {s}, s ∈ FinSeq X → app (lam (FinSeq X) fun s => app μ (app t s)) s =
        app μ (app t s) := fun hs => app_lam hs
    have hD : ∀ {s}, s ∈ FinSeq X → app (lam (FinSeq X) fun s => dom (app t s)) s =
        dom (app t s) := fun hs => app_lam hs
    have hs : IsSlow κ X Z (lam (FinSeq X) fun s => app μ (app t s))
        (lam (FinSeq X) fun s => dom (app t s)) := by
      refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s m hs hm => ?_⟩
      · rw [hl hs]; exact hμ.app_mem (ht s hs).1.1
      · rw [hl hs]; exact hμ.isMeasOn (ht s hs).1.1
      · rw [hl hs, hD hs]; exact hμ.dim _ (ht s hs).1.1
      · have hs' := rst_mem_FinSeq_of_mem_omega hs hm
        rw [hl hs, hl hs']
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ht s hs
        obtain ⟨⟨h1', h2', h3'⟩, -⟩ := ht _ hs'
        have h5 : dom (rst s m) ⊆ dom s := dom_subset rst_subset
        have h6 : ∀ x, rst x (dom s) = s → rst x (dom (rst s m)) = rst s m := fun x hx => by
          rw [← rst_rst h5, hx, ← ((FinSeq_subset_iff hs' hs).1 rst_subset).2]
        have h7 := h4 _ (dom_mem_omega h1') (Subset.trans h2' h5) fun x x' hx hx' h7 h8 => by
          rw [h3' x hx (h6 x h7), h3' x' hx' (h6 x' h8)]
        refine hμ.proj _ _ h1' h1 ((FinSeq_subset_iff h1' h1).2 ⟨h7, ?_⟩)
        obtain ⟨y, hy, h8⟩ := exists_branch_extending hs hx₀
        rw [← h3 y (mem_funcs.2 hy) h8, rst_rst h7, h3' y (mem_funcs.2 hy) (h6 y h8)]
    have key : ∀ x, IsFunc x omega X →
        (x ∈ homS X (slowSys X Z (lam (FinSeq X) fun s => app μ (app t s))
          (lam (FinSeq X) fun s => dom (app t s))) ↔ CtblComplete (twr μ (app f x))) := by
      intro x hx
      have hfx := mem_funcs.1 (hf.app_mem (mem_funcs.2 hx))
      have h1 : ∀ {n}, n ∈ (omega : V) → rst x n ∈ FinSeq X := fun hn => hx.rst_mem_FinSeq hn
      refine hs.mem_homS_iff hx (hμ.isMeasTower hfx) (fun n hn => ?_) fun k hk => ?_
      · obtain ⟨⟨h2, h3, h4⟩, -⟩ := ht _ (h1 hn)
        rw [hl (h1 hn), hD (h1 hn), app_twr (dom_mem_omega h2),
          h4 x (mem_funcs.2 hx) (by rw [dom_rst_branch hx hn])]
      · obtain ⟨m, hm, h2⟩ := hc x k (mem_funcs.2 hx) hk
        obtain ⟨n, hn, hmn, hkn⟩ : ∃ n, n ∈ (omega : V) ∧ m ⊆ n ∧ k ⊆ n := by
          rcases omega_total hm hk with h | h
          · exact ⟨k, hk, h, Subset.refl _⟩
          · exact ⟨m, hm, Subset.refl _, h⟩
        refine ⟨n, hn, ?_⟩
        rw [hD (h1 hn)]
        have h3 : ∀ y, rst y (dom (rst x n)) = rst x n → rst y m = rst x m := fun y hy => by
          rw [dom_rst_branch hx hn] at hy
          rw [← rst_rst hmn, hy, rst_rst hmn]
        refine (ht _ (h1 hn)).2 k hk (by rwa [dom_rst_branch hx hn]) fun y y' hy hy' h4 h5 => ?_
        rw [h2 y hy (h3 y h4), h2 y' hy' (h3 y' h5)]
    refine ⟨_, _, hs.isHomog, SetModel.ext fun x => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · obtain ⟨hx, h2⟩ := mem_pre.1 h1
      exact (key x (mem_funcs.1 hx)).2 (mem_homS.1 h2).2
    · have hx := homS_subset _ h1
      exact mem_pre.2 ⟨hx, mem_homS.2 ⟨mem_funcs.1 (hf.app_mem hx),
        (key x (mem_funcs.1 hx)).1 h1⟩⟩
  · have h1 : pre (funcs omega X) f A = funcs omega X := SetModel.ext fun x =>
      ⟨fun hx => (mem_pre.1 hx).1, fun hx => absurd ⟨x, mem_funcs.1 hx⟩ h0⟩
    rw [h1]; exact isHomK_funcs κ X

/-- `Hom^Y_κ` is closed under countable intersections. (`text:intersections`) -/
theorem IsHomK.iInter {F : V} (h : ∀ n, n ∈ (omega : V) → IsHomK κ Y (app F n)) :
    IsHomK κ Y (sep (funcs omega Y) fun x => ∀ n, n ∈ (omega : V) → x ∈ app F n) := by
  obtain ⟨Zf, -, h1⟩ := exists_fn (R := fun n Z => ∃ μ, IsHomog κ Y Z μ ∧ app F n = homS Y μ)
    omega h
  obtain ⟨M, -, h2⟩ := exists_fn (R := fun n μ => IsHomog κ Y (app Zf n) μ ∧ app F n = homS Y μ)
    omega h1
  refine ⟨_, _, isHomog_interSys fun j hj => (h2 j hj).1, ?_⟩
  rw [homS_interSys fun j hj => (h2 j hj).1]
  refine SetModel.ext fun x => ?_
  rw [mem_sep, mem_sep]
  exact and_congr_right fun _ => forall_congr' fun n => imp_congr_right fun hn => by
    rw [(h2 n hn).2]

/-- `Hom^Y_κ` is closed under binary intersections. -/
theorem IsHomK.inter {A B : V} (hA : IsHomK κ Y A) (hB : IsHomK κ Y B) : IsHomK κ Y (A ∩ B) := by
  obtain ⟨F, hF, h⟩ := exists_fn_of_unique (R := fun n y => (n = ∅ ∧ y = A) ∨ (n ≠ ∅ ∧ y = B))
    (omega : V) (fun n _ => by
      by_cases hn : n = ∅
      · exact ⟨_, .inl ⟨hn, rfl⟩⟩
      · exact ⟨_, .inr ⟨hn, rfl⟩⟩) fun n _ y z h1 h2 => by
        rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
        · rfl
        · exact absurd h1 h2
        · exact absurd h2 h1
        · rfl
  have h0 : app F ∅ = A := by
    rcases h ∅ empty_mem_omega with h1 | h1
    · exact h1.2
    · exact absurd rfl h1.1
  have h1 : app F (succ ∅) = B := by
    rcases h _ (succ_mem_omega empty_mem_omega) with h1 | h1
    · exact absurd h1.1 (succ_ne_empty _)
    · exact h1.2
  have h2 := IsHomK.iInter (F := F) (κ := κ) (Y := Y) fun n hn => by
    rcases h n hn with h2 | h2
    · rw [h2.2]; exact hA
    · rw [h2.2]; exact hB
  convert h2 using 1
  obtain ⟨Z, μ, -, hA'⟩ := hA
  refine SetModel.ext fun x => ?_
  rw [mem_inter, mem_sep]
  refine ⟨fun h3 => ⟨homS_subset x (hA' ▸ h3.1), fun n hn => ?_⟩, fun h3 =>
    ⟨h0 ▸ h3.2 _ empty_mem_omega, h1 ▸ h3.2 _ (succ_mem_omega empty_mem_omega)⟩⟩
  rcases h n hn with h2 | h2
  · rw [h2.2]; exact h3.1
  · rw [h2.2]; exact h3.2

/-- The cardinal `κ` is measurable: it is uncountable and carries a nonprincipal `κ`-additive
measure. -/
def IsMeasurable (κ : V) : Prop := IsCard κ ∧ omega ∈ κ ∧ ∃ U, IsMeasOn κ κ U ∧ ∀ α, upair α α ∉ U

@[defn] protected theorem DP.isMeasurable {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsMeasurable (f c) := by unfold IsMeasurable; prove_def

theorem IsMeasurable.isInacc (h : IsMeasurable κ) : IsInacc κ := by
  obtain ⟨h1, h2, U, hU, hn⟩ := h
  exact hU.isInacc h1 h2 hn

/-- If there are no measurable cardinals, then every countably additive measure is principal. -/
theorem IsMeasOn₁.exists_eq_prin_of_no_measurable {I ν : V} (h0 : ∀ κ : V, ¬ IsMeasurable κ)
    (h : IsMeasOn₁ I ν) : ∃ a, a ∈ I ∧ ν = prin I a := by
  by_contra hc
  push Not at hc
  obtain ⟨κ, h1, h2, -, -, U, hU, hn⟩ := h.exists_additivity hc
  exact h0 κ ⟨h1, h2, U, hU, hn⟩

/-- If there are no measurable cardinals, then `Y^ω` is the only homogeneous subset of `Y^ω`.
(`text:no-measurables`) -/
theorem IsHomK.eq_funcs_of_no_measurable (h0 : ∀ κ : V, ¬ IsMeasurable κ) (h : IsHomK κ Y A) :
    A = funcs omega Y := by
  obtain ⟨Z, μ, hμ, rfl⟩ := h
  refine SetModel.ext fun x => ⟨fun hx => homS_subset x hx, fun hx => ?_⟩
  have hx' := mem_funcs.1 hx
  refine mem_homS.2 ⟨hx', (hμ.isMeasTower hx').ctblComplete_of_prin fun n hn => ?_⟩
  rw [app_twr hn]
  exact (hμ.app_mem (hx'.rst_mem_FinSeq hn)).exists_eq_prin_of_no_measurable h0

/-- Measurability is upward absolute for full end embeddings, in particular from `V_κ` to `V` for
inaccessible `κ`. -/
theorem IsMeasurable.map {W : Type u} [L.Structure W] [IsZFC W] {e : EndEmb W V} (he : e.Full)
    {κ : W} (h : IsMeasurable κ) : IsMeasurable (e κ) := by
  obtain ⟨⟨h1, h2⟩, h3, U, hU, hn⟩ := h
  have hs : ∀ {x : V} {w : W}, x ⊆ e w → ∃ x', x = e x' := fun hx => he _ _ hx
  refine ⟨⟨e.isOrd_iff.2 h1, e.forall_mem.2 fun α hα => ?_⟩, ?_, e U,
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [he.leC_iff]; exact h2 α hα
  · rw [← e.map_omega, e.mem_iff]; exact h3
  · exact e.forall_mem.2 fun A hA => e.subset_iff.2 (hU.ult.sub A hA)
  · intro A B hA hAB hB
    obtain ⟨B, rfl⟩ := hs hB
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    exact e.mem_iff.2 (hU.ult.up A B hA' (e.subset_iff.1 hAB) (e.subset_iff.1 hB))
  · intro A B hA hB
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    obtain ⟨B, hB', rfl⟩ := e.mem_map.1 hB
    rw [← e.map_inter]; exact e.mem_iff.2 (hU.ult.inter A B hA' hB')
  · intro A hA
    obtain ⟨A, rfl⟩ := hs hA
    rw [← e.map_sdiff, e.mem_iff, e.mem_iff]
    exact hU.ult.dich A (e.subset_iff.1 hA)
  · rw [← e.map_empty, e.mem_iff]; exact hU.ult.ne
  · intro F hF hF'
    obtain ⟨F, rfl⟩ := hs hF
    have h4 := hU.add F (e.subset_iff.1 hF) (he.sizeLt_iff.1 hF')
    have h5 : e (sep κ fun u => ∀ A, A ∈ F → u ∈ A) = sep (e κ) fun u => ∀ A, A ∈ e F → u ∈ A :=
      e.map_sep fun w _ => by rw [e.forall_mem]; simp only [e.mem_iff]
    rw [← h5]; exact e.mem_iff.2 h4
  · intro α hα
    obtain ⟨w, hw, h6⟩ := e.mem_map.1 hα
    obtain ⟨a, -, rfl⟩ := e.mem_map.1 (h6 ▸ mem_upair.2 (Or.inl rfl) : α ∈ e w)
    rw [← e.map_upair, e.eq_iff] at h6
    exact hn a (h6 ▸ hw)

/-- **Closure under complements is not provable in ZFC** (`text:no-complement`): if ZFC has a
countable model, then it has a model in which the class of homogeneous sets of reals is not closed
under complements. -/
theorem exists_not_closed_compl [Countable V] :
    ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (_ : Countable W),
      ∃ A : W, (∃ κ, IsHomK κ omega A) ∧ ¬ ∃ κ, IsHomK κ omega (Rl W \ A) := by
  have key : ∀ (W : Type u) [L.Structure W] [IsZFC W], (∀ κ : W, ¬ IsMeasurable κ) →
      ∃ A : W, (∃ κ, IsHomK κ omega A) ∧ ¬ ∃ κ, IsHomK κ omega (Rl W \ A) := fun W _ _ h0 => by
    refine ⟨funcs omega omega, ⟨∅, isHomK_funcs ∅ omega⟩, fun ⟨κ, hκ⟩ => ?_⟩
    have h1 := hκ.eq_funcs_of_no_measurable h0
    have h2 : lam (omega : W) (fun _ => ∅) ∈ funcs (omega : W) omega :=
      mem_funcs.2 ((isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact empty_mem_omega)
    exact (mem_sdiff.1 (h1 ▸ h2)).2 h2
  by_cases h0 : ∀ κ : V, ¬ IsMeasurable κ
  · exact ⟨V, inferInstance, inferInstance, inferInstance, key V h0⟩
  · push Not at h0
    obtain ⟨κ₀, h1⟩ := h0
    obtain ⟨κ, hκO, h2, h3⟩ := h1.1.1.exists_least (P := IsMeasurable) h1
    have hκ := h2.isInacc
    have hW : IsZFC (setSub (Vs κ)) := hκ.isZFC_Vs
    refine ⟨setSub (Vs κ), inferInstance, hW, inferInstance, key _ fun w hw => ?_⟩
    have h4 := hw.map (full_setEmb_Vs hκ.isLim)
    exact h3 _ (ord_mem_of_mem_Vs hκO h4.1.1 w.property) h4

end DerivedModel
