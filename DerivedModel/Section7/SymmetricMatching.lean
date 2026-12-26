module

public import DerivedModel.Section7.SymmetricExtensions

/-!
# Matching a countable set with a symmetric collapse

Let `e` be an end embedding of a countable model `W` of ZFC in a model `U`, whose range is the set
`N` of `U`, and let `l` be a beth fixed point of `W`. For a countable set `X ⊆ V_l` of `U`:

* `hcStar_two`: if `X` is the set of the hereditarily countable sets of the models `W[S ↾ α]`,
  `α < l`, for a generic filter `S` on `Col(ω, <l)`, then every `y ∈ X` belongs to `N[h]` for a
  small generic `h ∈ X` with `V_l ∩ N[h] ⊆ X`, and every nonempty `y ∈ X` is countable in `X`.
* `exists_hcStar`: the converse, for `X` closed under pairs and with `∅ ∈ X`. A chain of filters in
  `X` has extensions that contain all the elements of `X`, and `S` is the symmetric collapse of the
  chain (`IsChain.exists_collapse`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {U : Type u} [L.Structure U] [IsZF U]

/-- Every set in `X` belongs to an extension `N[h]`, where `h ∈ X` is generic for a poset in `V_l`
and the elements of `N[h]` in `V_l` belong to `X`. -/
def GenClosed (N l X : U) : Prop := ∀ y, y ∈ X → ∃ P R h, h ∈ X ∧ P ∈ N ∩ Vs l ∧ R ∈ N ∩ Vs l ∧
  IsPoset P R ∧ IsGenOver N P R h ∧ y ∈ repl N (ev h) ∧ repl N (ev h) ∩ Vs l ⊆ X

/-- Every nonempty `y ∈ X` is the range of a function `f : ω → y` in `X`. -/
def CtblClosed (X : U) : Prop := ∀ y, y ∈ X → y ≠ ∅ → ∃ f, f ∈ X ∧ IsFunc f omega y ∧
  ∀ z, z ∈ y → ∃ n, n ∈ (omega : U) ∧ app f n = z

end Defs

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W]
  {e : EndEmb W U} {l : W} {N X S : U}

/-- **From the collapse to the closure conditions.** -/
theorem hcStar_two (hN : ∀ x, x ∈ N ↔ ∃ w, x = e w) (hl : IsBeth l) {H : Generic (levyCol l)}
    (h : IsImg e H S) (hX : ∀ y, y ∈ X ↔ ∃ α, α ∈ l ∧ HCExt e (S ∩ e (colP α)) y) :
    X ⊆ Vs (e l) ∧ GenClosed N (e l) X ∧ CtblClosed X := by
  have hlO := hl.1.1
  have hel : IsLim (e l) := e.isLim_iff.2 hl.1
  have hVs : ∀ {a}, a ∈ Vs l → e a ∈ Vs (e l) := fun {a} ha => by
    rw [mem_Vs hel.1, ← e.map_rk]; exact e.mem_iff.2 ((mem_Vs hlO).1 ha)
  have hXl : X ⊆ Vs (e l) := fun y hy => by
    obtain ⟨α, hα, h1⟩ := (hX y).1 hy
    obtain ⟨k, hk⟩ := isImg_restrict hlO hα h
    exact h1.mem_Vs hl (colP_mem_Vs hl.1 hl.2.1 hα) hk
  refine ⟨hXl, fun y hy => ?_, fun y hy hy0 => ?_⟩
  · obtain ⟨α, hα, h1⟩ := (hX y).1 hy
    obtain ⟨k, hk⟩ := isImg_restrict hlO hα h
    have hP := colP_mem_Vs hl.1 hl.2.1 hα
    have hR : colR α ∈ Vs l := (mem_Vs hlO).2 ((isOrd_rk _).mem_of_subset_of_mem hlO
      (rk_mono fun z hz => ((mem_sep).1 hz).1) ((mem_Vs hlO).1 (prod_mem_Vs hl.1 hP hP)))
    have hsub : ∀ z, z ∈ Vs (e l) → InExt e (S ∩ e (colP α)) z → z ∈ X := fun z hz hz' =>
      (hX z).2 (exists_hcExt hl h hα hz' hz)
    refine ⟨e (colP α), e (colR α), S ∩ e (colP α), hsub _ ?_ ⟨_, hk.ev_genN.symm⟩,
      mem_inter.2 ⟨(hN _).2 ⟨_, rfl⟩, hVs hP⟩, mem_inter.2 ⟨(hN _).2 ⟨_, rfl⟩, hVs hR⟩,
      e.isPoset_iff.2 (levyCol α).isPoset, (isGenOver_iff (ℚ := levyCol α) hN).2 ⟨k, hk⟩,
      (mem_repl_ev hN).2 h1.1, fun z hz => ?_⟩
    · exact (mem_Vs hel.1).2 ((isOrd_rk _).mem_of_subset_of_mem hel.1
        (rk_mono fun z hz => (mem_inter.1 hz).2) ((mem_Vs hel.1).1 (hVs hP)))
    · obtain ⟨h2, h3⟩ := mem_inter.1 hz
      exact hsub z h3 ((mem_repl_ev hN).1 h2)
  · obtain ⟨α, hα, h1⟩ := (hX y).1 hy
    obtain ⟨k, hk⟩ := isImg_restrict hlO hα h
    obtain ⟨b, rfl, hb⟩ := (hcExt_iff hk).1 h1
    have hb0 : b ≠ ∅ := fun h => hy0 (by rw [h, hk.emb.map_empty])
    obtain ⟨z₀, hz₀⟩ := nonempty_iff.1 hb0
    obtain ⟨f, hf, h2, h3⟩ := exists_enum_omega z₀ ((leC_of_subset (subset_tc b)).trans hb)
    have hf' : IsFunc f omega b := hf.isFunc fun n hn =>
      (h2 n hn).elim id fun h => h ▸ hz₀
    refine ⟨hk.emb f, (hX _).2 (exists_hcExt hl h hα (hk.inExt_iff.2 ⟨f, rfl⟩) ?_), ?_,
      fun z hz => ?_⟩
    · have hbl : hk.emb b ∈ Vs (e l) := hXl _ hy
      have hωl : omega ∈ e l := by rw [← e.map_omega]; exact e.mem_iff.2 hl.2.1
      refine (mem_Vs hel.1).2 ((isOrd_rk _).mem_of_subset_of_mem hel.1 (rk_mono fun z hz => ?_)
        ((mem_Vs hel.1).1 (prod_mem_Vs hel (ord_mem_Vs hel hωl) hbl)))
      have h4 : hk.emb f ⊆ hk.emb (prod omega b) := hk.emb.subset_iff.2 hf'.1
      rw [hk.emb.map_prod, hk.emb.map_omega] at h4
      exact h4 z hz
    · rw [← hk.emb.map_omega]; exact hk.emb.isFunc_iff.2 hf'
    · obtain ⟨w, hw, rfl⟩ := hk.emb.mem_map.1 hz
      obtain ⟨n, hn, rfl⟩ := h3 w hw
      exact ⟨hk.emb n, by rw [← hk.emb.map_omega]; exact hk.emb.mem_iff.2 hn, (hk.emb.map_app _ _).symm⟩

/-- **From the closure conditions to the collapse** (`lem:7.5`): Lemma 7.5 from (2) to (1), for the range
`N` of an end embedding of a countable model. -/
theorem exists_hcStar (hN : ∀ x, x ∈ N ↔ ∃ w, x = e w) (hl : IsBeth l) (hNc : N ≼ᶜ omega)
    (hX : X ≼ᶜ omega) (hXl : X ⊆ Vs (e l)) (h0 : ∅ ∈ X) (hp : ∀ x y, x ∈ X → y ∈ X → upair x y ∈ X)
    (h1 : GenClosed N (e l) X) (h2 : CtblClosed X) :
    ∃ (H : Generic (levyCol l)) (S : U), IsImg e H S ∧
      ∀ y, y ∈ X ↔ ∃ α, α ∈ l ∧ HCExt e (S ∩ e (colP α)) y := by
  have hlO := hl.1.1
  have hel : IsLim (e l) := e.isLim_iff.2 hl.1
  -- the generic filters in `X`
  let T : U := sep X fun h => ∃ P R, P ∈ N ∩ Vs (e l) ∧ R ∈ N ∩ Vs (e l) ∧ IsPoset P R ∧
    IsGenOver N P R h ∧ repl N (ev h) ∩ Vs (e l) ⊆ X
  have hT : ∀ {h}, h ∈ T → h ∈ X ∧ (∃ ℚ : ForcingNotion W, ℚ.P ∈ Vs l ∧ ℚ.R ∈ Vs l ∧
      ∃ k : Generic ℚ, IsImg e k h) ∧ ∀ z, z ∈ Vs (e l) → InExt e h z → z ∈ X := fun {h} hh => by
    obtain ⟨h3, P, R, hP, hR, hPR, hg, h4⟩ :=
      (mem_sep (by unfold IsPoset IsGenOver; prove_def)).1 hh
    obtain ⟨hP, hP'⟩ := mem_inter.1 hP
    obtain ⟨hR, hR'⟩ := mem_inter.1 hR
    obtain ⟨P, rfl⟩ := (hN _).1 hP
    obtain ⟨R, rfl⟩ := (hN _).1 hR
    have hVs : ∀ {a}, e a ∈ Vs (e l) → a ∈ Vs l := fun {a} ha => by
      rw [mem_Vs hel.1, ← e.map_rk, e.mem_iff] at ha; exact (mem_Vs hlO).2 ha
    refine ⟨h3, ⟨⟨P, R, e.isPoset_iff.1 hPR⟩, hVs hP', hVs hR', (isGenOver_iff hN).1 hg⟩,
      fun z hz hz' => h4 z (mem_inter.2 ⟨(mem_repl_ev hN).2 hz', hz⟩)⟩
  have hT' : ∀ y, y ∈ X → ∃ h, h ∈ T ∧ y ∈ repl N (ev h) := fun y hy => by
    obtain ⟨P, R, h, h3, hP, hR, hPR, hg, h4, h5⟩ := h1 y hy
    exact ⟨h, (mem_sep (by unfold IsPoset IsGenOver; prove_def)).2 ⟨h3, P, R, hP, hR, hPR, hg, h5⟩, h4⟩
  -- the chain
  obtain ⟨x, -, hx, hx'⟩ := exists_enum_omega ∅ hX
  obtain ⟨g₀, hg₀, -⟩ := hT' ∅ h0
  obtain ⟨g, hg, -, hgs⟩ := exists_dc (S := T) (s₀ := g₀)
    (R := fun n h h' => upair h (app x n) ∈ repl N (ev h')) (by prove_def) hg₀ fun n hn h hh =>
      hT' _ (hp _ _ (hT hh).1 ((hx n hn).elim id fun h => h ▸ h0))
  have hgT : ∀ n, n ∈ (omega : U) → app g n ∈ T := fun n hn => hg.app_mem hn
  have hstep : ∀ n, n ∈ (omega : U) →
      InExt e (app g (succ n)) (app g n) ∧ InExt e (app g (succ n)) (app x n) := fun n hn => by
    obtain ⟨-, ⟨ℚ, -, -, k, hk⟩, -⟩ := hT (hgT _ (succ_mem_omega hn))
    have h3 := (mem_repl_ev hN).1 (hgs n hn)
    exact ⟨inExt_mem hk h3 (mem_upair.2 (.inl rfl)), inExt_mem hk h3 (mem_upair.2 (.inr rfl))⟩
  have hmem : ∀ y, y ∈ X → ∃ n, n ∈ (omega : U) ∧ InExt e (app g n) y := fun y hy => by
    obtain ⟨n, hn, rfl⟩ := hx' y hy
    exact ⟨_, succ_mem_omega hn, (hstep n hn).2⟩
  have hc : IsChain e l g := by
    refine ⟨fun n hn => (hT (hgT n hn)).2.1, fun n hn => (hstep n hn).1, fun η hη => ?_⟩
    by_cases h3 : e (Vs η) = ∅
    · exact ⟨∅, empty_mem_omega, ∅, fun z hz => (notMem_empty z (h3 ▸ hz)).elim⟩
    obtain ⟨-, ⟨ℚ, -, -, k, hk⟩, h4⟩ := hT hg₀
    have h5 : e (Vs η) ∈ X := by
      refine h4 _ ?_ (hk.inExt_iff.2 ⟨_, (hk.emb_chk _).symm⟩)
      rw [mem_Vs hel.1, ← e.map_rk]
      exact e.mem_iff.2 ((mem_Vs hlO).1 (Vs_mem_Vs hl.1 hη))
    obtain ⟨f, hf, -, h6⟩ := h2 _ h5 h3
    obtain ⟨n, hn, a, rfl⟩ := hmem f hf
    exact ⟨n, hn, a, h6⟩
  have hD : e (power (colP l)) ≼ᶜ omega := by
    refine (leC_of_subset fun z hz => ?_).trans hNc
    obtain ⟨w, -, rfl⟩ := e.mem_map.1 hz
    exact (hN _).2 ⟨w, rfl⟩
  obtain ⟨H, S, hS, -, h3⟩ :=
    hc.exists_collapse hl.1 hl.2.1 (fun _ => IsBeth.sizeLt_Vs hl) hD (empty_mem_colP l)
  have hS : IsImg e H S := hS
  refine ⟨H, S, hS, fun y => ⟨fun hy => ?_, fun ⟨α, hα, hy⟩ => ?_⟩⟩
  · -- a counting of the transitive closure of `y`
    have h4 : tc y ∈ X := by
      obtain ⟨n, hn, h4⟩ := hmem y hy
      obtain ⟨-, ⟨ℚ, -, -, k, hk⟩, h5⟩ := hT (hgT n hn)
      refine h5 _ ?_ (inExt_tc hk h4)
      have h6 := (mem_Vs hel.1).1 (hXl y hy)
      exact mem_Vs'.2 ⟨rk y, h6, tc_subset (isTrans_Vs (isOrd_rk y)) fun z hz =>
        (mem_Vs (isOrd_rk y)).2 (rk_mem hz)⟩
    obtain ⟨f, hf, hf'⟩ : ∃ f, f ∈ X ∧ ∀ z, z ∈ tc y → ∃ n, n ∈ (omega : U) ∧ app f n = z := by
      by_cases h5 : tc y = ∅
      · exact ⟨∅, h0, fun z hz => (notMem_empty z (h5 ▸ hz)).elim⟩
      · obtain ⟨f, hf, -, h6⟩ := h2 _ h4 h5
        exact ⟨f, hf, h6⟩
    obtain ⟨n, hn, h5⟩ := hmem _ (hp y f hy hf)
    obtain ⟨α, hα, h6⟩ := (h3 _).1 ⟨n, hn, h5⟩
    have h6 : InExt e (S ∩ e (colP α)) (upair y f) := h6
    obtain ⟨k, hk⟩ := isImg_restrict hlO hα hS
    obtain ⟨b, rfl⟩ := hk.inExt_iff.1 (inExt_mem hk h6 (mem_upair.2 (.inl rfl)))
    obtain ⟨c, rfl⟩ := hk.inExt_iff.1 (inExt_mem hk h6 (mem_upair.2 (.inr rfl)))
    refine ⟨α, hα, (hcExt_iff hk).2 ⟨b, rfl, leC_of_surj_ord isOrd_omega (F := app c) fun z hz => ?_⟩⟩
    obtain ⟨m, hm, h7⟩ := hf' (hk.emb z) (by rw [← hk.emb.map_tc]; exact hk.emb.mem_iff.2 hz)
    rw [← hk.emb.map_omega] at hm
    obtain ⟨m, hm', rfl⟩ := hk.emb.mem_map.1 hm
    exact ⟨m, hm', hk.emb.eq_iff.1 (by rw [hk.emb.map_app, h7])⟩
  · obtain ⟨k, hk⟩ := isImg_restrict hlO hα hS
    have h4 := hy.mem_Vs hl (colP_mem_Vs hl.1 hl.2.1 hα) hk
    obtain ⟨n, hn, h5⟩ := (h3 y).2 ⟨α, hα, hy.1⟩
    exact (hT (hgT n hn)).2.2 y h4 h5

end DerivedModel
