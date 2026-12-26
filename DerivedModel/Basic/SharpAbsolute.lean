module

public import DerivedModel.Basic.SharpRemarkable

/-!
# Sharps: absoluteness

The notions of `DerivedModel.Basic.SharpDefs` are `Δ₁` for sets `s` of reals, so that two transitive models
of ZF agree about them.

* `Sharp.D1.isInd`, `Sharp.D1.isLoc`, `Sharp.D1.isGam`, `Sharp.D1.isRem`: one `Σ₁` formula defines the
  relation in all models of ZF, and one defines its negation.
* `EndEmb.isSharp_of_isSharp`: let `W` be a transitive submodel of `V` with all the reals and all the
  ordinals of `V`. If `B` is `C^#` in `W`, then `B` is `C^#` in `V`. Dependent choice is not used.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem D1.isLim (h₁ : S1T f₁) : D1 fun A c => IsLim (f₁ A c) := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 1 → A) => IsLim (c 0) := by
    refine .congr (P := fun A c => IsOrd (c 0) ∧ (∃ β, β ∈ c 0 ∧ β = β) ∧ ∀ β, β ∈ c 0 →
      SetModel.succ β ∈ c 0) (by prove_s1) fun A c => ?_
    simp only [IsLim, and_true]
  exact h.comp (θ := ![f₁]) fun i => by fin_cases i; assumption

theorem D1.subsetRl (h₁ : S1T f₁) : D1 fun A c => f₁ A c ⊆ Rl A := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 1 → A) => c 0 ⊆ Rl A := by
    refine .congr (P := fun A c => ∀ x, x ∈ c 0 → IsFunc x omega omega) (by prove_s1) fun A c => ?_
    exact forall₂_congr fun x _ => mem_Rl
  exact h.comp (θ := ![f₁]) fun i => by fin_cases i; assumption

private theorem lvl {k : ℕ} {f g h i : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : S1T f) (hg : S1T g)
    (hh : S1T h) (hi : S1T i) : S1T fun A c => Lv (opair (f A c) (g A c)) (app (h A c) (i A c)) :=
  .Lv (.opair hf hg) (.app hh hi)

theorem D1.isInd (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) (h₅ : S1T f₅) :
    D1 fun A c => f₂ A c ⊆ Rl A ∧ IsInd (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
      c 1 ⊆ Rl A ∧ IsInd (c 0) (c 1) (c 2) (c 3) (c 4) := by
    refine .congr (P := fun A c => c 1 ⊆ Rl A ∧ IsLim (c 3) ∧ IsFn (c 4) (c 3) ∧
      (∀ ξ, ξ ∈ c 3 → IsOrd (app (c 4) ξ)) ∧
      (∀ η, η ∈ c 3 → ∀ ξ, ξ ∈ η → app (c 4) ξ ∈ app (c 4) η) ∧
      (∀ ξ, ξ ∈ c 3 → IsZFs (Lv (opair (c 0) (c 1)) (app (c 4) ξ))) ∧
      (∀ η, η ∈ c 3 → ∀ ξ, ξ ∈ η → ∀ k, k ∈ Vs (omega : A) →
        ∀ q, q ∈ FinSeq (Lv (opair (c 0) (c 1)) (app (c 4) ξ)) →
          (q ∈ Sat (Lv (opair (c 0) (c 1)) (app (c 4) ξ)) k ↔
            q ∈ Sat (Lv (opair (c 0) (c 1)) (app (c 4) η)) k)) ∧
      ∀ y, y ∈ c 1 → ∀ v, v ∈ FinSeq (c 3) → IncS v (succ (tg y)) (c 3) →
        (y ∈ c 2 ↔ Tr (opair (c 0) (c 1)) (cmp (c 4) v) (tg y) (tg (odd y)) (odd (odd y)))) ?_ fun A c => ?_
    · refine .and (D1.subsetRl (.var _)) (.and (D1.isLim (.var _)) (.and (by prove_s1) (.and (by prove_s1)
        (.and (by prove_s1) (.and ?_ (.and ?_ ?_))))))
      · exact .ball (.var _) (D1.isZFs (lvl (.var _) (.var _) (.var _) (.var _)))
      · exact .ball (.var _) (.ball (.var _) (.ball .Vs_omega (.ball (.FinSeq (lvl (.var _) (.var _) (.var _)
          (.var _))) (.iff (.mem (.var _) (.Sat (lvl (.var _) (.var _) (.var _) (.var _)) (.var _)))
            (.mem (.var _) (.Sat (lvl (.var _) (.var _) (.var _) (.var _)) (.var _)))))))
      · exact .ball (.var _) (.ball (.FinSeq (.var _)) (.imp (D1.incS (.var _) (.succ (S1T.tg (.var _)))
          (.var _)) (.iff (.mem (.var _) (.var _)) (D1.tr (.opair (.var _) (.var _))
            (S1T.cmp (.var _) (.var _)) (S1T.tg (.var _)) (S1T.tg (.odd (.var _))) (.odd (.odd (.var _)))))))
    · refine and_congr_right fun hs => ⟨?_, ?_⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨h1, h2, h3, h4, h5, h6, fun y hy v _ => h7 y hy v⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨h1, h2, h3, h4, h5, h6, fun y hy v hv =>
          h7 y hy v (mem_FinSeq.2 ⟨_, succ_mem_omega (tg_mem (hs y hy)), hv.1⟩) hv⟩
  exact h.comp (θ := ![f₁, f₂, f₃, f₄, f₅]) fun i => by fin_cases i <;> assumption

theorem D1.isLoc (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) (h₅ : S1T f₅) :
    D1 fun A c => IsLoc (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 5 → A) => IsLoc (c 0) (c 1) (c 2) (c 3) (c 4) := by
    refine .congr (P := fun A c => (c 1 ⊆ Rl A ∧ IsInd (c 0) (c 1) (c 2) (c 3) (c 4)) ∧
      ∀ ξ, ξ ∈ c 3 → ∀ x, x ∈ Lv (opair (c 0) (c 1)) (app (c 4) ξ) → IsFunc x omega omega → x ∈ c 1)
      ?_ fun A c => ?_
    · refine .and (D1.isInd (.var _) (.var _) (.var _) (.var _) (.var _)) (.ball (.var _) (.ball ?_ ?_))
      · exact lvl (.var _) (.var _) (.var _) (.var _)
      · prove_s1
    exact ⟨fun h => ⟨⟨h.sub, h.toIsInd⟩, fun ξ hξ x hx h1 => h.rl ξ hξ x hx (mem_Rl.2 h1)⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => { h2 with sub := h1, rl := fun ξ hξ x hx h => h3 ξ hξ x hx (mem_Rl.1 h) }⟩
  exact h.comp (θ := ![f₁, f₂, f₃, f₄, f₅]) fun i => by fin_cases i <;> assumption

theorem D1.isRem (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) :
    D1 fun A c => IsRem (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 4 → A) => IsRem (c 0) (c 1) (c 2) (c 3) := by
    refine .congr (P := fun A c => ∀ e, e ∈ c 2 → ∀ n, n ∈ (omega : A) → ∀ v, v ∈ FinSeq (c 2) →
      ∀ v', v' ∈ FinSeq (c 2) → IncS v (succ n) (c 2) → IncS v' (succ n) (c 2) →
      (∀ k, k ∈ succ n → app v k = app v' k ∨ (e ⊆ app v k ∧ e ⊆ app v' k)) → ∀ t, t ∈ c 1 →
        Fv (opair (c 0) (c 1)) (cmp (c 3) v) n t ∈ Lv (opair (c 0) (c 1)) (app (c 3) e) →
          Fv (opair (c 0) (c 1)) (cmp (c 3) v') n t = Fv (opair (c 0) (c 1)) (cmp (c 3) v) n t) ?_
      fun A c => ?_
    · refine .ball (.var _) (.ball .omega (.ball (.FinSeq (.var _)) (.ball (.FinSeq (.var _))
        (.imp (D1.incS (.var _) (.succ (.var _)) (.var _)) (.imp (D1.incS (.var _) (.succ (.var _)) (.var _))
          (.imp (by prove_s1) (.ball (.var _) (.imp (.mem ?_ (lvl (.var _) (.var _) (.var _) (.var _)))
            (.eq ?_ ?_)))))))))
      all_goals exact S1T.fv (.opair (.var _) (.var _)) (S1T.cmp (.var _) (.var _)) (.var _) (.var _)
    · exact ⟨fun h e he n hn v _ v' _ hv hv' => h e he n hn v hv v' hv', fun h e he n hn v hv v' hv' =>
        h e he n hn v (mem_FinSeq.2 ⟨_, succ_mem_omega hn, hv.1⟩) v'
          (mem_FinSeq.2 ⟨_, succ_mem_omega hn, hv'.1⟩) hv hv'⟩
  exact h.comp (θ := ![f₁, f₂, f₃, f₄]) fun i => by fin_cases i <;> assumption

theorem D1.isGam (h₁ : S1T f₁) (h₂ : S1T f₂) (h₃ : S1T f₃) (h₄ : S1T f₄) (h₅ : S1T f₅) :
    D1 fun A c => f₂ A c ⊆ Rl A ∧ IsGam (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
      c 1 ⊆ Rl A ∧ IsGam (c 0) (c 1) (c 2) (c 3) (c 4) := by
    refine .congr (P := fun A c => (c 1 ⊆ Rl A ∧ IsInd (c 0) (c 1) (c 2) (c 3) (c 4)) ∧
      (∀ γ, γ ∈ c 3 → IsLim γ → ∀ δ, δ ∈ app (c 4) γ → ∃ ξ, ξ ∈ γ ∧ δ ∈ app (c 4) ξ) ∧
      ∀ γ, γ ∈ succ (c 3) → IsLim γ → ∀ ξ, ξ ∈ γ → ∀ x, x ∈ Lv (opair (c 0) (c 1)) (app (c 4) ξ) →
        ∃ n, n ∈ (omega : A) ∧ ∃ v, v ∈ FinSeq γ ∧ IncS v (succ n) γ ∧ ∃ t, t ∈ c 1 ∧
          x = Fv (opair (c 0) (c 1)) (cmp (c 4) v) n t) ?_ fun A c => ?_
    · refine .and (D1.isInd (.var _) (.var _) (.var _) (.var _) (.var _)) (.and (.ball (.var _)
        (.imp (D1.isLim (.var _)) (by prove_s1))) (.ball (.succ (.var _)) (.imp (D1.isLim (.var _))
          (.ball (.var _) (.ball (lvl (.var _) (.var _) (.var _) (.var _)) (.bex .omega (.bex (.FinSeq (.var _))
            (.and (D1.incS (.var _) (.succ (.var _)) (.var _)) (.bex (.var _) (.eq (.var _) (S1T.fv
              (.opair (.var _) (.var _)) (S1T.cmp (.var _) (.var _)) (.var _) (.var _))))))))))))
    · constructor
      · rintro ⟨hs, h⟩
        refine ⟨⟨hs, h.toIsInd⟩, h.cont, fun γ hγ hγl ξ hξ x hx => ?_⟩
        obtain ⟨n, hn, v, hv, h1⟩ := h.gen γ hγ hγl ξ hξ x hx
        exact ⟨n, hn, v, mem_FinSeq.2 ⟨_, succ_mem_omega hn, hv.1⟩, hv, h1⟩
      · rintro ⟨⟨hs, h1⟩, h2, h3⟩
        refine ⟨hs, { h1 with cont := h2, gen := fun γ hγ hγl ξ hξ x hx => ?_ }⟩
        obtain ⟨n, hn, v, -, hv, h1⟩ := h3 γ hγ hγl ξ hξ x hx
        exact ⟨n, hn, v, hv, h1⟩
  exact h.comp (θ := ![f₁, f₂, f₃, f₄, f₅]) fun i => by fin_cases i <;> assumption

end Uniform

end Sharp

variable {V W : Type u} [L.Structure V] [IsZF V] [L.Structure W] [IsZF W]

/-- **Upward correctness.** Let `W` be a transitive model of ZF in a model `V` of ZF, with all the reals and
all the ordinals of `V`. A set that is the sharp of `C` in `W` is the sharp of `C` in `V`. -/
theorem _root_.SetModel.EndEmb.isSharp_of_isSharp (e : EndEmb W V)
    (hR : ∀ x, x ∈ Rl V → ∃ y, e y = x) (hO : ∀ α, IsOrd α → ∃ β, e β = α) {C B : W} (h : IsSharp C B) :
    IsSharp (e C) (e B) := by
  have hRl := e.map_Rl_eq hR
  refine ⟨hRl ▸ e.subset_iff.2 h.1, fun α hα => ?_⟩
  obtain ⟨β, rfl⟩ := hO α hα.1
  have hβ : IsLim β := (Sharp.D1.isLim (f₁ := fun _ c => c 0) (.var 0)).endEmb_iff e ![β] |>.1 hα
  obtain ⟨i, hi⟩ := h.2 β hβ
  have h1 := ((Sharp.D1.isGam (f₁ := fun _ c => c 0) (f₂ := fun _ c => c 1) (f₃ := fun _ c => c 2)
    (f₄ := fun _ c => c 3) (f₅ := fun _ c => c 4) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).endEmb_iff e
      ![C, Rl W, B, β, i]).2 ⟨Subset.refl _, hi⟩
  have h2 : Sharp.IsGam (e C) (e (Rl W)) (e B) (e β) (e i) := h1.2
  exact ⟨e i, hRl ▸ h2⟩

end DerivedModel
