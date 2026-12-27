module

public import SetModel

/-!
# Strong embeddings into inner models

Let `i : W → V` be an end embedding of a model `W` in `V`.

* `StrongAt κ l i J`: the elementary embedding `J : V → W` has the critical point `κ`, the ordinal
  `l` is below `J(κ)`, the set `V_l` is contained in `W`, and the restriction of `J` to each set of
  `V` belongs to `V`. The definition refers to an arbitrary model `W`, so that it applies to the
  lift `V[G] → W[G]` without the definability of the ground model `V` in `V[G]`.
* `StrongAt.exists_strongEmb`: the restriction of `J` to a set `V_μ` is a strong embedding of sets.
  It follows that `κ` is inaccessible (`StrongAt.isInacc`), that `J` is the identity on `V_κ`
  (`StrongAt.app_eq_self`), and that the elements `t` of `J(V_κ)` generate `κ`-complete ultrafilters
  on `V_κ` (`StrongAt.exists_der`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-- The elementary embedding `J : V → W` in the inner model `W` witnesses that `κ` is `l`-strong. -/
structure StrongAt [IsZF V] (κ l : V) {W : Type u} [L.Structure W] (i : EndEmb W V)
    (J : V ↪ₑ[L] W) : Prop where
  isOrd : IsOrd κ
  crit : ∀ α, α ∈ κ → i (J α) = α
  moved : κ ∈ i (J κ)
  l_mem : l ∈ i (J κ)
  sub : ∀ x, x ∈ Vs l → ∃ w, i w = x
  amen : ∀ X : V, ∃ j : V, ∀ x, x ∈ X → app j x = i (J x)

theorem isZF_of_emb {V W : Type*} [L.Structure V] [L.Structure W] [IsZF V] (J : V ↪ₑ[L] W) :
    IsZF W := by
  have : W ⊨ ZF := (J.theory_model_iff ZF).1 models_ZF
  infer_instance

theorem isZFC_of_emb {V W : Type*} [L.Structure V] [L.Structure W] [IsZFC V] (J : V ↪ₑ[L] W) :
    IsZFC W := by
  have : W ⊨ ZFC := (J.theory_model_iff ZFC).1 models_ZFC
  infer_instance

theorem emb_mem_iff {V W : Type*} [L.Structure V] [L.Structure W] (J : V ↪ₑ[L] W) {x y : V} :
    J x ∈ J y ↔ x ∈ y := (DP2.mem (.var 0) (.var 1)).map J ![x, y]

theorem emb_subset_iff {V W : Type*} [L.Structure V] [L.Structure W] (J : V ↪ₑ[L] W) {x y : V} :
    J x ⊆ J y ↔ x ⊆ y := (DP2.subset (.var 0) (.var 1)).map J ![x, y]

namespace StrongAt

section ZF

variable [IsZF V] {κ l : V} {W : Type u} [L.Structure W] {i : EndEmb W V} {J : V ↪ₑ[L] W}

theorem mono (h : StrongAt κ l i J) [IsZF W] (hl : IsOrd l) {l' : V} (hl' : l' ∈ l) :
    StrongAt κ l' i J :=
  { h with
    l_mem := ((i.isOrd_iff.2 ((UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) J ![κ]).2
      h.isOrd)).1 _ h.l_mem) _ hl'
    sub := fun x hx => h.sub x (Vs_mono (hl.mem hl') hl (hl.1 _ hl') x hx) }

theorem isOrd_J (h : StrongAt κ l i J) [IsZF W] : IsOrd (J κ) :=
  (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) J ![κ]).2 h.isOrd

theorem isOrd_l (h : StrongAt κ l i J) [IsZF W] : IsOrd l :=
  (i.isOrd_iff.2 h.isOrd_J).mem h.l_mem

end ZF

variable [IsZFC V] {κ l : V} {W : Type u} [L.Structure W] [IsZFC W] {i : EndEmb W V}
  {J : V ↪ₑ[L] W}

/-- An elementary embedding sends `V_x` to `V_{J(x)}`. -/
theorem emb_Vs (J : V ↪ₑ[L] W) (x : V) : J (Vs x) = Vs (J x) :=
  UT.map_eq (f := fun _ c => Vs (c 0)) (by prove_up) J ![x]

/-- The restriction of the embedding to a set `V_μ`. -/
theorem exists_strongEmb (h : StrongAt κ l i J) {ξ : V} (hξ : IsOrd ξ) : ∃ μ N j,
    ξ ∈ μ ∧ StrongEmb ∅ κ l μ N j ∧ ∀ x, x ∈ Vs μ → app j x = i (J x) := by
  obtain ⟨μ, hμ, hξμ⟩ := exists_smallCard_mem (hξ.union h.isOrd)
  have hμO : IsOrd μ := hμ.isOrd
  have hκμ : κ ∈ μ := h.isOrd.mem_of_subset_of_mem hμO (fun z hz => mem_union.2 (.inr hz)) hξμ
  have hξμ' : ξ ∈ μ := hξ.mem_of_subset_of_mem hμO (fun z hz => mem_union.2 (.inl hz)) hξμ
  obtain ⟨j₀, hj₀⟩ := h.amen (Vs μ)
  let j : V := lam (Vs μ) (app j₀)
  have hj : ∀ x, x ∈ Vs μ → app j x = i (J x) := fun x hx => (app_lam hx).trans (hj₀ x hx)
  have hJT : IsTrans (J (Vs μ)) :=
    (UP.map_iff (P := fun _ c => IsTrans (c 0)) (by prove_up) J ![Vs μ]).2 (isTrans_Vs hμO)
  have hjf : IsFunc j (Vs μ) (i (J (Vs μ))) := (isFn_lam _).isFunc fun x hx => by
    rw [hj x hx, i.mem_iff]; exact (emb_mem_iff J).2 hx
  have hE : SetEmb j (Vs μ) (i (J (Vs μ))) := ⟨hjf, fun {n} φ c hc => by
    have h1 : (fun k => app j (c k)) = fun k => i (J (c k)) := funext fun k => hj _ (hc k)
    rw [h1, i.rIn_iff]
    exact (DP2.rIn φ (f := fun c : Fin (n + 1) → V => c 0) (f' := fun c : Fin (n + 1) → W => c 0)
      (v := fun k c => c k.succ) (v' := fun k c => c k.succ) (.var _) fun k => .var _).map J
        (Fin.cons (Vs μ) c)⟩
  have hκμ' : κ ∈ Vs μ := ord_mem_Vs hμ.1.1 hκμ
  have hC : IsCrit j κ := ⟨fun α hα => by
    rw [hj α (ord_mem_Vs hμ.1.1 (hμO.trans hα hκμ)), h.crit α hα], by rw [hj κ hκμ']; exact h.moved⟩
  have hN : IsTrans (i (J (Vs μ))) := i.isTrans_iff.2 hJT
  obtain ⟨h1, h2⟩ := hE.isLim_crit (isTrans_Vs hμO) hN h.isOrd hκμ' hC
  have hVκ : i (Vs (J κ)) = app j (Vs κ) := by
    rw [hj _ (Vs_mem_Vs hμ.1.1 hκμ)]
    exact congrArg i (emb_Vs J κ).symm
  refine ⟨μ, _, j, hξμ', ⟨hμ, hκμ, h1, h2, hN, hE, hC, by rw [hj κ hκμ']; exact h.l_mem,
    fun x hx => ?_, ?_⟩, hj⟩
  · obtain ⟨w, rfl⟩ := h.sub x hx
    rw [← hVκ, i.mem_iff, mem_Vs h.isOrd_J, ← i.mem_iff, i.map_rk]
    exact (i.isOrd_iff.2 h.isOrd_J).trans ((mem_Vs h.isOrd_l).1 hx) h.l_mem
  · have h3 : (∅ : V) ∩ Vs κ = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).1
    have h4 : (∅ : V) ∩ Vs l = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).1
    rw [h3, h4, hj _ (ord_mem_Vs hμ.1.1 (hμO.trans (empty_mem_lim h1) hκμ))]
    rw [show J ∅ = ∅ from UT.map_eq (n := 0) (f := fun _ _ => ∅) (by prove_up) J ![], i.map_empty]
    exact eq_empty_iff.2 fun z hz => notMem_empty z (mem_inter.1 hz).1

theorem isInacc (h : StrongAt κ l i J) : IsInacc κ := by
  obtain ⟨μ, N, j, -, h1, -⟩ := h.exists_strongEmb h.isOrd
  exact h1.isInacc

/-- The embedding is the identity on `V_κ`. -/
theorem app_eq_self (h : StrongAt κ l i J) {x : V} (hx : x ∈ Vs κ) : i (J x) = x := by
  obtain ⟨μ, N, j, -, h1, h2⟩ := h.exists_strongEmb h.isOrd
  rw [← h2 x (h1.mem_of_mem hx), h1.app_eq_self hx]

/-- The elements `t` of `J(V_κ)` generate `κ`-complete ultrafilters on `V_κ`, and the map that
assigns to `t` its ultrafilter is a set. -/
theorem exists_der (h : StrongAt κ l i J) : ∃ d : V, ∀ t, t ∈ i (J (Vs κ)) →
    app d t ∈ cms κ (Vs κ) ∧ ∀ X, X ∈ app d t ↔ X ⊆ Vs κ ∧ t ∈ i (J X) := by
  obtain ⟨μ, N, j, -, h1, h2⟩ := h.exists_strongEmb h.isOrd
  refine ⟨lam (i (J (Vs κ))) fun t => der j (Vs κ) t, fun t ht => ?_⟩
  rw [app_lam ht]
  refine ⟨mem_cms.2 (h1.isCM_der (by rwa [h2 _ h1.Vsκ_mem])), fun X => ?_⟩
  rw [mem_der]
  exact and_congr_right fun hX => by rw [h2 X (h1.mem_of_subset hX)]

end StrongAt

end DerivedModel
