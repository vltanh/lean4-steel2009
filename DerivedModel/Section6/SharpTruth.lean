module

public import DerivedModel.Basic.Sharp
public import DerivedModel.Basic.SharpGam

/-!
# The sharp of a set of reals and truth in `L(C, ℝ)`

Let `B` be the sharp of a set `C` of reals. The real that codes the natural number `0`, a formula
and a real `r` belongs to `B` if and only if the formula is true in `L(C, ℝ)` at `r`
(`exists_sharp_number`).

For the proof let `i` be a long sequence of indiscernibles for `B`. Every ordinal below an
indiscernible with a limit index `γ` is the value of a term at a real and finitely many indices
below `γ`, so that the indiscernible is smaller than an ordinal that depends only on `γ`
(`IsGam.app_mem`). So `i(Θ) = Θ` for the limit ordinals `Θ` that are closed under one operation on
ordinals, and the levels `L_Θ(C, ℝ)` for these ordinals reflect a given formula
(`InL.exists_stage_op`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- **Reflection for `L(X)`**, with a level that is closed under an operation `T` on ordinals. -/
theorem InL.exists_stage_op {V : Type u} [L.Structure V] [IsZF V] {X : V} {n k : ℕ}
    (φ : L.BoundedFormula Empty n) (c : Fin k → V) (hc : ∀ i, InL X (c i)) {T : V → V}
    (hT : DT fun c : Fin 1 → V => T (c 0)) (hTo : ∀ α, IsOrd α → IsOrd (T α)) :
    ∃ Θ, IsLim Θ ∧ (∀ α, α ∈ Θ → T α ∈ Θ) ∧ (∀ i, c i ∈ Lv X Θ) ∧
      ∀ e : Fin n → V, (∀ i, e i ∈ Lv X Θ) → (RIn (Lv X Θ) φ e ↔ RC (InL X) φ e) := by
  obtain ⟨G, hG, hGo, h1⟩ := exists_reflecting_op_class (N := InL X) (by prove_def) φ
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) :=
    fun hf => hG.subst (t := fun _ => _) fun _ => hf
  have hT' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => T (f c) :=
    fun hf => hT.subst (t := fun _ => _) fun _ => hf
  let Q : V → V → Prop := fun α β => ∀ x, x ∈ Vs α → InL X x → x ∈ Lv X β
  have hQ : ∀ α, IsOrd (lst (Q α)) ∧ Q α (lst (Q α)) := fun α => by
    obtain ⟨β, hβ, h⟩ := InL.exists_bound (X := X) (Vs α)
    have := lst_spec (P := Q α) hβ h
    exact ⟨this.1, this.2.1⟩
  have hQd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => lst (Q (f c)) :=
    fun hf => by prove_def
  obtain ⟨α₀, hα₀, hcα⟩ := exists_Vs_bound c
  obtain ⟨Θ, hΘ, h2, h3, -⟩ := exists_closed_stage isReg_omega hα₀
    (G := fun α => (G α ∪ T α) ∪ (lst (Q α) ∪ succ (rk (Lv X α))))
      (by prove_def) fun α hα => ((hGo α hα).union (hTo α hα)).union ((hQ α).1.union (isOrd_rk _).succ)
  have ho : ∀ α, α ∈ Θ → IsOrd α := fun α hα => hΘ.1.mem hα
  have k0 : ∀ {f : V → V}, (∀ α, IsOrd α → IsOrd (f α)) →
      (∀ α, f α ⊆ (G α ∪ T α) ∪ (lst (Q α) ∪ succ (rk (Lv X α)))) → ∀ α, α ∈ Θ → f α ∈ Θ :=
    fun hf hs α hα => (hf α (ho α hα)).mem_of_subset_of_mem hΘ.1 (hs α) (h3 α hα)
  have k1 := k0 hGo fun α z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))
  have k2 := k0 hTo fun α z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))
  have k3 := k0 (fun α _ => (hQ α).1) fun α z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
  have k4 := k0 (f := fun α => succ (rk (Lv X α))) (fun α _ => (isOrd_rk _).succ)
    fun α z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))
  have key : Lv X Θ = sep (Vs Θ) (InL X) := SetModel.ext fun x => by
    rw [mem_sep]
    constructor
    · intro hx
      refine ⟨?_, Θ, hΘ.1, hx⟩
      rw [Lv_lim hΘ, mem_bigU] at hx
      obtain ⟨α, hα, hx⟩ := hx
      exact (mem_Vs hΘ.1).2 (hΘ.1.trans (rk_mem hx) (hΘ.1.trans (mem_succ.2 (.inr rfl)) (k4 α hα)))
    · rintro ⟨hx, hxL⟩
      have h4 := hΘ.2.2 _ ((mem_Vs hΘ.1).1 hx)
      have h5 := (hQ _).2 x (mem_Vs_succ_rk x) hxL
      rw [Lv_lim hΘ, mem_bigU]
      exact ⟨_, k3 _ h4, h5⟩
  refine ⟨Θ, hΘ, k2, fun i => ?_, ?_⟩
  · rw [key, mem_sep]; exact ⟨Vs_mono hα₀ hΘ.1 ((hα₀.subset_iff hΘ.1).2 (.inl h2)) _ (hcα i), hc i⟩
  · rw [key]; exact h1 Θ hΘ k1

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {B C r α γ θ i : V}

open Sharp

/-- The set of the codes of terms at indices below `γ`. -/
noncomputable def termCd (γ : V) : V := prod (Rl V) (prod omega (FinSeq γ))

@[defn] theorem DT.termCd {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => termCd (f c) := by
  unfold DerivedModel.termCd; prove_def

/-- The indiscernible with the limit index `γ` is below every ordinal that does not inject into the
set of the terms at indices below `γ`. -/
theorem IsGam.app_mem (h : IsGam C (Rl V) B α i) (hγ : γ ∈ α) (hγl : IsLim γ) (hθ : IsOrd θ)
    (hθγ : ¬ θ ≼ᶜ termCd γ) : app i γ ∈ θ := by
  refine ((h.isOrd γ hγ).mem_or_subset hθ).resolve_right fun h1 => hθγ ((leC_of_subset h1).trans ?_)
  have h2 : ∀ δ, δ ∈ app i γ → ∃ q, q ∈ termCd γ ∧
      δ = Fv (opair C (Rl V)) (cmp i (psnd (psnd q))) (pfst (psnd q)) (pfst q) := fun δ hδ => by
    obtain ⟨ξ, hξ, h3⟩ := h.cont γ hγ hγl δ hδ
    have hξα := h.lim.1.trans hξ hγ
    obtain ⟨n, hn, v, hv, t, ht, h4⟩ := h.gen γ (mem_succ.2 (.inl hγ)) hγl ξ hξ δ
      (ord_subset_Lv _ (h.isOrd ξ hξα) _ h3)
    refine ⟨opair t (opair n v), opair_mem_prod.2 ⟨ht, opair_mem_prod.2 ⟨hn, mem_FinSeq.2
      ⟨_, succ_mem_omega hn, hv.1⟩⟩⟩, ?_⟩
    rw [psnd_opair, psnd_opair, pfst_opair, pfst_opair]; exact h4
  obtain ⟨g, hg, h3⟩ := exists_fn (R := fun δ q => q ∈ termCd γ ∧
      δ = Fv (opair C (Rl V)) (cmp i (psnd (psnd q))) (pfst (psnd q)) (pfst q)) (app i γ) h2
  exact ⟨g, hg.isFunc fun δ hδ => (h3 δ hδ).1, fun a b ha hb hab => by
    rw [(h3 a ha).2, (h3 b hb).2, hab]⟩

/-- The increasing sequence of indiscernibles is above the identity. -/
theorem subset_app_of_isInd (h : IsInd C (Rl V) B α i) {ξ : V} (hξ : ξ ∈ α) : ξ ⊆ app i ξ := by
  refine ((h.isOrd ξ hξ).mem_or_subset (h.lim.1.mem hξ)).resolve_left fun h1 => ?_
  obtain ⟨η, hη, ⟨h2, h3⟩, h4⟩ := (h.lim.1.mem hξ).exists_least (P := fun η => η ∈ α ∧ app i η ∈ η) ⟨hξ, h1⟩
  exact h4 _ h3 ⟨h.lim.1.trans h3 h2, h.mono _ h2 _ h3⟩

/-- **Truth in `L(C, ℝ)` and the sharp.** The code `K` is the number of the formula `φ` in all
models. -/
theorem IsSharp.mem_iff_rC (h : IsSharp C B) {φ : L.BoundedFormula Empty 3} {K : ℕ}
    (hK : (hfe (num K) : V) = code φ) (hr : r ∈ Rl V) :
    mk ∅ (mk (num K) r) ∈ B ↔ RC (InL (opair C (Rl V))) φ ![opair C (Rl V), r, ∅] := by
  have hlim : ∀ ξ : V, IsOrd ξ → ∃ γ, IsLim γ ∧ ξ ∈ γ := fun ξ hξ => by
    obtain ⟨Θ, h1, h2, -⟩ := exists_closed_stage isReg_omega hξ (G := fun α => α) (.var 0) fun _ h => h
    exact ⟨Θ, h1, h2⟩
  let M : V → V := fun ξ => lst fun β => IsLim β ∧ ξ ∈ β
  have hM : ∀ ξ, IsOrd ξ → IsLim (M ξ) ∧ ξ ∈ M ξ ∧ ∀ γ, IsLim γ → ξ ∈ γ → M ξ ⊆ γ := fun ξ hξ => by
    obtain ⟨γ, h1, h2⟩ := hlim ξ hξ
    obtain ⟨h3, h4, h5⟩ := lst_spec (P := fun β => IsLim β ∧ ξ ∈ β) h1.1 ⟨h1, h2⟩
    exact ⟨h4.1, h4.2, fun γ h6 h7 => (h6.1.mem_or_subset h3).resolve_left fun h8 => h5 γ h8 ⟨h6, h7⟩⟩
  let T : V → V := fun ξ => lst fun β => ¬ β ≼ᶜ termCd (M ξ)
  have hT : ∀ ξ, IsOrd (T ξ) ∧ ¬ T ξ ≼ᶜ termCd (M ξ) := fun ξ => by
    obtain ⟨κ, hκ, h1⟩ := exists_hartogs (termCd (M ξ))
    obtain ⟨h3, h4, -⟩ := lst_spec (P := fun β => ¬ β ≼ᶜ termCd (M ξ)) hκ.1 fun h2 =>
      mem_irrefl κ ((h1 κ).2 ⟨hκ.1, h2⟩)
    exact ⟨h3, h4⟩
  have hX : InL (opair C (Rl V)) (opair C (Rl V)) := ⟨∅, isOrd_empty, self_mem_Lv _ _⟩
  have hr' : r ∈ Lv (opair C (Rl V)) ∅ := mem_Lv_of_mem_right hr rfl
  obtain ⟨Θ, hΘ, hΘT, -, h1⟩ := InL.exists_stage_op (X := opair C (Rl V)) φ (k := 0) ![]
    (fun i => i.elim0) (T := T) (by prove_def) fun α _ => (hT α).1
  obtain ⟨α, hα, hΘα⟩ := hlim Θ hΘ.1
  obtain ⟨i, hi⟩ := h.2 α hα
  have hiΘ : app i Θ = Θ := by
    refine SetModel.ext fun δ => ⟨fun hδ => ?_, subset_app_of_isInd hi.toIsInd hΘα δ⟩
    obtain ⟨ξ, hξ, h2⟩ := hi.cont Θ hΘα hΘ δ hδ
    obtain ⟨h3, h4, h5⟩ := hM ξ (hΘ.1.mem hξ)
    have h6 : M ξ ∈ α := h3.1.mem_of_subset_of_mem hα.1 (h5 Θ hΘ hξ) hΘα
    have h7 := IsGam.app_mem hi h6 h3 (hT ξ).1 (hT ξ).2
    exact hΘ.1.trans h2 (hΘ.1.trans (hi.mono _ h6 _ h4) (hΘ.1.trans h7 (hΘT ξ hξ)))
  have h0 := empty_mem_omega (V := V)
  have hv := incS_single hΘα
  have hc : ∀ j, (![opair C (Rl V), r, ∅] : Fin 3 → V) j ∈ Lv (opair C (Rl V)) Θ := fun j => by
    fin_cases j
    · exact self_mem_Lv _ _
    · exact mem_Lv_of_mem_right hr rfl
    · exact ord_subset_Lv _ hΘ.1 _ (empty_mem_lim hΘ)
  have h2 := hi.type _ (mk_mem h0 (mk_mem (num_mem_omega K) hr)) (snoc ∅ Θ) (by
    rw [tg_mk h0 (mk_mem (num_mem_omega K) hr)]; exact hv)
  rw [tg_mk h0 (mk_mem (num_mem_omega K) hr), odd_mk h0 (mk_mem (num_mem_omega K) hr),
    tg_mk (num_mem_omega K) hr, odd_mk (num_mem_omega K) hr] at h2
  rw [h2, Sharp.Tr, hK, rst_empty, hv.app_cmp (mem_succ.2 (.inr rfl)),
    app_snoc_last (isFunc_empty _) hΘα, hiΘ, ← h1 _ hc, ← sq_mem_Sat φ hc]
  rfl

omit [IsZFC V] in
theorem inL_opair_empty [IsZF V] (X : V) : InL (opair ∅ X) = InL X := by
  have h1 : InL X (opair ∅ X) := by
    have h2 := (InL.emb X).map_opair ∅ ⟨X, inL_self X⟩
    rw [EndEmb.map_empty] at h2
    exact h2 ▸ (opair ∅ (⟨X, inL_self X⟩ : classSub (InL X))).property
  exact funext fun x => propext ⟨InL.trans h1, InL.trans (inL_right ∅ X)⟩

/-- **The sharp of `ℝ` and truth in `L(ℝ)`.** For every formula `φ` there is a natural number `K`
such that in all models of ZFC in which the sharp `B` of `ℝ` exists, `φ` is true in `L(ℝ)` at the
reals `x` if and only if the real that codes `0`, `K` and `x` is in `B`. -/
theorem exists_sharp_number {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ K : ℕ, ∀ {V : Type u} [L.Structure V] [IsZFC V] {B : V}, IsSharp ∅ B →
      ∀ x : Fin n → classSub (InL (Rl V)), (∀ i, (x i : V) ∈ Rl V) →
        (mk ∅ (mk (num K) (en fun i => (x i : V))) ∈ B ↔ φ.Realize Empty.elim x) := by
  have hφ : UP.{u} fun A (c : Fin 3 → A) => φ.Realize Empty.elim fun j : Fin n => dc j (c 1) :=
    UP.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩
      (t := fun j A c => dc j (c 1)) fun j => (S1T.dc j (.var 1)).ut
  obtain ⟨ψ, hψ⟩ := hφ
  obtain ⟨K, hK⟩ := Nb.code.{u} ψ
  refine ⟨K, fun {V} _ _ {B} hB x hx => ?_⟩
  have hr : en (fun i => (x i : V)) ∈ Rl V := en_mem (cstR_mem empty_mem_omega) (fun _ _ => jn_mem) hx
  rw [hB.mem_iff_rC (hK ⟨V⟩) hr]
  have h1 : InL (opair ∅ (Rl V)) (en fun i => (x i : V)) := (inL_right ∅ (Rl V)).mem hr
  let c : Fin 3 → classSub (InL (opair ∅ (Rl V))) :=
    ![⟨_, inL_self _⟩, ⟨_, h1⟩, ⟨∅, inL_left _ _⟩]
  have h2 : (![opair ∅ (Rl V), en fun i => (x i : V), ∅] : Fin 3 → V) = fun i => (c i : V) := by
    funext i; fin_cases i <;> rfl
  have h3 : (fun j : Fin n => ((dc j (c 1) : classSub (InL (opair ∅ (Rl V)))) : V)) = fun j => (x j : V) :=
    funext fun j => (s1t_map (f := fun _ (d : Fin 1 → _) => dc j (d 0)) (S1T.dc j (.var 0))
      (InL.emb (opair ∅ (Rl V))) ![⟨_, h1⟩]).trans (dc_en hx j)
  rw [h2, rC_iff, ← hψ ⟨_⟩ c, ← rC_iff φ x]
  refine (rC_iff φ fun j : Fin n => dc j (c 1)).symm.trans ?_
  rw [h3, inL_opair_empty]

end ZFC

end DerivedModel
