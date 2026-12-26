module

public import DerivedModel.Section3.ClosureReal
public import DerivedModel.Section8.Lemma8_3Formulas

/-!
# Real formulas and formulas over `HC` in small generic extensions

The end of the proof of Theorem 3.6 of J. R. Steel, *The derived model theorem*.

* `exists_homTree_real`: the homogeneous trees `T_{φ,κ}` for a real formula with one free variable.
* `exists_real_of_HCSat`: sentences over `(HC, ∈, A)` are equivalent to real sentences.
* `IsExtn.iUnion`, `exists_isExtn_sct`: finitely many sets are the sections of one.
* `exists_sentence_of_params`: parameters `x` of formulas over `HC` are eliminated by the predicates
  `{x}`.
* `IsExtn.hcSat_iff`: Theorem 3.6. `hcSat_sentence_iff_ext`, `hcSatR_iff_ext`: its forms with
  finitely many predicates and with real parameters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l κ A : V} {ℙ : ForcingNotion V} {G : Generic ℙ}
  {B : G.Ext}

/-- Finite unions of sets extend to the unions of the extensions. -/
theorem IsExtn.iUnion (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) : ∀ {m : ℕ}
    {f : Fin m → V} {g : Fin m → G.Ext}, (∀ i, IsExtn l G (f i) (g i)) →
      ∃ E E', IsExtn l G E E' ∧ (∀ x, x ∈ E ↔ ∃ i, x ∈ f i) ∧ ∀ x, x ∈ E' ↔ ∃ i, x ∈ g i
  | 0, _, _, _ => ⟨_, _, LCP.isExtn hl hℙ (G := G) (P := fun _ => False) (Q := fun _ => False)
      (.const _) (.const _) (fun _ _ => Iff.rfl) (.const _) (.const _),
      fun x => iff_of_false (fun h => ((mem_sep (.const _)).1 h).2) fun ⟨i, _⟩ => i.elim0,
      fun x => iff_of_false (fun h => ((mem_sep (.const _)).1 h).2) fun ⟨i, _⟩ => i.elim0⟩
  | m + 1, f, g, h => by
    obtain ⟨E, E', h1, h2, h3⟩ := IsExtn.iUnion hl hℙ G fun i => h i.succ
    refine ⟨_, _, (((h 0).sdiff hl hℙ).inter hl hℙ (h1.sdiff hl hℙ)).sdiff hl hℙ, fun x => ?_,
      fun x => ?_⟩
    · rw [mem_sdiff, mem_inter, mem_sdiff, mem_sdiff, h2, Fin.exists_fin_succ]
      have h4 : x ∈ f 0 → x ∈ Rl V := HomLt.subset (h 0).1 x
      have h5 : (∃ i : Fin m, x ∈ f i.succ) → x ∈ Rl V := fun ⟨i, hi⟩ =>
        HomLt.subset (h i.succ).1 x hi
      tauto
    · rw [mem_sdiff, mem_inter, mem_sdiff, mem_sdiff, h3, Fin.exists_fin_succ]
      have h4 : x ∈ g 0 → x ∈ Rl G.Ext := (h 0).subset x
      have h5 : (∃ i : Fin m, x ∈ g i.succ) → x ∈ Rl G.Ext := fun ⟨i, hi⟩ => (h i.succ).subset x hi
      tauto

/-- Finitely many sets and their extensions are the sections of one set and its extension
(`text:sequences`, for a finite sequence and its extension). -/
theorem exists_isExtn_sct (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {k : ℕ} {A : Fin k → V}
    {B : Fin k → G.Ext} (h : ∀ i, IsExtn l G (A i) (B i)) :
    ∃ E E', IsExtn l G E E' ∧ (∀ i : Fin k, secR E (num i) = A i) ∧
      ∀ i : Fin k, secR E' (num i) = B i := by
  have hφ : ∀ i : ℕ, UR.{u} fun W E (c : Fin 1 → W) =>
      app (c 0) ∅ = num i ∧ odd (c 0) ∈ E := fun i => by
    prove_ur
  choose φ hφ using hφ
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {E : W} {A : Fin k → W}, (∀ i, A i ⊆ Rl W) →
      (∀ x, x ∈ E ↔ ∃ i : Fin k, x ∈ sep (Rl W) fun y => (φ i).Real (A i) ![y]) →
        ∀ i : Fin k, secR E (num i) = A i := fun {W} _ _ {E A} hA h i => SetModel.ext fun y => by
    have hd : DP fun c : Fin 1 → W => jn (cstR (num i)) (c 0) ∈ E := by prove_def
    rw [secR, mem_sep hd, h]
    have h1 : ∀ (j : Fin k), y ∈ Rl W →
        (jn (cstR (num i)) y ∈ (sep (Rl W) fun y => (φ j).Real (A j) ![y]) ↔
        j = i ∧ y ∈ A j) := fun j hy => by
      have h2 := jn_mem (cstR_mem (num_mem_omega (V := W) i)) hy
      rw [mem_real₁, and_iff_right h2]
      refine (hφ j ⟨W⟩ (A j) ![jn (cstR (num i)) y] fun m => by
        have h : m = 0 := Subsingleton.elim _ _
        subst h; exact h2).symm.trans ?_
      change app (jn (cstR (num i)) y) ∅ = num j ∧ odd (jn (cstR (num i)) y) ∈ A j ↔ _
      have h3 := app_evn (w := jn (cstR (num i)) y) (empty_mem_omega (V := W))
      rw [dbl_empty, evn_jn (cstR_mem (num_mem_omega (V := W) i)) hy,
        app_cstR empty_mem_omega] at h3
      rw [← h3, odd_jn (cstR_mem (num_mem_omega (V := W) i)) hy, num_eq_iff, Fin.ext_iff]
      exact and_congr_left fun _ => eq_comm
    constructor
    · rintro ⟨hy, j, hj⟩
      obtain ⟨rfl, h4⟩ := (h1 j hy).1 hj
      exact h4
    · exact fun hy => ⟨hA i y hy, i, (h1 i (hA i y hy)).2 ⟨rfl, hy⟩⟩
  obtain ⟨E, E', h1, h2, h3⟩ := IsExtn.iUnion hl hℙ G fun i : Fin k =>
    isExtn_real₁ hl hℙ (h i) (φ i)
  exact ⟨E, E', h1, key (fun i => HomLt.subset (h i).1) h2, key (fun i => (h i).subset) h3⟩

/-- For a sentence, `HCSatR` is `HCSat`. -/
theorem hcSatR_zero {W : Type u} [L.Structure W] [IsZF W] {k : ℕ} {A : Fin k → W}
    {φ : (LP k).BoundedFormula Empty 0} {x : Fin 0 → W} {c : Fin 0 → HC W} :
    HCSatR A φ x ↔ HCSat A φ c :=
  ⟨fun ⟨d, _, h⟩ => Subsingleton.elim d c ▸ h, fun h => ⟨c, fun i => i.elim0, h⟩⟩

/-- **Parameters as predicates.** For every formula `φ` over `(HC, ∈, A_0, …, A_{k-1})` there is a
sentence with `n` more predicates that holds for the predicates `{x_0}, …, {x_{n-1}}` if and only if
`φ` holds at `x_0, …, x_{n-1}`. -/
theorem exists_sentence_of_params {k n : ℕ} (φ : (LP k).BoundedFormula Empty n) :
    ∃ χ : (LP (k + n)).BoundedFormula Empty 0, ∀ (W : Type u) [L.Structure W] [IsZF W]
      (A : Fin k → W) (x : Fin n → W),
      HCSat (Fin.append A fun j => upair (x j) (x j)) χ ![] ↔ HCSatR A φ x := by
  let g : LP k →ᴸ LP (k + n) :=
    { onFunction := fun _ f => f.elim
      onRelation := fun _ R => match R with
        | .mem => .mem
        | .pred i => .pred (Fin.castAdd n i) }
  let R : Fin n → (LP (k + n)).Relations 1 := fun j => RelP.pred (Fin.natAdd k j)
  refine ⟨BoundedFormula.exs (BoundedFormula.iInf (fun j : Fin n =>
    (R j).boundedFormula₁ (Term.var (Sum.inr j))) ⊓ g.onBoundedFormula φ), fun W _ _ A x => ?_⟩
  let s₁ := hcStr A
  let s₂ := hcStr (Fin.append A fun j => upair (x j) (x j))
  have : g.IsExpansionOn (HC W) :=
    ⟨fun f => f.elim, fun R c => by
      cases R with
      | mem => rfl
      | pred i =>
        refine propext ?_
        change (c 0).1 ∈ Fin.append A _ (Fin.castAdd n i) ↔ (c 0).1 ∈ A i
        rw [Fin.append_left]⟩
  have h1 (j : Fin n) (c : Fin n → HC W) :
      Structure.RelMap (R j) ![c j] ↔ (c j).1 = x j := by
    change (c j).1 ∈ Fin.append A _ (Fin.natAdd k j) ↔ _
    rw [Fin.append_right, mem_upair, or_self]
  have h2 : (![] : Fin 0 → HC W) = default := Subsingleton.elim _ _
  rw [HCSat, h2]
  refine BoundedFormula.realize_exs.trans (exists_congr fun c => ?_)
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, LHom.realize_onBoundedFormula]
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  rw [BoundedFormula.realize_rel₁]
  exact h1 j c

/-- For every sentence `φ` over `(HC, ∈, A)` there is a real sentence `ψ` that is true for a set `A`
of reals if and only if `φ` holds in `(HC, ∈, A)`. -/
theorem exists_real_of_HCSat (φ : (LP 1).BoundedFormula Empty 0) : ∃ ψ : RF 0,
    ∀ (W : ZModel.{u}) (A : W), A ⊆ Rl W → (HCSat ![A] φ ![] ↔ ψ.Real A ![]) := by
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSatR.{u} φ
  obtain ⟨θ, hθ⟩ : UR.{u} fun W E (c : Fin 1 → W) => odd (c 0) ∈ E := by prove_ur
  refine ⟨θ.subst Fin.elim0 ψ, fun W A hA => ?_⟩
  have h1 : ∀ x, x ∈ θ.ext A ((![] : Fin 0 → W) ∘ Fin.elim0) ↔ x ∈ Rl W ∧ odd x ∈ A := fun x => by
    have h0 : (Fin.snoc ((![] : Fin 0 → W) ∘ Fin.elim0) x : Fin 1 → W) = ![x] := by
      funext i
      obtain rfl : i = Fin.last 0 := Fin.fin_one_eq_zero i
      rw [Fin.snoc_last]; rfl
    rw [RF.mem_ext, h0]
    exact and_congr_right fun hx => (hθ W A ![x] fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hx).symm
  have h2 : (fun i : Fin 1 => secR (θ.ext A ((![] : Fin 0 → W) ∘ Fin.elim0)) (num i)) = ![A] := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine SetModel.ext fun y => ?_
    rw [secR, mem_sep]
    have hn := cstR_mem (num_mem_omega (V := W) ((0 : Fin 1) : ℕ))
    constructor
    · rintro ⟨hy, h3⟩
      have h4 := ((h1 _).1 h3).2
      rwa [odd_jn hn hy] at h4
    · intro hy
      have h4 := hA y hy
      exact ⟨h4, (h1 _).2 ⟨jn_mem hn h4, by rwa [odd_jn hn h4]⟩⟩
  have h3 := hψ W _ ![] (fun x hx => ((h1 x).1 hx).1) fun i => i.elim0
  rw [h2] at h3
  exact hcSatR_zero.symm.trans (h3.trans (RF.real_subst θ ψ _ fun i => i.elim0).symm)

/-- **Theorem 3.6** (`thm:3.6`) for `B = A^{V[G]}`, where the tree for `A` is `κ`-absolutely
complemented for some `κ < l` with `|ℙ| < κ`. A sentence over `(HC, ∈, A)` is equivalent to a real
sentence, and real sentences are absolute by the trees `T_{φ,κ}` (`IsExtn.real_iff`). -/
theorem IsExtn.hcSat_iff (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (h : IsExtn l G A B)
    (φ : (LP 1).BoundedFormula Empty 0) : HCSat ![A] φ ![] ↔ HCSat ![B] φ ![] := by
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSat.{u} φ
  have h1 := h.real_iff hl hℙ ψ (c := ![]) fun i => i.elim0
  rw [show (fun i => G.chkEmb ((![] : Fin 0 → V) i)) = ![] from funext fun i => i.elim0] at h1
  exact (hψ ⟨V⟩ A (HomLt.subset h.1)).trans (h1.symm.trans (hψ ⟨G.Ext⟩ B h.subset).symm)

/-- Theorem 3.6 for finitely many predicates `A_0, …, A_{k-1}`. They are the sections of one set
`E ∈ Hom_{<l}` (`exists_isExtn_sct`), and a sentence over `(HC, ∈, A_0, …, A_{k-1})` is equivalent
to a sentence over `(HC, ∈, E)` (`exists_real_of_HCSatR`, `exists_HCSatR_of_real`), to which
Theorem 3.6 applies. -/
theorem hcSat_sentence_iff_ext (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {k : ℕ} {A : Fin k → V}
    {B : Fin k → G.Ext} (h : ∀ i, IsExtn l G (A i) (B i)) (φ : (LP k).BoundedFormula Empty 0) :
    HCSat A φ ![] ↔ HCSat B φ ![] := by
  obtain ⟨E, E', h1, h2, h3⟩ := exists_isExtn_sct hl hℙ h
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSatR.{u} φ
  obtain ⟨χ, hχ⟩ := exists_HCSatR_of_real.{u} ψ
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {E : W} {A : Fin k → W}, E ⊆ Rl W →
      (∀ i : Fin k, secR E (num i) = A i) → (HCSat A φ ![] ↔ HCSat ![E] χ ![]) :=
      fun {W} _ _ {E A} hE hA => by
    have h4 := hψ ⟨W⟩ E ![] hE fun i => i.elim0
    rw [show (fun i : Fin k => secR E (num i)) = A from funext hA] at h4
    exact hcSatR_zero.symm.trans (h4.trans ((hχ ⟨W⟩ E ![] hE fun i => i.elim0).symm.trans
      hcSatR_zero))
  exact (key (HomLt.subset h1.1) h2).trans ((h1.hcSat_iff hl hℙ χ).trans (key h1.subset h3).symm)

/-- Formulas over `HC` with finitely many predicates from `Hom_{<l}` and with real parameters are
absolute for generic extensions by posets of size `< l`. The parameters `x` are among the
predicates, as the sets `{x}`. -/
theorem hcSatR_iff_ext (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {k n : ℕ} {A : Fin k → V}
    {B : Fin k → G.Ext} (h : ∀ i, IsExtn l G (A i) (B i)) (φ : (LP k).BoundedFormula Empty n)
    {x : Fin n → V} (hx : ∀ i, x i ∈ Rl V) :
    HCSatR A φ x ↔ HCSatR B φ fun i => G.chkEmb (x i) := by
  obtain ⟨χ, hχ⟩ := exists_sentence_of_params.{u} φ
  refine (hχ V A x).symm.trans (Iff.trans ?_ (hχ G.Ext B fun i => G.chkEmb (x i)))
  refine hcSat_sentence_iff_ext hl hℙ (Fin.addCases (fun i => ?_) fun j => ?_) χ
  · rw [Fin.append_left, Fin.append_left]; exact h i
  · rw [Fin.append_right, Fin.append_right]; exact .singleton hl hℙ G (hx j)

/-- The trees `T_{φ,κ}` of the proof of Theorem 3.6 (`theorem3_6_trees`), from the induction on
formulas in `hasTrees_real`. -/
theorem exists_homTree_real (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (φ : RF 1)
    (hκ : κ ∈ l) : ∃ Z T, IsHomTree κ omega Z T ∧ ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ →
      ∀ (G : Generic ℙ) (B : G.Ext), Continues l G A B →
        projM (G.chkEmb T) omega (G.chkEmb Z) = sep (Rl G.Ext) fun y => φ.Real B ![y] := by
  obtain ⟨Z, T, h1, -, h2⟩ := hasTrees_real₁ hl hA φ κ hκ
  refine ⟨Z, T, h1, fun ℙ hℙ G B hB => h2 ℙ hℙ G B (.of_continues hl ?_ hA hB)⟩
  obtain ⟨α, hα, h3⟩ := hℙ
  exact ⟨α, hl.isOrd.1 _ hκ _ hα, h3⟩

end DerivedModel
