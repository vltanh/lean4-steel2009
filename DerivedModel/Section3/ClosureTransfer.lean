module

public import DerivedModel.Section3.ClosureReal
public import DerivedModel.Section8.Lemma8_3Formulas

/-!
# Real formulas and formulas over `HC` in small generic extensions

The end of the proof of Theorem 3.6 of J. R. Steel, *The derived model theorem*.

* `exists_homTree_real`: the homogeneous trees `T_{φ,κ}` for a real formula with one free variable.
* `exists_real_of_HCSat`: sentences over `(HC, ∈, A)` are equivalent to real sentences.
* `IsExtn.iUnion`, `exists_isExtn_sct`: finitely many sets are the sections of one.
* `hcSatR_iff_ext`: formulas over `HC` with finitely many predicates and real parameters are
  absolute.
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

/-- Finitely many sets and their extensions are the sections of one set and its extension. -/
theorem exists_isExtn_sct (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {k : ℕ} {A : Fin k → V}
    {B : Fin k → G.Ext} (h : ∀ i, IsExtn l G (A i) (B i)) :
    ∃ E E', IsExtn l G E E' ∧ (∀ i : Fin k, sct E (num i) = A i) ∧
      ∀ i : Fin k, sct E' (num i) = B i := by
  have hφ : ∀ i : ℕ, UR.{u} fun W E (c : Fin 1 → W) =>
      app (c 0) ∅ = num i ∧ odd (c 0) ∈ E := fun i => by
    prove_ur
  choose φ hφ using hφ
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {E : W} {A : Fin k → W}, (∀ i, A i ⊆ Rl W) →
      (∀ x, x ∈ E ↔ ∃ i : Fin k, x ∈ sep (Rl W) fun y => (φ i).Real (A i) ![y]) →
        ∀ i : Fin k, sct E (num i) = A i := fun {W} _ _ {E A} hA h i => SetModel.ext fun y => by
    have hd : DP fun c : Fin 1 → W => jn (cstR (num i)) (c 0) ∈ E := by prove_def
    rw [sct, mem_sep hd, h]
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

/-- Formulas over `HC` with finitely many predicates from `Hom_{<l}` and with real parameters are
absolute for generic extensions by posets of size `< l`. -/
theorem hcSatR_iff_ext (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {k n : ℕ} {A : Fin k → V}
    {B : Fin k → G.Ext} (h : ∀ i, IsExtn l G (A i) (B i)) (φ : (LP k).BoundedFormula Empty n)
    {x : Fin n → V} (hx : ∀ i, x i ∈ Rl V) :
    HCSatR A φ x ↔ HCSatR B φ fun i => G.chkEmb (x i) := by
  obtain ⟨E, E', h1, h2, h3⟩ := exists_isExtn_sct hl hℙ h
  obtain ⟨ψ, hψ⟩ := exists_real_of_HCSatR.{u} φ
  have h4 := hψ ⟨V⟩ E x (HomLt.subset h1.1) hx
  have h5 := hψ ⟨G.Ext⟩ E' (fun i => G.chkEmb (x i)) h1.subset fun i => G.chkEmb.mem_Rl_iff.2 (hx i)
  rw [show (fun i : Fin k => sct E (num i)) = A from funext h2] at h4
  rw [show (fun i : Fin k => sct E' (num i)) = B from funext h3] at h5
  exact h4.trans ((h1.real_iff hl hℙ ψ hx).symm.trans h5.symm)

/-- For a sentence, `HCSatR` is `HCSat`. -/
theorem hcSatR_zero {W : Type u} [L.Structure W] [IsZF W] {k : ℕ} {A : Fin k → W}
    {φ : (LP k).BoundedFormula Empty 0} {x : Fin 0 → W} {c : Fin 0 → HC W} :
    HCSatR A φ x ↔ HCSat A φ c :=
  ⟨fun ⟨d, _, h⟩ => Subsingleton.elim d c ▸ h, fun h => ⟨c, fun i => i.elim0, h⟩⟩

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
  have h2 : (fun i : Fin 1 => sct (θ.ext A ((![] : Fin 0 → W) ∘ Fin.elim0)) (num i)) = ![A] := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine SetModel.ext fun y => ?_
    rw [sct, mem_sep]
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
