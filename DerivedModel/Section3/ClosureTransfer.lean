module

public import DerivedModel.Section3.ClosureExt
public import DerivedModel.Section8.Lemma8_3Formulas

/-!
# Real formulas and formulas over `HC` in small generic extensions

The end of the proof of Theorem 3.6 of J. R. Steel, *The derived model theorem*.

* `isExtn_real₁`: the set of reals that a real formula defines from `A` extends to the set that the
  formula defines from the extension of `A`.
* `IsExtn.real_iff`: real formulas are elementary for `(V, A)` and `(V[G], A^{V[G]})`.
* `IsExtn.iUnion`, `exists_isExtn_sct`: finitely many sets are the sections of one.
* `hcSatR_iff_ext`: formulas over `HC` with finitely many predicates and real parameters are absolute.
* `exists_homTree_real`: the homogeneous trees `T_{φ,κ}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l κ A : V} {ℙ : ForcingNotion V} {G : Generic ℙ}
  {B : G.Ext}

theorem DP.real₁ {W : Type u} [L.Structure W] [IsZF W] (φ : RF 1) (A : W) :
    DP fun c : Fin 1 → W => φ.Real A ![c 0] :=
  DP.real φ (t := fun i c => (![c 0] : Fin 1 → W) i) (.const A) fun i => by
    have h : i = 0 := Subsingleton.elim _ _
    subst h; exact .var 0

theorem mem_real₁ {W : Type u} [L.Structure W] [IsZF W] {φ : RF 1} {A y : W} :
    y ∈ sep (Rl W) (fun y => φ.Real A ![y]) ↔ y ∈ Rl W ∧ φ.Real A ![y] := mem_sep (DP.real₁ φ A)

/-- The set of reals defined by a real formula from `A` extends to the set defined from the extension
of `A`. -/
theorem isExtn_real₁ (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (h : IsExtn l G A B) (φ : RF 1) :
    IsExtn l G (sep (Rl V) fun y => φ.Real A ![y]) (sep (Rl G.Ext) fun y => φ.Real B ![y]) := by
  have hid : ∀ {W : Type u} [L.Structure W] [IsZF W], (lam omega fun k => k : W) ∈ Rl W :=
    fun {W} _ _ => mem_Rl.2 ((isFn_lam _ (.var 0)).isFunc fun n hn => by rwa [app_lam hn (.var 0)])
  have ha : ∀ {W : Type u} [L.Structure W] [IsZF W],
      (jn (cstR ∅) (lam omega fun k => k) : W) ∈ Rl W := jn_mem (cstR_mem empty_mem_omega) hid
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
      (sep (Rl W) fun y => cps y (jn (cstR ∅) (lam omega fun k => k)) ∈ rfS φ A) =
        sep (Rl W) fun y => φ.Real A ![y] := fun {W} _ _ {A} => SetModel.ext fun y => by
    rw [mem_real₁, mem_sep]
    refine and_congr_right fun hy => ?_
    have h1 : cps y (jn (cstR ∅) (lam omega fun k => k)) ∈ Rl W :=
      mem_Rl.2 (isFunc_cps (mem_Rl.1 hy) (mem_Rl.1 ha))
    have h2 : vals 1 (cps y (jn (cstR ∅) (lam omega fun k => k))) = ![y] := by
      funext i
      have h : i = Fin.last 0 := Subsingleton.elim _ _
      subst h
      rw [vals_last]
      refine (mem_Rl.1 (odd_mem h1)).ext (mem_Rl.1 hy) fun k hk => ?_
      have h3 := app_odd (w := jn (cstR ∅) (lam omega fun k => k : W)) hk
      rw [odd_jn (cstR_mem empty_mem_omega) hid, app_lam hk (.var 0)] at h3
      rw [app_odd hk, app_cps (succ_mem_omega (dbl_mem hk)), ← h3]
      rfl
    rw [mem_rfS, h2]
    exact and_iff_right h1
  have h1 := (isExtn_real hl hℙ h φ).cps hl hℙ (mem_Rl.1 (ha (W := V)))
  rwa [G.chkEmb.map_jn (cstR_mem empty_mem_omega) hid, G.chkEmb.map_cstR, G.chkEmb.map_empty,
    chkEmb_idω, key, key] at h1

/-- Real formulas are elementary for `(V, A)` and `(V[G], A^{V[G]})`. -/
theorem IsExtn.real_iff (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (h : IsExtn l G A B) {n : ℕ}
    (φ : RF n) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) :
    φ.Real B (fun i => G.chkEmb (c i)) ↔ φ.Real A c := by
  obtain ⟨z, hz, rfl⟩ := exists_vals c hc
  have h1 := (isExtn_real hl hℙ h φ).mem_iff hz
  rw [mem_rfS, mem_rfS, and_iff_right hz, and_iff_right (G.chkEmb.mem_Rl_iff.2 hz)] at h1
  rwa [show vals n (G.chkEmb z) = fun i => G.chkEmb (vals n z i) from
    funext fun i => (map_vals G.chkEmb z i).symm] at h1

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
      have h5 : (∃ i : Fin m, x ∈ f i.succ) → x ∈ Rl V := fun ⟨i, hi⟩ => HomLt.subset (h i.succ).1 x hi
      tauto
    · rw [mem_sdiff, mem_inter, mem_sdiff, mem_sdiff, h3, Fin.exists_fin_succ]
      have h4 : x ∈ g 0 → x ∈ Rl G.Ext := (h 0).subset x
      have h5 : (∃ i : Fin m, x ∈ g i.succ) → x ∈ Rl G.Ext := fun ⟨i, hi⟩ => (h i.succ).subset x hi
      tauto

/-- Finitely many sets and their extensions are the sections of one set and its extension. -/
theorem exists_isExtn_sct (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {k : ℕ} {A : Fin k → V}
    {B : Fin k → G.Ext} (h : ∀ i, IsExtn l G (A i) (B i)) :
    ∃ E E', IsExtn l G E E' ∧ (∀ i : Fin k, sct E (num i) = A i) ∧ ∀ i : Fin k, sct E' (num i) = B i := by
  have hφ : ∀ i : ℕ, UR.{u} fun W E (c : Fin 1 → W) => app (c 0) ∅ = num i ∧ odd (c 0) ∈ E := fun i => by
    prove_ur
  choose φ hφ using hφ
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {E : W} {A : Fin k → W}, (∀ i, A i ⊆ Rl W) →
      (∀ x, x ∈ E ↔ ∃ i : Fin k, x ∈ sep (Rl W) fun y => (φ i).Real (A i) ![y]) →
        ∀ i : Fin k, sct E (num i) = A i := fun {W} _ _ {E A} hA h i => SetModel.ext fun y => by
    have hd : DP fun c : Fin 1 → W => jn (cstR (num i)) (c 0) ∈ E := by prove_def
    rw [sct, mem_sep hd, h]
    have h1 : ∀ (j : Fin k), y ∈ Rl W → (jn (cstR (num i)) y ∈ (sep (Rl W) fun y => (φ j).Real (A j) ![y]) ↔
        j = i ∧ y ∈ A j) := fun j hy => by
      have h2 := jn_mem (cstR_mem (num_mem_omega (V := W) i)) hy
      rw [mem_real₁, and_iff_right h2]
      refine (hφ j ⟨W⟩ (A j) ![jn (cstR (num i)) y] fun m => by
        have h : m = 0 := Subsingleton.elim _ _
        subst h; exact h2).symm.trans ?_
      change app (jn (cstR (num i)) y) ∅ = num j ∧ odd (jn (cstR (num i)) y) ∈ A j ↔ _
      have h3 := app_evn (w := jn (cstR (num i)) y) (empty_mem_omega (V := W))
      rw [dbl_empty, evn_jn (cstR_mem (num_mem_omega (V := W) i)) hy, app_cstR empty_mem_omega] at h3
      rw [← h3, odd_jn (cstR_mem (num_mem_omega (V := W) i)) hy, num_eq_iff, Fin.ext_iff]
      exact and_congr_left fun _ => eq_comm
    constructor
    · rintro ⟨hy, j, hj⟩
      obtain ⟨rfl, h4⟩ := (h1 j hy).1 hj
      exact h4
    · exact fun hy => ⟨hA i y hy, i, (h1 i (hA i y hy)).2 ⟨rfl, hy⟩⟩
  obtain ⟨E, E', h1, h2, h3⟩ := IsExtn.iUnion hl hℙ G fun i : Fin k => isExtn_real₁ hl hℙ (h i) (φ i)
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

/-- The trees `T_{φ,κ}` of the proof of Theorem 3.6.

Departure from the paper: the paper attaches a homogeneous tree to every formula in the induction, and
starts with the `Σ¹₁` formulas, for which it takes the given trees for `A`. These trees only settle the
formula `y ∈ A`. Here the induction runs over the real formulas from the atomic ones (`isExtn_real`):
the set that `φ` defines from `A` belongs to `Hom_{<l}` and extends to the set that `φ` defines from
`A^{V[G]}`. The homogeneous tree is chosen at the end, which Lemma 3.5 allows. -/
theorem exists_homTree_real [Countable V] (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (φ : RF 1)
    (hκ : κ ∈ l) : ∃ Z T, IsHomTree κ omega Z T ∧ ∀ ℙ : ForcingNotion V, SizeLt ℙ.P κ →
      ∀ (G : Generic ℙ) (B : G.Ext), Continues l G A B →
        projM (G.chkEmb T) omega (G.chkEmb Z) = sep (Rl G.Ext) fun y => φ.Real B ![y] := by
  have h1 : (sep (Rl V) fun y => φ.Real A ![y]) ∈ HomLt l omega := by
    obtain ⟨ℙ, G, -, h, -⟩ := exists_trivial_generic (V := V)
    have h2 : SizeLt ℙ.P l := ⟨omega, hl.omega_mem, by
      rw [h]
      exact leC_of_subset fun z hz => by
        obtain rfl : z = ∅ := by simpa using hz
        exact empty_mem_omega⟩
    obtain ⟨B, hB⟩ := exists_isExtn hl h2 G hA
    exact (isExtn_real₁ hl h2 hB φ).1
  obtain ⟨κ', Z, T, μ, h2, h3, h4, h5, h6⟩ := HomLt.exists_tree hl h1 hκ
  refine ⟨Z, T, ⟨μ, h5.mono (h4.1.1 _ h3)⟩, fun ℙ hℙ G B hB => ?_⟩
  obtain ⟨α, hα, h7⟩ := hℙ
  have h8 : SizeLt ℙ.P l := ⟨α, hl.isOrd.1 _ hκ _ hα, h7⟩
  exact ((isExtn_real₁ hl h8 (.of_continues hl h8 hA hB) φ).eq_projM hl h2
    ⟨α, h4.1.1 _ h3 _ hα, h7⟩ (h5.isAbsCompl h4) h6).symm

end DerivedModel
