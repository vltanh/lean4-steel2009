module

public import DerivedModel.Section8.Remark8_4SEntries
public import DerivedModel.Section8.Remark8_4STail
public import SetModel.HODWoodin.WoodinModel

/-!
# Properties of almost all entries

An entry `(v, x)` after a finite sequence `s` of entries consists of a countable set `v` of ordinals
and a sequence `x` of degrees relative to `Y = entY E s v`. This file proves that almost all entries
have the properties from which the model with Woodin cardinals is constructed.

* `trf_of_cn`: a property that holds for a cone of degrees after each finite sequence of degrees
  holds at all terms of almost all sequences.
* `StR Y q d`: the ordinal `Θ_d` is a Woodin cardinal of the model of `Y` and `q ⌢ d`, and if `q` is
  not empty, then it is above the height of the set `RP Y q`.
* `GdE E s v x`: the property `StR` holds at all terms of `x`, and the subsets of `thP Y (x ↾ n)`
  that are ordinal definable from `Y` and `x` are ordinal definable from `Y` and `x ↾ n`.
* `mem_entU_of_trf`, `mem_entU_of_lg`: sets of entries that are large by a property of the second or
  of the first component.
* `gdE_mem_entU`: almost all entries have the property `GdE`.
* `real_mem_entU`: a given countable ordinal and a given real belong to the model of the first
  degree of almost all entries.
* `ran_mem_entU`: the range of a given `ω`-sequence of ordinals below `E(s)` is a subset of the
  first component of almost all entries.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 15, 19 and 27.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Theorem 5.43 and Lemma 6.16.

The Woodin cardinals are the ordinals `Θ_d` for the degrees `d` of the entry, by Theorem 5.43 of
Koellner and Woodin, where Steel and Trang have the ordinal `Θ` of the model `HOD_{σ ∪ {σ}}` (see
`Remark8_4SModel.lean`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {θ E Y s v x q d l : V}

/-! ### Sequences of degrees -/

/-- A property that holds for a cone of degrees after each finite sequence of degrees holds at all
terms of almost all sequences of degrees. -/
theorem trf_of_cn {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ q, q ∈ FinSeq (𝔻 Y) → Cn (DY Y) fun z => R q (dgr Y z)) :
    sep (funcs omega (𝔻 Y)) (fun x => ∀ n, n ∈ (omega : V) → R (rst x n) (app x n)) ∈ trf (𝔻 Y) (cnU Y) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  have h1 := isFunc_cnF hR h
  refine mem_trf.2 ⟨fun x hx => ((mem_sep).1 hx).1, cnF Y R,
    h1.isFn.isFunc fun s hs => mem_power.2 (mem_μD.1 (h1.app_mem hs)).1,
    fun s hs => app_cnU hs ▸ h1.app_mem hs, fun x hx h2 => (mem_sep).2 ⟨mem_funcs.2 hx, fun n hn => ?_⟩⟩
  exact ((mem_app_cnF hR (hx.rst_mem_FinSeq hn)).1 (h2 n hn)).2

/-- The ordinal `Θ_d` is a Woodin cardinal of the model of `Y` and `q ⌢ d`, and it is above the
height of `RP Y q` if `q` is not empty. -/
def StR (Y q d : V) : Prop :=
  relP (HD (opair Y (snoc q d))) (fun _ (c : Fin 1 → _) => IsWoodinB (c 0)) ![ThD Y d] ∧
    (q ≠ ∅ → etP Y q ∈ ThD Y d)

@[defn] protected theorem DP.stR {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) :
    DP fun c => StR (f c) (g c) (k c) := by
  unfold DerivedModel.StR
  exact .and (.relP_HD UP.isWoodinB (by prove_def) (by prove_def)) (by prove_def)

theorem cn_stR (h : AD V) (hl : IsOmega1 l) (hq : q ∈ FinSeq (𝔻 Y)) :
    Cn (DY Y) fun z => StR Y q (dgr Y z) :=
  ((h.cone_woodin q hq).and (isDegree_DY Y) ((cn_mem_ThD (h.etP_spec hl Y q).1.1.1
    ((hl.2 _).1 (h.etP_spec hl Y q).2).2 Y).mono fun _ _ h1 (_ : q ≠ ∅) => h1)).mono fun _ _ h1 => h1

/-- The function that gives the ordinal `thP Y q` for each finite sequence `q` of degrees. -/
theorem isOD_thP (Y : V) : IsOD Y (lam (FinSeq (𝔻 Y)) (thP Y)) :=
  IsOD.of_UT (f := fun A (c : Fin 1 → A) => lam (FinSeq (𝔻 (c 0))) (thP (c 0))) (by prove_up) (c := ![Y])
    fun i => by fin_cases i; exact .self Y

/-- The properties of an entry `(v, x)` after `s`. -/
def GdE (E s v x : V) : Prop :=
  IsFunc x omega (𝔻 (entY E s v)) ∧
    (∀ n, n ∈ (omega : V) → ∀ a, a ⊆ thP (entY E s v) (rst x n) → IsOD (opair (entY E s v) x) a →
      IsOD (opair (entY E s v) (rst x n)) a) ∧
        ∀ n, n ∈ (omega : V) → StR (entY E s v) (rst x n) (app x n)

@[defn] protected theorem DP.gdE {f g k m : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) (hm : DT m) :
    DP fun c => GdE (f c) (g c) (k c) (m c) := by unfold DerivedModel.GdE; prove_def

section Large

variable (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V)

include h hdc hR

/-- Almost all sequences of degrees have the properties. -/
theorem gdE_mem_trf (hl : IsOmega1 l) (E s v : V) :
    sep (funcs omega (𝔻 (entY E s v))) (GdE E s v) ∈ trf (𝔻 (entY E s v)) (cnU (entY E s v)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = entY E s v := ⟨_, rfl⟩
  have hU := isUltOn_trf h hdc hR Y
  have h1 := trf_isOD_rst h hdc hR (isOD_thP Y) fun q hq => by
    rw [app_lam hq]; exact ((hl.2 _).1 (h.thP_spec hl Y q).2.2.1).2
  have h2 := trf_of_cn (Y := Y) (R := StR Y) (by prove_def) fun q hq => cn_stR h hl hq
  have h3 : ∀ x, GdE E s v x ↔ IsFunc x omega (𝔻 Y) ∧ (∀ n, n ∈ (omega : V) → ∀ a, a ⊆ thP Y (rst x n) →
      IsOD (opair Y x) a → IsOD (opair Y (rst x n)) a) ∧ ∀ n, n ∈ (omega : V) → StR Y (rst x n) (app x n) :=
    fun x => by rw [hY]; exact Iff.rfl
  rw [← hY]
  refine hU.up _ _ (hU.inter _ _ h1 h2) (fun x hx => ?_) fun x hx => ((mem_sep).1 hx).1
  obtain ⟨h4, h5⟩ := mem_inter.1 hx
  obtain ⟨h4, h6⟩ := (mem_sep).1 h4
  have hx' := mem_funcs.1 h4
  refine (mem_sep).2 ⟨h4, (h3 x).2 ⟨hx', fun n hn a ha => h6 n hn a ?_, ((mem_sep).1 h5).2⟩⟩
  rwa [app_lam (hx'.rst_mem_FinSeq hn)]

variable (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E) (hθ : IsTheta θ) (hE : IsStemFn θ E)

omit hR in
include hS hθ hE in
theorem IsStemFn.lgHyp (hs : s ∈ FinSeq (entS θ)) : LgHyp (app E s) :=
  ⟨h, hdc, fun A hA => ⟨hS A hA, hS _ fun _ hz => (mem_sdiff.1 hz).1⟩, ⟨θ, hθ, hE.func.app_mem hs⟩, hE.ne s hs,
    hE.lms s hs⟩

omit h hdc hR in
include hθ hE in
theorem IsStemFn.subset_theta (hs : s ∈ FinSeq (entS θ)) (hv : v ∈ Pc (app E s)) : v ⊆ θ := fun a ha =>
  hθ.isOrd.trans ((mem_Pc.1 hv).1 a ha) (hE.func.app_mem hs)

include hS hθ hE

/-- A set of entries is large if for each countable set `v` the property holds for almost all
sequences of degrees. -/
theorem mem_entU_of_trf (hs : s ∈ FinSeq (entS θ)) {R : V → V → Prop} (hP : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h1 : ∀ v, v ∈ Pc (app E s) → sep (funcs omega (𝔻 (entY E s v))) (R v) ∈
      trf (𝔻 (entY E s v)) (cnU (entY E s v))) :
    sep (entS θ) (fun e => R (pfst e) (psnd e)) ∈ app (entU θ E) s := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  refine (mem_app_entU hs).2 ⟨fun e he => ((mem_sep).1 he).1,
    Lg.of_forall (hE.lgHyp h hdc hS hθ hs) fun v hv => ?_⟩
  refine (isUltOn_trf h hdc hR _).up _ _ (h1 v hv) (fun x hx => ?_) fun x hx => ((mem_sep).1 hx).1
  obtain ⟨h2, h3⟩ := (mem_sep).1 hx
  exact (mem_sep).2 ⟨h2, (mem_sep).2 ⟨opair_mem_entS (hE.subset_theta hθ hs hv) h2, by
    rwa [pfst_opair, psnd_opair]⟩⟩

omit hS in
/-- A set of entries is large if it is given by a property of almost all countable sets. -/
theorem mem_entU_of_lg (hs : s ∈ FinSeq (entS θ)) {Q : V → Prop} (hP : DP fun c : Fin 1 → V => Q (c 0))
    (h1 : Lg (app E s) Q) : sep (entS θ) (fun e => Q (pfst e)) ∈ app (entU θ E) s := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hP hf
  refine (mem_app_entU hs).2 ⟨fun e he => ((mem_sep).1 he).1, h1.mono fun v hv h2 => ?_⟩
  refine (isUltOn_trf h hdc hR _).up _ _ (isUltOn_trf h hdc hR _).top_mem (fun x hx => ?_)
    fun x hx => ((mem_sep).1 hx).1
  exact (mem_sep).2 ⟨hx, (mem_sep).2 ⟨opair_mem_entS (hE.subset_theta hθ hs hv) hx, by
    rwa [pfst_opair]⟩⟩

/-- **Almost all entries have the properties `GdE`.** -/
theorem gdE_mem_entU (hl : IsOmega1 l) (hs : s ∈ FinSeq (entS θ)) :
    sep (entS θ) (fun e => GdE E s (pfst e) (psnd e)) ∈ app (entU θ E) s :=
  mem_entU_of_trf h hdc hR hS hθ hE hs (by prove_def) fun v _ => gdE_mem_trf h hdc hR hl E s v

/-- A countable ordinal and a real belong to the model of the first degree of almost all entries. -/
theorem real_mem_entU (hs : s ∈ FinSeq (entS θ)) {β z : V} (hβ : IsOrd β) (hβω : β ≼ᶜ omega) (hz : z ∈ Rl V) :
    sep (entS θ) (fun e => β ∈ ThD (entY E s (pfst e)) (app (psnd e) ∅) ∧
      z ∈ Rd (entY E s (pfst e)) (app (psnd e) ∅)) ∈ app (entU θ E) s := by
  refine mem_entU_of_trf h hdc hR hS hθ hE hs (R := fun v x => β ∈ ThD (entY E s v) (app x ∅) ∧
    z ∈ Rd (entY E s v) (app x ∅)) (by prove_def) fun v _ => ?_
  refine (isUltOn_trf h hdc hR _).up _ _ (trf_of_cn (Y := entY E s v)
    (R := fun _ d => β ∈ ThD (entY E s v) d ∧ z ∈ Rd (entY E s v) d) (by prove_def) fun q _ => ?_) (fun x hx => ?_)
      fun x hx => ((mem_sep).1 hx).1
  · exact ((cn_mem_ThD hβ hβω _).and (isDegree_DY _) (cn_cone hz)).mono fun x hx h2 =>
      ⟨h2.1, (mem_Rd_dgr hx).2 ⟨hz, h2.2⟩⟩
  · obtain ⟨h2, h3⟩ := (mem_sep).1 hx
    exact (mem_sep).2 ⟨h2, h3 ∅ empty_mem_omega⟩

/-- The range of an `ω`-sequence of ordinals below `E(s)` is a subset of the first component of
almost all entries. -/
theorem ran_mem_entU (hs : s ∈ FinSeq (entS θ)) {a : V} (ha : IsFunc a omega (app E s)) :
    sep (entS θ) (fun e => ∀ k, k ∈ (omega : V) → app a k ∈ pfst e) ∈ app (entU θ E) s :=
  mem_entU_of_lg h hdc hR hθ hE hs (Q := fun v => ∀ k, k ∈ (omega : V) → app a k ∈ v) (by prove_def)
    (Lg.all (hE.lgHyp h hdc hS hθ hs) (P := fun k v => app a k ∈ v) fun _ hk =>
      Lg.mem (hE.lgHyp h hdc hS hθ hs) (ha.app_mem hk))

/-- An ordinal below `Θ` is below the values of `E` after almost all entries, if the finite sequence
is long. -/
theorem lt_mem_entU {β : V} (hβ : β ∈ θ) : ∃ m, m ∈ (omega : V) ∧ ∀ s, s ∈ FinSeq (entS θ) → m ⊆ dom s →
    sep (entS θ) (fun e => β ∈ app E (snoc s e)) ∈ app (entU θ E) s := by
  obtain ⟨m, hm, h1⟩ := hE.unbdd β hβ
  refine ⟨m, hm, fun s hs hms => ?_⟩
  have h2 := mem_entU_of_trf h hdc hR hS hθ hE hs (R := fun v x => β ∈ app E (snoc s (opair v x))) (by prove_def)
    fun v hv => h1 s hs hms v (hE.subset_theta hθ hs hv) (entY E s v)
  refine (isNodeUlt_entU h hdc hR hS hθ hE s hs).up _ _ h2 (fun e he => ?_) fun e he => ((mem_sep).1 he).1
  obtain ⟨h3, h4⟩ := (mem_sep).1 he
  obtain ⟨v, x, -, -, rfl⟩ := mem_prod.1 h3
  rw [pfst_opair, psnd_opair] at h4
  exact (mem_sep).2 ⟨h3, h4⟩

end Large

end DerivedModel
