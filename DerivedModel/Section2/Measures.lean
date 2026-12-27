module

public import DerivedModel.Section2.MeasureLemmas
public import DerivedModel.Section2.Ultrapowers
public import SetModel.SetTheory.ReflectingExtension

/-!
# Measures and towers

Facts about measures on `Z^{<ω}`, the embeddings between their ultrapowers and towers of measures
that are stated in the text of Section 2 of J. R. Steel, *The derived model theorem*.

* `MUlt.mk_eq_iff`, `MUlt.mk_mem_iff`: equality and membership of the classes `[f]_μ`.
* `MUlt.los`: Łoś's theorem for `Ult(V, μ)`.
* `constFnc I x`: the constant functions, which give the elements `[c_x]_μ` of the ultrapower.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Łoś's theorem -/

section Los

variable {V : Type u} [L.Structure V] {I μ : V}

section ZF

variable [IsZF V]

theorem EqU.equivalence (h : IsUltOn I μ) : Equivalence fun f g : Fnc I => EqU I μ f.1 g.1 where
  refl _ := ae_of_forall h fun _ _ => rfl
  symm h1 := ae_mono h h1 fun _ _ h2 => h2.symm
  trans h1 h2 := ae_mono h (ae_and h h1 h2) fun _ _ h3 => h3.1.trans h3.2

/-- `[f]_μ = [g]_μ` if and only if `f(i) = g(i)` for almost all `i`. -/
theorem MUlt.mk_eq_iff (h : IsUltOn I μ) {f g : Fnc I} :
    MUlt.mk μ f = MUlt.mk μ g ↔ EqU I μ f.1 g.1 :=
  Quot.eq.trans (EqU.equivalence h).eqvGen_iff

theorem MUlt.mk_surjective : Function.Surjective (MUlt.mk (I := I) μ) := Quot.mk_surjective

/-- `[f]_μ ∈ [g]_μ` if and only if `f(i) ∈ g(i)` for almost all `i`. -/
theorem MUlt.mk_mem_iff (h : IsUltOn I μ) {f g : Fnc I} :
    MUlt.mk μ f ∈ MUlt.mk μ g ↔ MemU I μ f.1 g.1 := by
  refine ⟨fun ⟨f', g', h1, h2, h3⟩ => ?_, fun h1 => ⟨f, g, rfl, rfl, h1⟩⟩
  refine ae_mono h (ae_and h (ae_and h ((mk_eq_iff h).1 h1) ((mk_eq_iff h).1 h2)) h3)
    fun i _ h4 => ?_
  rw [h4.1.1, h4.1.2]; exact h4.2

end ZF

/-- **Łoś's theorem** for the ultrapower `Ult(V, μ)`. -/
theorem MUlt.los [IsZFC V] (h : IsUltOn I μ) {n : ℕ} (φ : L.BoundedFormula Empty n)
    (f : Fin n → Fnc I) : φ.Realize Empty.elim (fun i => MUlt.mk μ (f i)) ↔
      sep I (fun x => φ.Realize Empty.elim fun i => app (f i).1 x) ∈ μ := by
  have hD : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (f : Fin n → Fnc I),
      DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => app (f i).1 (c 0) := fun φ f =>
    (DP.of_formula φ).subst (t := fun i d => app (f i).1 (d 0)) fun i => by prove_def
  have hterm : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), ∃ i, t = Term.var (Sum.inr i) := by
    intro n t
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨i, rfl⟩
    | func f _ => exact f.elim
  induction φ with
  | falsum =>
    refine ⟨fun h1 => h1.elim, fun h1 => ?_⟩
    obtain ⟨i, -, h2⟩ := ae_exists h h1 (hD .falsum f)
    exact h2.elim
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := hterm t₁
    obtain ⟨j, rfl⟩ := hterm t₂
    exact mk_eq_iff h
  | rel r ts =>
    cases r
    obtain ⟨i, hi⟩ := hterm (ts 0)
    obtain ⟨j, hj⟩ := hterm (ts 1)
    have h1 : ∀ {W : Type u} [L.Structure W] (w : Fin _ → W),
        (BoundedFormula.rel Rel.mem ts : L.BoundedFormula Empty _).Realize Empty.elim w ↔
          w i ∈ w j := by
      intro W _ w
      change Structure.RelMap (L := L) (M := W) Rel.mem _ ↔
        Structure.RelMap (L := L) (M := W) Rel.mem _
      refine iff_of_eq (congrArg _ (funext fun k => ?_))
      fin_cases k
      · change (ts 0).realize _ = _; rw [hi]; rfl
      · change (ts 1).realize _ = _; rw [hj]; rfl
    rw [h1]
    simp only [h1]
    exact mk_mem_iff h
  | imp φ ψ ih₁ ih₂ =>
    refine (BoundedFormula.realize_imp.trans (imp_congr (ih₁ f) (ih₂ f))).trans ?_
    constructor
    · intro h1
      by_cases h2 : sep I (fun x => φ.Realize Empty.elim fun i => app (f i).1 x) ∈ μ
      · exact ae_mono h (h1 h2) (fun i _ h3 _ => h3) (hD ψ f) (hD (φ.imp ψ) f)
      · exact ae_mono h ((ae_not_iff h (hD φ f)).2 h2) (fun i _ h3 h4 => (h3 h4).elim) (hD φ f).not
          (hD (φ.imp ψ) f)
    · intro h1 h2
      exact ae_mono h (ae_and h h1 h2 (hD (φ.imp ψ) f) (hD φ f)) (fun i _ h3 => h3.1 h3.2)
        ((hD (φ.imp ψ) f).and (hD φ f)) (hD ψ f)
  | @all k φ ih =>
    have hsnoc : ∀ g : Fnc I, (Fin.snoc (fun i => MUlt.mk μ (f i)) (MUlt.mk μ g) :
        Fin (k + 1) → MUlt I μ) = fun i => MUlt.mk μ ((Fin.snoc f g : Fin (k + 1) → Fnc I) i) :=
      fun g => by ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hsnoc' : ∀ (g : Fnc I) (x : V),
        (fun i => app ((Fin.snoc f g : Fin (k + 1) → Fnc I) i).1 x) =
          Fin.snoc (fun i => app (f i).1 x) (app g.1 x) := fun g x => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hD' : ∀ g : Fnc I, DP fun c : Fin 1 → V => φ.Realize Empty.elim
        (Fin.snoc (fun i => app (f i).1 (c 0)) (app g.1 (c 0)) : Fin (k + 1) → V) := fun g => by
      simpa only [hsnoc'] using hD φ (Fin.snoc f g)
    rw [BoundedFormula.realize_all, mk_surjective.forall]
    simp only [hsnoc, ih, hsnoc']
    constructor
    · intro h1
      by_contra hcon
      have h2 := (ae_not_iff h (hD φ.all f)).2 hcon
      have hd : DP fun d : Fin 2 → V => ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (f i).1 (d 0)) (d 1) : Fin (k + 1) → V) := by
        refine DP.not (((DP.of_formula φ).subst (t := Fin.snoc (α := fun _ => (Fin 2 → V) → V)
          (fun i d => app (f i).1 (d 0)) fun d => d 1) ?_).congr fun d => iff_of_eq (congrArg _ ?_))
        · refine Fin.lastCases ?_ fun i => ?_
          · simpa using DT.var (V := V) (1 : Fin 2)
          · simpa using (by prove_def : DT fun c : Fin 2 → V => app (f i).1 (c 0))
        · ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x y => (∃ z, ¬ φ.Realize Empty.elim
        (Fin.snoc (fun i => app (f i).1 x) z : Fin (k + 1) → V)) → ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (f i).1 x) y : Fin (k + 1) → V)) I (fun x _ => by
          by_cases h3 : ∃ z, ¬ φ.Realize Empty.elim
            (Fin.snoc (fun i => app (f i).1 x) z : Fin (k + 1) → V)
          · exact ⟨h3.choose, fun _ => h3.choose_spec⟩
          · exact ⟨x, fun h4 => (h3 h4).elim⟩)
        (DP.imp (DP.ex (hd.subst (t := ![fun c => c 0, fun c => c 2]) fun i => by
          fin_cases i
          · exact DT.var (V := V) (0 : Fin 3)
          · exact DT.var (V := V) (2 : Fin 3))) hd)
      obtain ⟨x, hx, h3, h4⟩ := ae_exists h
        (ae_and h h2 (h1 ⟨g, hg⟩) (hD φ.all f).not (hD' ⟨g, hg⟩))
        ((hD φ.all f).not.and (hD' ⟨g, hg⟩))
      rw [BoundedFormula.realize_all] at h3
      push Not at h3
      exact hg' x hx h3 h4
    · intro h1 g
      exact ae_mono h h1 (fun x _ h2 => BoundedFormula.realize_all.1 h2 _) (hD φ.all f) (hD' g)

end Los

variable {V : Type u} [L.Structure V] [IsZFC V] {Z μ ν ρ α β γ : V}

/-- The constant function on `I` with the value `x`. -/
noncomputable def constFnc (I x : V) : Fnc I := ⟨lam I fun _ => x, isFn_lam I⟩

/-- A measure `μ ∈ meas(Z)` has exactly one dimension: `μ(Z^n) = 1` for exactly one `n < ω`.
(`text:dimension`) -/
theorem existsUnique_isDim (h : μ ∈ meas₁ Z) : ∃! n, IsDim Z μ n := by
  have h1 := mem_meas₁.1 h
  obtain ⟨n, hn⟩ := h1.exists_isDim
  exact ⟨n, hn, fun m hm => hm.unique h1.ult hn⟩

/-- The map `π_{ν,μ}` is well defined on the ordinals: `[f]_ν = [g]_ν` implies `[f*]_μ = [g*]_μ`.
(`text:pi-unique`) -/
theorem PiMap.unique (hμ : μ ∈ meas₁ Z) (hν : ν ∈ meas₁ Z) (hp : Projects Z μ ν)
    (h : PiMap Z ν μ α β) (h' : PiMap Z ν μ α γ) : β = γ :=
  (h.eq_iff (mem_meas₁.1 hμ) (mem_meas₁.1 hν) hp h').2 rfl

/-- The maps `π_{ν,μ}` commute with one another. (`text:pi-commute`) -/
theorem PiMap.comp (hμ : μ ∈ meas₁ Z) (hν : ν ∈ meas₁ Z) (hρ : ρ ∈ meas₁ Z) (h1 : Projects Z μ ν)
    (h2 : Projects Z ν ρ) (h : PiMap Z ρ ν α β) (h' : PiMap Z ν μ β γ) : PiMap Z ρ μ α γ :=
  h.trans (mem_meas₁.1 hμ) (mem_meas₁.1 hν) (mem_meas₁.1 hρ) h1 h2 h'

/-- If `μ` projects to `ν`, then `π([f]_ν) = [f*]_μ`, `f*(u) = f(u ↾ m)`, defines an elementary
embedding of `Ult(V, ν)` in `Ult(V, μ)`. By Łoś's theorem, `φ([f]_ν)` holds if and only if `φ(f(u))`
holds `ν`-almost everywhere, that is `φ(f(u ↾ m))` holds `μ`-almost everywhere.
(`text:pi-embedding`) -/
theorem exists_piEmb (hμ : μ ∈ meas₁ Z) (hν : ν ∈ meas₁ Z) (hp : Projects Z μ ν) {m : V}
    (hm : IsDim Z ν m) : ∃ F : MUlt (FinSeq Z) ν ↪ₑ[L] MUlt (FinSeq Z) μ,
      ∀ f g : Fnc (FinSeq Z), g.1 = pull Z m f.1 → F (.mk ν f) = .mk μ g := by
  have hU := (mem_meas₁.1 hμ).ult
  have hW := (mem_meas₁.1 hν).ult
  let P : Fnc (FinSeq Z) → Fnc (FinSeq Z) := fun f => ⟨pull Z m f.1, isFn_lam _⟩
  have hP : ∀ (f : Fnc (FinSeq Z)) {u}, u ∈ FinSeq Z → app (P f).1 u = app f.1 (rst u m) :=
    fun f u hu => app_lam hu
  let F : MUlt (FinSeq Z) ν → MUlt (FinSeq Z) μ := Quot.lift (fun f => .mk μ (P f)) fun f g h => by
    refine (MUlt.mk_eq_iff hU).2 (ae_mono hU ((hp.ae_iff hU hW hm).1 h) fun u hu h1 => ?_)
    rw [hP f hu, hP g hu]; exact h1
  have hF : ∀ f, F (.mk ν f) = .mk μ (P f) := fun _ => rfl
  refine ⟨elemOf F fun n φ x => ?_, fun f g h => ?_⟩
  · choose f hf using fun i => MUlt.mk_surjective (x i)
    obtain rfl : (fun i => .mk ν (f i)) = x := funext hf
    have hD : ∀ (g : Fin n → Fnc (FinSeq Z)) {t : (Fin 1 → V) → V}, DT t →
        DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => app (g i).1 (t c) := fun g t ht =>
      (DP.of_formula φ).subst (t := fun i d => app (g i).1 (t d)) fun i => by prove_def
    simp only [hF]
    rw [MUlt.los hU, MUlt.los hW, hp.ae_iff hU hW hm (hD f (.var 0))]
    exact ae_congr (fun u hu => by simp only [hP _ hu]) (hD (fun i => P (f i)) (.var 0))
      (hD f (by prove_def))
  · change F (.mk ν f) = _
    rw [hF]; exact congrArg _ (Subtype.ext h.symm)

/-- In a tower the measure `μ_0` is principal, and `Ult(V, μ_0) = V`: the constant functions
represent all elements. (`text:ult-zero`) -/
theorem exists_equiv_ult_zero (h : μ ∈ meas₁ Z) (h0 : IsDim Z μ ∅) :
    ∃ F : V ≃[L] MUlt (FinSeq Z) μ, ∀ (x : V) (f : Fnc (FinSeq Z)),
      f.1 = lam (FinSeq Z) (fun _ => x) → F x = .mk μ f := by
  have hU := (mem_meas₁.1 h).ult
  have hE := empty_mem_FinSeq Z
  have hae : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) →
      (sep (FinSeq Z) P ∈ μ ↔ P ∅) := fun {P} hP => by
    rw [(isDim_zero_iff hU).1 h0, mem_prin, mem_sep hP, and_iff_right hE]
    exact and_iff_right fun _ hz => ((mem_sep hP).1 hz).1
  have hc : ∀ x, app (constFnc (FinSeq Z) x).1 ∅ = x := fun x => app_lam hE
  let e : V ≃ MUlt (FinSeq Z) μ := Equiv.ofBijective (fun x => .mk μ (constFnc (FinSeq Z) x))
    ⟨fun x y hxy => by
      have h1 := (hae (by prove_def)).1 ((MUlt.mk_eq_iff hU).1 hxy)
      rwa [hc, hc] at h1, fun y => by
      obtain ⟨f, rfl⟩ := MUlt.mk_surjective y
      exact ⟨app f.1 ∅, (MUlt.mk_eq_iff hU).2 ((hae (by prove_def)).2 (hc _))⟩⟩
  refine ⟨equivOfMem e fun x y => ?_, fun x f hf => ?_⟩
  · refine (MUlt.mk_mem_iff hU).trans ((hae (by prove_def)).trans ?_)
    rw [hc, hc]
  · change MUlt.mk μ (constFnc (FinSeq Z) x) = _
    exact congrArg _ (Subtype.ext hf.symm)

/-- **A tower of measures is countably complete if and only if its ultrapower is well-founded**
(`text:complete-iff-wf`). A descending sequence of pairs `(n_i, f_i)` gives sets `A_i` with
`μ_{l_i}(A_i) = 1` on which `f_{i+1}(u ↾ n_{i+1}) ∈ f_i(u ↾ n_i)`; the measure `μ_n` contains the
intersection of the `A_i` with `l_i = n`, and a sequence `x` all of whose restrictions are in these
intersections gives the descending sequence `⟨f_i(x ↾ n_i)⟩`. If the tower is not countably
complete, the descending functions are given by `IsMeasTower.exists_desc_fn`. -/
theorem ctblComplete_iff_towerWF (h : IsMeasTower Z omega μ) : CtblComplete μ ↔ TowerWF Z μ := by
  constructor
  · rintro hc ⟨k, f, hk, -, -, h1⟩
    obtain ⟨l, -, hl⟩ := exists_fn (R := fun i l => l ∈ (omega : V) ∧ app k (succ i) ⊆ l ∧
      app k i ⊆ l ∧ MemU (FinSeq Z) (app μ l) (pull Z (app k (succ i)) (app f (succ i)))
        (pull Z (app k i) (app f i))) omega (fun i hi => h1 i hi)
      (by unfold MemU pull; prove_def)
    have hP : ∀ i {u}, u ∈ FinSeq Z → app (pull Z (app k i) (app f i)) u =
      app (app f i) (rst u (app k i)) := fun i u hu => app_lam hu
    have hB : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => sep (FinSeq Z) fun u =>
        ∀ i, i ∈ (omega : V) → app l i = n → app (app f (succ i)) (rst u (app k (succ i))) ∈
          app (app f i) (rst u (app k i))) n = sep (FinSeq Z) fun u =>
        ∀ i, i ∈ (omega : V) → app l i = n → app (app f (succ i)) (rst u (app k (succ i))) ∈
          app (app f i) (rst u (app k i)) := fun hn => app_lam hn
    obtain ⟨x, hx, h2⟩ := h.ctblComplete_iff.1 hc _ fun n hn => by
      rw [hB hn]
      refine (h.isMeasOn₁ hn).ae_ball (LeC.refl _) (P := fun i u => app l i = n →
        app (app f (succ i)) (rst u (app k (succ i))) ∈ app (app f i) (rst u (app k i)))
        fun i hi => ?_
      by_cases h3 : app l i = n
      · subst h3
        refine ae_mono (h.isUltOn hn) (hl i hi).2.2.2 (fun u hu h4 _ => ?_)
          (by unfold pull; prove_def)
        rwa [hP _ hu, hP _ hu] at h4
      · exact ae_of_forall (h.isUltOn hn) fun u _ h4 => (h3 h4).elim
    refine not_descending_from (F := fun i => app (app f i) (rst x (app k i))) (by prove_def)
      empty_mem_omega fun i hi _ => ?_
    obtain ⟨h3, h4, h5, -⟩ := hl i hi
    have h6 := h2 _ h3
    rw [hB h3] at h6
    have h7 := ((mem_sep).1 h6).2 i hi rfl
    rwa [rst_rst h4, rst_rst h5] at h7
  · intro hw
    by_contra hc
    obtain ⟨θ, hθ, h2⟩ := exists_hartogs Z
    obtain ⟨f, hf, h1⟩ := h.exists_desc_fn hc hθ.1 fun h3 => mem_irrefl θ ((h2 θ).2 ⟨hθ.1, h3⟩)
    have hk : ∀ {i}, i ∈ (omega : V) → app (lam omega fun i => i) i = i := fun hi => app_lam hi
    have hg : ∀ {i}, i ∈ (omega : V) → app (lam omega fun _ => f) i = f := fun hi => app_lam hi
    refine hw ⟨lam omega fun i => i, lam omega fun _ => f, isFunc_lam fun _ hi => hi, isFn_lam _,
      fun i hi => by rw [hg hi]; exact hf.isFn, fun i hi => ?_⟩
    have hs := succ_mem_omega hi
    rw [hk hi, hk hs, hg hi, hg hs]
    refine ⟨succ i, hs, Subset.refl _, subset_succ_self i, ?_⟩
    refine ae_mono (h.isUltOn hs) (ae_and (h.isUltOn hs) (h1 i hi) (h.isDim hs).2)
      (fun u hu h3 => ?_) (by prove_def) (by unfold pull; prove_def)
    rw [show app (pull Z (succ i) f) u = app f (rst u (succ i)) from app_lam hu,
      show app (pull Z i f) u = app f (rst u i) from app_lam hu,
      rst_mem_pw_self (mem_pw.2 ⟨hu, h3.2⟩)]
    exact h3.1

end DerivedModel
