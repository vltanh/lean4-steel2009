module

public import DerivedModel.Section4.Strong
public import DerivedModel.Section4.StrongLift
public import DerivedModel.Section6.Continuation
public import DerivedModel.Section9.Defs

/-!
# The ultrapower by the extender of a strong embedding

Let `J : V → W` witness that `κ` is `l`-strong, where `W` is any model with an end embedding in `V`
(`StrongAt κ l i J`). The extender of `J` with the measures on `V_κ` is a set `E` of `V`. Its
ultrapower is a transitive class `M` of `V` that is definable from `E`, and the ultrapower embedding
`V → M` witnesses that `κ` is `l`-strong in the sense of definable classes
(`StrongAt.exists_witnessesStrong`).

* `UlRel B E q p`: the relation "`[q] ∈ [p]`" between pairs `(g, b)`, `(f, a)` of a function on `B`
  and an index.
* `UlCol B C E ξ c`: the function `c` is the collapse of this relation on the pairs of functions
  with values in `V_ξ` and indices in `C`.
* `ulVal J i p`: the value `J(f)(a)` of the pair `p = (f, a)`, the image of `[p]` under the factor
  map from the ultrapower to `W`.
* `IsLtStrong.ext`: a `<l`-strong cardinal `κ` remains one in the extensions by forcing notions in
  `V_κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V]

/-- The relation `[q] ∈ [p]` in the ultrapower by the extender `E`, for pairs `q = (g, b)` and
`p = (f, a)` of a function on `B` and an index: the pair `(b, a)` belongs to the image under `E` of
the set of the pairs `(u, v)` with `g(u) ∈ f(v)`. -/
def UlRel (B E q p : V) : Prop := opair (psnd q) (psnd p) ∈
  app E (sep (prod B B) fun w => app (pfst q) (pfst w) ∈ app (pfst p) (psnd w))

/-- The pairs of a function from `B` to `V_ξ` and an index in `C`. -/
noncomputable def ulDom (B C ξ : V) : V := prod (funcs B (Vs ξ)) C

/-- The function `c` is the collapse of the relation `UlRel B E` on `ulDom B C ξ`. -/
def UlCol (B C E ξ c : V) : Prop := IsOrd ξ ∧ ∀ p, p ∈ ulDom B C ξ → ∀ z, z ∈ app c p ↔
  ∃ q, q ∈ ulDom B C ξ ∧ UlRel B E q p ∧ z = app c q

/-- The transitive collapse of the ultrapower. -/
def UlM (B C E x : V) : Prop := ∃ ξ c p, UlCol B C E ξ c ∧ p ∈ ulDom B C ξ ∧ x = app c p

/-- The point `y` is the image of `x` under the ultrapower embedding. -/
def UlJ (B C E x y : V) : Prop := ∃ ξ c, UlCol B C E ξ c ∧
  opair (lam B fun _ => x) ∅ ∈ ulDom B C ξ ∧ y = app c (opair (lam B fun _ => x) ∅)

variable {n : ℕ}

@[defn] protected theorem DP.ulRel {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => UlRel (f c) (g c) (h c) (k c) := by unfold UlRel; prove_def

@[defn] protected theorem DT.ulDom {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => ulDom (f c) (g c) (h c) := by unfold ulDom; prove_def

@[defn] protected theorem DP.ulCol {f g h k m : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) (hm : DT m) : DP fun c => UlCol (f c) (g c) (h c) (k c) (m c) := by
  unfold UlCol; prove_def

@[defn] protected theorem DP.ulM {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => UlM (f c) (g c) (h c) (k c) := by unfold UlM; prove_def

@[defn] protected theorem DP.ulJ {f g h k m : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) (hm : DT m) : DP fun c => UlJ (f c) (g c) (h c) (k c) (m c) := by
  unfold UlJ; prove_def

theorem mem_ulDom {B C ξ p : V} : p ∈ ulDom B C ξ ↔
    ∃ f a, IsFunc f B (Vs ξ) ∧ a ∈ C ∧ p = opair f a := by
  rw [ulDom, mem_prod]; simp only [mem_funcs]

theorem opair_mem_ulDom {B C ξ f a : V} : opair f a ∈ ulDom B C ξ ↔ IsFunc f B (Vs ξ) ∧ a ∈ C := by
  rw [ulDom, opair_mem_prod, mem_funcs]

/-- A function on a set has its values in some `V_ξ`. -/
theorem exists_isFunc_Vs {B f : V} (hf : IsFn f B) : ∃ ξ, IsOrd ξ ∧ IsFunc f B (Vs ξ) := by
  obtain ⟨ξ, hξ, h1⟩ := exists_Vs_bound ![repl B fun u => app f u]
  refine ⟨ξ, hξ, hf.isFunc fun u hu => isTrans_Vs hξ _ (h1 0) _ ?_⟩
  exact (mem_repl).2 ⟨u, hu, rfl⟩

end Defs

namespace StrongAt

variable [IsZFC V] {κ l E ξ ζ c c' p p' q : V} {W : Type u} [L.Structure W] [IsZFC W] {i : EndEmb W V}
  {J : V ↪ₑ[L] W}

/-- The point `J(f)(a)` of the target model, for a pair `p = (f, a)`. -/
noncomputable def ulVal (i : EndEmb W V) (J : V ↪ₑ[L] W) (p : V) : V := app (i (J (pfst p))) (psnd p)

omit [IsZFC W] in
@[simp] theorem ulVal_opair (f a : V) : ulVal i J (opair f a) = app (i (J f)) a := by
  rw [ulVal, pfst_opair, psnd_opair]

/-! ### Points of the target model that are values of functions of `V` -/

/-- The point `w` of the target model is `J(f)(a)` for a function `f` on `V_κ` and some `a ∈
J(V_κ)`. -/
def IsUlVal (κ : V) (J : V ↪ₑ[L] W) (w : W) : Prop := ∃ f a, IsFn f (Vs κ) ∧ a ∈ J (Vs κ) ∧ w = app (J f) a

/-- Finitely many values of functions have a common index. -/
theorem exists_common_index (h : StrongAt κ l i J) : ∀ {n : ℕ} (x : Fin n → W), (∀ k, IsUlVal κ J (x k)) →
    ∃ a, a ∈ J (Vs κ) ∧ ∃ f : Fin n → V, ∀ k, x k = app (J (f k)) a
  | 0, _, _ => by
    have h1 : ∅ ∈ Vs κ := ord_mem_Vs h.isInacc.isLim (empty_mem_lim h.isInacc.isLim)
    have h2 := (emb_mem_iff J).2 h1
    exact ⟨_, h2, Fin.elim0, fun k => k.elim0⟩
  | n + 1, x, hx => by
    obtain ⟨a, ha, f, h1⟩ := exists_common_index h (Fin.init x) fun k => hx k.castSucc
    obtain ⟨g, b, -, hb, h2⟩ := hx (Fin.last n)
    have hl := h.isInacc.isLim
    have hab : opair a b ∈ J (Vs κ) := by
      have h3 := (UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → ∀ v, v ∈ c 0 → opair u v ∈ c 0) (by prove_up)
        J ![Vs κ]).2 fun u hu v hv => opair_mem_Vs hl hu hv
      exact h3 a ha b hb
    have key : ∀ f : V, app (J (lam (Vs κ) fun u => app f (pfst u))) (opair a b) = app (J f) a := fun f => by
      have h3 := (UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → app (c 1) u = app (c 2) (pfst u)) (by prove_up)
        J ![Vs κ, lam (Vs κ) fun u => app f (pfst u), f]).2 fun u hu => app_lam hu
      exact (h3 _ hab).trans (by simp)
    have key' : ∀ f : V, app (J (lam (Vs κ) fun u => app f (psnd u))) (opair a b) = app (J f) b := fun f => by
      have h3 := (UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → app (c 1) u = app (c 2) (psnd u)) (by prove_up)
        J ![Vs κ, lam (Vs κ) fun u => app f (psnd u), f]).2 fun u hu => app_lam hu
      exact (h3 _ hab).trans (by simp)
    refine ⟨_, hab, Fin.snoc (fun k => lam (Vs κ) fun u => app (f k) (pfst u))
      (lam (Vs κ) fun u => app g (psnd u)),
      Fin.lastCases ?_ fun k => ?_⟩
    · rw [Fin.snoc_last, key', h2]
    · rw [Fin.snoc_castSucc, key, ← h1 k]; rfl

/-- **Tarski's criterion** for the set of the values `J(f)(a)`: a formula with parameters of this
form that has a solution in the target model has one of this form. -/
theorem exists_isUlVal (h : StrongAt κ l i J) {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → W)
    (hx : ∀ k, IsUlVal κ J (x k)) {y : W} (hy : φ.Realize Empty.elim (Fin.snoc x y : Fin (n + 1) → W)) :
    ∃ z, IsUlVal κ J z ∧ φ.Realize Empty.elim (Fin.snoc x z : Fin (n + 1) → W) := by
  obtain ⟨a, ha, f, hf⟩ := h.exists_common_index x hx
  have hφ : ∀ {m : ℕ} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} {s : ∀ A : ZModel.{u}, (Fin m → A) → A},
      (∀ k, UT (t k)) → UT s → UP fun A c =>
        φ.Realize Empty.elim (Fin.snoc (fun k => t k A c) (s A c) : Fin (n + 1) → A) := fun {m t s} ht hs => by
    have h1 : UP fun A (c : Fin (n + 1) → A) => φ.Realize Empty.elim c := ⟨φ, fun _ _ => Iff.rfl⟩
    refine (h1.subst (t := Fin.snoc t s) (Fin.lastCases (by simpa using hs) fun k => by simpa using ht k)).congr
      fun A c => iff_of_eq (congrArg _ (funext fun k => ?_))
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
  obtain ⟨F, hF, hF'⟩ := exists_fn (V := V) (R := fun u y =>
      (∃ y', φ.Realize Empty.elim (Fin.snoc (fun k => app (f k) u) y' : Fin (n + 1) → V)) →
        φ.Realize Empty.elim (Fin.snoc (fun k => app (f k) u) y : Fin (n + 1) → V)) (Vs κ)
    (fun u _ => by
      by_cases h1 : ∃ y', φ.Realize Empty.elim (Fin.snoc (fun k => app (f k) u) y' : Fin (n + 1) → V)
      · exact h1.imp fun _ h2 _ => h2
      · exact ⟨∅, fun h2 => (h1 h2).elim⟩) (by
    have h2 : UP fun A (c : Fin (n + 2) → A) =>
        (∃ y', φ.Realize Empty.elim (Fin.snoc (fun k => app (c k.castSucc.castSucc) (c (Fin.last n).castSucc)) y' :
          Fin (n + 1) → A)) → φ.Realize Empty.elim (Fin.snoc (fun k => app (c k.castSucc.castSucc)
            (c (Fin.last n).castSucc)) (c (Fin.last (n + 1))) : Fin (n + 1) → A) :=
      (UP.ex (P := fun A c y' => φ.Realize Empty.elim (Fin.snoc (fun k => app (c k.castSucc.castSucc)
        (c (Fin.last n).castSucc)) y' : Fin (n + 1) → A)) (hφ (fun k => .app (.var _) (.var _)) (.var _))).imp
          (hφ (fun k => .app (.var _) (.var _)) (.var _))
    refine ((h2.dp ⟨V⟩).subst (t := Fin.snoc (Fin.snoc (fun k _ => f k) fun c => c 0) fun c => c 1)
      (Fin.lastCases (by simpa using DT.var 1) (Fin.lastCases (by simpa using DT.var 0) fun k => by
        simpa using DT.const (f k)))).congr fun c => ?_
    simp)
  refine ⟨app (J F) a, ⟨F, a, hF, ha, rfl⟩, ?_⟩
  have h3 : UP fun A (c : Fin (n + 2) → A) => ∀ u, u ∈ c (Fin.last n).castSucc → ∀ y',
      φ.Realize Empty.elim (Fin.snoc (fun k => app (c k.castSucc.castSucc) u) y' : Fin (n + 1) → A) →
        φ.Realize Empty.elim (Fin.snoc (fun k => app (c k.castSucc.castSucc) u) (app (c (Fin.last (n + 1))) u) :
          Fin (n + 1) → A) :=
    UP.ball (.var _) (UP.all (UP.imp (hφ (fun k => .app (.var _) (.var _)) (.var _))
      (hφ (fun k => .app (.var _) (.var _)) (.app (.var _) (.var _)))))
  have h4 := (h3.map_iff J (Fin.snoc (Fin.snoc f (Vs κ)) F)).2
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at h4
  have h5 := h4 (fun u hu y' hy' => hF' u hu ⟨y', hy'⟩) a ha y
  have h6 : (fun k => app (J (f k)) a) = x := funext fun k => (hf k).symm
  rw [h6] at h5
  exact h5 hy

/-! ### The relation of the ultrapower and the values -/

theorem exists_isUlVal_eq (hp : p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ) :
    ∃ w, IsUlVal κ J w ∧ i w = ulVal i J p := by
  obtain ⟨f, a, hf, ha, rfl⟩ := mem_ulDom.1 hp
  obtain ⟨a, ha', rfl⟩ := i.mem_map.1 ha
  exact ⟨_, ⟨f, a, hf.isFn, ha', rfl⟩, by rw [ulVal_opair, i.map_app]⟩

theorem IsUlVal.exists_mem_ulDom {w : W} (hw : IsUlVal κ J w) :
    ∃ ξ p, IsOrd ξ ∧ p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ ∧ ulVal i J p = i w := by
  obtain ⟨f, a, hf, ha, rfl⟩ := hw
  obtain ⟨ξ, hξ, h1⟩ := exists_isFunc_Vs hf
  exact ⟨ξ, _, hξ, opair_mem_ulDom.2 ⟨h1, i.mem_iff.2 ha⟩, by rw [ulVal_opair, i.map_app]⟩

/-- The set of the values `J(f)(a)` is extensional. -/
theorem isUlVal_ext (h : StrongAt κ l i J) {w w' : W} (hw : IsUlVal κ J w) (hw' : IsUlVal κ J w')
    (h1 : ∀ z, IsUlVal κ J z → (z ∈ w ↔ z ∈ w')) : w = w' := by
  by_contra hne
  have h2 : ∃ y, ¬ (y ∈ w ↔ y ∈ w') := by
    by_contra h2
    exact hne (SetModel.ext fun y => by_contra fun h3 => h2 ⟨y, h3⟩)
  obtain ⟨y, hy⟩ := h2
  obtain ⟨φ, hφ⟩ := (show UP.{u} fun _ (c : Fin 3 → _) => ¬ (c 2 ∈ c 0 ↔ c 2 ∈ c 1) by prove_up)
  have hsn : ∀ y : W, (Fin.snoc ![w, w'] y : Fin 3 → W) = ![w, w', y] := fun y => by
    ext k; fin_cases k <;> rfl
  obtain ⟨z, hz, h3⟩ := h.exists_isUlVal φ ![w, w'] (fun k => by fin_cases k; exacts [hw, hw']) (y := y)
    ((hφ ⟨W⟩ _).1 (by rw [hsn]; exact hy))
  have h4 := (hφ ⟨W⟩ _).2 h3
  rw [hsn] at h4
  exact h4 (h1 z hz)

/-- The relation of the ultrapower is membership of the values. -/
theorem ulRel_iff (hE : ∀ X, X ⊆ prod (Vs κ) (Vs κ) → app E X = i (J X)) (hq : psnd q ∈ i (J (Vs κ)))
    (hp : psnd p ∈ i (J (Vs κ))) : UlRel (Vs κ) E q p ↔ ulVal i J q ∈ ulVal i J p := by
  obtain ⟨b, hb, hb'⟩ := i.mem_map.1 hq
  obtain ⟨a, ha, ha'⟩ := i.mem_map.1 hp
  have h1 : J (sep (prod (Vs κ) (Vs κ)) fun w => app (pfst q) (pfst w) ∈ app (pfst p) (psnd w)) =
      sep (prod (J (Vs κ)) (J (Vs κ))) fun w => app (J (pfst q)) (pfst w) ∈ app (J (pfst p)) (psnd w) :=
    UT.map_eq (f := fun _ c => sep (prod (c 0) (c 0)) fun w => app (c 1) (pfst w) ∈ app (c 2) (psnd w))
      (by prove_up) J ![Vs κ, pfst q, pfst p]
  rw [UlRel, hE _ fun w hw => ((mem_sep).1 hw).1, h1, ulVal, ulVal, hb', ha', ← i.map_opair, i.mem_iff,
    mem_sep, opair_mem_prod, and_iff_right ⟨hb, ha⟩, pfst_opair, psnd_opair, ← i.map_app, ← i.map_app,
    i.mem_iff]

/-- The pairs of functions with values in `V_ξ` are closed downwards for the relation of the
ultrapower. -/
theorem exists_mem_ulDom_of_mem {g b : V} (hξ : IsOrd ξ) (hB : ∃ u, u ∈ Vs κ) (hb : b ∈ i (J (Vs κ)))
    (hp : p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ) (h1 : app (i (J g)) b ∈ ulVal i J p) :
    ∃ q, q ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ ∧ ulVal i J q = app (i (J g)) b := by
  obtain ⟨f, a, hf, ha, rfl⟩ := mem_ulDom.1 hp
  let g' : V := lam (Vs κ) fun u => sep (app g u) fun _ => app g u ∈ Vs ξ
  have hg' : ∀ u, u ∈ Vs κ → app g u ∈ Vs ξ → app g' u = app g u := fun u hu h2 => by
    rw [app_lam hu]
    exact SetModel.ext fun z => (mem_sep).trans (and_iff_left h2)
  have h0 : ∅ ∈ Vs ξ := by
    obtain ⟨u, hu⟩ := hB
    obtain ⟨β, hβ, -⟩ := mem_Vs'.1 (hf.app_mem hu)
    exact mem_Vs'.2 ⟨β, hβ, fun z hz => (notMem_empty z hz).elim⟩
  have hgf : IsFunc g' (Vs κ) (Vs ξ) := (isFn_lam _).isFunc fun u hu => by
    by_cases h2 : app g u ∈ Vs ξ
    · rw [hg' u hu h2]; exact h2
    · rw [app_lam hu]
      rwa [show sep (app g u) (fun _ => app g u ∈ Vs ξ) = ∅ from
        eq_empty_iff.2 fun z hz => h2 ((mem_sep).1 hz).2]
  refine ⟨opair g' b, opair_mem_ulDom.2 ⟨hgf, hb⟩, ?_⟩
  obtain ⟨b, hb', rfl⟩ := i.mem_map.1 hb
  obtain ⟨a, ha', rfl⟩ := i.mem_map.1 ha
  rw [ulVal_opair, ← i.map_app, ← i.map_app, i.mem_iff] at h1
  rw [ulVal_opair, ← i.map_app, ← i.map_app]
  have h2 := (UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → app (c 1) u ∈ c 2) (by prove_up) J
    ![Vs κ, f, Vs ξ]).2 (fun u hu => hf.app_mem hu) a ha'
  have h3 := (UP.map_iff (P := fun _ c => IsTrans (c 0)) (by prove_up) J ![Vs ξ]).2 (isTrans_Vs hξ) _ h2 _ h1
  exact congrArg i ((UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → app (c 1) u ∈ c 2 →
    app (c 3) u = app (c 1) u) (by prove_up) J ![Vs κ, g, Vs ξ, g']).2 hg' b hb' h3)

omit [IsZFC W] in
/-- The values of the pairs with functions in a set form a set. -/
theorem exists_fn_ulVal (h : StrongAt κ l i J) (ξ : V) :
    ∃ v : V, ∀ p, p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ → app v p = ulVal i J p := by
  obtain ⟨j, hj⟩ := h.amen (funcs (Vs κ) (Vs ξ))
  refine ⟨lam (ulDom (Vs κ) (i (J (Vs κ))) ξ) fun p => app (app j (pfst p)) (psnd p), fun p hp => ?_⟩
  rw [app_lam hp]
  obtain ⟨f, a, hf, -, rfl⟩ := mem_ulDom.1 hp
  rw [pfst_opair, hj f (mem_funcs.2 hf), ulVal, pfst_opair]

theorem exists_mem_Vs (h : StrongAt κ l i J) : ∃ u, u ∈ Vs κ :=
  ⟨_, ord_mem_Vs h.isInacc.isLim (empty_mem_lim h.isInacc.isLim)⟩

omit [IsZFC W] in
theorem psnd_mem (hp : p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ) : psnd p ∈ i (J (Vs κ)) := by
  obtain ⟨f, a, -, ha, rfl⟩ := mem_ulDom.1 hp
  rwa [psnd_opair]

/-! ### The collapse -/

section Collapse

variable (h : StrongAt κ l i J) (hE : ∀ X, X ⊆ prod (Vs κ) (Vs κ) → app E X = i (J X))
include h hE

/-- The relation of the ultrapower on the pairs with functions in a set has a collapse. -/
theorem exists_ulCol (hξ : IsOrd ξ) : ∃ c, UlCol (Vs κ) (i (J (Vs κ))) E ξ c := by
  obtain ⟨v, hv⟩ := h.exists_fn_ulVal ξ
  obtain ⟨c, hc⟩ := exists_collapse (S := ulDom (Vs κ) (i (J (Vs κ))) ξ) (R := UlRel (Vs κ) E) (by prove_def)
    fun B hB ⟨x, hx⟩ => by
      obtain ⟨y, hy, hmin⟩ := exists_disjoint (x := repl B fun x => app v x)
        (nonempty_iff.2 ⟨_, (mem_repl).2 ⟨x, hx, rfl⟩⟩)
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hy
      refine ⟨x, hx, fun z hz h1 => hmin (app v z) ?_ ((mem_repl).2 ⟨z, hz, rfl⟩)⟩
      rw [hv z (hB z hz), hv x (hB x hx)]
      exact (ulRel_iff hE (psnd_mem (hB z hz)) (psnd_mem (hB x hx))).1 h1
  exact ⟨c, hξ, hc⟩

/-- **The collapses agree**, and they identify the pairs with the same value. -/
theorem ulCol_eq_iff (hc : UlCol (Vs κ) (i (J (Vs κ))) E ξ c) (hc' : UlCol (Vs κ) (i (J (Vs κ))) E ζ c')
    (hp : p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ) (hp' : p' ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ) :
    app c p = app c' p' ↔ ulVal i J p = ulVal i J p' := by
  obtain ⟨v, hv⟩ := h.exists_fn_ulVal ξ
  obtain ⟨v', hv'⟩ := h.exists_fn_ulVal ζ
  have key : ∀ y : V, ∀ p, p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ → app v p = y →
      ∀ p', p' ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ → (app c p = app c' p' ↔ app v p = app v' p') := fun y => by
    refine mem_induction (P := fun y => ∀ p, p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ → app v p = y →
      ∀ p', p' ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ → (app c p = app c' p' ↔ app v p = app v' p')) (by prove_def)
      (fun y ih p hp hy p' hp' => ?_) y
    subst hy
    -- the pairs below `p` and `p'`
    have h1 : ∀ q, q ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ → ulVal i J q ∈ ulVal i J p →
        ∀ q', q' ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ → (app c q = app c' q' ↔ ulVal i J q = ulVal i J q') :=
      fun q hq h1 q' hq' => by
        rw [← hv q hq, ← hv' q' hq']
        exact ih (app v q) (by rwa [hv q hq, hv p hp]) q hq rfl q' hq'
    have h2 : ∀ z, z ∈ app c p ↔ ∃ q, q ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ ∧ ulVal i J q ∈ ulVal i J p ∧
        z = app c q := fun z => (hc.2 p hp z).trans (exists_congr fun q => and_congr_right fun hq => by
      rw [ulRel_iff hE (psnd_mem hq) (psnd_mem hp)])
    have h2' : ∀ z, z ∈ app c' p' ↔ ∃ q, q ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ ∧ ulVal i J q ∈ ulVal i J p' ∧
        z = app c' q := fun z => (hc'.2 p' hp' z).trans (exists_congr fun q => and_congr_right fun hq => by
      rw [ulRel_iff hE (psnd_mem hq) (psnd_mem hp')])
    have hdn : ∀ {ξ q p ζ p' : V}, IsOrd ζ → q ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ →
        p' ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ → ulVal i J q ∈ ulVal i J p' →
          ∃ q', q' ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ ∧ ulVal i J q' = ulVal i J q :=
      fun hζ hq hp' h3 => exists_mem_ulDom_of_mem hζ h.exists_mem_Vs (psnd_mem hq) hp' h3
    rw [hv p hp, hv' p' hp']
    constructor
    · intro h3
      obtain ⟨w, hw, h4⟩ := exists_isUlVal_eq hp
      obtain ⟨w', hw', h4'⟩ := exists_isUlVal_eq hp'
      rw [← h4, ← h4']
      refine congrArg i (h.isUlVal_ext hw hw' fun z hz => ?_)
      obtain ⟨χ, r, hχ, hr, h5⟩ := hz.exists_mem_ulDom (i := i)
      rw [← i.mem_iff, ← i.mem_iff (x := z) (y := w'), h4, h4', ← h5]
      constructor
      · intro h6
        obtain ⟨q, hq, h7⟩ := hdn (p := p) hc.1 hr hp h6
        rw [← h7] at h6 ⊢
        obtain ⟨q', hq', h8, h9⟩ := (h2' _).1 (h3 ▸ (h2 _).2 ⟨q, hq, h6, rfl⟩)
        rwa [(h1 q hq h6 q' hq').1 h9]
      · intro h6
        obtain ⟨q', hq', h7⟩ := hdn (p := p) hc'.1 hr hp' h6
        rw [← h7] at h6 ⊢
        obtain ⟨q, hq, h8, h9⟩ := (h2 _).1 (h3 ▸ (h2' _).2 ⟨q', hq', h6, rfl⟩)
        rwa [← (h1 q hq h8 q' hq').1 h9.symm]
    · intro h3
      refine SetModel.ext fun z => (h2 z).trans (Iff.trans ⟨?_, ?_⟩ (h2' z).symm)
      · rintro ⟨q, hq, h4, rfl⟩
        obtain ⟨q', hq', h5⟩ := hdn (p := p) hc'.1 hq hp' (h3 ▸ h4)
        exact ⟨q', hq', by rw [h5, ← h3]; exact h4, (h1 q hq h4 q' hq').2 h5.symm⟩
      · rintro ⟨q', hq', h4, rfl⟩
        obtain ⟨q, hq, h5⟩ := hdn (p := p) hc.1 hq' hp (h3 ▸ h4)
        have h6 : ulVal i J q ∈ ulVal i J p := by rw [h5, h3]; exact h4
        exact ⟨q, hq, h6, ((h1 q hq h6 q' hq').2 h5).symm⟩
  rw [key _ p hp rfl p' hp', hv p hp, hv' p' hp']

theorem ulCol_mem_iff (hc : UlCol (Vs κ) (i (J (Vs κ))) E ξ c) (hc' : UlCol (Vs κ) (i (J (Vs κ))) E ζ c')
    (hp : p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ) (hp' : p' ∈ ulDom (Vs κ) (i (J (Vs κ))) ζ) :
    app c p ∈ app c' p' ↔ ulVal i J p ∈ ulVal i J p' := by
  rw [hc'.2 p' hp']
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    rw [(h.ulCol_eq_iff hE hc hc' hp hq).1 h2]
    exact (ulRel_iff hE (psnd_mem hq) (psnd_mem hp')).1 h1
  · intro h1
    obtain ⟨q, hq, h2⟩ := exists_mem_ulDom_of_mem hc'.1 h.exists_mem_Vs (psnd_mem hp) hp' h1
    exact ⟨q, hq, (ulRel_iff hE (psnd_mem hq) (psnd_mem hp')).2 (h2 ▸ h1),
      (h.ulCol_eq_iff hE hc hc' hp hq).2 h2.symm⟩

/-- The collapse is the identity on the pairs whose value is contained in a transitive set of
indices. -/
theorem ulCol_eq_self (hc : UlCol (Vs κ) (i (J (Vs κ))) E ξ c) {U : V} (hU : IsTrans U)
    (hUC : U ⊆ i (J (Vs κ))) (hp : p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ) (hpU : ulVal i J p ⊆ U) :
    app c p = ulVal i J p := by
  obtain ⟨v, hv⟩ := h.exists_fn_ulVal ξ
  have key : ∀ y : V, ∀ p, p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ → app v p = y → y ⊆ U → app c p = y :=
    fun y => by
      refine mem_induction (P := fun y => ∀ p, p ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ → app v p = y → y ⊆ U →
        app c p = y) (by prove_def) (fun y ih p hp hy hyU => SetModel.ext fun z => ?_) y
      rw [hc.2 p hp]
      subst hy
      constructor
      · rintro ⟨q, hq, h1, rfl⟩
        have h2 := (ulRel_iff hE (psnd_mem hq) (psnd_mem hp)).1 h1
        rw [← hv q hq, ← hv p hp] at h2
        rw [ih _ h2 q hq rfl (hU _ (hyU _ h2))]
        exact h2
      · intro hz
        have hzC := hUC _ (hyU _ hz)
        have h1 : app (i (J (lam (Vs κ) fun u => u))) z = z := by
          obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hzC
          rw [← i.map_app]
          exact congrArg i ((UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → app (c 1) u = u) (by prove_up) J
            ![Vs κ, lam (Vs κ) fun u => u]).2 (fun u hu => app_lam hu) z hz')
        obtain ⟨q, hq, h2⟩ := exists_mem_ulDom_of_mem (g := lam (Vs κ) fun u => u) hc.1 h.exists_mem_Vs hzC hp
          (by rw [h1, ← hv p hp]; exact hz)
        rw [h1] at h2
        have h3 : app v q = z := (hv q hq).trans h2
        refine ⟨q, hq, (ulRel_iff hE (psnd_mem hq) (psnd_mem hp)).2 ?_,
          (ih z hz q hq h3 (hU _ (hyU _ hz))).symm⟩
        rw [h2, ← hv p hp]; exact hz
  rw [key _ p hp rfl (hv p hp ▸ hpU), hv p hp]

end Collapse

/-! ### The class of the ultrapower -/

/-- The pair of the constant function with the value `x` and the index `∅`. -/
theorem exists_const_mem (h : StrongAt κ l i J) (x : V) : ∃ ξ, IsOrd ξ ∧
    opair (lam (Vs κ) fun _ => x) ∅ ∈ ulDom (Vs κ) (i (J (Vs κ))) ξ := by
  obtain ⟨ξ, hξ, h1⟩ := exists_isFunc_Vs (isFn_lam (x := Vs κ) (F := fun _ => x))
  refine ⟨ξ, hξ, opair_mem_ulDom.2 ⟨h1, ?_⟩⟩
  have h2 : ∅ ∈ Vs κ := ord_mem_Vs h.isInacc.isLim (empty_mem_lim h.isInacc.isLim)
  have h3 := i.mem_iff.2 ((emb_mem_iff J).2 h2)
  rwa [h.app_eq_self h2] at h3

theorem ulVal_const (h : StrongAt κ l i J) (x : V) :
    ulVal i J (opair (lam (Vs κ) fun _ => x) ∅) = i (J x) := by
  have h2 : ∅ ∈ Vs κ := ord_mem_Vs h.isInacc.isLim (empty_mem_lim h.isInacc.isLim)
  have h1 : app (J (lam (Vs κ) fun _ => x)) (J ∅) = J x := (UP.map_iff
    (P := fun _ c => ∀ u, u ∈ c 0 → app (c 1) u = c 2) (by prove_up) J ![Vs κ, lam (Vs κ) fun _ => x, x]).2
      (fun u hu => app_lam hu) (J ∅) ((emb_mem_iff J).2 h2)
  rw [ulVal_opair, ← h1, i.map_app, h.app_eq_self h2]

theorem isUlVal_J (h : StrongAt κ l i J) (x : V) : IsUlVal κ J (J x) := by
  obtain ⟨ξ, -, h1⟩ := h.exists_const_mem x
  obtain ⟨w, hw, h2⟩ := exists_isUlVal_eq h1
  rw [h.ulVal_const, i.eq_iff] at h2
  exact h2 ▸ hw

/-- **The ultrapower of a strong embedding.** If `J : V → W` witnesses that `κ` is `l`-strong, where
`W` is any model with an end embedding in `V`, then `κ` is `l`-strong by an embedding of `V` in a
transitive class `M`, both definable from a parameter: the ultrapower of `V` by the extender of `J`
with the measures on `V_κ`.

`WitnessesStrong` asks for definable classes, and the ultrapower gives them. The extender is a set
of `V`, because the restrictions of `J` to sets belong to `V`. The factor map `[f, a] ↦ J(f)(a)`
from the ultrapower to `W` is elementary by Tarski's criterion, and it gives the well-foundedness of
the ultrapower. The sets `V_κ` and `V_l` are contained in the set `J(V_κ)` of the indices, so the
collapse does not move their elements. -/
theorem exists_witnessesStrong (h : StrongAt κ l i J) :
    ∃ (M : V → Prop) (J' : V → V), WitnessesStrong κ l M J' := by
  classical
  obtain ⟨E, hE⟩ := h.amen (power (prod (Vs κ) (Vs κ)))
  replace hE : ∀ X, X ⊆ prod (Vs κ) (Vs κ) → app E X = i (J X) := fun X hX => hE X (mem_power.2 hX)
  let C := i (J (Vs κ))
  let M : V → Prop := UlM (Vs κ) C E
  have hMt : ∀ x y, M x → y ∈ x → M y := fun x y ⟨ξ, c, p, hc, hp, hx⟩ hy => by
    obtain ⟨q, hq, -, h1⟩ := (hc.2 p hp y).1 (hx ▸ hy)
    exact ⟨ξ, c, q, hc, hq, h1⟩
  -- the embedding
  have hJ0 : ∀ x, ∃ y, UlJ (Vs κ) C E x y := fun x => by
    obtain ⟨ξ, hξ, h1⟩ := h.exists_const_mem x
    obtain ⟨c, hc⟩ := h.exists_ulCol hE hξ
    exact ⟨_, ξ, c, hc, h1, rfl⟩
  have hJu : ∀ {x y z}, UlJ (Vs κ) C E x y → UlJ (Vs κ) C E x z → y = z := by
    rintro x y z ⟨ξ, c, hc, h1, rfl⟩ ⟨ζ, c', hc', h2, rfl⟩
    exact (h.ulCol_eq_iff hE hc hc' h1 h2).2 rfl
  let J' : V → V := fun x => (hJ0 x).choose
  have hJ' : ∀ x y, y = J' x ↔ UlJ (Vs κ) C E x y := fun x y =>
    ⟨fun h1 => h1 ▸ (hJ0 x).choose_spec, fun h1 => hJu h1 (hJ0 x).choose_spec⟩
  have hJM : ∀ x, M (J' x) := fun x => by
    obtain ⟨ξ, c, hc, h1, h2⟩ := (hJ' x _).1 rfl
    exact ⟨ξ, c, _, hc, h1, h2⟩
  -- the factor map
  have hk0 : ∀ x : classSub M, ∃ w : W, IsUlVal κ J w ∧ ∃ ξ c p, UlCol (Vs κ) C E ξ c ∧
      p ∈ ulDom (Vs κ) C ξ ∧ (x : V) = app c p ∧ i w = ulVal i J p := fun ⟨x, ξ, c, p, hc, hp, hx⟩ => by
    obtain ⟨w, hw, h1⟩ := exists_isUlVal_eq hp
    exact ⟨w, hw, ξ, c, p, hc, hp, hx, h1⟩
  choose k hk hk' using hk0
  have hkmem : ∀ x y : classSub M, k x ∈ k y ↔ x ∈ y := fun x y => by
    obtain ⟨ξ, c, p, hc, hp, h1, h2⟩ := hk' x
    obtain ⟨ζ, c', p', hc', hp', h1', h2'⟩ := hk' y
    rw [← i.mem_iff, h2, h2', ← h.ulCol_mem_iff hE hc hc' hp hp', ← h1, ← h1']
    exact SetModel.coe_mem_coe
  have hkeq : ∀ (x : classSub M) {ξ c p : V}, UlCol (Vs κ) C E ξ c → p ∈ ulDom (Vs κ) C ξ →
      ((x : V) = app c p ↔ i (k x) = ulVal i J p) := fun x ξ c p hc hp => by
    obtain ⟨ζ, c', p', hc', hp', h1', h2'⟩ := hk' x
    rw [h1', h2', h.ulCol_eq_iff hE hc' hc hp' hp]
  have hkinj : Function.Injective k := fun x y h1 => by
    obtain ⟨ξ, c, p, hc, hp, h2, h3⟩ := hk' x
    refine Subtype.ext (h2.trans ((hkeq y hc hp).2 ?_).symm)
    rw [← h1, h3]
  have hksurj : ∀ w, IsUlVal κ J w → ∃ x, k x = w := fun w hw => by
    obtain ⟨ξ, p, hξ, hp, h1⟩ := hw.exists_mem_ulDom (i := i)
    obtain ⟨c, hc⟩ := h.exists_ulCol hE hξ
    exact ⟨⟨app c p, ξ, c, p, hc, hp, rfl⟩, i.inj (((hkeq _ hc hp).1 rfl).trans h1)⟩
  let K : classSub M ↪[L] W :=
    { toFun := k
      inj' := hkinj
      map_fun' := fun g => g.elim
      map_rel' := by
        rintro _ ⟨⟩ x
        have h1 := hkmem (x 0) (x 1)
        rw [show x = ![x 0, x 1] from by ext j; fin_cases j <;> rfl,
          show (k ∘ ![x 0, x 1]) = ![k (x 0), k (x 1)] from by ext j; fin_cases j <;> rfl]
        exact h1 }
  let K' : classSub M ↪ₑ[L] W := K.toElementaryEmbedding (fun n φ x a ha => by
    rw [show (default : Empty → W) = Empty.elim from Subsingleton.elim _ _] at ha
    obtain ⟨z, hz, h1⟩ := h.exists_isUlVal φ (K ∘ x) (fun j => hk (x j)) ha
    obtain ⟨b, rfl⟩ := hksurj z hz
    rw [show (default : Empty → W) = Empty.elim from Subsingleton.elim _ _]
    exact ⟨b, h1⟩)
  have hKJ : ∀ x, K' ⟨J' x, hJM x⟩ = J x := fun x => by
    obtain ⟨ξ, c, hc, h1, h2⟩ := (hJ' x _).1 rfl
    exact i.inj (((hkeq ⟨J' x, hJM x⟩ hc h1).1 h2).trans (h.ulVal_const x))
  -- the points that are not moved by the collapse
  have hlκ : IsOrd l := h.isOrd_l
  have hVκ : i (Vs (J κ)) = C := congrArg i h.map_Vs.symm
  have hlC : ∀ x, x ∈ Vs l → x ∈ C := fun x hx => by
    obtain ⟨w, rfl⟩ := h.sub x hx
    rw [← hVκ, i.mem_iff, mem_Vs h.isOrd_J, ← i.mem_iff, i.map_rk]
    exact (i.isOrd_iff.2 h.isOrd_J).trans ((mem_Vs hlκ).1 hx) h.l_mem
  have hκC : ∀ x, x ∈ Vs κ → x ∈ C := fun x hx => by
    have h1 := i.mem_iff.2 ((emb_mem_iff J).2 hx)
    rwa [h.app_eq_self hx] at h1
  let U : V := Vs κ ∪ Vs l
  have hU : IsTrans U := fun x hx y hy => mem_union.2 ((mem_union.1 hx).imp
    (fun h1 => isTrans_Vs h.isOrd _ h1 _ hy) fun h1 => isTrans_Vs hlκ _ h1 _ hy)
  have hUC : U ⊆ C := fun x hx => (mem_union.1 hx).elim (hκC x) (hlC x)
  have hordC : ∀ α, α ∈ i (J κ) → α ∈ C := fun α hα => by
    obtain ⟨β, hβ, rfl⟩ := i.mem_map.1 hα
    exact i.mem_iff.2 ((emb_subset_iff J).2 (fun β hβ => ord_mem_Vs h.isInacc.isLim hβ) _ hβ)
  have hid : ∀ x, x ∈ C → app (i (J (lam (Vs κ) fun u => u))) x = x := fun x hx => by
    obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hx
    rw [← i.map_app]
    exact congrArg i ((UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → app (c 1) u = u) (by prove_up) J
      ![Vs κ, lam (Vs κ) fun u => u]).2 (fun u hu => app_lam hu) z hz')
  -- an index that is contained in `U` is represented by the identity
  have hseed : ∀ {ξ c p : V}, UlCol (Vs κ) C E ξ c → p ∈ ulDom (Vs κ) C ξ → ∀ x, x ∈ C → x ⊆ U →
      x ∈ ulVal i J p → x ∈ app c p := fun hc hp x hx hxU h1 => by
    obtain ⟨q, hq, h2⟩ := exists_mem_ulDom_of_mem (g := lam (Vs κ) fun u => u) hc.1 h.exists_mem_Vs hx hp
      (by rwa [hid x hx])
    rw [hid x hx] at h2
    have h3 := h.ulCol_eq_self hE hc hU hUC hq (by rwa [h2])
    rw [h2] at h3
    rw [← h3, h.ulCol_mem_iff hE hc hc hq hp, h2]
    exact h1
  have hord : ∀ α, α ∈ i (J κ) → α ⊆ U → α ∈ J' κ := fun α hα hαU => by
    obtain ⟨ξ, c, hc, h1, h2⟩ := (hJ' κ _).1 rfl
    rw [h2]
    exact hseed hc h1 α (hordC α hα) hαU (by rwa [h.ulVal_const])
  refine ⟨M, J', ⟨⟨?_, ?_, hMt, hJM, fun {n} φ c => ?_⟩, fun α hα => ?_, ?_, h.isOrd, ?_, fun x hx => ?_⟩⟩
  · exact DP.ulM (.const _) (.const _) (.const _) (.var 0)
  · refine DT.of_graph (DP.congr (P := fun c : Fin 2 → V => UlJ (Vs κ) C E (c 0) (c 1)) (by prove_def)
      fun c => hJ' (c 0) (c 1))
  · have h1 := realize_emb K' φ fun j => ⟨J' (c j), hJM (c j)⟩
    simp only [hKJ] at h1
    exact (realize_emb J φ c).symm.trans h1
  · obtain ⟨ξ, c, hc, h1, h2⟩ := (hJ' α _).1 rfl
    have h3 : ulVal i J (opair (lam (Vs κ) fun _ => α) ∅) = α := by rw [h.ulVal_const, h.crit α hα]
    rw [h2, h.ulCol_eq_self hE hc hU hUC h1, h3]
    rw [h3]
    exact fun β hβ => mem_union.2 (.inl (ord_mem_Vs h.isInacc.isLim (h.isOrd.trans hβ hα)))
  · exact hord κ h.moved fun β hβ => mem_union.2 (.inl (ord_mem_Vs h.isInacc.isLim hβ))
  · refine hord l h.l_mem fun β hβ => mem_union.2 (.inr ((mem_Vs hlκ).2 ?_))
    rwa [rk_ord (hlκ.mem hβ)]
  · have hxU : x ⊆ U := hU _ (mem_union.2 (.inr hx))
    obtain ⟨ξ, hξ, h1⟩ := exists_isFunc_Vs (isFn_lam (x := Vs κ) (F := fun u => u))
    obtain ⟨c, hc⟩ := h.exists_ulCol hE hξ
    have hp : opair (lam (Vs κ) fun u => u) x ∈ ulDom (Vs κ) C ξ := opair_mem_ulDom.2 ⟨h1, hlC x hx⟩
    have h2 : ulVal i J (opair (lam (Vs κ) fun u => u) x) = x := by rw [ulVal_opair, hid x (hlC x hx)]
    exact ⟨ξ, c, _, hc, hp, by rw [h.ulCol_eq_self hE hc hU hUC hp (by rwa [h2]), h2]⟩

end StrongAt

/-- **Strong cardinals in small extensions.** Let `l` be a limit of Woodin cardinals. A `<l`-strong
cardinal `κ` remains `<l`-strong in every generic extension by a forcing notion that belongs to
`V_κ`.

An embedding `J` for `κ` lifts to the extension `V[G]` (`StrongAt.exists_lift`). `WitnessesStrong`
asks for definable classes, and the ultrapower of `V[G]` by the extender of the lift gives them
(`StrongAt.exists_witnessesStrong`). -/
theorem IsLtStrong.ext [Countable V] [IsZFC V] {l κ : V} (hl : IsLimWoodin l) (h : IsLtStrong l κ)
    {ℚ : ForcingNotion V} (hP : ℚ.P ∈ Vs κ) (hR : ℚ.R ∈ Vs κ) (G : Generic ℚ) :
    IsLtStrong (G.chkEmb l) (G.chkEmb κ) := by
  have key : ∀ η, η ∈ G.chkEmb l → IsCard (G.chkEmb κ) ∧
      ∃ (M : G.Ext → Prop) (J : G.Ext → G.Ext), WitnessesStrong (G.chkEmb κ) η M J := by
    intro η' hη'
    obtain ⟨η, hη, rfl⟩ := G.chkEmb.mem_map.1 hη'
    obtain ⟨δ, hδl, hηδ, hκδ, hδ⟩ := hl.exists_above hη h.1
    obtain ⟨M, J, hJ⟩ := h.2.2 δ hδl
    have : IsZFC (classSub M) := isZFC_of_emb hJ.emb
    obtain ⟨W', _, _, i', J', h1⟩ := hJ.strongAt.exists_lift hδ.1.1 hκδ hP hR G
    have h2 := h1.mono (G.chkEmb.isOrd_iff.2 hδ.1.1.1.1) (G.chkEmb.mem_iff.2 hηδ)
    exact ⟨h2.isInacc.1.isCard, h2.exists_witnessesStrong⟩
  exact ⟨G.chkEmb.mem_iff.2 h.1, (key _ (G.chkEmb.mem_iff.2 h.1)).1, fun η hη => (key η hη).2⟩

end DerivedModel
