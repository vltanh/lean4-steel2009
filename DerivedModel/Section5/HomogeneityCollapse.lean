module

public import DerivedModel.Section2.Measures

/-!
# The transitive collapse of the ultrapower by a measure

`μ` is an ultrafilter on `I`, and `MUlt I μ` the ultrapower `Ult(V, μ)`.

* `MUlt.up_iff`: Łoś's theorem for the predicates that are defined by one formula in all models;
  `MUlt.isZFC`: the ultrapower is a model of ZFC.
* `MUlt.j`: the canonical embedding `x ↦ [c_x]_μ`; `MUlt.up_j_iff`: it is elementary.
* `IsMCollapse I μ π`: `π` is an isomorphism of `Ult(V, μ)` with a transitive class of `V`, and it
  is definable over `V`. `IsMCollapse.emb`: `π` as an end embedding.
* `existsUnique_isMCollapse`: if `μ` is countably additive, there is exactly one collapse.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defn

variable [IsZF V]

@[defn] protected theorem DP.eqU {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => EqU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold EqU; prove_def

@[defn] protected theorem DP.memU {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => MemU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold MemU; prove_def

end Defn

variable [IsZFC V] {I μ : V}

/-! ### The ultrapower as a model of ZFC -/

namespace MUlt

theorem isZFC (h : IsUltOn I μ) : IsZFC (MUlt I μ) := by
  have h1 : MUlt I μ ⊨ ZFC := (Theory.model_iff _).2 fun φ hφ => by
    have h2 := (MUlt.los h (φ : L.BoundedFormula Empty 0) default).2 (ae_of_forall h (fun x _ => by
      have h3 := (Theory.model_iff _).1 (models_ZFC (V := V)) φ hφ
      rw [Sentence.Realize, Formula.Realize] at h3
      convert h3 using 1) (by
        have h4 := DP.of_formula (V := V) (φ : L.BoundedFormula Empty 0)
        exact (h4.rename (Fin.elim0 : Fin 0 → Fin 1)).congr fun c =>
          iff_of_eq (congrArg _ (funext fun i => i.elim0))))
    rw [Sentence.Realize, Formula.Realize]
    convert h2 using 1
  infer_instance

/-- **Łoś's theorem** for a uniformly definable predicate. -/
theorem up_iff [IsZF (MUlt I μ)] (h : IsUltOn I μ) {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}
    (hP : UP.{u} P) (f : Fin n → Fnc I) : P ⟨MUlt I μ⟩ (fun i => .mk μ (f i)) ↔
      sep I (fun x => P ⟨V⟩ fun i => app (f i).1 x) ∈ μ := by
  obtain ⟨φ, hφ⟩ := hP
  refine (hφ ⟨MUlt I μ⟩ _).trans ((MUlt.los h φ f).trans (iff_of_eq (congrArg (· ∈ μ) ?_)))
  exact congrArg _ (funext fun x => propext (hφ ⟨V⟩ _).symm)

/-- The canonical embedding `j : V → Ult(V, μ)`. -/
noncomputable def j (I μ x : V) : MUlt I μ := .mk μ (constFnc I x)

/-- The canonical embedding is elementary. -/
theorem up_j_iff [IsZF (MUlt I μ)] (h : IsUltOn I μ) {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}
    (hP : UP.{u} P) (v : Fin n → V) : P ⟨MUlt I μ⟩ (fun i => j I μ (v i)) ↔ P ⟨V⟩ v := by
  obtain ⟨φ, hφ⟩ := hP
  refine (hφ ⟨MUlt I μ⟩ _).trans ((MUlt.los h φ fun i => constFnc I (v i)).trans ?_)
  rw [hφ ⟨V⟩ v, ← ae_const_iff h (φ.Realize Empty.elim v)]
  have h1 : ∀ x, x ∈ I → (fun i => app (constFnc I (v i)).1 x) = v := fun x hx =>
    funext fun i => app_lam hx
  refine ae_congr (fun x hx => by rw [h1 x hx]) ?_ (.const _)
  exact (DP.of_formula φ).subst (t := fun i d => app (constFnc I (v i)).1 (d 0))
    fun i => by prove_def

end MUlt

/-- `π` is the transitive collapse of the ultrapower `Ult(V, μ)`: an isomorphism with a transitive
class of `V`, which is definable over `V`. -/
structure IsMCollapse (I μ : V) (π : MUlt I μ → V) : Prop where
  mem_iff : ∀ x y, π x ∈ π y ↔ x ∈ y
  trans : ∀ x z, z ∈ π x → ∃ y, z = π y
  defn : DP fun c : Fin 2 → V => ∃ f : Fnc I, f.1 = c 0 ∧ π (.mk μ f) = c 1

/-- The collapse as an end embedding. -/
def IsMCollapse.emb [IsZF (MUlt I μ)] {π : MUlt I μ → V} (hπ : IsMCollapse I μ π) :
    EndEmb (MUlt I μ) V where
  toFun := π
  mem_iff' := hπ.mem_iff
  inj x y h := SetModel.ext fun z => by rw [← hπ.mem_iff, ← hπ.mem_iff z y, h]
  exists_eq' x u hu := hπ.trans x u hu

@[simp] theorem IsMCollapse.emb_apply [IsZF (MUlt I μ)] {π : MUlt I μ → V}
    (hπ : IsMCollapse I μ π) (x : MUlt I μ) : hπ.emb x = π x := rfl

/-- There is at most one collapse. -/
theorem IsMCollapse.unique {π π' : MUlt I μ → V} (hπ : IsMCollapse I μ π)
    (hπ' : IsMCollapse I μ π') : π = π' := by
  let P : V → V → Prop := fun a b => ∃ f : Fnc I, f.1 = a ∧ π (.mk μ f) = b
  let P' : V → V → Prop := fun a b => ∃ f : Fnc I, f.1 = a ∧ π' (.mk μ f) = b
  have hP : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hπ.defn hf hg
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P' (f c) (g c) :=
    fun hf hg => DP.comp₂ hπ'.defn hf hg
  have h1 : ∀ x : V, ∀ f, P f x → P' f x := mem_induction (by prove_def) fun x ih f hf => by
    obtain ⟨f, rfl, rfl⟩ := hf
    refine ⟨f, rfl, SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · obtain ⟨y, rfl⟩ := hπ'.trans _ _ hz
      obtain ⟨g, rfl⟩ := MUlt.mk_surjective y
      have h2 := (hπ.mem_iff _ _).2 ((hπ'.mem_iff _ _).1 hz)
      obtain ⟨g', h3, h4⟩ := ih _ h2 g.1 ⟨g, rfl, rfl⟩
      obtain rfl := Subtype.ext h3
      rwa [h4]
    · obtain ⟨y, rfl⟩ := hπ.trans _ _ hz
      obtain ⟨g, rfl⟩ := MUlt.mk_surjective y
      obtain ⟨g', h3, h4⟩ := ih _ hz g.1 ⟨g, rfl, rfl⟩
      obtain rfl := Subtype.ext h3
      rw [← h4]; exact (hπ'.mem_iff _ _).2 ((hπ.mem_iff _ _).1 hz)
  funext x
  obtain ⟨f, rfl⟩ := MUlt.mk_surjective x
  obtain ⟨g, h3, h4⟩ := h1 _ f.1 ⟨f, rfl, rfl⟩
  obtain rfl := Subtype.ext h3
  exact h4.symm

/-! ### Existence of the collapse -/

/-- A function with values in `N` almost everywhere is equal to a function with values in `N` almost
everywhere. -/
theorem exists_funcs_of_ae {I μ N g a : V} (h : IsUltOn I μ) (ha : a ∈ N)
    (h1 : sep I (fun i => app g i ∈ N) ∈ μ) : ∃ k, k ∈ funcs I N ∧ EqU I μ g k := by
  classical
  refine ⟨lam I fun i => if app g i ∈ N then app g i else a, mem_funcs.2 (isFunc_lam fun i _ => ?_),
    ae_mono h h1 fun i hi h2 => ?_⟩
  · split_ifs with h2
    · exact h2
    · exact ha
  · rw [app_lam hi, ite_eq_left h2]

section Exists

variable {N N' c c' f g z : V}

/-- `c` is the collapse of the relation `[g]_μ ∈ [f]_μ` on the functions from `I` to `N`. -/
def CollOn (I μ N c : V) : Prop := ∀ f, f ∈ funcs I N → ∀ z, z ∈ app c f ↔
  ∃ g, g ∈ funcs I N ∧ MemU I μ g f ∧ z = app c g

@[defn] protected theorem DP.collOn {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => CollOn (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold CollOn; prove_def

theorem exists_min_memU (h : IsMeasOn₁ I μ) {S B : V} (hB : B ⊆ S) (hne : ∃ x, x ∈ B) :
    ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ MemU I μ y x := by
  refine exists_min_of_no_desc (R := MemU I μ) ?_ (by prove_def) hB hne
  rintro ⟨F, -, hF⟩
  obtain ⟨i, -, hi⟩ := ae_exists h.ult (h.ae_ball (LeC.refl _)
    (P := fun n i => app (app F (succ n)) i ∈ app (app F n) i) fun n hn => hF n hn)
  exact not_descending_from (F := fun n => app (app F n) i) (by prove_def) empty_mem_omega
    fun n hn _ => hi n hn

theorem exists_collOn (h : IsMeasOn₁ I μ) (N : V) : ∃ c, CollOn I μ N c :=
  exists_collapse (S := funcs I N) (R := MemU I μ) (by prove_def) fun _ hB hne =>
    exists_min_memU h hB hne

theorem EqU.memU_iff_left (h : IsUltOn I μ) (h1 : EqU I μ f g) : MemU I μ f z ↔ MemU I μ g z :=
  ⟨fun h2 => ae_mono h (ae_and h h1 h2) fun _ _ h3 => h3.1 ▸ h3.2,
    fun h2 => ae_mono h (ae_and h h1 h2) fun _ _ h3 => h3.1 ▸ h3.2⟩

theorem EqU.memU_iff_right (h : IsUltOn I μ) (h1 : EqU I μ f g) : MemU I μ z f ↔ MemU I μ z g :=
  ⟨fun h2 => ae_mono h (ae_and h h1 h2) fun _ _ h3 => h3.1 ▸ h3.2,
    fun h2 => ae_mono h (ae_and h h1 h2) fun _ _ h3 => h3.1 ▸ h3.2⟩

theorem CollOn.congr (h : IsUltOn I μ) (hc : CollOn I μ N c) (hf : f ∈ funcs I N)
    (hg : g ∈ funcs I N) (h1 : EqU I μ f g) : app c f = app c g := SetModel.ext fun z => by
  rw [hc f hf, hc g hg]
  exact exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ => h1.memU_iff_right h

theorem CollOn.eq (h : IsMeasOn₁ I μ) (hN : IsTrans N) (h0 : (∅ : V) ∈ N) (hNN : N ⊆ N')
    (hc : CollOn I μ N c) (hc' : CollOn I μ N' c') (hf : f ∈ funcs I N) : app c f = app c' f := by
  have hsub : ∀ {k}, k ∈ funcs I N → k ∈ funcs I N' := fun hk =>
    mem_funcs.2 ((mem_funcs.1 hk).isFn.isFunc fun i hi => hNN _ ((mem_funcs.1 hk).app_mem hi))
  by_contra hcon
  obtain ⟨k, hk, hmin⟩ := exists_min_memU (S := funcs I N) h
    (B := sep (funcs I N) fun k => app c k ≠ app c' k) (fun _ hk => ((mem_sep).1 hk).1)
    ⟨f, (mem_sep).2 ⟨hf, hcon⟩⟩
  obtain ⟨hk, hne⟩ := (mem_sep).1 hk
  have hmin' : ∀ g, g ∈ funcs I N → MemU I μ g k → app c g = app c' g := fun g hg h1 => by
    by_contra h2
    exact hmin g ((mem_sep).2 ⟨hg, h2⟩) h1
  refine hne (SetModel.ext fun z => ?_)
  rw [hc k hk, hc' k (hsub hk)]
  constructor
  · rintro ⟨g, hg, h1, rfl⟩; exact ⟨g, hsub hg, h1, hmin' g hg h1⟩
  · rintro ⟨g, hg, h1, rfl⟩
    obtain ⟨g', hg', h2⟩ := exists_funcs_of_ae h.ult h0
      (ae_mono h.ult h1 fun i hi h2 => hN _ ((mem_funcs.1 hk).app_mem hi) _ h2)
    have h3 := (h2.memU_iff_left h.ult).1 h1
    exact ⟨g', hg', h3, by rw [hmin' g' hg' h3]; exact hc'.congr h.ult hg (hsub hg') h2⟩

/-- `z` is the value of the collapse at `[f]_μ`. -/
def CollVal (I μ f z : V) : Prop := ∃ N c, IsTrans N ∧ (∅ : V) ∈ N ∧ f ∈ funcs I N ∧
  CollOn I μ N c ∧ z = app c f

@[defn] protected theorem DP.collVal {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => CollVal (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold CollVal; prove_def

/-- Two functions on `I` have their values in one transitive set. -/
theorem exists_trans_funcs (hf : IsFn f I) (hg : IsFn g I) :
    ∃ N, IsTrans N ∧ (∅ : V) ∈ N ∧ f ∈ funcs I N ∧ g ∈ funcs I N := by
  obtain ⟨l, -, hl, h1, -⟩ : ∃ l k : V, IsLim l ∧ upair f g ∈ Vs l ∧ IsAlg (Vs l) k (upair f g) :=
    exists_isAlg_mem _
  have hT := isTrans_Vs hl.1
  have h2 := hT _ h1
  exact ⟨Vs l, hT, hT.empty_mem ⟨_, h1⟩,
    mem_funcs.2 (hf.isFunc fun i _ => app_mem_Vs hl (h2 _ (mem_upair.2 (.inl rfl)))),
    mem_funcs.2 (hg.isFunc fun i _ => app_mem_Vs hl (h2 _ (mem_upair.2 (.inr rfl))))⟩

theorem CollVal.eq (h : IsMeasOn₁ I μ) {z' : V} (h1 : CollVal I μ f z) (h2 : CollVal I μ f z') :
    z = z' := by
  obtain ⟨N, c, hN, h0, hf, hc, rfl⟩ := h1
  obtain ⟨N', c', hN', h0', hf', hc', rfl⟩ := h2
  obtain ⟨d, hd⟩ := exists_collOn h (N ∪ N')
  rw [hc.eq h hN h0 (fun x hx => mem_union.2 (.inl hx)) hd hf,
    hc'.eq h hN' h0' (fun x hx => mem_union.2 (.inr hx)) hd hf']

theorem exists_collVal (h : IsMeasOn₁ I μ) (hf : IsFn f I) : ∃ z, CollVal I μ f z := by
  obtain ⟨N, hN, h0, h1, -⟩ := exists_trans_funcs hf hf
  obtain ⟨c, hc⟩ := exists_collOn h N
  exact ⟨_, N, c, hN, h0, h1, hc, rfl⟩

theorem CollVal.mem_iff (h : IsMeasOn₁ I μ) {w : V} (h1 : CollVal I μ f z) (hf : IsFn f I) :
    w ∈ z ↔ ∃ g, IsFn g I ∧ MemU I μ g f ∧ CollVal I μ g w := by
  constructor
  · obtain ⟨N, c, hN, h0, h2, hc, rfl⟩ := h1
    rw [hc f h2]
    rintro ⟨g, hg, h3, rfl⟩
    exact ⟨g, (mem_funcs.1 hg).isFn, h3, N, c, hN, h0, hg, hc, rfl⟩
  · rintro ⟨g, hg, h2, h3⟩
    obtain ⟨N, hN, h0, h4, h5⟩ := exists_trans_funcs hf hg
    obtain ⟨c, hc⟩ := exists_collOn h N
    obtain rfl := h1.eq h ⟨N, c, hN, h0, h4, hc, rfl⟩
    obtain rfl := h3.eq h ⟨N, c, hN, h0, h5, hc, rfl⟩
    exact (hc f h4 _).2 ⟨g, h5, h2, rfl⟩

theorem CollVal.congr (h : IsMeasOn₁ I μ) {z' : V} (h1 : CollVal I μ f z) (h2 : CollVal I μ g z')
    (hf : IsFn f I) (hg : IsFn g I) (h3 : EqU I μ f g) : z = z' := SetModel.ext fun w => by
  rw [h1.mem_iff h hf, h2.mem_iff h hg]
  exact exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ =>
    h3.memU_iff_right h.ult

/-- The collapse is injective on the ultrapower. -/
theorem CollVal.eqU (h : IsMeasOn₁ I μ) (h1 : CollVal I μ f z) (h2 : CollVal I μ g z)
    (hf : IsFn f I) (hg : IsFn g I) : EqU I μ f g := by
  suffices hP : ∀ z : V, ∀ f g, CollVal I μ f z → CollVal I μ g z → IsFn f I → IsFn g I →
      EqU I μ f g from hP z f g h1 h2 hf hg
  clear h1 h2 hf hg
  refine mem_induction (by prove_def) fun z ih => ?_
  have key : ∀ f g, CollVal I μ f z → CollVal I μ g z → IsFn f I → IsFn g I →
      sep I (fun i => ∃ y, y ∈ app f i ∧ y ∉ app g i) ∉ μ := fun f g h1 h2 hf hg h3 => by
    obtain ⟨k, hk, h4⟩ := exists_fn (R := fun i y => (∃ y, y ∈ app f i ∧ y ∉ app g i) →
      y ∈ app f i ∧ y ∉ app g i) I fun i _ => by
        by_cases h5 : ∃ y, y ∈ app f i ∧ y ∉ app g i
        · exact ⟨h5.choose, fun _ => h5.choose_spec⟩
        · exact ⟨∅, fun h6 => (h5 h6).elim⟩
    have h5 : sep I (fun i => app k i ∈ app f i ∧ app k i ∉ app g i) ∈ μ :=
      ae_mono h.ult h3 fun i hi h6 => h4 i hi h6
    obtain ⟨w, hw⟩ := exists_collVal h hk
    have h6 : w ∈ z := (h1.mem_iff h hf).2 ⟨k, hk, ae_mono h.ult h5 fun _ _ h7 => h7.1, hw⟩
    obtain ⟨k', hk', h7, h8⟩ := (h2.mem_iff h hg).1 h6
    obtain ⟨i, -, h9⟩ := ae_exists h.ult
      (ae_and h.ult h5 (ae_and h.ult (ih w h6 k k' hw h8 hk hk') h7))
    exact h9.1.2 (h9.2.1 ▸ h9.2.2)
  intro f g h1 h2 hf hg
  refine ae_mono h.ult (ae_and h.ult ((ae_not_iff h.ult).2 (key f g h1 h2 hf hg))
    ((ae_not_iff h.ult).2 (key g f h2 h1 hg hf))) fun i _ h3 => SetModel.ext fun y => ?_
  exact ⟨fun hy => by_contra fun h4 => h3.1 ⟨y, hy, h4⟩,
    fun hy => by_contra fun h4 => h3.2 ⟨y, hy, h4⟩⟩

/-- **The ultrapower by a countably additive measure has a transitive collapse, and only one.** -/
theorem existsUnique_isMCollapse (h : IsMeasOn₁ I μ) : ∃! π : MUlt I μ → V, IsMCollapse I μ π := by
  choose v hv using fun f : Fnc I => exists_collVal h f.2
  let π : MUlt I μ → V := Quot.lift v fun f g hfg => (hv f).congr h (hv g) f.2 g.2 hfg
  have hπ : ∀ f, π (.mk μ f) = v f := fun _ => rfl
  have hC : IsMCollapse I μ π := by
    refine ⟨fun x y => ?_, fun x z hz => ?_, ?_⟩
    · obtain ⟨f, rfl⟩ := MUlt.mk_surjective x
      obtain ⟨g, rfl⟩ := MUlt.mk_surjective y
      rw [hπ, hπ, MUlt.mk_mem_iff h.ult, (hv g).mem_iff h g.2]
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        exact ((hv f).eqU h h2 f.2 hk |>.memU_iff_left h.ult).2 h1
      · exact fun h1 => ⟨f.1, f.2, h1, hv f⟩
    · obtain ⟨f, rfl⟩ := MUlt.mk_surjective x
      obtain ⟨g, hg, -, h1⟩ := ((hv f).mem_iff h f.2).1 hz
      exact ⟨.mk μ ⟨g, hg⟩, h1.eq h (hv ⟨g, hg⟩)⟩
    · refine (by prove_def : DP fun c : Fin 2 → V => IsFn (c 0) I ∧ CollVal I μ (c 0) (c 1)).congr
        fun c => ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨c 0, h1⟩, rfl, (hv ⟨c 0, h1⟩).eq h h2⟩⟩
      rintro ⟨f, h1, h2⟩
      rw [← h1, ← h2]; exact ⟨f.2, hv f⟩
  exact ⟨π, hC, fun π' hπ' => hπ'.unique hC⟩

end Exists

end DerivedModel
