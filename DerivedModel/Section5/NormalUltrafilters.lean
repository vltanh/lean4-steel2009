module

public import DerivedModel.Section5.HomogeneityCollapse
public import DerivedModel.Section5.HomogeneityTower

/-!
# Normal ultrafilters on two cardinals

The fact on which Lemma 5.5 of J. R. Steel, *The derived model theorem*, is modeled. Let `μ` and `ν`
be normal ultrafilters on `κ` and `l`, with `κ < l`, and let `j : V → M = Ult(V, μ)` be the
canonical embedding. Then `j(ν) = ν ∩ M`, and `Ult(M, j(ν))`, formed with the functions of `M`, is
the same as `Ult*(M, ν)`, formed with the functions of `V` (`normal_ultrafilters`).

* `IsNormalUlt κ μ`: `μ` is a normal ultrafilter on `κ`.
* `UltStar M I ν`: the ultrapower `Ult*(M, ν)` of the class `M` by the ultrafilter `ν` on `I`.
* `IsNormalUlt.exists_const`: a family of `κ` functions that are regressive almost everywhere is
  constant almost everywhere.
* `IsNormalUlt.ae_fixed`, `IsNormalUlt.j_eq`: `j(α) = α` for `ν`-almost all `α < l`, and `j(l) = l`.
* `IsNormalUlt.mem_j_iff`: `j(ν) = ν ∩ M`.
* `IsNormalUlt.exists_rep`: a function `f : l → M` of `V` is equal to a function of `M` almost
  everywhere.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V]

/-- `μ` is a normal ultrafilter on the uncountable cardinal `κ`: a nonprincipal `κ`-complete
ultrafilter on `κ` such that each function `f` with `f(α) < α` for almost all `α` is constant almost
everywhere. -/
structure IsNormalUlt (κ μ : V) : Prop where
  card : IsCard κ
  omega_mem : omega ∈ κ
  meas : IsMeasOn κ κ μ
  nonprincipal : ∀ α, α ∈ κ → upair α α ∉ μ
  normal : ∀ f, IsFn f κ → sep κ (fun α => app f α ∈ α) ∈ μ →
    ∃ β, sep κ (fun α => app f α = β) ∈ μ

/-- The functions of `V` from the set `I` to the class `M`. -/
def FncTo (M : Set V) (I : V) : Type u := {f : V // IsFn f I ∧ ∀ i, i ∈ I → app f i ∈ M}

/-- The ultrapower `Ult*(M, ν)` of the class `M`, formed with the functions of `V` from `I` to `M`.
-/
def UltStar (M : Set V) (I ν : V) : Type u := Quot fun f g : FncTo M I => EqU I ν f.1 g.1

/-- The element `[f]_ν` of `Ult*(M, ν)`. -/
def UltStar.mk {M : Set V} {I : V} (ν : V) (f : FncTo M I) : UltStar M I ν := Quot.mk _ f

/-- Membership in `Ult*(M, ν)`. -/
def UltStar.Mem {M : Set V} {I ν : V} (x y : UltStar M I ν) : Prop :=
  ∃ f g : FncTo M I, x = .mk ν f ∧ y = .mk ν g ∧ MemU I ν f.1 g.1

instance (M : Set V) (I ν : V) : L.Structure (UltStar M I ν) where
  funMap f := f.elim
  RelMap | .mem => fun w => (w 0).Mem (w 1)

variable {M : Set V} {I ν : V}

theorem UltStar.mk_eq_iff (h : IsUltOn I ν) {f g : FncTo M I} :
    UltStar.mk ν f = UltStar.mk ν g ↔ EqU I ν f.1 g.1 := by
  refine Quot.eq.trans (Equivalence.eqvGen_iff
    ⟨fun f => ?_, fun {f g} h1 => ?_, fun {f g k} h1 h2 => ?_⟩)
  · exact (EqU.equivalence h).refl ⟨f.1, f.2.1⟩
  · exact (EqU.equivalence h).symm (x := ⟨f.1, f.2.1⟩) (y := ⟨g.1, g.2.1⟩) h1
  · exact (EqU.equivalence h).trans (x := ⟨f.1, f.2.1⟩) (y := ⟨g.1, g.2.1⟩) (z := ⟨k.1, k.2.1⟩) h1 h2

theorem UltStar.mk_mem_iff (h : IsUltOn I ν) {f g : FncTo M I} :
    UltStar.mk ν f ∈ UltStar.mk ν g ↔ MemU I ν f.1 g.1 := by
  refine ⟨fun ⟨f', g', h1, h2, h3⟩ => ?_, fun h1 => ⟨f, g, rfl, rfl, h1⟩⟩
  refine ae_mono h (ae_and h (ae_and h ((mk_eq_iff h).1 h1) ((mk_eq_iff h).1 h2)) h3)
    fun i _ h4 => ?_
  rw [h4.1.1, h4.1.2]; exact h4.2

end Defs

variable [IsZFC V] {κ l μ ν : V}

namespace IsNormalUlt

theorem isLim (h : IsNormalUlt κ μ) : IsLim κ := isLim_of_isCard h.card h.omega_mem

/-- No element of `κ` is almost everywhere equal to `α`. -/
theorem not_ae_eq (h : IsNormalUlt κ μ) (β : V) : sep κ (fun α => α = β) ∉ μ := fun h1 => by
  obtain ⟨α, hα, rfl⟩ := ae_exists h.meas.ult h1
  refine h.nonprincipal α hα (h.meas.ult.up _ _ h1 (fun x hx => ?_) fun x hx => ?_)
  · exact mem_upair.2 (.inl ((mem_sep).1 hx).2)
  · rcases mem_upair.1 hx with rfl | rfl <;> exact hα

/-- Almost all `α < κ` are larger than a given `γ < κ`. -/
theorem ae_gt (h : IsNormalUlt κ μ) {γ : V} (hγ : γ ∈ κ) : sep κ (fun α => γ ∈ α) ∈ μ := by
  by_contra hcon
  have h1 := (ae_not_iff h.meas.ult).2 hcon
  obtain ⟨β, -, h2⟩ := h.meas.ae_bex h.card.1 ⟨_, h.isLim.2.2 γ hγ, LeC.refl _⟩
    (P := fun j α => α = j) (ae_mono h.meas.ult h1 fun α hα h2 => ⟨α, ((h.card.1.mem hα).mem_succ_iff (h.card.1.mem hγ)).2
      (((h.card.1.mem hγ).not_mem_iff (h.card.1.mem hα)).1 h2), rfl⟩)
  exact h.not_ae_eq β h2

/-- A family of `κ` functions on `l` that are regressive almost everywhere is constant almost
everywhere, for `κ < l`. -/
theorem exists_const (h : IsNormalUlt l ν) (hκ : κ ∈ l) {H : V}
    (h1 : sep l (fun α => ∀ i, i ∈ κ → app (app H α) i ∈ α) ∈ ν) :
    ∃ g, IsFn g κ ∧ sep l (fun α => ∀ i, i ∈ κ → app (app H α) i = app g i) ∈ ν := by
  obtain ⟨g, hg, h2⟩ := exists_fn (R := fun i β => sep l (fun α => app (app H α) i = β) ∈ ν) κ
    fun i hi => by
      obtain ⟨β, hβ⟩ := h.normal (lam l fun α => app (app H α) i) (isFn_lam l)
        (ae_mono h.meas.ult h1 fun α hα h2 => by rw [app_lam hα]; exact h2 i hi)
      exact ⟨β, ae_mono h.meas.ult hβ fun α hα h2 => by rw [app_lam hα] at h2; exact h2⟩
  exact ⟨g, hg, h.meas.ae_ball h.card.1 ⟨κ, hκ, LeC.refl _⟩
    (P := fun i α => app (app H α) i = app g i) h2⟩

end IsNormalUlt

/-! ### The embedding -/

section Embedding

variable {π : MUlt κ μ → V}

theorem IsMCollapse.dt_j (hπ : IsMCollapse κ μ π) {n : ℕ} {t : (Fin n → V) → V} (ht : DT t) :
    DT fun c => π (MUlt.j κ μ (t c)) := by
  have hP : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g →
      DP fun c => ∃ f' : Fnc κ, f'.1 = f c ∧ π (.mk μ f') = g c :=
    fun hf hg => DP.comp₂ (P := fun a b => ∃ f' : Fnc κ, f'.1 = a ∧ π (.mk μ f') = b) hπ.defn hf hg
  refine DT.of_graph ((hP (f := fun c => lam κ fun _ => t (Fin.init c))
    (g := fun c => c (Fin.last n)) ?_ (.var _)).congr fun c => ?_)
  · have ht' := ht.comp_init
    prove_def
  · constructor
    · intro h; exact ⟨constFnc κ _, rfl, h.symm⟩
    · rintro ⟨f, h1, h2⟩
      rw [← h2]; exact congrArg (fun f => π (.mk μ f)) (Subtype.ext h1)

variable [IsZFC (MUlt κ μ)]

theorem IsMCollapse.j_mem_iff (hπ : IsMCollapse κ μ π) (hμ : IsUltOn κ μ) {x y : V} :
    π (MUlt.j κ μ x) ∈ π (MUlt.j κ μ y) ↔ x ∈ y :=
  (hπ.mem_iff _ _).trans (MUlt.up_j_iff (P := fun _ c => c 0 ∈ c 1) hμ (by prove_up) ![x, y])

theorem IsMCollapse.isOrd_j (hπ : IsMCollapse κ μ π) (hμ : IsUltOn κ μ) {α : V} (hα : IsOrd α) :
    IsOrd (π (MUlt.j κ μ α)) :=
  hπ.emb.isOrd_iff.2 ((MUlt.up_j_iff (P := fun _ c => IsOrd (c 0)) hμ (by prove_up) ![α]).2 hα)

theorem IsMCollapse.subset_j (hπ : IsMCollapse κ μ π) (hμ : IsUltOn κ μ) {α : V} (hα : IsOrd α) :
    α ⊆ π (MUlt.j κ μ α) := by
  have hJ : ∀ {n : ℕ} {t : (Fin n → V) → V}, DT t → DT fun c => π (MUlt.j κ μ (t c)) := hπ.dt_j
  refine IsOrd.induction (P := fun α => α ⊆ π (MUlt.j κ μ α)) (fun α hα ih β hβ => ?_) hα
    (by prove_def)
  exact (hα.mem hβ).mem_of_subset_of_mem (hπ.isOrd_j hμ hα) (ih β hβ) ((hπ.j_mem_iff hμ).2 hβ)

omit [IsZFC (MUlt κ μ)] in
/-- An element of `j(x)` is represented by a function from `κ` to `x`. -/
theorem IsMCollapse.exists_funcs (hπ : IsMCollapse κ μ π) (hμ : IsUltOn κ μ) {x z : V}
    (hz : z ∈ π (MUlt.j κ μ x)) : ∃ f : Fnc κ, IsFunc f.1 κ x ∧ z = π (.mk μ f) := by
  obtain ⟨y, rfl⟩ := hπ.trans _ _ hz
  obtain ⟨f, rfl⟩ := MUlt.mk_surjective y
  have h1 : sep κ (fun i => app f.1 i ∈ x) ∈ μ :=
    ae_mono hμ ((MUlt.mk_mem_iff hμ).1 ((hπ.mem_iff _ _).1 hz)) fun i hi h2 => by
      rw [show app (constFnc κ x).1 i = x from app_lam hi] at h2; exact h2
  obtain ⟨i, hi, h2⟩ := ae_exists hμ h1
  obtain ⟨k, hk, h3⟩ := exists_funcs_of_ae hμ h2 h1
  exact ⟨⟨k, (mem_funcs.1 hk).isFn⟩, mem_funcs.1 hk, congrArg π ((MUlt.mk_eq_iff hμ).2 h3)⟩

omit [IsZFC (MUlt κ μ)] in
theorem IsMCollapse.mk_mem_j (hπ : IsMCollapse κ μ π) (hμ : IsUltOn κ μ) {x : V} {f : Fnc κ}
    (h : ∀ i, i ∈ κ → app f.1 i ∈ x) : π (.mk μ f) ∈ π (MUlt.j κ μ x) :=
  (hπ.mem_iff _ _).2 ((MUlt.mk_mem_iff hμ).2 (ae_of_forall hμ fun i hi => by
    rw [show app (constFnc κ x).1 i = x from app_lam hi]; exact h i hi))

omit [IsZFC (MUlt κ μ)] in
theorem IsMCollapse.j_mem_mk (hπ : IsMCollapse κ μ π) (hμ : IsUltOn κ μ) {x : V} {f : Fnc κ}
    (h : ∀ i, i ∈ κ → x ∈ app f.1 i) : π (MUlt.j κ μ x) ∈ π (.mk μ f) :=
  (hπ.mem_iff _ _).2 ((MUlt.mk_mem_iff hμ).2 (ae_of_forall hμ fun i hi => by
    rw [show app (constFnc κ x).1 i = x from app_lam hi]; exact h i hi))

namespace IsNormalUlt

variable (hν : IsNormalUlt l ν) (hκl : κ ∈ l) (hπ : IsMCollapse κ μ π) (hμ : IsUltOn κ μ)

include hν hκl hπ hμ

/-- `j(α) = α` for almost all `α < l`. Otherwise, almost all `α` are represented by functions
`f_α : κ → α`, and these functions are constant almost everywhere. -/
theorem ae_fixed : sep l (fun α => π (MUlt.j κ μ α) = α) ∈ ν := by
  have hJ : ∀ {n : ℕ} {t : (Fin n → V) → V}, DT t → DT fun c => π (MUlt.j κ μ (t c)) := hπ.dt_j
  let P : V → V → Prop := fun a b => ∃ f : Fnc κ, f.1 = a ∧ π (.mk μ f) = b
  have hP : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hπ.defn hf hg
  by_contra hcon
  have h1 := (ae_not_iff hν.meas.ult).2 hcon
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun α f => π (MUlt.j κ μ α) ≠ α → IsFunc f κ α ∧ P f α) l
    fun α hα => by
      by_cases h2 : π (MUlt.j κ μ α) = α
      · exact ⟨∅, fun h3 => (h3 h2).elim⟩
      · have hαo := hν.card.1.mem hα
        obtain ⟨f, hf, h3⟩ := hπ.exists_funcs hμ (hαo.mem_of_subset (hπ.isOrd_j hμ hαo)
          (hπ.subset_j hμ hαo) (Ne.symm h2))
        exact ⟨f.1, fun _ => ⟨hf, f, rfl, h3.symm⟩⟩
  obtain ⟨g, hg, h2⟩ := hν.exists_const hκl (H := H)
    (ae_mono hν.meas.ult h1 fun α hα h2 i hi => (hH α hα h2).1.app_mem hi)
  refine hν.not_ae_eq (π (.mk μ ⟨g, hg⟩)) (ae_mono hν.meas.ult (ae_and hν.meas.ult h1 h2)
    fun α hα h3 => ?_)
  obtain ⟨h4, f, h5, h6⟩ := hH α hα h3.1
  rw [← h6]
  refine congrArg (fun f => π (.mk μ f)) (Subtype.ext (f.2.ext hg fun i hi => ?_))
  rw [h5]; exact h3.2 i hi

/-- `j(l) = l`. -/
theorem j_eq : π (MUlt.j κ μ l) = l := by
  have hJ : ∀ {n : ℕ} {t : (Fin n → V) → V}, DT t → DT fun c => π (MUlt.j κ μ (t c)) := hπ.dt_j
  by_contra hne
  obtain ⟨f, hf, h1⟩ := hπ.exists_funcs hμ (hν.card.1.mem_of_subset (hπ.isOrd_j hμ hν.card.1)
    (hπ.subset_j hμ hν.card.1) (Ne.symm hne))
  obtain ⟨α, hα, h2, h3⟩ := ae_exists hν.meas.ult (ae_and hν.meas.ult (hν.ae_fixed hκl hπ hμ)
    (hν.meas.ae_ball hν.card.1 ⟨κ, hκl, LeC.refl _⟩ (P := fun i α => app f.1 i ∈ α) fun i hi =>
      hν.ae_gt (hf.app_mem hi)))
  have h4 := hπ.mk_mem_j hμ h3
  rw [← h1, h2] at h4
  exact mem_irrefl _ (hν.card.1.trans h4 hα)

/-- `j(ν) = ν ∩ M`. -/
theorem mem_j_iff {A : V} : A ∈ π (MUlt.j κ μ ν) ↔ A ∈ ν ∧ A ∈ Set.range π := by
  have hJ : ∀ {n : ℕ} {t : (Fin n → V) → V}, DT t → DT fun c => π (MUlt.j κ μ (t c)) := hπ.dt_j
  have hl := hν.j_eq hκl hπ hμ
  have hu : IsUltOn (MUlt.j κ μ l) (MUlt.j κ μ ν) :=
    (MUlt.up_j_iff (P := fun _ c => IsUltOn (c 0) (c 1)) hμ (by prove_up) ![l, ν]).2 hν.meas.ult
  have key : ∀ A, A ∈ π (MUlt.j κ μ ν) → A ∈ ν := fun A hA => by
    obtain ⟨f, hf, rfl⟩ := hπ.exists_funcs hμ hA
    have h1 : π (.mk μ f) ⊆ l := by
      have h2 := hπ.emb.subset_iff.2 (hu.sub _ ((hπ.mem_iff _ _).1 hA))
      rwa [hπ.emb_apply, hπ.emb_apply, hl] at h2
    refine hν.meas.ult.up _ _ (ae_and hν.meas.ult (hν.ae_fixed hκl hπ hμ)
      (hν.meas.iInter_mem hν.card.1 ⟨κ, hκl, LeC.refl _⟩ (F := f.1) fun i hi => hf.app_mem hi))
      (fun α hα => ?_) h1
    obtain ⟨-, h2, h3⟩ := (mem_sep).1 hα
    rw [← h2]; exact hπ.j_mem_mk hμ h3
  refine ⟨fun hA => ⟨key A hA, (hπ.trans _ _ hA).imp fun _ h => h.symm⟩, ?_⟩
  rintro ⟨hA, x, rfl⟩
  refine (hπ.mem_iff _ _).2 (by_contra fun h1 => ?_)
  have h2 : x ⊆ MUlt.j κ μ l := hπ.emb.subset_iff.1 (by
    rw [hπ.emb_apply, hπ.emb_apply, hl]; exact hν.meas.ult.sub _ hA)
  have h3 := key _ ((hπ.mem_iff _ _).2 ((hu.dich x h2).resolve_left h1))
  have h4 := hπ.emb.map_sdiff (MUlt.j κ μ l) x
  rw [hπ.emb_apply, hπ.emb_apply, hπ.emb_apply, hl] at h4
  rw [h4] at h3
  obtain ⟨α, hα⟩ := hν.meas.ult.nonempty (hν.meas.ult.inter _ _ hA h3)
  exact (mem_sdiff.1 (mem_inter.1 hα).2).2 (mem_inter.1 hα).1

/-- A function `f : l → M` of `V` is equal to a function of `M` almost everywhere: if
`f(α) = [g_α]_μ`, then `h = [i ↦ ⟨g_α(i) : α < l⟩]_μ` satisfies `h(j(α)) = f(α)`. -/
theorem exists_rep {f : V} (hf : ∀ α, α ∈ l → app f α ∈ Set.range π) :
    ∃ h : Fnc (MUlt.j κ μ l), sep l (fun α => app f α = app (π h.1) α) ∈ ν := by
  have hJ : ∀ {n : ℕ} {t : (Fin n → V) → V}, DT t → DT fun c => π (MUlt.j κ μ (t c)) := hπ.dt_j
  let P : V → V → Prop := fun a b => ∃ f : Fnc κ, f.1 = a ∧ π (.mk μ f) = b
  have hP : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hπ.defn hf hg
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun α g => P g (app f α)) l fun α hα => by
    obtain ⟨y, hy⟩ := hf α hα
    obtain ⟨g, rfl⟩ := MUlt.mk_surjective y
    exact ⟨g.1, g, rfl, hy⟩
  let H : Fnc κ := ⟨lam κ fun i => lam l fun α => app (app G α) i, isFn_lam κ⟩
  have hH : ∀ {i}, i ∈ κ → app H.1 i = lam l fun α => app (app G α) i := fun hi => app_lam hi
  have hfn : IsFn (MUlt.mk μ H) (MUlt.j κ μ l) := by
    refine (MUlt.up_iff (P := fun _ c => IsFn (c 0) (c 1)) hμ (by prove_up) ![H, constFnc κ l]).2
      (ae_of_forall hμ fun i hi => ?_)
    change IsFn (app H.1 i) (app (constFnc κ l).1 i)
    rw [show app (constFnc κ l).1 i = l from app_lam hi, hH hi]; exact isFn_lam l
  refine ⟨⟨.mk μ H, hfn⟩, ae_mono hν.meas.ult (hν.ae_fixed hκl hπ hμ) fun α hα h1 => ?_⟩
  obtain ⟨g, h2, h3⟩ := hG α hα
  have h4 : (MUlt.mk μ g : MUlt κ μ) = app (.mk μ H) (MUlt.j κ μ α) := by
    refine (MUlt.up_iff (P := fun _ c => c 0 = app (c 1) (c 2)) hμ (by prove_up)
      ![g, H, constFnc κ α]).2 (ae_of_forall hμ fun i hi => ?_)
    change app g.1 i = app (app H.1 i) (app (constFnc κ α).1 i)
    rw [show app (constFnc κ α).1 i = α from app_lam hi, hH hi, app_lam hα, h2]
  have h5 := hπ.emb.map_app (.mk μ H) (MUlt.j κ μ α)
  rw [hπ.emb_apply, hπ.emb_apply, hπ.emb_apply, h1, ← h4, h3] at h5
  exact h5

end IsNormalUlt

end Embedding

/-- **The fact on normal ultrafilters on which Lemma 5.5 is modeled** (`text:normal-ultrafilters`).
Let `μ` and `ν` be normal ultrafilters on `κ` and `l`, with `κ < l`, and let `j : V → M = Ult(V, μ)`
be the canonical embedding, where `M` is identified with the range of the transitive collapse `π`.
Then `j(ν) = ν ∩ M`, and `Ult(M, j(ν))`, formed with the functions of `M`, is the same as
`Ult*(M, ν)`, formed with the functions of `V`: `j(l) = l`, and `[f]_{j(ν)} ↦ [f]_ν` is an
isomorphism. The collapse exists and is unique by `existsUnique_isMCollapse`. -/
theorem normal_ultrafilters (hμ : IsNormalUlt κ μ) (hν : IsNormalUlt l ν) (hκl : κ ∈ l)
    {π : MUlt κ μ → V} (hπ : IsMCollapse κ μ π) :
    haveI := MUlt.isZFC hμ.meas.ult
    (∀ A, A ∈ π (MUlt.j κ μ ν) ↔ A ∈ ν ∧ A ∈ Set.range π) ∧ π (MUlt.j κ μ l) = l ∧
      ∃ F : MUlt (MUlt.j κ μ l) (MUlt.j κ μ ν) ≃[L] UltStar (Set.range π) l ν,
        ∀ f : Fnc (MUlt.j κ μ l), ∃ f' : FncTo (Set.range π) l,
          f'.1 = π f.1 ∧ F (.mk _ f) = .mk ν f' := by
  have := MUlt.isZFC hμ.meas.ult
  have hU := hμ.meas.ult
  have hW := hν.meas.ult
  have hl := hν.j_eq hκl hπ hU
  have hmem := fun A => hν.mem_j_iff hκl hπ hU (A := A)
  refine ⟨hmem, hl, ?_⟩
  have hu : IsUltOn (MUlt.j κ μ l) (MUlt.j κ μ ν) :=
    (MUlt.up_j_iff (P := fun _ c => IsUltOn (c 0) (c 1)) hU (by prove_up) ![l, ν]).2 hW
  have hD : ∀ f : Fnc (MUlt.j κ μ l), IsFn (π f.1) l ∧ ∀ i, i ∈ l → app (π f.1) i ∈ Set.range π :=
    fun f => by
      have h1 := hπ.emb.isFn_iff.2 f.2
      rw [hπ.emb_apply, hπ.emb_apply, hl] at h1
      refine ⟨h1, fun i hi => ?_⟩
      rw [← hl] at hi
      obtain ⟨y, rfl⟩ := hπ.trans _ _ hi
      exact ⟨app f.1 y, hπ.emb.map_app f.1 y⟩
  let D : Fnc (MUlt.j κ μ l) → FncTo (Set.range π) l := fun f => ⟨π f.1, hD f⟩
  have hsep : ∀ {P : MUlt κ μ → Prop} {P' : V → Prop}, (∀ w, P' (π w) ↔ P w) →
      (DP fun c : Fin 1 → MUlt κ μ => P (c 0)) → (DP fun c : Fin 1 → V => P' (c 0)) →
      (sep (MUlt.j κ μ l) P ∈ MUlt.j κ μ ν ↔ sep l P' ∈ ν) := fun {P P'} h1 h2 h3 => by
    rw [← hπ.mem_iff, hmem]
    have h4 := hπ.emb.map_sep (x := MUlt.j κ μ l) (P := P) (P' := P') (fun w _ => h1 w) h2 h3
    rw [hπ.emb_apply, hπ.emb_apply, hl] at h4
    rw [h4]
    exact and_iff_left ⟨_, h4⟩
  have hE : ∀ f g : Fnc (MUlt.j κ μ l),
      EqU (MUlt.j κ μ l) (MUlt.j κ μ ν) f.1 g.1 ↔ EqU l ν (D f).1 (D g).1 := fun f g =>
    hsep (fun w => by
      rw [← hπ.emb_apply, ← hπ.emb.eq_iff, hπ.emb.map_app, hπ.emb.map_app]; rfl) (by prove_def)
      (by prove_def)
  have hM : ∀ f g : Fnc (MUlt.j κ μ l),
      MemU (MUlt.j κ μ l) (MUlt.j κ μ ν) f.1 g.1 ↔ MemU l ν (D f).1 (D g).1 := fun f g =>
    hsep (fun w => by
      rw [← hπ.emb_apply, ← hπ.emb.mem_iff, hπ.emb.map_app, hπ.emb.map_app]; rfl) (by prove_def)
      (by prove_def)
  let F₀ : MUlt (MUlt.j κ μ l) (MUlt.j κ μ ν) → UltStar (Set.range π) l ν :=
    Quot.lift (fun f => .mk ν (D f)) fun f g h => (UltStar.mk_eq_iff hW).2 ((hE f g).1 h)
  have hF : ∀ f, F₀ (.mk _ f) = .mk ν (D f) := fun _ => rfl
  have hbij : Function.Bijective F₀ := by
    constructor
    · intro x y hxy
      obtain ⟨f, rfl⟩ := MUlt.mk_surjective x
      obtain ⟨g, rfl⟩ := MUlt.mk_surjective y
      exact (MUlt.mk_eq_iff hu).2 ((hE f g).2 ((UltStar.mk_eq_iff hW).1 hxy))
    · intro y
      obtain ⟨f, rfl⟩ := Quot.exists_rep y
      obtain ⟨h, h1⟩ := hν.exists_rep hκl hπ hU f.2.2
      refine ⟨.mk _ h, (UltStar.mk_eq_iff hW).2 (ae_mono hW h1 fun _ _ h2 => h2.symm)⟩
  refine ⟨⟨Equiv.ofBijective F₀ hbij, fun f => f.elim, fun {n} r x => ?_⟩,
    fun f => ⟨D f, rfl, hF f⟩⟩
  cases r
  change (F₀ (x 0)).Mem (F₀ (x 1)) ↔ (x 0).Mem (x 1)
  obtain ⟨f, hf⟩ := MUlt.mk_surjective (x 0)
  obtain ⟨g, hg⟩ := MUlt.mk_surjective (x 1)
  rw [← hf, ← hg, hF, hF]
  exact (UltStar.mk_mem_iff hW).trans ((hM f g).symm.trans (MUlt.mk_mem_iff hu).symm)

end DerivedModel
