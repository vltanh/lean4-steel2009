module

public import DerivedModel.Section5.TreeProductionForcing
public import SetModel.Reflection.SymmetricLevel
public import SetModel.SetTheory.Hessenberg
public import SetModel.UniversallyBaire.MissedNames
public import SetModel.UniversallyBaire.SmallExtensionMeasures

/-!
# Elementary embeddings that fix `H_κ`

`HullEmb n κ M σ` lists the hypotheses of Lemma 5.1 of J. R. Steel, *The derived model theorem*, on the
transitive set `M` and the `Σ_{n+5}`-elementary embedding `σ : M → V` with critical point above `κ`.

* `HullEmb.fix`: the embedding fixes the elements of `H_κ`.
* `HullEmb.mem_of_subset`: the subsets of a set `S ∈ M` of size less than `κ` belong to `M`.
* `HullEmb.exists_name`: for `κ > ω` and a poset with conditions in `H_κ`, each real of `V[G]` has a name
  in `M`.
* `HullEmb.val_app`, `HullEmb.rIn_iff`: let `G` be generic on a poset of `M` with conditions in `H_κ`.
  A name of a real in `M` and its image have the same value, and `M[G] ⊨ φ(x, b)` if and only if
  `V[G] ⊨ φ(x, σ(b))`, for a real `x ∈ M[G]` and a `Σ_n` formula `φ`.
* `HullEmb.map_iff`: elementary maps between models of ZFC preserve this property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

/-- `M` is a transitive set with `H_κ ∪ {κ} ⊆ M`, and `σ : M → V` is a `Σ_{n+5}`-elementary embedding with
critical point above the cardinal `κ`. -/
structure HullEmb {V : Type u} [L.Structure V] [IsZF V] (n : ℕ) (κ M σ : V) : Prop where
  card : IsCard κ
  trans : IsTrans M
  mem : κ ∈ M
  hk : ∀ x, InHk κ x → x ∈ M
  elem : SigmaElem (n + 5) M σ
  ord : ∀ α, IsOrd α → α ⊆ κ → app σ α = α

theorem D1.isInj {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g)
    (hh : S1T h) : D1 fun A c => IsInj (f A c) (g A c) (h A c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  have hf2 := hf1.comp_init
  exact (show D1 fun A c => IsFunc (f A c) (g A c) (h A c) ∧ ∀ a, a ∈ g A c → ∀ b, b ∈ g A c →
    app (f A c) a = app (f A c) b → a = b by prove_s1).congr fun A c => and_congr_right fun _ =>
      ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine DerivedModel.D1.isInj ?_ ?_ ?_)

theorem S1T.prod {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    S1T fun A c => prod (f A c) (g A c) := by
  have hg1 := hg.comp_init
  refine (show S1T fun A c => sUnion (repl (f A c) fun a => repl (g A c) fun b => opair a b) by
    prove_s1).congr fun A c => SetModel.ext fun z => ?_
  rw [mem_sUnion, mem_prod]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨_, (mem_repl).2 ⟨a, ha, rfl⟩, (mem_repl).2 ⟨b, hb, rfl⟩⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
    obtain ⟨b, hb, rfl⟩ := (mem_repl).1 hz
    exact ⟨a, b, ha, hb, rfl⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine DerivedModel.S1T.prod ?_ ?_)

section Sigma

variable {V : Type u} [L.Structure V] [IsZF V] {n m : ℕ} {M σ : V}

/-- A witness for a `Σ₁` relation at the images can be found in the domain. -/
theorem SigmaElem.exists_mem (h : SigmaElem n M σ) (hn : 1 ≤ n) (hM : IsTrans M)
    {P : ∀ A : ZModel.{u}, (Fin (m + 1) → A) → Prop} (hP : S1 P) {c : Fin m → V}
    (hc : ∀ i, c i ∈ M) (h1 : ∃ y, P ⟨V⟩ (Fin.snoc (fun i => app σ (c i)) y : Fin (m + 1) → V)) :
    ∃ y, y ∈ M ∧ P ⟨V⟩ (Fin.snoc c y : Fin (m + 1) → V) := by
  obtain ⟨φ, hφ, h2, h3, -⟩ := hP.exists_rIn
  obtain ⟨y, h1⟩ := h1
  have h4 : (∃' φ).Realize Empty.elim fun i => app σ (c i) := by
    rw [BoundedFormula.realize_ex]; exact ⟨y, (h2 ⟨V⟩ _).1 h1⟩
  obtain ⟨y, hy, h5⟩ := rIn_ex.1 ((h.sigma1 hn hφ.ex hc).2 h4)
  exact ⟨y, hy, h3 ⟨V⟩ M _ hM (Fin.lastCases (by simpa using hy) fun i => by simpa using hc i) h5⟩

/-- A subset of a set whose elements are fixed is fixed, up to elements outside that set. -/
theorem SigmaElem.mem_app_iff (h : SigmaElem n M σ) {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    app σ x ∈ app σ y ↔ x ∈ y := by
  have h1 := (h.of_le (Nat.zero_le n)).2 (Term.var (Sum.inr 0) ∈' Term.var (Sum.inr 1) :
    L.BoundedFormula Empty 2) (.zero (.mem _ _)) ![x, y] fun i => by fin_cases i <;> assumption
  rw [realize_memF] at h1
  exact h1.symm

theorem SigmaElem.inj (h : SigmaElem n M σ) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (h1 : app σ x = app σ y) : x = y := by
  have h2 := (h.of_le (Nat.zero_le n)).2 (Term.var (Sum.inr 0) =' Term.var (Sum.inr 1) :
    L.BoundedFormula Empty 2) (.zero (.equal _ _)) ![x, y] fun i => by fin_cases i <;> assumption
  exact h2.2 h1

end Sigma

namespace HullEmb

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {κ M σ : V} (h : HullEmb n κ M σ)

include h

theorem app_κ : app σ κ = κ := h.ord κ h.card.1 (Subset.refl _)

theorem omega_mem : (omega : V) ∈ M :=
  (h.elem.s1t (by omega) h.trans (f := fun _ (_ : Fin 0 → _) => omega) .omega (c := ![])
    fun i => i.elim0).1

/-- An element of `M` of size less than `κ` has an injection in `M` into an element of `κ`. -/
theorem exists_inj {x : V} (hx : x ∈ M) (hs : SizeLt x κ) :
    ∃ f α, f ∈ M ∧ α ∈ κ ∧ IsInj f x α := by
  obtain ⟨f, hf, h1⟩ := h.elem.exists_mem (by omega) h.trans (m := 2)
    (P := fun _ c => (∃ α, α ∈ c 1 ∧ IsInj (c 2) (c 0) α) ∨ IsInj (c 2) (c 1) (c 0))
      (D1.pos (by prove_s1)) (c := ![x, κ]) (fun i => by fin_cases i; exacts [hx, h.mem]) (by
    suffices h1 : ∃ f, (∃ α, α ∈ app σ κ ∧ IsInj f (app σ x) α) ∨ IsInj f (app σ κ) (app σ x) from h1
    rw [h.app_κ]
    by_cases h1 : SizeLt (app σ x) κ
    · obtain ⟨α, hα, f, hf⟩ := h1
      exact ⟨f, .inl ⟨α, hα, hf⟩⟩
    · obtain ⟨f, hf⟩ := not_not.1 fun h2 => h1 (h.card.sizeLt_iff.2 h2)
      exact ⟨f, .inr hf⟩)
  rcases h1 with ⟨α, hα, h1⟩ | h1
  · exact ⟨f, α, hf, hα, h1⟩
  · exact (h.card.sizeLt_iff.1 hs ⟨f, h1⟩).elim

/-- The embedding fixes the elements of `H_κ`. -/
theorem fix {x : V} (hx : InHk κ x) : app σ x = x := by
  refine mem_induction (P := fun x => InHk κ x → app σ x = x) (by unfold InHk; prove_def)
    (fun x ih hx => ?_) x hx
  have hxM := h.hk x hx
  have hy : ∀ y, y ∈ x → y ∈ M ∧ app σ y = y := fun y hy =>
    ⟨h.trans _ hxM y hy, ih y hy (.mono (leC_of_subset (tc_mono (subset_tc x y hy))) hx)⟩
  obtain ⟨f, α, hf, hα, hfi⟩ := h.exists_inj hxM (.mono (leC_of_subset (subset_tc x)) hx)
  have hκO := h.card.1
  have hfix : ∀ ξ, ξ ∈ κ → ξ ∈ M ∧ app σ ξ = ξ := fun ξ hξ =>
    ⟨h.trans _ h.mem ξ hξ, h.ord ξ (hκO.mem hξ) (hκO.1 ξ hξ)⟩
  obtain ⟨hαM, hα'⟩ := hfix α hα
  have h1 : IsInj (app σ f) (app σ x) α := by
    have h2 := (h.elem.d1 (by omega) h.trans (P := fun _ c => IsInj (c 0) (c 1) (c 2)) (by prove_s1)
      (c := ![f, x, α]) fun i => by fin_cases i; exacts [hf, hxM, hαM]).2 hfi
    change IsInj (app σ f) (app σ x) (app σ α) at h2
    rwa [hα'] at h2
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · have hξ := h1.1.app_mem hz
    obtain ⟨hξM, hξ'⟩ := hfix _ (hκO.trans hξ hα)
    obtain ⟨y, hyx, h2⟩ := (h.elem.d1 (by omega) h.trans
      (P := fun _ c => ∃ y, y ∈ c 1 ∧ app (c 0) y = c 2) (by prove_s1)
      (c := ![f, x, app (app σ f) z]) fun i => by fin_cases i; exacts [hf, hxM, hξM]).1
        ⟨z, hz, hξ'.symm⟩
    have h3 : app (app σ f) (app σ y) = app σ (app (app σ f) z) :=
      (h.elem.d1 (by omega) h.trans (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_s1)
        (c := ![f, y, app (app σ f) z]) fun i => by
          fin_cases i; exacts [hf, (hy y hyx).1, hξM]).2 h2
    rw [hξ', (hy y hyx).2] at h3
    have h4 : y ∈ app σ x := by
      have := (h.elem.mem_app_iff (hy y hyx).1 hxM).2 hyx
      rwa [(hy y hyx).2] at this
    exact h1.2 _ _ hz h4 h3.symm ▸ hyx
  · have := (h.elem.mem_app_iff (hy z hz).1 hxM).2 hz
    rwa [(hy z hz).2] at this

/-- The members of a member of `H_κ` belong to `M` and are fixed. -/
theorem fix_mem {x y : V} (hx : InHk κ x) (hy : y ∈ x) : y ∈ M ∧ app σ y = y := by
  have h1 : InHk κ y := .mono (leC_of_subset (tc_mono (subset_tc x y hy))) hx
  exact ⟨h.hk y h1, h.fix h1⟩

/-- The subsets of a set in `M` of size less than `κ` belong to `M`. -/
theorem mem_of_subset {S D : V} (hS : S ∈ M) (hs : SizeLt S κ) (hD : D ⊆ S) : D ∈ M := by
  obtain ⟨f, α, hf, hα, hfi⟩ := h.exists_inj hS hs
  -- the image of `D` is a subset of `α`
  let E : V := repl D (app f)
  have hE : E ⊆ α := fun ξ hξ => by
    obtain ⟨z, hz, rfl⟩ := (mem_repl).1 hξ
    exact hfi.1.app_mem (hD z hz)
  have hEM : E ∈ M := h.hk E ⟨α, hα, leC_of_subset (tc_subset (h.card.1.mem hα).1 hE)⟩
  have h1 := (h.elem.s1t (by omega) h.trans (f := fun _ c => sep (c 0) fun z => app (c 1) z ∈ c 2)
    (by prove_s1) (c := ![S, f, E]) fun i => by fin_cases i; exacts [hS, hf, hEM]).1
  have h2 : sep S (fun z => app f z ∈ E) = D := SetModel.ext fun z => by
    rw [mem_sep]
    constructor
    · rintro ⟨hz, h3⟩
      obtain ⟨w, hw, h4⟩ := (mem_repl).1 h3
      exact hfi.2 _ _ hz (hD w hw) h4 ▸ hw
    · exact fun hz => ⟨hD z hz, (mem_repl).2 ⟨z, hz, rfl⟩⟩
  change sep S (fun z => app f z ∈ E) ∈ M at h1
  rwa [h2] at h1

theorem app_opair {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    opair x y ∈ M ∧ app σ (opair x y) = opair (app σ x) (app σ y) :=
  h.elem.s1t (by omega) h.trans (f := fun _ c => opair (c 0) (c 1)) (by prove_s1) (c := ![x, y])
    fun i => by fin_cases i; exacts [hx, hy]

theorem app_chk {x : V} (hx : x ∈ M) : chk x ∈ M ∧ app σ (chk x) = chk (app σ x) :=
  h.elem.s1t (by omega) h.trans (f := fun _ c => chk (c 0)) (by prove_s1) (c := ![x])
    fun i => by fin_cases i; exact hx

theorem app_prod {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    prod x y ∈ M ∧ app σ (prod x y) = prod (app σ x) (app σ y) :=
  h.elem.s1t (by omega) h.trans (f := fun _ c => prod (c 0) (c 1)) (by prove_s1) (c := ![x, y])
    fun i => by fin_cases i; exacts [hx, hy]

/-- The natural numbers belong to `M` and are fixed. -/
theorem app_nat {k : V} (hk : k ∈ (omega : V)) : k ∈ M ∧ app σ k = k := by
  refine omega_induction (P := fun k => k ∈ M ∧ app σ k = k) (by prove_def) ?_ (fun k _ ih => ?_) hk
  · have h1 := h.elem.s1t (by omega) h.trans (f := fun _ (_ : Fin 0 → _) => ∅) .empty (c := ![])
      fun i => i.elim0
    exact h1
  · have h1 := h.elem.s1t (by omega) h.trans (f := fun _ c => succ (c 0)) (by prove_s1) (c := ![k])
      fun i => by fin_cases i; exact ih.1
    exact ⟨h1.1, h1.2.trans (congrArg succ ih.2)⟩

theorem app_omega : app σ omega = omega :=
  (h.elem.s1t (by omega) h.trans (f := fun _ (_ : Fin 0 → _) => omega) .omega (c := ![])
    fun i => i.elim0).2

section Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ) (hP : InHk κ ℙ.P)

include hP

/-- **Names of reals.** For `κ > ω`, each real of `V[G]` has a name in `M`. -/
theorem exists_name (hκ : omega ∈ κ) {x : G.Ext} (hx : x ∈ Rl G.Ext) :
    ∃ τ, τ ∈ M ∧ x = G.val τ := by
  have hxf := mem_Rl.1 hx
  obtain ⟨τ, hτ, rfl⟩ := G.exists_sel_eq (X := prod omega omega) (x := x) (by
    rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact hxf.1)
  have hω := h.omega_mem
  have hPM := h.hk _ hP
  have hS := (h.app_prod (h.app_prod hω hω).1 hPM).1
  have hκO := h.card.1
  have hs : SizeLt (prod (prod omega omega) ℙ.P) κ := by
    obtain ⟨α, hα, h1⟩ := hP
    have h2 : IsOrd (α ∪ omega) := (hκO.mem hα).union isOrd_omega
    have h3 := square_leC_ord h2 fun x hx => mem_union.2 (.inr hx)
    have h4 : ℙ.P ≼ᶜ α ∪ omega := (leC_of_subset (subset_tc _)).trans (h1.trans
      (leC_of_subset fun x hx => mem_union.2 (.inl hx)))
    have h5 : (omega : V) ≼ᶜ α ∪ omega := leC_of_subset fun x hx => mem_union.2 (.inr hx)
    exact ⟨α ∪ omega, hκO.union_mem hα hκ, ((prod_leC ((prod_leC h5 h5).trans h3) h4).trans h3)⟩
  have hτM := h.mem_of_subset hS hs hτ
  refine ⟨selN τ, ?_, rfl⟩
  have h1 : nm (repl τ fun z => opair (chk (pfst z)) (psnd z)) ∈ M :=
    (h.elem.s1t (by omega) h.trans (f := fun _ c => nm (repl (c 0) fun z => opair (chk (pfst z))
      (psnd z))) (by prove_s1) (c := ![τ]) fun i => by fin_cases i; exact hτM).1
  rwa [selN, show sep τ (fun z => ∃ a, ∃ b, z = opair a b) = τ from SetModel.ext fun z => by
    rw [mem_sep]
    exact and_iff_left_of_imp fun hz => by
      obtain ⟨a, b, -, -, h2⟩ := mem_prod.1 (hτ z hz); exact ⟨a, b, h2⟩]

variable (hR : ℙ.R ∈ M)

include hR

/-- The lift of the embedding, for a poset with conditions in `H_κ`. -/
theorem lift {k m : ℕ} {φ : L.BoundedFormula Empty m} (hφ : IsSigmaF k φ) (hk : k ≤ n + 4)
    {v : Fin m → V} (hv : ∀ i, v i ∈ M) : RIn (G.sExt M) φ (fun i => G.val (v i)) ↔
      φ.Realize Empty.elim fun i => G.val (app σ (v i)) :=
  h.elem.lift h.trans G (h.hk _ hP) hR (h.fix hP) (by
    funext p q
    refine propext (and_congr_right fun hp => and_congr_right fun hq => ?_)
    obtain ⟨hpM, hp⟩ := h.fix_mem hP hp
    obtain ⟨hqM, hq⟩ := h.fix_mem hP hq
    obtain ⟨h1, h2⟩ := h.app_opair hpM hqM
    rw [← h.elem.mem_app_iff h1 hR, h2, hp, hq]) (fun p hp => (h.fix_mem hP hp).2) hφ (by omega) hv

/-- A name of a real in `M` and its image have the same value. -/
theorem val_app {τ : V} (hτ : τ ∈ M) (hx : G.val τ ∈ Rl G.Ext) : G.val (app σ τ) = G.val τ := by
  have hω := h.omega_mem
  have hω2 := h.app_prod hω hω
  have hω3 := h.app_chk hω2.1
  rw [hω2.2, h.app_omega] at hω3
  have h1 : ∀ x, x ∈ G.val τ → x ∈ G.chkEmb (prod omega omega) := fun x h2 => by
    rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact (mem_Rl.1 hx).1 x h2
  have h2 : ∀ x, x ∈ G.val (app σ τ) → x ∈ G.chkEmb (prod omega omega) := by
    obtain ⟨φ, hφ, h3⟩ := D0.subset.{u} (n := 2) (f := fun _ c => c 0) (g := fun _ c => c 1)
      ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩
    have h4 := h.lift G hP hR (.zero hφ) (by omega) (v := ![τ, chk (prod omega omega)])
      fun i => by fin_cases i; exacts [hτ, hω3.1]
    rw [rIn_iff_of_delta0 (h.elem.isTrans_sExt (by omega) h.trans G) hφ fun i =>
      G.mem_sExt.2 ⟨_, by fin_cases i; exacts [hτ, hω3.1], rfl⟩] at h4
    have h5 := (h3 ⟨G.Ext⟩ _).2 (h4.1 ((h3 ⟨G.Ext⟩ _).1 h1))
    change ∀ x, x ∈ G.val (app σ τ) → x ∈ G.val (app σ (chk (prod omega omega))) at h5
    rwa [hω3.2] at h5
  -- the two values have the same elements among the pairs of natural numbers
  have h3 : ∀ z, z ∈ prod omega (omega : V) → (G.chkEmb z ∈ G.val τ ↔ G.chkEmb z ∈ G.val (app σ τ)) :=
      fun z hz => by
    obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 hz
    obtain ⟨h4, h5⟩ := h.app_opair (h.app_nat hk).1 (h.app_nat hm).1
    rw [(h.app_nat hk).2, (h.app_nat hm).2] at h5
    obtain ⟨h6, h7⟩ := h.app_chk h4
    rw [h5] at h7
    have h8 := h.lift G hP hR (φ := (Term.var (Sum.inr 0) ∈' Term.var (Sum.inr 1) :
      L.BoundedFormula Empty 2)) (.zero (.mem _ _)) (by omega) (v := ![chk (opair k m), τ])
        fun i => by fin_cases i; exacts [h6, hτ]
    rw [realize_memF] at h8
    change G.val (chk (opair k m)) ∈ G.val τ ↔ G.val (app σ (chk (opair k m))) ∈ G.val (app σ τ) at h8
    rwa [h7] at h8
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := G.chkEmb.mem_map.1 (h2 z hz)
    exact (h3 w hw).2 hz
  · obtain ⟨w, hw, rfl⟩ := G.chkEmb.mem_map.1 (h1 z hz)
    exact (h3 w hw).1 hz

/-- **The truth in `M[G]` and in `V[G]`.** -/
theorem rIn_iff {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ) {τ b : V} (hτ : τ ∈ M)
    (hx : G.val τ ∈ Rl G.Ext) (hb : b ∈ M) : RIn (G.sExt M) φ ![G.val τ, G.chkEmb b] ↔
      HoldsAt φ (G.val τ) (G.chkEmb (app σ b)) := by
  obtain ⟨h1, h2⟩ := h.app_chk hb
  have h3 := h.lift G hP hR hφ (by omega) (v := ![τ, chk b])
    fun i => by fin_cases i; exacts [hτ, h1]
  have h4 : (fun i => G.val ((![τ, chk b] : Fin 2 → V) i)) = ![G.val τ, G.chkEmb b] := by
    funext i; fin_cases i <;> rfl
  have h5 : (fun i => G.val (app σ ((![τ, chk b] : Fin 2 → V) i))) =
      ![G.val τ, G.chkEmb (app σ b)] := by
    funext i; fin_cases i
    · exact h.val_app G hP hR hτ hx
    · exact congrArg G.val h2
  rwa [h4, h5] at h3

end Generic

end HullEmb

/-! ### Elementary maps -/

/-- A quantifier over the tuples of a fixed length is definable. -/
theorem UP.all_tuple {m : ℕ} : ∀ {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin (m + k) → A) → Prop}, UP P →
    UP fun A (c : Fin m → A) => ∀ w : Fin k → A, P A (Fin.append c w)
  | 0, P, h => h.congr fun A c => by
      have h1 : ∀ w : Fin 0 → A, Fin.append c w = c := fun w => by
        funext i; exact Fin.append_left c w i
      exact ⟨fun h => h1 Fin.elim0 ▸ h Fin.elim0, fun h w => (h1 w).symm ▸ h⟩
  | k + 1, P, h => (UP.all_tuple (k := k) (P := fun A c => ∀ x, P A (Fin.snoc c x))
      (UP.all (P := fun A c x => P A (Fin.snoc c x)) (h.congr fun A c => by
        rw [Fin.snoc_init_self]))).congr fun A c => by
      constructor
      · intro h w x
        rw [← Fin.append_snoc]; exact h _
      · intro h w
        rw [← Fin.snoc_init_self w, Fin.append_snoc]
        exact h (Fin.init w) (w (Fin.last k))

/-- One clause of the elementarity of `σ`. -/
theorem UP.sigmaElem_clause {k : ℕ} (φ : L.BoundedFormula Empty k) :
    UP fun (A : ZModel.{u}) (c : Fin 2 → A) => ∀ w : Fin k → A, (∀ i, w i ∈ c 0) →
      (RIn (c 0) φ w ↔ φ.Realize Empty.elim fun i => app (c 1) (w i)) := by
  have h1 : ∀ i : Fin k, UT fun (A : ZModel.{u}) (d : Fin (2 + k) → A) => d (Fin.natAdd 2 i) :=
    fun i => .var _
  have h2 : ∀ i : Fin k, UT fun (A : ZModel.{u}) (d : Fin (2 + k) → A) =>
      app (d (Fin.castAdd k 1)) (d (Fin.natAdd 2 i)) := fun i => .app (.var _) (h1 i)
  have h3 : UP fun (A : ZModel.{u}) (d : Fin (2 + k) → A) =>
      φ.Realize Empty.elim fun i => app (d (Fin.castAdd k 1)) (d (Fin.natAdd 2 i)) :=
    UP.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩ h2
  refine (UP.all_tuple ((UP.forall_fin fun i => UP.mem (h1 i) (.var (Fin.castAdd k 0))).imp
    ((UP.rIn φ (.var (Fin.castAdd k 0)) h1).iff h3))).congr fun A c => forall_congr' fun w => ?_
  simp only [Fin.append_left, Fin.append_right]

/-- Elementary maps between models of ZFC preserve the hypotheses on `M` and `σ`. -/
theorem HullEmb.map_iff {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B]
    (e : A ↪ₑ[L] B) {n : ℕ} {κ M σ : A} : HullEmb n (e κ) (e M) (e σ) ↔ HullEmb n κ M σ := by
  have h1 := UP.map_iff (P := fun _ c => IsCard (c 0) ∧ IsTrans (c 1) ∧ c 0 ∈ c 1 ∧
    (∀ x, InHk (c 0) x → x ∈ c 1) ∧ IsFn (c 2) (c 1) ∧
      ∀ α, IsOrd α → α ⊆ c 0 → app (c 2) α = α) (by unfold InHk; prove_up) e ![κ, M, σ]
  have h2 : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), (∀ w : Fin k → B, (∀ i, w i ∈ e M) →
      (RIn (e M) φ w ↔ φ.Realize Empty.elim fun i => app (e σ) (w i))) ↔
        ∀ w : Fin k → A, (∀ i, w i ∈ M) →
          (RIn M φ w ↔ φ.Realize Empty.elim fun i => app σ (w i)) := fun φ =>
    UP.map_iff (UP.sigmaElem_clause φ) e ![M, σ]
  constructor
  · intro h
    obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h1.1 ⟨h.card, h.trans, h.mem, h.hk, h.elem.1, h.ord⟩
    exact ⟨h3, h4, h5, h6, ⟨h7, fun φ hφ => (h2 φ).1 (h.elem.2 φ hφ)⟩, h8⟩
  · intro h
    obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h1.2 ⟨h.card, h.trans, h.mem, h.hk, h.elem.1, h.ord⟩
    exact ⟨h3, h4, h5, h6, ⟨h7, fun φ hφ => (h2 φ).2 (h.elem.2 φ hφ)⟩, h8⟩

end DerivedModel
