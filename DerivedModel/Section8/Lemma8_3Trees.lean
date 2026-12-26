module

public import DerivedModel.Section8.Lemma8_3Levels
public import DerivedModel.Section5.LeftmostScale
public import SetModel.Suslin.SecondPeriodicity

/-!
# Trees, amalgamations and leftmost branches in `Σ₁` form

* `InProj T Y x`: the real `x` is in the projection of the tree `T` on `ω × Y`, for an ordinal `Y`.
  This is a `Δ₁` relation (`D1.inProj`): outside the projection some function decreases along the
  tree over `x` (`notMem_proj_iff_exists_rank`).
* `amalg l F`: the amalgamation of the trees `F(i)` on `ω × l`, for `i ∈ l`. Its projection is the
  union of the projections (`mem_proj_amalg`).
* `trT_treeSc`: the part below `γ` of a tree with bounds (`treeSc`) is the tree with bounds of the
  part.
* `CmpLe T l m x y`, `CmpLt T l m x y`: the relations `x ≤* y` and `x <* y` of the norms of the
  leftmost branches of `T`, in terms of the projections of parts of `T` (`cmpLe_iff`, `cmpLt_iff`).
  They are `Δ₁` relations (`D1.cmpLe`, `D1.cmpLt`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Rel

variable {V : Type u} [L.Structure V] [IsZF V] {T Y x t : V}

/-- `T` is a tree on `ω × Y`, for an ordinal `Y`, and the real `x` is in the projection of `T`. -/
def InProj (T Y x : V) : Prop := IsOrd Y ∧ IsTreeOn T Y ∧ x ∈ proj T Y

/-- The definition of a tree with bounded quantifiers. -/
theorem isTreeOn_iff_finSeq : IsTreeOn T Y ↔
    (∀ z, z ∈ T → ∃ s, s ∈ FinSeq (omega : V) ∧ ∃ t, t ∈ FinSeq Y ∧ dom s = dom t ∧ z = opair s t) ∧
      ∀ s, s ∈ FinSeq (omega : V) → ∀ t, t ∈ FinSeq Y → ∀ n, n ∈ (omega : V) → opair s t ∈ T →
        opair (rst s n) (rst t n) ∈ T := by
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun s _ t _ n hn hst => h.2 s t n hst hn⟩
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := h.1 z hz
    exact ⟨s, mem_FinSeq.2 ⟨n, hn, hs⟩, t, mem_FinSeq.2 ⟨n, hn, ht⟩,
      hs.dom_eq.trans ht.dom_eq.symm, rfl⟩
  · rintro ⟨h1, h2⟩
    have h3 : ∀ z, z ∈ T → ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t, IsFunc s n omega ∧ IsFunc t n Y ∧
      z = opair s t :=
      fun z hz => by
        obtain ⟨s, hs, t, ht, h, rfl⟩ := h1 z hz
        obtain ⟨h4, h5⟩ := mem_FinSeq_dom hs
        obtain ⟨h6, h7⟩ := mem_FinSeq_dom ht
        exact ⟨_, h4, s, t, h5, h ▸ h7, rfl⟩
    refine ⟨h3, fun s t n hst hn => ?_⟩
    obtain ⟨k, hk, s', t', hs, ht, h4⟩ := h3 _ hst
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
    exact h2 s (mem_FinSeq.2 ⟨k, hk, hs⟩) t (mem_FinSeq.2 ⟨k, hk, ht⟩) n hn hst

/-- A real is outside the projection of a tree on `ω × Y`, for an ordinal `Y`, if and only if some
function decreases along the tree over the real. -/
theorem notMem_proj_iff_exists_rank (hY : IsOrd Y) (hT : IsTreeOn T Y) (hx : x ∈ Rl V) :
    x ∉ proj T Y ↔ ∃ r : V, ∀ t, t ∈ FinSeq Y → ∀ k, k ∈ dom t → opair (rst x (dom t)) t ∈ T →
      app r t ∈ app r (rst t k) := by
  constructor
  · intro h
    have h1 := isWfT_trR hY hT hx h
    obtain ⟨c, hc⟩ := exists_collapse (S := FinSeq Y) (R := fun t' t => opair t' t ∈ trR T Y x)
      (by prove_def) h1.2
    refine ⟨c, fun t ht k hk h2 => ?_⟩
    obtain ⟨hd, htf⟩ := mem_FinSeq_dom ht
    have hkω := mem_omega_subset hd k hk
    have h3 := htf.rst ((isOrd_of_mem_omega hd).1 _ hk)
    have hkF : rst t k ∈ FinSeq Y := mem_FinSeq.2 ⟨k, hkω, h3⟩
    refine (hc _ hkF _).2 ⟨t, ht, opair_mem_trR.2 ⟨⟨ht, hkF⟩, ?_, ?_, h2⟩, rfl⟩
    · rwa [h3.dom_eq]
    · rw [h3.dom_eq]
  · rintro ⟨r, hr⟩ h
    obtain ⟨-, b, hb⟩ := mem_proj.1 h
    refine not_descending (c := r) (f := lam omega fun n => rst b n) fun n hn => ?_
    have hn' := succ_mem_omega hn
    have h1 := hb.1.rst (mem_omega_subset hn')
    rw [app_lam hn, app_lam hn']
    have h2 := hr _ (mem_FinSeq.2 ⟨_, hn', h1⟩) n (h1.dom_eq.symm ▸ mem_succ.2 (.inr rfl))
      (by rw [h1.dom_eq]; exact hb.2 _ hn')
    rwa [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h2

end Rel

/-! ### `Σ₁` definitions of trees -/

section S1

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem _root_.SetModel.D1.isTreeOn (hf : S1T f) (hg : S1T g) : D1 fun A c =>
    IsTreeOn (f A c) (g A c) := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin 2 → A) => IsTreeOn (c 0) (c 1) :=
    D1.congr (by prove_s1) fun A c => isTreeOn_iff_finSeq
  exact h.comp (θ := ![f, g]) fun i => by fin_cases i <;> assumption

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.isTreeOn ?_ ?_)

/-- Membership in the projection of a tree on `ω × Y`, for ordinals `Y`, is a `Δ₁` relation. -/
theorem _root_.SetModel.D1.inProj (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    D1 fun A c => InProj (f A c) (g A c) (h A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 3 → A) => InProj (c 0) (c 1) (c 2) := by
    have h0 : D1 fun (A : ZModel.{u}) (c : Fin 3 → A) =>
        IsOrd (c 1) ∧ IsTreeOn (c 0) (c 1) ∧ IsFunc (c 2) (omega : A) omega := by prove_s1
    constructor
    · have h1 : S1 fun (A : ZModel.{u}) (c : Fin 3 → A) => ∃ y, IsFunc y (omega : A) (c 1) ∧
          ∀ n, n ∈ (omega : A) → opair (rst (c 2) n) (rst y n) ∈ c 0 :=
        .ex (P := fun A (c : Fin 3 → A) y => IsFunc y (omega : A) (c 1) ∧
          ∀ n, n ∈ (omega : A) → opair (rst (c 2) n) (rst y n) ∈ c 0) (D1.pos (by prove_s1))
      refine (h0.pos.and h1).congr fun A c => ?_
      rw [InProj, mem_proj]
      simp only [IsBranch]; tauto
    · have h1 : S1 fun (A : ZModel.{u}) (c : Fin 3 → A) => ∃ r : A, ∀ t, t ∈ FinSeq (c 1) →
        ∀ k, k ∈ dom t →
          opair (rst (c 2) (dom t)) t ∈ c 0 → app r t ∈ app r (rst t k) :=
        .ex (P := fun A (c : Fin 3 → A) r => ∀ t, t ∈ FinSeq (c 1) → ∀ k, k ∈ dom t →
          opair (rst (c 2) (dom t)) t ∈ c 0 → app r t ∈ app r (rst t k)) (D1.pos (by prove_s1))
      refine (h0.neg.or (h0.pos.and h1)).congr fun A c => ?_
      by_cases h2 : IsOrd (c 1) ∧ IsTreeOn (c 0) (c 1) ∧ IsFunc (c 2) (omega : A) omega
      · rw [← notMem_proj_iff_exists_rank h2.1 h2.2.1 (mem_Rl.2 h2.2.2), InProj]; tauto
      · refine iff_of_true (fun h3 => h2 ⟨h3.1, h3.2.1, (mem_proj.1 h3.2.2).1⟩) (.inl h2)
  exact h'.comp (θ := ![f, g, h]) fun i => by fin_cases i <;> assumption

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.inProj ?_ ?_ ?_)

theorem _root_.SetModel.S1T.prod' (hf : S1T f) (hg : S1T g) : S1T fun A c =>
    prod (f A c) (g A c) := by
  have h1 := hf.comp_init
  have h2 := hg.comp_init
  have h3 := h2.comp_init
  refine S1T.congr (f := fun A c => bigU (f A c) fun a => repl (g A c) fun b => opair a b)
    (by prove_s1)
    fun A c => SetModel.ext fun z => ?_
  rw [mem_prod, mem_bigU]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, ha, (mem_repl).2 ⟨b, hb, rfl⟩⟩
  · rintro ⟨a, ha, h⟩; obtain ⟨b, hb, rfl⟩ := (mem_repl).1 h; exact ⟨a, b, ha, hb, rfl⟩

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.prod' ?_ ?_)

/-- Substitution of `Σ₁` functions for the last three variables of a `Δ₁` relation. -/
theorem _root_.SetModel.D1.closed₃ {C : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A → Prop}
    (hC : D1 fun A (c : Fin (n + 3) → A) => C A (Fin.init (Fin.init (Fin.init c)))
      (Fin.init (Fin.init c) (Fin.last n)) (Fin.init c (Fin.last (n + 1)))
        (c (Fin.last (n + 2)))) {m : ℕ}
    (r : Fin n → Fin m) {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : S1T f) (hg : S1T g)
      (hh : S1T h) :
    D1 fun A c => C A (fun i => c (r i)) (f A c) (g A c) (h A c) := by
  let θ : Fin (n + 3) → ∀ A : ZModel.{u}, (Fin m → A) → A :=
    Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin m → A) → A)
      (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin m → A) → A)
        (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin m → A) → A) (fun i _ c => c (r i)) f) g) h
  have hθ : ∀ i, S1T (θ i) := Fin.lastCases (by simpa [θ] using hh)
    (Fin.lastCases (by simpa [θ] using hg)
    (Fin.lastCases (by simpa [θ] using hf) fun i => by simpa [θ] using S1T.var (r i)))
  exact (hC.comp hθ).congr fun A c => by simp [θ, Fin.init_def]

theorem _root_.SetModel.D1.dp₃ {C : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A → Prop}
    (hC : D1 fun A (c : Fin (n + 3) → A) => C A (Fin.init (Fin.init (Fin.init c)))
      (Fin.init (Fin.init c) (Fin.last n)) (Fin.init c (Fin.last (n + 1))) (c (Fin.last (n + 2))))
    (A : ZModel.{u}) (c : Fin n → A) : DP fun d : Fin 3 → A => C A c (d 0) (d 1) (d 2) := by
  let θ : Fin (n + 3) → (Fin 3 → A) → A :=
    Fin.snoc (α := fun _ => (Fin 3 → A) → A) (Fin.snoc (α := fun _ => (Fin 3 → A) → A)
      (Fin.snoc (α := fun _ => (Fin 3 → A) → A) (fun i _ => c i) fun d => d 0) fun d => d 1)
        fun d => d 2
  have hθ : ∀ i, DT (θ i) := Fin.lastCases (by simpa [θ] using DT.var _)
    (Fin.lastCases (by simpa [θ] using DT.var _) (Fin.lastCases (by simpa [θ] using DT.var _)
      fun i => by simpa [θ] using DT.const (c i)))
  refine Eq.mp (congrArg DP (funext fun d => ?_)) ((hC.pos.up.dp A).subst hθ)
  simp [θ, Fin.init_def]

/-- Trees of sequences whose initial segments satisfy a `Δ₁` condition. -/
theorem _root_.SetModel.S1T.iniTree {C : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A → Prop}
    (hf : S1T f)
    (hC : D1 fun A (c : Fin (n + 3) → A) => C A (Fin.init (Fin.init (Fin.init c)))
      (Fin.init (Fin.init c) (Fin.last n)) (Fin.init c (Fin.last (n + 1))) (c (Fin.last (n + 2)))) :
    S1T fun A c => iniTree (f A c) (C A c) := by
  have h1 := hf.comp_init
  have h2 := h1.comp_init
  have h3 := h2.comp_init
  have h4 : D1 fun A (c : Fin (n + 1 + 1 + 1 + 1) → A) =>
    C A (Fin.init (Fin.init (Fin.init (Fin.init c))))
      (c (Fin.last _)) (rst (Fin.init (Fin.init c) (Fin.last _)) (succ (c (Fin.last _))))
        (rst (Fin.init c (Fin.last _)) (succ (c (Fin.last _)))) :=
    hC.closed₃ (fun i => i.castSucc.castSucc.castSucc.castSucc) (.var _)
      (.rst (.var (Fin.castSucc (Fin.castSucc _))) (.succ (.var _)))
        (.rst (.var (Fin.castSucc _)) (.succ (.var _)))
  refine S1T.congr (f := fun A c => sep (prod (FinSeq (omega : A)) (FinSeq (f A c))) fun z =>
    ∃ s, s ∈ FinSeq (omega : A) ∧ ∃ t, t ∈ FinSeq (f A c) ∧ (z = opair s t ∧ dom s = dom t) ∧
      ∀ k, k ∈ dom t → C A c k (rst s (succ k)) (rst t (succ k))) (by prove_s1) fun A c =>
        SetModel.ext fun z => ?_
  have hC' : ∀ {m : ℕ} {f g h : (Fin m → A) → A}, DT f → DT g → DT h → DP fun d =>
    C A c (f d) (g d) (h d) :=
    fun hf hg hh => (hC.dp₃ A c).subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  rw [mem_iniTree (hC.dp₃ A c), mem_sep]
  constructor
  · rintro ⟨m, hm, s, t, hs, ht, rfl, h⟩
    have h5 := mem_FinSeq.2 ⟨m, hm, hs⟩
    have h6 := mem_FinSeq.2 ⟨m, hm, ht⟩
    exact ⟨opair_mem_prod.2 ⟨h5, h6⟩, s, h5, t, h6, ⟨rfl, hs.dom_eq.trans ht.dom_eq.symm⟩,
      fun k hk => h k (ht.dom_eq ▸ hk)⟩
  · rintro ⟨-, s, hs, t, ht, ⟨rfl, h5⟩, h⟩
    obtain ⟨h6, h7⟩ := mem_FinSeq_dom ht
    exact ⟨_, h6, s, t, h5 ▸ (mem_FinSeq_dom hs).2, h7, rfl, h⟩

end S1


/-! ### Amalgamation of trees -/

section Amalg

variable {V : Type u} [L.Structure V] [IsZF V] {l γ s t x R R' : V} {F F' : V → V}

theorem opair_mem_iniTree {Y : V} {C : V → V → V → Prop}
    (hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2)) :
    opair s t ∈ iniTree Y C ↔ (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq Y ∧ dom s = dom t) ∧
      ∀ k, k ∈ dom t → C k (rst s (succ k)) (rst t (succ k)) := by
  rw [mem_iniTree hC]
  constructor
  · rintro ⟨m, hm, s', t', hs, ht, h1, h⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨⟨mem_FinSeq.2 ⟨m, hm, hs⟩, mem_FinSeq.2 ⟨m, hm, ht⟩, hs.dom_eq.trans ht.dom_eq.symm⟩,
      fun k hk => h k (ht.dom_eq ▸ hk)⟩
  · rintro ⟨⟨hs, ht, h5⟩, h⟩
    obtain ⟨h6, h7⟩ := mem_FinSeq_dom ht
    exact ⟨_, h6, s, t, h5 ▸ (mem_FinSeq_dom hs).2, h7, rfl, h⟩

/-- **Amalgamation of trees.** The tree of the sequences `⟨i⟩ ⌢ t`, for `i ∈ l`, where `t` is a
sequence in the tree `F(i)`. -/
noncomputable def amalg (l : V) (F : V → V) : V :=
  iniTree l fun k s t => opair (rst s k) (lam k fun i => app t (succ i)) ∈ F (app t ∅)

theorem dp_amalg (hF : DT fun c : Fin 1 → V => F (c 0)) : DP fun c : Fin 3 → V =>
    opair (rst (c 1) (c 0)) (lam (c 0) fun i => app (c 2) (succ i)) ∈ F (app (c 2) ∅) := by
  have hF' : ∀ {m : ℕ} {g : (Fin m → V) → V}, DT g → DT fun c => F (g c) :=
    fun hg => hF.subst (t := fun _ => _) fun _ => hg
  prove_def

theorem isTreeOn_amalg (hF : DT fun c : Fin 1 → V => F (c 0)) : IsTreeOn (amalg l F) l :=
  isTreeOn_iniTree (dp_amalg hF)

/-- Removal of the first element of a finite sequence. -/
theorem lam_succ_mem_FinSeq {k Y : V} (ht : t ∈ FinSeq Y) (hk : k ∈ dom t) :
    app (rst t (succ k)) ∅ ∈ Y ∧ (lam k fun i => app (rst t (succ k)) (succ i)) ∈ FinSeq Y := by
  obtain ⟨hd, htf⟩ := mem_FinSeq_dom ht
  have hkω := mem_omega_subset hd k hk
  have h1 := htf.rst (succ_subset_of_mem hd hk)
  refine ⟨h1.app_mem (empty_mem_succ hkω), mem_FinSeq.2 ⟨k, hkω,
    (isFn_lam _).isFunc fun i hi => ?_⟩⟩
  rw [app_lam hi]
  exact h1.app_mem (((isOrd_of_mem_omega (succ_mem_omega (mem_omega_subset hkω i hi))).mem_succ_iff
    (isOrd_of_mem_omega hkω)).2 (succ_subset_of_mem hkω hi))

/-- The part of an amalgamation with sequences of elements of `γ` is an amalgamation. -/
theorem opair_mem_amalg_congr (hF : DT fun c : Fin 1 → V => F (c 0)) (hF' : DT fun c : Fin 1 →
    V => F' (c 0))
    (hγ : γ ⊆ l) (h : ∀ i, i ∈ γ → ∀ s t, t ∈ FinSeq γ → (opair s t ∈ F i ↔ opair s t ∈ F' i))
    (ht : t ∈ FinSeq γ) : opair s t ∈ amalg l F ↔ opair s t ∈ amalg γ F' := by
  rw [amalg, amalg, opair_mem_iniTree (dp_amalg hF), opair_mem_iniTree (dp_amalg hF')]
  refine and_congr (and_congr_right fun _ => and_congr_left fun _ =>
    iff_of_true (FinSeq_mono hγ _ ht) ht) (forall₂_congr fun k hk => ?_)
  obtain ⟨h1, h2⟩ := lam_succ_mem_FinSeq ht hk
  exact h _ h1 _ _ h2

/-- The part of a tree with bounds with sequences of elements of `γ` is a tree with bounds. -/
theorem trT_treeSc (hγ : γ ⊆ l) (h : ∀ s t, t ∈ FinSeq γ → (opair s t ∈ R ↔ opair s t ∈ R')) :
    trT (treeSc R l) γ = treeSc R' γ := by
  have hd : ∀ R : V, DP fun c : Fin 3 → V => (∀ i, i ∈ c 0 → app (c 2) (succ i) ∈ app (c 2) ∅) ∧
      opair (rst (c 1) (c 0)) (lam (c 0) fun i => app (c 2) (succ i)) ∈ R := fun R => by prove_def
  have key : ∀ s t, t ∈ FinSeq γ → (opair s t ∈ treeSc R l ↔ opair s t ∈ treeSc R' γ) :=
    fun s t ht => by
    rw [treeSc, treeSc, opair_mem_iniTree (hd R), opair_mem_iniTree (hd R')]
    refine and_congr (and_congr_right fun _ => and_congr_left fun _ =>
      iff_of_true (FinSeq_mono hγ _ ht) ht) (forall₂_congr fun k hk => and_congr_right fun _ => ?_)
    exact h _ _ (lam_succ_mem_FinSeq ht hk).2
  refine SetModel.ext fun z => ?_
  constructor
  · intro hz
    obtain ⟨m, hm, s, t, -, ht, rfl⟩ := (isTreeOn_trT (γ := γ) isTreeOn_treeSc).1 z hz
    exact (key s t (mem_FinSeq.2 ⟨m, hm, ht⟩)).1 (opair_mem_trT.1 hz).1
  · intro hz
    obtain ⟨m, hm, s, t, -, ht, rfl⟩ := (isTreeOn_treeSc (R := R') (δ := γ)).1 z hz
    have h1 := mem_FinSeq.2 ⟨m, hm, ht⟩
    exact opair_mem_trT.2 ⟨(key s t h1).2 hz, h1⟩

theorem isFunc_cns {i b : V} (hi : i ∈ l) (hb : IsFunc b omega l) : IsFunc (cns i b) omega l :=
  (isFn_lam _).isFunc fun k hk => by
    change app (cns i b) k ∈ l
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · rwa [app_cns_empty]
    · rw [app_cns_succ i b hj]; exact hb.app_mem hj

/-- The branches of an amalgamation. -/
theorem isBranch_amalg_iff (hF : DT fun c : Fin 1 → V => F (c 0)) {b : V}
    (hx : IsFunc x omega omega) :
    IsBranch (amalg l F) l x b ↔ IsFunc b omega l ∧
      ∀ k, k ∈ (omega : V) → opair (rst x k) (lam k fun i => app b (succ i)) ∈ F (app b ∅) := by
  rw [amalg, isBranch_iniTree_iff (dp_amalg hF) hx]
  refine and_congr_right fun hb => forall₂_congr fun k hk => ?_
  have h1 := mem_omega_subset (succ_mem_omega hk)
  have h2 : (lam k fun i => app (rst b (succ k)) (succ i)) = lam k fun i => app b (succ i) :=
    (isFn_lam _).ext (isFn_lam _) fun i hi => by
      rw [app_lam hi, app_lam hi, hb.app_rst h1 (((isOrd_of_mem_omega (succ_mem_omega
        (mem_omega_subset hk i hi))).mem_succ_iff (isOrd_of_mem_omega hk)).2
          (succ_subset_of_mem hk hi))]
  rw [rst_rst fun z hz => mem_succ.2 (.inl hz), h2, hb.app_rst h1 (empty_mem_succ hk)]

theorem rst_eq_lam {b k : V} (hb : IsFunc b omega l) (hk : k ∈ (omega : V)) :
    rst b k = lam k (app b) :=
  (hb.rst (mem_omega_subset hk)).isFn.ext (isFn_lam _) fun i hi => by
    rw [hb.app_rst (mem_omega_subset hk) hi, app_lam hi]

/-- A branch of the member `F(i)` of the family gives a branch of the amalgamation. -/
theorem _root_.SetModel.IsBranch.cns (hF : DT fun c : Fin 1 → V => F (c 0)) {i b : V}
    (hx : IsFunc x omega omega)
    (hi : i ∈ l) (hb : IsBranch (F i) l x b) : IsBranch (amalg l F) l x (cns i b) := by
  refine (isBranch_amalg_iff hF hx).2 ⟨isFunc_cns hi hb.1, fun k hk => ?_⟩
  rw [app_cns_empty, show (lam k fun j => app (SetModel.cns i b) (succ j)) = rst b k from ?_]
  · exact hb.2 k hk
  · rw [rst_eq_lam hb.1 hk]
    exact (isFn_lam _).ext (isFn_lam _) fun j hj => by
      rw [app_lam hj, app_lam hj, app_cns_succ i b (mem_omega_subset hk j hj)]

/-- A branch of an amalgamation gives a branch of a member of the family. -/
theorem _root_.SetModel.IsBranch.of_amalg (hF : DT fun c : Fin 1 → V => F (c 0)) {b : V}
    (hx : IsFunc x omega omega) (hb : IsBranch (amalg l F) l x b) : app b ∅ ∈ l ∧
      IsBranch (F (app b ∅)) l x (lam omega fun i => app b (succ i)) := by
  obtain ⟨h1, h2⟩ := (isBranch_amalg_iff hF hx).1 hb
  have h3 : IsFunc (lam omega fun i => app b (succ i)) omega l :=
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact h1.app_mem (succ_mem_omega hk)
  refine ⟨h1.app_mem empty_mem_omega, h3, fun k hk => ?_⟩
  rw [rst_eq_lam h3 hk, show lam k (app (lam omega fun i => app b (succ i))) = lam k fun i =>
    app b (succ i) from
    (isFn_lam _).ext (isFn_lam _) fun j hj => by
      rw [app_lam hj, app_lam hj, app_lam (mem_omega_subset hk j hj)] ]
  exact h2 k hk

/-- **The projection of an amalgamation is the union of the projections.** -/
theorem mem_proj_amalg (hF : DT fun c : Fin 1 → V => F (c 0)) :
    x ∈ proj (amalg l F) l ↔ ∃ i, i ∈ l ∧ x ∈ proj (F i) l := by
  constructor
  · intro h
    obtain ⟨hx, b, hb⟩ := mem_proj.1 h
    obtain ⟨h1, h2⟩ := hb.of_amalg hF hx
    exact ⟨_, h1, mem_proj.2 ⟨hx, _, h2⟩⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨hx, b, hb⟩ := mem_proj.1 h
    exact mem_proj.2 ⟨hx, _, hb.cns hF hx hi⟩

end Amalg

section S1

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem _root_.SetModel.S1T.amalg {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : S1T f)
    (hF : S1T fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) :
    S1T fun A c => amalg (f A c) (F A c) := by
  refine .iniTree (C := fun A c k s t => opair (rst s k) (lam k fun i => app t (succ i)) ∈ F A c
    (app t ∅)) hf ?_
  have h1 : S1T fun A (c : Fin (n + 3) → A) => F A (Fin.init (Fin.init (Fin.init c)))
    (app (c (Fin.last _)) ∅) :=
    hF.closed₁ (fun i => i.castSucc.castSucc.castSucc) (.app (.var _) .empty)
  prove_s1

theorem _root_.SetModel.S1T.treeSc (hf : S1T f) (hg : S1T g) : S1T fun A c =>
    treeSc (f A c) (g A c) := by
  refine .iniTree (C := fun A c k s t => (∀ i, i ∈ k → app t (succ i) ∈ app t ∅) ∧
    opair (rst s k) (lam k fun i => app t (succ i)) ∈ f A c) hg ?_
  have h1 := hf.comp_init.comp_init.comp_init
  prove_s1

end S1


/-! ### Comparison of leftmost branches -/

section Compare

variable {V : Type u} [L.Structure V] [IsZF V] {T l m u v x y b : V}

/-- The strict lexicographic order of sequences of ordinals of the same length. -/
def LexLt (u v : V) : Prop := ∃ k, k ∈ dom u ∧ rst u k = rst v k ∧ app u k ∈ app v k

/-- The part of the tree `T` on `ω × l` with the sequences that are compatible with `v`. -/
noncomputable def cmpT (T l v : V) : V := sep T fun z => ∀ s, s ∈ FinSeq (omega : V) →
    ∀ t, t ∈ FinSeq l →
  z = opair s t → ∀ i, i ∈ dom t → i ∈ dom v → app t i = app v i

theorem isTreeOn_cmpT (hT : IsTreeOn T l) : IsTreeOn (cmpT T l v) l := by
  refine ⟨fun z hz => hT.1 z ((mem_sep).1 hz).1, fun s t n h hn => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_sep).1 h
  obtain ⟨k, hk, hs, ht⟩ := hT.exists_of_mem h1
  refine (mem_sep).2 ⟨hT.2 s t n h1 hn, fun s' _ t' ht' he i hi hv => ?_⟩
  obtain ⟨-, rfl⟩ := opair_inj.1 he
  obtain ⟨z, hz⟩ := mem_dom.1 hi
  have h3 := (opair_mem_rst.1 hz).1
  have h4 := mem_dom.2 ⟨z, h3⟩
  rw [← h2 s (mem_FinSeq.2 ⟨k, hk, hs⟩) t (mem_FinSeq.2 ⟨k, hk, ht⟩) rfl i h4 hv]
  exact (((mem_FinSeq_dom ht').2.opair_mem_iff hi).1 hz).symm.trans
    ((ht.opair_mem_iff (ht.dom_eq ▸ h4)).1 h3)

/-- A branch of the part of the tree that is compatible with `v` is a branch through `v`. -/
theorem isBranch_cmpT_iff (hx : IsFunc x omega omega) (hv : v ∈ FinSeq l) :
    IsBranch (cmpT T l v) l x b ↔ IsBranch T l x b ∧ rst b (dom v) = v := by
  obtain ⟨hd, hvf⟩ := mem_FinSeq_dom hv
  constructor
  · intro h
    refine ⟨⟨h.1, fun n hn => ((mem_sep).1 (h.2 n hn)).1⟩, (h.1.rst (mem_omega_subset hd)).ext hvf
      fun i hi => ?_⟩
    have h1 := h.1.rst (mem_omega_subset hd)
    exact ((mem_sep).1 (h.2 _ hd)).2 _ (mem_FinSeq.2 ⟨_, hd, hx.rst (mem_omega_subset hd)⟩) _
      (mem_FinSeq.2 ⟨_, hd, h1⟩) rfl i (h1.dom_eq.symm ▸ hi) hi
  · rintro ⟨h, h1⟩
    refine ⟨h.1, fun n hn => (mem_sep).2 ⟨h.2 n hn, fun s _ t ht he i hi hiv => ?_⟩⟩
    obtain ⟨-, rfl⟩ := opair_inj.1 he
    have h2 := mem_omega_subset hn
    rw [(h.1.rst h2).dom_eq] at hi
    rw [h.1.app_rst h2 hi, ← h1, h.1.app_rst (mem_omega_subset hd) hiv]

/-- The rank of a sequence in the lexicographic order. -/
theorem wrk_mem_iff_lexLt (hl : IsOrd l) (hm : m ∈ (omega : V)) (hu : IsFunc u m l)
    (hv : IsFunc v m l) :
    app (wrk (kbR (memR l) l) (funcs m l)) u ∈ app (wrk (kbR (memR l) l) (funcs m l)) v ↔
      LexLt u v := by
  rw [(isWellOn_kbR_funcs hl hm).wrk_mem_iff (mem_funcs.2 hu) (mem_funcs.2 hv), opair_mem_kbR,
    and_iff_right (mem_FinSeq.2 ⟨m, hm, hu⟩), and_iff_right (mem_FinSeq.2 ⟨m, hm, hv⟩), KBLt,
      LexLt, hu.dom_eq,
    hv.dom_eq]
  refine exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => ?_
  rw [or_iff_right fun h : k = m => mem_irrefl m (h ▸ hk), and_iff_right hk, opair_mem_memR,
    and_iff_right (hu.app_mem hk), and_iff_right (hv.app_mem hk)]

/-- `x` is in the projection of `T`, and `y` is not or the first `m` elements of the leftmost branch
over `x` are at most those of the leftmost branch over `y`, in terms of the projections of parts of
`T`. -/
def CmpLe (T l m x y : V) : Prop := InProj T l x ∧ ∀ v, v ∈ FinSeq l → dom v = m →
    InProj (cmpT T l v) l y →
  ∃ u, u ∈ FinSeq l ∧ dom u = m ∧ ¬ LexLt v u ∧ InProj (cmpT T l u) l x

/-- The strict form of `CmpLe`. -/
def CmpLt (T l m x y : V) : Prop := InProj T l x ∧ ∀ v, v ∈ FinSeq l → dom v = m →
    InProj (cmpT T l v) l y →
  ∃ u, u ∈ FinSeq l ∧ dom u = m ∧ LexLt u v ∧ InProj (cmpT T l u) l x

theorem inProj_cmpT_iff (hl : IsOrd l) (hT : IsTreeOn T l) (hv : v ∈ FinSeq l) :
    InProj (cmpT T l v) l x ↔ IsFunc x omega omega ∧ ∃ b, IsBranch T l x b ∧ rst b (dom v) = v := by
  rw [InProj, and_iff_right hl, and_iff_right (isTreeOn_cmpT hT), mem_proj]
  exact and_congr_right fun hx => exists_congr fun b => isBranch_cmpT_iff hx hv

/-- The first elements of the leftmost branch are the least in the lexicographic order. -/
theorem lmb_not_lexLt (hl : IsOrd l) (hm : m ∈ (omega : V)) (hx : x ∈ proj T l)
    (hb : IsBranch T l x b) :
    ¬ LexLt (rst b m) (rst (lmb T l x) m) := by
  rintro ⟨k, hk, h1, h2⟩
  have hL := isLeftmost_lmb hl hx
  have hmω := mem_omega_subset hm
  rw [(hb.1.rst hmω).dom_eq] at hk
  have hkm := (isOrd_of_mem_omega hm).1 _ hk
  rw [rst_rst hkm, rst_rst hkm] at h1
  rw [hb.1.app_rst hmω hk, hL.1.1.app_rst hmω hk] at h2
  exact mem_irrefl _ (hL.2 b hb k (hmω k hk) h1.symm _ h2)

section

variable (hl : IsOrd l) (hT : IsTreeOn T l) (hm : m ∈ (omega : V))

include hl hT hm

theorem lmb_through (hx : x ∈ proj T l) : rst (lmb T l x) (succ m) ∈ FinSeq l ∧
    dom (rst (lmb T l x) (succ m)) = succ m ∧ InProj (cmpT T l (rst (lmb T l x) (succ m))) l x := by
  have h1 := succ_mem_omega hm
  have hL := isLeftmost_lmb hl hx
  have h2 := hL.1.1.rst (mem_omega_subset h1)
  have h3 := mem_FinSeq.2 ⟨_, h1, h2⟩
  exact ⟨h3, h2.dom_eq, (inProj_cmpT_iff hl hT h3).2 ⟨(mem_proj.1 hx).1, _, hL.1, by
    rw [h2.dom_eq]⟩⟩

/-- The value of the norm is the least rank of a sequence through which there is a branch. -/
theorem tsc_subset_wrk (hu : u ∈ FinSeq l) (hud : dom u = succ m) (h : InProj (cmpT T l u) l x) :
    x ∈ proj T l ∧ app (app (tsc T l) m) x ⊆ app (wrk (kbR (memR l) l) (funcs (succ m) l)) u := by
  have h1 := succ_mem_omega hm
  obtain ⟨hx, b, hb, h7⟩ := (inProj_cmpT_iff hl hT hu).1 h
  have hx' : x ∈ proj T l := mem_proj.2 ⟨hx, b, hb⟩
  rw [hud] at h7
  have h8 := (isLeftmost_lmb hl hx').1.1.rst (mem_omega_subset h1)
  have h10 : IsFunc u (succ m) l := h7 ▸ hb.1.rst (mem_omega_subset h1)
  have hO := fun {w} (hw : IsFunc w (succ m) l) => (isWellOn_kbR_funcs hl h1).isOrd_wrk
    (mem_funcs.2 hw)
  refine ⟨hx', ?_⟩
  rw [app_tsc hm hx', ← (hO h10).not_mem_iff (hO h8), wrk_mem_iff_lexLt hl h1 h10 h8, ← h7]
  exact lmb_not_lexLt hl h1 hx' hb

/-- **The relation `≤*` of the norm with the number `m`** in terms of projections of parts of the
tree. -/
theorem cmpLe_iff : CmpLe T l (succ m) x y ↔ x ∈ proj T l ∧ (y ∉ proj T l ∨
    app (app (tsc T l) m) x ⊆ app (app (tsc T l) m) y) := by
  have h1 := succ_mem_omega hm
  have hf : ∀ {w}, w ∈ FinSeq l → dom w = succ m → IsFunc w (succ m) l :=
    fun hw h => h ▸ (mem_FinSeq_dom hw).2
  have hO := fun {w} (hw : IsFunc w (succ m) l) => (isWellOn_kbR_funcs hl h1).isOrd_wrk
    (mem_funcs.2 hw)
  rw [CmpLe, InProj, and_iff_right hl, and_iff_right hT]
  refine and_congr_right fun hx => ?_
  constructor
  · intro h
    by_cases hy : y ∈ proj T l
    · obtain ⟨h2, h3, h4⟩ := lmb_through hl hT hm hy
      obtain ⟨u, hu, hud, h5, h6⟩ := h _ h2 h3 h4
      refine .inr (Subset.trans (tsc_subset_wrk hl hT hm hu hud h6).2 ?_)
      rwa [app_tsc hm hy, ← (hO (hf h2 h3)).not_mem_iff (hO (hf hu hud)),
        wrk_mem_iff_lexLt hl h1 (hf h2 h3) (hf hu hud)]
    · exact .inl hy
  · intro h v hv hvd h2
    obtain ⟨hy, h3⟩ := tsc_subset_wrk hl hT hm hv hvd h2
    obtain ⟨h4, h5, h6⟩ := lmb_through hl hT hm hx
    refine ⟨_, h4, h5, ?_, h6⟩
    rw [← wrk_mem_iff_lexLt hl h1 (hf hv hvd) (hf h4 h5), (hO (hf hv hvd)).not_mem_iff
      (hO (hf h4 h5)),
      ← app_tsc hm hx]
    exact Subset.trans (h.resolve_left fun h => h hy) h3

/-- **The relation `<*` of the norm with the number `m`** in terms of projections of parts of the
tree. -/
theorem cmpLt_iff : CmpLt T l (succ m) x y ↔ x ∈ proj T l ∧ (y ∉ proj T l ∨
    app (app (tsc T l) m) x ∈ app (app (tsc T l) m) y) := by
  have h1 := succ_mem_omega hm
  have hf : ∀ {w}, w ∈ FinSeq l → dom w = succ m → IsFunc w (succ m) l :=
    fun hw h => h ▸ (mem_FinSeq_dom hw).2
  have hO := fun {w} (hw : IsFunc w (succ m) l) => (isWellOn_kbR_funcs hl h1).isOrd_wrk
    (mem_funcs.2 hw)
  rw [CmpLt, InProj, and_iff_right hl, and_iff_right hT]
  refine and_congr_right fun hx => ?_
  constructor
  · intro h
    by_cases hy : y ∈ proj T l
    · obtain ⟨h2, h3, h4⟩ := lmb_through hl hT hm hy
      obtain ⟨u, hu, hud, h5, h6⟩ := h _ h2 h3 h4
      refine .inr ((isOrd_tsc hl hm hx).mem_of_subset_of_mem (isOrd_tsc hl hm hy)
        (tsc_subset_wrk hl hT hm hu hud h6).2 ?_)
      rwa [app_tsc hm hy, wrk_mem_iff_lexLt hl h1 (hf hu hud) (hf h2 h3)]
    · exact .inl hy
  · intro h v hv hvd h2
    obtain ⟨hy, h3⟩ := tsc_subset_wrk hl hT hm hv hvd h2
    obtain ⟨h4, h5, h6⟩ := lmb_through hl hT hm hx
    refine ⟨_, h4, h5, ?_, h6⟩
    rw [← wrk_mem_iff_lexLt hl h1 (hf h4 h5) (hf hv hvd), ← app_tsc hm hx]
    exact h3 _ (h.resolve_left fun h => h hy)

end

end Compare

section S1

variable {n : ℕ} {f g h k j : ∀ A : ZModel.{u}, (Fin n → A) → A}

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.inProj ?_ ?_ ?_)

/-- Substitution of `Σ₁` functions for all variables of a `Σ₁` function. -/
theorem _root_.SetModel.S1T.comp {m : ℕ} {F : ∀ A : ZModel.{u}, (Fin m → A) → A} (hF : S1T F)
    {θ : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A} (hθ : ∀ i, S1T (θ i)) :
    S1T fun A c => F A fun i => θ i A c :=
  (S1.comp hF (θ := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A)
    (fun i A c => θ i A (Fin.init c)) fun _ c => c (Fin.last n))
      (Fin.lastCases (by simpa using S1T.var _)
      fun i => by simpa using (hθ i).comp_init)).congr fun A c => by simp [Fin.init_def]

theorem _root_.SetModel.S1T.cmpT (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    S1T fun A c => cmpT (f A c) (g A c) (h A c) := by
  have h' : S1T fun (A : ZModel.{u}) (c : Fin 3 → A) => DerivedModel.cmpT (c 0) (c 1) (c 2) := by
    unfold DerivedModel.cmpT; prove_s1
  exact h'.comp (θ := ![f, g, h]) fun i => by fin_cases i <;> assumption

theorem _root_.SetModel.D1.lexLt (hf : S1T f) (hg : S1T g) : D1 fun A c =>
    LexLt (f A c) (g A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 2 → A) => LexLt (c 0) (c 1) := by
    unfold LexLt; prove_s1
  exact h'.comp (θ := ![f, g]) fun i => by fin_cases i <;> assumption

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.cmpT ?_ ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.lexLt ?_ ?_)

theorem _root_.SetModel.D1.cmpLe (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) (hj : S1T j) :
    D1 fun A c => CmpLe (f A c) (g A c) (h A c) (k A c) (j A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 5 → A) => CmpLe (c 0) (c 1) (c 2) (c 3) (c 4) := by
    unfold CmpLe; prove_s1
  exact h'.comp (θ := ![f, g, h, k, j]) fun i => by fin_cases i <;> assumption

theorem _root_.SetModel.D1.cmpLt (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) (hj : S1T j) :
    D1 fun A c => CmpLt (f A c) (g A c) (h A c) (k A c) (j A c) := by
  have h' : D1 fun (A : ZModel.{u}) (c : Fin 5 → A) => CmpLt (c 0) (c 1) (c 2) (c 3) (c 4) := by
    unfold CmpLt; prove_s1
  exact h'.comp (θ := ![f, g, h, k, j]) fun i => by fin_cases i <;> assumption

end S1

end DerivedModel
