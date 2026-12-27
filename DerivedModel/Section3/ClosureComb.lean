module

public import DerivedModel.Section2.MeasureLemmas
public import DerivedModel.Section3.ClosureTrees
public import DerivedModel.Section3.Defs

/-!
# Operations on trees that project to sets of reals

Lemmas for the proofs of Corollary 3.4 and Theorem 3.6 of J. R. Steel, *The derived model theorem*.
The trees are defined by absolute formulas, so an end embedding maps each of them to the tree that
the same operation gives from the images (`map_comb`, `map_closedTree`, `map_opT`, `map_exT`).

* `cps x a`: the sequence `k ↦ x(a(k))`; `pr₁ t`, `pr₂ t`: the components of a sequence of pairs.
* `comb a₁ Z₁ T₁ a₂ Z₂ T₂`: a tree that projects to the set of the reals `x` with `x ∘ a₁ ∈ p[T₁]`
  and `x ∘ a₂ ∈ p[T₂]` (`mem_projM_comb`).
* `closedRl S`: the closed set of the reals whose finite restrictions belong to `S`. `closedTree S`
  and `opT S`: trees that project to it and to its complement (`projM_closedTree`, `projM_opT`).
* `IsClopenR A`: the set `A` of reals is clopen; then `A = closedRl (segs A)` (`closedRl_segs`), and
  in a larger model `closedRl (e (segs A))` is the clopen set with the same condition on the digits
  (`IsClopenR.closedRl_map`).
* `exT Z T`: a tree that projects to `∃^ℝ p[T]` (`projM_exT`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

section Comb

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The composition of the sequence `x` with the function `a` on `ω`. -/
noncomputable def cps (x a : V) : V := lam omega fun k => app x (app a k)

@[defn] protected theorem DT.cps {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cps (f c) (g c) := by unfold DerivedModel.cps; prove_def

theorem isFunc_cps {x a M : V} (hx : IsFunc x omega M) (ha : IsFunc a omega omega) :
    IsFunc (cps x a) omega M :=
  (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hx.app_mem (ha.app_mem hk)

theorem app_cps {x a k : V} (hk : k ∈ (omega : V)) : app (cps x a) k = app x (app a k) :=
  app_lam hk

/-- The sequences of the first and of the second components of a sequence of pairs. -/
noncomputable def pr₁ (t : V) : V := lam (dom t) fun j => pfst (app t j)

@[inherit_doc pr₁] noncomputable def pr₂ (t : V) : V := lam (dom t) fun j => psnd (app t j)

@[defn] protected theorem DT.pr₁ {f : (Fin n → V) → V} (hf : DT f) : DT fun c => pr₁ (f c) := by
  unfold DerivedModel.pr₁; prove_def

@[defn] protected theorem DT.pr₂ {f : (Fin n → V) → V} (hf : DT f) : DT fun c => pr₂ (f c) := by
  unfold DerivedModel.pr₂; prove_def

variable {a a₁ Z₁ T₁ a₂ Z₂ T₂ s t x d k y y₁ y₂ : V}

theorem isFunc_pr₁ (ht : IsFunc t d (prod Z₁ Z₂)) : IsFunc (pr₁ t) d Z₁ := by
  rw [pr₁, ht.dom_eq]
  exact (isFn_lam _).isFunc fun j hj => by
    obtain ⟨a, b, ha, -, h⟩ := mem_prod.1 (ht.app_mem hj)
    rw [app_lam hj, h, pfst_opair]; exact ha

theorem isFunc_pr₂ (ht : IsFunc t d (prod Z₁ Z₂)) : IsFunc (pr₂ t) d Z₂ := by
  rw [pr₂, ht.dom_eq]
  exact (isFn_lam _).isFunc fun j hj => by
    obtain ⟨a, b, -, hb, h⟩ := mem_prod.1 (ht.app_mem hj)
    rw [app_lam hj, h, psnd_opair]; exact hb

theorem rst_pr₁ (ht : IsFunc t d (prod Z₁ Z₂)) (hk : k ⊆ d) :
    rst (pr₁ t) k = pr₁ (rst t k) := by
  have h1 := ht.rst hk
  refine ((isFunc_pr₁ ht).rst hk).ext (isFunc_pr₁ h1) fun j hj => ?_
  rw [(isFunc_pr₁ ht).app_rst hk hj, pr₁, pr₁, app_lam (by rw [ht.dom_eq]; exact hk j hj),
    app_lam (by rw [h1.dom_eq]; exact hj), ht.app_rst hk hj]

theorem rst_pr₂ (ht : IsFunc t d (prod Z₁ Z₂)) (hk : k ⊆ d) :
    rst (pr₂ t) k = pr₂ (rst t k) := by
  have h1 := ht.rst hk
  refine ((isFunc_pr₂ ht).rst hk).ext (isFunc_pr₂ h1) fun j hj => ?_
  rw [(isFunc_pr₂ ht).app_rst hk hj, pr₂, pr₂, app_lam (by rw [ht.dom_eq]; exact hk j hj),
    app_lam (by rw [h1.dom_eq]; exact hj), ht.app_rst hk hj]

theorem isFunc_zp (h₁ : IsFunc y₁ d Z₁) (h₂ : IsFunc y₂ d Z₂) :
    IsFunc (zp y₁ y₂) d (prod Z₁ Z₂) := by
  rw [zp, h₁.dom_eq]
  exact (isFn_lam _).isFunc fun j hj => by
    rw [app_lam hj]; exact opair_mem_prod.2 ⟨h₁.app_mem hj, h₂.app_mem hj⟩

theorem pr₁_zp (h₁ : IsFunc y₁ d Z₁) (h₂ : IsFunc y₂ d Z₂) : pr₁ (zp y₁ y₂) = y₁ := by
  have h := isFunc_zp h₁ h₂
  refine (isFunc_pr₁ h).ext h₁ fun j hj => ?_
  rw [pr₁, app_lam (by rw [h.dom_eq]; exact hj), zp, app_lam (by rw [h₁.dom_eq]; exact hj),
    pfst_opair]

theorem pr₂_zp (h₁ : IsFunc y₁ d Z₁) (h₂ : IsFunc y₂ d Z₂) : pr₂ (zp y₁ y₂) = y₂ := by
  have h := isFunc_zp h₁ h₂
  refine (isFunc_pr₂ h).ext h₂ fun j hj => ?_
  rw [pr₂, app_lam (by rw [h.dom_eq]; exact hj), zp, app_lam (by rw [h₁.dom_eq]; exact hj),
    psnd_opair]

theorem zp_pr (ht : IsFunc t d (prod Z₁ Z₂)) : zp (pr₁ t) (pr₂ t) = t := by
  refine (isFunc_zp (isFunc_pr₁ ht) (isFunc_pr₂ ht)).ext ht fun j hj => ?_
  obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (ht.app_mem hj)
  rw [zp, app_lam (by rw [(isFunc_pr₁ ht).dom_eq]; exact hj), pr₁, pr₂,
    app_lam (by rw [ht.dom_eq]; exact hj), app_lam (by rw [ht.dom_eq]; exact hj), h, pfst_opair,
    psnd_opair]

theorem rst_zp (h₁ : IsFunc y₁ d Z₁) (h₂ : IsFunc y₂ d Z₂) (hk : k ⊆ d) :
    rst (zp y₁ y₂) k = zp (rst y₁ k) (rst y₂ k) := by
  have h := isFunc_zp h₁ h₂
  refine (h.rst hk).ext (isFunc_zp (h₁.rst hk) (h₂.rst hk)) fun j hj => ?_
  rw [h.app_rst hk hj, zp, zp, app_lam (by rw [h₁.dom_eq]; exact hk j hj),
    app_lam (by rw [(h₁.rst hk).dom_eq]; exact hj), h₁.app_rst hk hj, h₂.app_rst hk hj]

/-- The condition on the first `k` places of the tree `comb`. -/
def CombC (a T s t k : V) : Prop := (∀ j, j ∈ k → app a j ∈ dom s) →
  opair (lam k fun j => app s (app a j)) (rst t k) ∈ T

@[defn] protected theorem DP.combC {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => CombC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold CombC; prove_def

/-- The tree on `ω × (Z₁ × Z₂)` that searches for branches of `T₁` over `x ∘ a₁` and of `T₂` over
`x ∘ a₂`. -/
noncomputable def comb (a₁ Z₁ T₁ a₂ Z₂ T₂ : V) : V :=
  sep (prod (FinSeq omega) (FinSeq (prod Z₁ Z₂))) fun p => dom (pfst p) = dom (psnd p) ∧
    ∀ k, k ∈ succ (dom (pfst p)) → CombC a₁ T₁ (pfst p) (pr₁ (psnd p)) k ∧
      CombC a₂ T₂ (pfst p) (pr₂ (psnd p)) k

theorem opair_mem_comb : opair s t ∈ comb a₁ Z₁ T₁ a₂ Z₂ T₂ ↔
    (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq (prod Z₁ Z₂)) ∧ dom s = dom t ∧ ∀ k, k ∈ succ (dom s) →
      CombC a₁ T₁ s (pr₁ t) k ∧ CombC a₂ T₂ s (pr₂ t) k := by
  rw [comb, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem CombC.of_rst {T t t' k s' : V} (h : CombC a T s t k)
    (hs : ∀ i, i ∈ dom s' → i ∈ dom s ∧ app s' i = app s i)
    (ht : SetModel.rst t' k = SetModel.rst t k) : CombC a T s' t' k := fun h1 => by
  have h2 := h fun j hj => (hs _ (h1 j hj)).1
  rw [ht]
  rwa [lam_congr fun j hj => (hs _ (h1 j hj)).2]

theorem subset_of_mem_succ {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ succ m) : k ⊆ m := by
  rcases mem_succ.1 hk with h | rfl
  · exact (isOrd_of_mem_omega hm).1 k h
  · exact fun _ h => h

/-- A restriction of a finite sequence is the sequence or one of a smaller length. -/
theorem rst_cases {M s m : V} (hs : s ∈ FinSeq M) (hm : m ∈ (omega : V)) :
    m ⊆ dom s ∨ (dom s ⊆ m ∧ rst s m = s) := by
  rcases omega_total hm (dom_mem_omega hs) with h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    have h1 : dom s ∩ m = dom s := SetModel.ext fun i => by
      rw [mem_inter]; exact ⟨fun h => h.1, fun hi => ⟨hi, h i hi⟩⟩
    conv_lhs => rw [← rst_dom_self hs, rst_rst_inter, h1]
    exact rst_dom_self hs

theorem isTr_comb : IsTr omega (prod Z₁ Z₂) (comb a₁ Z₁ T₁ a₂ Z₂ T₂) := by
  constructor
  · intro z hz
    obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨⟨hs, ht⟩, hd, -⟩ := opair_mem_comb.1 hz
    have h1 := isFunc_of_mem_FinSeq hs
    have h2 := isFunc_of_mem_FinSeq ht
    exact ⟨dom s, dom_mem_omega hs, s, t, h1, hd ▸ h2, rfl⟩
  · intro s t m h0 hm
    obtain ⟨⟨hs, ht⟩, hd, h⟩ := opair_mem_comb.1 h0
    have hs' := isFunc_of_mem_FinSeq hs
    have ht' := isFunc_of_mem_FinSeq ht
    have hω := dom_mem_omega hs
    rcases rst_cases hs hm with h1 | ⟨h1, h2⟩
    · have hds := dom_rst hs h1
      have hdt := dom_rst ht (hd ▸ h1)
      refine opair_mem_comb.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hm,
        rst_mem_FinSeq_of_mem_omega ht hm⟩, by rw [hds, hdt], fun k hk => ?_⟩
      rw [hds] at hk
      have hk1 := subset_of_mem_succ hm hk
      have hk2 : k ∈ succ (dom s) := by
        rcases mem_succ.1 hk with h2 | rfl
        · exact mem_succ.2 (.inl (h1 k h2))
        · exact (((isOrd_of_mem_omega hm).subset_iff (isOrd_of_mem_omega hω)).1 h1).elim
            (fun h => mem_succ.2 (.inl h)) fun h => mem_succ.2 (.inr h)
      have hs2 : ∀ i, i ∈ dom (rst s m) → i ∈ dom s ∧ app (rst s m) i = app s i := fun i hi => by
        rw [hds] at hi; exact ⟨h1 i hi, hs'.app_rst h1 hi⟩
      obtain ⟨h2, h3⟩ := h k hk2
      have h4 : k ⊆ dom t := fun i hi => hd ▸ h1 i (hk1 i hi)
      refine ⟨h2.of_rst hs2 ?_, h3.of_rst hs2 ?_⟩
      · rw [rst_pr₁ (ht'.rst (hd ▸ h1)) hk1, rst_pr₁ ht' h4, rst_rst hk1]
      · rw [rst_pr₂ (ht'.rst (hd ▸ h1)) hk1, rst_pr₂ ht' h4, rst_rst hk1]
    · rcases rst_cases ht hm with h3 | ⟨-, h3⟩
      · have h4 : m = dom t := SetModel.ext fun i => ⟨h3 i, fun hi => h1 i (hd ▸ hi)⟩
        rw [h2, h4, rst_dom_self ht]; exact h0
      · rw [h2, h3]; exact h0

/-- A function on a natural number with values in `ω` is bounded. -/
theorem exists_app_bound (ha : IsFunc a omega omega) (hk : k ∈ (omega : V)) :
    ∃ m, m ∈ (omega : V) ∧ k ⊆ m ∧ ∀ j, j ∈ k → app a j ∈ m := by
  have h1 := mem_omega_subset hk
  obtain ⟨b, hb, h⟩ := isReg_omega.2 k hk (rst a k) (ha.rst h1)
  rcases omega_total hb hk with h2 | h2
  · exact ⟨k, hk, fun _ h => h, fun j hj => h2 _ (by rw [← ha.app_rst h1 hj]; exact h j hj)⟩
  · exact ⟨b, hb, h2, fun j hj => by rw [← ha.app_rst h1 hj]; exact h j hj⟩

theorem CombC.branch (ha : IsFunc a omega omega) {T Z x y : V} (hx : IsFunc x omega omega)
    (_hy : IsFunc y omega Z) :
    (∀ n, n ∈ (omega : V) → ∀ k, k ∈ succ n → CombC a T (rst x n) (rst y n) k) ↔
      ∀ k, k ∈ (omega : V) → opair (rst (cps x a) k) (rst y k) ∈ T := by
  have key : ∀ n k, n ∈ (omega : V) → k ∈ succ n → (∀ j, j ∈ k → app a j ∈ n) →
      (opair (lam k fun j => app (rst x n) (app a j)) (rst (rst y n) k) ∈ T ↔
        opair (rst (cps x a) k) (rst y k) ∈ T) := fun n k hn hk h => by
    have hk1 := subset_of_mem_succ hn hk
    have hk2 : k ⊆ omega := fun i hi => mem_omega_subset hn i (hk1 i hi)
    rw [rst_rst hk1]
    have h1 : lam k (fun j => app (rst x n) (app a j)) = rst (cps x a) k := by
      refine (isFn_lam _).ext ((isFunc_cps hx ha).rst hk2).isFn fun j hj => ?_
      rw [app_lam hj, (isFunc_cps hx ha).app_rst hk2 hj, app_cps (hk2 j hj),
        hx.app_rst (mem_omega_subset hn) (h j hj)]
    rw [h1]
  constructor
  · intro h k hk
    obtain ⟨m, hm, h1, h2⟩ := exists_app_bound ha hk
    have h3 : k ∈ succ m := ((isOrd_of_mem_omega hk).subset_iff (isOrd_of_mem_omega hm)).1 h1
      |>.elim (fun h => mem_succ.2 (.inl h)) fun h => mem_succ.2 (.inr h)
    exact (key m k hm h3 h2).1 (h m hm k h3 (by rwa [dom_rst_branch hx hm]))
  · intro h n hn k hk h1
    rw [dom_rst_branch hx hn] at h1
    exact (key n k hn hk h1).2 (h k (mem_omega_subset (succ_mem_omega hn) k hk))

/-- The projection of `comb`. -/
theorem mem_projM_comb (ha₁ : IsFunc a₁ omega omega) (ha₂ : IsFunc a₂ omega omega) :
    x ∈ projM (comb a₁ Z₁ T₁ a₂ Z₂ T₂) omega (prod Z₁ Z₂) ↔ IsFunc x omega omega ∧
      cps x a₁ ∈ projM T₁ omega Z₁ ∧ cps x a₂ ∈ projM T₂ omega Z₂ := by
  have key : ∀ y, IsFunc x omega omega → IsFunc y omega (prod Z₁ Z₂) →
      ((∀ n, n ∈ (omega : V) → opair (rst x n) (rst y n) ∈ comb a₁ Z₁ T₁ a₂ Z₂ T₂) ↔
        (∀ k, k ∈ (omega : V) → opair (rst (cps x a₁) k) (rst (pr₁ y) k) ∈ T₁) ∧
          ∀ k, k ∈ (omega : V) → opair (rst (cps x a₂) k) (rst (pr₂ y) k) ∈ T₂) := fun y hx hy => by
    rw [← CombC.branch ha₁ hx (isFunc_pr₁ hy), ← CombC.branch ha₂ hx (isFunc_pr₂ hy)]
    have h1 : ∀ n, n ∈ (omega : V) → (opair (rst x n) (rst y n) ∈ comb a₁ Z₁ T₁ a₂ Z₂ T₂ ↔
        ∀ k, k ∈ succ n → CombC a₁ T₁ (rst x n) (rst (pr₁ y) n) k ∧
          CombC a₂ T₂ (rst x n) (rst (pr₂ y) n) k) := fun n hn => by
      have h2 := mem_omega_subset hn
      rw [opair_mem_comb, dom_rst_branch hx hn, dom_rst_branch hy hn, rst_pr₁ hy h2, rst_pr₂ hy h2,
        and_iff_right rfl, and_iff_right ⟨hx.rst_mem_FinSeq hn, hy.rst_mem_FinSeq hn⟩]
    exact ⟨fun h => ⟨fun n hn k hk => ((h1 n hn).1 (h n hn) k hk).1,
      fun n hn k hk => ((h1 n hn).1 (h n hn) k hk).2⟩,
      fun h n hn => (h1 n hn).2 fun k hk => ⟨h.1 n hn k hk, h.2 n hn k hk⟩⟩
  rw [mem_projM, mem_projM, mem_projM]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    obtain ⟨h1, h2⟩ := (key y hx hy).1 h
    exact ⟨hx, ⟨isFunc_cps hx ha₁, _, isFunc_pr₁ hy, h1⟩, isFunc_cps hx ha₂, _, isFunc_pr₂ hy, h2⟩
  · rintro ⟨hx, ⟨-, y₁, h1, h2⟩, -, y₂, h3, h4⟩
    refine ⟨hx, zp y₁ y₂, isFunc_zp h1 h3, (key _ hx (isFunc_zp h1 h3)).2 ?_⟩
    rw [pr₁_zp h1 h3, pr₂_zp h1 h3]
    exact ⟨h2, h4⟩

end Comb

section Emb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem map_cps (x a : W) : e (cps x a) = cps (e x) (e a) := by
  rw [cps, e.map_lam (F' := fun k => app (e x) (app (e a) k)) fun k _ => by
    rw [e.map_app, e.map_app], e.map_omega]; rfl

theorem map_pr₁ (t : W) : e (pr₁ t) = pr₁ (e t) := by
  rw [pr₁, e.map_lam (F' := fun k => pfst (app (e t) k)) fun k _ => by
    rw [e.map_pfst, e.map_app], e.map_dom]; rfl

theorem map_pr₂ (t : W) : e (pr₂ t) = pr₂ (e t) := by
  rw [pr₂, e.map_lam (F' := fun k => psnd (app (e t) k)) fun k _ => by
    rw [e.map_psnd, e.map_app], e.map_dom]; rfl

theorem combC_iff {a T s t k : W} : CombC (e a) (e T) (e s) (e t) (e k) ↔ CombC a T s t k := by
  unfold CombC
  rw [e.forall_mem, ← e.map_rst, ← e.map_lam (F := fun j => app s (app a j)) fun k _ => by
    rw [e.map_app, e.map_app], ← e.map_opair, e.mem_iff, ← e.map_dom]
  simp only [← e.map_app, e.mem_iff]

theorem map_comb (a₁ Z₁ T₁ a₂ Z₂ T₂ : W) : e (comb a₁ Z₁ T₁ a₂ Z₂ T₂) =
    comb (e a₁) (e Z₁) (e T₁) (e a₂) (e Z₂) (e T₂) := by
  rw [comb, comb, e.map_sep (P' := fun p => dom (pfst p) = dom (psnd p) ∧
    ∀ k, k ∈ succ (dom (pfst p)) → CombC (e a₁) (e T₁) (pfst p) (pr₁ (psnd p)) k ∧
      CombC (e a₂) (e T₂) (pfst p) (pr₂ (psnd p)) k) fun p _ => ?_]
  · simp only [e.map_prod, e.map_FinSeq, e.map_omega]
  · simp only [← e.map_pfst, ← e.map_psnd, ← map_pr₁, ← map_pr₂, ← e.map_dom, ← e.map_succ,
      e.eq_iff, e.forall_mem, combC_iff]

end Emb

section Closed

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The tree of the pairs `(s, s)` such that all restrictions of `s` belong to `S`. -/
noncomputable def closedTree (S : V) : V := sep (prod (FinSeq omega) (FinSeq omega)) fun p =>
  pfst p = psnd p ∧ ∀ k, k ∈ (omega : V) → rst (pfst p) k ∈ S

/-- The tree of the pairs `(s, t)` such that `s ↾ t(0) ∉ S` if `t(0)` is at most the length of
`s`. -/
noncomputable def opT (S : V) : V := sep (prod (FinSeq omega) (FinSeq omega)) fun p =>
  dom (pfst p) = dom (psnd p) ∧ (∅ ∈ dom (psnd p) → app (psnd p) ∅ ⊆ dom (pfst p) →
    rst (pfst p) (app (psnd p) ∅) ∉ S)

/-- The closed set of the reals whose finite restrictions belong to `S`. -/
noncomputable def closedRl (S : V) : V := sep (Rl V) fun x => ∀ n, n ∈ (omega : V) → rst x n ∈ S

@[defn] protected theorem DT.closedRl {f : (Fin n → V) → V} (hf : DT f) : DT fun c =>
    closedRl (f c) := by
  unfold DerivedModel.closedRl; prove_def

variable {S s t x y : V}

theorem mem_closedRl : x ∈ closedRl S ↔ x ∈ Rl V ∧ ∀ n, n ∈ (omega : V) → rst x n ∈ S := mem_sep

theorem opair_mem_closedTree : opair s t ∈ closedTree S ↔
    (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq (omega : V)) ∧
    s = t ∧ ∀ k, k ∈ (omega : V) → rst s k ∈ S := by
  rw [closedTree, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem opair_mem_opT : opair s t ∈ opT S ↔ (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq (omega : V)) ∧
    dom s = dom t ∧ (∅ ∈ dom t → app t ∅ ⊆ dom s → rst s (app t ∅) ∉ S) := by
  rw [opT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem rst_inter_mem_omega {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    m ∩ k ∈ (omega : V) := by
  rcases omega_total hm hk with h | h
  · rwa [show m ∩ k = m from SetModel.ext fun i => by
      rw [mem_inter]; exact ⟨fun h => h.1, fun hi => ⟨hi, h i hi⟩⟩]
  · rwa [show m ∩ k = k from SetModel.ext fun i => by
      rw [mem_inter]; exact ⟨fun h => h.2, fun hi => ⟨h i hi, hi⟩⟩]

theorem isTr_closedTree : IsTr omega omega (closedTree S) := by
  constructor
  · intro z hz
    obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨⟨hs, ht⟩, rfl, -⟩ := opair_mem_closedTree.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, s, isFunc_of_mem_FinSeq hs, isFunc_of_mem_FinSeq hs, rfl⟩
  · intro s t m h hm
    obtain ⟨⟨hs, ht⟩, rfl, h'⟩ := opair_mem_closedTree.1 h
    have h1 := rst_mem_FinSeq_of_mem_omega hs hm
    exact opair_mem_closedTree.2 ⟨⟨h1, h1⟩, rfl, fun k hk => by
      rw [rst_rst_inter]; exact h' _ (rst_inter_mem_omega hm hk)⟩

theorem isTr_opT : IsTr omega omega (opT S) := by
  constructor
  · intro z hz
    obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨⟨hs, ht⟩, hd, -⟩ := opair_mem_opT.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, t, isFunc_of_mem_FinSeq hs, hd ▸ isFunc_of_mem_FinSeq ht,
      rfl⟩
  · intro s t m h0 hm
    obtain ⟨⟨hs, ht⟩, hd, h⟩ := opair_mem_opT.1 h0
    rcases rst_cases hs hm with h1 | ⟨h1, h2⟩
    · have hds := dom_rst hs h1
      have hdt := dom_rst ht (hd ▸ h1)
      refine opair_mem_opT.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hm,
        rst_mem_FinSeq_of_mem_omega ht hm⟩, by rw [hds, hdt], fun h3 h4 => ?_⟩
      rw [hdt] at h3
      rw [hds] at h4
      have h5 : app (rst t m) ∅ = app t ∅ := (isFunc_of_mem_FinSeq ht).app_rst (hd ▸ h1) h3
      rw [h5] at h4 ⊢
      rw [rst_rst h4]
      exact h (hd ▸ h1 _ h3) fun i hi => h1 i (h4 i hi)
    · rcases rst_cases ht hm with h3 | ⟨-, h3⟩
      · have h4 : m = dom t := SetModel.ext fun i => ⟨h3 i, fun hi => h1 i (hd ▸ hi)⟩
        rw [h2, h4, rst_dom_self ht]; exact h0
      · rw [h2, h3]; exact h0

theorem projM_closedTree : projM (closedTree S) omega omega = closedRl S := SetModel.ext fun x => by
  rw [mem_projM, mem_closedRl, mem_Rl]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    refine ⟨hx, fun n hn => ?_⟩
    have h1 := (opair_mem_closedTree.1 (h n hn)).2.2 n hn
    rwa [rst_rst fun _ h => h] at h1
  · rintro ⟨hx, h⟩
    refine ⟨hx, x, hx, fun n hn => opair_mem_closedTree.2
      ⟨⟨hx.rst_mem_FinSeq hn, hx.rst_mem_FinSeq hn⟩,
      rfl, fun k hk => ?_⟩⟩
    rw [rst_rst_inter]; exact h _ (rst_inter_mem_omega hn hk)

theorem projM_opT : projM (opT S) omega omega = Rl V \ closedRl S := SetModel.ext fun x => by
  rw [mem_projM, mem_sdiff, mem_closedRl, mem_Rl]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    refine ⟨hx, fun h1 => ?_⟩
    have h0 := hy.app_mem empty_mem_omega
    have h2 := succ_mem_omega h0
    have h3 : ∅ ∈ succ (app y ∅) := empty_mem_succ h0
    have h4 := (opair_mem_opT.1 (h _ h2)).2.2
    rw [dom_rst_branch hy h2, dom_rst_branch hx h2, hy.app_rst (mem_omega_subset h2) h3,
      rst_rst (subset_succ _)] at h4
    exact h4 h3 (subset_succ _) (h1.2 _ h0)
  · rintro ⟨hx, h⟩
    have h1 : ∃ m, m ∈ (omega : V) ∧ rst x m ∉ S := by
      by_contra h1
      exact h ⟨hx, fun n hn => by_contra fun h2 => h1 ⟨n, hn, h2⟩⟩
    obtain ⟨m, hm, h1⟩ := h1
    have hy : IsFunc (lam (omega : V) fun _ => m) omega omega :=
      (isFn_lam _).isFunc fun k hk => by rw [app_lam (F := fun _ => m) hk]; exact hm
    refine ⟨hx, _, hy, fun n hn => opair_mem_opT.2 ⟨⟨hx.rst_mem_FinSeq hn, hy.rst_mem_FinSeq hn⟩,
      by rw [dom_rst_branch hx hn, dom_rst_branch hy hn], fun h2 h3 => ?_⟩⟩
    rw [dom_rst_branch hy hn] at h2
    rw [dom_rst_branch hx hn] at h3
    have h4 := mem_omega_subset hn
    have h5 : app (rst (lam (omega : V) fun _ => m) n) ∅ = m := by
      rw [hy.app_rst h4 h2, app_lam (F := fun _ => m) (h4 _ h2)]
    rw [h5] at h3 ⊢
    rwa [rst_rst h3]

end Closed

section ExT

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The tree on `ω × (ω × Z)` that searches for a real `w` with even half `x` and for a branch of
the tree `T` over `w`. -/
noncomputable def exT (Z T : V) : V := sep (prod (FinSeq omega) (FinSeq (prod omega Z))) fun p =>
  dom (pfst p) = dom (psnd p) ∧ opair (pr₁ (psnd p)) (pr₂ (psnd p)) ∈ T ∧
    ∀ i, i ∈ dom (pfst p) → dbl i ∈ dom (pfst p) →
      app (pfst p) i = app (pr₁ (psnd p)) (dbl i)

variable {Z T s t x y A : V}

theorem opair_mem_exT : opair s t ∈ exT Z T ↔
    (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq (prod omega Z)) ∧ dom s = dom t ∧
      opair (pr₁ t) (pr₂ t) ∈ T ∧ ∀ i, i ∈ dom s → dbl i ∈ dom s →
        app s i = app (pr₁ t) (dbl i) := by
  rw [exT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem isTr_exT (hT : IsTr omega Z T) : IsTr omega (prod omega Z) (exT Z T) := by
  constructor
  · intro z hz
    obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨⟨hs, ht⟩, hd, -⟩ := opair_mem_exT.1 hz
    exact ⟨dom s, dom_mem_omega hs, s, t, isFunc_of_mem_FinSeq hs, hd ▸ isFunc_of_mem_FinSeq ht,
      rfl⟩
  · intro s t m h0 hm
    obtain ⟨⟨hs, ht⟩, hd, h, h'⟩ := opair_mem_exT.1 h0
    have ht' := isFunc_of_mem_FinSeq ht
    rcases rst_cases hs hm with h1 | ⟨h1, h2⟩
    · have hds := dom_rst hs h1
      have hdt := dom_rst ht (hd ▸ h1)
      refine opair_mem_exT.2 ⟨⟨rst_mem_FinSeq_of_mem_omega hs hm,
        rst_mem_FinSeq_of_mem_omega ht hm⟩, by rw [hds, hdt], ?_, fun i hi hi' => ?_⟩
      · rw [← rst_pr₁ ht' (hd ▸ h1), ← rst_pr₂ ht' (hd ▸ h1)]
        exact hT.2 _ _ m h hm
      · rw [hds] at hi hi'
        rw [(isFunc_of_mem_FinSeq hs).app_rst h1 hi, ← rst_pr₁ ht' (hd ▸ h1),
          (isFunc_pr₁ ht').app_rst (hd ▸ h1) hi']
        exact h' i (h1 i hi) (h1 _ hi')
    · rcases rst_cases ht hm with h3 | ⟨-, h3⟩
      · have h4 : m = dom t := SetModel.ext fun i => ⟨h3 i, fun hi => h1 i (hd ▸ hi)⟩
        rw [h2, h4, rst_dom_self ht]; exact h0
      · rw [h2, h3]; exact h0

theorem mem_projM_exT : x ∈ projM (exT Z T) omega (prod omega Z) ↔
    ∃ w, w ∈ projM T omega Z ∧ evn w = x := by
  rw [mem_projM]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    have h1 := isFunc_pr₁ hy
    have h2 := isFunc_pr₂ hy
    refine ⟨pr₁ y, mem_projM.2 ⟨h1, pr₂ y, h2, fun k hk => ?_⟩,
      (isFunc_evn h1).ext hx fun k hk => ?_⟩
    · have h3 := (opair_mem_exT.1 (h k hk)).2.2.1
      have h4 := mem_omega_subset hk
      rwa [← rst_pr₁ hy h4, ← rst_pr₂ hy h4] at h3
    · have hk' := dbl_mem hk
      have h5 := succ_mem_omega hk'
      have h4 := mem_omega_subset h5
      have h6 : k ∈ succ (dbl k) := by
        rcases ((isOrd_of_mem_omega hk).subset_iff (isOrd_of_mem_omega hk')).1 (subset_dbl hk) with
          h | h
        · exact mem_succ.2 (.inl h)
        · exact mem_succ.2 (.inr h)
      have h3 := (opair_mem_exT.1 (h _ h5)).2.2.2 k
      rw [dom_rst_branch hx h5, hx.app_rst h4 h6, ← rst_pr₁ hy h4,
        h1.app_rst h4 (mem_succ.2 (.inr rfl))] at h3
      rw [evn, app_lam hk]
      exact (h3 h6 (mem_succ.2 (.inr rfl))).symm
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw, y, hy, h⟩ := mem_projM.1 hw
    have h1 := isFunc_zp hw hy
    refine ⟨isFunc_evn hw, _, h1, fun k hk => ?_⟩
    have h4 := mem_omega_subset hk
    refine opair_mem_exT.2 ⟨⟨(isFunc_evn hw).rst_mem_FinSeq hk, h1.rst_mem_FinSeq hk⟩, by
      rw [dom_rst_branch (isFunc_evn hw) hk, dom_rst_branch h1 hk], ?_, fun i hi hi' => ?_⟩
    · rw [← rst_pr₁ h1 h4, ← rst_pr₂ h1 h4, pr₁_zp hw hy, pr₂_zp hw hy]; exact h k hk
    · rw [dom_rst_branch (isFunc_evn hw) hk] at hi hi'
      rw [(isFunc_evn hw).app_rst h4 hi, ← rst_pr₁ h1 h4, pr₁_zp hw hy, hw.app_rst h4 hi', evn,
        app_lam (h4 i hi)]

theorem mem_exRl_iff (hA : A ⊆ Rl V) : x ∈ exRl A ↔ ∃ w, w ∈ A ∧ evn w = x := by
  rw [exRl, mem_sep]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    exact ⟨_, h, evn_jn hx hy⟩
  · rintro ⟨w, hw, rfl⟩
    have h1 := hA w hw
    have h2 := mem_Rl.1 h1
    exact ⟨mem_Rl.2 (isFunc_evn h2), odd w, mem_Rl.2 (isFunc_odd h2), by rwa [jn_evn_odd h1]⟩

/-- The tree `exT Z T` projects to `∃^ℝ p[T]`. -/
theorem projM_exT : projM (exT Z T) omega (prod omega Z) = exRl (projM T omega Z) :=
  SetModel.ext fun x => by rw [mem_projM_exT, mem_exRl_iff projM_subset]

end ExT

section Emb₂

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem map_closedTree (S : W) : e (closedTree S) = closedTree (e S) := by
  rw [closedTree, closedTree, e.map_sep (P' := fun p => pfst p = psnd p ∧
    ∀ k, k ∈ (omega : U) → rst (pfst p) k ∈ e S) fun p _ => ?_]
  · simp only [e.map_prod, e.map_FinSeq, e.map_omega]
  · rw [← e.map_omega, e.forall_mem]
    simp only [← e.map_pfst, ← e.map_psnd, ← e.map_rst, e.eq_iff, e.mem_iff]

theorem map_opT (S : W) : e (opT S) = opT (e S) := by
  rw [opT, opT, e.map_sep (P' := fun p => dom (pfst p) = dom (psnd p) ∧ (∅ ∈ dom (psnd p) →
    app (psnd p) ∅ ⊆ dom (pfst p) → rst (pfst p) (app (psnd p) ∅) ∉ e S)) fun p _ => ?_]
  · simp only [e.map_prod, e.map_FinSeq, e.map_omega]
  · rw [← e.map_empty]
    simp only [← e.map_pfst, ← e.map_psnd, ← e.map_dom, ← e.map_app, ← e.map_rst, e.eq_iff,
      e.mem_iff, e.subset_iff]

theorem map_exT (Z T : W) : e (exT Z T) = exT (e Z) (e T) := by
  rw [exT, exT, e.map_sep (P' := fun p => dom (pfst p) = dom (psnd p) ∧
    opair (pr₁ (psnd p)) (pr₂ (psnd p)) ∈ e T ∧ ∀ i, i ∈ dom (pfst p) → dbl i ∈ dom (pfst p) →
      app (pfst p) i = app (pr₁ (psnd p)) (dbl i)) fun p _ => ?_]
  · simp only [e.map_prod, e.map_FinSeq, e.map_omega]
  · simp only [← e.map_pfst, ← e.map_psnd, ← map_pr₁, ← map_pr₂, ← e.map_dom, e.eq_iff,
      ← e.map_opair, e.mem_iff, e.forall_mem, ← e.map_dbl, ← e.map_app]

end Emb₂

section Clopen

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set `A` of reals is clopen. -/
def IsClopenR (A : V) : Prop := A ⊆ Rl V ∧ ∀ x, x ∈ Rl V → ∃ k, k ∈ (omega : V) ∧ ∀ y, y ∈ Rl V →
  rst y k = rst x k → (y ∈ A ↔ x ∈ A)

/-- The set of the finite restrictions of the elements of the set `A` of reals. -/
noncomputable def segs (A : V) : V :=
  sep (FinSeq omega) fun s => ∃ z, z ∈ A ∧ rst z (dom s) = s

variable {A s x y k : V}

theorem mem_segs : s ∈ segs A ↔ s ∈ FinSeq (omega : V) ∧ ∃ z, z ∈ A ∧ rst z (dom s) = s := mem_sep

theorem rst_mem_segs (hA : A ⊆ Rl V) (hx : x ∈ A) (hk : k ∈ (omega : V)) : rst x k ∈ segs A := by
  have h := mem_Rl.1 (hA x hx)
  exact mem_segs.2 ⟨h.rst_mem_FinSeq hk, x, hx, by rw [dom_rst_branch h hk]⟩

theorem closedRl_segs (hA : IsClopenR A) : closedRl (segs A) = A := SetModel.ext fun x => by
  rw [mem_closedRl]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨k, hk, h1⟩ := hA.2 x hx
    obtain ⟨-, z, hz, h2⟩ := mem_segs.1 (h k hk)
    rw [dom_rst_branch (mem_Rl.1 hx) hk] at h2
    exact (h1 z (hA.1 z hz) h2).1 hz
  · exact fun hx => ⟨hA.1 x hx, fun n hn => rst_mem_segs hA.1 hx hn⟩

/-- A set of reals that is defined by a condition on finitely many digits is clopen. -/
theorem isClopenR_sep {P : V → Prop} (h : ∀ x, x ∈ Rl V → ∃ k, k ∈ (omega : V) ∧ ∀ y, y ∈ Rl V →
    rst y k = rst x k → (P y ↔ P x)) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    IsClopenR (sep (Rl V) P) := ⟨fun _ h => ((mem_sep hP).1 h).1, fun x hx => by
  obtain ⟨k, hk, h1⟩ := h x hx
  exact ⟨k, hk, fun y hy h2 => by
    rw [mem_sep hP, mem_sep hP, and_iff_right hx, and_iff_right hy, h1 y hy h2]⟩⟩

end Clopen

/-- A clopen set `B` of reals of the larger model is the projection of the image of the tree of the
clopen set `A = B ∩ W`. -/
theorem IsClopenR.closedRl_map {W : Type u} {U : Type v} [L.Structure W] [L.Structure U]
    [IsZF W] [IsZF U]
    (e : EndEmb W U) {A : W} {B : U} (hB : IsClopenR B) (hA : A ⊆ Rl W)
    (h : ∀ z, z ∈ Rl W → (e z ∈ B ↔ z ∈ A)) : closedRl (e (segs A)) = B := SetModel.ext fun x => by
  have hz : ∀ z, z ∈ Rl W → e z ∈ Rl U := fun z hz => mem_Rl.2 (e.isReal_iff.2 (mem_Rl.1 hz))
  rw [mem_closedRl]
  constructor
  · rintro ⟨hx, h1⟩
    obtain ⟨k, hk, h2⟩ := hB.2 x hx
    obtain ⟨s, hs, h3⟩ := e.mem_map.1 (h1 k hk)
    obtain ⟨-, z, hzA, h4⟩ := mem_segs.1 hs
    have h5 := congrArg e h4
    rw [e.map_rst, e.map_dom, ← h3, dom_rst_branch (mem_Rl.1 hx) hk] at h5
    exact (h2 _ (hz z (hA z hzA)) h5).1 ((h z (hA z hzA)).2 hzA)
  · intro hxB
    have hx := hB.1 x hxB
    refine ⟨hx, fun n hn => ?_⟩
    obtain ⟨k, hk, h2⟩ := hB.2 x hx
    obtain ⟨N, hN, hnN, hkN⟩ := exists_omega_max hn hk
    obtain ⟨m, hm, rfl⟩ := e.exists_omega hN
    have h3 := (mem_Rl.1 hx).rst (mem_omega_subset hN)
    rw [← e.map_omega] at h3
    obtain ⟨s, hs, h4⟩ := e.exists_fin_func hm h3
    obtain ⟨h5, h6⟩ := pad_mem (mem_FinSeq.2 ⟨m, hm, hs⟩)
    have h7 := congrArg e h6
    rw [e.map_rst, e.map_dom, ← h4, dom_rst_branch (mem_Rl.1 hx) hN] at h7
    have h8 : ∀ i, i ⊆ e m → rst (e (pad s)) i = rst x i := fun i hi => by
      rw [← rst_rst hi, h7, rst_rst hi]
    obtain ⟨i, hi, rfl⟩ := e.exists_omega hn
    rw [← h8 _ hnN, ← e.map_rst, e.mem_iff]
    exact rst_mem_segs hA ((h _ h5).1
      ((h2 _ (hz _ h5) (h8 k ((isOrd_of_mem_omega hN).1 k hkN))).2 hxB)) hi

end DerivedModel
