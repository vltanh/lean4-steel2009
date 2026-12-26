module

public import DerivedModel.Section5.TreeProductionSigma12

/-!
# The search tree of Lemma 5.1

* `CodA`: the relation `A(x, y)`: the real `y` codes a transitive set `N` with two elements `κ̄` and
  `ā`, and there is a filter `g`, generic over `N` for a poset in `H_κ̄^N`, with `x ∈ N[g]` and
  `N[g] ⊨ ψ[x, ā]` (`GenSat`). It is `Σ₁`, as a property of the real that codes `(x, y)`
  (`s1_codA`).
* `srC`, `IsSrB`: the condition of the search tree at its nodes, and the conditions on a branch
  `(x, w, r, s)`. `forall_srC_iff`: a branch of the tree is a sequence with these conditions.
* `holdsAt_of_branch`: a branch gives a generically correct hull, so `ψ(x, a)` holds.
* `exists_char_real`: a definable set of natural numbers is coded by a real.
* `exists_hull_enum`: a countable set that is closed under `F` has an enumeration as in the search
  tree.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

section Calculus

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

open Classical in
theorem s1t_ite {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D1 P) (hf : S1T f) (hg : S1T g) :
    S1T fun A c => if P A c then f A c else g A c := by
  have h1 : S1T fun A c => sep (f A c ∪ g A c) fun x => (P A c ∧ x ∈ f A c) ∨ (¬ P A c ∧ x ∈ g A c) := by
    have h2 : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) :=
      hP.comp (θ := fun i _ c => c i.castSucc) fun i => .var _
    have h3 := hf.comp_init
    have h4 := hg.comp_init
    prove_s1
  refine h1.congr fun A c => SetModel.ext fun x => ?_
  rw [mem_sep, mem_union]
  by_cases h : P A c
  · rw [ite_eq_left h]; tauto
  · rw [ite_eq_right h]; tauto

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_ite ?_ ?_ ?_)

theorem s1t_dbl (hf : S1T f) : S1T fun A c => dbl (f A c) := by
  unfold SetModel.dbl SetModel.natRec
  refine .recV (s1t_ite ?_ ?_ ?_) hf <;> prove_s1

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_dbl ?_)

theorem s1t_evn (hf : S1T f) : S1T fun A c => evn (f A c) := by
  have := hf.comp_init
  unfold SetModel.evn; prove_s1

theorem s1t_odd (hf : S1T f) : S1T fun A c => odd (f A c) := by
  have := hf.comp_init
  unfold SetModel.odd; prove_s1

theorem s1t_pr (hf : S1T f) (hg : S1T g) : S1T fun A c => pr (f A c) (g A c) := by
  have h1 := hg
  unfold SetModel.pr SetModel.natRec
  have h2 := hg.comp_init.comp_init
  refine .recV (s1t_ite ?_ ?_ ?_) hf <;> prove_s1

theorem s1t_ev (hf : S1T f) (hg : S1T g) : S1T fun A c => ev (f A c) (g A c) := by
  have h1 := hf.comp_init.comp_init
  have h2 := h1.comp_init
  have h3 := h2.comp_init
  unfold SetModel.ev SetModel.evStep; prove_s1

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_evn ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_odd ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_pr ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_ev ?_ ?_)

/-- One formula defines the truth of `φ` in a transitive set, at two points, and one its
negation. -/
theorem d1_rIn_pair (φ : L.BoundedFormula Empty 2) (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    D1 fun A c => RIn (f A c) φ ![g A c, h A c] :=
  (D1.rIn φ (t := ![g, h]) hf fun i => by fin_cases i <;> assumption).congr fun A c =>
    iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))

theorem d1_isGenOver (hf : S1T f) (hg : S1T g) (hh : S1T h) (hk : S1T k) :
    D1 fun A c => IsGenOver (f A c) (g A c) (h A c) (k A c) := by
  have g1 := hg.comp_init
  have h1 := hh.comp_init
  have k1 := hk.comp_init
  have g2 := g1.comp_init
  have h2 := h1.comp_init
  have k2 := k1.comp_init
  have g3 := g2.comp_init
  have h3 := h2.comp_init
  refine (show D1 fun A c => k A c ⊆ g A c ∧
    (∀ p, p ∈ k A c → ∀ q, q ∈ g A c → Le (g A c) (h A c) p q → q ∈ k A c) ∧
    (∀ p, p ∈ k A c → ∀ q, q ∈ k A c → ∃ r, r ∈ k A c ∧ Le (g A c) (h A c) r p ∧ Le (g A c) (h A c) r q) ∧
    ∀ D, D ∈ f A c → (∀ p, p ∈ g A c → ∃ d, d ∈ D ∧ Le (g A c) (h A c) d p) → ∃ d, d ∈ D ∧ d ∈ k A c by
      prove_s1).congr fun A c => ?_
  unfold IsGenOver
  refine and_congr_right fun _ => and_congr ⟨fun h p hp q _ => h p q hp, fun h p q hp hpq => h p hp q hpq.2.1 hpq⟩
    (and_congr_left fun _ => ⟨fun h p hp q hq => h p q hp hq, fun h p q hp hq => h p hp q hq⟩)

end Calculus

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_dbl ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_evn ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_odd ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_pr ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_ev ?_ ?_)

/-! ### The nodes and the branches -/

section Nodes

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The composition `s ∘ t` of finite sequences. -/
noncomputable def cmpS (s t : V) : V := lam (dom t) fun j => app s (app t j)

/-- The sequences of the first, second and third components of the values `⟨w, ⟨r, s⟩⟩` of `q`. -/
noncomputable def cp₁ (q : V) : V := lam (dom q) fun i => pfst (app q i)

@[inherit_doc cp₁]
noncomputable def cp₂ (q : V) : V := lam (dom q) fun i => pfst (psnd (app q i))

@[inherit_doc cp₁]
noncomputable def cp₃ (q : V) : V := lam (dom q) fun i => psnd (psnd (app q i))

/-- The condition of the search tree at the nodes `p` and `q` of length `k + 1`. The components of
`q` are an initial segment of a real `w` that codes the pair `(x, y)`, a sequence `r` such that
`(w, r)` is a node of the Shoenfield tree `S`, and a sequence `s` of elements of the hull. -/
def srC (S κ b F e k p q : V) : Prop :=
  (∀ j, j ∈ succ k → dbl j ∈ succ k → app p j = app (cp₁ q) (dbl j)) ∧
  opair (cp₁ q) (cp₂ q) ∈ S ∧ app (cp₃ q) ∅ = κ ∧ (succ ∅ ∈ succ k → app (cp₃ q) (succ ∅) = b) ∧
  (∀ i, i ∈ succ k → succ (succ (dbl i)) ∈ succ k →
    app (cp₃ q) (succ (succ (dbl i))) = app F (cmpS (cp₃ q) (app e i))) ∧
  ∀ n, n ∈ succ k → ∀ m, m ∈ succ k → succ (dbl (pr n m)) ∈ succ k →
    (app (cp₁ q) (succ (dbl (pr n m))) = ∅ ↔ app (cp₃ q) n ∈ app (cp₃ q) m)

/-- The conditions on the branches `(x, w, r, s)` of the search tree. The enumeration `s` need not
be one to one: `s(2k + 2) = F(s ∘ u_k)`, and `F` can take the same value at different finite
sequences. -/
def IsSrB (S κ b F e x w r s : V) : Prop :=
  (∀ j, j ∈ (omega : V) → app x j = app w (dbl j)) ∧
  (∀ k, k ∈ (omega : V) → opair (rst w (succ k)) (rst r (succ k)) ∈ S) ∧
  app s ∅ = κ ∧ app s (succ ∅) = b ∧
  (∀ i, i ∈ (omega : V) → app s (succ (succ (dbl i))) = app F (cmpS s (app e i))) ∧
  ∀ n, n ∈ (omega : V) → ∀ m, m ∈ (omega : V) →
    (app w (succ (dbl (pr n m))) = ∅ ↔ app s n ∈ app s m)

/-- An enumeration of the finite sequences of natural numbers in which the values of the sequence
with the index `i` are less than `i`. -/
def IsEnS (e : V) : Prop := (∀ i, i ∈ (omega : V) → app e i ∈ FinSeq (omega : V) ∧
    ∀ j, j ∈ dom (app e i) → app (app e i) j ∈ i) ∧
  ∀ t, t ∈ FinSeq (omega : V) → ∃ i, i ∈ (omega : V) ∧ app e i = t

variable {f A k S κ b F e x : V}

theorem app_cp₁ {q i : V} (hi : i ∈ dom q) : app (cp₁ q) i = pfst (app q i) := app_lam hi
theorem app_cp₂ {q i : V} (hi : i ∈ dom q) : app (cp₂ q) i = pfst (psnd (app q i)) := app_lam hi
theorem app_cp₃ {q i : V} (hi : i ∈ dom q) : app (cp₃ q) i = psnd (psnd (app q i)) := app_lam hi

theorem dom_rst_omega (hf : IsFunc f omega A) (hk : k ⊆ omega) : dom (rst f k) = k :=
  (hf.rst hk).dom_eq

theorem dom_cp₁ (q : V) : dom (cp₁ q) = dom q := (isFn_lam _).dom_eq
theorem dom_cp₂ (q : V) : dom (cp₂ q) = dom q := (isFn_lam _).dom_eq
theorem dom_cp₃ (q : V) : dom (cp₃ q) = dom q := (isFn_lam _).dom_eq

/-- The restriction of a sequence of values of a definable function. -/
theorem lam_dom_rst {H : V → V} (hf : IsFunc f omega A) (hk : k ⊆ omega)
    (hH : DT fun c : Fin 1 → V => H (c 0)) :
    lam (dom (rst f k)) (fun i => H (app (rst f k) i)) = rst (lam (dom f) fun i => H (app f i)) k := by
  have hH' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => H (f c) := fun h =>
    hH.subst (t := ![_]) fun i => by fin_cases i; assumption
  have h1 : IsFn (lam (dom f) fun i => H (app f i)) (dom f) := isFn_lam _
  have h2 := h1.rst (a := k) (by rw [hf.dom_eq]; exact hk)
  rw [dom_rst_omega hf hk]
  refine (isFn_lam _).ext h2 fun i hi => ?_
  rw [app_lam hi, h1.app_rst (by rw [hf.dom_eq]; exact hk) hi, app_lam (by rw [hf.dom_eq]; exact hk i hi),
    hf.app_rst hk hi]

theorem cp₁_rst (hf : IsFunc f omega A) (hk : k ⊆ omega) : cp₁ (rst f k) = rst (cp₁ f) k :=
  lam_dom_rst hf hk (by prove_def)
theorem cp₂_rst (hf : IsFunc f omega A) (hk : k ⊆ omega) : cp₂ (rst f k) = rst (cp₂ f) k :=
  lam_dom_rst (H := fun z => pfst (psnd z)) hf hk (by prove_def)
theorem cp₃_rst (hf : IsFunc f omega A) (hk : k ⊆ omega) : cp₃ (rst f k) = rst (cp₃ f) k :=
  lam_dom_rst (H := fun z => psnd (psnd z)) hf hk (by prove_def)

/-- **The branches of the search tree.** The conditions at the nodes are the initial segments of the
conditions on the branch. -/
theorem forall_srC_iff (he : IsEnS e) (hx : IsFunc x omega omega) (hf : IsFunc f omega A) :
    (∀ k, k ∈ (omega : V) → srC S κ b F e k (rst x (succ k)) (rst f (succ k))) ↔
      IsSrB S κ b F e x (cp₁ f) (cp₂ f) (cp₃ f) := by
  have hs : ∀ {k}, k ∈ (omega : V) → succ k ⊆ omega := fun hk => mem_omega_subset (succ_mem_omega hk)
  have h1 : IsFn (cp₁ f) omega := by
    have h : IsFn (cp₁ f) (dom f) := isFn_lam _
    rwa [hf.dom_eq] at h
  have h3 : IsFn (cp₃ f) omega := by
    have h : IsFn (cp₃ f) (dom f) := isFn_lam _
    rwa [hf.dom_eq] at h
  have hl : ∀ k : V, k ∈ succ k := fun k => mem_succ.2 (.inr rfl)
  have h0 : ∀ {k : V}, k ∈ (omega : V) → ∅ ∈ succ k := fun hk => empty_mem_succ hk
  have hcm : ∀ {k i}, k ∈ (omega : V) → i ∈ succ k →
      cmpS (rst (cp₃ f) (succ k)) (app e i) = cmpS (cp₃ f) (app e i) := fun {k i} hk hi => by
    refine lam_congr fun j hj => ?_
    have h4 := (he.1 i (hs hk i hi)).2 j hj
    exact h3.app_rst (hs hk) ((isOrd_of_mem_omega (succ_mem_omega hk)).1 i hi _ h4)
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun k hk => ?_, ?_, ?_, fun i hi => ?_, fun n hn m hm => ?_⟩
    · have hd := dbl_mem hj
      have hjd : j ∈ succ (dbl j) := ((isOrd_of_mem_omega hj).mem_succ_iff (isOrd_of_mem_omega hd)).2
        (subset_dbl hj)
      have h4 := (h _ hd).1 j hjd (hl _)
      rwa [cp₁_rst hf (hs hd), hx.app_rst (hs hd) hjd, h1.app_rst (hs hd) (hl _)] at h4
    · have h4 := (h k hk).2.1
      rwa [cp₁_rst hf (hs hk), cp₂_rst hf (hs hk)] at h4
    · have h4 := (h ∅ empty_mem_omega).2.2.1
      rwa [cp₃_rst hf (hs empty_mem_omega), h3.app_rst (hs empty_mem_omega) (hl _)] at h4
    · have h5 := succ_mem_omega (empty_mem_omega (V := V))
      have h4 := (h _ h5).2.2.2.1 (hl _)
      rwa [cp₃_rst hf (hs h5), h3.app_rst (hs h5) (hl _)] at h4
    · have h5 := succ_mem_omega (succ_mem_omega (dbl_mem hi))
      have hid : i ∈ succ (succ (succ (dbl i))) := mem_succ.2 (.inl (mem_succ.2 (.inl
        (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hi))).2 (subset_dbl hi)))))
      have h4 := (h _ h5).2.2.2.2.1 i hid (hl _)
      rwa [cp₃_rst hf (hs h5), h3.app_rst (hs h5) (hl _), hcm h5 hid] at h4
    · have hp := pr_mem hn hm
      have h5 := succ_mem_omega (dbl_mem hp)
      have h6 : ∀ {z}, z ∈ pr n m → z ∈ succ (succ (dbl (pr n m))) := fun hz =>
        mem_succ.2 (.inl (mem_succ.2 (.inl (subset_dbl hp _ hz))))
      have h4 := (h _ h5).2.2.2.2.2 n (h6 (mem_pr hn hm).1) m (h6 (mem_pr hn hm).2) (hl _)
      rwa [cp₃_rst hf (hs h5), cp₁_rst hf (hs h5), h3.app_rst (hs h5) (h6 (mem_pr hn hm).1),
        h3.app_rst (hs h5) (h6 (mem_pr hn hm).2), h1.app_rst (hs h5) (hl _)] at h4
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩ k hk
    unfold srC
    rw [cp₁_rst hf (hs hk), cp₂_rst hf (hs hk), cp₃_rst hf (hs hk)]
    refine ⟨fun j hj hd => ?_, a2 k hk, ?_, fun h5 => ?_, fun i hi hd => ?_, fun n hn m hm hd => ?_⟩
    · rw [hx.app_rst (hs hk) hj, h1.app_rst (hs hk) hd]; exact a1 j (hs hk j hj)
    · rw [h3.app_rst (hs hk) (h0 hk)]; exact a3
    · rw [h3.app_rst (hs hk) h5]; exact a4
    · rw [h3.app_rst (hs hk) hd, hcm hk hi]; exact a5 i (hs hk i hi)
    · rw [h3.app_rst (hs hk) hn, h3.app_rst (hs hk) hm, h1.app_rst (hs hk) hd]
      exact a6 n (hs hk n hn) m (hs hk m hm)

end Nodes

/-! ### The relation `A` -/

section Relation

variable {V : Type u} [L.Structure V] [IsZF V]

/-- There is a filter `g`, generic over the transitive set `N` for a poset `P ∈ H_k^N`, with
`x ∈ N[g]` and `N[g] ⊨ ψ[x, a]`. -/
def GenSat (ψ : L.BoundedFormula Empty 2) (N k a x : V) : Prop :=
  IsTrans N ∧ k ∈ N ∧ a ∈ N ∧ ∃ P R g, opair P R ∈ N ∧ IsPoset P R ∧
    (∃ f α, f ∈ N ∧ α ∈ k ∧ IsInj f (tc P) α) ∧ IsGenOver N P R g ∧ x ∈ repl N (ev g) ∧
      RIn (repl N (ev g)) ψ ![x, a]

/-- The relation `A(x, y)` of the proof of Lemma 5.1: the real `y` codes a transitive set `N` with
two elements `κ̄` and `ā`, and there is a filter `g`, generic over `N` for a poset in `H_κ̄^N`, with
`x ∈ N[g]` and `N[g] ⊨ ψ[x, ā]`. The code `y` describes an enumeration `c` of `N` with `c(0) = κ̄`
and `c(1) = ā`: `c(n) ∈ c(m)` if and only if `y` is `0` at the code `pr n m = 2^n (2m + 1)` of the
pair.

The paper asks in addition that `N` satisfies the `Σ₅` consequences of ZFC. This clause can be left
out, because the values of names and the truth in `N[g]` are defined for every transitive set `N`.
The paper also asks that the enumeration is an isomorphism of a relation on `ω` with `N`. Here it
can take a value more than once, as the enumerations of the hulls in the search tree do
(`IsSrB`). -/
def CodA (ψ : L.BoundedFormula Empty 2) (x y : V) : Prop :=
  ∃ N c, IsFunc c omega N ∧ (∀ z, z ∈ N → ∃ n, n ∈ (omega : V) ∧ app c n = z) ∧
    (∀ n, n ∈ (omega : V) → ∀ m, m ∈ (omega : V) → (app c n ∈ app c m ↔ app y (pr n m) = ∅)) ∧
      GenSat ψ N (app c ∅) (app c (succ ∅)) x

end Relation

section RelationS1

theorem s1_genSat (ψ : L.BoundedFormula Empty 2) :
    S1 fun (A : ZModel.{u}) (c : Fin 4 → A) => GenSat ψ (c 0) (c 1) (c 2) (c 3) := by
  have h1 : S1 fun (A : ZModel.{u}) (c : Fin 7 → A) => IsTrans (c 0) ∧ c 1 ∈ c 0 ∧ c 2 ∈ c 0 ∧
      opair (c 4) (c 5) ∈ c 0 ∧ IsPoset (c 4) (c 5) ∧
        (∃ f, f ∈ c 0 ∧ ∃ α, α ∈ c 1 ∧ IsInj f (tc (c 4)) α) ∧ IsGenOver (c 0) (c 4) (c 5) (c 6) ∧
          c 3 ∈ repl (c 0) (ev (c 6)) ∧ RIn (repl (c 0) (ev (c 6))) ψ ![c 3, c 2] := by
    refine D1.pos ?_
    have h2 : S1T fun (A : ZModel.{u}) (c : Fin 7 → A) => repl (c 0) (ev (c 6)) := by prove_s1
    refine .and (by prove_s1) <| .and (by prove_s1) <| .and (by prove_s1) <| .and (by prove_s1) <|
      .and (by prove_s1) <| .and (by prove_s1) <| .and ?_ <| .and (.mem (.var 3) h2) ?_
    · exact d1_isGenOver (.var 0) (.var 4) (.var 5) (.var 6)
    · exact d1_rIn_pair ψ h2 (.var 3) (.var 2)
  exact S1.ex (P := fun A (c : Fin 4 → A) P => ∃ R g, IsTrans (c 0) ∧ c 1 ∈ c 0 ∧ c 2 ∈ c 0 ∧
      opair P R ∈ c 0 ∧ IsPoset P R ∧ (∃ f, f ∈ c 0 ∧ ∃ α, α ∈ c 1 ∧ IsInj f (tc P) α) ∧
        IsGenOver (c 0) P R g ∧ c 3 ∈ repl (c 0) (ev g) ∧ RIn (repl (c 0) (ev g)) ψ ![c 3, c 2])
    (S1.ex (P := fun A (c : Fin 5 → A) R => ∃ g, IsTrans (c 0) ∧ c 1 ∈ c 0 ∧ c 2 ∈ c 0 ∧
      opair (c 4) R ∈ c 0 ∧ IsPoset (c 4) R ∧ (∃ f, f ∈ c 0 ∧ ∃ α, α ∈ c 1 ∧ IsInj f (tc (c 4)) α) ∧
        IsGenOver (c 0) (c 4) R g ∧ c 3 ∈ repl (c 0) (ev g) ∧ RIn (repl (c 0) (ev g)) ψ ![c 3, c 2])
      (S1.ex (P := fun A (c : Fin 6 → A) g => IsTrans (c 0) ∧ c 1 ∈ c 0 ∧ c 2 ∈ c 0 ∧
        opair (c 4) (c 5) ∈ c 0 ∧ IsPoset (c 4) (c 5) ∧
          (∃ f, f ∈ c 0 ∧ ∃ α, α ∈ c 1 ∧ IsInj f (tc (c 4)) α) ∧ IsGenOver (c 0) (c 4) (c 5) g ∧
            c 3 ∈ repl (c 0) (ev g) ∧ RIn (repl (c 0) (ev g)) ψ ![c 3, c 2]) h1)) |>.congr fun A c => by
    unfold GenSat
    constructor
    · rintro ⟨h2, h3, h4, P, R, g, h5, h6, ⟨f, α, hf, hα, h7⟩, h8, h9, h10⟩
      exact ⟨P, R, g, h2, h3, h4, h5, h6, ⟨f, hf, α, hα, h7⟩, h8, h9, h10⟩
    · rintro ⟨P, R, g, h2, h3, h4, h5, h6, ⟨f, hf, α, hα, h7⟩, h8, h9, h10⟩
      exact ⟨h2, h3, h4, P, R, g, h5, h6, ⟨f, α, hf, hα, h7⟩, h8, h9, h10⟩

/-- The relation `A` is `Σ₁`, as a property of the real that codes the pair `(x, y)`. -/
theorem s1_codA (ψ : L.BoundedFormula Empty 2) :
    S1 fun (A : ZModel.{u}) (c : Fin 1 → A) => CodA ψ (evn (c 0)) (odd (c 0)) := by
  have h1 : S1 fun (A : ZModel.{u}) (c : Fin 3 → A) => IsFunc (c 2) omega (c 1) ∧
      (∀ z, z ∈ c 1 → ∃ n, n ∈ (omega : A) ∧ app (c 2) n = z) ∧
      ∀ n, n ∈ (omega : A) → ∀ m, m ∈ (omega : A) →
        (app (c 2) n ∈ app (c 2) m ↔ app (odd (c 0)) (pr n m) = ∅) := D1.pos (by prove_s1)
  have h2 : S1 fun (A : ZModel.{u}) (c : Fin 3 → A) =>
      GenSat ψ (c 1) (app (c 2) ∅) (app (c 2) (succ ∅)) (evn (c 0)) :=
    S1.comp (s1_genSat ψ) (θ := ![fun _ c => c 1, fun _ c => SetModel.app (c 2) ∅,
      fun _ c => SetModel.app (c 2) (SetModel.succ ∅), fun _ c => SetModel.evn (c 0)]) fun i => by
        fin_cases i
        exacts [.var 1, S1T.app (.var 2) .empty, S1T.app (.var 2) (.succ .empty), s1t_evn (.var 0)]
  exact (S1.ex (P := fun A (c : Fin 1 → A) N => ∃ b, (IsFunc b omega N ∧
      (∀ z, z ∈ N → ∃ n, n ∈ (omega : A) ∧ app b n = z) ∧
      ∀ n, n ∈ (omega : A) → ∀ m, m ∈ (omega : A) →
        (app b n ∈ app b m ↔ app (odd (c 0)) (pr n m) = ∅)) ∧
          GenSat ψ N (app b ∅) (app b (succ ∅)) (evn (c 0)))
    (S1.ex (P := fun A (c : Fin 2 → A) b => (IsFunc b omega (c 1) ∧
      (∀ z, z ∈ c 1 → ∃ n, n ∈ (omega : A) ∧ app b n = z) ∧
      ∀ n, n ∈ (omega : A) → ∀ m, m ∈ (omega : A) →
        (app b n ∈ app b m ↔ app (odd (c 0)) (pr n m) = ∅)) ∧
          GenSat ψ (c 1) (app b ∅) (app b (succ ∅)) (evn (c 0))) (h1.and h2))).congr fun A c =>
    exists_congr fun N => exists_congr fun b =>
      ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

end RelationS1

/-! ### Branches give generically correct hulls -/

section Branch

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {κ M σ F a b e x w r s S : V}
  {φ ψ : L.BoundedFormula Empty 2}

/-- The values of a branch are closed under the function `F`. -/
theorem IsSrB.closed (he : IsEnS e) (hs : IsFunc s omega M) (hB : IsSrB S κ b F e x w r s) {t : V}
    (ht : t ∈ FinSeq (ran s)) : app F t ∈ ran s := by
  obtain ⟨m, hm, ht⟩ := mem_FinSeq.1 ht
  have hr : ∀ i, i ∈ (omega : V) → app s i ∈ ran s := fun i hi => mem_ran.2 ⟨i, hs.opair_app_mem hi⟩
  -- the indices of the values
  obtain ⟨u, hu, h1⟩ := exists_fn (R := fun j i => i ∈ (omega : V) ∧ app s i = app t j) m fun j hj => by
    obtain ⟨i, hi⟩ := mem_ran.1 (ht.app_mem hj)
    have h2 := (opair_mem_prod.1 (hs.1 _ hi)).1
    exact ⟨i, h2, ((hs.opair_mem_iff h2).1 hi).symm⟩
  obtain ⟨i, hi, rfl⟩ := he.2 u (mem_FinSeq.2 ⟨m, hm, hu.isFunc fun j hj => (h1 j hj).1⟩)
  have h2 : cmpS s (app e i) = t := by
    have h3 : IsFn (cmpS s (app e i)) (dom (app e i)) := isFn_lam _
    rw [hu.dom_eq] at h3
    refine h3.ext ht.isFn fun j hj => ?_
    rw [cmpS, app_lam (hu.dom_eq.symm ▸ hj)]; exact (h1 j hj).2
  rw [← h2, ← hB.2.2.2.2.1 i hi]
  exact hr _ (succ_mem_omega (succ_mem_omega (dbl_mem hi)))

/-- **A branch gives a generically correct hull.** The values of a branch form a hull `X` that is
closed under `F`, so `σ''X` is generically correct. Its collapse is the set `N` that the branch
codes, and `N[g] ⊨ ψ[x, ā]`. So `ψ(x, a)` holds in the universe. -/
theorem holdsAt_of_branch (h : HullEmb n κ M σ) (hF : ClubCorrect φ a κ M σ F) (hba : app σ b = a)
    (hψ : ψ = φ ∨ ψ = ∼φ) (he : IsEnS e) (hx : x ∈ Rl V) (hs : IsFunc s omega M)
    (hB : IsSrB S κ b F e x w r s) (hA : CodA ψ x (odd w)) : HoldsAt ψ x a := by
  have h0 := empty_mem_omega (V := V)
  have h1 := succ_mem_omega h0
  obtain ⟨-, -, hB0, hB1, -, hBE⟩ := id hB
  have hr : ∀ i, i ∈ (omega : V) → app s i ∈ ran s := fun i hi => mem_ran.2 ⟨i, hs.opair_app_mem hi⟩
  have hr' : ∀ {z}, z ∈ ran s → ∃ i, i ∈ (omega : V) ∧ app s i = z := fun {z} hz => by
    obtain ⟨i, hi⟩ := mem_ran.1 hz
    have h2 := (opair_mem_prod.1 (hs.1 _ hi)).1
    exact ⟨i, h2, ((hs.opair_mem_iff h2).1 hi).symm⟩
  have hrM : ran s ⊆ M := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := hr' hz; exact hs.app_mem hi
  have hcount : ran s ≼ᶜ omega := by
    have h2 : ran s ⊆ repl omega (app s) := fun z hz => by
      obtain ⟨i, hi, rfl⟩ := hr' hz; exact (mem_repl).2 ⟨i, hi, rfl⟩
    exact (leC_of_subset h2).trans (repl_leC_of_leC_ord isOrd_omega (.refl _) (by prove_def))
  obtain ⟨-, -, -, N', c', hN', hc', hcs', hcm', hcor⟩ := hF.2 _ hrM hcount (hB0 ▸ hr _ h0)
    ⟨b, hB1 ▸ hr _ h1, hba⟩ fun t ht => hB.closed he hs ht
  obtain ⟨N, c, hc, hcs, hcm, hN, -, -, P, R, g, hPR, hpo, hinj, hg, hxg, hT⟩ := hA
  have hX : ∀ {i}, i ∈ (omega : V) → app σ (app s i) ∈ repl (ran s) (app σ) := fun hi =>
    (mem_repl).2 ⟨_, hr _ hi, rfl⟩
  have hE : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) →
      (app c' (app σ (app s i)) ∈ app c' (app σ (app s j)) ↔ app c i ∈ app c j) := fun {i j} hi hj => by
    rw [← hcm' _ _ (hX hi) (hX hj), h.elem.mem_app_iff (hs.app_mem hi) (hs.app_mem hj), hcm i hi j hj,
      ← hBE i hi j hj, app_odd (pr_mem hi hj)]
  have hcs'' : ∀ {z}, z ∈ N' → ∃ i, i ∈ (omega : V) ∧ app c' (app σ (app s i)) = z := fun {z} hz => by
    obtain ⟨v, hv, rfl⟩ := hcs' z hz
    obtain ⟨v, hv', rfl⟩ := (mem_repl).1 hv
    obtain ⟨i, hi, rfl⟩ := hr' hv'
    exact ⟨i, hi, rfl⟩
  -- the two collapses agree
  have hcc : ∀ i, i ∈ (omega : V) → app c' (app σ (app s i)) = app c i := by
    have h2 : ∀ z : V, ∀ i, i ∈ (omega : V) → app s i = z → app c' (app σ (app s i)) = app c i := by
      intro z
      refine mem_induction (P := fun z => ∀ i, i ∈ (omega : V) → app s i = z →
        app c' (app σ (app s i)) = app c i) (by prove_def) (fun z ih i hi hz => ?_) z
      subst hz
      have hsm : ∀ {j}, j ∈ (omega : V) → app c j ∈ app c i → app s j ∈ app s i := fun hj h3 =>
        (h.elem.mem_app_iff (hs.app_mem hj) (hs.app_mem hi)).1
          ((hcm' _ _ (hX hj) (hX hi)).2 ((hE hj hi).2 h3))
      refine SetModel.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := hcs'' (hN' _ (hc'.app_mem (hX hi)) v hv)
        have h3 := (hE hj hi).1 hv
        rw [ih _ (hsm hj h3) j hj rfl]; exact h3
      · obtain ⟨j, hj, rfl⟩ := hcs v (hN _ (hc.app_mem hi) v hv)
        rw [← ih _ (hsm hj hv) j hj rfl]; exact (hE hj hi).2 hv
    exact fun i hi => h2 _ i hi rfl
  have hNN : N' = N := SetModel.ext fun z => by
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := hcs'' hz
      rw [hcc i hi]; exact hc.app_mem hi
    · intro hz
      obtain ⟨i, hi, rfl⟩ := hcs z hz
      rw [← hcc i hi]; exact hc'.app_mem (hX hi)
  subst hNN
  have hκ : app c' κ = app c ∅ := by rw [← hcc _ h0, hB0, h.app_κ]
  have ha : app c' a = app c (succ ∅) := by rw [← hcc _ h1, hB1, hba]
  have key := hcor P R g hPR hpo (by rwa [hκ]) hg x hx hxg
  rw [ha] at key
  rcases hψ with rfl | rfl
  · exact key.1 hT
  · exact holdsAt_not.2 fun h2 => hT (key.2 h2)

end Branch

/-! ### Generically correct hulls give branches -/

section Enumerations

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A definable set of natural numbers is coded by a real. -/
theorem exists_char_real {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) :
    ∃ y, y ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → (app y k = ∅ ↔ P k) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun h => DP.comp₁ hP h
  obtain ⟨y, hy, h⟩ := exists_fn (R := fun k z => z ∈ (omega : V) ∧ (z = ∅ ↔ P k)) (omega : V)
    fun k _ => by
      by_cases h : P k
      · exact ⟨∅, empty_mem_omega, fun _ => h, fun _ => rfl⟩
      · exact ⟨succ ∅, succ_mem_omega empty_mem_omega, fun h' => (succ_ne_empty _ h').elim,
          fun h' => (h h').elim⟩
  exact ⟨y, mem_Rl.2 (hy.isFunc fun k hk => (h k hk).1), fun k hk => (h k hk).2⟩

/-- There is an enumeration of the finite sequences as it is used in the search tree. -/
theorem exists_isEnS : ∃ e : V, IsEnS e := by
  have h0 := empty_mem_omega (V := V)
  have hd0 : dom (∅ : V) = ∅ := dom_empty
  have hF0 : ∅ ∈ FinSeq (omega : V) := empty_mem_FinSeq _
  obtain ⟨w, -, hw, hw'⟩ := exists_enum_omega (∅ : V) (FinSeq_omega_leC (V := V))
  have hw : ∀ m, m ∈ (omega : V) → app w m ∈ FinSeq (omega : V) := fun m hm =>
    (hw m hm).elim id fun h => h ▸ hF0
  obtain ⟨e, -, he⟩ := exists_fn (R := fun i t => t ∈ FinSeq (omega : V) ∧ (∀ j, j ∈ dom t → app t j ∈ i) ∧
      ∀ m k, m ∈ (omega : V) → k ∈ (omega : V) → i = pr m k →
        (∀ j, j ∈ dom (app w m) → app (app w m) j ∈ i) → t = app w m) (omega : V) fun i _ => by
    by_cases h : ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ i = pr m k ∧
      ∀ j, j ∈ dom (app w m) → app (app w m) j ∈ i
    · obtain ⟨m, k, hm, hk, rfl, h⟩ := h
      exact ⟨_, hw m hm, h, fun m' k' hm' hk' h' _ => by rw [(pr_inj hm hk hm' hk' h').1]⟩
    · refine ⟨∅, hF0, fun j hj => ?_, fun m k hm hk h1 h2 => (h ⟨m, k, hm, hk, h1, h2⟩).elim⟩
      rw [hd0] at hj; exact (notMem_empty _ hj).elim
  refine ⟨e, fun i hi => ⟨(he i hi).1, (he i hi).2.1⟩, fun t ht => ?_⟩
  obtain ⟨m, hm, rfl⟩ := hw' t ht
  -- a bound of the values
  obtain ⟨k, hk, h1⟩ : ∃ k, k ∈ (omega : V) ∧ ∀ j, j ∈ dom (app w m) → app (app w m) j ∈ k := by
    refine (FinSeq_induction (M := (omega : V))
      (Q := fun t => t ∈ FinSeq (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ ∀ j, j ∈ dom t → app t j ∈ k)
        ⟨hF0, ∅, h0, fun j hj => ?_⟩ (fun s x hx ih => ?_) ht).2
    · rw [hd0] at hj; exact (notMem_empty _ hj).elim
    · obtain ⟨hs, k, hk, h1⟩ := ih
      have hs' := (mem_FinSeq_dom hs).2
      refine ⟨snoc_mem_FinSeq hs hx, k ∪ succ x, isOrd_omega.union_mem hk (succ_mem_omega hx), fun j hj => ?_⟩
      rw [dom_snoc hs hx] at hj
      rcases mem_succ.1 hj with hj | rfl
      · rw [app_snoc_of_mem hs' hx hj]; exact mem_union.2 (.inl (h1 j hj))
      · rw [app_snoc_last hs' hx]; exact mem_union.2 (.inr (mem_succ.2 (.inr rfl)))
  refine ⟨pr m k, pr_mem hm hk, (he _ (pr_mem hm hk)).2.2 m k hm hk rfl fun j hj => ?_⟩
  exact (isOrd_of_mem_omega (pr_mem hm hk)).1 _ (mem_pr hm hk).2 _ (h1 j hj)

/-- **An enumeration of a hull.** A countable set `X` that is closed under `F` has an enumeration
that satisfies the conditions of the search tree. -/
theorem exists_hull_enum {X F κ b e : V} (hX : X ≼ᶜ omega) (he : IsEnS e) (hκ : κ ∈ X) (hb : b ∈ X)
    (hF : ∀ t, t ∈ FinSeq X → app F t ∈ X) : ∃ s, IsFunc s omega X ∧
      (∀ z, z ∈ X → ∃ i, i ∈ (omega : V) ∧ app s i = z) ∧ app s ∅ = κ ∧ app s (succ ∅) = b ∧
        ∀ i, i ∈ (omega : V) → app s (succ (succ (dbl i))) = app F (cmpS s (app e i)) := by
  have h0 := empty_mem_omega (V := V)
  obtain ⟨q, -, hq, hq'⟩ := exists_enum_omega κ hX
  have hq : ∀ m, m ∈ (omega : V) → app q m ∈ X := fun m hm => (hq m hm).elim id fun h => h ▸ hκ
  -- the composition of a long sequence with the sequences of the enumeration
  have hc : ∀ {t n i}, IsFunc t n X → n ∈ (omega : V) → i ∈ (omega : V) → i ⊆ n →
      cmpS t (app e i) ∈ FinSeq X := fun {t n i} ht hn hi hin => by
    obtain ⟨h1, h2⟩ := he.1 i hi
    obtain ⟨m, hm, h3⟩ := mem_FinSeq.1 h1
    refine mem_FinSeq.2 ⟨m, hm, ?_⟩
    have h4 : IsFn (cmpS t (app e i)) (dom (app e i)) := isFn_lam _
    rw [h3.dom_eq] at h4
    refine h4.isFunc fun j hj => ?_
    have hj' : j ∈ dom (app e i) := h3.dom_eq.symm ▸ hj
    rw [cmpS, app_lam hj']
    exact ht.app_mem (hin _ (h2 j hj'))
  have hsub : ∀ {i}, i ∈ (omega : V) → i ⊆ succ (succ (dbl i)) := fun hi z hz =>
    mem_succ.2 (.inl (mem_succ.2 (.inl (subset_dbl hi z hz))))
  -- the next value
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun t z => z ∈ X ∧ (dom t = ∅ → z = κ) ∧ (dom t = succ ∅ → z = b) ∧
      (∀ i, i ∈ (omega : V) → dom t = succ (succ (dbl i)) → z = app F (cmpS t (app e i))) ∧
        ∀ i, i ∈ (omega : V) → dom t = succ (succ (succ (dbl i))) → z = app q i) (FinSeq X) fun t ht => by
    obtain ⟨n, hn, htn⟩ := mem_FinSeq.1 ht
    rw [htn.dom_eq]
    rcases omega_cases hn with rfl | ⟨m, hm, rfl⟩
    · exact ⟨κ, hκ, fun _ => rfl, fun h => (succ_ne_empty _ h.symm).elim,
        fun i _ h => (succ_ne_empty _ h.symm).elim, fun i _ h => (succ_ne_empty _ h.symm).elim⟩
    rcases omega_cases hm with rfl | ⟨l, hl, rfl⟩
    · exact ⟨b, hb, fun h => (succ_ne_empty _ h).elim, fun _ => rfl,
        fun i _ h => (succ_ne_empty _ (succ_inj h).symm).elim,
        fun i _ h => (succ_ne_empty _ (succ_inj h).symm).elim⟩
    obtain ⟨i, hi, rfl | rfl⟩ := dbl_cases hl
    · refine ⟨_, hF _ (hc htn hn hi (hsub hi)), fun h => (succ_ne_empty _ h).elim,
        fun h => (succ_ne_empty _ (succ_inj h)).elim, fun j hj h => ?_, fun j hj h => ?_⟩
      · rw [dbl_inj hi hj (succ_inj (succ_inj h))]
      · exact (dbl_ne hi hj (succ_inj (succ_inj h))).elim
    · refine ⟨_, hq i hi, fun h => (succ_ne_empty _ h).elim,
        fun h => (succ_ne_empty _ (succ_inj h)).elim, fun j hj h => ?_, fun j hj h => ?_⟩
      · exact (dbl_ne hj hi (succ_inj (succ_inj h)).symm).elim
      · rw [dbl_inj hi hj (succ_inj (succ_inj (succ_inj h)))]
  -- the recursion
  obtain ⟨f, -, hf0, hf⟩ := exists_rec_omega (∅ : V) (T := fun _ t => snoc t (app G t)) (by prove_def)
  have h1 : ∀ n, n ∈ (omega : V) → app f n ∈ FinSeq X ∧ dom (app f n) = n := fun n hn => by
    refine omega_induction (P := fun n => app f n ∈ FinSeq X ∧ dom (app f n) = n) (by prove_def)
      ⟨by rw [hf0]; exact empty_mem_FinSeq _, by rw [hf0, dom_empty]⟩ (fun n hn ih => ?_) hn
    rw [hf n hn, dom_snoc ih.1 (hG _ ih.1).1, ih.2]
    exact ⟨snoc_mem_FinSeq ih.1 (hG _ ih.1).1, rfl⟩
  have hs : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => app G (app f n)) n = app G (app f n) :=
    fun hn => app_lam hn
  have h2 : ∀ n, n ∈ (omega : V) → ∀ j, j ∈ n → app (app f n) j = app G (app f j) := fun n hn => by
    refine omega_induction (P := fun n => ∀ j, j ∈ n → app (app f n) j = app G (app f j)) (by prove_def)
      (fun j hj => (notMem_empty _ hj).elim) (fun n hn ih j hj => ?_) hn
    obtain ⟨h3, h4⟩ := h1 n hn
    have h5 := (mem_FinSeq_dom h3).2
    rw [h4] at h5
    rw [hf n hn]
    rcases mem_succ.1 hj with hj | rfl
    · rw [app_snoc_of_mem h5 (hG _ h3).1 hj]; exact ih j hj
    · rw [app_snoc_last h5 (hG _ h3).1]
  have h3 : ∀ {n}, n ∈ (omega : V) → app G (app f n) ∈ X := fun hn => (hG _ (h1 _ hn).1).1
  refine ⟨lam omega fun n => app G (app f n), (isFn_lam _).isFunc fun n hn => by rw [hs hn]; exact h3 hn,
    fun z hz => ?_, ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hq' z hz
    have h4 := succ_mem_omega (succ_mem_omega (succ_mem_omega (dbl_mem hi)))
    exact ⟨_, h4, by rw [hs h4]; exact (hG _ (h1 _ h4).1).2.2.2.2 i hi (h1 _ h4).2⟩
  · rw [hs h0]; exact (hG _ (h1 _ h0).1).2.1 (h1 _ h0).2
  · have h4 := succ_mem_omega h0
    rw [hs h4]; exact (hG _ (h1 _ h4).1).2.2.1 (h1 _ h4).2
  · have h4 := succ_mem_omega (succ_mem_omega (dbl_mem hi))
    rw [hs h4, (hG _ (h1 _ h4).1).2.2.2.1 i hi (h1 _ h4).2]
    refine congrArg (app F) (lam_congr fun j hj => ?_)
    have h5 := (he.1 i hi).2 j hj
    rw [h2 _ h4 _ (hsub hi _ h5), hs (mem_omega_subset hi _ h5)]

end Enumerations

end DerivedModel
