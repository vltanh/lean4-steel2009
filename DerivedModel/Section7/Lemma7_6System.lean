module

public import DerivedModel.Section7.GenericUltrapower
public import DerivedModel.Section7.Lemma7_6Clauses

/-!
# The clauses for the filters of Lemma 7.6

Let `l` be a limit of Woodin cardinals, `α` an ordinal and `b ∈ ℚ_{<l}`. The proof of Lemma 7.6 of
J. R. Steel, *The derived model theorem*, looks for a pair of filters: a filter `H` on `Col(ω, <l)` and a filter
`G ∋ b` on the tower `ℚ_{<l}`, such that `α` is in the well-founded part of `Ult(V, G)` and the reals of
`Ult(V, G)` are those of the models `V[H ↾ β]`, `β < l`. This file writes the conditions on `H` and `G` as a
set of clauses (`cl76`).

* `GoodWd l b δ`: the ordinal `δ < l` is a successor Woodin cardinal with `⋃b ∈ V_δ`.
* `Fords l α`: the functions of `V` with domain in `ℚ_{<l}` and with ordinals `≤ α` as values.
  `Freals l`: those with reals as values. `Nreals l`: names for sets of pairs of numbers, for the posets
  `Col(ω, <β)`, `β < l`.
* `IsPair l α b H G F E`: the properties of the filters `H` and `G`, of a relation `F` between the ordinals
  `β ≤ α` and the functions that represent them in `Ult(V, G)`, and of the relation `E` between a function
  that represents a real and a name for the same real.
* `satX_cl76`: the clauses express these properties. `UT.cl76`: the set of the clauses is definable from
  `l`, `α` and `b` by the same formula in all models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The ordinal `δ < l` is a successor Woodin cardinal with `⋃b ∈ V_δ`. -/
def GoodWd (l b δ : V) : Prop := δ ∈ l ∧ IsSuccWoodin δ ∧ sUnion b ∈ Vs δ

/-- The functions with domain in `ℚ_{<l}` and values in `α + 1`. -/
noncomputable def Fords (l α : V) : V := fnS (condQ l) (succ α)

/-- The functions with domain in `ℚ_{<l}` and with reals as values. -/
noncomputable def Freals (l : V) : V := fnS (condQ l) (Rl V)

/-- The subsets of `(ω × ω) × Col(ω, <β)`, for `β < l`. -/
noncomputable def Nreals (l : V) : V :=
  bigU l fun β => power (prod (prod omega omega) (colP β))

theorem mem_Nreals {l t : V} :
    t ∈ Nreals l ↔ ∃ β, β ∈ l ∧ t ⊆ prod (prod omega omega) (colP β) := by
  rw [Nreals, mem_bigU]; simp only [mem_power]

/-- The formula "`x` is not a real". -/
noncomputable def notRealF : L.BoundedFormula Empty 1 :=
  Classical.choose (show UP.{u} fun A (c : Fin 1 → A) => c 0 ∉ Rl A by prove_up)

theorem realize_notRealF {A : Type u} [L.Structure A] [IsZF A] (x : A) :
    notRealF.{u}.Realize Empty.elim ![x] ↔ x ∉ Rl A :=
  (Classical.choose_spec (show UP.{u} fun A (c : Fin 1 → A) => c 0 ∉ Rl A by prove_up) ⟨A⟩ ![x]).symm

/-- The condition `p` of `Col(ω, <l)` forces that the set with the name `selN t` is not a real. -/
def RefutesReal (l p t : V) : Prop :=
  Forces (colP l) (colR l) notRealF.{u} p ![selN t]

/-- The relation `f(x) = f'(x)` for all elements `x` of `c`, where `c` refines the domains. -/
def KEq (c f f' : V) : Prop := Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f = kk x f'

/-- The relation `f(x) ∈ f'(x)` for all elements `x` of `c`, where `c` refines the domains. -/
def KMem (c f f' : V) : Prop := Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f ∈ kk x f'

/-- The relation `f(x) ∉ f'(x)` for all elements `x` of `c`, where `c` refines the domains. -/
def KNot (c f f' : V) : Prop := Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f ∉ kk x f'

/-- The value of the real `f(x)` at `n` is `m`, for all elements `x` of `c`. -/
def KVal (c f n m : V) : Prop := Pr c (dom f) ∧ ∀ x, x ∈ c → app (kk x f) n = m

/-- The properties of the filters `H` on `Col(ω, <l)` and `G` on `ℚ_{<l}`, of the relation `F` between
ordinals `β ≤ α` and the functions that represent them, and of the relation `E` between functions and names
that represent the same real. -/
structure IsPair (l α b : V) (H G : V → Prop) (F E : V → V → Prop) : Prop where
  hUp : ∀ p, p ∈ colP l → ∀ q, q ∈ colP l → Le (colP l) (colR l) p q → H p → H q
  hDir : ∀ p, p ∈ colP l → ∀ q, q ∈ colP l → H p → H q →
    ∃ r, r ∈ colP l ∧ (Le (colP l) (colR l) r p ∧ Le (colP l) (colR l) r q) ∧ H r
  hGen : ∀ D, D ⊆ colP l → (∀ p, p ∈ colP l → ∃ d, d ∈ D ∧ Le (colP l) (colR l) d p) →
    ∃ d, d ∈ D ∧ H d
  gb : G b
  gUp : ∀ a, a ∈ condQ l → ∀ c, c ∈ condQ l → Pr a c → G a → G c
  gDir : ∀ δ, δ ∈ l → GoodWd l b δ → ∀ a, a ∈ condQ δ → ∀ c, c ∈ condQ δ → G a → G c →
    ∃ d, d ∈ condQ δ ∧ (Pr d a ∧ Pr d c) ∧ G d
  gGen : ∀ δ, δ ∈ l → GoodWd l b δ → ∀ D, D ⊆ condQ δ → (∀ a, a ∈ condQ δ → ∃ d, d ∈ D ∧ Pr d a) →
    ∃ d, d ∈ D ∧ G d
  fEx : ∀ β, β ∈ succ α → ∃ f, f ∈ Fords l α ∧ F β f
  fDom : ∀ β, β ∈ succ α → ∀ f, f ∈ Fords l α → F β f → G (dom f)
  fMem : ∀ β, β ∈ succ α → ∀ γ, γ ∈ β → ∀ f, f ∈ Fords l α → ∀ g, g ∈ Fords l α → F β f → F γ g →
    ∃ c, c ∈ condQ l ∧ KMem c g f ∧ G c
  fEq : ∀ β, β ∈ succ α → ∀ f, f ∈ Fords l α → ∀ g, g ∈ Fords l α → F β f → F β g →
    ∃ c, c ∈ condQ l ∧ KEq c f g ∧ G c
  fInit : ∀ β, β ∈ succ α → ∀ f, f ∈ Fords l α → ∀ g, g ∈ Fords l α → F β f → G (dom g) →
    (∃ γ, γ ∈ β ∧ F γ g) ∨ ∃ c, c ∈ condQ l ∧ KNot c g f ∧ G c
  eEx : ∀ f, f ∈ Freals l → G (dom f) → ∃ t, t ∈ Nreals l ∧ E f t
  eVal : ∀ f, f ∈ Freals l → ∀ t, t ∈ Nreals l → ∀ n, n ∈ (omega : V) → E f t →
    ∃ m, m ∈ (omega : V) ∧ ∃ c, c ∈ condQ l ∧ ∃ p, p ∈ colP l ∧ (KVal c f n m ∧
      opair (opair n m) p ∈ t) ∧ G c ∧ H p
  eRev : ∀ f, f ∈ Freals l → ∀ t, t ∈ Nreals l → ∀ n, n ∈ (omega : V) → ∀ m, m ∈ (omega : V) →
    ∀ p, p ∈ colP l → opair (opair n m) p ∈ t → E f t → H p → ∃ c, c ∈ condQ l ∧ KVal c f n m ∧ G c
  eSurj : ∀ t, t ∈ Nreals l → (∃ f, f ∈ Freals l ∧ E f t ∧ G (dom f)) ∨
    ∃ p, p ∈ colP l ∧ RefutesReal l p t ∧ H p

end Defs

section Clauses

variable {V : Type u} [L.Structure V] [IsZF V] {l α b : V}

/-- The atom for `p ∈ H`. -/
noncomputable def aH (x : V) : V := opair ∅ x

/-- The atom for `a ∈ G`. -/
noncomputable def aG (x : V) : V := opair (succ ∅) x

/-- The atom for `F β f`. -/
noncomputable def aF (β f : V) : V := opair (succ (succ ∅)) (opair β f)

/-- The atom for `E f t`. -/
noncomputable def aE (f t : V) : V := opair (succ (succ (succ ∅))) (opair f t)

/-- The set of the atoms. -/
noncomputable def atoms (l α : V) : V :=
  repl (colP l) aH ∪ (repl (condQ l) aG ∪
    ((repl (prod (succ α) (Fords l α)) fun z => aF (pfst z) (psnd z)) ∪
      repl (prod (Freals l) (Nreals l)) fun z => aE (pfst z) (psnd z)))

theorem aH_mem {p : V} (h : p ∈ colP l) : aH p ∈ atoms l α := by
  unfold atoms aH
  exact mem_union.2 (.inl ((mem_repl).2 ⟨p, h, rfl⟩))

theorem aG_mem {a : V} (h : a ∈ condQ l) : aG a ∈ atoms l α := by
  unfold atoms aG
  exact mem_union.2 (.inr (mem_union.2 (.inl ((mem_repl).2 ⟨a, h, rfl⟩))))

theorem aF_mem {β f : V} (h : β ∈ succ α) (hf : f ∈ Fords l α) : aF β f ∈ atoms l α := by
  unfold atoms aF
  exact mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inl ((mem_repl).2
    ⟨_, opair_mem_prod.2 ⟨h, hf⟩, by rw [pfst_opair, psnd_opair]⟩))))))

theorem aE_mem {f t : V} (h : f ∈ Freals l) (ht : t ∈ Nreals l) : aE f t ∈ atoms l α := by
  unfold atoms aE
  exact mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inr ((mem_repl).2
    ⟨_, opair_mem_prod.2 ⟨h, ht⟩, by rw [pfst_opair, psnd_opair]⟩))))))

/-- The clauses `(u, v)` of a predicate `Q` for finite sets `u` and sets `v` of finite sets of
elements of `A`. -/
noncomputable def clauseSet (A : V) (Q : V → V → Prop) : V :=
  sep (prod (fins A) (power (fins A))) fun z => ∃ u v, z = opair u v ∧ Q u v

theorem mem_clauseSet {A u v : V} {Q : V → V → Prop} (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) :
    opair u v ∈ clauseSet A Q ↔ (u ∈ fins A ∧ v ⊆ fins A) ∧ Q u v := by
  have h : DP fun c : Fin 1 → V => ∃ u v, c 0 = opair u v ∧ Q u v :=
    .ex (.ex (.and (by prove_def) (hQ.comp₂ (.var 1) (.var 2))))
  rw [clauseSet, mem_sep h, opair_mem_prod, mem_power]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, _, rfl, h⟩⟩
  rintro ⟨u', v', h1, h2⟩
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
  exact h2

/-- The members of `v` are the finite sets of elements of `A` with the property `P`. -/
def IsHd (A v : V) (P : V → Prop) : Prop := ∀ y, y ∈ v ↔ y ∈ fins A ∧ P y

theorem DP.refutesReal {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => RefutesReal (f c) (g c) (h c) := by
  unfold RefutesReal
  refine (DP.forces (v := ![fun c => selN (h c)]) notRealF (.colP hf) (.colR hf) hg fun i => ?_).congr
    fun c => ?_
  · fin_cases i; exact hh.selN
  · refine iff_of_eq (congrArg _ (funext fun i => ?_)); fin_cases i; rfl

attribute [defn] DP.refutesReal

/-- The clauses for the filter on `Col(ω, <l)`. -/
def ClH (l A u v : V) : Prop :=
  (∃ p q, (p ∈ colP l ∧ q ∈ colP l ∧ Le (colP l) (colR l) p q) ∧ u = upair (aH p) (aH p) ∧
    IsHd A v fun y => y = upair (aH q) (aH q)) ∨
  (∃ p q, (p ∈ colP l ∧ q ∈ colP l) ∧ u = upair (aH p) (aH q) ∧ IsHd A v fun y => ∃ r, r ∈ colP l ∧
    (Le (colP l) (colR l) r p ∧ Le (colP l) (colR l) r q) ∧ y = upair (aH r) (aH r)) ∨
  ∃ D, (D ⊆ colP l ∧ ∀ p, p ∈ colP l → ∃ d, d ∈ D ∧ Le (colP l) (colR l) d p) ∧ u = ∅ ∧
    IsHd A v fun y => ∃ d, d ∈ D ∧ y = upair (aH d) (aH d)

/-- The clauses for the filter on the tower. -/
def ClG (l b A u v : V) : Prop :=
  (u = ∅ ∧ IsHd A v fun y => y = upair (aG b) (aG b)) ∨
  (∃ a c, (a ∈ condQ l ∧ c ∈ condQ l ∧ Pr a c) ∧ u = upair (aG a) (aG a) ∧
    IsHd A v fun y => y = upair (aG c) (aG c)) ∨
  (∃ δ a c, (δ ∈ l ∧ GoodWd l b δ ∧ a ∈ condQ δ ∧ c ∈ condQ δ) ∧ u = upair (aG a) (aG c) ∧
    IsHd A v fun y => ∃ d, d ∈ condQ δ ∧ (Pr d a ∧ Pr d c) ∧ y = upair (aG d) (aG d)) ∨
  ∃ δ D, (δ ∈ l ∧ GoodWd l b δ ∧ D ⊆ condQ δ ∧ ∀ a, a ∈ condQ δ → ∃ d, d ∈ D ∧ Pr d a) ∧ u = ∅ ∧
    IsHd A v fun y => ∃ d, d ∈ D ∧ y = upair (aG d) (aG d)

/-- The clauses for the representation of the ordinals `≤ α`. -/
def ClF (l α A u v : V) : Prop :=
  (∃ β, β ∈ succ α ∧ u = ∅ ∧ IsHd A v fun y => ∃ f, f ∈ Fords l α ∧ y = upair (aF β f) (aF β f)) ∨
  (∃ β f, (β ∈ succ α ∧ f ∈ Fords l α) ∧ u = upair (aF β f) (aF β f) ∧
    IsHd A v fun y => y = upair (aG (dom f)) (aG (dom f))) ∨
  (∃ β γ f g, (β ∈ succ α ∧ γ ∈ β ∧ f ∈ Fords l α ∧ g ∈ Fords l α) ∧ u = upair (aF β f) (aF γ g) ∧
    IsHd A v fun y => ∃ c, c ∈ condQ l ∧ KMem c g f ∧ y = upair (aG c) (aG c)) ∨
  (∃ β f g, (β ∈ succ α ∧ f ∈ Fords l α ∧ g ∈ Fords l α) ∧ u = upair (aF β f) (aF β g) ∧
    IsHd A v fun y => ∃ c, c ∈ condQ l ∧ KEq c f g ∧ y = upair (aG c) (aG c)) ∨
  ∃ β f g, (β ∈ succ α ∧ f ∈ Fords l α ∧ g ∈ Fords l α) ∧ u = upair (aF β f) (aG (dom g)) ∧
    IsHd A v fun y => (∃ γ, γ ∈ β ∧ y = upair (aF γ g) (aF γ g)) ∨
      ∃ c, c ∈ condQ l ∧ KNot c g f ∧ y = upair (aG c) (aG c)

/-- The clauses for the representation of the reals. -/
def ClE (l A u v : V) : Prop :=
  (∃ f, f ∈ Freals l ∧ u = upair (aG (dom f)) (aG (dom f)) ∧
    IsHd A v fun y => ∃ t, t ∈ Nreals l ∧ y = upair (aE f t) (aE f t)) ∨
  (∃ f t n, (f ∈ Freals l ∧ t ∈ Nreals l ∧ n ∈ (omega : V)) ∧ u = upair (aE f t) (aE f t) ∧
    IsHd A v fun y => ∃ m, m ∈ (omega : V) ∧ ∃ c, c ∈ condQ l ∧ ∃ p, p ∈ colP l ∧ (KVal c f n m ∧
      opair (opair n m) p ∈ t) ∧ y = upair (aG c) (aH p)) ∨
  (∃ f t n m p, (f ∈ Freals l ∧ t ∈ Nreals l ∧ n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ p ∈ colP l ∧
    opair (opair n m) p ∈ t) ∧ u = upair (aE f t) (aH p) ∧
      IsHd A v fun y => ∃ c, c ∈ condQ l ∧ KVal c f n m ∧ y = upair (aG c) (aG c)) ∨
  ∃ t, t ∈ Nreals l ∧ u = ∅ ∧
    IsHd A v fun y => (∃ f, f ∈ Freals l ∧ y = upair (aE f t) (aG (dom f))) ∨
      ∃ p, p ∈ colP l ∧ RefutesReal l p t ∧ y = upair (aH p) (aH p)

/-- The clauses that describe the filters of Lemma 7.6. -/
noncomputable def cl76 (l α b : V) : V := clauseSet (atoms l α) fun u v =>
  ClH l (atoms l α) u v ∨ ClG l b (atoms l α) u v ∨ ClF l α (atoms l α) u v ∨ ClE l (atoms l α) u v

theorem dp_cl76 (l α b : V) : DP fun c : Fin 2 → V => ClH l (atoms l α) (c 0) (c 1) ∨
    ClG l b (atoms l α) (c 0) (c 1) ∨ ClF l α (atoms l α) (c 0) (c 1) ∨
      ClE l (atoms l α) (c 0) (c 1) := by
  generalize atoms l α = A
  refine .or ?_ (.or ?_ (.or ?_ ?_))
  · unfold ClH IsHd aH; prove_def
  · unfold ClG IsHd aG GoodWd IsSuccWoodin IsLimWoodin; prove_def
  · unfold ClF IsHd aG aF Fords KMem KEq KNot; prove_def
  · unfold ClE IsHd aG aE aH Freals Nreals KVal; prove_def

theorem all_upair {𝓡 : V → Prop} {x y : V} : (∀ z, z ∈ upair x y → 𝓡 z) ↔ 𝓡 x ∧ 𝓡 y := by
  simp only [mem_upair]
  exact ⟨fun h => ⟨h _ (.inl rfl), h _ (.inr rfl)⟩, fun h z hz => hz.elim (fun e => e ▸ h.1) fun e => e ▸ h.2⟩

theorem upair_mem_fins {A x y : V} (hx : x ∈ A) (hy : y ∈ A) : upair x y ∈ fins A := by
  have h := insert_mem_fins (insert_mem_fins (empty_mem_fins A) hx) hy
  rwa [show (∅ : V) ∪ upair x x ∪ upair y y = upair x y from SetModel.ext fun z => by simp] at h

/-- A clause of the system applies to a predicate that satisfies the system. -/
theorem SatX.head {A : V} {Q : V → V → Prop} {𝓡 : V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) (h : SatX (clauseSet A Q) 𝓡) {u : V} (hu : u ∈ fins A)
    {P : V → Prop} (h1 : ∀ v, IsHd A v P → Q u v) (h2 : ∀ z, z ∈ u → 𝓡 z)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : ∃ y, P y ∧ ∀ z, z ∈ y → 𝓡 z := by
  have hv : IsHd A (sep (fins A) P) P := fun y => mem_sep hP
  obtain ⟨s, hs, h3⟩ := h u (sep (fins A) P)
    ((mem_clauseSet hQ).2 ⟨⟨hu, fun y hy => ((hv y).1 hy).1⟩, h1 _ hv⟩) h2
  exact ⟨s, ((hv s).1 hs).2, h3⟩

theorem condQ_sub {δ : V} (hl : IsOrd l) (hδ : δ ∈ l) {a : V} (ha : a ∈ condQ δ) : a ∈ condQ l := by
  obtain ⟨h1, h2⟩ := mem_condQ.1 ha
  exact mem_condQ.2 ⟨Vs_mono (hl.mem hδ) hl (hl.1 _ hδ) _ h1, h2⟩

theorem dom_mem_of_fnS {P N f : V} (h : f ∈ fnS P N) : dom f ∈ P := (mem_fnS.1 h).1

/-- **The clauses describe the filters.** A predicate for the atoms satisfies the clauses if and only if it
gives a pair of filters with the properties of `IsPair`. -/
theorem satX_cl76 {𝓡 : V → Prop} (hl : IsOrd l) (hα : IsOrd α) (hb : b ∈ condQ l) :
    SatX (cl76 l α b) 𝓡 ↔ IsPair l α b (fun p => 𝓡 (aH p)) (fun a => 𝓡 (aG a))
      (fun β f => 𝓡 (aF β f)) (fun f t => 𝓡 (aE f t)) := by
  have hQ := dp_cl76 l α b
  have hne : ∀ z, z ∈ (∅ : V) → 𝓡 z := fun z hz => (notMem_empty z hz).elim
  have fA : ∀ {x : V}, x ∈ atoms l α → upair x x ∈ fins (atoms l α) := fun h => upair_mem_fins h h
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq hpq h1
      obtain ⟨y, rfl, h2⟩ := h.head hQ (fA (aH_mem hp)) (P := fun y => y = upair (aH q) (aH q))
        (fun v hv => .inl (.inl ⟨p, q, ⟨hp, hq, hpq⟩, rfl, hv⟩)) (all_upair.2 ⟨h1, h1⟩)
      exact (all_upair.1 h2).1
    · intro p hp q hq h1 h1'
      obtain ⟨y, ⟨r, hr, h3, rfl⟩, h2⟩ := h.head hQ (upair_mem_fins (aH_mem hp) (aH_mem hq))
        (fun v hv => .inl (.inr (.inl ⟨p, q, ⟨hp, hq⟩, rfl, hv⟩))) (all_upair.2 ⟨h1, h1'⟩)
        (by unfold aH; prove_def)
      exact ⟨r, hr, h3, (all_upair.1 h2).1⟩
    · intro D hD hd
      obtain ⟨y, ⟨r, hr, rfl⟩, h2⟩ := h.head hQ (empty_mem_fins _)
        (fun v hv => .inl (.inr (.inr ⟨D, ⟨hD, hd⟩, rfl, hv⟩))) hne (by unfold aH; prove_def)
      exact ⟨r, hr, (all_upair.1 h2).1⟩
    · obtain ⟨y, rfl, h2⟩ := h.head hQ (empty_mem_fins _) (P := fun y => y = upair (aG b) (aG b))
        (fun v hv => .inr (.inl (.inl ⟨rfl, hv⟩))) hne
      exact (all_upair.1 h2).1
    · intro a ha c hc hac h1
      obtain ⟨y, rfl, h2⟩ := h.head hQ (fA (aG_mem ha)) (P := fun y => y = upair (aG c) (aG c))
        (fun v hv => .inr (.inl (.inr (.inl ⟨a, c, ⟨ha, hc, hac⟩, rfl, hv⟩)))) (all_upair.2 ⟨h1, h1⟩)
      exact (all_upair.1 h2).1
    · intro δ hδ hg a ha c hc h1 h1'
      obtain ⟨y, ⟨r, hr, h3, rfl⟩, h2⟩ := h.head hQ
        (upair_mem_fins (aG_mem (condQ_sub hl hδ ha)) (aG_mem (condQ_sub hl hδ hc)))
        (fun v hv => .inr (.inl (.inr (.inr (.inl ⟨δ, a, c, ⟨hδ, hg, ha, hc⟩, rfl, hv⟩)))))
        (all_upair.2 ⟨h1, h1'⟩) (by unfold aG; prove_def)
      exact ⟨r, hr, h3, (all_upair.1 h2).1⟩
    · intro δ hδ hg D hD hd
      obtain ⟨y, ⟨r, hr, rfl⟩, h2⟩ := h.head hQ (empty_mem_fins _)
        (fun v hv => .inr (.inl (.inr (.inr (.inr ⟨δ, D, ⟨hδ, hg, hD, hd⟩, rfl, hv⟩))))) hne
        (by unfold aG; prove_def)
      exact ⟨r, hr, (all_upair.1 h2).1⟩
    · intro β hβ
      obtain ⟨y, ⟨r, hr, rfl⟩, h2⟩ := h.head hQ (empty_mem_fins _)
        (fun v hv => .inr (.inr (.inl (.inl ⟨β, hβ, rfl, hv⟩)))) hne
        (by unfold aF Fords; prove_def)
      exact ⟨r, hr, (all_upair.1 h2).1⟩
    · intro β hβ f hf h1
      obtain ⟨y, rfl, h2⟩ := h.head hQ (fA (aF_mem hβ hf))
        (P := fun y => y = upair (aG (dom f)) (aG (dom f)))
        (fun v hv => .inr (.inr (.inl (.inr (.inl ⟨β, f, ⟨hβ, hf⟩, rfl, hv⟩))))) (all_upair.2 ⟨h1, h1⟩)
      exact (all_upair.1 h2).1
    · intro β hβ γ hγ f hf g hg h1 h1'
      obtain ⟨y, ⟨r, hr, h3, rfl⟩, h2⟩ := h.head hQ
        (upair_mem_fins (aF_mem hβ hf) (aF_mem (hα.succ.trans hγ hβ) hg))
        (fun v hv => .inr (.inr (.inl (.inr (.inr (.inl ⟨β, γ, f, g, ⟨hβ, hγ, hf, hg⟩, rfl, hv⟩))))))
        (all_upair.2 ⟨h1, h1'⟩) (by unfold aG KMem; prove_def)
      exact ⟨r, hr, h3, (all_upair.1 h2).1⟩
    · intro β hβ f hf g hg h1 h1'
      obtain ⟨y, ⟨r, hr, h3, rfl⟩, h2⟩ := h.head hQ (upair_mem_fins (aF_mem hβ hf) (aF_mem hβ hg))
        (fun v hv => .inr (.inr (.inl (.inr (.inr (.inr (.inl ⟨β, f, g, ⟨hβ, hf, hg⟩, rfl, hv⟩)))))))
        (all_upair.2 ⟨h1, h1'⟩) (by unfold aG KEq; prove_def)
      exact ⟨r, hr, h3, (all_upair.1 h2).1⟩
    · intro β hβ f hf g hg h1 h1'
      obtain ⟨y, ⟨γ, hγ, rfl⟩ | ⟨r, hr, h3, rfl⟩, h2⟩ := h.head hQ
        (upair_mem_fins (aF_mem hβ hf) (aG_mem (dom_mem_of_fnS hg)))
        (fun v hv => .inr (.inr (.inl (.inr (.inr (.inr (.inr ⟨β, f, g, ⟨hβ, hf, hg⟩, rfl, hv⟩)))))))
        (all_upair.2 ⟨h1, h1'⟩) (by unfold aG aF KNot; prove_def)
      · exact .inl ⟨γ, hγ, (all_upair.1 h2).1⟩
      · exact .inr ⟨r, hr, h3, (all_upair.1 h2).1⟩
    · intro f hf h1
      obtain ⟨y, ⟨r, hr, rfl⟩, h2⟩ := h.head hQ (fA (aG_mem (dom_mem_of_fnS hf)))
        (fun v hv => .inr (.inr (.inr (.inl ⟨f, hf, rfl, hv⟩)))) (all_upair.2 ⟨h1, h1⟩)
        (by unfold aE Nreals; prove_def)
      exact ⟨r, hr, (all_upair.1 h2).1⟩
    · intro f hf t ht n hn h1
      obtain ⟨y, ⟨m, hm, c, hc, p, hp, h3, rfl⟩, h2⟩ := h.head hQ (fA (aE_mem hf ht))
        (fun v hv => .inr (.inr (.inr (.inr (.inl ⟨f, t, n, ⟨hf, ht, hn⟩, rfl, hv⟩)))))
        (all_upair.2 ⟨h1, h1⟩) (by unfold aG aH KVal; prove_def)
      exact ⟨m, hm, c, hc, p, hp, h3, all_upair.1 h2⟩
    · intro f hf t ht n hn m hm p hp h3 h1 h1'
      obtain ⟨y, ⟨c, hc, h4, rfl⟩, h2⟩ := h.head hQ (upair_mem_fins (aE_mem hf ht) (aH_mem hp))
        (fun v hv => .inr (.inr (.inr (.inr (.inr (.inl ⟨f, t, n, m, p, ⟨hf, ht, hn, hm, hp, h3⟩, rfl,
          hv⟩)))))) (all_upair.2 ⟨h1, h1'⟩) (by unfold aG KVal; prove_def)
      exact ⟨c, hc, h4, (all_upair.1 h2).1⟩
    · intro t ht
      obtain ⟨y, ⟨f, hf, rfl⟩ | ⟨p, hp, h3, rfl⟩, h2⟩ := h.head hQ (empty_mem_fins _)
        (fun v hv => .inr (.inr (.inr (.inr (.inr (.inr ⟨t, ht, rfl, hv⟩)))))) hne
        (by unfold aG aH aE Freals; prove_def)
      · exact .inl ⟨f, hf, all_upair.1 h2⟩
      · exact .inr ⟨p, hp, h3, (all_upair.1 h2).1⟩
  · intro h u v huv hu
    obtain ⟨-, h1 | h1 | h1 | h1⟩ := (mem_clauseSet hQ).1 huv
    · rcases h1 with ⟨p, q, ⟨hp, hq, hpq⟩, rfl, hv⟩ | ⟨p, q, ⟨hp, hq⟩, rfl, hv⟩ | ⟨D, ⟨hD, hd⟩, rfl, hv⟩
      · have h2 := h.hUp p hp q hq hpq (all_upair.1 hu).1
        exact ⟨_, (hv _).2 ⟨fA (aH_mem hq), rfl⟩, all_upair.2 ⟨h2, h2⟩⟩
      · obtain ⟨r, hr, h2, h3⟩ := h.hDir p hp q hq (all_upair.1 hu).1 (all_upair.1 hu).2
        exact ⟨_, (hv _).2 ⟨fA (aH_mem hr), r, hr, h2, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
      · obtain ⟨d, h2, h3⟩ := h.hGen D hD hd
        exact ⟨_, (hv _).2 ⟨fA (aH_mem (hD _ h2)), d, h2, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
    · rcases h1 with ⟨rfl, hv⟩ | ⟨a, c, ⟨ha, hc, hac⟩, rfl, hv⟩ | ⟨δ, a, c, ⟨hδ, hg, ha, hc⟩, rfl, hv⟩ |
        ⟨δ, D, ⟨hδ, hg, hD, hd⟩, rfl, hv⟩
      · exact ⟨_, (hv _).2 ⟨fA (aG_mem hb), rfl⟩, all_upair.2 ⟨h.gb, h.gb⟩⟩
      · have h2 := h.gUp a ha c hc hac (all_upair.1 hu).1
        exact ⟨_, (hv _).2 ⟨fA (aG_mem hc), rfl⟩, all_upair.2 ⟨h2, h2⟩⟩
      · obtain ⟨d, hd, h2, h3⟩ := h.gDir δ hδ hg a ha c hc (all_upair.1 hu).1 (all_upair.1 hu).2
        exact ⟨_, (hv _).2 ⟨fA (aG_mem (condQ_sub hl hδ hd)), d, hd, h2, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
      · obtain ⟨d, h2, h3⟩ := h.gGen δ hδ hg D hD hd
        exact ⟨_, (hv _).2 ⟨fA (aG_mem (condQ_sub hl hδ (hD _ h2))), d, h2, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
    · rcases h1 with ⟨β, hβ, rfl, hv⟩ | ⟨β, f, ⟨hβ, hf⟩, rfl, hv⟩ |
        ⟨β, γ, f, g, ⟨hβ, hγ, hf, hg⟩, rfl, hv⟩ | ⟨β, f, g, ⟨hβ, hf, hg⟩, rfl, hv⟩ |
        ⟨β, f, g, ⟨hβ, hf, hg⟩, rfl, hv⟩
      · obtain ⟨f, hf, h3⟩ := h.fEx β hβ
        exact ⟨_, (hv _).2 ⟨fA (aF_mem hβ hf), f, hf, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
      · have h2 := h.fDom β hβ f hf (all_upair.1 hu).1
        exact ⟨_, (hv _).2 ⟨fA (aG_mem (dom_mem_of_fnS hf)), rfl⟩, all_upair.2 ⟨h2, h2⟩⟩
      · obtain ⟨c, hc, h2, h3⟩ := h.fMem β hβ γ hγ f hf g hg (all_upair.1 hu).1 (all_upair.1 hu).2
        exact ⟨_, (hv _).2 ⟨fA (aG_mem hc), c, hc, h2, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
      · obtain ⟨c, hc, h2, h3⟩ := h.fEq β hβ f hf g hg (all_upair.1 hu).1 (all_upair.1 hu).2
        exact ⟨_, (hv _).2 ⟨fA (aG_mem hc), c, hc, h2, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
      · obtain ⟨γ, hγ, h3⟩ | ⟨c, hc, h2, h3⟩ :=
          h.fInit β hβ f hf g hg (all_upair.1 hu).1 (all_upair.1 hu).2
        · exact ⟨_, (hv _).2 ⟨fA (aF_mem (hα.succ.trans hγ hβ) hg), .inl ⟨γ, hγ, rfl⟩⟩,
            all_upair.2 ⟨h3, h3⟩⟩
        · exact ⟨_, (hv _).2 ⟨fA (aG_mem hc), .inr ⟨c, hc, h2, rfl⟩⟩, all_upair.2 ⟨h3, h3⟩⟩
    · rcases h1 with ⟨f, hf, rfl, hv⟩ | ⟨f, t, n, ⟨hf, ht, hn⟩, rfl, hv⟩ |
        ⟨f, t, n, m, p, ⟨hf, ht, hn, hm, hp, h4⟩, rfl, hv⟩ | ⟨t, ht, rfl, hv⟩
      · obtain ⟨t, ht, h3⟩ := h.eEx f hf (all_upair.1 hu).1
        exact ⟨_, (hv _).2 ⟨fA (aE_mem hf ht), t, ht, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
      · obtain ⟨m, hm, c, hc, p, hp, h2, h3⟩ := h.eVal f hf t ht n hn (all_upair.1 hu).1
        exact ⟨_, (hv _).2 ⟨upair_mem_fins (aG_mem hc) (aH_mem hp), m, hm, c, hc, p, hp, h2, rfl⟩,
          all_upair.2 h3⟩
      · obtain ⟨c, hc, h2, h3⟩ := h.eRev f hf t ht n hn m hm p hp h4 (all_upair.1 hu).1 (all_upair.1 hu).2
        exact ⟨_, (hv _).2 ⟨fA (aG_mem hc), c, hc, h2, rfl⟩, all_upair.2 ⟨h3, h3⟩⟩
      · obtain ⟨f, hf, h3⟩ | ⟨p, hp, h2, h3⟩ := h.eSurj t ht
        · exact ⟨_, (hv _).2 ⟨upair_mem_fins (aE_mem hf ht) (aG_mem (dom_mem_of_fnS hf)),
            .inl ⟨f, hf, rfl⟩⟩, all_upair.2 h3⟩
        · exact ⟨_, (hv _).2 ⟨fA (aH_mem hp), .inr ⟨p, hp, h2, rfl⟩⟩, all_upair.2 ⟨h3, h3⟩⟩

/-- The premises and the conclusions of the clauses are finite sets of atoms. -/
theorem cl76_bound (u v : V) (h : opair u v ∈ cl76 l α b) :
    u ∈ fins (atoms l α) ∧ v ⊆ fins (atoms l α) := ((mem_clauseSet (dp_cl76 l α b)).1 h).1

end Clauses

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem UP.refutesReal (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => RefutesReal (f A c) (g A c) (h A c) := by
  unfold RefutesReal
  have h1 : UT fun A c => selN (h A c) := by unfold SetModel.selN SetModel.nm; prove_up
  have h2 : UT fun A c => colP (f A c) := by prove_up
  have h3 : UT fun A c => colR (f A c) := by prove_up
  refine (UP.forces (v := ![fun A c => selN (h A c)]) notRealF h2 h3 hg fun i => ?_).congr fun A c => ?_
  · fin_cases i; exact h1
  · refine iff_of_eq (congrArg _ (funext fun i => ?_)); fin_cases i; rfl

attribute [defnu] UP.refutesReal

@[defnu] protected theorem UT.atoms (hf : UT f) (hg : UT g) :
    UT fun A c => atoms (f A c) (g A c) := by
  unfold DerivedModel.atoms aH aG aF aE Fords Freals Nreals; prove_up

theorem UP.clH (hf : UT f) (hg : UT g) (hh : UT h) {k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hk : UT k) :
    UP fun A c => ClH (f A c) (g A c) (h A c) (k A c) := by unfold ClH IsHd aH; prove_up

theorem UP.isSuccWoodin (hf : UT f) : UP fun A c => IsSuccWoodin (f A c) := by
  have h1 : UP.{u} fun A (c : Fin 1 → A) => IsSuccWoodin (c 0) := by
    unfold IsSuccWoodin IsLimWoodin
    have h2 : UP.{u} fun A (c : Fin 3 → A) => IsWoodin (c 2) :=
      UP.isWoodin.subst (t := ![fun _ c => c 2]) fun i => by fin_cases i; exact UT.var 2
    refine UP.isWoodin.and (UP.not (.and (by prove_up) ?_))
    exact .all (.imp (by prove_up) (.ex (.and (by prove_up) (.and (by prove_up) h2))))
  exact h1.subst (t := ![f]) fun i => by fin_cases i; exact hf

attribute [defnu] UP.isSuccWoodin

theorem UP.clG (hf : UT f) (hg : UT g) (hh : UT h) {k m : ∀ A : ZModel.{u}, (Fin n → A) → A} (hk : UT k)
    (hm : UT m) : UP fun A c => ClG (f A c) (g A c) (h A c) (k A c) (m A c) := by
  unfold ClG IsHd aG GoodWd; prove_up

theorem UP.clF (hf : UT f) (hg : UT g) (hh : UT h) {k m : ∀ A : ZModel.{u}, (Fin n → A) → A} (hk : UT k)
    (hm : UT m) : UP fun A c => ClF (f A c) (g A c) (h A c) (k A c) (m A c) := by
  unfold ClF IsHd aG aF Fords KMem KEq KNot; prove_up

theorem UP.clE (hf : UT f) (hg : UT g) (hh : UT h) {k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hk : UT k) :
    UP fun A c => ClE (f A c) (g A c) (h A c) (k A c) := by
  unfold ClE IsHd aG aE aH Freals Nreals KVal; prove_up

/-- The set of the clauses is uniformly definable. -/
@[defnu] protected theorem UT.cl76 (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => cl76 (f A c) (g A c) (h A c) := by
  unfold DerivedModel.cl76 clauseSet
  have h1 : UP.{u} fun A (c : Fin 5 → A) => ClH (c 0) (atoms (c 0) (c 1)) (c 3) (c 4) ∨
      ClG (c 0) (c 2) (atoms (c 0) (c 1)) (c 3) (c 4) ∨ ClF (c 0) (c 1) (atoms (c 0) (c 1)) (c 3) (c 4) ∨
        ClE (c 0) (atoms (c 0) (c 1)) (c 3) (c 4) :=
    .or (UP.clH (.var _) (by prove_up) (.var _) (.var _)) (.or
      (UP.clG (.var _) (.var _) (by prove_up) (.var _) (.var _)) (.or
        (UP.clF (.var _) (.var _) (by prove_up) (.var _) (.var _))
          (UP.clE (.var _) (by prove_up) (.var _) (.var _))))
  have h2 : UT.{u} fun A (c : Fin 3 → A) => sep (prod (fins (atoms (c 0) (c 1)))
      (power (fins (atoms (c 0) (c 1))))) fun z => ∃ u v, z = opair u v ∧
        (ClH (c 0) (atoms (c 0) (c 1)) u v ∨ ClG (c 0) (c 2) (atoms (c 0) (c 1)) u v ∨
          ClF (c 0) (c 1) (atoms (c 0) (c 1)) u v ∨ ClE (c 0) (atoms (c 0) (c 1)) u v) :=
    .sep (by prove_up) (.ex (.ex (.and (by prove_up)
      (h1.subst (t := ![fun _ c => c 0, fun _ c => c 1, fun _ c => c 2, fun _ c => c 4,
        fun _ c => c 5]) fun i => by fin_cases i <;> exact UT.var _))))
  exact h2.subst (t := ![f, g, h]) fun i => by fin_cases i <;> assumption

end Uniform

end DerivedModel
