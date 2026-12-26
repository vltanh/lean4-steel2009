module

public import DerivedModel.Section7.Capturing
public import DerivedModel.Section7.Reflection
public import DerivedModel.Section7.SymmetricHull

/-!
# The reals of a symmetric collapse in a generic ultrapower

Lemma 7.5, Lemma 7.6 and Sublemma 7.7 of J. R. Steel, *The derived model theorem*.

* `NExt N g`: the extension `N[g]` of a transitive set `N`, for a set `g`: the values at `g` of the
  names in `N`.
* `IsHCstar N l g X`: the set `X` is `HC*_g`, the set of the hereditarily countable sets of the
  models `N[g ↾ α]`, `α < l`.
* `CapturesA X A`: the set `X` captures the set `A` of conditions of a stationary tower.
* `IsSuccWoodin δ`: `δ` is a Woodin cardinal that is not a limit of Woodin cardinals.
* `IsHCstar.two`, `exists_isHCstar`: the two directions of Lemma 7.5. They are proved for a
  countable model `V` with the external generic filters over `N`, and pass to every `V` through a
  countable elementary submodel.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The model `N[g]`: the values at `g` of the names in the transitive set `N`. -/
noncomputable def NExt (N g : V) : V := repl N (ev g)

/-- The set `x` is hereditarily countable in the transitive set `M`. -/
def HCIn (M x : V) : Prop := x ∈ M ∧ ∃ f, f ∈ M ∧ IsInj f (tc x) omega

/-- The set `X` is `HC*_g`: its elements are the hereditarily countable sets of the models
`N[g ↾ α]`, `α < l`. -/
def IsHCstar (N l g X : V) : Prop :=
  ∀ x, x ∈ X ↔ ∃ α, α ∈ l ∧ HCIn (NExt N (g ∩ colP α)) x

/-- The cardinal `δ` is a successor Woodin cardinal: a Woodin cardinal that is not a limit of Woodin
cardinals. -/
def IsSuccWoodin (δ : V) : Prop := IsWoodin δ ∧ ¬ IsLimWoodin δ

/-- The set `X` captures the set `A` of conditions of a stationary tower: `X ∩ ⋃a ∈ a` for some
`a ∈ X ∩ A`. -/
def CapturesA (X A : V) : Prop := ∃ a, a ∈ X ∧ a ∈ A ∧ X ∩ sUnion a ∈ a

/-- `A` is a maximal antichain of the poset `(P, R)`. -/
def IsMaxAntichain (P R A : V) : Prop := A ⊆ P ∧
  (∀ a b, a ∈ A → b ∈ A → (∃ c, Le P R c a ∧ Le P R c b) → a = b) ∧
    ∀ p, p ∈ P → ∃ a, a ∈ A ∧ ∃ c, Le P R c a ∧ Le P R c p

/-- The countable sets `X ⊆ V_l` with `X ∩ ⋃b ∈ b` that capture every maximal antichain `A ∈ X` of
`ℚ_{<δ}`, for every successor Woodin cardinal `δ ∈ X` with `⋃b ∈ V_δ`. -/
noncomputable def goodHulls (l b : V) : V := sep (power (Vs l)) fun X =>
  X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b ∧ ∀ δ A, δ ∈ X → A ∈ X → IsSuccWoodin δ → sUnion b ∈ Vs δ →
    IsMaxAntichain (condQ δ) (towerRel (condQ δ)) A → CapturesA X A

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {N X l b : V}

/-! ### Lemma 7.5 -/

section Transfer

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isGenOver (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UP fun A c => IsGenOver (f A c) (g A c) (h A c) (k A c) := by unfold IsGenOver; prove_up

@[defnu] protected theorem UP.isHCstar (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UP fun A c => IsHCstar (f A c) (g A c) (h A c) (k A c) := by
  unfold IsHCstar HCIn NExt; prove_up

@[defnu] protected theorem UP.genClosed (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => GenClosed (f A c) (g A c) (h A c) := by
  unfold GenClosed IsPoset IsGenOver; prove_up

@[defnu] protected theorem UP.ctblClosed (hf : UT f) : UP fun A c => CtblClosed (f A c) := by
  unfold CtblClosed; prove_up

end Transfer

section Matching

variable {N X l g : V}

/-- A cardinal `l > ω` of the transitive set `N` with `|V_α| < l` in `N` for all `α < l` is a beth
fixed point of `N`. -/
theorem isBeth_setSub (hN : IsTrans N) (hZ : IsZFC (setSub N)) (hl : l ∈ N)
    (hlc : IsCard (V := setSub N) ⟨l, hl⟩) (hls : ∀ α : setSub N, (α : V) ∈ l →
      ∃ β : setSub N, (β : V) ∈ l ∧ Vs α ≼ᶜ β) (hω : omega ∈ l) :
    IsBeth (V := setSub N) ⟨l, hl⟩ := by
  refine isBeth_of_sizeLt hlc ((setEmb hN).mem_iff.1 ?_) fun α hα => ?_
  · rw [(setEmb hN).map_omega]; exact hω
  · obtain ⟨β, hβ, h⟩ := hls α ((setEmb hN).mem_iff.2 hα)
    exact ⟨β, (setEmb hN).mem_iff.1 hβ, h⟩

omit [IsZFC V] in
/-- The range of the inclusion of the transitive set `N`. -/
theorem mem_iff_setEmb (hN : IsTrans N) : ∀ x, x ∈ N ↔ ∃ w, x = setEmb hN w :=
  fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩

/-- The set `HC*_g`, in terms of the inclusion of `N` in the universe. -/
theorem isHCstar_iff (hN : IsTrans N) (hZ : IsZFC (setSub N)) (hl : l ∈ N) :
    IsHCstar N l g X ↔ ∀ y, y ∈ X ↔ ∃ α, α ∈ (⟨l, hl⟩ : setSub N) ∧
      HCExt (setEmb hN) (g ∩ setEmb hN (colP α)) y := by
  have h1 := mem_iff_setEmb hN
  refine forall_congr' fun y => iff_congr Iff.rfl ?_
  refine ((setEmb hN).exists_mem (x := (⟨l, hl⟩ : setSub N))
    (P := fun α => HCIn (NExt N (g ∩ colP α)) y)).trans ?_
  refine exists_congr fun α => and_congr_right fun _ => ?_
  rw [← (setEmb hN).map_colP]
  exact and_congr (mem_repl_ev h1) (exists_congr fun f => and_congr (mem_repl_ev h1) Iff.rfl)

/-- The `N`-generic filters on `Col(ω, <l)` are the images of the external generic filters. -/
theorem isGenOver_colP_iff (hN : IsTrans N) (hZ : IsZFC (setSub N)) (hl : l ∈ N) :
    IsGenOver N (colP l) (colR l) g ↔
      ∃ H : Generic (levyCol (⟨l, hl⟩ : setSub N)), IsImg (setEmb hN) H g := by
  rw [← isGenOver_iff (ℚ := levyCol (⟨l, hl⟩ : setSub N)) (mem_iff_setEmb hN)]
  change _ ↔ IsGenOver N (setEmb hN (colP _)) (setEmb hN (colR _)) g
  rw [(setEmb hN).map_colP, (setEmb hN).map_colR]; rfl

/-- Lemma 7.5, from (1) to (2), for a countable model `V`. -/
theorem isHCstar_two_aux [Countable V] (hN : IsTrans N) (hZ : IsZFC (setSub N)) (hl : l ∈ N)
    (hb : IsBeth (V := setSub N) ⟨l, hl⟩) (hg : IsGenOver N (colP l) (colR l) g)
    (h : IsHCstar N l g X) : X ⊆ Vs l ∧ GenClosed N l X ∧ CtblClosed X := by
  obtain ⟨H, hH⟩ := (isGenOver_colP_iff hN hZ hl).1 hg
  have h1 := hcStar_two (mem_iff_setEmb hN) hb hH ((isHCstar_iff hN hZ hl).1 h)
  rwa [show setEmb hN ⟨l, hl⟩ = l from rfl] at h1

/-- Lemma 7.5, from (2) to (1), for a countable model `V`. -/
theorem exists_isHCstar_aux [Countable V] (hN : IsTrans N) (hNc : N ≼ᶜ omega)
    (hZ : IsZFC (setSub N)) (hl : l ∈ N) (hb : IsBeth (V := setSub N) ⟨l, hl⟩) (hX : X ≼ᶜ omega)
    (hXl : X ⊆ Vs l) (h0 : ∅ ∈ X) (hp : ∀ x y, x ∈ X → y ∈ X → upair x y ∈ X)
    (h1 : GenClosed N l X) (h2 : CtblClosed X) :
    ∃ g, IsGenOver N (colP l) (colR l) g ∧ IsHCstar N l g X := by
  have he : setEmb hN ⟨l, hl⟩ = l := rfl
  obtain ⟨H, S, hS, h3⟩ := exists_hcStar (mem_iff_setEmb hN) hb hNc hX (by rwa [he]) h0 hp
    (by rwa [he]) h2
  exact ⟨S, (isGenOver_colP_iff hN hZ hl).2 ⟨H, hS⟩, (isHCstar_iff hN hZ hl).2 h3⟩

/-- **Lemma 7.5, from (1) to (2)**. If `X = HC*_g` for an `N`-generic `g` on `Col(ω, <l)`, then
`X ⊆ V_l`, every `y ∈ X` belongs to `N[h]` for some small generic `h ∈ X` with `V_l ∩ N[h] ⊆ X`, and
every nonempty `y ∈ X` is the range of some `f : ω → y` in `X`. Neither `N` nor `X` has to be
countable. -/
theorem IsHCstar.two (hN : IsTrans N) (hZ : IsZFC (setSub N)) (hl : l ∈ N)
    (hlc : IsCard (V := setSub N) ⟨l, hl⟩) (hls : ∀ α : setSub N, (α : V) ∈ l →
      ∃ β : setSub N, (β : V) ∈ l ∧ Vs α ≼ᶜ β) (hω : omega ∈ l)
    (hg : IsGenOver N (colP l) (colR l) g) (h : IsHCstar N l g X) :
    X ⊆ Vs l ∧ GenClosed N l X ∧ CtblClosed X := by
  obtain ⟨M, hM, hs⟩ := exists_countable_sub (s := {N, l, g, X}) (by simp)
  let N' : M := ⟨N, hs (by simp)⟩
  let l' : M := ⟨l, hs (by simp)⟩
  let g' : M := ⟨g, hs (by simp)⟩
  let X' : M := ⟨X, hs (by simp)⟩
  have hl' : l' ∈ N' := Sub.coe_mem.1 hl
  have h1 := (UP.map_iff (P := fun A c => IsTrans (c 0) ∧
    IsGenOver (c 0) (colP (c 1)) (colR (c 1)) (c 2) ∧ IsHCstar (c 0) (c 1) (c 2) (c 3))
    (by prove_up) (Sub.inc M) ![N', l', g', X']).1 ⟨hN, hg, h⟩
  have hZ' := isZFC_setSub M N' hZ
  have hb : IsBeth (V := setSub N') ⟨l', hl'⟩ :=
    (UP.map_iff (P := fun A c => IsBeth (c 0)) (by unfold IsBeth; prove_up) (setSubInc M N')
      ![⟨l', hl'⟩]).1 (isBeth_setSub hN hZ hl hlc hls hω)
  exact (UP.map_iff (P := fun A c => c 2 ⊆ Vs (c 1) ∧ GenClosed (c 0) (c 1) (c 2) ∧ CtblClosed (c 2))
    (by prove_up) (Sub.inc M) ![N', l', X']).2
      (isHCstar_two_aux h1.1 hZ' hl' hb h1.2.1 h1.2.2)

/-- **Lemma 7.5, from (2) to (1)**. If a countable set `X ⊆ V_l` is closed under pairs, contains `∅`
and satisfies (2), then `X = HC*_g` for some `N`-generic `g` on `Col(ω, <l)`.

Proof. The elements of `X` are listed, and a chain of `N`-generic filters in `X` is chosen such that
the extension by each filter contains the previous filter and the next element of the list. The
symmetric collapse of this chain (`IsChain.exists_collapse`) is `g`. The departures from the paper
are listed at `lemma7_5`. -/
theorem exists_isHCstar (hN : IsTrans N) (hNc : N ≼ᶜ omega) (hZ : IsZFC (setSub N)) (hl : l ∈ N)
    (hlc : IsCard (V := setSub N) ⟨l, hl⟩) (hls : ∀ α : setSub N, (α : V) ∈ l →
      ∃ β : setSub N, (β : V) ∈ l ∧ Vs α ≼ᶜ β) (hω : omega ∈ l) (hX : X ≼ᶜ omega) (hXl : X ⊆ Vs l)
    (h0 : ∅ ∈ X) (hp : ∀ x y, x ∈ X → y ∈ X → upair x y ∈ X) (h1 : GenClosed N l X)
    (h2 : CtblClosed X) : ∃ g, IsGenOver N (colP l) (colR l) g ∧ IsHCstar N l g X := by
  obtain ⟨M, hM, hs⟩ := exists_countable_sub (s := {N, l, X}) (by simp)
  let N' : M := ⟨N, hs (by simp)⟩
  let l' : M := ⟨l, hs (by simp)⟩
  let X' : M := ⟨X, hs (by simp)⟩
  have hl' : l' ∈ N' := Sub.coe_mem.1 hl
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩ := (UP.map_iff (P := fun A c => IsTrans (c 0) ∧
    c 0 ≼ᶜ omega ∧ c 2 ≼ᶜ omega ∧ c 2 ⊆ Vs (c 1) ∧ ∅ ∈ c 2 ∧
    (∀ x y, x ∈ c 2 → y ∈ c 2 → upair x y ∈ c 2) ∧ GenClosed (c 0) (c 1) (c 2) ∧ CtblClosed (c 2))
    (by prove_up) (Sub.inc M) ![N', l', X']).1 ⟨hN, hNc, hX, hXl, h0, hp, h1, h2⟩
  have hZ' := isZFC_setSub M N' hZ
  have hb : IsBeth (V := setSub N') ⟨l', hl'⟩ :=
    (UP.map_iff (P := fun A c => IsBeth (c 0)) (by unfold IsBeth; prove_up) (setSubInc M N')
      ![⟨l', hl'⟩]).1 (isBeth_setSub hN hZ hl hlc hls hω)
  exact (UP.map_iff (P := fun A c => ∃ g, IsGenOver (c 0) (colP (c 1)) (colR (c 1)) g ∧
    IsHCstar (c 0) (c 1) g (c 2)) (by prove_up) (Sub.inc M) ![N', l', X']).2
      (exists_isHCstar_aux h3 h4 hZ' hl' hb h5 h6 h7 h8 h9 h10)

end Matching

/-- **Lemma 7.5** (`lem:7.5`). Let `N` be a countable transitive model of ZFC, `l` a cardinal of `N`
such that `|V_α| < l` in `N` for all `α < l`, and `X ⊆ V_l` a countable set that is closed under
pairs. The following are equivalent:
* (1) `X = HC*_g` for some `N`-generic `g` on `Col(ω, <l)`;
* (2) every `y ∈ X` belongs to `N[h]` for some `h ∈ X` that is generic over `N` for a poset in
  `V_l^N`, with `V_l ∩ N[h] ⊆ X`, and every nonempty `y ∈ X` is the range of some `f : ω → y` in
  `X`.

In the paper the first clause of (2) says that `y` is `<l`-generic over `N` and `V_l ∩ N[y] ⊆ X`. An
element `y` of `X` need not be a generic filter, so the clause here has a generic `h ∈ X` with
`y ∈ N[h]`. The two forms are equivalent under the other hypotheses. For `h` as in (2),
`N[y] ⊆ N[h]`. Conversely, if the elements of `X` satisfy the clause of the paper, then the
transitive closure of `{y}` belongs to `V_l ∩ N[y] ⊆ X` and has a counting in `X`. This gives a real
`x ∈ X` with `y ∈ N[x]`, and `N[x] = N[h]` for a filter `h ∈ V_l ∩ N[x] ⊆ X` that is generic for a
poset in `V_l^N`.

The paper leaves two conditions implicit: `l` is uncountable in `N` (`Col(ω, <ω)` adds reals, and
the posets in `V_ω` do not), and `X` is nonempty, here in the form `∅ ∈ X`.

The paper takes a strong limit cardinal `l`. The lemma needs `|V_α| < l` for all `α < l`, because
(2) speaks of `V_l`. For the strong limit cardinal `l = ℶ_ω`, (1) does not imply (2). The set
`V_{ω+ω}` of `N` belongs to `V_l`, so that a nonempty `X` with (2) contains it. It has size `l` in
`N`, so that no poset of size less than `l` makes it countable, and it does not belong to `HC*_g`.
The limits of Woodin cardinals satisfy the condition.

The paper does not assume that `X` is closed under pairs, nor that `X ⊆ V_l`. Both follow from (1),
and the implication from (2) to (1) fails without either of them:
* if neither of `HC*_g` and `HC*_h` contains the other, then their union satisfies (2) and is not
  closed under pairs;
* the set of all `y` that are empty or have a counting in the union of the `N[g ↾ α]` satisfies (2)
  and contains `{l}`.

Departures from the paper in the proof from (2) to (1):
* The paper says that the `n`-th element `y` of `X`, which is generic over `N`, is generic over
  `N[g ↾ α]`, where `g ↾ α` is the part of `g` that is constructed before. This does not follow,
  since two sets that are generic over `N` need not belong to one generic extension of `N`. The
  closure of `X` under pairs replaces this step: the pair of `y` and the last filter belongs to the
  extension by a filter in `X`.
* The paper constructs the filters `g ↾ α` in `X` by an induction that also meets the dense sets.
  Here a chain of filters in `X` is built first, and `IsChain.exists_collapse` constructs `g` by an
  induction along the chain.
* The generic filters of the library are external and exist over countable models, so the proof
  takes place in a countable elementary submodel of `V` that contains `N`, `l` and `X`. -/
theorem lemma7_5 (hN : IsTrans N) (hNc : N ≼ᶜ omega) (hZ : IsZFC (setSub N)) (hl : l ∈ N)
    (hlc : IsCard (V := setSub N) ⟨l, hl⟩) (hls : ∀ α : setSub N, (α : V) ∈ l →
      ∃ β : setSub N, (β : V) ∈ l ∧ Vs α ≼ᶜ β) (hω : omega ∈ l) (hX : X ≼ᶜ omega) (hXl : X ⊆ Vs l)
    (h0 : ∅ ∈ X) (hp : ∀ x y, x ∈ X → y ∈ X → upair x y ∈ X) :
    (∃ g, IsGenOver N (colP l) (colR l) g ∧ IsHCstar N l g X) ↔
      (∀ y, y ∈ X → ∃ P R h, h ∈ X ∧ P ∈ N ∩ Vs l ∧ R ∈ N ∩ Vs l ∧ IsPoset P R ∧
        IsGenOver N P R h ∧ y ∈ NExt N h ∧ NExt N h ∩ Vs l ⊆ X) ∧
      ∀ y, y ∈ X → y ≠ ∅ → ∃ f, f ∈ X ∧ IsFunc f omega y ∧ ∀ z, z ∈ y → ∃ n, n ∈ (omega : V) ∧
        app f n = z :=
  ⟨fun ⟨_, hg, h⟩ => (IsHCstar.two hN hZ hl hlc hls hω hg h).2, fun ⟨h1, h2⟩ =>
    exists_isHCstar hN hNc hZ hl hlc hls hω hX hXl h0 hp h1 h2⟩

/-- **Sublemma 7.7** (`lem:7.7`). Let `l` be a limit of Woodin cardinals and `b ∈ ℚ_{<l}`. There are
stationarily many countable `X ⊆ V_l` with `X ∩ ⋃b ∈ b` that capture every maximal antichain `A ∈ X`
of `ℚ_{<δ}`, for every successor Woodin cardinal `δ ∈ X` with `⋃b ∈ V_δ`.

Departure from the paper: in the step of the chain that treats `δ`, the paper keeps the trace of the
submodel on `V_γ`, where `γ` is the supremum of the Woodin cardinals below `δ`. This level is too
small, for two reasons:
* If `γ` is less than the rank of `⋃b`, for instance if `δ` is the least Woodin cardinal and `⋃b` is
  not empty, then the trace on `⋃b` can change.
* If there is a largest Woodin cardinal `η < δ`, then `γ = η`. A maximal antichain of `ℚ_{<η}` is a
  subset of `V_η` and need not belong to `V_η`, so that the larger submodel can contain new ones,
  which are not captured although `η` has been treated.

The level here is larger than the rank of `b` and than every Woodin cardinal below `δ` (`lev`).

The rest of the argument is carried out as follows. The submodels capture predense sets, and maximal
antichains are predense. They are elementary submodels of an algebra on some `V_Λ`, `Λ > l`, that
has a function witnessing the failure of the sublemma as a parameter. The paper leaves to the reader
that some countable stage of the chain captures all the antichains in it. Here this is an
application of Fodor's lemma: at a stage of cofinality `ω`, the least cardinal that is not treated
belongs to an earlier stage, and these cardinals increase strictly along the chain, while each stage
is countable. -/
theorem sublemma7_7 (hl : IsLimWoodin l) (hb : b ∈ condQ l) :
    IsStat (goodHulls l b) ∧ sUnion (goodHulls l b) = Vs l := by
  have hP : DP fun c : Fin 1 → V => c 0 ∩ sUnion b ∈ b ∧ ∀ δ A, δ ∈ c 0 → A ∈ c 0 → IsSuccWoodin δ →
      sUnion b ∈ Vs δ → IsMaxAntichain (condQ δ) (towerRel (condQ δ)) A → CapturesA (c 0) A := by
    unfold IsSuccWoodin IsLimWoodin IsMaxAntichain CapturesA; prove_def
  by_contra hcon
  obtain ⟨E, hE, hE'⟩ := exists_avoid_countable (T := Vs l) (fun X => X ∩ sUnion b ∈ b ∧
    ∀ δ A, δ ∈ X → A ∈ X → IsSuccWoodin δ → sUnion b ∈ Vs δ →
      IsMaxAntichain (condQ δ) (towerRel (condQ δ)) A → CapturesA X A) hP hcon
  obtain ⟨X, hX, hXω, hcl, -, hXb, hcap⟩ :=
    exists_closed_captureAll hl hb hE (ord_mem_Vs hl.1 (empty_mem_lim hl.1))
  refine hE' X hX hXω ⟨hXb, fun δ A hδ hA hs hbδ hAm => ?_⟩ hcl
  have hδl : δ ∈ l := by have := (mem_Vs hl.1.1).1 (hX δ hδ); rwa [rk_ord hs.1.1.1.1.1] at this
  obtain ⟨a, ha, haX, h⟩ := hcap δ hδ ⟨hδl, hs.1, hs.2, hbδ⟩ A hA ⟨hAm.1, fun p hp => by
    obtain ⟨a, ha, c, h1, h2⟩ := hAm.2.2 p hp
    exact ⟨a, ha, c, h1.1, (le_towerRel.1 h2).2.2, (le_towerRel.1 h1).2.2⟩⟩
  exact ⟨a, haX, ha, h⟩

end DerivedModel
