module

public import DerivedModel.Section7.Capturing
public import DerivedModel.Section7.Reflection

/-!
# The reals of a symmetric collapse in a generic ultrapower

Lemma 7.5, Lemma 7.6 and Sublemma 7.7 of J. R. Steel, *The derived model theorem*.

* `NExt N g`: the extension `N[g]` of a transitive set `N`, for a set `g`: the values at `g` of the
  names in `N`.
* `IsHCstar N l g X`: the set `X` is `HC*_g`, the set of the hereditarily countable sets of the models
  `N[g ↾ α]`, `α < l`.
* `Captures X a A`: the set `X` captures the antichain `A` at `a ∈ A`.
* `IsSuccWoodin δ`: `δ` is a Woodin cardinal that is not a limit of Woodin cardinals.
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

/-- **Lemma 7.5** (`lem:7.5`). Let `N` be a countable transitive model of ZFC, `l` a cardinal of `N` such that
`|V_α| < l` in `N` for all `α < l`, and `X ⊆ V_l` a countable set that is closed under pairs. Then
`X = HC*_g` for some `N`-generic `g` on `Col(ω, <l)` if and only if every `y ∈ X` belongs to `N[h]` for
some `h ∈ X` that is generic over `N` for a poset in `V_l^N`, with `V_l ∩ N[h] ⊆ X`, and every nonempty
`y ∈ X` is the range of some `f : ω → y` in `X`.

The paper leaves two conditions implicit: `l` is uncountable in `N` (`Col(ω, <ω)` adds reals, and the
posets in `V_ω` do not), and `X` is nonempty, here in the form `∅ ∈ X`.

The paper takes a strong limit cardinal `l`. The lemma needs `|V_α| < l` for all `α < l`, because (2)
speaks of `V_l`. For the strong limit cardinal `l = ℶ_ω` the set `V_{ω+ω}` of `N` belongs to `V_l` and
has size `l`, so that no poset of size less than `l` makes it countable: (1) does not imply (2), and (2)
does not imply (1). The limits of Woodin cardinals satisfy the condition.

The paper does not assume that `X` is closed under pairs, nor that `X ⊆ V_l`. Both follow from (1), and
the implication from (2) to (1) fails without either of them:
* the union of `HC*_g` and `HC*_h` satisfies (2), also when no generic extension of `N` contains both
  `g ↾ α` and `h ↾ α`;
* the set of all `y` that are empty or have a counting in the union of the `N[g ↾ α]` satisfies (2) and
  contains `{l}`. -/
theorem lemma7_5 (hN : IsTrans N) (hNc : N ≼ᶜ omega) (hZ : IsZFC (setSub N)) (hl : l ∈ N)
    (hlc : IsCard (V := setSub N) ⟨l, hl⟩) (hls : ∀ α : setSub N, (α : V) ∈ l →
      ∃ β : setSub N, (β : V) ∈ l ∧ Vs α ≼ᶜ β) (hω : omega ∈ l) (hX : X ≼ᶜ omega) (hXl : X ⊆ Vs l)
    (h0 : ∅ ∈ X) (hp : ∀ x y, x ∈ X → y ∈ X → upair x y ∈ X) :
    (∃ g, IsGenOver N (colP l) (colR l) g ∧ IsHCstar N l g X) ↔
      (∀ y, y ∈ X → ∃ P R h, h ∈ X ∧ P ∈ N ∩ Vs l ∧ R ∈ N ∩ Vs l ∧ IsPoset P R ∧
        IsGenOver N P R h ∧ y ∈ NExt N h ∧ NExt N h ∩ Vs l ⊆ X) ∧
      ∀ y, y ∈ X → y ≠ ∅ → ∃ f, f ∈ X ∧ IsFunc f omega y ∧ ∀ z, z ∈ y → ∃ n, n ∈ (omega : V) ∧
        app f n = z := by
  sorry

/-- **Sublemma 7.7** (`lem:7.7`). Let `l` be a limit of Woodin cardinals and `b ∈ ℚ_{<l}`. There are stationarily
many countable `X ⊆ V_l` with `X ∩ ⋃b ∈ b` that capture every maximal antichain `A ∈ X` of `ℚ_{<δ}`,
for every successor Woodin cardinal `δ ∈ X` with `⋃b ∈ V_δ`. -/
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
