module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section5.Defs
public import DerivedModel.Section7.Homstar

/-!
# Reflection from the derived model to `Hom_{<λ}`

Lemmas 7.3 and 7.4 and Corollary 7.8 of J. R. Steel, *The derived model theorem*, and the facts on
derived models that are stated in the text of Section 7.

* `IsStar h A B`: for a set `A` of reals of `V[G ↾ α]`, `B` is the set `A*`: the projection `p[T] ∩ ℝ*`
  for an `l`-absolutely complemented tree `T ∈ V[G ↾ α]` with `p[T] = A`.
* The structure `(HC*, ∈, A*)` is `(HC, ∈, A*)` as computed in the derived model `L(ℝ*, Hom*)`
  (`exists_hc_derivedM`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

/-- The set `B` is `A*`, for a set `A` of reals of `V[G ↾ α]`. -/
def IsStar (h : IsRestr G K) (A : K.Ext) (B : G.Ext) : Prop :=
  ∃ Y T, IsAbsCompl (K.chkEmb l) omega Y T ∧ A = proj T Y ∧ B = proj (h.emb T) (h.emb Y) ∩ Rstar G

/-- The second description of `Hom*`: it is the set of the sets `A*`, for `A ∈ Hom_{<l}` of some
`V[G ↾ α]`, `α < l`. (`text:hom-star-sets`) -/
theorem mem_Homstar_iff_exists_isStar (hl : IsLimWoodin l) (B : G.Ext) : B ∈ Homstar G ↔
    ∃ α, α ∈ l ∧ ∃ (K : Generic (levyCol α)) (h : IsRestr G K) (A : K.Ext),
      A ∈ HomLt (K.chkEmb l) omega ∧ IsStar h A B := by
  sorry

/-- The set `Hom*` is closed under complements in `ℝ*`. (`text:homstar-compl`) -/
theorem compl_mem_Homstar (hl : IsLimWoodin l) {A : G.Ext} (hA : A ∈ Homstar G) :
    Rstar G \ A ∈ Homstar G := by
  sorry

/-- The hereditarily countable sets of `V[G ↾ α]`, `α < l`, are those of the derived model that
belong to `V[G ↾ α]`. -/
theorem exists_hc_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) (x : HC K.Ext) :
    ∃ y : HC (DerivedM G), (y.1 : G.Ext) = h.emb x.1 := by
  sorry

/-- Every hereditarily countable set of the derived model belongs to some `V[G ↾ α]`, `α < l`, and is
hereditarily countable there. -/
theorem exists_hc_ext (hl : IsLimWoodin l) (y : HC (DerivedM G)) :
    ∃ α, α ∈ l ∧ ∃ (K : Generic (levyCol α)) (h : IsRestr G K) (x : HC K.Ext),
      (y.1 : G.Ext) = h.emb x.1 := by
  sorry

/-- The first order theory of the derived model does not depend on the generic filter. (`text:theory-independent`) -/
theorem derivedM_theory_independent (hl : IsLimWoodin l) (G H : Generic (levyCol l))
    (φ : L.BoundedFormula Empty 0) :
    φ.Realize (M := DerivedM G) Empty.elim ![] ↔ φ.Realize (M := DerivedM H) Empty.elim ![] := by
  sorry

/-- **Lemma 7.3** (`lem:7.3`). For `α < l` and `A ∈ Hom_{<l}` of `V[G ↾ α]`, the structure `(HC, ∈, A)` of
`V[G ↾ α]` is an elementary substructure of `(HC*, ∈, A*)`. -/
theorem lemma7_3 (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) {A' : DerivedM G} (hA' : IsStar h A A') {n : ℕ}
    (φ : (LP 1).BoundedFormula Empty n) (c : Fin n → HC K.Ext) (c' : Fin n → HC (DerivedM G))
    (hc : ∀ i, ((c' i).1 : G.Ext) = h.emb (c i).1) : HCSat ![A] φ c ↔ HCSat ![A'] φ c' := by
  sorry

/-- **Lemma 7.4** (`lem:7.4`). Let `A ∈ Hom_{<l}` of `V[G ↾ α]`, `α < l`, and let `φ` be a sentence with two
additional predicate symbols. If `(HC*, ∈, A*, B) ⊨ φ` for some `B ⊆ ℝ*` in `L(ℝ*, Hom*)`, then
`(HC, ∈, A, B) ⊨ φ` in `V[G ↾ α]` for some `B ∈ Hom_{<l}` of `V[G ↾ α]`. -/
theorem lemma7_4 (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) {A' : DerivedM G} (hA' : IsStar h A A')
    (φ : (LP 2).BoundedFormula Empty 0)
    (hB : ∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSat ![A', B] φ ![]) :
    ∃ B, B ∈ HomLt (K.chkEmb l) (omega : K.Ext) ∧ HCSat ![A, B] φ ![] := by
  sorry

/-- **Corollary 7.8** (`cor:7.8`). If `A ∈ Hom*` and there is a `B ⊆ ℝ*` in `L(ℝ*, Hom*)` with
`(HC*, ∈, A, B) ⊨ φ`, then there is such a set in `Hom*`. -/
theorem corollary7_8 (hl : IsLimWoodin l) (G : Generic (levyCol l)) {A : DerivedM G}
    (hA : (A : G.Ext) ∈ Homstar G) (φ : (LP 2).BoundedFormula Empty 0)
    (hB : ∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSat ![A, B] φ ![]) :
    ∃ B : DerivedM G, (B : G.Ext) ∈ Homstar G ∧ HCSat ![A, B] φ ![] := by
  sorry

/-- **`AD⁺` from Suslin sets in a larger model** (`text:adplus-suslin`). Let `W ⊆ N` be models of ZF with the same
reals, `N` a model of AD. If every set of reals of `W` is Suslin in `N`, then `W` satisfies `AD⁺`. The
two models need not have the same ordinals. -/
theorem adPlus_of_suslin {W N : Type u} [L.Structure W] [L.Structure N] [IsZF W] [IsZF N]
    (e : EndEmb W N) (hR : e (Rl W) = Rl N) (hN : AD N)
    (h : ∀ A : W, A ⊆ Rl W → IsSuslin (e A)) : ADPlus W := by
  sorry

omit [Countable V] in
/-- **Footnote 7** (`fn:7`). Let `M ⊆ V` be a model of ZF with the reals of `V`, and let `l` be a limit of Woodin
cardinals of `V`. If every set of reals of `M` is in `Hom_{<l}`, then `M` satisfies `AD⁺`. -/
theorem footnote7 {M : Type u} [L.Structure M] [IsZF M] (hl : IsLimWoodin l) (e : EndEmb M V)
    (hR : e (Rl M) = Rl V) (h : ∀ A : M, A ⊆ Rl M → e A ∈ HomLt l omega) : ADPlus M := by
  sorry

end DerivedModel
