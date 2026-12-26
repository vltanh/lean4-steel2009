module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section5.Defs
public import DerivedModel.Section7.ReflectionCodes
public import DerivedModel.Section7.ReflectionDefinability
public import DerivedModel.Section7.ReflectionStages

/-!
# The sets `A*` and the hereditarily countable sets of the derived model

Lemma 7.3 of J. R. Steel, *The derived model theorem*, and the facts on derived models that are stated in
the text of Section 7.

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
  rw [mem_Homstar hl.1.1]
  constructor
  · rintro ⟨α, hα, K, h, Y, T, h1, rfl⟩
    refine ⟨α, hα, K, h, proj T Y, ?_, Y, T, h1, rfl, rfl⟩
    rw [homLt_eq_uBk (hl.ext (sizeLt_levyCol hl hα) K)]
    exact mem_UBk.2 ⟨Y, T, h1, rfl⟩
  · rintro ⟨α, hα, K, h, A, -, Y, T, h1, -, rfl⟩
    exact ⟨α, hα, K, h, Y, T, h1, rfl⟩

/-- The set `Hom*` is closed under complements in `ℝ*`. (`text:homstar-compl`) -/
theorem compl_mem_Homstar (hl : IsLimWoodin l) {A : G.Ext} (hA : A ∈ Homstar G) :
    Rstar G \ A ∈ Homstar G := by
  obtain ⟨α, hα, K, h, Y, T, ⟨Z, U, h1⟩, rfl⟩ := (mem_Homstar hl.1.1 G).1 hA
  refine (mem_Homstar hl.1.1 G).2 ⟨α, hα, K, h, Z, U, ⟨Y, T, h1.symm⟩, ?_⟩
  rw [h1.symm.star_eq hl hα h]

set_option linter.unusedSectionVars false in
/-- The hereditarily countable sets of `V[G ↾ α]`, `α < l`, are those of the derived model that
belong to `V[G ↾ α]`. -/
theorem exists_hc_derivedM (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) (x : HC K.Ext) :
    ∃ y : HC (DerivedM G), (y.1 : G.Ext) = h.emb x.1 := by
  obtain ⟨z, p, q, hc⟩ := exists_hCode x.2
  have hmem : ∀ {r : K.Ext}, r ∈ Rl K.Ext → ∃ r' : DerivedM G, (r' : G.Ext) = h.emb r := fun hr =>
    ⟨⟨_, (inL_left _ _).mem ((h.emb_mem_Rstar hl.1.1 hα).2 hr)⟩, rfl⟩
  obtain ⟨z', hz⟩ := hmem hc.1.1
  obtain ⟨p', hp⟩ := hmem hc.1.2.1
  obtain ⟨q', hq⟩ := hmem hc.1.2.2
  have h1 := hc.map h.emb
  rw [← hz, ← hp, ← hq] at h1
  obtain ⟨y, hy, hy'⟩ := HCode.exists_eq (InL.emb (opair (Rstar G) (Homstar G))) h1
  exact ⟨⟨y, hy'.isHC⟩, hy⟩

/-- Every hereditarily countable set of the derived model belongs to some `V[G ↾ α]`, `α < l`, and is
hereditarily countable there. -/
theorem exists_hc_ext (hl : IsLimWoodin l) (y : HC (DerivedM G)) :
    ∃ α, α ∈ l ∧ ∃ (K : Generic (levyCol α)) (h : IsRestr G K) (x : HC K.Ext),
      (y.1 : G.Ext) = h.emb x.1 := by
  obtain ⟨z, p, q, hc⟩ := exists_hCode y.2
  have h1 := hc.map (InL.emb (opair (Rstar G) (Homstar G)))
  obtain ⟨α, hα, -, K, h, r, -, hr⟩ := exists_common_stage G hl.1.1 (empty_mem_lim hl.1)
    ![(z : G.Ext), (p : G.Ext), (q : G.Ext)] fun i => by
      fin_cases i
      · exact (mem_Rl_derivedM_iff hl.1 G z).1 hc.1.1
      · exact (mem_Rl_derivedM_iff hl.1 G p).1 hc.1.2.1
      · exact (mem_Rl_derivedM_iff hl.1 G q).1 hc.1.2.2
  have h2 : HCode (h.emb (r 0)) (h.emb (r 1)) (h.emb (r 2)) (y.1 : G.Ext) := by
    rw [← hr 0, ← hr 1, ← hr 2]; exact h1
  obtain ⟨x, hx, hx'⟩ := HCode.exists_eq h.emb h2
  exact ⟨α, hα, K, h, ⟨x, hx'.isHC⟩, hx.symm⟩

/-- The first order theory of the derived model does not depend on the generic filter. (`text:theory-independent`) -/
theorem derivedM_theory_independent (hl : IsLimWoodin l) (G H : Generic (levyCol l))
    (φ : L.BoundedFormula Empty 0) :
    φ.Realize (M := DerivedM G) Empty.elim ![] ↔ φ.Realize (M := DerivedM H) Empty.elim ![] := by
  have hU : UP.{u} fun A (c : Fin 4 → A) => RC (InL (opair (c 2) (c 3))) φ ![] :=
    (UP.rC (N := fun _ X x => InL X x) (by prove_up) φ (p := fun _ c => opair (c 2) (c 3))
      (w := Fin.elim0) (by prove_up) fun i => i.elim0).congr fun A c =>
        iff_of_eq (congrArg _ (funext fun i => i.elim0))
  have h1 : ∀ G : Generic (levyCol l), φ.Realize (M := DerivedM G) Empty.elim ![] ↔
      RC (InL (opair (Rstar G) (Homstar G))) φ ![] := fun G => by
    rw [show (![] : Fin 0 → G.Ext) = fun i => ((![] : Fin 0 → DerivedM G) i : G.Ext) from
      funext fun i => i.elim0]
    exact (rC_iff φ _).symm
  rw [h1, h1]
  exact generic_iff hl.1 G H hU ∅ ∅

/-- **Lemma 7.3** (`lem:7.3`). For `α < l` and `A ∈ Hom_{<l}` of `V[G ↾ α]`, the structure `(HC, ∈, A)` of
`V[G ↾ α]` is an elementary substructure of `(HC*, ∈, A*)`. -/
theorem lemma7_3 (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) {A' : DerivedM G} (hA' : IsStar h A A') {n : ℕ}
    (φ : (LP 1).BoundedFormula Empty n) (c : Fin n → HC K.Ext) (c' : Fin n → HC (DerivedM G))
    (hc : ∀ i, ((c' i).1 : G.Ext) = h.emb (c i).1) : HCSat ![A] φ c ↔ HCSat ![A'] φ c' := by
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
