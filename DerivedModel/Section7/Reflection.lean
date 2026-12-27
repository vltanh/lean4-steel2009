module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section5.Defs
public import DerivedModel.Section7.ADPlusSuslin
public import DerivedModel.Section7.ReflectionCodes
public import DerivedModel.Section7.ReflectionDefinability
public import DerivedModel.Section7.ReflectionElementary
public import DerivedModel.Section7.ReflectionStages

/-!
# The sets `A*` and the hereditarily countable sets of the derived model

Lemma 7.3 of J. R. Steel, *The derived model theorem*, and the facts on derived models that are
stated in the text of Section 7.

* `IsStar h A B`: for a set `A` of reals of `V[G ↾ α]`, `B` is the set `A*`: the projection
  `p[T] ∩ ℝ*` for an `l`-absolutely complemented tree `T ∈ V[G ↾ α]` with `p[T] = A`. It is the
  union of the sets `A^{V[G ↾ β]}`, `α ≤ β < l` (`isStar_union`), which is the definition of the
  paper.
* The structure `(HC*, ∈, A*)` is `(HC, ∈, A*)` as computed in the derived model `L(ℝ*, Hom*)`
  (`exists_hc_derivedM`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

/-- The set `B` is `A*`, for a set `A` of reals of `V[G ↾ α]`. The paper (p. 305) defines `A*` as
the union of the sets `A^{V[G ↾ β]}`, `α < β < l`, where `A^{V[G ↾ β]}` is the projection in
`V[G ↾ β]` of an `l`-absolutely complemented tree `T ∈ V[G ↾ α]` with `p[T] = A`. Here `A*` is
described by the tree: `A* = p[T] ∩ ℝ*`. The two descriptions agree by `isStar_union`. -/
def IsStar (h : IsRestr G K) (A : K.Ext) (B : G.Ext) : Prop :=
  ∃ Y T, IsAbsCompl (K.chkEmb l) omega Y T ∧ A = proj T Y ∧ B = proj (h.emb T) (h.emb Y) ∩ Rstar G

omit [Countable V] in
/-- The set `A*` is the union of the sets `A^{V[G ↾ β]}`, `α ≤ β < l`, as the paper defines it
(p. 305). The value of `A` in `V[G ↾ β]` is the projection there of the tree for `A`. -/
theorem isStar_union (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext} {B : G.Ext}
    (hB : IsStar h A B) : ∃ Y T, IsAbsCompl (K.chkEmb l) omega Y T ∧ A = proj T Y ∧
      ∀ x, x ∈ B ↔ ∃ β, β ∈ l ∧ ∃ (hαβ : α ⊆ β) (K' : Generic (levyCol β)) (h' : IsRestr G K')
        (y : K'.Ext), y ∈ proj (h.step h' hαβ T) (h.step h' hαβ Y) ∧ x = h'.emb y := by
  obtain ⟨Y, T, h1, h2, rfl⟩ := hB
  refine ⟨Y, T, h1, h2, fun x => ?_⟩
  obtain ⟨_, _, hS⟩ := h1
  have key : ∀ {β : V} (hαβ : α ⊆ β) {K' : Generic (levyCol β)} (h' : IsRestr G K') (y : K'.Ext),
      h'.emb y ∈ proj (h.emb T) (h.emb Y) ↔ y ∈ proj (h.step h' hαβ T) (h.step h' hαβ Y) := by
    intro β hαβ K' h' y
    have h3 := (h.step h' hαβ).isTr hS.left
    rw [(h.step h' hαβ).map_omega] at h3
    have h4 := h'.emb.mem_projM_iff (x := y) h3
    rwa [h'.emb.map_omega, h.emb_step h' hαβ, h.emb_step h' hαβ] at h4
  constructor
  · intro hx
    obtain ⟨hx, hxR⟩ := mem_inter.1 hx
    obtain ⟨β, hβ, K₁, h₁, y, hy, rfl⟩ := exists_stage hl.1.1 hxR
    obtain ⟨γ, hγ, hαγ, hβγ, K', h'⟩ := exists_later G hl.1.1 hα hβ
    refine ⟨γ, hγ, hαγ, K', h', h₁.step h' hβγ y, (key hαγ h' _).1 ?_, (h₁.emb_step h' hβγ y).symm⟩
    rwa [h₁.emb_step h' hβγ]
  · rintro ⟨β, hβ, hαβ, K', h', y, hy, rfl⟩
    exact mem_inter.2 ⟨(key hαβ h' y).2 hy, (h'.emb_mem_Rstar hl.1.1 hβ).2
      (mem_Rl.2 (mem_proj.1 hy).1)⟩

/-- The second description of `Hom*`: it is the set of the sets `A*`, for `A ∈ Hom_{<l}` of some
`V[G ↾ α]`, `α < l`. The paper defines `A*` as the union of the sets `A^{V[G ↾ β]}`, `α < β < l`
(`isStar_union`). (`text:hom-star-sets`) -/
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

/-- Every hereditarily countable set of the derived model belongs to some `V[G ↾ α]`, `α < l`, and
is hereditarily countable there. -/
theorem exists_hc_ext (hl : IsLimWoodin l) (y : HC (DerivedM G)) :
    ∃ α, α ∈ l ∧ ∃ (K : Generic (levyCol α)) (h : IsRestr G K) (x : HC K.Ext),
      (y.1 : G.Ext) = h.emb x.1 := by
  obtain ⟨z, p, q, hc⟩ := exists_hCode y.2
  have h1 := hc.map (InL.emb (opair (Rstar G) (Homstar G)))
  obtain ⟨α, hα, -, K, h, r, -, hr⟩ := exists_common_isRestr G hl.1.1 (empty_mem_lim hl.1)
    ![(z : G.Ext), (p : G.Ext), (q : G.Ext)] fun i => by
      fin_cases i
      · exact (mem_Rl_derivedM_iff hl.1 G z).1 hc.1.1
      · exact (mem_Rl_derivedM_iff hl.1 G p).1 hc.1.2.1
      · exact (mem_Rl_derivedM_iff hl.1 G q).1 hc.1.2.2
  have h2 : HCode (h.emb (r 0)) (h.emb (r 1)) (h.emb (r 2)) (y.1 : G.Ext) := by
    rw [← hr 0, ← hr 1, ← hr 2]; exact h1
  obtain ⟨x, hx, hx'⟩ := HCode.exists_eq h.emb h2
  exact ⟨α, hα, K, h, ⟨x, hx'.isHC⟩, hx.symm⟩

/-- The first order theory of the derived model does not depend on the generic filter.
(`text:theory-independent`) -/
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

/-- **Lemma 7.3 for finitely many sets** (`lem:7.3`). For `l`-absolutely complemented trees `T_i` of
`V[G ↾ α]`, the structure `(HC, ∈, p[T_i])` of `V[G ↾ α]` is an elementary substructure of
`(HC*, ∈, p[T_i] ∩ ℝ*)`. The proof is by induction on the formula, for all `α < l` at the same time:
the structures of the models `V[G ↾ β]` form an elementary chain by Theorem 3.6 (`hcSat_step`), and
`HC*` is their union. -/
theorem hcSat_star_iff (hl : IsLimWoodin l) {k : ℕ} {B : Fin k → DerivedM G} {n : ℕ}
    (φ : (LP k).BoundedFormula Empty n) : ∀ {α : V} (_ : α ∈ l) {K : Generic (levyCol α)}
      (h : IsRestr G K) {Y T : Fin k → K.Ext} (_ : ∀ i, IsAbsCompl (K.chkEmb l) omega (Y i) (T i))
      (_ : ∀ i, (B i : G.Ext) = proj (h.emb (T i)) (h.emb (Y i)) ∩ Rstar G) (c : Fin n → HC K.Ext)
      (c' : Fin n → HC (DerivedM G)) (_ : ∀ i, ((c' i).1 : G.Ext) = h.emb (c i).1),
        HCSat (fun i => proj (T i) (Y i)) φ c ↔ HCSat B φ c' := by
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  | equal t₁ t₂ =>
    intro α hα K h Y T hT hB c c' hc
    obtain ⟨i, rfl⟩ := exists_var_LP t₁
    obtain ⟨j, rfl⟩ := exists_var_LP t₂
    rw [hcSat_equal, hcSat_equal, Subtype.ext_iff, hc, hc, h.emb.eq_iff]
  | rel R ts =>
    intro α hα K h Y T hT hB c c' hc
    cases R with
    | mem =>
      obtain ⟨i, hi⟩ := exists_var_LP (ts 0)
      obtain ⟨j, hj⟩ := exists_var_LP (ts 1)
      refine (hcSat_mem hi hj).trans (Iff.trans ?_ (hcSat_mem hi hj).symm)
      rw [← SetModel.coe_mem_coe, hc, hc, h.emb.mem_iff]
    | pred p =>
      obtain ⟨i, hi⟩ := exists_var_LP (ts 0)
      refine (hcSat_pred hi).trans (Iff.trans ?_ (hcSat_pred hi).symm)
      obtain ⟨_, _, hS⟩ := hT p
      have h1 := h.emb.mem_projM_iff (x := (c i).1) hS.left
      rw [h.emb.map_omega] at h1
      rw [← SetModel.coe_mem_coe, hc, hB, mem_inter, h.emb_mem_Rstar hl.1.1 hα]
      exact ⟨fun h2 => ⟨h1.2 h2, projM_subset _ h2⟩, fun h2 => h1.1 h2.1⟩
  | imp φ ψ ih₁ ih₂ =>
    exact fun hα K h Y T hT hB c c' hc => hcSat_imp.trans ((imp_congr (ih₁ hα h hT hB c c' hc)
      (ih₂ hα h hT hB c c' hc)).trans hcSat_imp.symm)
  | @all n φ ih =>
    intro α hα K h Y T hT hB c c' hc
    have hs : ∀ {β : V} {K : Generic (levyCol β)} (h : IsRestr G K) {c : Fin n → HC K.Ext} {x : HC K.Ext}
        {x' : HC (DerivedM G)}, (∀ i, ((c' i).1 : G.Ext) = h.emb (c i).1) → (x'.1 : G.Ext) = h.emb x.1 →
          ∀ i : Fin (n + 1), (((Fin.snoc (α := fun _ => HC (DerivedM G)) c' x' i).1 : DerivedM G) : G.Ext) =
            h.emb (Fin.snoc (α := fun _ => HC K.Ext) c x i).1 := fun {β K} h {c x x'} hc hx i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rwa [Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hc i
    constructor
    · refine fun h1 => hcSat_all.2 fun x' => ?_
      obtain ⟨β, hβ, K₁, h₁, y, hy⟩ := exists_hc_ext hl x'
      obtain ⟨γ, hγ, hαγ, hβγ, K', h'⟩ := exists_later G hl.1.1 hα hβ
      have h2 := (hcSat_step hl hα hγ h h' hαγ hT φ.all c
        (fun i => ⟨_, (h.step h' hαγ).isHC (c i).2⟩) fun _ => rfl).1 h1
      refine (ih hγ h' (fun i => (hT i).step hl hα hγ h h' hαγ) (fun i => ?_) _ _ (hs h' (fun i => ?_) ?_)).1
        (hcSat_all.1 h2 ⟨_, (h₁.step h' hβγ).isHC y.2⟩)
      · rw [hB, h.emb_step h' hαγ, h.emb_step h' hαγ]
      · rw [hc, h.emb_step h' hαγ]
      · rw [hy, h₁.emb_step h' hβγ]
    · refine fun h1 => hcSat_all.2 fun x => ?_
      obtain ⟨x', hx⟩ := exists_hc_derivedM hl hα h x
      exact (ih hα h hT hB _ _ (hs h hc hx)).2 (hcSat_all.1 h1 x')

/-- **Lemma 7.3** (`lem:7.3`). For `α < l` and `A ∈ Hom_{<l}` of `V[G ↾ α]`, the structure
`(HC, ∈, A)` of `V[G ↾ α]` is an elementary substructure of `(HC*, ∈, A*)`. This is the case of one
set of `hcSat_star_iff`. -/
theorem lemma7_3 (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) {A' : DerivedM G} (hA' : IsStar h A A') {n : ℕ}
    (φ : (LP 1).BoundedFormula Empty n) (c : Fin n → HC K.Ext) (c' : Fin n → HC (DerivedM G))
    (hc : ∀ i, ((c' i).1 : G.Ext) = h.emb (c i).1) : HCSat ![A] φ c ↔ HCSat ![A'] φ c' := by
  obtain ⟨Y, T, hT, rfl, h1⟩ := hA'
  have h2 := hcSat_star_iff hl (B := ![A']) φ hα h (Y := fun _ => Y) (T := fun _ => T) (fun _ => hT)
    (fun i => by have hi : i = 0 := Subsingleton.elim _ _
                 subst hi; exact h1) c c' hc
  rwa [show ![proj T Y] = fun _ : Fin 1 => proj T Y from funext fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi; rfl]

/-- **`AD⁺` from Suslin sets in a larger model** (`text:adplus-suslin`). Let `W ⊆ N` be models of ZF
with the same reals, `N` a model of AD. If every set of reals of `W` is Suslin in `N`, then `W`
satisfies `AD⁺`. The two models need not have the same ordinals. The paper states this without
proof. The clauses of `AD⁺` are proved in `Section7/ADPlusSuslin.lean`, without dependent choice for
the reals of `N`. -/
theorem adPlus_of_suslin {W N : Type u} [L.Structure W] [L.Structure N] [IsZF W] [IsZF N]
    (e : EndEmb W N) (hR : e (Rl W) = Rl N) (hN : AD N)
    (h : ∀ A : W, A ⊆ Rl W → IsSuslin (e A)) : ADPlus W where
  ad := e.ad (fun x hx => by
    rw [← hR] at hx
    obtain ⟨y, -, rfl⟩ := e.mem_map.1 hx
    exact ⟨y, rfl⟩) hN
  dc := dcon_of_suslin hR h
  ordDet := ordDet_of_suslin hR hN h
  infBorel _ hA := infBorel_of_suslin hR hN h hA

end DerivedModel
