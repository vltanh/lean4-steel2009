module

public import DerivedModel.Section2.AbsComplFormula
public import DerivedModel.Section7.Homstar
public import DerivedModel.Section9.Theorem9_3
public import SetModel.Forcing.GenericExtension

/-!
# Transfer of the derived model along isomorphisms

Auxiliary facts for the results on arbitrary generic extensions.

* `isoEmb e`: an isomorphism as an end embedding.
* `endEmb_ext`: two end embeddings of a generic extension that agree on the ground model are equal.
* `IsRestr.carrier_eq`: the filter `G ↾ α` as an external set.
* `UP.adPlus`, `UP.scsReals`, `UP.adr`: one formula defines `AD⁺`, "`B` is a Suslin and co-Suslin set of
  reals", and `AD_ℝ` in all models of ZF.
* `exists_inL_equiv`: an isomorphism between models restricts to an isomorphism between the models
  `L(X)` and `L(e(X))`.
* `subset_Rl_of_coe`: a set of `L(X)` whose elements are reals is a set of reals in `L(X)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Iso

variable {W U : Type u} [L.Structure W] [L.Structure U]

/-- An isomorphism as an end embedding. -/
def isoEmb (e : W ≃[L] U) : EndEmb W U :=
  ⟨e, fun _ _ => mem_equiv e, e.injective, fun _ u _ => ⟨e.symm u, (e.apply_symm_apply u).symm⟩⟩

@[simp] theorem isoEmb_apply (e : W ≃[L] U) (x : W) : isoEmb e x = e x := rfl

variable [IsZF W] [IsZF U]

/-- An isomorphism `e` restricts to an isomorphism between `L(X)` and `L(e(X))`. -/
theorem exists_inL_equiv (e : W ≃[L] U) {X : W} {Y : U} (h : e X = Y) :
    ∃ t : classSub (InL X) ≃[L] classSub (InL Y), ∀ x, (t x : U) = e x := by
  subst h
  have h1 : ∀ x, InL (e X) (e x) ↔ InL X x := fun x =>
    (isoEmb e).inL_iff fun α _ => ⟨e.symm α, e.apply_symm_apply α⟩
  refine ⟨equivOfMem (Equiv.ofBijective (fun x => ⟨e x, (h1 x).2 x.property⟩)
    ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun ⟨w, hw⟩ => ?_⟩)
    fun x y => ?_, fun x => rfl⟩
  · obtain ⟨x, rfl⟩ := e.surjective w
    exact ⟨⟨x, (h1 x).1 hw⟩, rfl⟩
  · rw [← SetModel.coe_mem_coe]; exact (mem_equiv e).trans SetModel.coe_mem_coe

omit [L.Structure U] [IsZF U] in
/-- A set of `L(X)` whose elements are reals is a set of reals in `L(X)`. -/
theorem subset_Rl_of_coe {X : W} {A : classSub (InL X)} (h : (A : W) ⊆ Rl W) :
    A ⊆ Rl (classSub (InL X)) := fun x hx => by
  have h1 := mem_Rl.1 (h _ (SetModel.coe_mem_coe.2 hx))
  have h2 := (InL.emb X).isFunc_iff (f := x) (x := omega) (y := omega)
  rw [EndEmb.map_omega] at h2
  exact mem_Rl.2 (h2.1 h1)

end Iso

/-! ### Notions with one definition in all models -/

theorem UP.adPlus : UP.{u} fun M (_ : Fin 0 → M) => ADPlus M := by
  have h : UP.{u} fun M (_ : Fin 0 → M) => (∀ A : M, A ⊆ Rl M → IsDet omega evs A) ∧ DCon (Rl M) ∧
      (∀ θ l f A : M, IsTheta θ → l ∈ θ → l ≠ ∅ → IsCtsM l f → A ⊆ Rl M →
        IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A)) ∧
      ∀ A : M, A ⊆ Rl M → ∃ S l i, IsCode S l ∧ i ∈ l ∧ cdA S i = A := by prove_up
  exact h.congr fun M _ => ⟨fun h => ⟨h.ad, h.dc, h.ordDet, h.infBorel⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem UP.scsReals : UP.{u} fun M (c : Fin 1 → M) => c 0 ⊆ Rl M ∧ SCS (c 0) := by
  unfold SCS IsSuslin IsTreeOn proj IsBranch; prove_up

theorem UP.adr : UP.{u} fun M (_ : Fin 0 → M) => ADR M := by
  unfold ADR; prove_up

section Ext

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Two end embeddings of a generic extension that agree on the ground model are equal. -/
theorem endEmb_ext {ℙ : ForcingNotion V} (K : Generic ℙ) {W : Type u} [L.Structure W] [IsZF W]
    (j j' : EndEmb K.Ext W) (h : ∀ x, j (K.chkEmb x) = j' (K.chkEmb x)) (x : K.Ext) : j x = j' x := by
  have hg : j K.gen = j' K.gen := j.eq_of fun u => by
    rw [j'.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, -, rfl⟩ := K.mem_gen.1 hy
      exact ⟨_, hy, (h p).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, -, rfl⟩ := K.mem_gen.1 hy
      exact ⟨_, hy, h p⟩
  obtain ⟨a, rfl⟩ := K.val_surjective x
  rw [← K.ev_gen a, j.map_ev, j'.map_ev, hg, h]

end Ext

section Restr

variable {V : Type u} [L.Structure V] [IsZFC V] {l α : V}

theorem IsRestr.carrier_eq {G : Generic (levyCol l)} {K : Generic (levyCol α)} (h : IsRestr G K) :
    K.carrier = {p | p ∈ G.carrier ∧ p ∈ colP α} := Set.ext fun _ => h.mem_iff

end Restr

end DerivedModel
