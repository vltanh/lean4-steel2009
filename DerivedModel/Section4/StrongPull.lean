module

public import SetModel

/-!
# Generic filters over inner models, and isomorphic extensions

Let `i : W → V` be an end embedding, and let `G` be `V`-generic for the forcing notion `i.mapF ℙ` that
is given by a forcing notion `ℙ` of `W`.

* `Generic.exists_pullExt`: the end embedding of `W[G]` in `V[G]` that maps the value of the name `a`
  to the value of `i a`. `Generic.exists_eq_pullExt`: a subset of `X ∈ V_l` in `V[G]` belongs to
  `W[G]` if `V_l` is contained in `W`, `ℙ ∈ V_l` and `l` is a limit ordinal.
* `Generic.surjective_of`: an end embedding in `V[G]` whose range contains `V` and the generic filter is
  onto.
* `EndEmb.equivOf`: an end embedding that is onto is an isomorphism, and it preserves the notions that
  are given by one formula in all models (`EndEmb.uP_iff`, `EndEmb.uT_eq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel

universe u v

namespace Generic

variable {V : Type u} {W : Type u} [L.Structure V] [L.Structure W] [IsZF V] [IsZF W]

/-- The embedding of `W[G]` in `V[G]`. -/
theorem exists_pullExt (i : EndEmb W V) {ℙ : ForcingNotion W} (G : Generic (i.mapF ℙ)) :
    ∃ E : EndEmb (G.pull i).Ext G.Ext, (∀ a, E ((G.pull i).val a) = G.val (i a)) ∧
      ∀ a, E ((G.pull i).chkEmb a) = G.chkEmb (i a) :=
  ⟨Generic.evEmb (G := G.pull i) (G.chkEmb.comp i) (g := G.gen) fun q => by
    rw [EndEmb.comp_apply]
    exact G.chk_mem_gen, fun a => G.ev_gen (i a),
      fun x => Generic.evEmb_chk (G := G.pull i) (G.chkEmb.comp i) _ x⟩

theorem exists_mapF (i : EndEmb W V) (ℙ : ForcingNotion V) (hP : ∃ P, i P = ℙ.P)
    (hR : ∃ R, i R = ℙ.R) : ∃ ℙ' : ForcingNotion W, i.mapF ℙ' = ℙ := by
  obtain ⟨P, R, h⟩ := ℙ
  obtain ⟨P, rfl⟩ := hP
  obtain ⟨R, rfl⟩ := hR
  exact ⟨⟨P, R, i.isPoset_iff.1 h⟩, rfl⟩

/-- A subset of a set `X ∈ V_l` in `V[G]` belongs to `W[G]` if `V_l` is contained in `W`. -/
theorem exists_eq_pullExt (i : EndEmb W V) {ℙ : ForcingNotion W} (G : Generic (i.mapF ℙ))
    {E : EndEmb (G.pull i).Ext G.Ext} (hE : ∀ a, E ((G.pull i).chkEmb a) = G.chkEmb (i a)) {l X : V}
    (hl : IsLim l) (hW : ∀ x, x ∈ Vs l → ∃ w, i w = x) (hP : i ℙ.P ∈ Vs l) (hX : X ∈ Vs l)
    {x : G.Ext} (hx : x ⊆ G.chkEmb X) : ∃ y, E y = x := by
  obtain ⟨τ, hτ, rfl⟩ := G.exists_sel_eq hx
  obtain ⟨τ, rfl⟩ := hW _ (isTrans_mem_Vs hl hτ (prod_mem_Vs hl hX hP))
  refine ⟨(G.pull i).sel τ, E.eq_of fun u => ?_⟩
  rw [Generic.mem_sel]
  constructor
  · rintro ⟨w, q, h1, h2, rfl⟩
    obtain ⟨z, hz, h3⟩ := i.mem_map.1 h1
    obtain ⟨w, q, rfl⟩ : ∃ w' q', z = opair w' q' := by
      have h4 := hτ _ h1
      obtain ⟨X, rfl⟩ := hW X hX
      change _ ∈ prod (i X) (i ℙ.P) at h4
      rw [← i.map_prod, h3, i.mem_iff] at h4
      obtain ⟨a, b, -, -, h5⟩ := mem_prod.1 h4
      exact ⟨a, b, h5⟩
    rw [i.map_opair, opair_inj] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨_, (Generic.mem_sel _).2 ⟨w, q, hz, h2, rfl⟩, (hE w).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, q, h1, h2, rfl⟩ := (Generic.mem_sel _).1 hy
    exact ⟨i w, i q, by rw [← i.map_opair, i.mem_iff]; exact h1, h2, hE w⟩

/-- An end embedding in `V[G]` whose range contains `V` and the generic filter is onto. -/
theorem surjective_of {ℙ : ForcingNotion V} {G : Generic ℙ} {A : Type*} [L.Structure A] [IsZF A]
    (E : EndEmb A G.Ext) (h : ∀ x : V, ∃ a, E a = G.chkEmb x) (hg : ∃ a, E a = G.gen) :
    Function.Surjective E := fun w => by
  obtain ⟨a, rfl⟩ := G.val_surjective w
  obtain ⟨b, hb⟩ := h a
  obtain ⟨g, hg⟩ := hg
  exact ⟨ev g b, by rw [EndEmb.map_ev, hb, hg, G.ev_gen]⟩

end Generic

namespace EndEmb

variable {A B : Type u} [L.Structure A] [L.Structure B]

/-- An end embedding that is onto is an isomorphism. -/
noncomputable def equivOf (E : EndEmb A B) (hE : Function.Surjective E) : A ≃[L] B :=
  equivOfMem (Equiv.ofBijective E ⟨E.inj, hE⟩) fun _ _ => E.mem_iff

@[simp] theorem equivOf_apply (E : EndEmb A B) (hE : Function.Surjective E) (a : A) :
    E.equivOf hE a = E a := rfl

variable [IsZF A] [IsZF B] {n : ℕ}

/-- An isomorphism preserves the predicates that are given by one formula in all models. -/
theorem uP_iff (E : EndEmb A B) (hE : Function.Surjective E) {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}
    (hP : UP P) (c : Fin n → A) : P ⟨B⟩ (fun k => E (c k)) ↔ P ⟨A⟩ c :=
  hP.map_iff (E.equivOf hE).toElementaryEmbedding c

/-- An isomorphism preserves the operations that are given by one formula in all models. -/
theorem uT_eq (E : EndEmb A B) (hE : Function.Surjective E) {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (c : Fin n → A) : E (f ⟨A⟩ c) = f ⟨B⟩ fun k => E (c k) :=
  hf.map_eq (E.equivOf hE).toElementaryEmbedding c

end EndEmb

end SetModel
