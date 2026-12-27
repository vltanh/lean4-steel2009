module

public import DerivedModel.Basic.Absorption
public import DerivedModel.Section3.Closure
public import DerivedModel.Section3.ClosureWoodin
public import DerivedModel.Section4.Statements

/-!
# Two successive small extensions, and the continuations of sets of reals

Let `l` be a limit of Woodin cardinals and `G` a generic filter on a poset of size less than `l`.

* `exists_small_iteration`: if `K` is a `V[G]`-generic filter on a poset of `V[G]` of size less than
  `l`, then `V[G][K]` embeds over `V` in an extension of `V` by a poset of size less than `l`.
* `AbsCompl.ext`, `IsAbsCompl.ext`: `l`-absolute complements of `V` are `l`-absolute complements in
  `V[G]`.
* `exists_continues`: every `A ∈ Hom_{<l}` has a continuation `A^{V[G]}`, and it belongs to
  `Hom_{<l}` of `V[G]`. `Continues.mem_HomLt`, `Continues.unique`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l α β A : V}

/-- Two ordinals below a limit of Woodin cardinals are below a Woodin cardinal below the limit. -/
theorem IsLimWoodin.exists_above (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) :
    ∃ δ, δ ∈ l ∧ α ∈ δ ∧ β ∈ δ ∧ IsWoodin δ := by
  have hO := hl.1.1
  obtain ⟨δ, h2, h3, h4⟩ := hl.2 _ (hO.union_mem hα hβ)
  have hδ : IsOrd δ := h4.1.1.1.1
  have hsub : ∀ {γ}, γ ∈ l → γ ⊆ α ∪ β → γ ∈ δ := fun hγ h =>
    (((hO.mem hγ).subset_iff (hO.mem (hO.union_mem hα hβ))).1 h).elim (fun h => hδ.trans h h3)
      fun h => h ▸ h3
  exact ⟨δ, h2, hsub hα fun x hx => mem_union.2 (.inl hx), hsub hβ fun x hx => mem_union.2 (.inr hx),
    h4⟩

variable [Countable V] {ℙ : ForcingNotion V}

open Iteration in
/-- **A two-step iteration of small posets is small.** -/
theorem exists_small_iteration (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ)
    {ℍ : ForcingNotion G.Ext} (hℍ : SizeLt ℍ.P (G.chkEmb l)) (K : Generic ℍ) :
    ∃ ℚ : ForcingNotion V, SizeLt ℚ.P l ∧ ∃ (Q : Generic ℚ) (E : EndEmb K.Ext Q.Ext),
      ∀ x, E (K.chkEmb (G.chkEmb x)) = Q.chkEmb x := by
  obtain ⟨α, hα, hℙα⟩ := hℙ
  obtain ⟨γ', hγ', hℍγ⟩ := hℍ
  obtain ⟨γ, hγ, rfl⟩ := G.chkEmb.mem_map.1 hγ'
  obtain ⟨δ, hδl, hαδ, hγδ, hδ⟩ := hl.exists_above hα hγ
  have hc : SmallCard δ := hδ.1.smallCard
  obtain ⟨ℍ', K', e, hP, hR, he⟩ := exists_small_copy hℍγ K
  -- a name for the conditions
  have hG : IsImg G.chkEmb G G.gen := fun u => by rw [G.mem_gen]; rfl
  obtain ⟨t, ht, h1⟩ := IsImg.exists_selN hG (A := γ) (y := ℍ'.P)
    (by obtain ⟨a, ha⟩ := G.val_surjective ℍ'.P; exact ⟨a, ha ▸ (G.ev_gen a).symm⟩) hP
  have hA : G.val (selN t) = ℍ'.P := by rw [h1, ← G.chkEmb.map_selN, G.ev_gen]
  obtain ⟨R, hR'⟩ := G.val_surjective ℍ'.R
  let N : V := repl γ chk
  have hN : ∀ c s, NE ℙ.P (selN t) c s → c ∈ N := fun c s h => by
    obtain ⟨z, hz, h2⟩ := (mem_repl).1 (NE_nm.1 h).2
    obtain ⟨u, p, hu, -, rfl⟩ := mem_prod.1 (mem_power.1 ht z ((mem_sep).1 hz).1)
    rw [pfst_opair, psnd_opair, opair_inj] at h2
    exact (mem_repl).2 ⟨u, hu, h2.1⟩
  have hU : UP.{u} fun _ (c : Fin 2 → _) => IsPoset (c 0) (c 1) := by prove_up
  obtain ⟨q₀, hq₀, h0⟩ := hU.exists_forced G ![selN t, R]
    (by change IsPoset (G.val (selN t)) (G.val R); rw [hA, hR']; exact ℍ'.isPoset)
  have h0' : ∀ H : Generic ℙ, q₀ ∈ H → IsPoset (H.val (selN t)) (H.val R) := h0
  refine ⟨itF (G.mem_P hq₀) hN h0', ?_, itG G hq₀ hA.symm hR'.symm K', ?_⟩
  · have h2 : SizeLt N δ := SmallCard.repl (by prove_def) ⟨γ, hγδ, .refl _⟩
    obtain ⟨β, hβ, h3⟩ := hc.prod ⟨α, hαδ, hℙα⟩ h2
    have h4 : itP ℙ q₀ N (selN t) ⊆ prod ℙ.P N := fun z hz => by
      obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hz
      obtain ⟨h5, h6, -⟩ := mem_itP.1 hz
      exact opair_mem_prod.2 ⟨h6.1, h5⟩
    exact ⟨β, hl.1.1.trans hβ hδl, LeC.trans (leC_of_subset h4) h3⟩
  · obtain ⟨E, hE⟩ := exists_emb (hq := G.mem_P hq₀) (hN := hN) (h0 := h0') (G := G) (hG := hq₀)
      (hP := hA.symm) (hR := hR'.symm) (H := K') _ rfl
    exact ⟨E.comp (equivEmb e.symm), fun x => by
      rw [EndEmb.comp_apply, equivEmb_apply, ← he, e.symm_apply_apply, hE]⟩

/-! ### Absolute complements in a small extension -/

variable {X Y Z T U : V}

/-- **Absolute complements in a small extension.** `l`-absolute complements of `V` are `l`-absolute
complements in every `<l`-generic extension. -/
theorem AbsCompl.ext (hl : IsLimWoodin l) (h : AbsCompl l X Y Z T U) (hℙ : SizeLt ℙ.P l)
    (G : Generic ℙ) : AbsCompl (G.chkEmb l) (G.chkEmb X) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T)
      (G.chkEmb U) := by
  refine ⟨G.chkEmb.isTr h.left, G.chkEmb.isTr h.right, fun ℍ hℍ K => ?_⟩
  obtain ⟨ℚ, hℚ, Q, E, hE⟩ := exists_small_iteration hl hℙ G hℍ K
  have h1 := h.generic ℚ hℚ Q
  have h2 := h.generic ℙ hℙ G
  refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨projM_subset _ hx, ?_⟩, fun hx => ?_⟩
  · refine projM_disjoint_ext (G.chkEmb.isTr h.left) (G.chkEmb.isTr h.right) (fun y hy => ?_) K x hx
    rw [h2] at hy
    exact (mem_sdiff.1 hy).2
  · obtain ⟨h3, h4⟩ := mem_sdiff.1 hx
    refine (E.mem_projM_iff (K.chkEmb.isTr (G.chkEmb.isTr h.left))).1 ?_
    rw [hE, hE, hE, h1]
    refine mem_sdiff.2 ⟨mem_funcs.2 ?_, fun h5 => h4 ?_⟩
    · rw [← hE, ← E.map_omega]; exact E.isFunc_iff.2 (mem_funcs.1 h3)
    · refine (E.mem_projM_iff (K.chkEmb.isTr (G.chkEmb.isTr h.right))).1 ?_
      rw [hE, hE, hE]; exact h5

theorem IsAbsCompl.ext (hl : IsLimWoodin l) (h : IsAbsCompl l X Y T) (hℙ : SizeLt ℙ.P l)
    (G : Generic ℙ) : IsAbsCompl (G.chkEmb l) (G.chkEmb X) (G.chkEmb Y) (G.chkEmb T) :=
  let ⟨_, _, h⟩ := h; ⟨_, _, h.ext hl hℙ G⟩

/-! ### Continuations -/

/-- A continuation of a set of reals belongs to `Hom_{<l}` of the extension. -/
theorem Continues.mem_HomLt (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {G : Generic ℙ} {A' : G.Ext}
    (h : Continues l G A A') : A' ∈ HomLt (G.chkEmb l) omega := by
  obtain ⟨Y, T, h1, -, rfl⟩ := h
  have h2 := h1.ext hl hℙ G
  rw [G.chkEmb.map_omega] at h2
  rw [homLt_eq_uBk (hl.ext hℙ G)]
  exact mem_UBk.2 ⟨_, _, h2, rfl⟩

/-- Every set in `Hom_{<l}` has a continuation. -/
theorem exists_continues (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (G : Generic ℙ) :
    ∃ A' : G.Ext, Continues l G A A' := by
  rw [homLt_eq_uBk hl] at hA
  obtain ⟨Y, T, h1, h2⟩ := mem_UBk.1 hA
  exact ⟨_, Y, T, h1, h2, rfl⟩

omit [Countable V] in
/-- The continuation of a set of reals is unique. -/
theorem Continues.unique (hℙ : SizeLt ℙ.P l) {G : Generic ℙ} {A' A'' : G.Ext}
    (h : Continues l G A A') (h' : Continues l G A A'') : A' = A'' := by
  obtain ⟨Y, T, ⟨_, _, h1⟩, h2, rfl⟩ := h
  obtain ⟨Y', T', ⟨_, _, h1'⟩, h2', rfl⟩ := h'
  have := lemma3_5 h1 h1' (h2.symm.trans h2') hℙ G
  rwa [G.chkEmb.map_omega] at this

omit [Countable V] in
/-- The reals of `V` in the continuation of `A` are the members of `A`. -/
theorem Continues.chk_mem_iff {G : Generic ℙ} {A' : G.Ext} (h : Continues l G A A') {x : V} :
    G.chkEmb x ∈ A' ↔ x ∈ A := by
  obtain ⟨Y, T, ⟨_, _, h1⟩, rfl, rfl⟩ := h
  have := G.chkEmb.mem_projM_iff (x := x) h1.left
  rwa [G.chkEmb.map_omega] at this

/-- **Continuations in two steps.** If `V[J]` is an extension of `V[G]` by `J'`, then the
continuation of `A` in `V[J]` is the continuation of `A^{V[G]}`. -/
theorem Continues.exists_step (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) {G : Generic ℙ} {A' : G.Ext}
    (h : Continues l G A A') {ℚ : ForcingNotion V} (J : Generic ℚ) {𝕋 : ForcingNotion G.Ext}
    (J' : Generic 𝕋) (e : J'.Ext ≃[L] J.Ext) (he : ∀ x, e (J'.chkEmb (G.chkEmb x)) = J.chkEmb x) :
    ∃ B : J'.Ext, Continues (G.chkEmb l) J' A' B ∧ Continues l J A (e B) := by
  obtain ⟨Y, T, h1, h2, rfl⟩ := h
  have h3 := h1.ext hl hℙ G
  rw [G.chkEmb.map_omega] at h3
  refine ⟨projM (J'.chkEmb (G.chkEmb T)) omega (J'.chkEmb (G.chkEmb Y)), ⟨_, _, h3, rfl, rfl⟩,
    Y, T, h1, h2, ?_⟩
  have h4 : UP.{u} fun _ (c : Fin 3 → _) => c 0 = projM (c 1) omega (c 2) := by prove_up
  have h5 := (UP.iff_equiv h4 e ![projM (J'.chkEmb (G.chkEmb T)) omega (J'.chkEmb (G.chkEmb Y)),
    J'.chkEmb (G.chkEmb T), J'.chkEmb (G.chkEmb Y)]).2 rfl
  change e _ = projM (e (J'.chkEmb (G.chkEmb T))) omega (e (J'.chkEmb (G.chkEmb Y))) at h5
  rwa [he, he] at h5

end DerivedModel
