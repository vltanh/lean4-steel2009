module

public import DerivedModel.Section3.ClosureTrees
public import DerivedModel.Section4.StrongTree

/-!
# Absolute complements and strong embeddings

Let `J : V → W` witness that `κ` is `l`-strong (`StrongAt`).

* `StrongAt.exists_pullK`: the extension `V[K]` by a forcing notion in `V_l` has the reals of the
  extension `W[K]` of the inner model.
* `StrongAt.proj_subset`: the image `J(T)` of a tree `T` projects to a superset of `p[T]`, in every
  outer model.
* `StrongAt.mem_proj_J_iff`: if `T` and `U` are `κ`-absolute complements in the extensions by the
  forcing notions in `V_l`, then `J(T)` and `T` have the same projection there.
* `StrongAt.exists_exTree_compl`: the step of Corollary 4.6 of J. R. Steel, *The derived model
  theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace StrongAt

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l : V} {W : Type u} [L.Structure W] [IsZFC W]
  {i : EndEmb W V} {J : V ↪ₑ[L] W}

/-- An extension of `V` by a forcing notion in `V_l` has the reals of an extension of `W`. -/
theorem exists_pullK (h : StrongAt κ l i J) (hl : IsLim l) (hω : omega ∈ l) {ℙ : ForcingNotion V}
    (K : Generic ℙ) (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l) :
    ∃ (ℙ' : ForcingNotion W) (K' : Generic ℙ') (E : EndEmb K'.Ext K.Ext), ℙ'.P ∈ Vs (J κ) ∧
      ℙ'.R ∈ Vs (J κ) ∧ (∀ a, E (K'.chkEmb a) = K.chkEmb (i a)) ∧
        ∀ x, IsFunc x omega omega → ∃ y, E y = x := by
  obtain ⟨ℙ, rfl⟩ := Generic.exists_mapF i ℙ (h.sub _ hP) (h.sub _ hR)
  obtain ⟨E, -, hE⟩ := K.exists_pullExt i
  refine ⟨ℙ, K.pull i, E, h.mem_VsJ hP, h.mem_VsJ hR, hE, fun x hx => ?_⟩
  exact K.exists_eq_pullExt i hE hl h.sub hP
    (prod_mem_Vs hl (ord_mem_Vs hl hω) (ord_mem_Vs hl hω))
    (by rw [K.chkEmb.map_prod, K.chkEmb.map_omega]; exact hx.1)

/-- The image of a branch is a branch of the image of the tree. -/
theorem proj_subset (h : StrongAt κ l i J) {T Y : V} (hT : IsTreeOn T Y) {U : Type u}
    [L.Structure U] [IsZF U] (e : EndEmb V U) {x : U} (hx : x ∈ proj (e T) (e Y)) :
    x ∈ proj (e (i (J T))) (e (i (J Y))) := by
  obtain ⟨hx, b, hb, h1⟩ := mem_proj.1 hx
  obtain ⟨j, hj⟩ := h.amen Y
  let b' : U := lam omega fun n => app (e j) (app b n)
  have hb' : ∀ n, n ∈ (omega : U) → app b' n = app (e j) (app b n) := fun n hn => app_lam hn
  have hbf : IsFunc b' omega (e (i (J Y))) := (isFn_lam _).isFunc fun n hn => by
    rw [hb' n hn]
    obtain ⟨y, hy, h2⟩ := e.mem_map.1 (hb.app_mem hn)
    rw [h2, ← e.map_app, hj y hy, e.mem_iff, i.mem_iff, emb_mem_iff]
    exact hy
  refine mem_proj.2 ⟨hx, b', hbf, fun n hn => ?_⟩
  obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
  obtain ⟨z, hz, h2⟩ := e.mem_map.1 (h1 _ hn)
  obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := hT.1 z hz
  rw [e.map_opair, opair_inj] at h2
  obtain ⟨h2, h3⟩ := h2
  have h4 : m = n := by
    have h5 := (hx.rst (mem_omega_subset hn)).dom_eq
    rw [h2, ← e.map_dom, hs.dom_eq] at h5
    exact e.eq_iff.1 h5
  subst h4
  have hfix : ∀ {k}, k ∈ (omega : V) → i (J k) = k := fun hk => h.app_eq_self (h.omega_mem_Vs hk)
  have h5 : i (J s) = s := h.app_eq_self (finSeq_mem_Vs h.isInacc hn'
    ⟨fun z hz => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hs.1 z hz)
      exact opair_mem_prod.2 ⟨ha, h.isInacc.isLim.1.trans hb h.isInacc.2.1⟩, hs.2⟩)
  have h6 : IsFunc (i (J t)) m (i (J Y)) := by
    have h7 : IsFunc (J t) (J m) (J Y) :=
      (UP.map_iff (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) J ![t, m, Y]).2 ht
    have h8 := i.isFunc_iff.2 h7
    rwa [show i (J m) = m from hfix hn'] at h8
  have h7 : rst b' (e m) = e (i (J t)) := by
    refine (hbf.rst (mem_omega_subset hn)).ext (e.isFunc_iff.2 h6) fun k hk => ?_
    obtain ⟨k, hk', rfl⟩ := e.mem_map.1 hk
    have hk2 := mem_omega_subset hn' k hk'
    have hk3 := e.mem_omega_iff.2 hk2
    rw [hbf.app_rst (mem_omega_subset hn) hk, hb' _ hk3, ← hb.app_rst (mem_omega_subset hn) hk, h3,
      ← e.map_app, ← e.map_app, hj _ (ht.app_mem hk'), emb_app, i.map_app, hfix hk2, e.map_app]
  rw [h7, h2, ← e.map_opair, e.mem_iff]
  rw [← h5, ← i.map_opair, ← emb_opair, i.mem_iff, emb_mem_iff]
  exact hz

/-- The images of absolute complements are absolute complements in the extensions by the forcing
notions in `V_l`. -/
theorem mem_proj_J [Countable V] (h : StrongAt κ l i J) (hl : IsLim l) (hω : omega ∈ l)
    {ℙ : ForcingNotion V} (K : Generic ℙ) (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l) {Y Z T U : V}
    (hA : AbsCompl κ omega Y Z T U) {x : K.Ext} (hx : IsFunc x omega omega) :
    x ∈ proj (K.chkEmb (i (J T))) (K.chkEmb (i (J Y))) ↔
      x ∉ proj (K.chkEmb (i (J U))) (K.chkEmb (i (J Z))) := by
  have : Countable W := Function.Injective.countable (f := i) fun a b h => i.eq_iff.1 h
  obtain ⟨ℙ', K', E, hP', hR', hE, hE'⟩ := h.exists_pullK hl hω K hP hR
  obtain ⟨y, rfl⟩ := hE' x hx
  obtain ⟨χ, hχ⟩ := exists_formula_absCompl.{u}
  have hA' : AbsCompl (J κ) omega (J Y) (J Z) (J T) (J U) := by
    have h1 := (J.map_boundedFormula χ Empty.elim ![κ, omega, Y, Z, T, U]).2 ((hχ V _).1 hA)
    have h2 := (hχ W ![J κ, omega, J Y, J Z, J T, J U]).2 (by
      convert h1 using 1
      funext i; fin_cases i <;> first | rfl | exact (emb_omega J).symm)
    exact h2
  have hκ : IsInacc (J κ) :=
    (UP.map_iff (P := fun _ c => IsInacc (c 0)) (by prove_up) J ![κ]).2 h.isInacc
  have h1 := hA'.generic ℙ' (hκ.sizeLt_of_mem hP') K'
  rw [K'.chkEmb.map_omega, projM_omega, projM_omega] at h1
  have hT : IsTreeOn (J T) (J Y) := hA'.left
  have hU : IsTreeOn (J U) (J Z) := hA'.right
  rw [← hE, ← hE, ← hE, ← hE, E.mem_proj_iff (K'.chkEmb.isTreeOn hT),
    E.mem_proj_iff (K'.chkEmb.isTreeOn hU), h1, mem_sdiff, mem_funcs]
  exact and_iff_right (E.isReal_iff.1 hx)

/-- The tree `T` and its image `J(T)` have the same projection in the extensions in which `T` and
`U` are complements. -/
theorem mem_proj_J_iff [Countable V] (h : StrongAt κ l i J) (hl : IsLim l) (hω : omega ∈ l)
    {ℙ : ForcingNotion V} (K : Generic ℙ) (hP : ℙ.P ∈ Vs l) (hR : ℙ.R ∈ Vs l) {Y Z T U : V}
    (hA : AbsCompl κ omega Y Z T U) (hA' : projM (K.chkEmb T) omega (K.chkEmb Y) =
      funcs omega omega \ projM (K.chkEmb U) omega (K.chkEmb Z)) {x : K.Ext} :
    x ∈ proj (K.chkEmb (i (J T))) (K.chkEmb (i (J Y))) ↔ x ∈ proj (K.chkEmb T) (K.chkEmb Y) := by
  refine ⟨fun h1 => ?_, h.proj_subset hA.left K.chkEmb⟩
  have hx := (mem_proj.1 h1).1
  rw [← projM_omega, hA', mem_sdiff, mem_funcs, projM_omega]
  exact ⟨hx, fun h2 => (h.mem_proj_J hl hω K hP hR hA hx).1 h1 (h.proj_subset hA.right K.chkEmb h2)⟩

theorem emb_exTree (J : V ↪ₑ[L] W) (T Y : V) : J (exTree T Y) = exTree (J T) (J Y) :=
  UT.map_eq (f := fun _ c => exTree (c 0) (c 1)) (by unfold exTree imgTree; prove_up) J ![T, Y]

/-- **The step of Corollary 4.6** (`cor:4.6`). Let `T` and `U` be `η`-absolute complements in `V`,
for an `η ⊇ κ` that is greater than the sizes of the elements of `V_l`. Then the tree for `∃^ℝ p[T]`
has an `l`-absolute complement in `V[G]`. -/
theorem exists_exTree_compl [Countable V] (h : StrongAt κ l i J) (hl : IsLim l) (hκ : κ ∈ l) {η : V}
    (hκη : κ ⊆ η) (hsz : ∀ X, X ∈ Vs l → SizeLt X η) {ℚ : ForcingNotion V} (hQ : ℚ.P ∈ Vs l)
    (G : Generic ℚ) (hc : G.chkEmb (power (power κ)) ≼ᶜ omega) {Y Z T U : V}
    (hA : AbsCompl η omega Y Z T U) :
    ∃ θ R : G.Ext, AbsCompl (G.chkEmb l) omega (G.chkEmb (prod omega Y)) θ
      (G.chkEmb (exTree T Y)) R := by
  have hω : omega ∈ l := hl.1.trans h.isInacc.2.1 hκ
  have hT : IsTreeOn T Y := hA.left
  have hJT : IsTreeOn (J T) (J Y) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T, Y]).2 hT
  obtain ⟨R, θ, hR, h1⟩ := h.exists_compl hl hω hQ G hc (isTreeOn_exTree T Y)
  have hprod : J (prod omega Y) = prod omega (J Y) :=
    UT.map_eq (f := fun _ c => prod omega (c 0)) (by prove_up) J ![Y]
  refine ⟨θ, R, G.chkEmb.isTreeOn (isTreeOn_exTree T Y), hR, fun 𝕊 h𝕊 H => SetModel.ext fun x => ?_⟩
  rw [H.chkEmb.map_omega, projM_omega, projM_omega, mem_sdiff, mem_funcs]
  by_cases hx : IsFunc x omega omega
  swap
  · exact iff_of_false (fun h => hx (mem_proj.1 h).1) fun h => hx h.1
  rw [and_iff_right hx, h1 𝕊 h𝕊 H x hx, not_not, emb_exTree, hprod]
  have h2 := ((H.chkEmb.comp G.chkEmb).comp i).mem_proj_exTree hJT (y := x)
  refine ((H.chkEmb.comp G.chkEmb).mem_proj_exTree hT).trans (Iff.trans ?_ h2.symm)
  refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  -- the tree `T` and its image have the same projection
  obtain ⟨ℙ, hP, hR, h2⟩ := G.exists_iteration_small hl hQ h𝕊
  obtain ⟨K, E, hE1, -⟩ := h2 H
  have h3 := hA.generic ℙ (hsz _ hP) K
  rw [K.chkEmb.map_omega] at h3
  have h4 := h.mem_proj_J_iff hl hω K hP hR (hA.mono hκη) h3 (x := E (jn x z))
  rw [← hE1, ← hE1, ← hE1, ← hE1,
    E.mem_proj_iff (H.chkEmb.isTreeOn (G.chkEmb.isTreeOn (i.isTreeOn (isTreeOn_emb J hT)))),
    E.mem_proj_iff (H.chkEmb.isTreeOn (G.chkEmb.isTreeOn hT))] at h4
  exact h4.symm

end StrongAt

end DerivedModel
