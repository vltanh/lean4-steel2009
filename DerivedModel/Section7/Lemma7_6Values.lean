module

public import DerivedModel.Section7.Lemma7_6System

/-!
# Representatives of the reals of a generic ultrapower

Let `J` be a directed family of sets of `V` that decides the subsets of its members, such as a generic filter
on a stationary tower. The class of a function `f` in the ultrapower `Ult(V, J)` is given by the values
`f(x ∩ ⋃dom f) = kk x f`.

* `TowerUF.cls_mem_j`: the class of `f` is in `j(N)` if `f` has values in `N` on some member of `J`.
  `TowerUF.exists_cls_eq`: then the class has a representative all of whose values are in `N`.
* `TowerUF.app_cls_iff`: `[f](n) = m` in the ultrapower if `f(x)(n) = m` for all elements `x` of some
  member of `J`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] (J : TowerUF V)

theorem TowerUF.cls_mem_j {f : J.Fnc} {N : V} :
    J.cls f ∈ J.j N ↔ ∃ c, c ∈ J.J ∧ Pr c (dom f.val) ∧ ∀ x, x ∈ c → kk x f.val ∈ N := by
  refine TowerUF.cls_mem.trans ⟨?_, ?_⟩
  · rintro ⟨c, hc, h1, h2, h3⟩
    exact ⟨c, hc, h1, fun x hx => by have := h3 x hx; rwa [J.cst_ev N h2 hx] at this⟩
  · rintro ⟨c, hc, h1, h2⟩
    obtain ⟨d, hd, h3, h4⟩ := J.dir c _ hc (J.cst N).dm_mem
    refine ⟨d, hd, h3.trans h1, h4, fun x hx => ?_⟩
    rw [J.cst_ev N h4 hx]
    have h5 := h2 _ (h3.2 x hx)
    rwa [show kk (x ∩ sUnion c) f.val = f.ev x from f.ev_inter h1] at h5

/-- An element of `j(N)` is represented by a function with values in `N`. -/
theorem TowerUF.exists_cls_eq {a : J.Ult} {N : V} (h : a ∈ J.j N) :
    ∃ f : J.Fnc, J.cls f = a ∧ ∀ x, x ∈ dom f.val → app f.val x ∈ N := by
  obtain ⟨f, rfl⟩ := J.cls_surjective a
  obtain ⟨c, hc, h1, h2⟩ := (TowerUF.cls_mem_j J).1 h
  have hF : DT fun d : Fin 1 → V => kk (d 0) f.val := by prove_def
  have hd := J.fnOf_dm hc (F := fun x => kk x f.val) hF
  refine ⟨J.fnOf c hc (fun x => kk x f.val) hF, TowerUF.cls_eq.2 ⟨c, hc, by rw [hd]; exact .refl c, h1,
    fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [J.fnOf_ev hc hF (.refl c) hx]; exact f.ev_inter h1
  · have hx' : x ∈ c := by rwa [← hd]
    rw [show app (J.fnOf c hc (fun x => kk x f.val) hF).val x = kk x f.val from app_lam hx' hF]
    exact h2 x hx'

theorem TowerUF.j_Rl' : J.j (Rl V) = Rl J.Ult :=
  (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) J ![Rl V]).2 rfl

/-- The values of a real of the ultrapower. -/
theorem TowerUF.app_cls_iff {f : J.Fnc} {n k : V} :
    app (J.cls f) (J.j n) = J.j k ↔ ∃ c, c ∈ J.J ∧ KVal c f.val n k := by
  have h1 := up_cls_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) J ![f, J.cst n, J.cst k]
  refine h1.trans ⟨?_, ?_⟩
  · rintro ⟨c, hc, h2, h3⟩
    refine ⟨c, hc, h2 0, fun x hx => ?_⟩
    have h4 : app (f.ev x) ((J.cst n).ev x) = (J.cst k).ev x := h3 x hx
    rwa [J.cst_ev n (h2 1) hx, J.cst_ev k (h2 2) hx] at h4
  · rintro ⟨c, hc, h2, h3⟩
    obtain ⟨d, hd, h4, h5⟩ := TowerUF.exists_common ![f, J.cst n, J.cst k] c hc
    refine ⟨d, hd, h5, fun x hx => ?_⟩
    change app (f.ev x) ((J.cst n).ev x) = (J.cst k).ev x
    rw [J.cst_ev n (h5 1) hx, J.cst_ev k (h5 2) hx]
    have h6 := h3 _ (h4.2 x hx)
    rwa [show kk (x ∩ sUnion c) f.val = f.ev x from f.ev_inter h2] at h6

/-- A representative of an element of `j(N)` with values in `N`, as an element of `fnS P N`. -/
theorem mem_fnS_of_values {P N f : V} (h1 : dom f ∈ P) (h2 : IsFn f (dom f))
    (h3 : ∀ x, x ∈ dom f → app f x ∈ N) : f ∈ fnS P N := mem_fnS.2 ⟨h1, h2, h3⟩

end DerivedModel
