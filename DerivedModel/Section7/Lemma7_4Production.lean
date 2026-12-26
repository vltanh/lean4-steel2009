module

public import DerivedModel.Section5.TreeProduction
public import DerivedModel.Section6.Correctness

/-!
# Sets in `Hom_{<λ}` from the tree production lemma

The last step in both cases of the proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*: a set of reals that
is defined by a formula with the correctness properties of the tree production lemma belongs to `Hom_{<λ}`.

* `isCollapse_j_real`: the generic embedding of the stationary tower is the identity on the reals.
* `mem_HomLt_of_correct`: if the formula has the properties (1) and (2) of Theorem 5.2 for unboundedly many Woodin
  cardinals below `l`, then it defines a set in `Hom_{<l}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l δ : V}

/-- The generic embedding of the stationary tower is the identity on the reals of `V`. -/
theorem isCollapse_j_real {hlim : IsLim δ} {J : Generic (towerQ δ hlim)} {π : (J.uf (.countable hlim)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hlim) π) {x : V} (hx : x ∈ Rl V) :
    hπ.emb ((J.uf (.countable hlim)).j x) = J.chkEmb x := by
  have h1 : hπ.emb ((J.uf (.countable hlim)).j x) ∈ Rl J.Ext :=
    hπ.emb.mem_Rl_iff.2 ((up_j_iff (P := fun _ c => c 0 ∈ Rl _) (by prove_up) (J.uf _) ![x]).2 hx)
  refine (mem_Rl.1 h1).isFn.ext (mem_Rl.1 (J.chkEmb.mem_Rl_iff.2 hx)).isFn fun n hn => ?_
  obtain ⟨n, hn', rfl⟩ := J.chkEmb.mem_map.1 (J.chkEmb.map_omega ▸ hn)
  have h2 : app ((J.uf (.countable hlim)).j x) ((J.uf (.countable hlim)).j n) = (J.uf (.countable hlim)).j (app x n) :=
    (up_j_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) (J.uf _) ![x, n, app x n]).2 rfl
  have h3 : ∀ {k}, k ∈ (omega : V) → hπ.emb ((J.uf (.countable hlim)).j k) = J.chkEmb k := fun hk => hπ.j_omega hk
  rw [← h3 hn', ← hπ.emb.map_app, h2, h3 ((mem_Rl.1 hx).app_mem hn'), h3 hn', J.chkEmb.map_app]

variable [Countable V]

/-- **Sets in `Hom_{<l}` from the tree production lemma.** Suppose that `φ(v₀, v₁)` and `a` satisfy, for unboundedly many
Woodin cardinals `δ < l`, the hypotheses of Theorem 5.2: generic absoluteness for extensions by posets of size less than
`l`, and correctness for the generic embeddings of the tower `ℚ_{<δ}`. Then `{x ∈ ℝ : φ(x, a)}` belongs to
`Hom_{<l}`. -/
theorem mem_HomLt_of_correct (hl : IsLimWoodin l) (φ : L.BoundedFormula Empty 2) (a : V)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P l → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      SizeLt ℚ.P (G.chkEmb l) → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (φ.Realize Empty.elim ![x, G.chkEmb a] ↔ φ.Realize Empty.elim ![H.chkEmb x, H.chkEmb (G.chkEmb a)]))
    (h2 : ∀ κ, κ ∈ l → ∃ δ, δ ∈ l ∧ κ ∈ δ ∧ IsWoodin δ ∧ ∀ (hlim : IsLim δ) (J : Generic (towerQ δ hlim))
      (π : (J.uf (.countable hlim)).Ult → J.Ext) (hπ : J.IsCollapse (.countable hlim) π) (d), hπ.emb d ∈ Rl J.Ext →
        (φ.Realize Empty.elim ![hπ.emb d, J.chkEmb a] ↔
          φ.Realize Empty.elim ![d, (J.uf (.countable hlim)).j a])) :
    sep (Rl V) (fun x => φ.Realize Empty.elim ![x, a]) ∈ HomLt l omega := by
  rw [homLt_eq_uBk hl, mem_UBk]
  refine isUBk_of_forall hl.1 fun κ hκ => ?_
  obtain ⟨δ, hδl, hκδ, hδ, h3⟩ := h2 κ hκ
  have hlim : IsLim δ := hδ.1.isLim
  obtain ⟨Y, Z, T, U, h⟩ := theorem5_2 hδ hlim φ
    (fun ℙ ⟨β, hβ, h4⟩ G ℚ hℚ H x hx => h1 ℙ ⟨β, hl.1.1.trans hβ hδl, h4⟩ G ℚ ⟨_, G.chkEmb.mem_iff.2 hδl, hℚ⟩ H x hx)
    (fun J π hπ d hd => h3 hlim J π hπ d hd)
  obtain ⟨Y, T, ⟨Z, U, h5⟩, h6⟩ : IsUBk δ omega (sep (Rl V) fun x => φ.Realize Empty.elim ![x, a]) :=
    h.isUBk hδ.1.2.1
  exact ⟨Y, T, ⟨Z, U, h5.mono (hlim.1.1 _ hκδ)⟩, h6⟩

end DerivedModel
