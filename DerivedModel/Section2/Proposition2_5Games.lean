module

public import DerivedModel.Section2.Closure

/-!
# Determinacy of the games on homogeneous trees

The theorem of Martin that is cited as Theorem 2.7 in J. R. Steel, *The derived model theorem*, for
the trees of the project (`IsHomogFor`). The proof is that of `IsHomSys.isDet` in the library, for
measures that are closed under fewer than `κ` intersections, where `|Y| < κ` is a condition on the
cardinality of `Y` and not on its rank.

* `IsHomogFor.exists_thread`: a play in `p[T]` that follows the strategy given by the measures lifts
  to a play of the auxiliary game.
* `IsHomogFor.isDet`: the games on `p[T]` are determined, for `|Y| < κ`, for every set `E` of moves
  of the first player.

## References

* D. A. Martin, *Measurable cardinals and analytic games*, Fund. Math. 66 (1970).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] {κ Y Z T μ E g σ x : V}

/-- A play `x ∈ p[T]` that follows the strategy given by the measures at the moves outside `E` has a
branch `t` with `(x, t) ∈ [T]`, such that the moves `x_k` for `k ∉ E` are those that `g` makes in
the auxiliary game at the position `(x ↾ k, t ↾ k)`. -/
theorem IsHomogFor.exists_thread [IsZF V] (h : IsHomogFor κ Y Z T μ)
    (hσ : ∀ s, s ∈ FinSeq Y → sep (FinSeq Z) (fun u => app g (opair s u) = app σ s) ∈ app μ s)
    (hx : IsFunc x omega Y) (hfol : Follows σ (omega \ E) x) (hxT : x ∈ projM T Y Z) :
    ∃ t, IsFunc t omega Z ∧ ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ T ∧
      (k ∉ E → app g (opair (rst x k) (rst t k)) = app x k) := by
  have hH := h.sys
  obtain ⟨t, ht, h1⟩ := (hH.mem_homS_iff hx).1 (h.proj_eq ▸ hxT) (lam omega fun k =>
      sep (FinSeq Z) fun u => opair (rst x k) u ∈ T ∧
        ∀ i, i ∈ k → i ∉ E → app g (opair (rst x i) (rst u i)) = app x i) fun k hk => by
    rw [app_lam hk]
    have hs := hx.rst_mem_FinSeq hk
    have hν := hH.app_mem hs
    refine ae_and hν.ult (h.large _ hs) (hν.ae_ball (leC_of_subset (mem_omega_subset hk))
      (P := fun i u => i ∉ E → app g (opair (rst x i) (rst u i)) = app x i) fun i hi => ?_)
    have hi' := mem_omega_subset hk i hi
    have hik : i ⊆ k := (isOrd_of_mem_omega hk).1 i hi
    by_cases hE : i ∈ E
    · exact ae_of_forall hν.ult fun u _ h2 => absurd hE h2
    · have hs' := hx.rst_mem_FinSeq hi'
      have h2 := hσ _ hs'
      rw [← hfol i hi' (mem_sdiff.2 ⟨hi', hE⟩)] at h2
      have h3 := hH.proj_rst hs hi'
      rw [rst_rst hik] at h3
      have h4 := hH.dim _ hs'
      rw [dom_rst_branch hx hi'] at h4
      exact ae_mono hν.ult ((h3.ae_iff hν.ult (hH.app_mem hs').ult h4).1 h2) fun u _ h5 _ => h5
  have h2 : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ T ∧
      ∀ i, i ∈ k → i ∉ E → app g (opair (rst x i) (rst (rst t k) i)) = app x i := fun k hk => by
    have h3 := h1 k hk
    rw [app_lam hk] at h3
    exact ((mem_sep).1 h3).2
  refine ⟨t, ht, fun k hk => ⟨(h2 k hk).1, fun hE => ?_⟩⟩
  have h3 := (h2 _ (succ_mem_omega hk)).2 k (mem_succ.2 (.inr rfl)) hE
  rwa [rst_rst (subset_succ_self k)] at h3

/-- **The games on the projections of homogeneous trees are determined** (Martin), if `Y` is
nonempty and the measures are `κ`-additive for some `κ` with `|Y| < κ`. In the auxiliary game the
player on `E` plays also the elements of a branch through `T`. This game is closed for this player.
If the player has no winning strategy in it, the opponent has one, `g`, that decreases a rank of the
positions. The measures integrate it to a strategy `σ` for the opponent in the game on `Y`: `σ(s)`
is the value `g(s, u)` for `μ_s`-almost all `u`. A play in `p[T]` that follows `σ` has a branch
through `T` on which the ranks decrease. -/
theorem IsHomogFor.isDet [IsZFC V] (h : IsHomogFor κ Y Z T μ) (hY : SizeLt Y κ) (hY0 : Y ≠ ∅)
    (E : V) : IsDet Y E (projM T Y Z) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∈ Y := by
    by_contra hc
    exact hY0 (eq_empty_iff.2 fun y hy => hc ⟨y, hy⟩)
  have htree : ∀ s u, opair s u ∈ T → ∃ k, k ∈ (omega : V) ∧ IsFunc s k Y ∧ IsFunc u k Z :=
    fun s u hsu => by
      obtain ⟨h1, h2, h3⟩ := h.tree.of_mem hsu
      exact ⟨dom s, dom_mem_omega h1, isFunc_of_mem_FinSeq h1, h3 ▸ isFunc_of_mem_FinSeq h2⟩
  obtain ⟨W, r, -, hW, hW'⟩ :=
      exists_inductive_set T (Φ := fun p X => LoseStep E Y Z T p X)
        (by prove_def) fun p X X' hX hp =>
    ⟨fun hE a b ha hb hT => hX _ (hp.1 hE a b ha hb hT),
      fun hE => (hp.2 hE).imp fun a ha => ⟨ha.1, fun b hb hT => hX _ (ha.2 b hb hT)⟩⟩
  by_cases h0 : opair ∅ ∅ ∈ T ∧ opair (∅ : V) ∅ ∉ W
  · exact .inl (exists_wins_of_notMem hy₀ htree hW' h0.1 h0.2)
  refine .inr ?_
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun p a =>
      a ∈ Y ∧ (p ∈ W → dom (pfst p) ∉ E →
        ∀ b, b ∈ Z → nxt p a b ∈ T → nxt p a b ∈ W ∧ app r (nxt p a b) ∈ app r p)) T fun p _ => by
    by_cases hp : p ∈ W ∧ dom (pfst p) ∉ E
    · obtain ⟨a, ha, h1⟩ := (hW p hp.1).2.2 hp.2
      exact ⟨a, ha, fun _ _ b hb hT => (mem_sep).1 (h1 b hb hT)⟩
    · exact ⟨y₀, hy₀, fun h1 h2 => (hp ⟨h1, h2⟩).elim⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_fn (R := fun s a => a ∈ Y ∧
      sep (FinSeq Z) (fun u => app g (opair s u) = a) ∈ app μ s) (FinSeq Y) fun s hs =>
    (h.sys.isMeasOn hs).ae_bex' hY (P := fun a u => app g (opair s u) = a)
      (ae_of_mem (h.sys.isMeasOn hs).ult (h.large s hs) fun u hu =>
        ⟨_, (hg _ (mem_sect.1 hu).2).1, rfl⟩)
  refine ⟨σ, hσ.isFunc fun s hs => (hσ' s hs).1, fun x hx hfol =>
    mem_sdiff.2 ⟨mem_funcs.2 hx, fun hxT => ?_⟩⟩
  obtain ⟨t, ht, h3⟩ := h.exists_thread (fun s hs => (hσ' s hs).2) hx hfol hxT
  have hd : ∀ {k}, k ∈ (omega : V) → dom (rst x k) = k := fun hk => dom_rst_branch hx hk
  have hstep : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ W →
      opair (rst x (succ k)) (rst t (succ k)) ∈ W ∧
        app r (opair (rst x (succ k)) (rst t (succ k))) ∈ app r (opair (rst x k) (rst t k)) :=
      fun k hk hkW => by
    have h4 := (h3 _ (succ_mem_omega hk)).1
    rw [← nxt_rst hx ht hk] at h4 ⊢
    by_cases hE : k ∈ E
    · exact (mem_sep).1 ((hW _ hkW).2.1 (by rwa [pfst_opair, hd hk]) _ _ (hx.app_mem hk)
        (ht.app_mem hk) h4)
    · have h5 := (hg _ (h3 k hk).1).2 hkW (by rwa [pfst_opair, hd hk]) _ (ht.app_mem hk)
      rw [(h3 k hk).2 hE] at h5
      exact h5 h4
  have hWk : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ W := fun k hk => by
    refine omega_induction (P := fun k => opair (rst x k) (rst t k) ∈ W) (by prove_def)
      ?_ (fun k hk ih => (hstep k hk ih).1) hk
    have h4 := (h3 ∅ empty_mem_omega).1
    rw [rst_empty, rst_empty] at h4 ⊢
    by_contra hc
    exact h0 ⟨h4, hc⟩
  exact not_descending_from (F := fun k => app r (opair (rst x k) (rst t k))) (by prove_def)
    empty_mem_omega fun k hk _ => (hstep k hk (hWk k hk)).2

end DerivedModel
