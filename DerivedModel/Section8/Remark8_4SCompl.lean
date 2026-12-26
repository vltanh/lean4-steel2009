module

public import DerivedModel.Section3.ClosureWoodin
public import DerivedModel.Section7.Lemma7_6Matching
public import DerivedModel.Section7.SymmetricExtensions

/-!
# Trees that complement each other on the reals of a larger model

Let `N` and `W` be submodels of `U` such that the levels of `N` below the limit ordinal `l` are
countable sets of `W` (`CtblLevels`). Then each forcing notion of `N` in `V_l` has generic filters
in `W`, and the reals of the extensions belong to `W`.

* `CtblLevels.absCompl`: trees of `N` with disjoint projections in `N` that cover the reals of `W`
  are `l`-absolute complements in `N`.
* `CtblLevels.ext`: the levels of an extension `N[k]` by a filter `k` in `W` are countable sets of
  `W` as well, if the forcing notion is in `V_l`.
* `CtblLevels.absCompl_ext`: if two trees of such an extension give a set of reals of `W` and its
  complement in the reals of `W`, then they are `l`-absolute complements in the extension.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, the end of the proof of Lemma 25.

There the trees `T`, `U` have the projections `B ∩ ℝ` and `ℝ \ B` in a small extension that belongs to
`V`, and the conclusion is that `B` is in `Hom*`. The lemmas here are the argument for this step.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZFC N] [IsZF W]
  [IsZF U] {e : EndEmb N U} {i : EndEmb W U} {l : N}

/-- **Trees that cover the reals of the larger model.** If the trees `T` and `T'` of `N` have
disjoint projections in `N`, and every real of `W` is in the projection of one of them, then they
are `l`-absolute complements in `N`: a real of an extension in neither projection would be forced,
and there is a generic filter in `W`. -/
theorem _root_.SetModel.CtblLevels.absCompl [Countable N] (h : CtblLevels e i l) {Y Y' T T' : N}
    (hT : IsTr omega Y T) (hT' : IsTr omega Y' T') (hd : ∀ x, x ∈ proj T Y → x ∉ proj T' Y')
    (hc : ∀ z, z ∈ Rl W → i z ∈ proj (e T) (e Y) ∨ i z ∈ proj (e T') (e Y')) :
    AbsCompl l omega Y Y' T T' := by
  refine ⟨hT, hT', fun ℙ ⟨γ, hγ, hℙ⟩ J => SetModel.ext fun x => ?_⟩
  have hd' := projM_disjoint_ext (X := omega) hT hT' hd J x
  rw [mem_sdiff]
  refine ⟨fun hx => ⟨mem_funcs.2 (mem_projM.1 hx).1, hd' hx⟩, fun ⟨hx, hx'⟩ => ?_⟩
  by_contra hcon
  -- a copy of the forcing notion in `V_l`
  obtain ⟨ℚ, G, F, h1, -, h2⟩ := exists_small_copy hℙ J
  have hQ : ℚ.P ∈ Vs l := isTrans_mem_Vs h.isLim h1 (ord_mem_Vs h.isLim hγ)
  obtain ⟨y, rfl⟩ : ∃ y, equivEmb F y = x := F.surjective x
  have h2' : ∀ a, equivEmb F (G.chkEmb a) = J.chkEmb a := h2
  rw [J.chkEmb.map_omega] at hx hx' hcon
  change _ ∉ proj _ _ at hx' hcon
  rw [← h2', ← h2', (equivEmb F).mem_proj_iff (G.chkEmb.isTreeOn hT')] at hx'
  rw [← h2', ← h2', (equivEmb F).mem_proj_iff (G.chkEmb.isTreeOn hT)] at hcon
  replace hx := (equivEmb F).isReal_iff.1 (mem_funcs.1 hx)
  -- the statement is forced, and there is a generic filter in `W`
  obtain ⟨a, rfl⟩ := G.val_surjective y
  have hU : UP.{u} fun _ (c : Fin 5 → _) => IsFunc (c 0) omega omega ∧
      ¬ (c 0 ∈ proj (c 1) (c 2) ∨ c 0 ∈ proj (c 3) (c 4)) := by prove_up
  obtain ⟨q, hq, h3⟩ := hU.exists_forced G ![a, chk T, chk Y, chk T', chk Y']
    ⟨hx, fun h => h.elim hcon hx'⟩
  obtain ⟨k, s, hk, hs⟩ := h.exists_generic hQ (G.mem_P hq)
  obtain ⟨h4, h5⟩ : IsFunc (k.val a) omega omega ∧
      ¬ (k.val a ∈ proj (k.chkEmb T) (k.chkEmb Y) ∨ k.val a ∈ proj (k.chkEmb T') (k.chkEmb Y')) :=
    h3 k hk
  obtain ⟨z, hz, h6⟩ :=
    h.exists_real_of_inExt hQ hs (hs.emb.mem_Rl_iff.2 (mem_Rl.2 h4)) (hs.inExt_iff.2 ⟨_, rfl⟩)
  refine h5 ((hc z hz).imp ?_ ?_) <;> rw [← h6, ← hs.emb_chk, ← hs.emb_chk]
  · exact (hs.emb.mem_proj_iff (k.chkEmb.isTreeOn hT)).1
  · exact (hs.emb.mem_proj_iff (k.chkEmb.isTreeOn hT')).1

/-- **Small extensions.** If the filter `k` belongs to `W` and is generic over `N` for a forcing
notion in `V_l`, then the levels of `N[k]` below `l` are countable sets of `W`. They consist of the
values of the names in a set of `V_l`. -/
theorem _root_.SetModel.CtblLevels.ext (h : CtblLevels e i l) (hl : IsBeth l) {ℚ : ForcingNotion N}
    (hQ : ℚ.P ∈ Vs l) {k : Generic ℚ} {s : W} (hk : IsImg e k (i s)) :
    CtblLevels hk.emb i (k.chkEmb l) := by
  refine ⟨k.chkEmb.isLim_iff.2 h.isLim, ?_, fun ξ' hξ' => ?_⟩
  · rw [← k.chkEmb.map_omega]; exact k.chkEmb.mem_iff.2 h.omega_mem
  obtain ⟨ξ, hξ, rfl⟩ := k.chkEmb.mem_map.1 hξ'
  have hξO := h.isLim.1.mem hξ
  obtain ⟨D, hD, hDe⟩ := h.exists_eq (IsBeth.nmL_mem hl hQ hξ)
  obtain ⟨η, -, hη⟩ := h.exists_eq (ord_mem_Vs h.isLim hξ)
  refine ⟨sep (repl D (ev s)) fun z => rk z ∈ η,
    (leC_of_subset fun z hz => ((mem_sep).1 hz).1).trans
      ((repl_leC_of_leC_ord isOrd_omega hD).trans hD), SetModel.ext fun u => ?_⟩
  rw [i.mem_map, hk.emb.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz, hrk⟩ := (mem_sep).1 hz
    obtain ⟨a', ha', rfl⟩ := (mem_repl).1 hz
    obtain ⟨a, ha, h2⟩ := e.mem_map.1 (hDe ▸ i.mem_iff.2 ha')
    have h3 : i (ev s a') = hk.emb (k.val a) := by rw [i.map_ev, h2, hk.emb_val]
    refine ⟨_, (mem_Vs (k.chkEmb.isOrd_iff.2 hξO)).2 (hk.emb.mem_iff.1 ?_), h3⟩
    rw [hk.emb.map_rk, ← h3, ← i.map_rk, hk.emb_chk, ← hη]
    exact i.mem_iff.2 hrk
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := k.exists_mem_nmL hξO hw
    obtain ⟨a', ha', h2⟩ := i.mem_map.1 (hDe ▸ e.mem_iff.2 ha)
    have h3 : i (ev s a') = hk.emb (k.val a) := by rw [i.map_ev, ← h2, hk.emb_val]
    refine ⟨_, (mem_sep).2 ⟨(mem_repl).2 ⟨a', ha', rfl⟩, i.mem_iff.1 ?_⟩, h3.symm⟩
    rw [i.map_rk, h3, ← hk.emb.map_rk, hη, ← hk.emb_chk, hk.emb.mem_iff]
    exact (mem_Vs (k.chkEmb.isOrd_iff.2 hξO)).1 hw

/-- **Trees for a set of reals of the larger model and for its complement.** Let `N[k]` be an
extension of `N` by a filter in `W`, for a forcing notion in `V_l`. If the trees `T` and `T'` of
`N[k]` give the set `B` and its complement in the reals of `W`, then they are `l`-absolute
complements in `N[k]`. -/
theorem _root_.SetModel.CtblLevels.absCompl_ext [Countable N] (h : CtblLevels e i l) (hl : IsBeth l)
    {ℚ : ForcingNotion N} (hQ : ℚ.P ∈ Vs l) {k : Generic ℚ} {s : W} (hk : IsImg e k (i s))
    {Y Y' T T' : k.Ext} (hT : IsTr omega Y T) (hT' : IsTr omega Y' T') {B : W}
    (h1 : ∀ x, x ∈ Rl W → (x ∈ B ↔ i x ∈ proj (hk.emb T) (hk.emb Y)))
    (h2 : ∀ x, x ∈ Rl W → (x ∉ B ↔ i x ∈ proj (hk.emb T') (hk.emb Y'))) :
    AbsCompl (k.chkEmb l) omega Y Y' T T' := by
  have h3 := h.ext hl hQ hk
  refine h3.absCompl hT hT' (fun x hx hx' => ?_) fun z hz =>
    (em (z ∈ B)).imp (h1 z hz).1 (h2 z hz).1
  obtain ⟨z, hz, h4⟩ := h3.exists_real (mem_Rl.2 (mem_proj.1 hx).1)
  exact (h2 z hz).2 (h4 ▸ (hk.emb.mem_proj_iff hT').2 hx')
    ((h1 z hz).2 (h4 ▸ (hk.emb.mem_proj_iff hT).2 hx))

end DerivedModel
