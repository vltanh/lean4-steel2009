module

public import DerivedModel.Section7.ADPlusGames
public import DerivedModel.Section7.ADPlusMeasure
public import DerivedModel.Section7.Theorem7_1Borel
public import DerivedModel.Section7.Theorem7_2Inner

/-!
# The clauses of `AD⁺` from Suslin sets in a larger model

Let `W ⊆ N` be models of ZF with the same reals, `N` a model of AD, and suppose that every set of
reals of `W` is Suslin in `N`. This file proves for `W` dependent choice for relations on the reals
(`dcon_of_suslin`), Ordinal Determinacy (`ordDet_of_suslin`) and that all sets of reals are
`∞`-Borel (`infBorel_of_suslin`). The two models need not have the same ordinals. Dependent choice
for the reals of `N` is not a hypothesis. The determinacy theorem `AD.isDet_of_scs` of the library
has it as one, so the games on ordinals are treated here by the canonical strategies of the third
periodicity theorem and a normal cone measure (`Section7/ADPlusMeasure`).

* `cDcn_of_isSuslin`: a Suslin relation on the reals has a uniformizing function, and its iterates
  give the sequence that dependent choice asks for.
* `exists_isRefNorm`: the semiscale of a tree gives norms on the continuous preimages in `l^ω`.
* `AD.isDet_of_isSuslin`: the games on `l` with a payoff `f⁻¹(A)`, `A` Suslin and co-Suslin, are
  determined if the relation `unC l π` of the Coding Lemma for a map `π` of the reals onto `l` is
  Suslin.
* `exists_ord_eq_of_leC`: an ordinal of `N` that injects into an ordinal below the `Θ` of `W`
  belongs to `W`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- A nonempty ordinal that injects into a set is an image of the set. -/
theorem exists_onto_of_ord_leC {V : Type u} [L.Structure V] [IsZF V] {l X : V} (hl : IsOrd l) (h0 : ∃ i, i ∈ l)
    (h : l ≼ᶜ X) : ∃ s, IsFunc s X l ∧ ∀ ξ, ξ ∈ l → ∃ x, x ∈ X ∧ app s x = ξ := by
  obtain ⟨j, hj, hinj⟩ := h
  have h1 : ∀ ξ, ξ ∈ l → sUnion (sep l fun η => app j η = app j ξ) = ξ := fun ξ hξ => SetModel.ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨η, hη, hz⟩
      obtain ⟨hη, h2⟩ := (mem_sep).1 hη
      exact hinj η ξ hη hξ h2 ▸ hz
    · exact fun hz => ⟨ξ, (mem_sep).2 ⟨hξ, rfl⟩, hz⟩
  refine ⟨lam X fun x => sUnion (sep l fun η => app j η = x), (isFn_lam _).isFunc fun x hx => ?_, fun ξ hξ =>
    ⟨app j ξ, hj.app_mem hξ, by rw [app_lam (hj.app_mem hξ), h1 ξ hξ]⟩⟩
  rw [app_lam hx]
  by_cases h2 : ∃ ξ, ξ ∈ l ∧ app j ξ = x
  · obtain ⟨ξ, hξ, rfl⟩ := h2
    rw [h1 ξ hξ]; exact hξ
  · have h3 : sUnion (sep l fun η => app j η = x) = ∅ := eq_empty_iff.2 fun z hz => by
      obtain ⟨η, hη, -⟩ := mem_sUnion.1 hz
      exact h2 ⟨η, (mem_sep).1 hη⟩
    rw [h3]
    obtain ⟨i, hi⟩ := h0
    exact (isOrd_empty.mem_or_subset hl).resolve_right fun h4 => notMem_empty i (h4 i hi)

section OneModel

variable {V : Type u} [L.Structure V] [IsZF V] {l π f A E : V}

/-! ### Dependent choice -/

/-- A Suslin relation on the reals satisfies dependent choice. -/
theorem cDcn_of_isSuslin (hE : IsSuslin E) : CDcn E := by
  intro h1 x hx
  obtain ⟨F, hF, hF'⟩ := hE.exists_unif
  obtain ⟨G, hG⟩ : ∃ G, G = lam (Rl V) fun y => sUnion (sep (Rl V) fun z => jn y z ∈ F) := ⟨_, rfl⟩
  have h2 : ∀ y, y ∈ Rl V → app G y ∈ Rl V ∧ jn y (app G y) ∈ E := fun y hy => by
    obtain ⟨z, ⟨hz, h3⟩, h4⟩ := hF' y hy (h1 y hy)
    have h5 : app G y = z := by
      rw [hG, app_lam hy]
      refine SetModel.ext fun a => ?_
      rw [mem_sUnion]
      constructor
      · rintro ⟨w, hw, ha⟩
        rw [← h4 w ((mem_sep).1 hw)]; exact ha
      · exact fun ha => ⟨z, (mem_sep).2 ⟨hz, h3⟩, ha⟩
    rw [h5]; exact ⟨hz, hF _ h3⟩
  have h3 : ∀ k, k ∈ (omega : V) → natRec x (fun _ r => app G r) k ∈ Rl V := fun k hk =>
    omega_induction (P := fun k => natRec x (fun _ r => app G r) k ∈ Rl V) (by prove_def)
      (by rw [natRec_empty (by prove_def)]; exact hx)
      (fun k hk ih => by rw [natRec_succ (by prove_def) hk]; exact (h2 _ ih).1) hk
  obtain ⟨z, hz, h4⟩ := exists_sc_of (F := fun k => natRec x (fun _ r => app G r) k) h3
  refine ⟨z, hz, by rw [h4 _ empty_mem_omega, natRec_empty (by prove_def)], fun k hk => ?_⟩
  rw [h4 k hk, h4 _ (succ_mem_omega hk), natRec_succ (by prove_def) hk]
  exact (h2 _ (h3 k hk)).2

/-! ### Ordinal Determinacy -/

/-- The semiscale of a tree for `A` gives norms on the preimage of `A` under a continuous function
on `l^ω`. -/
theorem exists_isRefNorm (hf : IsCtsM l f) (hA : IsSuslin A) :
    ∃ Φ, IsRefNorm l (sep (funcs omega l) fun p => app f p ∈ A) Φ := by
  obtain ⟨T, κ, hκ, -, rfl⟩ := hA
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = lam omega fun i => lam (funcs omega l) fun p => app (app (tsc T κ) i) (app f p) := ⟨_, rfl⟩
  have hΦa : ∀ {i p}, i ∈ (omega : V) → p ∈ funcs omega l → app (app Φ i) p = app (app (tsc T κ) i) (app f p) :=
    fun hi hp => by rw [hΦ, app_lam hi, app_lam hp]
  have hm : ∀ {p}, p ∈ sep (funcs omega l) (fun p => app f p ∈ proj T κ) → app f p ∈ proj T κ := fun hp =>
    ((mem_sep).1 hp).2
  refine ⟨Φ, fun i x hi hx hxP => ?_, fun i j x y hi hj hij hx hy hxP hyP h => ?_, fun B p hB hp hBP hag hev => ?_⟩
  · rw [hΦa hi hx]; exact isOrd_tsc hκ hi (hm hxP)
  · rw [hΦa hj hx, hΦa hj hy] at h
    rw [hΦa hi hx, hΦa hi hy]
    exact tsc_mono hκ hi hj hij (hm hxP) (hm hyP) h
  · refine (mem_sep).2 ⟨hp, (isSemiscale_tsc hκ).lim (lam omega fun m => app f (app B m)) _
      ((isFn_lam _).isFunc fun m hm' => by rw [app_lam hm']; exact hm (hBP m hm')) (hf.1.app_mem hp)
      (fun k hk => ?_) fun i hi => ?_⟩
    · obtain ⟨N, hN, h1⟩ := hf.2 p k hp hk
      refine ⟨N, hN, fun i hi hNi => ?_⟩
      rw [app_lam hi]
      have h2 := hB.app_mem hi
      refine h1 _ h2 (((mem_funcs.1 h2).rst (mem_omega_subset hN)).ext ((mem_funcs.1 hp).rst (mem_omega_subset hN))
        fun j hj => ?_)
      rw [(mem_funcs.1 h2).app_rst (mem_omega_subset hN) hj, (mem_funcs.1 hp).app_rst (mem_omega_subset hN) hj,
        hag j i hi (hNi j hj)]
    · obtain ⟨N, hN, h1⟩ := hev i hi
      refine ⟨N, hN, fun m hm' hNm => ?_⟩
      have h2 := h1 m hm' hNm
      rw [hΦa hi (hB.app_mem hm'), hΦa hi (hB.app_mem hN)] at h2
      rw [app_lam hm', app_lam hN]; exact h2

/-- The relation of the Coding Lemma for the map `π` of the reals to `l`: the real `odd w` belongs
to the set with the code `odd (evn w)` at the value of `π` at `evn (evn w)`. -/
noncomputable def unC (l π : V) : V := sep (Rl V) fun w => app π (evn (evn w)) ∈ l ∧
  odd w ∈ Uc (fib (Rl V) π (app π (evn (evn w)))) (abv (Rl V) π (app π (evn (evn w)))) (odd (evn w))

theorem jn_mem_unC {r c q : V} (hr : r ∈ Rl V) (hc : c ∈ Rl V) (hq : q ∈ Rl V) : jn (jn r c) q ∈ unC l π ↔
    app π r ∈ l ∧ q ∈ Uc (fib (Rl V) π (app π r)) (abv (Rl V) π (app π r)) c := by
  have h := jn_mem hr hc
  rw [unC, mem_sep, and_iff_right (jn_mem h hq), evn_jn h hq, odd_jn h hq, evn_jn hr hc, odd_jn hr hc]

theorem exists_isUnifC (hU : IsSuslin (unC l π)) : ∃ F, IsUnifC l π F := by
  obtain ⟨F, hF, hF'⟩ := hU.exists_unif
  refine ⟨lam (Rl V) fun y => sUnion (sep (Rl V) fun z => jn y z ∈ F), fun r c hr hc hl ⟨q, hq⟩ => ?_⟩
  have h1 := jn_mem hr hc
  have hqR := Uc_subset _ _ _ q hq
  obtain ⟨z, ⟨hz, h3⟩, h4⟩ := hF' _ h1 ⟨q, hqR, (jn_mem_unC hr hc hqR).2 ⟨hl, hq⟩⟩
  have h5 : app (lam (Rl V) fun y => sUnion (sep (Rl V) fun z => jn y z ∈ F)) (jn r c) = z := by
    rw [app_lam h1]
    refine SetModel.ext fun a => ?_
    rw [mem_sUnion]
    constructor
    · rintro ⟨w, hw, ha⟩
      rw [← h4 w ((mem_sep).1 hw)]; exact ha
    · exact fun ha => ⟨z, (mem_sep).2 ⟨hz, h3⟩, ha⟩
  rw [h5]
  exact ((jn_mem_unC hr hc hz).1 (hF _ h3)).2

/-- **Determinacy of games on an ordinal** under AD. The payoff is the preimage of a Suslin and
co-Suslin set of reals under a continuous function, and the relation of the Coding Lemma for a map
of the reals onto the ordinal is Suslin. -/
theorem _root_.SetModel.AD.isDet_of_isSuslin (h : AD V) (hl : IsOrd l) (hπ : IsFunc π (Rl V) l)
    (hs : ∀ ξ, ξ ∈ l → ∃ r, r ∈ Rl V ∧ app π r = ξ) (hU : IsSuslin (unC l π)) (hf : IsCtsM l f) (hA : SCS A) :
    IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A) := by
  obtain ⟨F, hF⟩ := exists_isUnifC hU
  obtain ⟨Φ, hΦ⟩ := exists_isRefNorm hf hA.1
  obtain ⟨Φ', hΦ'⟩ := exists_isRefNorm hf hA.2
  refine h.isDet_of_isRefNorm hl hπ hs hF hΦ (Φ' := Φ') ?_
  convert hΦ' using 1
  refine SetModel.ext fun p => ?_
  rw [mem_sdiff, mem_sep, mem_sep, mem_sdiff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hf.1.app_mem h1, fun h3 => h2 ⟨h1, h3⟩⟩, fun ⟨h1, _, h2⟩ => ⟨h1, fun h3 => h2 h3.2⟩⟩

end OneModel

section TwoModels

variable {W N : Type u} [L.Structure W] [L.Structure N] [IsZF W] [IsZF N] {e : EndEmb W N}

theorem map_unC (hR : e (Rl W) = Rl N) (l π : W) : e (unC l π) = unC (e l) (e π) := by
  rw [unC, unC, ← hR]
  refine e.map_sep fun w hw => ?_
  have h1 := evn_mem hw
  rw [← e.map_evn, ← e.map_evn, ← e.map_odd, ← e.map_odd, ← e.map_app, e.mem_iff, ← e.map_fib, ← e.map_abv hR,
    ← e.map_Uc hR _ (fib_subset _ _ _) (odd_mem h1), e.mem_iff]

variable (hR : e (Rl W) = Rl N) (hN : AD N) (h : ∀ A : W, A ⊆ Rl W → IsSuslin (e A))

include hR h

/-- Dependent choice for the relations on the reals of the submodel. -/
theorem dcon_of_suslin : DCon (Rl W) := dcon_iff_cDcn.2 fun E hE => by
  obtain ⟨φ, hφ⟩ := UR.cDcn.{u} (n := 0)
  have h1 := RF.real_endEmb e (fun y hy => by rw [← hR] at hy; exact (e.mem_map.1 hy).imp fun _ h => h.2)
    (E := E) φ ![]
  rw [show (fun i => e ((![] : Fin 0 → W) i)) = ![] from funext fun i => i.elim0] at h1
  exact ((hφ ⟨N⟩ (e E) ![] fun i => i.elim0).trans (h1.trans (hφ ⟨W⟩ E ![] fun i => i.elim0).symm)).1
    (cDcn_of_isSuslin (h E hE))

theorem scs_of_suslin {A : W} (hA : A ⊆ Rl W) : SCS (e A) :=
  ⟨h A hA, by rw [← hR, ← e.map_sdiff]; exact h _ fun x hx => (mem_sdiff.1 hx).1⟩

include hN

/-- **Ordinal Determinacy** for the submodel. -/
theorem ordDet_of_suslin : OrdDet W := by
  intro θ l f A hθ hl hl0 hf hA
  have hlO : IsOrd l := hθ.1.mem hl
  have hI := hθ.isImR hl hl0
  obtain ⟨π, hπ, hs⟩ := id hI
  refine isDet_of_submodel hR hN hlO hI (hN.isDet_of_isSuslin (π := e π) (e.isOrd_iff.2 hlO)
    (by rw [← hR]; exact e.isFunc_iff.2 hπ) (e.forall_mem.2 fun ξ hξ => ?_) ?_
    (isCtsM_of_submodel hR hN hlO hI hf) (scs_of_suslin hR h hA))
  · obtain ⟨r, hr, rfl⟩ := hs ξ hξ
    exact ⟨e r, hR ▸ e.mem_iff.2 hr, (e.map_app _ _).symm⟩
  · rw [← map_unC hR]; exact h _ fun w hw => ((mem_sep).1 hw).1

/-! ### Codes of sets of reals -/

omit h in
/-- An ordinal of the larger model that injects into an ordinal below the `Θ` of the submodel
belongs to the submodel, and it is below the `Θ` of the submodel. -/
theorem exists_ord_eq_of_leC {κ : W} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hI : IsImR κ) {l : N} (hl : IsOrd l)
    (h0 : ∃ i, i ∈ l) (hlκ : l ≼ᶜ e κ) : ∃ l' : W, IsOrd l' ∧ IsImR l' ∧ e l' = l := by
  obtain ⟨g₀, hg₀, hs₀⟩ := id hI
  obtain ⟨s, hs, hs'⟩ := exists_onto_of_ord_leC hl h0 hlκ
  have hr : ∀ {x}, x ∈ Rl N → ∃ x', x' ∈ Rl W ∧ x = e x' := fun hx => by
    rw [← hR] at hx
    obtain ⟨x', hx', rfl⟩ := e.mem_map.1 hx
    exact ⟨x', hx', rfl⟩
  have hg₁ : ∀ {x}, x ∈ Rl N → app (e g₀) x ∈ e κ := fun hx => by
    obtain ⟨x', hx', rfl⟩ := hr hx
    rw [← e.map_app]; exact e.mem_iff.2 (hg₀.app_mem hx')
  obtain ⟨g, hg⟩ : ∃ g, g = lam (Rl N) fun x => app s (app (e g₀) x) := ⟨_, rfl⟩
  have hgx : ∀ {x}, x ∈ Rl N → app g x = app s (app (e g₀) x) := fun hx => by rw [hg, app_lam hx]
  have hnm : IsNm (Rl N) g l := by
    refine ⟨hl, hg ▸ (isFn_lam _).isFunc fun x hx => ?_, fun ξ hξ => ?_⟩
    · rw [app_lam hx]; exact hs.app_mem (hg₁ hx)
    · obtain ⟨α, hα, rfl⟩ := hs' ξ hξ
      obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
      obtain ⟨r, hr', rfl⟩ := hs₀ α hα'
      exact ⟨e r, hR ▸ e.mem_iff.2 hr', by rw [hgx (hR ▸ e.mem_iff.2 hr'), ← e.map_app]⟩
  obtain ⟨Q, hQ, hQ'⟩ := exists_eq_of_subset_of_isImR hR hN (Y := prod κ κ) hκ hI (square_leC_ord hκ hω)
    (S := sep (prod (e κ) (e κ)) fun q => app s (pfst q) ⊆ app s (psnd q))
    fun q hq => by rw [e.map_prod]; exact ((mem_sep).1 hq).1
  obtain ⟨g', l', hg', h1, -⟩ := exists_isNm_of_submodel hR hnm
    (R := sep (Rl W) fun w => opair (app g₀ (evn w)) (app g₀ (SetModel.odd w)) ∈ Q) (by
      rw [nmR, ← hR]
      refine e.map_sep fun w hw => ?_
      have hw' : e w ∈ Rl N := hR ▸ e.mem_iff.2 hw
      have h3 := hg₁ (evn_mem hw')
      have h4 := hg₁ (odd_mem hw')
      rw [hgx (evn_mem hw'), hgx (odd_mem hw'), ← e.mem_iff, ← hQ', mem_sep,
        e.map_opair, e.map_app, e.map_app, e.map_evn, e.map_odd, opair_mem_prod, pfst_opair, psnd_opair]
      exact ⟨fun h => ⟨⟨h3, h4⟩, h⟩, fun h => h.2⟩)
  exact ⟨l', hg'.1, hg'.isImR, h1⟩

/-- **All sets of reals of the submodel are `∞`-Borel.** -/
theorem infBorel_of_suslin {A : W} (hA : A ⊆ Rl W) : IsInfBorel A := by
  obtain ⟨κ, c, hκ, hω, hI, hc, hc'⟩ := exists_length_bound (dcon_of_suslin hR h) A
  have hr : ∀ {x}, x ∈ Rl N → ∃ x', x' ∈ Rl W ∧ x = e x' := fun hx => by
    rw [← hR] at hx
    obtain ⟨x', hx', rfl⟩ := e.mem_map.1 hx
    exact ⟨x', hx', rfl⟩
  have hpb : ∀ {y : W}, y ∈ Rl W → e (pbA A y) = pbA (e A) (e y) := fun {y} _ => by
    rw [pbA, pbA, ← hR]
    exact e.map_sep fun w _ => by rw [← e.map_cf, e.mem_iff]
  obtain ⟨φ, hφ⟩ := UR.isSPw.{u} (n := 0)
  have hspw : ∀ R : W, IsSPw (e R) → IsSPw R := fun R hSR => by
    have h1 := RF.real_endEmb e (fun y hy => by rw [← hR] at hy; exact (e.mem_map.1 hy).imp fun _ h => h.2)
      (E := R) φ ![]
    rw [show (fun i => e ((![] : Fin 0 → W) i)) = ![] from funext fun i => i.elim0] at h1
    exact ((hφ ⟨N⟩ (e R) ![] fun i => i.elim0).trans (h1.trans (hφ ⟨W⟩ R ![] fun i => i.elim0).symm)).1 hSR
  -- a small code in the larger model
  obtain ⟨S, l, i, f, hS, hi, hl, hf, h1⟩ := hN.exists_local_code (A := e A) (κ := e κ)
    (hR ▸ e.subset_iff.2 hA) (e.isOrd_iff.2 hκ) (by rw [← e.map_omega]; exact e.subset_iff.2 hω)
    (h A hA).exists_code fun f hf h1 => by
      obtain ⟨y, hy, h2⟩ := exists_code_cts hf
      obtain ⟨y, hy', rfl⟩ := hr hy
      rw [pre_eq_pbA h2] at h1 ⊢
      rw [← hpb hy'] at h1 ⊢
      have h3 := hspw _ h1
      refine ⟨lam (Rl N) fun u => app (e c) (jn (e y) u), fun u hu => ?_, fun u v hu hv h4 => ?_⟩
      · obtain ⟨u, hu', rfl⟩ := hr hu
        rw [app_lam hu, ← e.map_jn hy' hu', ← e.map_app]
        exact e.mem_iff.2 (hc _ (jn_mem hy' hu'))
      · obtain ⟨u, hu', rfl⟩ := hr hu
        obtain ⟨v, hv', rfl⟩ := hr hv
        rw [app_lam hu, app_lam hv, ← e.map_jn hy' hu', ← e.map_jn hy' hv', ← e.map_app, ← e.map_app, e.mem_iff]
        rw [← e.map_jn hu' hv', e.mem_iff] at h4
        exact hc' y hy' h3 u v hu' hv' (mem_pbA.1 h4).2
  -- the code belongs to the submodel
  obtain ⟨l, hlO, hlI, rfl⟩ := exists_ord_eq_of_leC hR hN hκ hω hI hS.isOrd ⟨i, hi⟩ hl
  obtain ⟨E, hE, hE'⟩ := exists_code_of_submodel hR hN hlO hlI hS hi
  obtain ⟨y, hy, h2⟩ := exists_code_cts hf
  obtain ⟨y, hy', rfl⟩ := hr hy
  obtain ⟨g, hg⟩ : ∃ g, g = lam (Rl W) fun x => cf y x := ⟨_, rfl⟩
  have hge : e g = f := by
    have h3 : IsFunc g (Rl W) (Rl W) := hg ▸ (isFn_lam _).isFunc fun x hx => by
      rw [app_lam hx]; exact cf_mem hy' hx
    refine IsFunc.ext (by rw [← hR]; exact e.isFunc_iff.2 h3) hf.1 fun x hx => ?_
    obtain ⟨x, hx', rfl⟩ := hr hx
    rw [← h2 _ hx, ← e.map_app, hg, app_lam hx', e.map_cf]
  have hgc : IsCts g := (e.isCts_iff hR).1 (hge ▸ hf)
  have h4 : A = SetModel.pre (Rl W) g E := e.inj (by rw [e.map_pre, hR, hge, hE', ← h1])
  rw [h4]; exact hE.pre hgc

end TwoModels

end DerivedModel
