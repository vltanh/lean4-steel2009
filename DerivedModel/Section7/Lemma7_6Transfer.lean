module

public import DerivedModel.Section7.Lemma7_6Solution
public import DerivedModel.Section7.ReflectionSwaps
public import DerivedModel.Section7.ReflectionDecided
public import DerivedModel.Section4.StrongCol

/-!
# From the hull back to `V`, and the homogeneity argument

The second half of the proof of Lemma 7.6 of J. R. Steel, *The derived model theorem*.

* `EndEmb.exists_isImg`: if the subsets of a forcing notion of `N` are countably many in an outer
  model `W`, then `W` contains `N`-generic filters.
* `SolForced C`: some condition of `Col(ω, C)` forces that the set of clauses `C` has a solution.
  `solForced_of_satCl`: this is true in `N` if a model `W ⊇ N` in which `N` is countable has a
  solution. This is the `Σ¹₁` absoluteness step of the paper.
* `solForced_cl76`: the clauses of Lemma 7.6 have a solution in an extension of `V` by `Col(ω, C)`.
* `IsPair.real_iff`: the reals represented by the second filter `G` of a pair are the elements of
  `ℝ*` for the first filter `H`.
* `HasSol l α b H`: the filters exist in a generic extension of `V[H]`, for the set `ℝ*` given by
  `H`. `exists_hasSol`: this is true for the first filter of a solution, because the extension by
  `Col(ω, C)` is a generic extension of `V[H]`. `hasSol`: it is true for all `H`, by the homogeneity
  of `Col(ω, <l)`.
* `exists_pair`: the two filters in a generic extension of `V[H]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Generic filters in an outer model -/

section Outer

variable {N W : Type u} [L.Structure N] [L.Structure W] [IsZF N] [IsZF W]

/-- If the subsets of a forcing notion of `N` are countably many in `W`, then every condition
belongs to an `N`-generic filter in `W`. -/
theorem _root_.SetModel.EndEmb.exists_isImg (e : EndEmb N W) (ℚ : ForcingNotion N) (hP : e ℚ.P ≼ᶜ omega)
    (hD : e (power ℚ.P) ≼ᶜ omega) {q : N} (hq : q ∈ ℚ.P) :
    ∃ (K : Generic ℚ) (s : W), IsImg e K s ∧ q ∈ K := by
  obtain ⟨s, hqs, hs⟩ := exists_genIn (e.isPoset_iff.2 ℚ.isPoset) hP hD (e.mem_iff.2 hq)
  obtain ⟨K, hK⟩ := e.genIn_iff.1 hs
  exact ⟨K, s, hK, IsImg.mem_iff (h := hK) |>.1 hqs⟩

/-- Some condition of `Col(ω, C)` forces that the set of clauses `C` has a solution. -/
def SolForced (C : N) : Prop := ∃ q, q ∈ omP C ∧ ∀ K : Generic (colOm C), q ∈ K →
  ∃ R : K.Ext, SatCl (K.chkEmb C) R

end Outer

theorem up_exists_satCl : UP.{u} fun A (c : Fin 1 → A) => ∃ R, SatCl (c 0) R := by
  unfold SatCl; prove_up

theorem exists_up_solForced : ∃ P : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop, UP.{u} P ∧
    ∀ (N : Type u) [L.Structure N] [IsZF N] [Countable N] (C : N), P ⟨N⟩ ![C] ↔ SolForced C := by
  obtain ⟨φ, hφ⟩ := up_exists_satCl.{u}
  refine ⟨fun A c => ∃ q, q ∈ omP (c 0) ∧ Forces (omP (c 0)) (omR (c 0)) φ q fun _ => chk (c 0),
    .ex (.and (by unfold omP; prove_up) (.forces φ (by unfold omP; prove_up) (by unfold omR omP; prove_up)
      (by prove_up) fun _ => by prove_up)), fun N _ _ _ C => ?_⟩
  refine exists_congr fun q => and_congr_right fun hq => ?_
  change Forces (colOm C).P (colOm C).R φ q _ ↔ _
  rw [forces_iff]
  exact (and_iff_right hq).trans (forall_congr' fun K => imp_congr_right fun _ =>
    ((hφ ⟨K.Ext⟩ fun _ => K.val (chk C))).symm)

theorem solForced_iff {N W : Type u} [L.Structure N] [L.Structure W] [IsZF N] [IsZF W] [Countable N]
    [Countable W] (e : N ↪ₑ[L] W) {C : N} : SolForced (e C) ↔ SolForced C := by
  obtain ⟨P, hP, h⟩ := exists_up_solForced.{u}
  rw [← h, ← h, ← UP.map_iff hP e]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i; rfl

/-- **The absoluteness step.** Let `N` be a model that is countable in the outer model `W`. If a set
`C ∈ N` of clauses has a solution in `W`, then `N` has a condition of `Col(ω, C)` which forces that
`C` has a solution. -/
theorem solForced_of_satCl {N W : Type u} [L.Structure N] [L.Structure W] [IsZFC N] [IsZFC W] [Countable N]
    (e : EndEmb N W) (hN : ∀ x, e x ≼ᶜ omega) {C A : N}
    (hA : ∀ u v, opair u v ∈ C → u ∈ fins A ∧ v ⊆ fins A) {R : W} (hR : SatCl (e C) R) : SolForced C := by
  obtain ⟨q, hq⟩ := (colOm C).isPoset.1
  obtain ⟨K, s, hK, -⟩ := e.exists_isImg (colOm C) (hN _) (hN _) hq
  have hK : IsImg e K s := hK
  obtain ⟨R', -, h1⟩ := hK.emb.exists_satCl (C := K.chkEmb C) (A := K.chkEmb A) (countable_of_colOm K)
    (fun u v huv => by
      obtain ⟨u, v, h1, rfl, rfl⟩ := K.chkEmb.opair_mem.1 huv
      obtain ⟨h2, h3⟩ := hA u v h1
      rw [← K.chkEmb.map_fins, K.chkEmb.mem_iff, K.chkEmb.subset_iff]
      exact ⟨h2, h3⟩) (R := R) (by rwa [hK.emb_chk])
  obtain ⟨q, hq, h2⟩ := up_exists_satCl.exists_forced K ![chk C] ⟨R', h1⟩
  exact ⟨q, K.mem_P hq, h2⟩

/-- The clauses of Lemma 7.6 have a solution in an extension of `V` by a collapse of the set of
clauses. -/
theorem solForced_cl76 {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α b : V}
    (hl : IsLimWoodin l) (hα : IsOrd α) (hb : b ∈ condQ l) : SolForced (cl76 l α b) := by
  obtain ⟨W, _, _, _, e, hl', ⟨h⟩⟩ := exists_towerHull (α := α) hl hb
  have hα' : IsOrd (e α) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) e ![α]).2 hα
  have hb' : e b ∈ condQ (e l) :=
    (UP.map_iff (P := fun _ c => c 0 ∈ condQ (c 1)) (by prove_up) e ![b, l]).2 hb
  obtain ⟨R, hR⟩ := h.exists_solution hl' hb' hα'
  have h1 : SolForced (cl76 h.lM h.αM h.bM) := solForced_of_satCl h.emb
    (fun x => (leC_of_subset fun u hu => by
      obtain ⟨w, -, rfl⟩ := h.emb.mem_map.1 hu
      exact h.mem_range.2 ⟨w, rfl⟩).trans h.ctbl_range) (fun u v => cl76_bound u v) hR
  have h2 := (solForced_iff (Sub.inc h.M)).2 h1
  have hU : UT.{u} fun _ (c : Fin 3 → _) => cl76 (c 0) (c 1) (c 2) := UT.cl76 (.var _) (.var _) (.var _)
  have h3 : cl76 (e l) (e α) (e b) = Sub.inc h.M (cl76 h.lM h.αM h.bM) :=
    (hU.map_eq (Sub.inc h.M) ![h.lM, h.αM, h.bM]).symm
  have h4 : cl76 (e l) (e α) (e b) = e (cl76 l α b) := (hU.map_eq e ![l, α, b]).symm
  rw [← h3, h4] at h2
  exact (solForced_iff e).1 h2

/-! ### The filters over `V` -/

namespace IsPair

variable {V : Type u} [L.Structure V] [IsZFC V] {l α b : V} {H G : V → Prop} {F E : V → V → Prop}
  (h : IsPair l α b H G F E)

include h

/-- The generic filter on `Col(ω, <l)` of a pair. -/
def colG : Generic (levyCol l) where
  carrier := {p | p ∈ colP l ∧ H p}
  mem_P hp := hp.1
  up := fun {p q} hp hpq => ⟨hpq.2.1, h.hUp p hp.1 q hpq.2.1 hpq hp.2⟩
  dir := fun {p q} hp hq =>
    let ⟨r, hr, h1, h2⟩ := h.hDir p hp.1 q hq.1 hp.2 hq.2; ⟨r, ⟨hr, h2⟩, h1⟩
  meets := fun D hD => by
    obtain ⟨d, h1, h2⟩ := h.hGen (D ∩ colP l) (fun d hd => (mem_inter.1 hd).2) fun p hp => by
      obtain ⟨d, h1, h2⟩ := hD p hp
      exact ⟨d, mem_inter.2 ⟨h1, h2.1⟩, h2⟩
    exact ⟨d, (mem_inter.1 h1).1, (mem_inter.1 h1).2, h2⟩

theorem mem_colG {p : V} : p ∈ h.colG ↔ p ∈ colP l ∧ H p := Iff.rfl

/-- The members of the filter `G` are directed. -/
theorem dir (hl : IsLimWoodin l) (hb : b ∈ condQ l) {a c : V} (ha : a ∈ condQ l) (hc : c ∈ condQ l)
    (haG : G a) (hcG : G c) : ∃ δ d, GoodWd l b δ ∧ d ∈ condQ δ ∧ Pr d a ∧ Pr d c ∧ G d := by
  have ha' := mem_condQ.1 ha
  have hc' := mem_condQ.1 hc
  have h1 := (mem_Vs hl.1.1).1 ha'.1
  have h2 := (mem_Vs hl.1.1).1 hc'.1
  obtain ⟨δ, h3, hg⟩ := exists_goodWd hl (mem_condQ.1 hb).1 (hl.1.1.union_mem h1 h2)
  have hδ : IsOrd δ := hg.isLim.1
  have h4 : ∀ {β}, IsOrd β → β ⊆ rk a ∪ rk c → β ∈ δ := fun hβ h =>
    hβ.mem_of_subset_of_mem hδ h h3
  obtain ⟨d, h5, ⟨h6, h7⟩, h8⟩ := h.gDir δ hg.1 hg
    a (mem_condQ.2 ⟨(mem_Vs hδ).2 (h4 (hl.1.1.mem h1) fun z hz => mem_union.2 (.inl hz)), ha'.2⟩)
    c (mem_condQ.2 ⟨(mem_Vs hδ).2 (h4 (hl.1.1.mem h2) fun z hz => mem_union.2 (.inr hz)), hc'.2⟩) haG hcG
  exact ⟨δ, d, hg, h5, h6, h7, h8⟩

/-- Two members of the filter `G` give the same value of a real. -/
theorem kVal_unique (hl : IsLimWoodin l) (hb : b ∈ condQ l) {c c' f n m m' : V} (hc : c ∈ condQ l)
    (hc' : c' ∈ condQ l) (hcG : G c) (hcG' : G c') (h1 : KVal c f n m) (h2 : KVal c' f n m') : m = m' := by
  obtain ⟨δ, d, hg, h3, h4, h5, -⟩ := h.dir hl hb hc hc' hcG hcG'
  obtain ⟨x, hx⟩ := (mem_condQ.1 h3).2.1.nonempty
  rw [← h1.2 _ (h4.2 x hx), ← h2.2 _ (h5.2 x hx), kk_inter h1.1, kk_inter h2.1]

/-- The names `t` and the functions `f` with `E f t` give the same values. -/
theorem val_iff (hl : IsLimWoodin l) (hb : b ∈ condQ l) {f t n m : V} (hf : f ∈ Freals l)
    (ht : t ∈ Nreals l) (hE : E f t) (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) :
    (∃ p, p ∈ h.colG ∧ opair (opair n m) p ∈ t) ↔ ∃ c, (c ∈ condQ l ∧ G c) ∧ KVal c f n m := by
  constructor
  · rintro ⟨p, hp, h1⟩
    obtain ⟨c, h2, h3, h4⟩ := h.eRev f hf t ht n hn m hm p hp.1 h1 hE hp.2
    exact ⟨c, ⟨h2, h4⟩, h3⟩
  · rintro ⟨c, ⟨h2, h4⟩, h3⟩
    obtain ⟨m', -, c', hc', p, hp, ⟨h5, h6⟩, h7, h8⟩ := h.eVal f hf t ht n hn hE
    rw [h.kVal_unique hl hb h2 hc' h4 h7 h3 h5]
    exact ⟨p, ⟨hp, h8⟩, h6⟩

end IsPair

section Reals

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U]

/-- Two reals of an outer model are equal if they have the same values. -/
theorem real_ext (i : EndEmb V U) {x y : U} (hx : x ∈ Rl U) (hy : y ∈ Rl U)
    (h : ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → (opair (i n) (i m) ∈ x ↔ opair (i n) (i m) ∈ y)) :
    x = y := by
  have key : ∀ z, z ∈ prod (omega : U) omega → (z ∈ x ↔ z ∈ y) := fun z hz => by
    obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 hz
    rw [← i.map_omega] at hn hm
    obtain ⟨n, hn', rfl⟩ := i.mem_map.1 hn
    obtain ⟨m, hm', rfl⟩ := i.mem_map.1 hm
    exact h n m hn' hm'
  exact SetModel.ext fun z => ⟨fun hz => (key z ((mem_Rl.1 hx).1 z hz)).1 hz,
    fun hz => (key z ((mem_Rl.1 hy).1 z hz)).2 hz⟩

theorem opair_mem_val_selN {ℙ : ForcingNotion V} (K : Generic ℙ) {z t : V} :
    K.chkEmb z ∈ K.val (selN t) ↔ ∃ p, p ∈ K ∧ opair z p ∈ t := by
  rw [← K.ev_gen, K.chkEmb.map_selN, mem_ev_selN]
  constructor
  · rintro ⟨q, hq, h1⟩
    obtain ⟨p, hp, rfl⟩ := K.mem_gen.1 hq
    exact ⟨p, hp, K.chkEmb.mem_iff.1 (by rw [K.chkEmb.map_opair]; exact h1)⟩
  · rintro ⟨p, hp, h1⟩
    exact ⟨_, K.mem_gen.2 ⟨p, hp, rfl⟩, by
      have := K.chkEmb.mem_iff.2 h1
      rwa [K.chkEmb.map_opair] at this⟩

/-- **The reals of the ultrapower are the reals of the symmetric collapse.** Let `i` be an embedding
of `V[H]` in a model `U`, where `H` is the first filter of a pair. The reals `i(y)`, `y ∈ ℝ*`, are
the reals of `U` that are represented by functions `f` with domain in the second filter. -/
theorem IsPair.real_iff {l α b : V} {H G : V → Prop} {F E : V → V → Prop} (h : IsPair l α b H G F E)
    (hl : IsLimWoodin l) (hb : b ∈ condQ l) {K : Generic (levyCol l)} (hK : K = h.colG)
    (i : EndEmb K.Ext U) {x : U} (hx : x ∈ Rl U) :
    x ∈ i (Rstar K) ↔ ∃ f, f ∈ Freals l ∧ ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
      (opair (i (K.chkEmb n)) (i (K.chkEmb m)) ∈ x ↔ ∃ c, (c ∈ condQ l ∧ G c) ∧ KVal c f n m) := by
  have hlO := hl.1.1
  have hval : ∀ {f t n m : V}, f ∈ Freals l → t ∈ Nreals l → E f t → n ∈ (omega : V) → m ∈ (omega : V) →
      ((∃ p, p ∈ K ∧ opair (opair n m) p ∈ t) ↔ ∃ c, (c ∈ condQ l ∧ G c) ∧ KVal c f n m) := by
    rw [hK]; exact fun hf ht hE hn hm => h.val_iff hl hb hf ht hE hn hm
  -- the value of a name, as a set of `U`
  have key : ∀ {t n m : V}, opair (i (K.chkEmb n)) (i (K.chkEmb m)) ∈ i (K.val (selN t)) ↔
      ∃ p, p ∈ K ∧ opair (opair n m) p ∈ t := fun {t n m} => by
    rw [← i.map_opair, i.mem_iff, ← K.chkEmb.map_opair, opair_mem_val_selN]
  constructor
  · intro h1
    obtain ⟨y, hy, rfl⟩ := i.mem_map.1 h1
    obtain ⟨h2, β, hβ, h3⟩ := (mem_Rstar hlO K).1 hy
    obtain ⟨k, hk⟩ := exists_isRestr K (hlO.mem hβ) (hlO.1 _ hβ)
    have hk : IsImg K.chkEmb k (gRestr K β) := hk
    obtain ⟨t, ht, h4⟩ := hk.exists_selN (A := prod omega omega) h3
      (by rw [K.chkEmb.map_prod, K.chkEmb.map_omega]; exact (mem_Rl.1 h2).1)
    have ht' : t ⊆ prod (prod omega omega) (colP β) := mem_power.1 ht
    have htN : t ∈ Nreals l := mem_Nreals.2 ⟨β, hβ, ht'⟩
    have h5 : y = K.val (selN t) := by
      rw [h4, ← K.ev_gen, K.chkEmb.map_selN]
      refine SetModel.ext fun u => ?_
      rw [mem_ev_selN, mem_ev_selN]
      refine exists_congr fun p => and_congr_left fun h7 => ?_
      have h8 := K.chkEmb.subset_iff.2 ht' _ h7
      rw [K.chkEmb.map_prod] at h8
      rw [gRestr, mem_inter]
      exact and_iff_left (opair_mem_prod.1 h8).2
    rcases h.eSurj t htN with ⟨f, hf, hE, -⟩ | ⟨p, hp, h6, h7⟩
    · refine ⟨f, hf, fun n m hn hm => ?_⟩
      rw [h5, key]
      exact hval hf htN hE hn hm
    · refine ((realize_notRealF y).1 ?_ h2).elim
      have h8 := (K.realize_iff notRealF.{u} ![selN t]).2 ⟨p, hK ▸ ⟨hp, h7⟩, h6⟩
      convert h8 using 1
      funext j; fin_cases j; exact h5
  · rintro ⟨f, hf, h1⟩
    have hx' := mem_Rl.1 hx
    -- the domain of the function belongs to the filter
    have h2 : G (dom f) := by
      have h3 := hx'.opair_app_mem empty_mem_omega
      have h4 : app x ∅ ∈ i (K.chkEmb omega) := by
        rw [K.chkEmb.map_omega, i.map_omega]; exact hx'.app_mem empty_mem_omega
      obtain ⟨y, hy, h4⟩ := i.mem_map.1 h4
      obtain ⟨m, hm, rfl⟩ := K.chkEmb.mem_map.1 hy
      rw [h4] at h3
      obtain ⟨c, ⟨hc, h5⟩, h6⟩ := (h1 ∅ m empty_mem_omega hm).1 (by
        rw [K.chkEmb.map_empty, i.map_empty]; exact h3)
      exact h.gUp c hc _ (dom_mem_of_fnS hf) h6.1 h5
    obtain ⟨t, ht, hE⟩ := h.eEx f hf h2
    obtain ⟨β, hβ, ht'⟩ := mem_Nreals.1 ht
    have h3 : x = i (K.val (selN t)) := by
      have h4 : i (K.val (selN t)) ⊆ prod omega omega := by
        have h5 : K.val (selN t) ⊆ K.chkEmb (prod omega omega) := fun u hu => by
          rw [← K.ev_gen, K.chkEmb.map_selN, mem_ev_selN] at hu
          obtain ⟨p, -, h6⟩ := hu
          have h8 := K.chkEmb.subset_iff.2 ht' _ h6
          rw [K.chkEmb.map_prod] at h8
          exact (opair_mem_prod.1 h8).1
        have h6 := i.subset_iff.2 h5
        rwa [K.chkEmb.map_prod, i.map_prod, K.chkEmb.map_omega, i.map_omega] at h6
      refine SetModel.ext fun z => ?_
      have h5 : ∀ z, z ∈ prod (omega : U) omega → (z ∈ x ↔ z ∈ i (K.val (selN t))) := fun z hz => by
        obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 hz
        rw [← (i.comp K.chkEmb).map_omega] at hn hm
        obtain ⟨n, hn', rfl⟩ := (i.comp K.chkEmb).mem_map.1 hn
        obtain ⟨m, hm', rfl⟩ := (i.comp K.chkEmb).mem_map.1 hm
        rw [EndEmb.comp_apply, EndEmb.comp_apply, key]
        exact (h1 n m hn' hm').trans (hval hf ht hE hn' hm').symm
      exact ⟨fun hz => (h5 z (hx'.1 z hz)).1 hz, fun hz => (h5 z (h4 z hz)).2 hz⟩
    rw [h3, i.mem_iff]
    refine (mem_Rstar hlO K).2 ⟨i.mem_Rl_iff.1 (h3 ▸ hx), β, hβ, selN t, SetModel.ext fun u => ?_⟩
    rw [← K.ev_gen, K.chkEmb.map_selN, mem_ev_selN, mem_ev_selN]
    refine exists_congr fun p => and_congr_left fun h7 => ?_
    have h8 := K.chkEmb.subset_iff.2 ht' _ h7
    rw [K.chkEmb.map_prod] at h8
    rw [gRestr, mem_inter]
    exact (and_iff_left (opair_mem_prod.1 h8).2).symm

end Reals

/-! ### The solutions with the reals of a symmetric collapse -/

section Defs

variable {A : Type u} [L.Structure A] [IsZF A]

/-- The set of the tuples `⟨c, f, n, m⟩` such that the value of the real `f(x)` at `n` is `m` for
all `x ∈ c`. -/
noncomputable def valS (l : A) : A :=
  sep (prod (condQ l) (prod (Freals l) (prod omega omega))) fun z =>
    KVal (pfst z) (pfst (psnd z)) (pfst (psnd (psnd z))) (psnd (psnd (psnd z)))

theorem mem_valS {l c f n m : A} : opair c (opair f (opair n m)) ∈ valS l ↔
    (c ∈ condQ l ∧ f ∈ Freals l ∧ n ∈ (omega : A) ∧ m ∈ (omega : A)) ∧ KVal c f n m := by
  unfold valS
  rw [mem_sep (by unfold KVal; prove_def)]
  simp only [opair_mem_prod, pfst_opair, psnd_opair]

/-- The set `R` satisfies the clauses in `C`, and the elements of `ρ` are the reals represented by
the functions in `D` with the values in `v`, for the filter given by `R`. -/
def SolR (C D v ρ R : A) : Prop := SatCl C R ∧ ∀ x, x ∈ Rl A → (x ∈ ρ ↔ ∃ f, f ∈ D ∧
  ∀ n m, n ∈ (omega : A) → m ∈ (omega : A) →
    (opair n m ∈ x ↔ ∃ c, aG c ∈ R ∧ opair c (opair f (opair n m)) ∈ v))

end Defs

theorem up_exists_solR :
    UP.{u} fun A (c : Fin 4 → A) => ∃ R, SolR (c 0) (c 1) (c 2) (c 3) R := by
  unfold SolR SatCl aG; prove_up

/-- That a generic extension has a set `R` with `SolR C D v ρ R` is a first-order property. -/
theorem exists_up_hasSol : ∃ P : ∀ A : ZModel.{u}, (Fin 4 → A) → Prop, UP.{u} P ∧
    ∀ (A : Type u) [L.Structure A] [IsZF A] [Countable A] (c : Fin 4 → A), P ⟨A⟩ c ↔
      ∃ (ℍ : ForcingNotion A) (K : Generic ℍ) (R : K.Ext),
        SolR (K.chkEmb (c 0)) (K.chkEmb (c 1)) (K.chkEmb (c 2)) (K.chkEmb (c 3)) R := by
  obtain ⟨φ, hφ⟩ := up_exists_solR.{u}
  refine ⟨fun A c => ∃ P Q q, IsPoset P Q ∧ q ∈ P ∧ Forces P Q φ q fun i => chk (c i),
    .ex (.ex (.ex (.and (by prove_up) (.and (by prove_up)
      (.forces φ (by prove_up) (by prove_up) (by prove_up) fun i => .chk (.var _)))))),
    fun A _ _ _ c => ?_⟩
  constructor
  · rintro ⟨P, Q, q, hP, hq, h1⟩
    obtain ⟨K, hK⟩ := exists_generic ⟨P, Q, hP⟩ hq
    obtain ⟨R, hR⟩ := (hφ ⟨K.Ext⟩ fun i => K.val (chk (c i))).2
      ((forces_iff (ℙ := ⟨P, Q, hP⟩)).1 h1 |>.2 K hK)
    exact ⟨_, K, R, hR⟩
  · rintro ⟨ℍ, K, R, hR⟩
    obtain ⟨q, hq, h1⟩ := up_exists_solR.exists_forced K (fun i => chk (c i)) ⟨R, hR⟩
    exact ⟨ℍ.P, ℍ.R, q, ℍ.isPoset, K.mem_P hq, forces_iff.2 ⟨K.mem_P hq, fun K' hK' =>
      (hφ ⟨K'.Ext⟩ fun i => K'.val (chk (c i))).1 (h1 K' hK')⟩⟩

section Solutions

variable {V : Type u} [L.Structure V] [IsZFC V] {l α b : V}

/-- The property `SolR` for the clauses of Lemma 7.6, in terms of the conditions and functions of
`V`. -/
theorem solR_iff {U : Type u} [L.Structure U] [IsZF U] (i : EndEmb V U) {C : V} {ρ R : U} :
    SolR (i C) (i (Freals l)) (i (valS l)) ρ R ↔ SatX C (fun x => i x ∈ R) ∧
      ∀ x, x ∈ Rl U → (x ∈ ρ ↔ ∃ f, f ∈ Freals l ∧ ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
        (opair (i n) (i m) ∈ x ↔ ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m)) := by
  refine and_congr (satCl_iff_satX i) (forall_congr' fun x => imp_congr_right fun _ =>
    iff_congr Iff.rfl ?_)
  have haG : ∀ c, i (aG c) = aG (i c) := fun c => by
    rw [aG, aG, i.map_opair, i.map_succ, i.map_empty]
  have key : ∀ {f n m : V}, f ∈ Freals l → n ∈ (omega : V) → m ∈ (omega : V) →
      ((∃ c, aG c ∈ R ∧ opair c (opair (i f) (opair (i n) (i m))) ∈ i (valS l)) ↔
        ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m) := fun {f n m} hf hn hm => by
    constructor
    · rintro ⟨c, h1, h2⟩
      obtain ⟨c, z, h3, rfl, h4⟩ := i.opair_mem.1 h2
      rw [← i.map_opair, ← i.map_opair] at h4
      rw [← i.inj h4] at h3
      obtain ⟨⟨h5, -⟩, h6⟩ := mem_valS.1 h3
      exact ⟨c, ⟨h5, by rw [haG]; exact h1⟩, h6⟩
    · rintro ⟨c, ⟨h1, h2⟩, h3⟩
      refine ⟨i c, by rw [← haG]; exact h2, ?_⟩
      rw [← i.map_opair, ← i.map_opair, ← i.map_opair, i.mem_iff]
      exact mem_valS.2 ⟨⟨h1, hf, hn, hm⟩, h3⟩
  constructor
  · rintro ⟨f, hf, h1⟩
    obtain ⟨f, hf', rfl⟩ := i.mem_map.1 hf
    exact ⟨f, hf', fun n m hn hm => (h1 _ _ (i.mem_omega_iff.2 hn) (i.mem_omega_iff.2 hm)).trans
      (key hf' hn hm)⟩
  · rintro ⟨f, hf, h1⟩
    refine ⟨i f, i.mem_iff.2 hf, fun n m hn hm => ?_⟩
    rw [← i.map_omega] at hn hm
    obtain ⟨n, hn', rfl⟩ := i.mem_map.1 hn
    obtain ⟨m, hm', rfl⟩ := i.mem_map.1 hm
    exact (h1 n m hn' hm').trans (key hf hn' hm').symm

variable [Countable V]

/-- In an extension of `V[H]` there is a solution of the clauses of Lemma 7.6 such that the reals of
the ultrapower are the elements of `ℝ*`. -/
def HasSol (l α b : V) (H : Generic (levyCol l)) : Prop :=
  ∃ (ℍ : ForcingNotion H.Ext) (K : Generic ℍ) (R : K.Ext), SolR (K.chkEmb (H.chkEmb (cl76 l α b)))
    (K.chkEmb (H.chkEmb (Freals l))) (K.chkEmb (H.chkEmb (valS l))) (K.chkEmb (Rstar H)) R

/-- The filters exist for some generic filter on `Col(ω, <l)`: the first filter of a solution. -/
theorem exists_hasSol (hl : IsLimWoodin l) (hα : IsOrd α) (hb : b ∈ condQ l) :
    ∃ H : Generic (levyCol l), HasSol l α b H := by
  obtain ⟨q, hq, h1⟩ := solForced_cl76 hl hα hb
  obtain ⟨K₀, hK₀⟩ := exists_generic (colOm (cl76 l α b)) hq
  obtain ⟨R, hR⟩ := h1 K₀ hK₀
  have h := (satX_cl76 hl.1.1 hα hb).1 ((satCl_iff_satX K₀.chkEmb).1 hR)
  let H : Generic (levyCol l) := h.colG
  have hs : ∀ x, x ∈ sep (K₀.chkEmb (colP l)) (fun x => aH x ∈ R) ↔ ∃ q, q ∈ H ∧ x = K₀.chkEmb q := by
    have haH : ∀ c, K₀.chkEmb (aH c) = aH (K₀.chkEmb c) := fun c => by
      rw [aH, aH, K₀.chkEmb.map_opair, K₀.chkEmb.map_empty]
    intro x
    rw [mem_sep (by unfold aH; prove_def)]
    constructor
    · rintro ⟨h2, h3⟩
      obtain ⟨p, hp, rfl⟩ := K₀.chkEmb.mem_map.1 h2
      exact ⟨p, ⟨hp, by rw [haH]; exact h3⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨K₀.chkEmb.mem_iff.2 hp.1, by rw [← haH]; exact hp.2⟩
  obtain ⟨𝕋, -, G', hG'⟩ := K₀.exists_quotient H hs
  let i : EndEmb V G'.Ext := G'.chkEmb.comp H.chkEmb
  have hI : IsImg i K₀ G'.gen := fun u => by
    rw [G'.mem_gen]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hG' x).1 hx
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (hG' _).2 ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨H, 𝕋, G', hI.emb R, (solR_iff (l := l) i).2 ⟨fun u v huv hu => ?_, fun x hx => ?_⟩⟩
  · have h2 : ∀ x, i x ∈ hI.emb R ↔ K₀.chkEmb x ∈ R := fun x => by rw [← hI.emb_chk, hI.emb.mem_iff]
    simp only [h2] at hu ⊢
    exact (satCl_iff_satX K₀.chkEmb).1 hR u v huv hu
  · refine (h.real_iff hl hb (K := H) rfl G'.chkEmb hx).trans ?_
    have h2 : ∀ x, i x ∈ hI.emb R ↔ K₀.chkEmb x ∈ R := fun x => by rw [← hI.emb_chk, hI.emb.mem_iff]
    simp only [h2]; exact Iff.rfl

/-- The existence of the filters is decided by conditions of `Col(ω, <l)`. -/
theorem exists_decides_hasSol (hl : IsOrd l) (α b : V) :
    ∃ S : V → Prop, ∀ H : Generic (levyCol l), HasSol l α b H ↔ ∃ p, p ∈ H ∧ S p := by
  obtain ⟨P, hP, hP'⟩ := exists_up_hasSol.{u}
  have h1 : Decided (levyCol l) fun H (c : Fin 1 → V) => P ⟨H.Ext⟩ fun i => H.val
      ((![fun _ => chk (cl76 l α b), fun _ => chk (Freals l), fun _ => chk (valS l), fun c => c 0] :
        Fin 4 → (Fin 1 → V) → V) i c) :=
    .up hP fun i => by fin_cases i; exacts [.const _, .const _, .const _, .var _]
  have h2 : Decided (levyCol l) fun H (c : Fin 1 → V) => H.val (c 0) = Rstar H := .eq_Rstar hl (.var _)
  obtain ⟨S, -, hS⟩ := Decided.ex (n := 0) (P := fun H _ ρ => H.val ρ = Rstar H ∧ P ⟨H.Ext⟩ fun i => H.val
      ((![fun _ => chk (cl76 l α b), fun _ => chk (Freals l), fun _ => chk (valS l), fun c => c 0] :
        Fin 4 → (Fin 1 → V) → V) i fun _ => ρ)) ((h2.and h1).congr fun H c => by
          have h3 : (fun _ : Fin 1 => c (Fin.last 0)) = c := funext fun i => by fin_cases i; rfl
          rw [h3]; exact Iff.rfl)
  refine ⟨S ![], fun H => (hP' H.Ext ![H.chkEmb (cl76 l α b), H.chkEmb (Freals l), H.chkEmb (valS l),
    Rstar H]).symm.trans (Iff.trans ?_ (hS H ![]))⟩
  have h4 : ∀ ρ, H.val ρ = Rstar H → (![H.chkEmb (cl76 l α b), H.chkEmb (Freals l), H.chkEmb (valS l),
      Rstar H] : Fin 4 → H.Ext) = fun i => H.val ((![fun _ => chk (cl76 l α b), fun _ => chk (Freals l),
        fun _ => chk (valS l), fun c => c 0] : Fin 4 → (Fin 1 → V) → V) i fun _ => ρ) := fun ρ hρ => by
    funext i; fin_cases i; exacts [rfl, rfl, rfl, hρ.symm]
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := H.val_surjective (Rstar H)
    exact ⟨ρ, hρ, h4 ρ hρ ▸ h⟩
  · rintro ⟨ρ, hρ, h⟩
    exact h4 ρ hρ ▸ h

/-- The existence of the filters depends only on the extension `V[H]` and the set `ℝ*`. -/
theorem hasSol_of_equiv {H H' : Generic (levyCol l)} (E : H'.Ext ≃[L] H.Ext)
    (hE : ∀ x, E (H'.chkEmb x) = H.chkEmb x) (hR : E (Rstar H') = Rstar H) (h : HasSol l α b H') :
    HasSol l α b H := by
  obtain ⟨P, hP, hP'⟩ := exists_up_hasSol.{u}
  have h1 := (hP' H'.Ext ![H'.chkEmb (cl76 l α b), H'.chkEmb (Freals l), H'.chkEmb (valS l), Rstar H']).2 h
  have h2 := (UP.iff_equiv hP E _).2 h1
  refine (hP' H.Ext ![H.chkEmb (cl76 l α b), H.chkEmb (Freals l), H.chkEmb (valS l), Rstar H]).1 ?_
  convert h2 using 1
  funext i; fin_cases i
  exacts [(hE _).symm, (hE _).symm, (hE _).symm, hR.symm]

/-- **The homogeneity argument.** The filters exist for every generic filter on `Col(ω, <l)`,
because their existence is decided by conditions and `Col(ω, <l)` is homogeneous. -/
theorem hasSol (hl : IsLimWoodin l) (hα : IsOrd α) (hb : b ∈ condQ l) (H : Generic (levyCol l)) :
    HasSol l α b H := by
  obtain ⟨S, hS⟩ := exists_decides_hasSol hl.1.1 α b
  obtain ⟨H₁, h4⟩ := exists_hasSol hl hα hb
  obtain ⟨p, hp, h5⟩ := (hS H₁).1 h4
  obtain ⟨s, hs, h6⟩ := exists_swap_mem isOrd_empty H (H₁.mem_P hp) (by
    obtain ⟨q, hq⟩ := H.exists_mem
    have h7 : p ∩ colS ∅ = ∅ := SetModel.ext fun z => by
      refine ⟨fun hz => ?_, fun hz => (notMem_empty z hz).elim⟩
      obtain ⟨β, n, v, ⟨hβ, -, -⟩, -⟩ := mem_colS.1 (mem_inter.1 hz).2
      exact (notMem_empty β hβ).elim
    rw [h7]
    exact H.up hq (le_colR.2 ⟨H.mem_P hq, mem_colP.2 ⟨empty_mem_fins _,
      fun _ _ _ hz => (notMem_empty _ hz).elim, fun _ _ _ hz => (notMem_empty _ hz).elim⟩,
        fun z hz => (notMem_empty z hz).elim⟩))
  obtain ⟨E, hE, -, hR, -⟩ := exists_swG_equiv hl.1.1 (fun z hz => (notMem_empty z hz).elim) H hs
  exact hasSol_of_equiv E hE hR ((hS _).2 ⟨p, h6, h5⟩)

/-- **The two filters over `V[H]`.** In a generic extension of `V[H]` there are filters with the
properties of `IsPair` such that the elements of `ℝ*` are the reals represented by functions with
domain in the second filter. -/
theorem exists_pair (hl : IsLimWoodin l) (hα : IsOrd α) (hb : b ∈ condQ l) (H : Generic (levyCol l)) :
    ∃ (ℍ : ForcingNotion H.Ext) (K : Generic ℍ) (R : K.Ext),
      let i : EndEmb V K.Ext := K.chkEmb.comp H.chkEmb
      IsPair l α b (fun p => i (aH p) ∈ R) (fun a => i (aG a) ∈ R) (fun β f => i (aF β f) ∈ R)
        (fun f t => i (aE f t) ∈ R) ∧
      ∀ x, x ∈ Rl K.Ext → (x ∈ K.chkEmb (Rstar H) ↔
        ∃ f, f ∈ Freals l ∧ ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) →
          (opair (i n) (i m) ∈ x ↔ ∃ c, (c ∈ condQ l ∧ i (aG c) ∈ R) ∧ KVal c f n m)) := by
  obtain ⟨ℍ, K, R, h⟩ := hasSol hl hα hb H
  obtain ⟨h1, h2⟩ := (solR_iff (l := l) (K.chkEmb.comp H.chkEmb)).1 h
  exact ⟨ℍ, K, R, (satX_cl76 hl.1.1 hα hb).1 h1, h2⟩

end Solutions

end DerivedModel
