module

public import DerivedModel.Section2.MartinSolovayTrees
public import DerivedModel.Section5.TreeProductionSearch

/-!
# The codes of generically correct hulls

* `exists_hullCode`: a transitive set `N` with a generic filter `g` and `N[g] ⊨ ψ[x, a]` has a
  countable subset, closed under a given function, such that the real that codes its collapse is in
  the relation `A` with `x`.
* `genSat_of_holdsAt`: if `ψ(x, a)` holds in a generic extension by a poset in `H_κ`, then the
  generic filter shows that `M[G] ⊨ ψ[x, σ⁻¹(a)]`.
* `exists_searchTree`, `exists_searchTrees`: the search trees for a formula and its negation, and
  their projections in the generic extensions by posets in `H_κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.dbl ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.evn ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.odd ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.pr ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_ev ?_ ?_)

section Calculus

variable {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem s1t_cmpS (hf : S1T f) (hg : S1T g) : S1T fun A c => cmpS (f A c) (g A c) := by
  have h1 := hf.comp_init
  have h2 := hg.comp_init
  unfold cmpS; prove_s1

theorem s1t_cp₁ (hf : S1T f) : S1T fun A c => cp₁ (f A c) := by
  have h1 := hf.comp_init
  unfold cp₁; prove_s1

theorem s1t_cp₂ (hf : S1T f) : S1T fun A c => cp₂ (f A c) := by
  have h1 := hf.comp_init
  unfold cp₂; prove_s1

theorem s1t_cp₃ (hf : S1T f) : S1T fun A c => cp₃ (f A c) := by
  have h1 := hf.comp_init
  unfold cp₃; prove_s1

end Calculus

local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_cmpS ?_ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_cp₁ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_cp₂ ?_)
local macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine s1t_cp₃ ?_)

section Uniform

theorem d1_isEnS : D1 fun (A : ZModel.{u}) (c : Fin 1 → A) => IsEnS (c 0) := by
  unfold IsEnS; prove_s1

theorem d1_srC : D1 fun (A : ZModel.{u}) (c : Fin 8 → A) =>
    srC (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := by
  unfold srC; prove_s1

variable {m : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin m → A) → A}

@[defnu] theorem UP.isEnS (hf : UT f) : UP fun A c => IsEnS (f A c) :=
  UP.subst (P := fun _ c => IsEnS (c 0)) d1_isEnS.pos.up (t := ![f]) fun i => by
    fin_cases i; assumption

@[defnu] theorem UP.genSat (ψ : L.BoundedFormula Empty 2) (hf : UT f) (hg : UT g) (hh : UT h)
    (hk : UT k) : UP fun A c => GenSat ψ (f A c) (g A c) (h A c) (k A c) :=
  UP.subst (P := fun _ c => GenSat ψ (c 0) (c 1) (c 2) (c 3)) (s1_genSat ψ).up (t := ![f, g, h, k])
    fun i => by fin_cases i <;> assumption

@[defnu] theorem UT.cmpS (hf : UT f) (hg : UT g) : UT fun A c => cmpS (f A c) (g A c) :=
  UT.subst (f := fun _ c => DerivedModel.cmpS (c 0) (c 1))
    (S1T.ut (by prove_s1)) (t := ![f, g]) fun i => by fin_cases i <;> assumption

theorem s1_codA₂ (ψ : L.BoundedFormula Empty 2) :
    S1 fun (A : ZModel.{u}) (c : Fin 2 → A) => CodA ψ (c 0) (c 1) := by
  have h1 : S1 fun (A : ZModel.{u}) (c : Fin 4 → A) => IsFunc (c 3) omega (c 2) ∧
      (∀ z, z ∈ c 2 → ∃ n, n ∈ (omega : A) ∧ app (c 3) n = z) ∧
      ∀ n, n ∈ (omega : A) → ∀ m, m ∈ (omega : A) →
        (app (c 3) n ∈ app (c 3) m ↔ app (c 1) (pr n m) = ∅) := D1.pos (by prove_s1)
  have h2 : S1 fun (A : ZModel.{u}) (c : Fin 4 → A) =>
      GenSat ψ (c 2) (app (c 3) ∅) (app (c 3) (succ ∅)) (c 0) :=
    S1.comp (s1_genSat ψ) (θ := ![fun _ c => c 2, fun _ c => SetModel.app (c 3) ∅,
      fun _ c => SetModel.app (c 3) (SetModel.succ ∅), fun _ c => c 0]) fun i => by
        fin_cases i
        exacts [.var 2, S1T.app (.var 3) .empty, S1T.app (.var 3) (.succ .empty), .var 0]
  exact (S1.ex (P := fun A (c : Fin 2 → A) N => ∃ b, (IsFunc b omega N ∧
      (∀ z, z ∈ N → ∃ n, n ∈ (omega : A) ∧ app b n = z) ∧
      ∀ n, n ∈ (omega : A) → ∀ m, m ∈ (omega : A) →
        (app b n ∈ app b m ↔ app (c 1) (pr n m) = ∅)) ∧
          GenSat ψ N (app b ∅) (app b (succ ∅)) (c 0))
    (S1.ex (P := fun A (c : Fin 3 → A) b => (IsFunc b omega (c 2) ∧
      (∀ z, z ∈ c 2 → ∃ n, n ∈ (omega : A) ∧ app b n = z) ∧
      ∀ n, n ∈ (omega : A) → ∀ m, m ∈ (omega : A) →
        (app b n ∈ app b m ↔ app (c 1) (pr n m) = ∅)) ∧
          GenSat ψ (c 2) (app b ∅) (app b (succ ∅)) (c 0)) (h1.and h2))).congr fun A c =>
    exists_congr fun N => exists_congr fun b =>
      ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defnu] theorem UP.codA (ψ : L.BoundedFormula Empty 2) (hf : UT f) (hg : UT g) :
    UP fun A c => CodA ψ (f A c) (g A c) :=
  UP.subst (P := fun _ c => CodA ψ (c 0) (c 1)) (s1_codA₂ ψ).up (t := ![f, g])
    fun i => by fin_cases i <;> assumption

end Uniform

section Code

/-- The conclusion of `exists_hullCode`, for a code `z` and an enumeration `s`. -/
def IsHullCode {V : Type u} [L.Structure V] [IsZF V] (ψ : L.BoundedFormula Empty 2)
    (N k a x F e z s : V) : Prop :=
  z ∈ Rl V ∧ CodA ψ x z ∧ IsFunc s omega N ∧ app s ∅ = k ∧ app s (succ ∅) = a ∧
    (∀ i, i ∈ (omega : V) → app s (succ (succ (dbl i))) = app F (cmpS s (app e i))) ∧
      ∀ n, n ∈ (omega : V) → ∀ m, m ∈ (omega : V) → (app z (pr n m) = ∅ ↔ app s n ∈ app s m)

/-- **Codes.** Let `N` be a transitive set with a filter that is generic over `N`, such that
`N[g] ⊨ ψ[x, a]`, and let `F` be a function on the finite sequences of `N`. Then a countable
elementary submodel with `N`, `k`, `a`, `x` and `F` gives an enumeration `s` of a countable subset
of `N` closed under `F`, and the real that codes the collapse of this subset is in the relation `A`
with `x`. -/
theorem exists_hullCode {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {ψ : L.BoundedFormula Empty 2}
    {N k a x F e : V} (hG : GenSat ψ N k a x) (hF : IsFunc F (FinSeq N) N) (he : IsEnS e)
    (hx : x ∈ Rl V) : ∃ z s, IsHullCode ψ N k a x F e z s := by
  obtain ⟨W, _, _, _, j, Y, y, hy, hyω, ht⟩ := exists_countable_elementary
    (opair N (opair k (opair a (opair x F))))
  have hop : ∀ x z : V, j (opair x z) = opair (j x) (j z) := fun x z =>
    (UP.map_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) j ![opair x z, x, z]).2 rfl
  simp only [hop] at ht
  obtain ⟨hNY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hkY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨haY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hxY, hFY⟩ := Sub.of_opair_mem ht
  refine (UP.map_iff (P := fun _ c => ∃ z s, IsHullCode ψ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) z s)
    (by unfold DerivedModel.IsHullCode; prove_up) j ![N, k, a, x, F, e]).1 ?_
  obtain ⟨h1, h2, h3, h4⟩ := (UP.map_iff (P := fun _ c => GenSat ψ (c 0) (c 1) (c 2) (c 3) ∧
    IsFunc (c 4) (FinSeq (c 0)) (c 0) ∧ IsEnS (c 5) ∧ IsFunc (c 3) omega omega) (by prove_up) j
      ![N, k, a, x, F, e]).2 ⟨hG, hF, he, mem_Rl.1 hx⟩
  change GenSat ψ (j N) (j k) (j a) (j x) at h1
  change IsFunc (j F) (FinSeq (j N)) (j N) at h2
  change IsEnS (j e) at h3
  change IsFunc (j x) omega omega at h4
  change ∃ z s, IsHullCode ψ (j N) (j k) (j a) (j x) (j F) (j e) z s
  generalize j N = N, j k = k, j a = a, j x = x, j F = F, j e = e at *
  clear hop ht hG hF hx he
  -- the trace of the submodel on `N` and its enumeration
  obtain ⟨-, hk, ha, -⟩ := id h1
  obtain ⟨s, hs, hs', hs0, hs1, hsF⟩ := exists_hull_enum (X := y ∩ N) (F := F) (κ := k) (b := a)
    ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hyω) h3
    (mem_inter.2 ⟨(hy _).2 hkY, hk⟩) (mem_inter.2 ⟨(hy _).2 haY, ha⟩) fun t ht =>
      mem_inter.2 ⟨(hy _).2 (Sub.app_mem hFY
        (Sub.finSeq_mem hy (fun z hz => (mem_inter.1 hz).1) ht)),
          h2.app_mem (FinSeq_mono (fun z hz => (mem_inter.1 hz).2) t ht)⟩
  -- the real that codes the collapse
  obtain ⟨z, hz, hz'⟩ := exists_char_real (P := fun i => ∃ n m, n ∈ (omega : W) ∧ m ∈ (omega : W) ∧
    i = pr n m ∧ app s n ∈ app s m) (by prove_def)
  have hzs : ∀ n, n ∈ (omega : W) → ∀ m, m ∈ (omega : W) →
      (app z (pr n m) = ∅ ↔ app s n ∈ app s m) := fun n hn m hm => by
    rw [hz' _ (pr_mem hn hm)]
    constructor
    · rintro ⟨n', m', hn', hm', h5, h6⟩
      obtain ⟨rfl, rfl⟩ := pr_inj hn hm hn' hm' h5
      exact h6
    · exact fun h => ⟨n, m, hn, hm, rfl, h⟩
  have hsN : IsFunc s omega N := hs.isFn.isFunc fun n hn => (mem_inter.1 (hs.app_mem hn)).2
  refine ⟨z, s, hz, ?_, hsN, hs0, hs1, hsF, hzs⟩
  have hsY : ∀ {n}, n ∈ (omega : W) → app s n ∈ Y := fun hn =>
    (hy _).1 (mem_inter.1 (hs.app_mem hn)).1
  set c := Sub.colEmb y hy with hc
  have hval : ∀ {n} (hn : n ∈ (omega : W)),
      app (lam omega fun n => col y (app s n)) n = c ⟨app s n, hsY hn⟩ := fun hn => by
    rw [app_lam hn]; rfl
  have h0 := empty_mem_omega (V := W)
  refine ⟨c ⟨N, hNY⟩, lam omega fun n => col y (app s n), (isFn_lam _).isFunc fun n hn => ?_,
    fun v hv => ?_, fun n hn m hm => ?_, ?_⟩
  · rw [hval hn]; exact c.mem_iff.2 (Sub.coe_mem.1 (hsN.app_mem hn))
  · obtain ⟨v, hvN, rfl⟩ := c.mem_map.1 hv
    obtain ⟨n, hn, h5⟩ := hs' (v : W) (mem_inter.2 ⟨(hy _).2 v.property,
      show (v : W) ∈ ((⟨N, hNY⟩ : Y) : W) from Sub.coe_mem.2 hvN⟩)
    exact ⟨n, hn, (hval hn).trans (congrArg c (Subtype.ext h5))⟩
  · rw [hval hn, hval hm, c.mem_iff, hzs n hn m hm]; exact Sub.coe_mem.symm
  · have h5 : GenSat ψ (⟨N, hNY⟩ : Y) ⟨k, hkY⟩ ⟨a, haY⟩ ⟨x, hxY⟩ :=
      ((UP.map_iff (P := fun _ c => GenSat ψ (c 0) (c 1) (c 2) (c 3)) (by prove_up) (Sub.inc Y)
        ![⟨N, hNY⟩, ⟨k, hkY⟩, ⟨a, haY⟩, ⟨x, hxY⟩]).1 h1)
    have h6 := (s1_genSat ψ).endEmb c (c := ![⟨N, hNY⟩, ⟨k, hkY⟩, ⟨a, haY⟩, ⟨x, hxY⟩]) h5
    have h7 : c ⟨x, hxY⟩ = x := Sub.colEmb_real hy (x := ⟨x, hxY⟩)
      ((UP.map_iff (P := fun _ c => IsFunc (c 0) omega omega) (by prove_up) (Sub.inc Y)
        ![⟨x, hxY⟩]).1 h4)
    rw [hval h0, hval (succ_mem_omega h0)]
    change GenSat ψ (c ⟨N, hNY⟩) (c ⟨k, hkY⟩) (c ⟨a, haY⟩) (c ⟨x, hxY⟩) at h6
    rw [h7] at h6
    simpa only [hs0, hs1] using h6

end Code

section Tree

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {n : ℕ} {κ M σ a b F : V}
  {φ ψ : L.BoundedFormula Empty 2}

omit [Countable V] in
/-- The generic filter itself is a filter over `M` that shows `N[g] ⊨ ψ[x, ā]`, for `N = M`. -/
theorem genSat_of_holdsAt (h : HullEmb n κ M σ) (hκω : omega ∈ κ) (hφ : IsSigmaF n φ)
    (hψ : ψ = φ ∨ ψ = ∼φ) (hb : b ∈ M) (hba : app σ b = a) {ℙ : ForcingNotion V} (hP : InHk κ ℙ.P)
    (hR : InHk κ ℙ.R) (G : Generic ℙ) {x : G.Ext} (hx : x ∈ Rl G.Ext) (H : HoldsAt ψ x (G.chkEmb a)) :
    GenSat ψ (G.chkEmb M) (G.chkEmb κ) (G.chkEmb b) x := by
  obtain ⟨τ, hτ, rfl⟩ := h.exists_name G hP hκω hx
  have hPM := h.hk _ hP
  have hRM := h.hk _ hR
  obtain ⟨f, α, hf, hα, hfi⟩ := h.exists_inj (h.hk _ (show InHk κ (tc ℙ.P) by
    unfold InHk; exact .mono (leC_of_subset (tc_subset (isTrans_tc _) (Subset.refl _))) hP)) hP
  have h1 : G.sExt M = repl (G.chkEmb M) (ev G.gen) := SetModel.ext fun z => by
    rw [G.mem_sExt, mem_repl, G.chkEmb.exists_mem]
    simp only [G.ev_gen]
  have h2 := h.rIn_iff G hP hRM hφ hτ hx hb
  rw [hba, h1] at h2
  have hg : IsImg G.chkEmb G G.gen := fun u => G.mem_gen
  set e := G.chkEmb
  refine ⟨e.isTrans_iff.2 h.trans, e.mem_iff.2 h.mem, e.mem_iff.2 hb, e ℙ.P, e ℙ.R, G.gen,
    by rw [← e.map_opair]; exact e.mem_iff.2 (h.app_opair hPM hRM).1, e.isPoset_iff.2 ℙ.isPoset,
    ⟨e f, e α, e.mem_iff.2 hf, e.mem_iff.2 hα, by rw [← e.map_tc]; exact e.isInj_iff.2 hfi⟩,
    ⟨fun u hu => ?_, fun p q hp hpq => ?_, fun p q hp hq => ?_, fun D hD hd => ?_⟩, ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (hg u).1 hu; exact e.mem_iff.2 (G.mem_P hq)
  · obtain ⟨p, hp', rfl⟩ := (hg p).1 hp
    obtain ⟨q, -, rfl⟩ := e.mem_map.1 hpq.2.1
    exact (hg _).2 ⟨q, G.up hp' (e.le_iff.1 hpq), rfl⟩
  · obtain ⟨p, hp', rfl⟩ := (hg p).1 hp
    obtain ⟨q, hq', rfl⟩ := (hg q).1 hq
    obtain ⟨r, hr, h3, h4⟩ := G.dir hp' hq'
    exact ⟨e r, (hg _).2 ⟨r, hr, rfl⟩, e.le_iff.2 h3, e.le_iff.2 h4⟩
  · obtain ⟨D, -, rfl⟩ := e.mem_map.1 hD
    obtain ⟨d, hdD, hdG⟩ := G.meets D fun p hp => by
      obtain ⟨d, hd', h3⟩ := hd (e p) (e.mem_iff.2 hp)
      obtain ⟨d, hd'', rfl⟩ := e.mem_map.1 hd'
      exact ⟨d, hd'', e.le_iff.1 h3⟩
    exact ⟨e d, e.mem_iff.2 hdD, (hg _).2 ⟨d, hdG, rfl⟩⟩
  · exact (mem_repl).2 ⟨e τ, e.mem_iff.2 hτ, (G.ev_gen τ).symm⟩
  · rcases hψ with rfl | rfl
    · exact h2.2 H
    · intro h3; exact holdsAt_not.1 H (h2.1 h3)

/-- **The search tree.** The branches of the tree `T` over a real `x` search for a countable set
`X ⊆ M`, closed under `F`, and for a filter `g`, generic over the collapse `N` of `X`, such that
`x ∈ N[g]` and `N[g] ⊨ ψ[x, ā]`. In `V` the projection of `T` is contained in `{x | ψ(x, a)}`, and
in the generic extensions by posets in `H_κ` it contains this set. -/
theorem exists_searchTree (h : HullEmb n κ M σ) (hκω : omega ∈ κ) (hφ : IsSigmaF n φ)
    (hψ : ψ = φ ∨ ψ = ∼φ) (hF : ClubCorrect φ a κ M σ F) (hb : b ∈ M) (hba : app σ b = a) :
    ∃ Y T, IsTreeOn T Y ∧ (∀ x, x ∈ proj T Y → HoldsAt ψ x a) ∧
      ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → InHk κ ℙ.R → ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        HoldsAt ψ x (G.chkEmb a) → x ∈ proj (G.chkEmb T) (G.chkEmb Y) := by
  obtain ⟨S, hS, hS1, hS2⟩ := (s1_codA ψ).exists_shoenfieldTree h.card hκω
  obtain ⟨en, he⟩ := exists_isEnS (V := V)
  set Z := prod omega κ with hZ
  set Y := prod omega (prod Z M) with hY
  have hC : DP fun c : Fin 3 → V => srC S κ b F en (c 0) (c 1) (c 2) := by
    unfold srC; prove_def
  refine ⟨Y, iniTree Y (srC S κ b F en), isTreeOn_iniTree hC, fun x hx => ?_, fun ℙ hP hR G x hx H => ?_⟩
  · have hxR := (mem_proj.1 hx).1
    obtain ⟨f, hf, h1⟩ := exists_of_mem_proj_iniTree hC hx
    have hB := (forall_srC_iff he hxR hf).1 h1
    have hfv : ∀ {k}, k ∈ (omega : V) → pfst (app f k) ∈ (omega : V) ∧ pfst (psnd (app f k)) ∈ Z ∧
        psnd (psnd (app f k)) ∈ M := fun {k} hk => by
      obtain ⟨u, v', hu, hv', h2⟩ := mem_prod.1 (hf.app_mem hk)
      obtain ⟨v, w, hv, hw, rfl⟩ := mem_prod.1 hv'
      rw [h2]; simpa using ⟨hu, hv, hw⟩
    have hd : ∀ {k}, k ∈ (omega : V) → k ∈ dom f := fun hk => hf.dom_eq.symm ▸ hk
    have hc₁ : IsFunc (cp₁ f) omega omega := by
      have h2 : IsFn (cp₁ f) (dom f) := isFn_lam _
      rw [hf.dom_eq] at h2
      exact h2.isFunc fun k hk => by rw [app_cp₁ (hd hk)]; exact (hfv hk).1
    have hc₂ : IsFunc (cp₂ f) omega Z := by
      have h2 : IsFn (cp₂ f) (dom f) := isFn_lam _
      rw [hf.dom_eq] at h2
      exact h2.isFunc fun k hk => by rw [app_cp₂ (hd hk)]; exact (hfv hk).2.1
    have hc₃ : IsFunc (cp₃ f) omega M := by
      have h2 : IsFn (cp₃ f) (dom f) := isFn_lam _
      rw [hf.dom_eq] at h2
      exact h2.isFunc fun k hk => by rw [app_cp₃ (hd hk)]; exact (hfv hk).2.2
    have h2 : cp₁ f ∈ proj S Z := mem_proj.2 ⟨hc₁, cp₂ f, hc₂, fun k hk => by
      have h3 := hS.2 _ _ k (hB.2.1 k hk) hk
      have h4 : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
      rwa [rst_rst h4, rst_rst h4] at h3⟩
    have h3 : evn (cp₁ f) = x := Rl_ext (evn_mem (mem_Rl.2 hc₁)) (mem_Rl.2 hxR) fun k hk => by
      rw [app_evn hk]; exact (hB.1 k hk).symm
    have h4 : CodA ψ (evn (cp₁ f)) (odd (cp₁ f)) := ((hS1 _).1 h2).2
    rw [h3] at h4
    exact holdsAt_of_branch h hF hba hψ he (mem_Rl.2 hxR) hc₃ hB h4
  · set e := G.chkEmb with hce
    have hg := genSat_of_holdsAt h hκω hφ hψ hb hba hP hR G hx H
    have he' : IsEnS (e en) := (d1_isEnS.endEmb_iff e ![en]).2 he
    have hF' : IsFunc (e F) (FinSeq (e M)) (e M) := by
      have h1 : e (FinSeq M) = FinSeq (e M) := S1T.map (S1T.FinSeq (.var 0)) e ![M]
      rw [← h1]; exact e.isFunc_iff.2 hF.1
    obtain ⟨z, s, hz, hA, hs, hs0, hs1, hsF, hsz⟩ := exists_hullCode hg hF' he' hx
    obtain ⟨hj, hj1, hj2⟩ : jn x z ∈ Rl G.Ext ∧ evn (jn x z) = x ∧ odd (jn x z) = z :=
      ⟨jn_mem hx hz, evn_jn hx hz, odd_jn hx hz⟩
    set w := jn x z with hw
    have hwR := mem_Rl.1 hj
    -- a branch of the Shoenfield tree
    have h1 : w ∈ proj (e S) (e Z) := (hS2 ℙ (.mono (leC_of_subset (subset_tc ℙ.P)) hP) G w).2 ⟨hj, by
      change CodA ψ (evn w) (odd w); rwa [hj1, hj2]⟩
    obtain ⟨-, r, hr, h2⟩ := mem_proj.1 h1
    -- the branch of the search tree
    set f : G.Ext := lam omega fun k => opair (app w k) (opair (app r k) (app s k)) with hf
    have hfa : ∀ {k}, k ∈ (omega : G.Ext) → app f k = opair (app w k) (opair (app r k) (app s k)) :=
      fun hk => app_lam hk
    have hYe : e Y = prod omega (prod (e Z) (e M)) := by
      rw [hY, e.map_prod, e.map_prod, e.map_omega]
    have hfY : IsFunc f omega (e Y) := (isFn_lam _).isFunc fun k hk => by
      rw [hfa hk, hYe]
      exact opair_mem_prod.2 ⟨hwR.app_mem hk, opair_mem_prod.2 ⟨hr.app_mem hk, hs.app_mem hk⟩⟩
    have hd : ∀ {k}, k ∈ (omega : G.Ext) → k ∈ dom f := fun hk => hfY.dom_eq.symm ▸ hk
    have hf₁ : cp₁ f = w := by
      have h3 : IsFn (cp₁ f) (dom f) := isFn_lam _
      rw [hfY.dom_eq] at h3
      exact h3.ext hwR.isFn fun k hk => by rw [app_cp₁ (hd hk), hfa hk, pfst_opair]
    have hf₂ : cp₂ f = r := by
      have h3 : IsFn (cp₂ f) (dom f) := isFn_lam _
      rw [hfY.dom_eq] at h3
      exact h3.ext hr.isFn fun k hk => by rw [app_cp₂ (hd hk), hfa hk, psnd_opair, pfst_opair]
    have hf₃ : cp₃ f = s := by
      have h3 : IsFn (cp₃ f) (dom f) := isFn_lam _
      rw [hfY.dom_eq] at h3
      exact h3.ext hs.isFn fun k hk => by rw [app_cp₃ (hd hk), hfa hk, psnd_opair, psnd_opair]
    have hB : IsSrB (e S) (e κ) (e b) (e F) (e en) x (cp₁ f) (cp₂ f) (cp₃ f) := by
      rw [hf₁, hf₂, hf₃]
      refine ⟨fun j hj => ?_, fun k hk => h2 _ (succ_mem_omega hk), hs0, hs1, hsF, fun m hm l hl => ?_⟩
      · rw [← app_evn hj, hj1]
      · rw [← app_odd (pr_mem hm hl), hj2]; exact hsz m hm l hl
    have h3 := (forall_srC_iff he' (mem_Rl.1 hx) hfY).2 hB
    refine e.mem_proj_iniTree hC (mem_Rl.1 hx) hfY fun k u v hk _ _ hu hv => ?_
    refine (d1_srC.endEmb_iff e ![S, κ, b, F, en, k, u, v]).1 ?_
    change srC (e S) (e κ) (e b) (e F) (e en) (e k) (e u) (e v)
    rw [hu, hv, e.map_succ]
    exact h3 _ (e.mem_omega_iff.2 hk)

/-- **The trees of the generically correct hulls.** Suppose that `σ''X` is generically correct for
all countable `X ⊆ M` that contain `κ` and `b`, where `σ(b) = a`, and are closed under `F`. Then the
search trees `T` for `φ` and `U` for `¬φ` project to complements in every generic extension by a
poset in `H_κ`: the projections are disjoint in `V`, so they are disjoint in the extension. -/
theorem exists_searchTrees (h : HullEmb n κ M σ) (hκω : omega ∈ κ) (hφ : IsSigmaF n φ)
    (hF : ClubCorrect φ a κ M σ F) (hb : b ∈ M) (hba : app σ b = a) :
    ∃ Y Z T U, IsTreeOn T Y ∧ IsTreeOn U Z ∧ ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → InHk κ ℙ.R →
      ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        (x ∈ proj (G.chkEmb T) (G.chkEmb Y) ↔ HoldsAt φ x (G.chkEmb a)) ∧
          (x ∈ proj (G.chkEmb U) (G.chkEmb Z) ↔ ¬ HoldsAt φ x (G.chkEmb a)) := by
  obtain ⟨Y, T, hT, hT1, hT2⟩ := exists_searchTree h hκω hφ (.inl rfl) hF hb hba
  obtain ⟨Z, U, hU, hU1, hU2⟩ := exists_searchTree h hκω hφ (.inr rfl) hF hb hba
  refine ⟨Y, Z, T, U, hT, hU, fun ℙ hP hR G x hx => ?_⟩
  have h1 : ¬ (x ∈ proj (G.chkEmb T) (G.chkEmb Y) ∧ x ∈ proj (G.chkEmb U) (G.chkEmb Z)) := fun h1 => by
    obtain ⟨y, hy, hy'⟩ := (MS.exists_mem_proj_iff G.chkEmb hT hU).1 ⟨x, h1⟩
    exact holdsAt_not.1 (hU1 y hy') (hT1 y hy)
  have h2 := hT2 ℙ hP hR G x hx
  have h3 := fun h => hU2 ℙ hP hR G x hx (holdsAt_not.2 h)
  by_cases h4 : HoldsAt φ x (G.chkEmb a)
  · exact ⟨iff_of_true (h2 h4) h4, iff_of_false (fun h5 => h1 ⟨h2 h4, h5⟩) (not_not.2 h4)⟩
  · exact ⟨iff_of_false (fun h5 => h1 ⟨h5, h3 h4⟩) h4, iff_of_true (h3 h4) h4⟩

end Tree

end DerivedModel
