module

public import DerivedModel.Sharp.Env

/-!
# Sharps: terms for witnesses

* `Sharp.IsCl S B`: the set `S` of reals is closed under pairs and constants, and it contains
  witnesses for the facts of the type `B` that begin with a real quantifier.
* `Sharp.witness`: if the values of terms with reals in `S` have a witness for a `Δ₁` relation in
  one environment, then there is a term with a real in `S` whose value is a witness in all
  environments.

In the models `L(C, ℝ)` there is no definable well-ordering of the universe, so that the witness is
definable only from a further real. This is the reason for the condition on real quantifiers.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {C S s B α β i g v w n m r t a d x X W : V}

/-- The set `S` of reals is closed under pairs and constants, and it contains witnesses for the
facts of the type `B` that begin with a real quantifier. -/
structure IsCl (S B : V) : Prop where
  sub : S ⊆ Rl V
  cst : ∀ n, n ∈ (omega : V) → cstR n ∈ S
  jn : ∀ x y, x ∈ S → y ∈ S → jn x y ∈ S
  wit : ∀ n k r, n ∈ (omega : V) → k ∈ (omega : V) → r ∈ S →
    (∃ y, y ∈ Rl V ∧ mk n (mk k (SetModel.jn y r)) ∈ B) →
      ∃ y, y ∈ S ∧ mk n (mk k (SetModel.jn y r)) ∈ B

/-- The set of all reals is closed in this sense. -/
theorem isCl_Rl (B : V) : IsCl (Rl V) B :=
  ⟨Subset.refl _, fun _ => cstR_mem, fun _ _ => jn_mem, fun _ _ _ _ _ _ h => h⟩

/-- The set `z` is the witness that the formula `ψ` chooses in the level given by the last term of
`W`, for the real parameter `evn r` and the values of the terms that `odd r` codes. -/
def PkAt {k : ℕ} (ψ : L.BoundedFormula Empty (k + 3)) (X r W z : V) : Prop :=
  z ∈ Lv X (app W (sUnion (dom W))) ∧ RIn (Lv X (app W (sUnion (dom W)))) ψ
    (Fin.append (fun j : Fin k => Zv X (dc j (odd r)) W) ![X, evn r, z])

theorem D1.pkAt {k : ℕ} (ψ : L.BoundedFormula Empty (k + 3)) :
    D1 fun (A : ZModel.{u}) (c : Fin 4 → A) => PkAt ψ (c 0) (c 1) (c 2) (c 3) := by
  unfold PkAt
  have hL : S1T fun (A : ZModel.{u}) (c : Fin 4 → A) => Lv (c 0) (app (c 2) (sUnion (dom (c 2)))) := by
    prove_s1
  refine .and (.mem (.var _) hL) ?_
  refine (D1.rIn ψ (t := Fin.append (α := ∀ A : ZModel.{u}, (Fin 4 → A) → A)
    (fun j _ c => Zv (c 0) (dc j (odd (c 1))) (c 2)) ![fun _ c => c 0, fun _ c => evn (c 1), fun _ c => c 3])
    hL ?_).congr fun A c => ?_
  · refine Fin.addCases (fun j => ?_) fun j => ?_
    · rw [Fin.append_left]; exact S1T.zv (.var _) (S1T.dc _ (.odd (.var _))) (.var _)
    · rw [Fin.append_right]
      fin_cases j
      · exact .var 0
      · exact .evn (.var 1)
      · exact .var 3
  · refine iff_of_eq (congrArg _ (funext fun j => ?_))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]; fin_cases j <;> rfl

theorem pkAt_iff {k : ℕ} (ψ : L.BoundedFormula Empty (k + 3)) {x a : Fin k → V} {y z : V}
    (h : IsEnv C B α β s i g) (hm : m ∈ (omega : V)) (hv : IncS v (succ (succ m)) β)
    (hvw : ∀ k, k ∈ m → app v k = app g (app w k)) (hx : ∀ j, x j ∈ s) (hr : ∀ j, Rep w m (x j) (a j))
    (hy : y ∈ s) :
    (∀ j, ev (opair (C ∩ s) s) i g (a j) ∈ Lv (opair (C ∩ s) s) (app i (app v m))) ∧
    (PkAt ψ (opair (C ∩ s) s) (jn y (en x)) (rst (cmp i v) (succ m)) z ↔
      z ∈ Lv (opair (C ∩ s) s) (app i (app v m)) ∧ RIn (Lv (opair (C ∩ s) s) (app i (app v m))) ψ
        (Fin.append (fun j => ev (opair (C ∩ s) s) i g (a j)) ![opair (C ∩ s) s, y, z])) := by
  set X := opair (C ∩ s) s
  set W := rst (cmp i v) (succ m) with hWdef
  have hsub : succ m ⊆ succ (succ m) := fun z hz => mem_succ.2 (.inl hz)
  have hml : m ∈ succ m := mem_succ.2 (.inr rfl)
  have hW : ∀ k, k ∈ succ m → app W k = app i (app v k) := fun k hk => by
    rw [hWdef, IsFn.app_rst hv.isFn_cmp hsub hk, hv.app_cmp (hsub k hk)]
  have hdom : dom W = succ m := (IsFunc.rst hv.isFn_cmp hsub).dom_eq
  have hpred : sUnion (dom W) = m := by rw [hdom, sUnion_succ (isOrd_of_mem_omega hm).1]
  have hen : en x ∈ s := en_mem (h.loc.cst_mem empty_mem_omega) (fun _ _ => h.loc.jn_mem) hx
  have hyR := h.loc.sub _ hy
  have henR := h.loc.sub _ hen
  have hzv : ∀ j, Zv X (x j) W = ev X i g (a j) := fun j => (hr j).zv_eq fun k hk => by
    rw [hW k (mem_succ.2 (.inl hk)), hvw k hk]
  constructor
  · intro j
    rw [← hzv j, Zv]
    have hp := (hr j).inc
    have hl : tg (evn (odd (x j))) ∈ succ (tg (evn (odd (x j)))) := mem_succ.2 (.inr rfl)
    have hpm := hp.app_mem hl
    have h1 : app (cmp W (hfe (tg (odd (odd (x j)))))) (tg (evn (odd (x j)))) =
        app i (app v (app (hfe (tg (odd (odd (x j))))) (tg (evn (odd (x j)))))) := by
      rw [hp.app_cmp hl, hW _ (mem_succ.2 (.inl hpm))]
    have h2 : app v (app (hfe (tg (odd (odd (x j))))) (tg (evn (odd (x j))))) ∈ β :=
      hv.app_mem (hsub _ (mem_succ.2 (.inl hpm)))
    have h3 := fv_mem (X := X) (t := evn (x j)) rfl (by rw [h1]; exact h.loc.isZFs _ h2) h1.symm
    refine Lv_mono ((h.loc.isOrd _ (hv.app_mem (hsub _ hml))).1 _
      (h.loc.mono _ (hv.app_mem (hsub _ hml)) _ (hv.mono hpm (hsub _ hml)))) _ h3
  · rw [PkAt, hpred, hW m hml, odd_jn hyR henR, evn_jn hyR henR]
    have h1 : (fun j : Fin k => Zv X (dc j (en x)) W) = fun j => ev X i g (a j) := funext fun j => by
      rw [dc_en fun j => h.loc.sub _ (hx j), hzv]
    rw [h1]

theorem IsCl.tag_mem {k : ℕ} (hS : IsCl S B) (hr : r ∈ S) : SetModel.mk (num k) r ∈ S :=
  hS.jn _ _ (hS.cst _ (num_mem_omega k)) hr

theorem inter_subset_right' : C ∩ s ⊆ s := fun _ h => (mem_inter.1 h).2

theorem IsEnv.rl_iff (h : IsEnv C B α β s i g) {ξ : V} (hξ : ξ ∈ β) :
    ∀ x, x ∈ Lv (opair (C ∩ s) s) (app i ξ) → (x ∈ Rl V ↔ x ∈ s) :=
  fun x hx => ⟨h.loc.rl ξ hξ x hx, h.loc.sub x⟩

/-- **Terms for witnesses.** Let `a` be terms with reals in the closed set `S`. If in some
environment the values of `a` have a witness for the `Δ₁` relation `R` in some level, then there is
a term `b` with a real in `S` whose value is a witness in all environments. -/
theorem witness {k : ℕ} {R : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hR : D1 R) (hα : IsLim α)
    (hS : IsCl S B) {a : Fin k → V} (ha : ∀ j, a j ∈ Dt S α) (h : IsEnv C B α β s i g)
    (hf : ∀ j, Fits s g (a j)) {η z : V} (hη : η ∈ β) (hz : z ∈ Lv (opair (C ∩ s) s) (app i η))
    (hRz : R ⟨V⟩ (Fin.snoc (fun j => ev (opair (C ∩ s) s) i g (a j)) z)) :
    ∃ b, b ∈ Dt S α ∧ ∀ {β' s' i' g' : V}, IsEnv C B α β' s' i' g' → (∀ j, Fits s' g' (a j)) →
      Fits s' g' b → R ⟨V⟩ (Fin.snoc (fun j => ev (opair (C ∩ s') s') i' g' (a j))
        (ev (opair (C ∩ s') s') i' g' b)) := by
  obtain ⟨ψ, hψ⟩ := exists_pickFormula hR
  obtain ⟨K₁, hK₁⟩ := exists_typ (P := fun A c => ∃ z, z ∈ Lv (c 0) (app (c 2) (sUnion (dom (c 2)))) ∧
    PkAt ψ (c 0) (c 1) (c 2) z) (.bex (by prove_s1) ((D1.pkAt ψ).comp
      (θ := ![fun _ c => c 0, fun _ c => c 1, fun _ c => c 2, fun _ c => c 3]) fun j => by
        fin_cases j <;> exact .var _))
  obtain ⟨K₂, hK₂⟩ := exists_term.{u} (D1.pkAt ψ)
  -- the enumeration of the indices and the codes of the terms
  obtain ⟨m, hm, w, hw, hd⟩ := exists_enum hα.1 h.fin
  have hmO := isOrd_of_mem_omega hm
  have h1 : ∀ j, ∃ x n q, n ∈ (omega : V) ∧ q ∈ (omega : V) ∧
      x = jn (pfst (a j)) (jn (cstR n) (cstR q)) ∧ Rep w m x (a j) := fun j =>
    exists_rep hS.sub hw hm (ha j) fun k hk => (hd _).1 ((hf j).2 k hk)
  choose x n q hn hq hx hr using h1
  have h2 : ∀ {T : V}, (∀ n, n ∈ (omega : V) → cstR n ∈ T) → (∀ x y, x ∈ T → y ∈ T → jn x y ∈ T) →
      (∀ j, pfst (a j) ∈ T) → ∀ j, x j ∈ T := fun h1 h2 h3 j => by
    rw [hx j]; exact h2 _ _ (h3 j) (h2 _ _ (h1 _ (hn j)) (h1 _ (hq j)))
  have hxS : ∀ j, x j ∈ S := h2 hS.cst hS.jn fun j => by
    obtain ⟨t, u, n, ht, -, -, h⟩ := mem_Dt.1 (ha j)
    rw [h, pfst_opair]; exact ht
  have heS : en x ∈ S := en_mem (hS.cst _ empty_mem_omega) hS.jn hxS
  have hxs : ∀ {β s i g : V}, IsEnv C B α β s i g → (∀ j, Fits s g (a j)) → ∀ j, x j ∈ s :=
    fun h hf => h2 (fun _ => h.loc.cst_mem) (fun _ _ => h.loc.jn_mem) fun j => (hf j).1
  -- the fact in the given environment
  have hu := h.incS_cmp hw hmO fun k hk => (hd _).2 ⟨k, hk, rfl⟩
  obtain ⟨l₀, hl₀, hb₀⟩ := hu.exists_bound hm h.loc.lim
  set l := l₀ ∪ succ η with hl
  have hlβ : l ∈ β := h.loc.lim.1.union_mem hl₀ (h.loc.lim.succ_mem hη)
  have hv₁ := hu.snoc hmO.1 hlβ fun k hk => mem_union.2 (.inl (hb₀ k hk))
  have hsl : succ l ∈ β := h.loc.lim.succ_mem hlβ
  have hv := hv₁.snoc hmO.succ.1 hsl fun k hk => by
    rcases mem_succ.1 hk with hk | rfl
    · rw [app_snoc_of_mem hu.1 hlβ hk]; exact mem_succ.2 (.inl (mem_union.2 (.inl (hb₀ k hk))))
    · rw [app_snoc_last hu.1 hlβ]; exact mem_succ.2 (.inr rfl)
  have hvm : app (snoc (snoc (cmp g w) l) (succ l)) m = l := by
    rw [app_snoc_of_mem hv₁.1 hsl (mem_succ.2 (.inr rfl)), app_snoc_last hu.1 hlβ]
  have hvw : ∀ k, k ∈ m → app (snoc (snoc (cmp g w) l) (succ l)) k = app g (app w k) := fun k hk => by
    rw [app_snoc_of_mem hv₁.1 hsl (mem_succ.2 (.inl hk)), app_snoc_of_mem hu.1 hlβ hk, hw.app_cmp hk]
  have hM := h.loc.isZFs l hlβ
  have hzM : z ∈ Lv (opair (C ∩ s) s) (app i l) := Lv_mono ((h.loc.isOrd _ hlβ).1 _
    (h.loc.mono _ hlβ _ (mem_union.2 (.inr (mem_succ.2 (.inr rfl)))))) _ hz
  have hev : ∀ j, ev (opair (C ∩ s) s) i g (a j) ∈ Lv (opair (C ∩ s) s) (app i l) := by
    have h3 := (pkAt_iff ψ (y := cstR ∅) (z := ∅) h hm hv hvw (hxs h hf) hr
      (h.loc.cst_mem empty_mem_omega)).1
    rwa [hvm] at h3
  obtain ⟨y, hy, z', hz', h3⟩ := (hψ ⟨V⟩ (h.loc.isOrd _ hlβ) hM inter_subset_right' (h.rl_iff hlβ) _
    hev).2.2 z hzM hRz
  have h4 := (pkAt_iff ψ (z := z') h hm hv hvw (hxs h hf) hr hy).2
  rw [hvm] at h4
  have hdom : ∀ {v n α i : V}, IncS v (succ n) α → dom (rst (cmp i v) n) = n := fun hv =>
    (IsFunc.rst hv.isFn_cmp fun z hz => mem_succ.2 (.inl hz)).dom_eq
  have hlast : ∀ {v α i X : V}, IncS v (succ (succ m)) α →
      app (rst (cmp i v) (succ m)) (sUnion (dom (rst (cmp i v) (succ m)))) = app i (app v m) := fun hv => by
    rw [hdom hv, sUnion_succ hmO.1, IsFn.app_rst hv.isFn_cmp (fun z hz => mem_succ.2 (.inl hz))
      (mem_succ.2 (.inr rfl)), hv.app_cmp (mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))]
  have hmω := succ_mem_omega hm
  have h5 : mk (succ m) (mk (num K₁) (jn y (en x))) ∈ B := by
    have hen : en x ∈ s := en_mem (h.loc.cst_mem empty_mem_omega) (fun _ _ => h.loc.jn_mem) (hxs h hf)
    refine (hK₁ ⟨V⟩ h.loc hmω hv (h.loc.jn_mem hy hen)).2 ⟨z', ?_, h4.2 ⟨hz', h3⟩⟩
    change z' ∈ Lv (opair (C ∩ s) s) (app (rst (cmp i _) (succ m)) (sUnion (dom (rst (cmp i _) (succ m)))))
    rw [hlast (X := opair (C ∩ s) s) hv, hvm]; exact hz'
  -- the witness in `S`
  obtain ⟨y', hy', h6⟩ := hS.wit _ _ _ hmω (num_mem_omega K₁) heS ⟨y, h.loc.sub _ hy, h5⟩
  have hrS := hS.jn _ _ hy' heS
  obtain ⟨ξ, hξ, hbξ⟩ := hw.exists_bound hm hα
  have hw₁ := hw.snoc hmO.1 hξ hbξ
  have hsξ : succ ξ ∈ α := hα.succ_mem hξ
  have hw₂ := hw₁.snoc hmO.succ.1 hsξ fun k hk => by
    rcases mem_succ.1 hk with hk | rfl
    · rw [app_snoc_of_mem hw.1 hξ hk]; exact mem_succ.2 (.inl (hbξ k hk))
    · rw [app_snoc_last hw.1 hξ]; exact mem_succ.2 (.inr rfl)
  refine ⟨opair (mk (num K₂) (jn y' (en x))) (snoc (snoc w ξ) (succ ξ)),
    mem_Dt.2 ⟨_, _, _, hS.tag_mem hrS, hmω, hw₂, rfl⟩, fun {β' s' i' g'} h' hf' hb => ?_⟩
  obtain ⟨hb1, hb2⟩ := hb
  rw [pfst_opair] at hb1
  rw [psnd_opair, hw₂.1.dom_eq] at hb2
  have hv' := h'.incS_cmp hw₂ hmO.succ.succ hb2
  have hvw' : ∀ k, k ∈ m → app (cmp g' (snoc (snoc w ξ) (succ ξ))) k = app g' (app w k) := fun k hk => by
    rw [hw₂.app_cmp (mem_succ.2 (.inl (mem_succ.2 (.inl hk)))),
      app_snoc_of_mem hw₁.1 hsξ (mem_succ.2 (.inl hk)), app_snoc_of_mem hw.1 hξ hk]
  have hr' : jn y' (en x) ∈ s' := by
    have h7 := h'.loc.odd_mem hb1
    rwa [odd_mk (num_mem_omega K₂) (hS.sub _ hrS)] at h7
  have hy's : y' ∈ s' := by
    have h7 := h'.loc.evn_mem hr'
    rwa [evn_jn (hS.sub _ hy') (hS.sub _ heS)] at h7
  obtain ⟨z₁, hz₁, h7⟩ := (hK₁ ⟨V⟩ h'.loc hmω hv' hr').1 h6
  change PkAt ψ (opair (C ∩ s') s') (jn y' (en x)) (rst (cmp i' _) (succ m)) z₁ at h7
  have h8 := fun z => pkAt_iff ψ (z := z) h' hm hv' hvw' (hxs h' hf') hr hy's
  have hmα' := hv'.app_mem (mem_succ.2 (.inl (mem_succ.2 (.inr rfl))) : m ∈ succ (succ m))
  have h9 := hψ ⟨V⟩ (h'.loc.isOrd _ hmα') (h'.loc.isZFs _ hmα') inter_subset_right' (h'.rl_iff hmα') _
    (h8 ∅).1
  obtain ⟨h10, h11⟩ := (h8 z₁).2.1 h7
  rw [ev_opair hmω hw₂, hK₂ ⟨V⟩ h'.loc hmω hv' hr' (z := z₁) ?_ fun z => ?_]
  · exact h9.1 y' hy's z₁ h10 h11
  · exact Lv_mono ((h'.loc.isOrd _ (hv'.app_mem (mem_succ.2 (.inr rfl)))).1 _
      (h'.loc.mono _ (hv'.app_mem (mem_succ.2 (.inr rfl))) _ (hv'.mono (mem_succ.2 (.inr rfl))
        (mem_succ.2 (.inr rfl))))) _ h10
  · intro _
    constructor
    · intro h12
      obtain ⟨h13, h14⟩ := (h8 z).2.1 h12
      exact h9.2.1 y' hy's z h13 z₁ h10 h14 h11
    · rintro rfl; exact h7

end Sharp

end DerivedModel
