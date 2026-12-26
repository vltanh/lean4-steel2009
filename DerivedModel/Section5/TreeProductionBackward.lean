module

public import DerivedModel.Section5.TreeProductionForward
public import DerivedModel.Section5.TreeProductionNormal
public import SetModel.Reflection.SectionTrees

/-!
# Generically correct hulls from trees

* `exists_fn_finSeq`: closure under a function on the finite subsets of `M` follows from closure under a
  function on the finite sequences of elements of `M`.
* `emb_mem_proj`: a branch through the collapse of a tree gives a branch through the tree.
* `forcesTrees_iff`: the property of the trees in the extensions by the posets with conditions in `H_κ` is
  first order (`ForcesTrees`).
* `correct_of_goodTrees`: if a countable elementary submodel `Y` contains trees that project to
  `{x : φ(x, a)}` and to its complement, then `σ''(Y ∩ M)` is generically correct.
* `exists_clubCorrect`: if there are such trees, then there are club many countable `X ⊆ M` such that
  `σ''X` is generically correct.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

section Closure

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem ran_snoc (s x : V) : ran (snoc s x) = ran s ∪ upair x x := SetModel.ext fun z => by
  rw [mem_ran, mem_union, mem_ran, mem_upair, or_self]
  constructor
  · rintro ⟨i, hi⟩
    rcases mem_union.1 hi with h | h
    · exact .inl ⟨i, h⟩
    · rw [mem_upair, or_self] at h
      exact .inr (opair_inj.1 h).2
  · rintro (⟨i, hi⟩ | rfl)
    · exact ⟨i, mem_union.2 (.inl hi)⟩
    · exact ⟨dom s, mem_union.2 (.inr (by simp))⟩

theorem snoc_ne_empty (s x : V) : snoc s x ≠ ∅ := fun h =>
  notMem_empty (opair (dom s) x) (h ▸ mem_union.2 (.inr (by simp)))

/-- Closure under a function on finite sets follows from closure under a function on finite
sequences. -/
theorem exists_fn_finSeq {M κ E : V} (hω : omega ⊆ M) (hκ : κ ∈ M) (hE : IsFunc E (fins M) (fins M)) :
    ∃ F, IsFunc F (FinSeq M) M ∧ ∀ X, X ⊆ M → κ ∈ X → (∀ s, s ∈ FinSeq X → app F s ∈ X) →
      ClosedUnder E X := by
  -- enumerations of the values of `E`
  obtain ⟨N, -, hN⟩ := exists_fn (R := fun u h => (∀ m, m ∈ (omega : V) → app h m ∈ M) ∧
      ∀ z, z ∈ app E u ∨ z ∈ app E (u \ upair κ κ) → ∃ m, m ∈ (omega : V) ∧ app h m = z) (fins M)
    fun u hu => by
      have hu' := fins_sdiff κ hu
      obtain ⟨h, -, h1, h2⟩ := exists_enum_omega (x := app E u ∪ app E (u \ upair κ κ)) κ
        (union_leC_omega (fins_leC_omega (hE.app_mem hu)) (fins_leC_omega (hE.app_mem hu')))
      refine ⟨h, fun m hm => ?_, fun z hz => h2 z (mem_union.2 hz)⟩
      rcases h1 m hm with h3 | h3
      · exact (mem_union.1 h3).elim (fins_subset (hE.app_mem hu) _) (fins_subset (hE.app_mem hu') _)
      · exact h3 ▸ hκ
  have hranf : ∀ {X s : V}, s ∈ FinSeq X → ran s ∈ fins X := fun {X s} hs => by
    refine FinSeq_induction (M := X) (Q := fun s => ran s ∈ fins X) ?_ (fun s x hx ih => ?_) hs
    · rw [show ran (∅ : V) = ∅ from SetModel.ext fun z => by rw [mem_ran]; simp]
      exact empty_mem_fins X
    · rw [ran_snoc]; exact insert_mem_fins ih hx
  have h0 : ∀ X : V, ∅ ∈ FinSeq X := empty_mem_FinSeq
  obtain ⟨F, hFn, hF⟩ := exists_fn (R := fun s z => z ∈ M ∧ (s = ∅ → z = ∅) ∧
      (∀ k, k ∈ (omega : V) → s = snoc ∅ k → z = succ k) ∧
        ∀ t m, t ∈ FinSeq M → t ≠ ∅ → m ∈ (omega : V) → s = snoc t m → z = app (app N (ran t)) m)
    (FinSeq M) fun s hs => by
      by_cases h1 : ∃ k, k ∈ (omega : V) ∧ s = snoc ∅ k
      · obtain ⟨k, hk, rfl⟩ := h1
        refine ⟨succ k, hω _ (succ_mem_omega hk), fun h => (snoc_ne_empty _ _ h).elim,
          fun k' hk' h => ?_, fun t m ht hne hm h => ?_⟩
        · rw [(snoc_inj (h0 M) (h0 M) (hω k hk) (hω k' hk') h).2]
        · exact (hne (snoc_inj (h0 M) ht (hω k hk) (hω m hm) h).1.symm).elim
      by_cases h2 : ∃ t m, t ∈ FinSeq M ∧ m ∈ (omega : V) ∧ s = snoc t m
      · obtain ⟨t, m, ht, hm, rfl⟩ := h2
        refine ⟨app (app N (ran t)) m, (hN _ (hranf ht)).1 m hm, fun h => (snoc_ne_empty _ _ h).elim,
          fun k hk h => (h1 ⟨k, hk, h⟩).elim, fun t' m' ht' _ hm' h => ?_⟩
        obtain ⟨rfl, rfl⟩ := snoc_inj ht ht' (hω m hm) (hω m' hm') h
        rfl
      · exact ⟨∅, hω _ empty_mem_omega, fun _ => rfl, fun k hk h => (h1 ⟨k, hk, h⟩).elim,
          fun t m ht _ hm h => (h2 ⟨t, m, ht, hm, h⟩).elim⟩
  refine ⟨F, hFn.isFunc fun s hs => (hF s hs).1, fun X hX hκX hcl t ht => ?_⟩
  have hωX : ∀ k, k ∈ (omega : V) → k ∈ X := fun k hk =>
    omega_induction (P := fun k => k ∈ X) (by prove_def)
      (by have h1 := hcl ∅ (h0 X); rwa [(hF ∅ (h0 M)).2.1 rfl] at h1)
      (fun k hk ih => by
        have h1 := hcl _ (snoc_mem_FinSeq (h0 X) ih)
        rwa [(hF _ (snoc_mem_FinSeq (h0 M) (hω k hk))).2.2.1 k hk rfl] at h1) hk
  obtain ⟨s, hs, hne, hsr⟩ : ∃ s, s ∈ FinSeq X ∧ s ≠ ∅ ∧ ran s = t ∪ upair κ κ := by
    refine fins_induction (X := X) (P := fun t => ∃ s, s ∈ FinSeq X ∧ s ≠ ∅ ∧ ran s = t ∪ upair κ κ)
      ⟨snoc ∅ κ, snoc_mem_FinSeq (h0 X) hκX, snoc_ne_empty _ _, ?_⟩
        (fun t x _ hx ⟨s, hs, _, hsr⟩ => ⟨snoc s x, snoc_mem_FinSeq hs hx, snoc_ne_empty _ _, ?_⟩) ht
    · rw [ran_snoc]
      refine congrArg (· ∪ upair κ κ) (SetModel.ext fun z => by rw [mem_ran]; simp)
    · rw [ran_snoc, hsr]
      exact SetModel.ext fun z => by simp only [mem_union]; tauto
  intro z hz
  have hsM := FinSeq_mono hX s hs
  have h1 : z ∈ app E (ran s) ∨ z ∈ app E (ran s \ upair κ κ) := by
    by_cases h2 : κ ∈ t
    · left
      rwa [hsr, show t ∪ upair κ κ = t from SetModel.ext fun w => by
        rw [mem_union, mem_upair, or_self]; exact ⟨fun h => h.elim id fun h => h ▸ h2, .inl⟩]
    · right
      rwa [hsr, show (t ∪ upair κ κ) \ upair κ κ = t from SetModel.ext fun w => by
        rw [mem_sdiff, mem_union, mem_upair, or_self]
        exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, fun h3 => h2 (h3 ▸ h)⟩⟩]
  obtain ⟨m, hm, h2⟩ := (hN _ (hranf hsM)).2 z h1
  have h3 := hcl _ (snoc_mem_FinSeq hs (hωX m hm))
  rwa [(hF _ (snoc_mem_FinSeq hsM (hω m hm))).2.2.2 s m hsM hne hm rfl, h2] at h3

end Closure

section Hull

variable {U : Type u} [L.Structure U] [IsZFC U] {Y : L.ElementarySubstructure U} {y : U}

/-- **Branches through the collapse of a tree give branches through the tree.** -/
theorem emb_mem_proj (hy : ∀ x, x ∈ y ↔ x ∈ Y) {S X : Y} (hS : IsTreeOn S X) {ℙ : ForcingNotion Y}
    {G : Generic ℙ} {g : U} (hg : IsImg (Sub.colEmb y hy) G g) {x : G.Ext}
    (hx : x ∈ proj (G.chkEmb S) (G.chkEmb X)) : hg.emb x ∈ proj (S : U) (X : U) := by
  have hup : ∀ {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (_ : UP P) (c : Fin m → Y),
      P ⟨U⟩ (fun i => (c i : U)) ↔ P ⟨Y⟩ c := fun hP c => hP.map_iff (Sub.inc Y) c
  set e := Sub.colEmb y hy with he
  obtain ⟨hxω, b, hb, hbr⟩ := mem_proj.1 hx
  have hzω : IsFunc (hg.emb x) omega omega := hg.emb.isReal_iff.2 hxω
  have hE : ∀ w : Y, hg.emb (G.chkEmb w) = e w := hg.emb_chk
  have hbE : IsFunc (hg.emb b) omega (e X) := by
    have h1 := hg.emb.isFunc_iff.2 hb
    rwa [hg.emb.map_omega, hE] at h1
  -- the elements of the hull behind the branch
  obtain ⟨b', hb'n, hb'⟩ := exists_fn (R := fun k z => z ∈ y ∧ z ∈ (X : U) ∧ col y z = app (hg.emb b) k)
    (omega : U) fun k hk => by
      obtain ⟨z, hz, h1⟩ := e.mem_map.1 (hbE.app_mem hk)
      exact ⟨z, (hy _).2 z.property, Sub.coe_mem.2 hz, h1.symm⟩
  refine mem_proj.2 ⟨hzω, b', hb'n.isFunc fun k hk => (hb' k hk).2.1, fun n hn => ?_⟩
  obtain ⟨n₀, hn₀, hn₀'⟩ := hg.emb.exists_omega hn
  have hs := hbr n₀ hn₀
  obtain ⟨w, hw, h1⟩ := G.chkEmb.mem_map.1 hs
  obtain ⟨u, v, rfl, h2, h3⟩ := G.chkEmb.opair_eq h1.symm
  obtain ⟨m, hm, hu, hv⟩ := hS.exists_of_mem hw
  have hnat : ∀ {k : Y}, k ∈ (omega : Y) → (k : U) ∈ (omega : U) ∧ e k = k := fun {k} hk => by
    have h4 : (k : U) ∈ (omega : U) := (hup (P := fun _ c => c 0 ∈ omega) (by prove_up) ![k]).2 hk
    exact ⟨h4, Sub.colEmb_nat hy h4⟩
  have hmn : (m : U) = n := by
    have h4 : G.chkEmb m = n₀ := by
      rw [← (hxω.rst (mem_omega_subset hn₀)).dom_eq, h2, ← G.chkEmb.map_dom, hu.dom_eq]
    rw [← (hnat hm).2, ← hE, h4, hn₀']
  have hmω := (hnat hm).1
  have huU : IsFunc (u : U) (m : U) omega :=
    (hup (P := fun _ c => IsFunc (c 0) (c 1) omega) (by prove_up) ![u, m]).2 hu
  have hvU : IsFunc (v : U) (m : U) (X : U) :=
    (hup (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) ![v, m, X]).2 hv
  have hsub := mem_omega_subset hn
  have hmem : ∀ {k : U}, k ∈ n → ∃ l : Y, l ∈ m ∧ k = l ∧ e l = l := fun {k} hk => by
    have hkY : k ∈ Y := Sub.nat_mem (hsub k hk) hy
    have hl : (⟨k, hkY⟩ : Y) ∈ m := Sub.coe_mem.1 (hmn.symm ▸ hk)
    exact ⟨⟨k, hkY⟩, hl, rfl, (hnat (mem_omega_subset hm _ hl)).2⟩
  have happ : ∀ w l : Y, ((app w l : Y) : U) = app (w : U) (l : U) := fun w l =>
    (UP.map_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) (Sub.inc Y)
      ![app w l, w, l]).2 rfl
  have h4 : e u = rst (hg.emb x) n := by rw [← hE, ← h2, hg.emb.map_rst, hn₀']
  have h5 : e v = rst (hg.emb b) n := by rw [← hE, ← h3, hg.emb.map_rst, hn₀']
  have h6 : (u : U) = rst (hg.emb x) n := by
    rw [hmn] at huU
    refine IsFunc.ext huU.isFn (hzω.rst hsub).isFn fun k hk => ?_
    obtain ⟨l, hl, rfl, hl'⟩ := hmem hk
    rw [← h4]
    conv_rhs => rw [← hl', ← e.map_app, (hnat (hu.app_mem hl)).2]
    exact (happ u l).symm
  have h7 : (v : U) = rst b' n := by
    rw [hmn] at hvU
    refine IsFunc.ext hvU.isFn ((hb'n.isFunc fun k hk => (hb' k hk).2.1).rst hsub).isFn fun k hk => ?_
    rw [(hb'n.isFunc fun k hk => (hb' k hk).2.1).app_rst hsub hk]
    obtain ⟨h8, -, h9⟩ := hb' k (hsub k hk)
    obtain ⟨l, hl, rfl, hl'⟩ := hmem hk
    rw [← hbE.app_rst hsub hk, ← h5] at h9
    have h10 : e ⟨app b' l, (hy _).1 h8⟩ = e (app v l) := by
      rw [e.map_app, hl']; exact h9
    have h11 := congrArg (fun w : Y => (w : U)) (e.eq_iff.1 h10)
    exact ((happ v l).symm.trans h11.symm)
  rw [← h6, ← h7]
  exact (hup (P := fun _ c => opair (c 0) (c 1) ∈ c 2) (by prove_up) ![u, v, S]).2 hw

end Hull

/-! ### The forcing relation for the property of the trees -/

section Forced

/-- One formula expresses that the trees coded by `c` are correct at the real `y`. -/
theorem exists_treeF (φ : L.BoundedFormula Empty 2) : ∃ θ : L.BoundedFormula Empty 2,
    ∀ (A : ZModel.{u}) (y a Y Z T U : A),
      HoldsAt θ y (opair a (opair Y (opair Z (opair T U)))) ↔ (y ∈ Rl A →
        (y ∈ proj T Y ↔ HoldsAt φ y a) ∧ (y ∈ proj U Z ↔ ¬ HoldsAt φ y a)) := by
  obtain ⟨θ, hθ⟩ : UP fun (A : ZModel.{u}) (c : Fin 2 → A) => c 0 ∈ Rl A →
      (c 0 ∈ proj (pfst (psnd (psnd (psnd (c 1))))) (pfst (psnd (c 1))) ↔
        HoldsAt φ (c 0) (pfst (c 1))) ∧
      (c 0 ∈ proj (psnd (psnd (psnd (psnd (c 1))))) (pfst (psnd (psnd (c 1)))) ↔
        ¬ HoldsAt φ (c 0) (pfst (c 1))) := by prove_up
  refine ⟨θ, fun A y a Y Z T U => ((hθ A ![y, opair a (opair Y (opair Z (opair T U)))]).symm).trans ?_⟩
  simp

/-- The formula that expresses the property of the trees. -/
noncomputable def treeF (φ : L.BoundedFormula Empty 2) : L.BoundedFormula Empty 2 :=
  (exists_treeF.{u} φ).choose

/-- All posets with conditions in `H_κ` force the trees coded by `c` to be correct at every real. -/
def ForcesTrees {V : Type u} [L.Structure V] [IsZF V] (φ : L.BoundedFormula Empty 2) (κ c : V) :
    Prop := ∀ P R, IsPoset P R → InHk κ P → ∀ τ, Coh P R τ → ∀ p, p ∈ P → FcN (treeF.{u} φ) P R τ c p

@[defnu] theorem UP.forcesTrees (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => ForcesTrees φ (f A c) (g A c) := by
  unfold DerivedModel.ForcesTrees DerivedModel.InHk Coh; prove_up

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {φ : L.BoundedFormula Empty 2}
  {a κ Y Z T U : V}

theorem forcesTrees_iff : ForcesTrees φ κ (opair a (opair Y (opair Z (opair T U)))) ↔
    ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → ∀ G : Generic ℙ,
      ProjTo φ (G.chkEmb a) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U) := by
  have hθ := (exists_treeF.{u} φ).choose_spec
  constructor
  · intro h ℙ hP G x hx
    obtain ⟨τ, hτ, rfl, -⟩ := exists_coh_rdn G (mem_Rl.1 hx)
    obtain ⟨p, hp⟩ := G.exists_mem
    have h1 := (fcN_iff.1 (h ℙ.P ℙ.R ℙ.isPoset hP τ hτ p (G.mem_P hp))).2 G hp
    simp only [G.chkEmb.map_opair] at h1
    exact (hθ ⟨G.Ext⟩ _ _ _ _ _ _).1 h1 hx
  · intro h P R hPR hP τ _ p hp
    refine (fcN_iff (ℙ := ⟨P, R, hPR⟩)).2 ⟨hp, fun G _ => ?_⟩
    simp only [G.chkEmb.map_opair]
    exact (hθ ⟨G.Ext⟩ _ _ _ _ _ _).2 (h ⟨P, R, hPR⟩ hP G _)

end Forced

section Core

variable {U : Type u} [L.Structure U] [Countable U] [IsZFC U] {Y : L.ElementarySubstructure U} {y : U}

/-- **Hulls that contain the trees are generically correct.** -/
theorem correct_of_goodTrees (hy : ∀ x, x ∈ y ↔ x ∈ Y) (hyω : y ≼ᶜ omega) {n : ℕ}
    {κ M σ a b S X T Z : Y} (h : HullEmb n κ M σ) (hb : b ∈ M) (hba : app σ b = a)
    {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ) (hS : IsTreeOn S X) (hT : IsTreeOn T Z)
    (hproj : ProjTo φ (a : U) (X : U) (Z : U) (S : U) (T : U))
    (hF : ForcesTrees φ κ (opair a (opair X (opair Z (opair S T))))) :
    Correct φ (a : U) (κ : U) (repl (y ∩ (M : U)) (app (σ : U))) := by
  refine correct_of_holdsAt_iff hy h hb hba hyω hφ fun ℙ hP hR G g hg τ hτ hx => ?_
  obtain ⟨h1, h2⟩ := forcesTrees_iff.1 hF ℙ hP G _ hx
  obtain ⟨h3, h4⟩ := hproj _ (mem_Rl.2 (hg.emb.isReal_iff.2 (mem_Rl.1 hx)))
  constructor
  · exact fun h5 => h3.1 (emb_mem_proj hy hS hg (h1.2 h5))
  · exact fun h5 => by_contra fun h6 => h4.1 (emb_mem_proj hy hT hg (h2.2 h6)) h5

end Core

section Stat

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {n : ℕ} {κ M σ a b Y Z T U : V}
  {φ : L.BoundedFormula Empty 2}

/-- **Lemma 5.1, (2) implies (1).** -/
theorem exists_clubCorrect (h : HullEmb n κ M σ) (hφ : IsSigmaF n φ) (hb : b ∈ M) (hba : app σ b = a)
    (hT : GoodTrees φ a κ Y Z T U) : ∃ F, ClubCorrect φ a κ M σ F := by
  -- the hulls that are not generically correct
  let P : V → Prop := fun X => κ ∈ X ∧ ¬ Correct φ a κ (repl X (app σ))
  have hP : DP fun c : Fin 1 → V => P (c 0) :=
    ((show UP fun (A : ZModel.{u}) (c : Fin 4 → A) => c 1 ∈ c 0 ∧
      ¬ Correct φ (c 2) (c 1) (repl (c 0) (app (c 3))) by prove_up).dp ⟨V⟩).subst
        (t := fun i c => (![c 0, κ, a, σ] : Fin 4 → V) i) fun i => by
          fin_cases i
          exacts [.var 0, .const κ, .const a, .const σ]
  suffices hn : ¬ (IsStat (sep (power M) fun x => x ≼ᶜ omega ∧ P x) ∧
      sUnion (sep (power M) fun x => x ≼ᶜ omega ∧ P x) = M) by
    obtain ⟨E, hE, h1⟩ := exists_avoid_countable P hP hn
    obtain ⟨F, hF, h2⟩ := exists_fn_finSeq (fun k hk => (h.app_nat hk).1) h.mem hE
    exact ⟨F, hF, fun X hX hXω hκX _ hcl => by_contra fun h3 =>
      h1 X hX hXω ⟨hκX, h3⟩ (h2 X hX hκX hcl)⟩
  rintro ⟨hst, hU⟩
  have hP' : DP fun c : Fin 1 → V => c 0 ≼ᶜ omega ∧ P (c 0) := by
    have hP'' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
      DP.comp₁ hP hf
    prove_def
  have hS : ∀ x, x ∈ sep (power M) (fun x => x ≼ᶜ omega ∧ P x) ↔
      x ⊆ M ∧ x ≼ᶜ omega ∧ κ ∈ x ∧ ¬ Correct φ a κ (repl x (app σ)) := fun x => by
    rw [mem_sep hP', mem_power]
  generalize hSS : sep (power M) (fun x => x ≼ᶜ omega ∧ P x) = S at hst hU hS
  obtain ⟨W, _, _, _, e, H, y, hy, hyω, hyS, ht⟩ := exists_elementary_of_isStat hst
    (fun x hx => ((hS x).1 hx).2.1)
    (opair κ (opair M (opair σ (opair b (opair a (opair Y (opair Z (opair T U))))))))
  have hop : ∀ x z : V, e (opair x z) = opair (e x) (e z) := fun x z =>
    (UP.map_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) e ![opair x z, x, z]).2 rfl
  simp only [hop] at ht
  obtain ⟨hκY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hMY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hσY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hbY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨haY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hYY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hZY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hTY, hUY⟩ := Sub.of_opair_mem ht
  rw [hU] at hyS
  have h3 : HullEmb n (e κ) (e M) (e σ) := (HullEmb.map_iff e).2 h
  have hbad := ((UP.map_iff (P := fun _ c => ∀ x, x ∈ c 0 → ¬ Correct φ (c 1) (c 2) (repl x (app (c 3))))
    (by prove_up) e ![S, a, κ, σ]).2 fun x hx => ((hS x).1 hx).2.2.2) _ hyS
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := (UP.map_iff (P := fun _ c =>
    c 0 ∈ c 1 ∧ app (c 2) (c 0) = c 3 ∧ IsTreeOn (c 6) (c 4) ∧ IsTreeOn (c 7) (c 5) ∧
      ProjTo φ (c 3) (c 4) (c 5) (c 6) (c 7) ∧
        ForcesTrees φ (c 8) (opair (c 3) (opair (c 4) (opair (c 5) (opair (c 6) (c 7))))))
          (by unfold IsTreeOn; prove_up) e ![b, M, σ, a, Y, Z, T, U, κ]).2
            ⟨hb, hba, hT.left, hT.right, hT.proj, forcesTrees_iff.2 hT.generic⟩
  change e b ∈ e M at h4
  change app (e σ) (e b) = e a at h5
  change IsTreeOn (e T) (e Y) at h6
  change IsTreeOn (e U) (e Z) at h7
  change ProjTo φ (e a) (e Y) (e Z) (e T) (e U) at h8
  change ForcesTrees φ (e κ) (opair (e a) (opair (e Y) (opair (e Z) (opair (e T) (e U))))) at h9
  have hup : ∀ {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (_ : UP P) (c : Fin m → H),
      P ⟨W⟩ (fun i => (c i : W)) → P ⟨H⟩ c := fun hP c => (hP.map_iff (Sub.inc H) c).1
  refine hbad (correct_of_goodTrees hy hyω (κ := ⟨e κ, hκY⟩) (M := ⟨e M, hMY⟩) (σ := ⟨e σ, hσY⟩)
    (a := ⟨e a, haY⟩) (b := ⟨e b, hbY⟩) (X := ⟨e Y, hYY⟩) (Z := ⟨e Z, hZY⟩) (S := ⟨e T, hTY⟩)
    (T := ⟨e U, hUY⟩) ((HullEmb.map_iff (Sub.inc H)).1 h3) (Sub.coe_mem.1 h4)
    (hup (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up)
      ![⟨e σ, hσY⟩, ⟨e b, hbY⟩, ⟨e a, haY⟩] h5) hφ
    (hup (P := fun _ c => IsTreeOn (c 0) (c 1)) (by unfold IsTreeOn; prove_up)
      ![⟨e T, hTY⟩, ⟨e Y, hYY⟩] h6)
    (hup (P := fun _ c => IsTreeOn (c 0) (c 1)) (by unfold IsTreeOn; prove_up)
      ![⟨e U, hUY⟩, ⟨e Z, hZY⟩] h7) h8
    (hup (P := fun _ c =>
      ForcesTrees φ (c 0) (opair (c 1) (opair (c 2) (opair (c 3) (opair (c 4) (c 5))))))
        (by prove_up) ![⟨e κ, hκY⟩, ⟨e a, haY⟩, ⟨e Y, hYY⟩, ⟨e Z, hZY⟩, ⟨e T, hTY⟩, ⟨e U, hUY⟩] h9))

end Stat

end DerivedModel
