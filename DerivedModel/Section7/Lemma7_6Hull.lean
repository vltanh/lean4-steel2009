module

public import DerivedModel.Section7.Lemma7_6Values
public import SetModel.StationaryTower.HullOrdinals

/-!
# The hull of Lemma 7.6 and its filters

The proof of Lemma 7.6 of J. R. Steel, *The derived model theorem*, takes a countable elementary submodel `X`
of some `V_θ` whose trace on `V_l` is one of the sets of Sublemma 7.7, the collapse `N` of `X`, and the
filter `G` of the conditions `a ∈ X` with `X ∩ ⋃a ∈ a`.

* `exists_isMaxAntichain`: in a model of ZFC every dense subset of a poset contains a maximal antichain.
* `TowerHull l b α`: a countable set `m` whose elements form an elementary submodel `M` of the universe `W`,
  with `l, b, α ∈ M` and `m ∩ ⋃b ∈ b`, that captures the maximal antichains of `ℚ_{<δ}` in `M`, for the
  successor Woodin cardinals `δ < l` in `M` with `⋃b ∈ V_δ`.
* `exists_towerHull`: some elementary extension `W` of `V` has such a hull.
* `TowerHull.isStat`: a set `a ∈ M` with `m ∩ ⋃a ∈ a` is stationary.
* `TowerHull.gen`: the filter `{a ∈ M ∩ ℚ_{<δ} : m ∩ ⋃a ∈ a}` is generic over `M`.
* `TowerHull.kk_mem_iff` and the following lemmas: the function `[f] ↦ f(m ∩ ⋃dom f)` embeds the
  ultrapower of `M` in the universe.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Antichain

variable {V : Type u} [L.Structure V] [IsZFC V] {P R D : V}

/-- **Maximal antichains.** A dense set `D` of a poset contains a maximal antichain of the poset. -/
theorem exists_isMaxAntichain (hDP : D ⊆ P)
    (hD : ∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) (hP : IsPoset P R) :
    ∃ A, A ⊆ D ∧ IsMaxAntichain P R A := by
  classical
  obtain ⟨θ, e, hθ, he, hran, -⟩ := exists_ordinal_enum D
  let I : V := upair ∅ ∅
  have hI : (∅ : V) ≠ I := fun h => notMem_empty (∅ : V) (h.symm ▸ (by simp [I] : (∅ : V) ∈ I))
  -- the `ξ`-th element of `D` is taken if it is incompatible with the ones taken before
  let F : V → V → V := fun ξ h => if ∀ η, η ∈ ξ → app h η = I →
    ¬ ∃ c, Le P R c (app e ξ) ∧ Le P R c (app e η) then I else ∅
  have hF : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun k => F (f k) (g k) :=
    fun hf hg => by unfold F; exact DT.ite (by prove_def) (by prove_def) (by prove_def)
  have hF2 : DT fun c : Fin 2 → V => F (c 0) (c 1) := hF (.var 0) (.var 1)
  let T : V → V := recV F
  have hTd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun k => T (f k) := fun hf =>
    DT.recV (H := fun _ => F) (hF (.var _) (.var _)) hf
  have hTd1 : DT fun c : Fin 1 → V => T (c 0) := hTd (.var 0)
  have hT : ∀ ξ, T ξ = I ↔ ∀ η, η ∈ ξ → T η = I →
      ¬ ∃ c, Le P R c (app e ξ) ∧ Le P R c (app e η) := fun ξ => by
    have h1 : T ξ = F ξ (lam ξ T) := recV_eq ξ hF2
    have h2 : (∀ η, η ∈ ξ → app (lam ξ T) η = I →
        ¬ ∃ c, Le P R c (app e ξ) ∧ Le P R c (app e η)) ↔
        ∀ η, η ∈ ξ → T η = I → ¬ ∃ c, Le P R c (app e ξ) ∧ Le P R c (app e η) :=
      forall_congr' fun η => forall_congr' fun hη => by rw [app_lam hη hTd1]
    rw [h1, ← h2]
    by_cases h : ∀ η, η ∈ ξ → app (lam ξ T) η = I →
        ¬ ∃ c, Le P R c (app e ξ) ∧ Le P R c (app e η)
    · exact iff_of_true (ite_eq_left h) h
    · exact iff_of_false (by rw [show F ξ (lam ξ T) = ∅ from ite_eq_right h]; exact hI) h
  have hAd : DP fun c : Fin 1 → V => ∃ ξ, ξ ∈ θ ∧ c 0 = app e ξ ∧ T ξ = I :=
    .ex (.and (by prove_def) (.and (by prove_def) (.eq (hTd (.var 1)) (.const _))))
  have hA : ∀ d, d ∈ sep D (fun d => ∃ ξ, ξ ∈ θ ∧ d = app e ξ ∧ T ξ = I) ↔
      d ∈ D ∧ ∃ ξ, ξ ∈ θ ∧ d = app e ξ ∧ T ξ = I := fun d => mem_sep hAd
  refine ⟨sep D fun d => ∃ ξ, ξ ∈ θ ∧ d = app e ξ ∧ T ξ = I, fun d hd => ((hA d).1 hd).1,
    fun d hd => hDP d ((hA d).1 hd).1, ?_, fun p hp => ?_⟩
  · rintro a b ha hb ⟨c, hca, hcb⟩
    obtain ⟨-, ξ, hξ, rfl, h1⟩ := (hA a).1 ha
    obtain ⟨-, η, hη, rfl, h2⟩ := (hA b).1 hb
    rcases (hθ.mem hξ).trichotomy (hθ.mem hη) with h | rfl | h
    · exact ((hT η).1 h2 ξ h h1 ⟨c, hcb, hca⟩).elim
    · rfl
    · exact ((hT ξ).1 h1 η h h2 ⟨c, hca, hcb⟩).elim
  · obtain ⟨d, hd, hdp⟩ := hD p hp
    obtain ⟨ξ, hξd⟩ := mem_ran.1 (hran.symm ▸ hd : d ∈ ran e)
    obtain ⟨ξ', hξ, h1⟩ := he.mem_iff.1 hξd
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    by_cases h : T ξ = I
    · exact ⟨_, (hA _).2 ⟨hd, ξ, hξ, rfl, h⟩, _, hP.2.1 _ (hDP _ hd), hdp⟩
    · rw [hT ξ] at h
      push Not at h
      obtain ⟨η, hη, h2, c, h3, h4⟩ := h
      have hηθ := hθ.trans hη hξ
      have h5 : app e η ∈ D := hran ▸ mem_ran.2 ⟨η, he.opair_app_mem hηθ⟩
      exact ⟨_, (hA _).2 ⟨h5, η, hηθ, rfl, h2⟩, c, h4, hP.2.2 _ _ _ h3 hdp⟩

end Antichain

/-! ### The hull -/

section Hull

variable {W : Type u} [L.Structure W] [IsZFC W] {l b α δ : W}

/-- The countable set `m` is the set of the elements of an elementary submodel `M` of the universe, which
contains `l`, `b` and `α`. The trace of `m` on `⋃b` belongs to `b`, and `m` captures every maximal antichain
`A ∈ M` of `ℚ_{<δ}`, for every successor Woodin cardinal `δ < l` in `M` with `⋃b ∈ V_δ`. -/
structure TowerHull (l b α : W) where
  /-- The elementary submodel. -/
  M : L.ElementarySubstructure W
  /-- The set of the elements of `M`. -/
  m : W
  mem_m : ∀ x, x ∈ m ↔ x ∈ M
  ctbl : m ≼ᶜ omega
  l_mem : l ∈ M
  b_mem : b ∈ M
  α_mem : α ∈ M
  tr_b : m ∩ sUnion b ∈ b
  capt : ∀ δ A, δ ∈ M → A ∈ M → GoodWd l b δ → IsMaxAntichain (condQ δ) (towerRel (condQ δ)) A →
    ∃ a, a ∈ M ∧ a ∈ A ∧ m ∩ sUnion a ∈ a

theorem mem_goodHulls {X : W} : X ∈ goodHulls l b ↔ X ⊆ Vs l ∧ X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b ∧
    ∀ δ A, δ ∈ X → A ∈ X → IsSuccWoodin δ → sUnion b ∈ Vs δ →
      IsMaxAntichain (condQ δ) (towerRel (condQ δ)) A → CapturesA X A := by
  have hP : DP fun c : Fin 1 → W => c 0 ≼ᶜ omega ∧ c 0 ∩ sUnion b ∈ b ∧ ∀ δ A, δ ∈ c 0 → A ∈ c 0 →
      IsSuccWoodin δ → sUnion b ∈ Vs δ → IsMaxAntichain (condQ δ) (towerRel (condQ δ)) A →
        CapturesA (c 0) A := by
    unfold IsSuccWoodin IsLimWoodin IsMaxAntichain CapturesA; prove_def
  rw [goodHulls, mem_sep hP, mem_power]

theorem GoodWd.isWoodin (h : GoodWd l b δ) : IsWoodin δ := h.2.1.1

theorem GoodWd.isLim (h : GoodWd l b δ) : IsLim δ := h.isWoodin.1.isLim

theorem GoodWd.isOrd (h : GoodWd l b δ) : IsOrd δ := h.isLim.1

/-- A hull whose trace on `V_l` is one of the sets of Sublemma 7.7. -/
theorem exists_towerHull_of (hl : IsLimWoodin l) (hb : b ∈ condQ l) {Θ : W} (hΘ : IsLim Θ)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ)
    (hp : opair l (opair b α) ∈ Vs Θ) : Nonempty (TowerHull l b α) := by
  have hΘt := isTrans_Vs hΘ.1
  have hp1 : ∀ {x y : W}, opair x y ∈ Vs Θ → x ∈ Vs Θ ∧ y ∈ Vs Θ := fun {x y} h =>
    ⟨hΘt _ (hΘt _ h (upair x x) (by simp [opair])) _ (by simp),
      hΘt _ (hΘt _ h (upair x y) (by simp [opair])) _ (by simp)⟩
  obtain ⟨hlΘ, h1⟩ := hp1 hp
  obtain ⟨hbΘ, hαΘ⟩ := hp1 h1
  have hlΘ' : l ∈ Θ := by have := (mem_Vs hΘ.1).1 hlΘ; rwa [rk_ord hl.1.1] at this
  have hVl : Vs l ⊆ Vs Θ := Vs_mono hl.1.1 hΘ.1 (hΘ.1.1 _ hlΘ')
  obtain ⟨Λ, g, hΛ, hΘΛ, hB⟩ := exists_isAlg_mem (Vs Θ)
  have hΘΛ' : Vs Θ ⊆ Vs Λ := isTrans_Vs hΛ.1 _ hΘΛ
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := W)
  obtain ⟨hst, hU⟩ := sublemma7_7 hl hb
  obtain ⟨X, hX, hpX, hXω, hXg⟩ := hst.exists_isElem hB hω₁.smallCard
    (fun x hx => hω₁.sizeLt_iff.2 (mem_goodHulls.1 hx).2.1)
    (by rw [hU]; exact Subset.trans hVl hΘΛ') (S := upair (opair l (opair b α)) (opair l (opair b α)))
    (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hΘΛ' _ hp)
    ⟨opair l (opair b α), by simp⟩
    (fins_leC_omega (singleton_mem_fins (X := upair (opair l (opair b α)) (opair l (opair b α)))
      (by simp)))
  rw [hω₁.sizeLt_iff] at hXω
  rw [hU] at hXg
  have hsk := isElem_iff.1 hX
  have hpX' : opair l (opair b α) ∈ X := hpX _ (by simp)
  have hlX : l ∈ X := by simpa using hsk.fst hB hpX'
  have hbα : opair b α ∈ X := by simpa using hsk.snd hB hpX'
  have hbX : b ∈ X := by simpa using hsk.fst hB hbα
  have hαX : α ∈ X := by simpa using hsk.snd hB hbα
  obtain ⟨-, -, hXb, hcap⟩ := mem_goodHulls.1 hXg
  have hbl := (mem_condQ.1 hb).1
  have hlt := isTrans_Vs hl.1.1
  have htr : ∀ {a}, a ∈ Vs l → X ∩ Vs l ∩ sUnion a = X ∩ Vs Θ ∩ sUnion a := fun {a} ha =>
    SetModel.ext fun z => by
      simp only [mem_inter]
      refine and_congr_left fun hz => and_congr_right fun _ => ?_
      obtain ⟨y, hy, hzy⟩ := mem_sUnion.1 hz
      have h2 : z ∈ Vs l := hlt _ (hlt _ ha y hy) z hzy
      exact iff_of_true h2 (hVl _ h2)
  refine ⟨⟨hsk.elementary hB .const hr, X ∩ Vs Θ, fun x => mem_inter,
    (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hXω, ⟨hlX, hlΘ⟩, ⟨hbX, hbΘ⟩, ⟨hαX, hαΘ⟩,
    htr hbl ▸ hXb, ?_⟩⟩
  rintro δ A ⟨hδX, -⟩ ⟨hAX, -⟩ hδ hA
  have hδO := hδ.isOrd
  have hδV : δ ∈ Vs l := (mem_Vs hl.1.1).2 (by rw [rk_ord hδO]; exact hδ.1)
  have hAV : A ∈ Vs l := isTrans_mem_Vs hl.1 (Subset.trans hA.1 fun a ha => (mem_condQ.1 ha).1)
    (Vs_mem_Vs hl.1 hδ.1)
  obtain ⟨a, ha, haA, h2⟩ := hcap δ A (mem_inter.2 ⟨hδX, hδV⟩) (mem_inter.2 ⟨hAX, hAV⟩) hδ.2.1 hδ.2.2 hA
  obtain ⟨haX, haV⟩ := mem_inter.1 ha
  exact ⟨a, ⟨haX, hVl _ haV⟩, haA, htr haV ▸ h2⟩

theorem UP.isLimWoodin : UP.{u} fun _ (c : Fin 1 → _) => IsLimWoodin (c 0) := by
  unfold IsLimWoodin
  have h2 : UP.{u} fun A (c : Fin 3 → A) => IsWoodin (c 2) :=
    UP.isWoodin.subst (t := ![fun _ c => c 2]) fun i => by fin_cases i; exact UT.var 2
  exact .and (by prove_up) (.all (.imp (by prove_up) (.ex (.and (by prove_up) (.and (by prove_up) h2)))))

/-- **The hull of the proof of Lemma 7.6.** Some countable elementary extension `W` of `V` has a hull for the
images of `l`, `b` and `α`.

Departure from the paper: the paper takes the hull in `V_θ` with `θ = α + ω` and applies Lemma 7.5 and
Corollary 5.6 to its collapse, for which these results are not stated, because `V_{α+ω}` is not a model of
ZFC. The hull of a stage `V_Θ` that is an elementary submodel of the universe is a model of ZFC. There need
not be such a stage in `V`, but there is one in an elementary extension of `V`. -/
theorem exists_towerHull {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l b α : V}
    (hl : IsLimWoodin l) (hb : b ∈ condQ l) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W) (e : V ↪ₑ[L] W),
      IsLimWoodin (e l) ∧ Nonempty (TowerHull (e l) (e b) (e α)) := by
  obtain ⟨δ, -, -, hδ⟩ := hl.2 ∅ (empty_mem_lim hl.1)
  obtain ⟨W, _, _, _, e, Θ, hΘ, hp, -, hr⟩ :=
    exists_reflecting_extension hδ.1.1 (opair l (opair b α))
  have hl' : IsLimWoodin (e l) := (UP.isLimWoodin.map_iff e ![l]).2 hl
  have hb' : e b ∈ condQ (e l) :=
    (UP.map_iff (P := fun _ c => c 0 ∈ condQ (c 1)) (by prove_up) e ![b, l]).2 hb
  rw [show e (opair l (opair b α)) = opair (e l) (opair (e b) (e α)) from
    UT.map_eq (f := fun _ c => opair (c 0) (opair (c 1) (c 2))) (by prove_up) e ![l, b, α] ] at hp
  exact ⟨W, _, ‹_›, ‹_›, e, hl', exists_towerHull_of hl' hb' hΘ hr hp⟩

end Hull

/-! ### Traces -/

theorem kk_inter {V : Type u} [L.Structure V] [IsZF V] {c x f : V} (h : Pr c (dom f)) :
    kk (x ∩ sUnion c) f = kk x f := by rw [kk, inter_inter_of h.1]; rfl

theorem kk_eq_app {V : Type u} [L.Structure V] [IsZF V] {x f : V} (h : x ∈ dom f) :
    kk x f = app f x := by rw [kk, inter_eq_left_of (subset_sUnion h)]

namespace TowerHull

variable {W : Type u} [L.Structure W] [IsZFC W] {l b α : W} (h : TowerHull l b α)

section Traces

/-- The set `a ∈ M` of countable sets contains the trace of `m` on its union: it is in the filter of the
hull. -/
def InG (a : W) : Prop := a ∈ h.M ∧ (∀ x, x ∈ a → x ≼ᶜ omega) ∧ h.m ∩ sUnion a ∈ a

theorem omega_sub {k : W} (hk : k ∈ (omega : W)) : k ∈ h.M := Sub.nat_mem hk h.mem_m

/-- The countable elements of `M` are subsets of `M`. -/
theorem sub_of_ctbl {a z : W} (ha : a ∈ h.M) (h1 : a ≼ᶜ omega) (hz : z ∈ a) : z ∈ h.M :=
  Sub.subset_of_countable h.mem_m ha h1 z hz

/-- The finite sets of elements of `M` belong to `M`. -/
theorem fins_mem {w s : W} (hs : s ∈ fins (h.m ∩ w)) : s ∈ h.M := by
  have hP : DP fun c : Fin 1 → W => c 0 ∈ h.m := by prove_def
  refine (h.mem_m s).1 (fins_induction (P := fun s => s ∈ h.m) ((h.mem_m _).2 Sub.empty_mem)
    (fun s z _ hz ih => (h.mem_m _).2 (Sub.union_mem ((h.mem_m s).1 ih) ?_)) hs hP)
  exact UT.mem_sub (f := fun _ c => upair (c 0) (c 0)) (by prove_up) h.M ![z]
    (by simpa using (h.mem_m z).1 (mem_inter.1 hz).1)

/-- **Trace lemma.** A set `a ∈ M` with `m ∩ ⋃a ∈ a` is stationary: otherwise some function `F ∈ M` on the
finite subsets of `⋃a` has no closed set in `a`, but `m ∩ ⋃a` is closed under `F`. -/
theorem isStat {a : W} (ha : a ∈ h.M) (h1 : h.m ∩ sUnion a ∈ a) : IsStat a := by
  by_contra hcon
  have h2 : ∃ F, IsFunc F (fins (sUnion a)) (fins (sUnion a)) ∧ ∀ v, v ∈ a → ¬ SetModel.ClosedUnder F v := by
    unfold IsStat at hcon; push Not at hcon; exact hcon
  obtain ⟨F, hF⟩ := (UP.map_iff (P := fun _ c => ∃ F, IsFunc F (fins (sUnion (c 0))) (fins (sUnion (c 0))) ∧
    ∀ v, v ∈ c 0 → ¬ SetModel.ClosedUnder F v) (by unfold SetModel.ClosedUnder; prove_up) (Sub.inc h.M) ![⟨a, ha⟩]).1 h2
  obtain ⟨hF, h3⟩ := (UP.map_iff (P := fun _ c => IsFunc (c 1) (fins (sUnion (c 0))) (fins (sUnion (c 0))) ∧
    ∀ v, v ∈ c 0 → ¬ SetModel.ClosedUnder (c 1) v) (by unfold SetModel.ClosedUnder; prove_up) (Sub.inc h.M)
    ![⟨a, ha⟩, F]).2 hF
  refine h3 _ h1 fun s hs z hz => ?_
  have h4 := hF.app_mem (fins_mono (fun z hz => (mem_inter.1 hz).2) s hs)
  exact mem_inter.2 ⟨(h.mem_m _).2 (h.sub_of_ctbl (Sub.app_mem F.property (h.fins_mem hs))
    (fins_leC_omega h4) hz), fins_subset h4 z hz⟩

variable {h}

theorem InG.condQ_mem {a δ : W} (ha : h.InG a) (hδ : a ∈ Vs δ) : a ∈ condQ δ :=
  mem_condQ.2 ⟨hδ, h.isStat ha.1 ha.2.2, ha.2.1⟩

theorem inG_of_condQ {a δ : W} (ha : a ∈ h.M) (hδ : a ∈ condQ δ) (h1 : h.m ∩ sUnion a ∈ a) : h.InG a :=
  ⟨ha, (mem_condQ.1 hδ).2.2, h1⟩

theorem InG.up {a c : W} (ha : h.InG a) (hc : c ∈ h.M) (hω : ∀ x, x ∈ c → x ≼ᶜ omega) (hac : Pr a c) :
    h.InG c := ⟨hc, hω, inter_inter_of (x := h.m) hac.1 ▸ hac.2 _ ha.2.2⟩

/-- **The filter and the values at the trace.** If a relation `Q`, given by one formula in all models, holds
for the values `f(m ∩ ⋃dom f)`, `g(m ∩ ⋃dom g)` and a parameter `p ∈ M`, then it holds for the
values at all elements of some set `c` in the filter that refines `dom f` and `dom g`. -/
theorem exists_inG {Q : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hQ : UP.{u} Q) {f g p δ : W}
    (hδ : IsLim δ) (hf : f ∈ h.M) (hg : g ∈ h.M) (hp : p ∈ h.M) (hfG : h.InG (dom f))
    (hgG : h.InG (dom g)) (hfδ : dom f ∈ Vs δ) (hgδ : dom g ∈ Vs δ)
    (h1 : Q ⟨W⟩ ![kk h.m f, kk h.m g, p]) :
    ∃ c, h.InG c ∧ c ∈ condQ δ ∧ Pr c (dom f) ∧ Pr c (dom g) ∧
      ∀ x, x ∈ c → Q ⟨W⟩ ![kk x f, kk x g, p] := by
  let S : ∀ A : ZModel.{u}, (Fin 3 → A) → A := fun A c =>
    sep (power (sUnion (dom (c 0)) ∪ sUnion (dom (c 1)))) fun v => v ≼ᶜ omega ∧
      v ∩ sUnion (dom (c 0)) ∈ dom (c 0) ∧ v ∩ sUnion (dom (c 1)) ∈ dom (c 1) ∧
        Q A ![kk v (c 0), kk v (c 1), c 2]
  have hQ' : UP.{u} fun A (c : Fin 4 → A) => Q A ![kk (c 3) (c 0), kk (c 3) (c 1), c 2] :=
    (hQ.subst (t := ![fun _ c => kk (c 3) (c 0), fun _ c => kk (c 3) (c 1), fun _ c => c 2])
      fun i => by
        have h1 : ∀ j : Fin 4, UT.{u} fun A (c : Fin 4 → A) => kk (c 3) (c j) := fun j => by
          unfold kk; prove_up
        fin_cases i
        · exact h1 0
        · exact h1 1
        · exact UT.var 2).congr fun A c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  have hS : UT.{u} S := .sep (by prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up) hQ')))
  let c : W := S ⟨W⟩ ![f, g, p]
  let w : W := sUnion (dom f) ∪ sUnion (dom g)
  have hc : ∀ v, v ∈ c ↔ v ⊆ w ∧ v ≼ᶜ omega ∧ v ∩ sUnion (dom f) ∈ dom f ∧
      v ∩ sUnion (dom g) ∈ dom g ∧ Q ⟨W⟩ ![kk v f, kk v g, p] := fun v => by
    have hd : DP fun d : Fin 1 → W => d 0 ≼ᶜ omega ∧ d 0 ∩ sUnion (dom f) ∈ dom f ∧
        d 0 ∩ sUnion (dom g) ∈ dom g ∧ Q ⟨W⟩ ![kk (d 0) f, kk (d 0) g, p] :=
      .and (by prove_def) (.and (by prove_def) (.and (by prove_def) ((hQ'.dp ⟨W⟩).fix
        (P := fun a x => Q ⟨W⟩ ![kk x (a 0), kk x (a 1), a 2]) ![f, g, p])))
    exact (mem_sep hd).trans (and_congr_left fun _ => mem_power)
  have hcM : c ∈ h.M := UT.mem_sub hS h.M ![f, g, p] fun i => by fin_cases i <;> assumption
  have hdM : ∀ {f}, f ∈ h.M → dom f ∈ h.M := fun hf =>
    UT.mem_sub (f := fun _ c => dom (c 0)) (by prove_up) h.M ![_] (by simpa using hf)
  have hwM : w ∈ h.M := Sub.union_mem (Sub.sUnion_mem (hdM hf)) (Sub.sUnion_mem (hdM hg))
  have hfw : sUnion (dom f) ⊆ w := fun z hz => mem_union.2 (.inl hz)
  have hgw : sUnion (dom g) ⊆ w := fun z hz => mem_union.2 (.inr hz)
  have hkk : ∀ {f x}, sUnion (dom f) ⊆ w → kk (x ∩ w) f = kk x f := fun hf => by
    rw [kk, inter_inter_of hf]; rfl
  have htr : h.m ∩ w ∈ c := (hc _).2 ⟨fun z hz => (mem_inter.1 hz).2,
    (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans h.ctbl, by
      rw [inter_inter_of hfw]; exact hfG.2.2, by rw [inter_inter_of hgw]; exact hgG.2.2, by
      rwa [hkk hfw, hkk hgw]⟩
  have hU : sUnion c = w := Sub.ext (Sub.sUnion_mem hcM) hwM fun z hz => ⟨fun h1 => by
    obtain ⟨v, hv, hzv⟩ := mem_sUnion.1 h1
    exact ((hc v).1 hv).1 z hzv, fun h1 => mem_sUnion.2 ⟨_, htr, mem_inter.2 ⟨(h.mem_m _).2 hz, h1⟩⟩⟩
  have hG : h.InG c := ⟨hcM, fun v hv => ((hc v).1 hv).2.1, by rwa [hU]⟩
  refine ⟨c, hG, hG.condQ_mem ?_, ⟨by rwa [hU], fun v hv => ((hc v).1 hv).2.2.1⟩,
    ⟨by rwa [hU], fun v hv => ((hc v).1 hv).2.2.2.1⟩, fun v hv => ((hc v).1 hv).2.2.2.2⟩
  exact isTrans_mem_Vs hδ (fun v hv => mem_power.2 ((hc v).1 hv).1)
    (power_mem_Vs hδ (union_mem_Vs hδ (sUnion_mem_Vs hδ hfδ) (sUnion_mem_Vs hδ hgδ)))

end Traces

/-! ### The generic filters -/

section Generic

theorem UP.isMaxAntichain_condQ : UP.{u} fun _ (c : Fin 2 → _) =>
    IsMaxAntichain (condQ (c 0)) (towerRel (condQ (c 0))) (c 1) := by unfold IsMaxAntichain; prove_up

/-- The collapse of the hull, as an embedding of `M` in the universe. Its range is the model `N` of the
paper. -/
noncomputable def emb : EndEmb h.M W := Sub.colEmb h.m h.mem_m

/-- The ordinal `l`, as an element of `M`. -/
def lM : h.M := ⟨l, h.l_mem⟩

/-- The condition `b`, as an element of `M`. -/
def bM : h.M := ⟨b, h.b_mem⟩

/-- The ordinal `α`, as an element of `M`. -/
def αM : h.M := ⟨α, h.α_mem⟩

theorem goodWd_iff {δ : h.M} : GoodWd h.lM h.bM δ ↔ GoodWd l b (δ : W) :=
  (UP.map_iff (P := fun _ c => GoodWd (c 0) (c 1) (c 2)) (by unfold GoodWd; prove_up) (Sub.inc h.M)
    ![h.lM, h.bM, δ]).symm

theorem mem_condQ_iff {a δ : h.M} : a ∈ condQ δ ↔ (a : W) ∈ condQ (δ : W) :=
  (UP.map_iff (P := fun _ c => c 0 ∈ condQ (c 1)) (by prove_up) (Sub.inc h.M) ![a, δ]).symm

theorem pr_iff {a c : h.M} : Pr a c ↔ Pr (a : W) c :=
  (UP.map_iff (P := fun _ c => Pr (c 0) (c 1)) (by prove_up) (Sub.inc h.M) ![a, c]).symm

theorem isLim_iff {δ : h.M} : IsLim δ ↔ IsLim (δ : W) :=
  (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) (Sub.inc h.M) ![δ]).symm

variable {h}

/-- Two conditions of the filter have a common refinement in the filter. -/
theorem InG.dir {a c δ : W} (hδ : IsLim δ) (ha : h.InG a) (hc : h.InG c) (haδ : a ∈ Vs δ) (hcδ : c ∈ Vs δ) :
    ∃ d, h.InG d ∧ d ∈ condQ δ ∧ Pr d a ∧ Pr d c := by
  have hd : ∀ {a : W}, dom (lam a fun x => x) = a := fun {a} => (isFn_lam a).dom_eq
  have hM : ∀ {a : W}, a ∈ h.M → (lam a fun x => x) ∈ h.M := fun ha =>
    UT.mem_sub (f := fun _ c => lam (c 0) fun x => x) (by prove_up) h.M ![_] (by simpa using ha)
  obtain ⟨d, h1, h2, h3, h4, -⟩ := exists_inG (h := h) (Q := fun _ _ => True) .true hδ (hM ha.1) (hM hc.1)
    Sub.empty_mem (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) trivial
  rw [hd] at h3 h4
  exact ⟨d, h1, h2, h3, h4⟩

variable (h)

/-- **The generic filters.** The filter `{a ∈ M ∩ ℚ_{<δ} : m ∩ ⋃a ∈ a}` is generic over `M`, for every
successor Woodin cardinal `δ < l` in `M` with `⋃b ∈ V_δ`: a dense set contains a maximal antichain,
which `m` captures. -/
def gen {δ : h.M} (hδ : IsLim δ) (hg : GoodWd l b (δ : W)) : Generic (towerQ δ hδ) where
  carrier := {a | (a : W) ∈ condQ (δ : W) ∧ h.InG a}
  mem_P ha := (h.mem_condQ_iff).2 ha.1
  up {p q} hp hpq := by
    obtain ⟨-, h1, h2⟩ := le_towerRel.1 hpq
    have h3 := h.mem_condQ_iff.1 h1
    exact ⟨h3, hp.2.up q.property (mem_condQ.1 h3).2.2 (h.pr_iff.1 h2)⟩
  dir {p q} hp hq := by
    obtain ⟨d, h1, h2, h3, h4⟩ := InG.dir (h.isLim_iff.1 hδ) hp.2 hq.2 (mem_condQ.1 hp.1).1
      (mem_condQ.1 hq.1).1
    have h5 := h.mem_condQ_iff (a := ⟨d, h1.1⟩) |>.2 h2
    exact ⟨⟨d, h1.1⟩, ⟨h2, h1⟩, le_towerRel.2 ⟨h5, h.mem_condQ_iff.2 hp.1, h.pr_iff.2 h3⟩,
      le_towerRel.2 ⟨h5, h.mem_condQ_iff.2 hq.1, h.pr_iff.2 h4⟩⟩
  meets D hD := by
    obtain ⟨A, hAD, hA⟩ := exists_isMaxAntichain (P := condQ δ) (R := towerRel (condQ δ))
      (D := D ∩ condQ δ) (fun z hz => (mem_inter.1 hz).2) (fun p hp => by
        obtain ⟨d, hd, h1⟩ := hD p hp
        exact ⟨d, mem_inter.2 ⟨hd, h1.1⟩, h1⟩) (towerQ δ hδ).isPoset
    obtain ⟨a, haM, haA, h1⟩ := h.capt δ A δ.property A.property hg
      ((UP.isMaxAntichain_condQ.map_iff (Sub.inc h.M) ![δ, A]).2 hA)
    have h2 := mem_inter.1 (hAD ⟨a, haM⟩ (Sub.coe_mem.1 haA))
    have h3 := h.mem_condQ_iff.1 h2.2
    exact ⟨⟨a, haM⟩, h2.1, h3, inG_of_condQ haM h3 h1⟩

theorem mem_gen {δ : h.M} (hδ : IsLim δ) (hg : GoodWd l b (δ : W)) {a : h.M} :
    a ∈ h.gen hδ hg ↔ (a : W) ∈ condQ (δ : W) ∧ h.InG a := Iff.rfl

/-- The image of the generic filter at `δ` under the collapse. -/
noncomputable def img (δ : W) : W :=
  repl (sep (h.m ∩ condQ δ) fun a => h.m ∩ sUnion a ∈ a) (col h.m)

theorem isImg_gen {δ : h.M} (hδ : IsLim δ) (hg : GoodWd l b (δ : W)) :
    IsImg h.emb (h.gen hδ hg) (h.img δ) := fun u => by
  rw [img, mem_repl]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_sep).1 ha
    obtain ⟨h3, h4⟩ := mem_inter.1 h1
    have h5 := (h.mem_m a).1 h3
    exact ⟨⟨a, h5⟩, ⟨h4, inG_of_condQ h5 h4 h2⟩, rfl⟩
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨a, (mem_sep).2 ⟨mem_inter.2 ⟨(h.mem_m _).2 a.property, h1⟩, h2.2.2⟩, rfl⟩

end Generic

/-! ### The reals of the hull -/

section Reals

theorem kVal_iff {c f n k : h.M} : KVal c f n k ↔ KVal (c : W) f n k :=
  (UP.map_iff (P := fun _ c => KVal (c 0) (c 1) (c 2) (c 3)) (by unfold KVal; prove_up) (Sub.inc h.M)
    ![c, f, n, k]).symm

/-- The collapse does not move the natural numbers. -/
theorem emb_nat {n : h.M} (hn : (n : W) ∈ (omega : W)) : h.emb n = n :=
  col_eq_self isOrd_omega.1 (fun _ hk => (h.mem_m _).2 (h.omega_sub hk)) (isOrd_omega.1 _ hn)

theorem mem_omega_iff {n : h.M} : n ∈ (omega : h.M) ↔ (n : W) ∈ (omega : W) :=
  (UP.map_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) (Sub.inc h.M) ![n]).symm

variable {h}

/-- A value of the real `f(m ∩ ⋃dom f)` is the value of `f(x)` for all elements `x` of a set in the
filter. -/
theorem app_kk_iff {f n k δ : W} (hδ : IsLim δ) (hf : f ∈ h.M) (hfG : h.InG (dom f))
    (hfδ : dom f ∈ Vs δ) (hn : n ∈ (omega : W)) (hk : k ∈ (omega : W)) :
    app (kk h.m f) n = k ↔ ∃ c, h.InG c ∧ c ∈ condQ δ ∧ KVal c f n k := by
  constructor
  · intro h1
    have hpM : opair n k ∈ h.M := Sub.opair_mem (h.omega_sub hn) (h.omega_sub hk)
    obtain ⟨c, h2, h3, h4, -, h5⟩ := exists_inG (h := h)
      (Q := fun _ c => app (c 0) (pfst (c 2)) = psnd (c 2)) (by prove_up) hδ hf hf hpM hfG hfG hfδ hfδ
      (show app (kk h.m f) (pfst (opair n k)) = psnd (opair n k) by rw [pfst_opair, psnd_opair]; exact h1)
    exact ⟨c, h2, h3, h4, fun x hx => by
      have h6 : app (kk x f) (pfst (opair n k)) = psnd (opair n k) := h5 x hx
      rwa [pfst_opair, psnd_opair] at h6⟩
  · rintro ⟨c, h1, -, h2, h3⟩
    have := h3 _ h1.2.2
    rwa [kk_inter h2] at this

/-- A real `f(m ∩ ⋃dom f)`, for a function `f ∈ M` with domain in `ℚ_{<δ}`, belongs to the extension of
the collapse of `M` by the generic filter at `δ`. -/
theorem inExt_kk {f : W} {δ : h.M} (hδ : IsLim δ) (hg : GoodWd l b (δ : W)) (hf : f ∈ h.M)
    (hfG : h.InG (dom f)) (hfδ : dom f ∈ condQ (δ : W)) (hR : kk h.m f ∈ Rl W) :
    InExt h.emb (h.img δ) (kk h.m f) := by
  have hI := h.isImg_gen hδ hg
  let f' : h.M := ⟨f, hf⟩
  obtain ⟨t, ht, ht'⟩ : ∃ t : h.M, (∀ n k c : h.M, opair (opair n k) c ∈ t ↔
      ((n ∈ (omega : h.M) ∧ k ∈ (omega : h.M)) ∧ c ∈ condQ δ) ∧ KVal c f' n k) ∧
        t ⊆ prod (prod omega omega) (condQ δ) := by
    have hd : DP fun d : Fin 1 → h.M => KVal (psnd (d 0)) f' (pfst (pfst (d 0))) (psnd (pfst (d 0))) := by
      unfold KVal; prove_def
    refine ⟨sep (prod (prod omega omega) (condQ δ)) fun z =>
      KVal (psnd z) f' (pfst (pfst z)) (psnd (pfst z)), fun n k c => ?_, fun z hz => ((mem_sep hd).1 hz).1⟩
    rw [mem_sep hd, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]
  suffices h1 : kk h.m f = ev (h.img δ) (selN (h.emb t)) by rw [h1]; exact inExt_selN _ _
  have hfδ' := (mem_condQ.1 hfδ).1
  have hδ' := h.isLim_iff.1 hδ
  have hR' := mem_Rl.1 hR
  refine SetModel.ext fun u => ?_
  rw [mem_ev_selN]
  constructor
  · intro hu
    obtain ⟨n, hn, rfl⟩ := (hR'.mem_iff).1 hu
    have hk := hR'.app_mem hn
    obtain ⟨c, hc, hcδ, h2⟩ := (app_kk_iff hδ' hf hfG hfδ' hn hk).1 rfl
    let n' : h.M := ⟨n, h.omega_sub hn⟩
    let k' : h.M := ⟨_, h.omega_sub hk⟩
    let c' : h.M := ⟨c, hc.1⟩
    have h3 : opair (opair n' k') c' ∈ t := (ht n' k' c').2
      ⟨⟨⟨h.mem_omega_iff.2 hn, h.mem_omega_iff.2 hk⟩, h.mem_condQ_iff.2 hcδ⟩, h.kVal_iff.2 h2⟩
    refine ⟨h.emb c', hI.mem_iff.2 ⟨hcδ, hc⟩, ?_⟩
    have h4 := h.emb.mem_iff.2 h3
    rwa [h.emb.map_opair, h.emb.map_opair, h.emb_nat (n := n') hn, h.emb_nat (n := k') hk] at h4
  · rintro ⟨p, hp, h2⟩
    obtain ⟨w, c, h3, rfl, rfl⟩ := h.emb.opair_mem.1 h2
    obtain ⟨w', c'', hw', -, h4⟩ := mem_prod.1 (ht' _ h3)
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
    obtain ⟨n, k, hn, hk, rfl⟩ := mem_prod.1 hw'
    have h5 := ((ht n k c).1 h3).2
    have hn' := h.mem_omega_iff.1 hn
    have hk' := h.mem_omega_iff.1 hk
    have hc := (h.mem_gen hδ hg).1 (hI.mem_iff.1 hp)
    have h7 := (h.kVal_iff (c := c) (f := f') (n := n) (k := k)).1 h5
    have h6 := (app_kk_iff hδ' hf hfG hfδ' hn' hk').2 ⟨c, hc.2, hc.1, h7⟩
    rw [h.emb.map_opair, h.emb_nat hn', h.emb_nat hk', ← h6]
    exact hR'.opair_app_mem hn'

/-- Every real of the extension of the collapse of `M` by the generic filter at `δ` is
`f(m ∩ ⋃dom f)` for a function `f ∈ M` with reals as values and domain in the filter: the generic ultrapower
of `M` by the filter contains the reals of the extension. -/
theorem exists_kk_eq [Countable W] {x : W} {δ : h.M} (hδ : IsLim δ) (hg : GoodWd l b (δ : W))
    (hx : x ∈ Rl W) (h1 : InExt h.emb (h.img δ) x) :
    ∃ f, f ∈ h.M ∧ f ∈ fnS (condQ (δ : W)) (Rl W) ∧ h.InG (dom f) ∧ x = kk h.m f := by
  have hI := h.isImg_gen hδ hg
  let J := h.gen hδ hg
  obtain ⟨y, rfl⟩ := hI.inExt_iff.1 h1
  have hδs : HasStrongEmb δ := (h.goodWd_iff.2 hg).isWoodin.hasStrongEmb
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hδ hδs
  let K := J.uf (.countable hδ)
  have hy : y ∈ Rl J.Ext := mem_Rl.2 (hI.emb.isReal_iff.1 (mem_Rl.1 hx))
  rw [← hπ.j_Rl hδs] at hy
  obtain ⟨a, rfl⟩ := hπ.trans _ _ hy
  obtain ⟨f, rfl, hf⟩ := TowerUF.exists_cls_eq K ((hπ.mem_iff _ _).1 hy)
  have hfJ : dom f.val ∈ J := f.dm_mem
  have hd : ((dom f.val : h.M) : W) = dom (f.val : W) :=
    UT.map_eq (f := fun _ c => dom (c 0)) (by prove_up) (Sub.inc h.M) ![f.val]
  have hfn : f.val ∈ fnS (condQ δ) (Rl h.M) := mem_fnS.2 ⟨J.mem_P hfJ, f.isFn, hf⟩
  have hfn' : (f.val : W) ∈ fnS (condQ (δ : W)) (Rl W) :=
    (UP.map_iff (P := fun _ c => c 0 ∈ fnS (condQ (c 1)) (Rl _)) (by prove_up) (Sub.inc h.M)
      ![f.val, δ]).2 hfn
  obtain ⟨hfδ, hfG⟩ := (h.mem_gen hδ hg).1 hfJ
  rw [hd] at hfδ hfG
  have hδ' := h.isLim_iff.1 hδ
  refine ⟨f.val, f.val.property, hfn', hfG, ?_⟩
  have hkR : kk h.m (f.val : W) ∈ Rl W := (mem_fnS.1 hfn').2.2 _ hfG.2.2
  refine (mem_Rl.1 hx).ext (mem_Rl.1 hkR) fun n hn => ?_
  have hk := (mem_Rl.1 hx).app_mem hn
  refine ((app_kk_iff hδ' f.val.property hfG (mem_condQ.1 hfδ).1 hn hk).2 ?_).symm
  let n' : h.M := ⟨n, h.omega_sub hn⟩
  let k' : h.M := ⟨_, h.omega_sub hk⟩
  have hn' := h.mem_omega_iff (n := n') |>.2 hn
  have hk' := h.mem_omega_iff (n := k') |>.2 hk
  have h2 : app (K.cls f) (K.j n') = K.j k' := by
    refine hπ.emb.eq_iff.1 (hI.emb.eq_iff.1 ?_)
    rw [hπ.emb.map_app, hI.emb.map_app]
    change app (hI.emb (π (K.cls f))) (hI.emb (π (K.j n'))) = hI.emb (π (K.j k'))
    rw [hπ.j_omega hn', hπ.j_omega hk', hI.emb_chk, hI.emb_chk, h.emb_nat (n := n') hn,
      h.emb_nat (n := k') hk]
  obtain ⟨c, hc, h3⟩ := (TowerUF.app_cls_iff K).1 h2
  have hc' := (h.mem_gen hδ hg).1 hc
  have h4 := (h.kVal_iff (c := c) (f := f.val) (n := n') (k := k')).1 h3
  exact ⟨c, hc'.2, hc'.1, h4⟩

end Reals

end TowerHull

end DerivedModel
