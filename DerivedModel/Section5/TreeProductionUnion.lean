module

public import DerivedModel.Section5.TreeProductionReflect
public import SetModel.UniversallyBaire.SystemTrees

/-!
# Direct sums of trees

* `unionT I S`: the direct sum of the trees `S(κ)` on `ω × Y(κ)`, for `κ ∈ I`. It is the union of
  the copies of the trees `S(κ)` on `ω × ({κ} × Y(κ))`, a tree on `ω × unionY I Y`.
  `mem_proj_unionT`: its projection is contained in the union of the projections.
  `EndEmb.mem_proj_unionT`: in every end extension it contains the projections of the trees `S(κ)`.
* `exists_unionTrees`: trees `T_κ` and `U_κ` that project to `{x : φ(x, a)}` and to its complement
  in the extensions by posets in `H_κ`, for `κ ∈ I`, give such trees for all `κ ∈ I` at once.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Union

variable {V : Type u} [L.Structure V] [IsZF V] {I S Y κ t n m x : V}

/-- The sequence of the pairs `⟨κ, t(i)⟩`. -/
noncomputable def tagS (κ t : V) : V := lam (dom t) fun i => opair κ (app t i)

@[defn] protected theorem DT.tagS {k : ℕ} {f g : (Fin k → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => tagS (f c) (g c) := by unfold DerivedModel.tagS; prove_def

/-- The direct sum of the trees `S(κ)`, for `κ ∈ I`: the union of their copies on the sets
`{κ} × Y(κ)`. -/
noncomputable def unionT (I S : V) : V :=
  bigU I fun κ => repl (app S κ) fun w => opair (pfst w) (tagS κ (psnd w))

/-- The disjoint union of the sets `Y(κ)`, for `κ ∈ I`. -/
noncomputable def unionY (I Y : V) : V := bigU I fun κ => prod (upair κ κ) (app Y κ)

theorem opair_mem_unionY {y : V} (hκ : κ ∈ I) (hy : y ∈ app Y κ) : opair κ y ∈ unionY I Y :=
  (mem_bigU).2 ⟨κ, hκ, opair_mem_prod.2 ⟨by simp, hy⟩⟩

theorem isFunc_tagS {A : V} (hκ : κ ∈ I) (ht : IsFunc t A (app Y κ)) :
    IsFunc (tagS κ t) A (unionY I Y) := by
  rw [tagS, ht.dom_eq]
  exact (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact opair_mem_unionY hκ (ht.app_mem hi)

theorem app_tagS {A B i : V} (ht : IsFunc t A B) (hi : i ∈ A) : app (tagS κ t) i = opair κ (app t i) := by
  rw [tagS, ht.dom_eq, app_lam hi]

theorem rst_tagS {A B : V} (ht : IsFunc t A B) (hm : m ⊆ A) : rst (tagS κ t) m = tagS κ (rst t m) := by
  rw [tagS, tagS, ht.dom_eq, (ht.rst hm).dom_eq, rst_lam (by prove_def) hm]
  exact (isFn_lam _).ext (isFn_lam _) fun i hi => by rw [app_lam hi, app_lam hi, ht.app_rst hm hi]

theorem mem_unionT {z : V} : z ∈ unionT I S ↔ ∃ κ, κ ∈ I ∧ ∃ w, w ∈ app S κ ∧
    z = opair (pfst w) (tagS κ (psnd w)) := by
  rw [unionT, mem_bigU]
  exact exists_congr fun κ => and_congr_right fun _ => by rw [mem_repl]

theorem isTreeOn_unionT (h : ∀ κ, κ ∈ I → IsTreeOn (app S κ) (app Y κ)) :
    IsTreeOn (unionT I S) (unionY I Y) := by
  refine ⟨fun z hz => ?_, fun s t m hz hm => ?_⟩
  · obtain ⟨κ, hκ, w, hw, rfl⟩ := mem_unionT.1 hz
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := (h κ hκ).1 w hw
    exact ⟨n, hn, s, tagS κ t, hs, isFunc_tagS hκ ht, by simp⟩
  · obtain ⟨κ, hκ, w, hw, h1⟩ := mem_unionT.1 hz
    obtain ⟨n, hn, s', t', hs, ht, rfl⟩ := (h κ hκ).1 w hw
    rw [pfst_opair, psnd_opair] at h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    refine mem_unionT.2 ⟨κ, hκ, _, (h κ hκ).2 _ _ m hw hm, ?_⟩
    rw [pfst_opair, psnd_opair]
    refine congrArg _ ?_
    rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn) with h2 | h2
    · exact rst_tagS ht ((isOrd_of_mem_omega hn).1 _ h2)
    · have h3 : ∀ {f B : V}, IsFunc f n B → rst f m = f := fun hf => SetModel.ext fun p =>
        ⟨fun hp => rst_subset p hp, fun hp => by
          obtain ⟨i, y, hi, -, rfl⟩ := mem_prod.1 (hf.1 p hp)
          exact opair_mem_rst.2 ⟨hp, h2 i hi⟩⟩
      rw [h3 ht, h3 (isFunc_tagS hκ ht)]

/-- A real in the projection of the direct sum is in the projection of one of the trees. -/
theorem mem_proj_unionT (h : ∀ κ, κ ∈ I → IsTreeOn (app S κ) (app Y κ))
    (hx : x ∈ proj (unionT I S) (unionY I Y)) : ∃ κ, κ ∈ I ∧ x ∈ proj (app S κ) (app Y κ) := by
  obtain ⟨hxω, b, hb, hbr⟩ := mem_proj.1 hx
  -- the nodes of positive length are in the tree of the first element of the branch
  have key : ∀ n, n ∈ (omega : V) → ∅ ∈ n → pfst (app b ∅) ∈ I ∧ ∃ t,
      IsFunc t n (app Y (pfst (app b ∅))) ∧ opair (rst x n) t ∈ app S (pfst (app b ∅)) ∧
        rst b n = tagS (pfst (app b ∅)) t := fun n hn h0 => by
    obtain ⟨κ, hκ, w, hw, h1⟩ := mem_unionT.1 (hbr n hn)
    obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := (h κ hκ).1 w hw
    rw [pfst_opair, psnd_opair] at h1
    obtain ⟨rfl, h2⟩ := opair_inj.1 h1
    have hnω := mem_omega_subset hn
    obtain rfl : n = m := (hxω.rst hnω).dom_eq.symm.trans hs.dom_eq
    have h3 : app b ∅ = opair κ (app t ∅) := by
      rw [← hb.app_rst hnω h0, h2, app_tagS ht h0]
    rw [h3, pfst_opair]
    exact ⟨hκ, t, ht, hw, h2⟩
  have h01 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
  have hκ := (key _ (succ_mem_omega empty_mem_omega) h01).1
  generalize hκe : pfst (app b ∅) = κ at key hκ
  have hc : ∀ i, i ∈ (omega : V) → app b i = opair κ (psnd (app b i)) ∧ psnd (app b i) ∈ app Y κ :=
      fun i hi => by
    have hi' := succ_mem_omega hi
    obtain ⟨-, t, ht, -, h1⟩ := key _ hi' (empty_mem_succ hi)
    have h2 : i ∈ succ i := mem_succ.2 (.inr rfl)
    rw [← hb.app_rst (mem_omega_subset hi') h2, h1, app_tagS ht h2, psnd_opair]
    exact ⟨rfl, ht.app_mem h2⟩
  have hbf : IsFunc (lam omega fun i => psnd (app b i)) omega (app Y κ) :=
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact (hc i hi).2
  have hpos : ∀ n, n ∈ (omega : V) → ∅ ∈ n →
      opair (rst x n) (rst (lam omega fun i => psnd (app b i)) n) ∈ app S κ := fun n hn h0 => by
    obtain ⟨-, t, ht, h1, h2⟩ := key n hn h0
    have hnω := mem_omega_subset hn
    rwa [show rst (lam omega fun i => psnd (app b i)) n = t from
      (hbf.rst hnω).isFn.ext ht.isFn fun i hi => by
        rw [hbf.app_rst hnω hi, app_lam (hnω i hi), ← hb.app_rst hnω hi, h2, app_tagS ht hi, psnd_opair] ]
  refine ⟨κ, hκ, mem_proj.2 ⟨hxω, _, hbf, fun n hn => ?_⟩⟩
  rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
  · have h1 := (h κ hκ).2 _ _ ∅ (hpos _ (succ_mem_omega empty_mem_omega) h01) hn
    rwa [rst_rst fun z hz => (notMem_empty z hz).elim, rst_rst fun z hz => (notMem_empty z hz).elim] at h1
  · exact hpos _ hn (empty_mem_succ hk)

/-- In an end extension, the projection of the direct sum contains the projections of the trees. -/
theorem _root_.SetModel.EndEmb.mem_proj_unionT {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb V U)
    (h : ∀ κ, κ ∈ I → IsTreeOn (app S κ) (app Y κ)) (hκ : κ ∈ I) {x : U}
    (hx : x ∈ proj (e (app S κ)) (e (app Y κ))) : x ∈ proj (e (unionT I S)) (e (unionY I Y)) := by
  obtain ⟨hxω, b, hb, hbr⟩ := mem_proj.1 hx
  have h1 : ∀ i, i ∈ (omega : U) → opair (e κ) (app b i) ∈ e (unionY I Y) := fun i hi => by
    obtain ⟨y, hy, h2⟩ := e.mem_map.1 (hb.app_mem hi)
    rw [h2, ← e.map_opair]; exact e.mem_iff.2 (opair_mem_unionY hκ hy)
  refine mem_proj.2 ⟨hxω, tagS (e κ) b, ?_, fun n hn => ?_⟩
  · rw [tagS, hb.dom_eq]
    exact (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact h1 i hi
  rw [rst_tagS hb (mem_omega_subset hn)]
  obtain ⟨w, hw, h2⟩ := e.mem_map.1 (hbr n hn)
  obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := (h κ hκ).1 w hw
  rw [e.map_opair] at h2
  obtain ⟨h3, h4⟩ := opair_inj.1 h2
  have h5 : e (tagS κ t) = tagS (e κ) (e t) := by
    rw [tagS, tagS, e.map_lam (F' := fun i => opair (e κ) (app (e t) i)) fun w _ => by simp, e.map_dom]
  rw [h3, h4, ← h5, ← e.map_opair]
  exact e.mem_iff.2 (mem_unionT.2 ⟨κ, hκ, _, hw, by simp⟩)

end Union

section Trees

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {n : ℕ} {φ : L.BoundedFormula Empty 2}
  {a I : V}

/-- The property of the codes of trees is definable. -/
theorem dp_codeGood (hφ : IsSigmaF n φ) (a : V) : DP fun c : Fin 2 → V => CodeGood φ a (c 0) (c 1) := by
  obtain ⟨Q, hQ, h1⟩ := exists_sf_goodTrees.{u} hφ
  refine (((UP.of_sf hQ).dp ⟨V⟩).subst (t := fun i c => (![c 0, a, c 1] : Fin 3 → V) i) fun i => by
    fin_cases i
    exacts [.var 0, .const a, .var 1]).congr fun c => ?_
  rw [← h1]
  exact iff_of_eq (congrArg₂ (Q ⟨V⟩) (funext fun i => by fin_cases i <;> rfl) rfl)

/-- **One pair of trees for many cardinals.** Let `T_κ` and `U_κ`, for `κ ∈ I`, be trees that
project to `{x : φ(x, a)}` and to its complement in the universe and in the extensions by posets
with conditions in `H_κ`. The direct sum `T` of the trees `T_κ` and the direct sum `U` of the trees
`U_κ` have this property for all `κ ∈ I`: if `φ(x, a)` holds, then `x ∈ p[T_κ] ⊆ p[T]`, if
`¬ φ(x, a)` holds, then `x ∈ p[U_κ] ⊆ p[U]`, and the projections of `T` and `U` are disjoint in the
universe, so they are disjoint in the extensions. -/
theorem exists_unionTrees (hφ : IsSigmaF n φ) (h : ∀ κ, κ ∈ I → ∃ Y Z T U, GoodTrees φ a κ Y Z T U) :
    ∃ Y Z T U, IsTreeOn T Y ∧ IsTreeOn U Z ∧ ∀ κ, κ ∈ I → ∀ ℙ : ForcingNotion V, InHk κ ℙ.P →
      ∀ G : Generic ℙ, ProjTo φ (G.chkEmb a) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U) := by
  have hdp : ∀ {k : ℕ} {f g : (Fin k → V) → V}, DT f → DT g → DP fun c => CodeGood φ a (f c) (g c) :=
    fun hf hg => DP.comp₂ (P := fun x y => CodeGood φ a x y) (dp_codeGood hφ a) hf hg
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun κ c => IsTreeOn (pfst (psnd (psnd c))) (pfst c) ∧
      IsTreeOn (psnd (psnd (psnd c))) (pfst (psnd c)) ∧ CodeGood φ a κ c) I fun κ hκ => by
    obtain ⟨Y, Z, T, U, h1⟩ := h κ hκ
    refine ⟨opair Y (opair Z (opair T U)), ?_, ?_, ?_, ?_⟩
    · simpa using h1.left
    · simpa using h1.right
    · simpa using h1.proj
    · simpa using h1.generic
  let ST : V := lam I fun κ => pfst (psnd (psnd (app C κ)))
  let SU : V := lam I fun κ => psnd (psnd (psnd (app C κ)))
  let YT : V := lam I fun κ => pfst (app C κ)
  let YU : V := lam I fun κ => pfst (psnd (app C κ))
  have hST : ∀ {κ}, κ ∈ I → app ST κ = pfst (psnd (psnd (app C κ))) := fun hκ => app_lam hκ
  have hSU : ∀ {κ}, κ ∈ I → app SU κ = psnd (psnd (psnd (app C κ))) := fun hκ => app_lam hκ
  have hYT : ∀ {κ}, κ ∈ I → app YT κ = pfst (app C κ) := fun hκ => app_lam hκ
  have hYU : ∀ {κ}, κ ∈ I → app YU κ = pfst (psnd (app C κ)) := fun hκ => app_lam hκ
  have hT : ∀ κ, κ ∈ I → IsTreeOn (app ST κ) (app YT κ) := fun κ hκ => by
    rw [hST hκ, hYT hκ]; exact (hC κ hκ).1
  have hU : ∀ κ, κ ∈ I → IsTreeOn (app SU κ) (app YU κ) := fun κ hκ => by
    rw [hSU hκ, hYU hκ]; exact (hC κ hκ).2.1
  have hT' := isTreeOn_unionT hT
  have hU' := isTreeOn_unionT hU
  refine ⟨_, _, _, _, hT', hU', fun κ hκ ℙ hP G x hx => ?_⟩
  -- the projections are disjoint
  have hd : x ∈ proj (G.chkEmb (unionT I ST)) (G.chkEmb (unionY I YT)) →
      x ∉ proj (G.chkEmb (unionT I SU)) (G.chkEmb (unionY I YU)) := fun h1 h2 => by
    obtain ⟨y, h3, h4⟩ := (MS.exists_mem_proj_iff G.chkEmb hT' hU').1 ⟨x, h1, h2⟩
    obtain ⟨α, hα, h5⟩ := mem_proj_unionT hT h3
    obtain ⟨β, hβ, h6⟩ := mem_proj_unionT hU h4
    rw [hST hα, hYT hα] at h5
    rw [hSU hβ, hYU hβ] at h6
    have hy : y ∈ Rl V := mem_Rl.2 (mem_proj.1 h5).1
    exact ((hC β hβ).2.2.1 y hy).2.1 h6 (((hC α hα).2.2.1 y hy).1.1 h5)
  obtain ⟨h1, h2⟩ := (hC κ hκ).2.2.2 ℙ hP G x hx
  have h3 : HoldsAt φ x (G.chkEmb a) → x ∈ proj (G.chkEmb (unionT I ST)) (G.chkEmb (unionY I YT)) :=
    fun h => G.chkEmb.mem_proj_unionT hT hκ (by rw [hST hκ, hYT hκ]; exact h1.2 h)
  have h4 : ¬ HoldsAt φ x (G.chkEmb a) → x ∈ proj (G.chkEmb (unionT I SU)) (G.chkEmb (unionY I YU)) :=
    fun h => G.chkEmb.mem_proj_unionT hU hκ (by rw [hSU hκ, hYU hκ]; exact h2.2 h)
  exact ⟨⟨fun h => by_contra fun h' => hd h (h4 h'), h3⟩, ⟨fun h h' => hd (h3 h') h, h4⟩⟩

end Trees

end DerivedModel
