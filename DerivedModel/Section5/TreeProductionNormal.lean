module

public import DerivedModel.Section3.ClosureTrees
public import DerivedModel.Section5.TreeProductionLift
public import DerivedModel.Section6.Homogeneous

/-!
# Trees for all posets with conditions in `H_κ`

* `exists_tree_eq`: every set of reals is the projection of a tree.
* `chkEmb_surjective_of_finite`: a finite poset adds no set.
* `GoodTrees φ a κ Y Z T U`: the trees `T` and `U` project to `{x : φ(x, a)}` and to its complement
  in the universe and in all generic extensions by posets with conditions in `H_κ`.
* `exists_goodTrees_of_le_omega`: there are such trees for `κ ≤ ω`.
* `GoodTrees.of_small`: for `κ > ω` it is enough to consider the posets that belong to `H_κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Tree

variable [IsZF V]

/-- **Every set of reals is the projection of a tree**, whose branches are constant. -/
theorem exists_tree_eq {S : V} (hS : S ⊆ Rl V) : ∃ T, IsTreeOn T S ∧ proj T S = S := by
  let c : V → V := fun x => lam omega fun _ => x
  have hc : ∀ {x}, x ∈ S → IsFunc (c x) omega S := fun {x} hx =>
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hx
  have hca : ∀ {x k}, k ∈ (omega : V) → app (c x) k = x := fun {x k} hk => app_lam hk
  have hxf : ∀ {x}, x ∈ S → IsFunc x omega omega := fun {x} hx => mem_Rl.1 (hS x hx)
  let T : V := repl (prod S omega) fun z =>
    opair (rst (pfst z) (psnd z)) (rst (lam omega fun _ => pfst z) (psnd z))
  have hT : ∀ z, z ∈ T ↔ ∃ x n, x ∈ S ∧ n ∈ (omega : V) ∧ z = opair (rst x n) (rst (c x) n) := by
    intro z
    rw [mem_repl]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, n, hx, hn, rfl⟩ := mem_prod.1 hw
      exact ⟨x, n, hx, hn, by simp [c]⟩
    · rintro ⟨x, n, hx, hn, rfl⟩
      exact ⟨opair x n, opair_mem_prod.2 ⟨hx, hn⟩, by simp [c]⟩
  refine ⟨T, ⟨fun z hz => ?_, fun s t m hst hm => ?_⟩, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨x, n, hx, hn, rfl⟩ := (hT z).1 hz
    exact ⟨n, hn, _, _, (hxf hx).rst (mem_omega_subset hn), (hc hx).rst (mem_omega_subset hn), rfl⟩
  · obtain ⟨x, n, hx, hn, h1⟩ := (hT _).1 hst
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    refine (hT _).2 ⟨x, n ∩ m, hx, ?_, by rw [rst_rst_inter, rst_rst_inter]⟩
    rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h | h
    · rwa [show n ∩ m = n from SetModel.ext fun z => by
        rw [mem_inter]; exact and_iff_left_of_imp ((isOrd_of_mem_omega hm).1 n h z)]
    · rwa [show n ∩ m = m from SetModel.ext fun z => by
        rw [mem_inter]; exact and_iff_right_of_imp (h z)]
  · obtain ⟨hxω, y, hy, h1⟩ := mem_proj.1 hx
    have h2 : ∀ k, k ∈ (omega : V) → app x k = app (app y ∅) k ∧ app y ∅ ∈ S := fun k hk => by
      have hk' := succ_mem_omega hk
      have hs := mem_omega_subset hk'
      obtain ⟨w, j, hw, hj, h3⟩ := (hT _).1 (h1 _ hk')
      obtain ⟨h4, h5⟩ := opair_inj.1 h3
      have h6 : succ k = j := by
        rw [← (hxω.rst hs).dom_eq, h4, ((hxf hw).rst (mem_omega_subset hj)).dom_eq]
      subst h6
      have h0 : ∅ ∈ succ k := empty_mem_succ hk
      have h7 : app y ∅ = w := by
        rw [← hy.app_rst hs h0, h5, (hc hw).app_rst hs h0, hca empty_mem_omega]
      have hkk : k ∈ succ k := mem_succ.2 (.inr rfl)
      rw [h7]
      exact ⟨by rw [← hxω.app_rst hs hkk, h4, (hxf hw).app_rst hs hkk], hw⟩
    have h3 := (h2 ∅ empty_mem_omega).2
    rwa [IsFunc.ext hxω.isFn (hxf h3).isFn fun k hk => (h2 k hk).1]
  · exact mem_proj.2 ⟨hxf hx, c x, hc hx, fun n hn => (hT _).2 ⟨x, n, hx, hn, rfl⟩⟩

end Tree

section Finite

variable [IsZFC V] {ℙ : ForcingNotion V}

/-- **A finite poset adds no set.** -/
theorem chkEmb_surjective_of_finite (G : Generic ℙ) (hP : SizeLt ℙ.P omega) :
    Function.Surjective G.chkEmb := by
  have hPf : ℙ.P ∈ fins ℙ.P := (mem_fins_or_omega_leC ℙ.P).resolve_right fun h =>
    isCard_omega.sizeLt_iff.1 hP h
  have hg : G.gen ⊆ G.chkEmb ℙ.P := fun w hw => by
    obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
    exact G.chkEmb.mem_iff.2 (G.mem_P hp)
  have hgf : G.gen ∈ fins G.gen :=
    mem_fins_of_subset (fins_of_subset (X := G.chkEmb ℙ.P)
      (by rw [← G.chkEmb.map_fins]; exact G.chkEmb.mem_iff.2 hPf) hg) (Subset.refl _)
  -- a least element of the filter
  have h1 : ∃ p, p ∈ G.gen ∧ ∀ q, q ∈ G.gen → Le (G.chkEmb ℙ.P) (G.chkEmb ℙ.R) p q := by
    refine fins_induction (X := G.gen) (P := fun s => ∃ p, p ∈ G.gen ∧
      ∀ q, q ∈ s → Le (G.chkEmb ℙ.P) (G.chkEmb ℙ.R) p q) ?_ (fun s x _ hx ⟨p, hp, h1⟩ => ?_) hgf
    · obtain ⟨p, hp⟩ := G.exists_mem
      exact ⟨G.chkEmb p, G.chk_mem_gen.2 hp, fun q hq => (notMem_empty q hq).elim⟩
    · obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
      obtain ⟨x, hx', rfl⟩ := G.mem_gen.1 hx
      obtain ⟨r, hr, h2, h3⟩ := G.dir hp' hx'
      refine ⟨G.chkEmb r, G.chk_mem_gen.2 hr, fun q hq => ?_⟩
      rcases mem_union.1 hq with hq | hq
      · exact (G.chkEmb.isPoset_iff.2 ℙ.isPoset).trans (G.chkEmb.le_iff.2 h2) (h1 q hq)
      · rw [mem_upair, or_self] at hq
        exact hq ▸ G.chkEmb.le_iff.2 h3
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
  have h2 : G.gen = G.chkEmb (sep ℙ.P fun q => Le ℙ.P ℙ.R p q) := SetModel.ext fun w => by
    rw [G.chkEmb.mem_map]
    constructor
    · intro hw
      obtain ⟨q, hq, rfl⟩ := G.mem_gen.1 hw
      exact ⟨q, (mem_sep).2 ⟨G.mem_P hq, G.chkEmb.le_iff.1 (h1 _ hw)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact G.chk_mem_gen.2 (G.up hp' ((mem_sep).1 hq).2)
  intro y
  obtain ⟨a, rfl⟩ := G.val_surjective y
  exact ⟨ev (sep ℙ.P fun q => Le ℙ.P ℙ.R p q) a, by rw [G.chkEmb.map_ev, ← h2, G.ev_gen]⟩

end Finite

/-! ### Trees for all posets with conditions in `H_κ` -/

section Good

/-- The trees `T` and `U` project to `{x : φ(x, a)}` and to its complement. -/
def ProjTo [IsZF V] (φ : L.BoundedFormula Empty 2) (a Y Z T U : V) : Prop :=
  ∀ x, x ∈ Rl V → (x ∈ proj T Y ↔ HoldsAt φ x a) ∧ (x ∈ proj U Z ↔ ¬ HoldsAt φ x a)

@[defnu] theorem UP.projTo (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃)
    (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => ProjTo φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.ProjTo; prove_up

variable [IsZFC V] {φ : L.BoundedFormula Empty 2} {a κ Y Z T U : V}

/-- The trees `T` on `ω × Y` and `U` on `ω × Z` project to `{x : φ(x, a)}` and to its complement in the
universe and in all generic extensions by posets with conditions in `H_κ`. -/
structure GoodTrees (φ : L.BoundedFormula Empty 2) (a κ Y Z T U : V) : Prop where
  left : IsTreeOn T Y
  right : IsTreeOn U Z
  proj : ProjTo φ a Y Z T U
  generic : ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → ∀ G : Generic ℙ,
    ProjTo φ (G.chkEmb a) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U)

/-- An isomorphism over the universe preserves the projections of the trees. -/
theorem ProjTo.equiv {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (e : A ≃[L] B)
    {a Y Z T U : A} : ProjTo φ (e a) (e Y) (e Z) (e T) (e U) ↔ ProjTo φ a Y Z T U :=
  UP.iff_equiv (P := fun _ c => ProjTo φ (c 0) (c 1) (c 2) (c 3) (c 4)) (by prove_up) e ![a, Y, Z, T, U]

/-- **Trees for `κ ≤ ω`**: the posets with conditions in `H_κ` are finite. -/
theorem exists_goodTrees_of_le_omega (hκ : IsCard κ) (hκω : omega ∉ κ)
    (φ : L.BoundedFormula Empty 2) (a : V) : ∃ Y Z T U, GoodTrees φ a κ Y Z T U := by
  have hS : ∀ x, x ∈ sep (Rl V) (fun x => HoldsAt φ x a) ↔ x ∈ Rl V ∧ HoldsAt φ x a :=
    fun x => mem_sep
  have hS' : ∀ x, x ∈ sep (Rl V) (fun x => ¬ HoldsAt φ x a) ↔ x ∈ Rl V ∧ ¬ HoldsAt φ x a :=
    fun x => mem_sep
  obtain ⟨T, hT, h1⟩ := exists_tree_eq fun x hx => ((hS x).1 hx).1
  obtain ⟨U, hU, h2⟩ := exists_tree_eq fun x hx => ((hS' x).1 hx).1
  have h3 : ProjTo φ a _ _ T U := fun x hx => by
    rw [h1, h2, hS, hS']; exact ⟨and_iff_right hx, and_iff_right hx⟩
  refine ⟨_, _, T, U, hT, hU, h3, fun ℙ hP G => ?_⟩
  have hP' : SizeLt ℙ.P omega := by
    obtain ⟨α, hα, h4⟩ := hP
    have h5 : κ ⊆ omega := (hκ.1.mem_or_subset isOrd_omega).elim (isOrd_omega.1 κ)
      fun h => ((isOrd_omega.subset_iff hκ.1).1 h).elim (fun h => (hκω h).elim) fun h => h ▸ Subset.refl _
    exact ⟨α, h5 α hα, (leC_of_subset (subset_tc _)).trans h4⟩
  exact (ProjTo.equiv (equivOfMem (Equiv.ofBijective G.chkEmb
    ⟨G.chkEmb.inj, chkEmb_surjective_of_finite G hP'⟩) fun x y => G.chkEmb.mem_iff)).2 h3

/-- The union of two sets is not larger than an infinite ordinal, if the sets are not larger. -/
theorem union_leC_ord {A B β : V} (hβ : IsOrd β) (hω : omega ⊆ β) (hA : A ≼ᶜ β) (hB : B ≼ᶜ β) :
    A ∪ B ≼ᶜ β := by
  have h1 : bigU (upair A B) (fun x => x) ≼ᶜ prod (upair A B) β := bigU_leC (.var _) fun x hx => by
    rcases mem_upair.1 hx with rfl | rfl <;> assumption
  have h2 : upair A B ≼ᶜ β :=
    ((leC_of_subset fun z hz => by simpa using hz).trans
      (union_leC_omega (singleton_leC_omega A) (singleton_leC_omega B))).trans (leC_of_subset hω)
  refine (leC_of_subset fun z hz => ?_).trans (h1.trans ((prod_leC h2 (.refl _)).trans
    (square_leC_ord hβ hω)))
  rw [mem_bigU]
  exact (mem_union.1 hz).elim (fun h => ⟨A, by simp, h⟩) fun h => ⟨B, by simp, h⟩

/-- For `κ > ω`, the relations on an element of `H_κ` belong to `H_κ`. -/
theorem inHk_of_subset_prod {P R : V} (hκ : IsCard κ) (hκω : omega ∈ κ) (hP : InHk κ P)
    (hR : R ⊆ prod P P) : InHk κ R := by
  obtain ⟨α, hα, h1⟩ := hP
  have hβ : IsOrd (α ∪ omega) := (hκ.1.mem hα).union isOrd_omega
  have hω : omega ⊆ α ∪ omega := fun z hz => mem_union.2 (.inr hz)
  refine ⟨α ∪ omega, hκ.1.union_mem hα hκω, ?_⟩
  have h2 : tc P ≼ᶜ α ∪ omega := h1.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz))
  have h3 : prod (tc P) (tc P) ≼ᶜ α ∪ omega := (prod_leC h2 h2).trans (square_leC_ord hβ hω)
  let Q : V := repl (prod (tc P) (tc P)) fun z => upair (pfst z) (psnd z)
  have hQ : Q ≼ᶜ α ∪ omega := (repl_leC_of_leC_ord hβ h3).trans h3
  have hQm : ∀ {u v}, u ∈ tc P → v ∈ tc P → upair u v ∈ Q := fun {u v} hu hv =>
    (mem_repl).2 ⟨opair u v, opair_mem_prod.2 ⟨hu, hv⟩, by simp⟩
  have hX : IsTrans (tc P ∪ (Q ∪ prod (tc P) (tc P))) := fun z hz w hw => by
    rcases mem_union.1 hz with hz | hz
    · exact mem_union.2 (.inl (isTrans_tc P z hz w hw))
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hz
      obtain ⟨u, v, hu, hv, rfl⟩ := mem_prod.1 ht
      rw [pfst_opair, psnd_opair] at hw
      rcases mem_upair.1 hw with rfl | rfl
      · exact mem_union.2 (.inl hu)
      · exact mem_union.2 (.inl hv)
    · obtain ⟨u, v, hu, hv, rfl⟩ := mem_prod.1 hz
      rcases mem_upair.1 hw with rfl | rfl
      · exact mem_union.2 (.inr (mem_union.2 (.inl (hQm hu hu))))
      · exact mem_union.2 (.inr (mem_union.2 (.inl (hQm hu hv))))
  refine (leC_of_subset (tc_subset hX fun z hz => ?_)).trans
    (union_leC_ord hβ hω h2 (union_leC_ord hβ hω hQ h3))
  obtain ⟨u, v, hu, hv, rfl⟩ := mem_prod.1 (hR z hz)
  exact mem_union.2 (.inr (mem_union.2 (.inr (opair_mem_prod.2
    ⟨subset_tc P u hu, subset_tc P v hv⟩))))

/-- For `κ > ω`, trees for the posets that belong to `H_κ` project correctly in the universe and in the
extensions by all posets with conditions in `H_κ`. -/
theorem GoodTrees.of_small (hκ : IsCard κ) (hκω : omega ∈ κ) (hT : IsTreeOn T Y) (hU : IsTreeOn U Z)
    (h : ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → InHk κ ℙ.R → ∀ G : Generic ℙ,
      ProjTo φ (G.chkEmb a) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U)) :
    GoodTrees φ a κ Y Z T U := by
  have h1 : ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → ∀ G : Generic ℙ,
      ProjTo φ (G.chkEmb a) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U) := fun ℙ hP G => by
    have hle : ∀ {p q}, Le ℙ.P (ℙ.R ∩ prod ℙ.P ℙ.P) p q ↔ Le ℙ.P ℙ.R p q := fun {p q} =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (mem_inter.1 h3).1⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, mem_inter.2 ⟨h3, opair_mem_prod.2 ⟨h1, h2⟩⟩⟩⟩
    let ℙ' : ForcingNotion V := ⟨ℙ.P, ℙ.R ∩ prod ℙ.P ℙ.P, ℙ.isPoset.1,
      fun p hp => hle.2 (ℙ.isPoset.refl hp),
        fun p q r h1 h2 => hle.2 (ℙ.isPoset.trans (hle.1 h1) (hle.1 h2))⟩
    let G' : Generic ℙ' := {
      carrier := G.carrier
      mem_P := G.mem_P
      up := fun hp hpq => G.up hp (hle.1 hpq)
      dir := fun hp hq =>
        let ⟨r, hr, h1, h2⟩ := G.dir hp hq
        ⟨r, hr, hle.2 h1, hle.2 h2⟩
      meets := fun D hD => G.meets D fun p hp =>
        let ⟨d, hd, h1⟩ := hD p hp
        ⟨d, hd, hle.1 h1⟩ }
    obtain ⟨e, he⟩ := exists_equiv_of_isImg (G := G) (G' := G') (s := G.gen) (t := G'.gen)
      (fun u => G.mem_gen) (fun u => G'.mem_gen)
    have h2 := h ℙ' hP (inHk_of_subset_prod hκ hκω hP fun z hz => (mem_inter.1 hz).2) G'
    have h3 := (ProjTo.equiv (φ := φ) e).2 h2
    rwa [he, he, he, he, he] at h3
  refine ⟨hT, hU, ?_, h1⟩
  obtain ⟨ℙ, G, e, hP, he⟩ := exists_trivial_generic (V := V)
  have h2 := h1 ℙ ⟨omega, hκω, by
    rw [hP]
    exact leC_of_subset (tc_subset isOrd_omega.1 fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ empty_mem_omega)⟩ G
  have h3 := (ProjTo.equiv (φ := φ) e).2 h2
  rwa [he, he, he, he, he] at h3

end Good

end DerivedModel
