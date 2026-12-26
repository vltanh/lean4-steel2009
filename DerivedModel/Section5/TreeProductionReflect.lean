module

public import DerivedModel.Section5.TreeProductionClub
public import DerivedModel.Section5.TreeProductionNormal
public import DerivedModel.Section5.TreeProductionSigma12

/-!
# The trees of Lemma 5.1 reflect into `M`

* `CodeGood φ a κ c`: the trees with the code `c` project to `{x : φ(x, a)}` and to its complement,
  in the universe and in the generic extensions by posets with conditions in `H_κ`. For a `Σ_n`
  formula `φ` this property is `Σ_{n+4}` (`exists_sf_goodTrees`), so such trees reflect into `M`
  (`exists_codeGood_mem`).
* `SetGen.exists_forces`: a formula that is true in `N[g]` is forced by a condition in `g`.
* `SetGen.transfer`: a `Σ₁` consequence of a formula in the extensions of the universe passes to the
  extensions of the collapse of a hull.
* `SigmaElem.exists_isBranch`: the pointwise image of a branch is a branch of the image of the tree.
* `correct_of_elemSub`: every countable `X ≺ M` with `κ`, `σ⁻¹(a)` and the trees is generically
  correct.
* `exists_clubCorrect_of_trees`: if there are such trees, then there are club many countable `X ⊆ M`
  such that `σ''X` is generically correct.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

section Complexity

/-- The trees `T` on `ω × Y` and `U` on `ω × Z` with the code `c = ⟨Y, ⟨Z, ⟨T, U⟩⟩⟩` are not correct
at the real `x`: the set `{x : φ(x, a)}` is not the projection of `T`, or its complement is not that
of `U`. -/
def TreesFail {V : Type u} [L.Structure V] [IsZF V] (φ : L.BoundedFormula Empty 2) (x a c : V) : Prop :=
  IsFunc x omega omega ∧
    ((((∃ b, IsBranch (pfst (psnd (psnd c))) (pfst c) x b) ∧ ¬ HoldsAt φ x a) ∨
      ((¬ ∃ b, IsBranch (pfst (psnd (psnd c))) (pfst c) x b) ∧ HoldsAt φ x a)) ∨
    (((∃ b, IsBranch (psnd (psnd (psnd c))) (pfst (psnd c)) x b) ∧ HoldsAt φ x a) ∨
      ((¬ ∃ b, IsBranch (psnd (psnd (psnd c))) (pfst (psnd c)) x b) ∧ ¬ HoldsAt φ x a)))

/-- The code `c` of two trees is correct for `φ` and `a`: the trees project to the set of the reals
with `φ(x, a)` and to its complement, in the universe and in all generic extensions by posets with
conditions in `H_κ`. -/
def CodeGood {V : Type u} [L.Structure V] [IsZFC V] (φ : L.BoundedFormula Empty 2) (a κ c : V) : Prop :=
  ProjTo φ a (pfst c) (pfst (psnd c)) (pfst (psnd (psnd c))) (psnd (psnd (psnd c))) ∧
    ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → ∀ G : Generic ℙ, ProjTo φ (G.chkEmb a)
      (G.chkEmb (pfst c)) (G.chkEmb (pfst (psnd c))) (G.chkEmb (pfst (psnd (psnd c))))
        (G.chkEmb (psnd (psnd (psnd c))))

/-- The trees with the code `c` project to the set of the reals with `φ(x, a)` and to its
complement. -/
theorem forall_not_treesFail_iff {V : Type u} [L.Structure V] [IsZF V] {φ : L.BoundedFormula Empty 2}
    {a c : V} : (∀ x, ¬ TreesFail φ x a c) ↔ ProjTo φ a (pfst c) (pfst (psnd c)) (pfst (psnd (psnd c)))
      (psnd (psnd (psnd c))) := by
  refine forall_congr' fun x => ?_
  unfold TreesFail
  simp only [mem_proj, mem_Rl]
  tauto

variable {m n k : ℕ}

theorem d1_isBranch : D1 fun (A : ZModel.{u}) (c : Fin 4 → A) => IsBranch (c 0) (c 1) (c 2) (c 3) := by
  unfold IsBranch; prove_s1

/-- The class of the formula for the failure of the trees at a real, for a `Σ_n` formula `φ`. -/
theorem sf_treesFail {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ) :
    SF (n + 2) fun (A : ZModel.{u}) (c : Fin 3 → A) => TreesFail φ (c 0) (c 1) (c 2) := by
  have h1 : SF n fun (A : ZModel.{u}) (c : Fin 3 → A) => HoldsAt φ (c 0) (c 1) :=
    (hφ.rename ![0, 1]).congr fun A c => iff_of_eq (congrArg (φ.Realize Empty.elim)
      (show (![c 0, c 1] : Fin 2 → A) = c ∘ ![0, 1] by funext i; fin_cases i <;> rfl))
  have h2 : SF 1 fun (A : ZModel.{u}) (c : Fin 3 → A) =>
      ∃ b, IsBranch (pfst (psnd (psnd (c 2)))) (pfst (c 2)) (c 0) b := by
    refine SF.ex (P := fun A (c : Fin 3 → A) b =>
      IsBranch (pfst (psnd (psnd (c 2)))) (pfst (c 2)) (c 0) b) (.of_s1 (D1.pos ?_))
    exact D1.comp d1_isBranch (θ := ![fun _ c => SetModel.pfst (SetModel.psnd (SetModel.psnd (c 2))),
      fun _ c => SetModel.pfst (c 2), fun _ c => c 0, fun _ c => c 3]) fun i => by
        fin_cases i
        exacts [DerivedModel.S1T.pfst (DerivedModel.S1T.psnd (DerivedModel.S1T.psnd (.var 2))),
          DerivedModel.S1T.pfst (.var 2), .var 0, .var 3]
  have h3 : SF 1 fun (A : ZModel.{u}) (c : Fin 3 → A) =>
      ∃ b, IsBranch (psnd (psnd (psnd (c 2)))) (pfst (psnd (c 2))) (c 0) b := by
    refine SF.ex (P := fun A (c : Fin 3 → A) b =>
      IsBranch (psnd (psnd (psnd (c 2)))) (pfst (psnd (c 2))) (c 0) b) (.of_s1 (D1.pos ?_))
    exact D1.comp d1_isBranch (θ := ![fun _ c => SetModel.psnd (SetModel.psnd (SetModel.psnd (c 2))),
      fun _ c => SetModel.pfst (SetModel.psnd (c 2)), fun _ c => c 0, fun _ c => c 3]) fun i => by
        fin_cases i
        exacts [DerivedModel.S1T.psnd (DerivedModel.S1T.psnd (DerivedModel.S1T.psnd (.var 2))),
          DerivedModel.S1T.pfst (DerivedModel.S1T.psnd (.var 2)), .var 0, .var 3]
  have h4 : SF 1 fun (A : ZModel.{u}) (c : Fin 3 → A) => IsFunc (c 0) omega omega :=
    .of_s1 (D1.pos (by prove_s1))
  exact .and (h4.mono (by omega)) (.or
    (.or (.and (h2.mono (by omega)) (h1.not.mono (by omega)))
      (.and (h2.not.mono (by omega)) (h1.mono (by omega))))
    (.or (.and (h3.mono (by omega)) (h1.mono (by omega)))
      (.and (h3.not.mono (by omega)) (h1.not.mono (by omega)))))

/-- **The complexity of the property of the trees.** For a `Σ_n` formula `φ`, one `Σ_{n+4}` formula
expresses that the trees with the code `c` project to the set of the reals with `φ(x, a)` and to its
complement, in the universe and in all generic extensions by posets with conditions in `H_κ`. -/
theorem exists_sf_goodTrees {φ : L.BoundedFormula Empty 2} (hφ : IsSigmaF n φ) :
    ∃ Q : ∀ A : ZModel.{u}, (Fin 2 → A) → A → Prop,
      (SF (n + 4) fun A (c : Fin 3 → A) => Q A (Fin.init c) (c (Fin.last _))) ∧
      ∀ (A : Type u) [L.Structure A] [Countable A] [IsZFC A] (κ a c : A),
        Q ⟨A⟩ ![κ, a] c ↔ CodeGood φ a κ c := by
  obtain ⟨θ, hθ, h1⟩ := sf_treesFail.{u} hφ
  obtain ⟨Q, hQ, h2, -⟩ := exists_strF.{u} hθ
  -- a condition of a small poset forces the failure
  let B : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop := fun A c => ∃ P R p τ a' c', IsPoset P R ∧
    InHk (c 0) P ∧ a' = chk (c 1) ∧ c' = chk (c 2) ∧ Q A P R p ![τ, a', c']
  have hB : SF (n + 3) B := by
    refine SF.ex (P := fun A (c : Fin 3 → A) P => ∃ R p τ a' c', IsPoset P R ∧
      InHk (c 0) P ∧ a' = chk (c 1) ∧ c' = chk (c 2) ∧ Q A P R p ![τ, a', c']) <|
      SF.ex (P := fun A (c : Fin 4 → A) R => ∃ p τ a' c', IsPoset (c 3) R ∧
        InHk (c 0) (c 3) ∧ a' = chk (c 1) ∧ c' = chk (c 2) ∧ Q A (c 3) R p ![τ, a', c']) <|
      SF.ex (P := fun A (c : Fin 5 → A) p => ∃ τ a' c', IsPoset (c 3) (c 4) ∧
        InHk (c 0) (c 3) ∧ a' = chk (c 1) ∧ c' = chk (c 2) ∧ Q A (c 3) (c 4) p ![τ, a', c']) <|
      SF.ex (P := fun A (c : Fin 6 → A) τ => ∃ a' c', IsPoset (c 3) (c 4) ∧
        InHk (c 0) (c 3) ∧ a' = chk (c 1) ∧ c' = chk (c 2) ∧ Q A (c 3) (c 4) (c 5) ![τ, a', c']) <|
      SF.ex (P := fun A (c : Fin 7 → A) a' => ∃ c', IsPoset (c 3) (c 4) ∧
        InHk (c 0) (c 3) ∧ a' = chk (c 1) ∧ c' = chk (c 2) ∧ Q A (c 3) (c 4) (c 5) ![c 6, a', c']) <|
      SF.ex (P := fun A (c : Fin 8 → A) c' => IsPoset (c 3) (c 4) ∧
        InHk (c 0) (c 3) ∧ c 7 = chk (c 1) ∧ c' = chk (c 2) ∧ Q A (c 3) (c 4) (c 5) ![c 6, c 7, c']) ?_
    have h3 : D1 fun (A : ZModel.{u}) (c : Fin 9 → A) => IsPoset (c 3) (c 4) ∧ c 7 = chk (c 1) ∧
        c 8 = chk (c 2) := by prove_s1
    have h4 : S1 fun (A : ZModel.{u}) (c : Fin 9 → A) => InHk (c 0) (c 3) := by
      refine (S1.ex (P := fun A (c : Fin 9 → A) α => ∃ f, α ∈ c 0 ∧ IsInj f (tc (c 3)) α)
        (S1.ex (P := fun A (c : Fin 10 → A) f => c 9 ∈ c 0 ∧ IsInj f (tc (c 3)) (c 9))
          (D1.pos (by prove_s1)))).congr fun A c => ?_
      exact exists_congr fun α => ⟨fun ⟨h1, f, h2⟩ => ⟨f, h1, h2⟩, fun ⟨f, h1, h2⟩ => ⟨h1, f, h2⟩⟩
    have h5 : SF (n + 3) fun (A : ZModel.{u}) (c : Fin 9 → A) =>
        Q A (c 3) (c 4) (c 5) ![c 6, c 7, c 8] := (h2.rename ![3, 4, 5, 6, 7, 8]).congr fun A c => by
      refine iff_of_eq (congrArg _ ?_)
      funext i; fin_cases i <;> rfl
    exact (((SF.of_s1 h3.pos).mono (by omega)).and (((SF.of_s1 h4).mono (by omega)).and h5)).congr
      fun A c => ⟨fun ⟨a1, a2, a3, a4, a5⟩ => ⟨⟨a1, a3, a4⟩, a2, a5⟩,
        fun ⟨⟨a1, a3, a4⟩, a2, a5⟩ => ⟨a1, a2, a3, a4, a5⟩⟩
  have hC : SF (n + 2) fun (A : ZModel.{u}) (c : Fin 3 → A) => ∃ x, TreesFail φ x (c 1) (c 2) :=
    SF.ex (P := fun A (c : Fin 3 → A) x => TreesFail φ x (c 1) (c 2))
      ((sf_treesFail.{u} hφ).rename ![3, 1, 2])
  refine ⟨fun A c d => ¬ (∃ x, TreesFail φ x (c 1) d) ∧ ¬ B A ![c 0, c 1, d],
    ((hC.not.mono (by omega)).and hB.not).congr fun A c => ?_, fun A _ _ _ κ a c => ?_⟩
  · refine and_congr Iff.rfl (not_congr (iff_of_eq (congrArg _ ?_)))
    funext i; fin_cases i <;> rfl
  · refine and_congr (not_exists.trans forall_not_treesFail_iff) ?_
    have hv : ∀ {ℙ : ForcingNotion A} (G : Generic ℙ) (τ : A),
        θ.Realize Empty.elim (fun i => G.val (![τ, chk a, chk c] i)) ↔
        TreesFail φ (G.val τ) (G.chkEmb a) (G.chkEmb c) := fun G τ => by
      refine Iff.trans (iff_of_eq (congrArg _ ?_)) (h1 ⟨G.Ext⟩ ![G.val τ, G.chkEmb a, G.chkEmb c]).symm
      funext i; fin_cases i <;> rfl
    have hs : ∀ {ℙ : ForcingNotion A} (G : Generic ℙ), (∀ x, ¬ TreesFail φ x (G.chkEmb a) (G.chkEmb c)) ↔
        ProjTo φ (G.chkEmb a) (G.chkEmb (pfst c)) (G.chkEmb (pfst (psnd c)))
          (G.chkEmb (pfst (psnd (psnd c)))) (G.chkEmb (psnd (psnd (psnd c)))) := fun G => by
      rw [forall_not_treesFail_iff]
      simp only [EndEmb.map_pfst, EndEmb.map_psnd]
    constructor
    · intro h3 ℙ hP G
      refine (hs G).1 fun x hx => h3 ?_
      obtain ⟨τ, rfl⟩ := G.val_surjective x
      obtain ⟨p, -, hp⟩ := (hQ.truth (A := ⟨A⟩) G _).1 ((hv G τ).2 hx)
      exact ⟨ℙ.P, ℙ.R, p, τ, _, _, ℙ.isPoset, hP, rfl, rfl, hp⟩
    · rintro h3 ⟨P, R, p, τ, a', c', hPR, hP, rfl, rfl, hp⟩
      obtain ⟨G, hG⟩ := exists_generic ⟨P, R, hPR⟩ (hQ.mem hp)
      exact (hs G).2 (h3 ⟨P, R, hPR⟩ hP G) _
        ((hv G τ).1 ((hQ.truth (A := ⟨A⟩) G _).2 ⟨p, hG, hp⟩))

end Complexity

section Reflect

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {n : ℕ} {κ M σ a b c : V}
  {φ : L.BoundedFormula Empty 2}

/-- **The trees reflect into `M`.** The property of the trees is `Σ_{n+4}` for a `Σ_n` formula, and
`σ` is `Σ_{n+5}`-elementary. So if there are trees as in (2) of Lemma 5.1, then the images under `σ`
of some trees in `M` have this property. -/
theorem exists_codeGood_mem (h : HullEmb n κ M σ) (hφ : IsSigmaF n φ) (hb : b ∈ M) (hba : app σ b = a)
    (hT : CodeGood φ a κ c) : ∃ d, d ∈ M ∧ CodeGood φ a κ (app σ d) := by
  obtain ⟨Q, hQ, h1⟩ := exists_sf_goodTrees.{u} hφ
  have h2 : (fun i => app σ ((![κ, b] : Fin 2 → V) i)) = ![κ, a] := by
    funext i; fin_cases i
    exacts [h.app_κ, hba]
  obtain ⟨d, hd, h3⟩ := h.elem.sf_ex (k := n + 3) (c := ![κ, b]) hQ (by omega)
    (fun i => by fin_cases i; exacts [h.mem, hb]) ⟨c, by rw [h2]; exact (h1 V κ a c).2 hT⟩
  exact ⟨d, hd, (h1 V κ a _).1 (h2 ▸ h3)⟩

/-- The property of the trees is first order. -/
theorem CodeGood.map_iff {W : Type u} [L.Structure W] [Countable W] [IsZFC W] (e : V ↪ₑ[L] W)
    (hφ : IsSigmaF n φ) : CodeGood φ (e a) (e κ) (e c) ↔ CodeGood φ a κ c := by
  obtain ⟨Q, hQ, h1⟩ := exists_sf_goodTrees.{u} hφ
  rw [← h1, ← h1]
  exact (UP.map_iff (P := fun _ c => Q _ ![c 0, c 1] (c 2)) ((UP.of_sf hQ).congr fun A c =>
    iff_of_eq (congrArg₂ (Q A) (funext fun i => by fin_cases i <;> rfl) rfl)) e ![κ, a, c])

end Reflect

/-! ### Elementary subsets and their collapses -/

section Elementary

variable {V : Type u} [L.Structure V] [IsZFC V] {X M : V}

theorem ElemSub.isExt (h : ElemSub X M) (hM : IsTrans M) : IsExt X := by
  have h1 : ∀ x y, x ∈ X → y ∈ X → (∀ z, z ∈ X → z ∈ x → z ∈ y) → x ⊆ y := fun x y hx hy h2 z hz => by
    have h3 := h.2 (∀' ((Term.var (Sum.inr 2) ∈' Term.var (Sum.inr 0)) ⟹
      (Term.var (Sum.inr 2) ∈' Term.var (Sum.inr 1))) : L.BoundedFormula Empty 2) ![x, y]
        fun i => by fin_cases i <;> assumption
    exact h3.1 (fun z hz => h2 z hz) z (hM x (h.1 x hx) z hz) hz
  exact fun x y hx hy h2 => SetModel.ext fun z => ⟨h1 x y hx hy (fun z hz => (h2 z hz).1) z,
    h1 y x hy hx (fun z hz => (h2 z hz).2) z⟩

/-- The collapse is an isomorphism. -/
theorem rIn_col_iff (hX : IsExt X) {k : ℕ} (φ : L.BoundedFormula Empty k) {c : Fin k → V}
    (hc : ∀ i, c i ∈ X) : RIn (repl X (col X)) φ (fun i => col X (c i)) ↔ RIn X φ c := by
  have hm : ∀ x : setSub X, col X x ∈ repl X (col X) := fun x => (mem_repl).2 ⟨x, x.property, rfl⟩
  let f : setSub X ≃ setSub (repl X (col X)) := Equiv.ofBijective (fun x => ⟨col X x, hm x⟩)
    ⟨fun x y h => Subtype.ext (hX.col_inj x.property y.property (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x, hx, h⟩ := (mem_repl).1 y.property
        exact ⟨⟨x, hx⟩, Subtype.ext h.symm⟩⟩
  let e : setSub X ≃[L] setSub (repl X (col X)) := equivOfMem f fun x y => by
    rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
    exact hX.col_mem_iff x.property
  have h1 := rIn_iff φ fun i => (⟨c i, hc i⟩ : setSub X)
  have h2 := rIn_iff φ fun i => e ⟨c i, hc i⟩
  refine h2.trans (Iff.trans ?_ h1.symm)
  have h3 := StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := fun i => (⟨c i, hc i⟩ : setSub X))
  exact (iff_of_eq (congrArg (fun v => φ.Realize v _) (funext fun i => i.elim))).trans h3

end Elementary

section Transfer

/-- A `Σ₁` relation is given by a formula of the hierarchy that passes from transitive sets to the
universe. -/
theorem _root_.SetModel.S1.exists_sigmaF {l : ℕ} {P : ∀ A : ZModel.{u}, (Fin l → A) → Prop} (h : S1 P) :
    ∃ ψ : L.BoundedFormula Empty l, IsSigmaF 1 ψ ∧ (∀ A c, P A c ↔ ψ.Realize Empty.elim c) ∧
      ∀ (A : ZModel.{u}) (N : A) (c : Fin l → A), IsTrans N → (∀ i, c i ∈ N) → RIn N ψ c → P A c := by
  obtain ⟨φ, hφ, h1, h2, -⟩ := h.exists_rIn
  obtain ⟨ψ, hψ, h3⟩ := IsSigma1.exists_isSigmaF.{u} hφ
  exact ⟨ψ, hψ, fun A c => (h1 A c).trans (h3 A c), fun A N c hN hc h4 =>
    h2 A N c hN hc ((h3.rIn hc).2 h4)⟩

variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ} {N j P R g : V}

/-- If the extension of `N` satisfies a formula, then a condition in `g` whose image forces it. -/
theorem SetGen.exists_forces (h : SetGen m N j P R g) {k l : ℕ} (hk : k + 3 ≤ m)
    {ψ : L.BoundedFormula Empty l} (hψ : IsSigmaF k ψ) {v : Fin l → V} (hv : ∀ i, v i ∈ N)
    (H : RIn (repl N (ev g)) ψ fun i => ev g (v i)) : ∃ p, p ∈ g ∧
      ∀ G : Generic (⟨app j P, app j R, h.isPoset_image (by omega)⟩ : ForcingNotion V), app j p ∈ G →
        ψ.Realize Empty.elim fun i => G.val (app j (v i)) := by
  obtain ⟨Q, hQ, -, h1⟩ := exists_strF.{u} hψ
  obtain ⟨p, hp, h2⟩ := (h1 (A := ⟨V⟩) (h.of_le hk) v hv).1 H
  exact ⟨p, hp, fun G hG => (hQ.truth (A := ⟨V⟩) G _).2 ⟨_, hG, h2⟩⟩

/-- **Transfer.** Let `N` be the collapse of a hull, with the embedding `j : N → V`, and let `x` be
a real of `N[g]` with `N[g] ⊨ ψ[x, d]`. If the generic extensions of `V` by the image of the poset
satisfy `ψ(y, j(d)) → E(y, j(e))` for all reals `y`, for a `Σ₁` relation `E`, then `E(x, e)`
holds. -/
theorem SetGen.transfer [Countable V] (h : SetGen m N j P R g) {k : ℕ} (hk : k + 3 ≤ m) (hm : 5 ≤ m)
    {ψ : L.BoundedFormula Empty 2} (hψ : IsSigmaF k ψ)
    {E : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop} (hE : S1 E) {x d e : V} (hx : x ∈ repl N (ev g))
    (hxR : x ∈ Rl V) (hd : d ∈ N) (he : e ∈ N) (H : RIn (repl N (ev g)) ψ ![x, d])
    (HE : ∀ (G : Generic (⟨app j P, app j R, h.isPoset_image (by omega)⟩ : ForcingNotion V))
      (y : G.Ext), y ∈ Rl G.Ext → ψ.Realize Empty.elim ![y, G.chkEmb (app j d)] →
        E ⟨G.Ext⟩ ![y, G.chkEmb (app j e)]) : E ⟨V⟩ ![x, e] := by
  by_contra hn
  obtain ⟨τ, hτ, rfl⟩ := (mem_repl).1 hx
  obtain ⟨χ, hχ, h1, h2⟩ := hE.exists_sigmaF
  have hreal : S1 fun (A : ZModel.{u}) (c : Fin 1 → A) => ¬ IsFunc (c 0) omega omega :=
    D1.neg (by prove_s1)
  obtain ⟨ρ, hρ, h3, h4⟩ := hreal.exists_sigmaF
  have hT := h.isTrans_ext (by omega)
  have hchk : ∀ {z}, z ∈ N → chk z ∈ N ∧ app j (chk z) = chk (app j z) := fun {z} hz => by
    have h5 := h.elem.s1t (by omega) h.trans (f := fun _ c => SetModel.chk (c 0))
      (DerivedModel.S1T.chk (.var 0)) (c := ![z]) fun i => by fin_cases i; exact hz
    exact h5
  have hv : ∀ {z}, z ∈ N → (fun i => ev g ((![τ, chk z] : Fin 2 → V) i)) = ![ev g τ, z] := fun hz => by
    funext i; fin_cases i
    · rfl
    · exact ev_chk _ _
  have hvN : ∀ {z}, z ∈ N → ∀ i, (![τ, chk z] : Fin 2 → V) i ∈ N := fun hz i => by
    fin_cases i
    exacts [hτ, (hchk hz).1]
  have hzx : ∀ {z}, z ∈ N → z ∈ repl N (ev g) := fun {z} hz =>
    (mem_repl).2 ⟨chk z, (hchk hz).1, (ev_chk _ _).symm⟩
  obtain ⟨p₁, hp₁, h5⟩ := h.exists_forces hk hψ (hvN hd) (by rw [hv hd]; exact H)
  obtain ⟨p₂, hp₂, h6⟩ := h.exists_forces (k := 2) (by omega) (IsSigmaF.neg hχ) (hvN he) (by
    rw [hv he]
    exact fun h7 => hn (h2 ⟨V⟩ _ _ hT (fun i => by
      fin_cases i
      exacts [hx, hzx he]) h7))
  obtain ⟨p₃, hp₃, h7⟩ := h.exists_forces (k := 2) (by omega) (IsSigmaF.neg hρ) (v := ![τ])
    (fun i => by fin_cases i; exact hτ) (fun h8 => h4 ⟨V⟩ _ _ hT (fun i => by
      fin_cases i; exact hx) h8 (mem_Rl.1 hxR))
  obtain ⟨q, hq, hq₁, hq₂⟩ := h.dir hp₁ hp₂
  obtain ⟨r, hr, hr₁, hr₂⟩ := h.dir hq hp₃
  have hr₃ := h.poset.trans hr₁ hq₁
  have hr₄ := h.poset.trans hr₁ hq₂
  obtain ⟨G, hG⟩ := exists_generic (⟨app j P, app j R, h.isPoset_image (by omega)⟩ : ForcingNotion V)
    (h.mem_image (by omega) (h.mem_P hr))
  have hup : ∀ {p}, p ∈ g → Le P R r p → app j p ∈ G := fun hp h8 =>
    G.up hG ((h.le_iff (by omega) (h.mem_P hr) (h.mem_P hp)).2 h8)
  have hvG : ∀ {z}, z ∈ N → (fun i => G.val (app j ((![τ, chk z] : Fin 2 → V) i))) =
      ![G.val (app j τ), G.chkEmb (app j z)] := fun hz => by
    funext i; fin_cases i
    · rfl
    · exact congrArg G.val (hchk hz).2
  have h8 := h5 G (hup hp₁ hr₃)
  have h9 := h6 G (hup hp₂ hr₄)
  have h10 := h7 G (hup hp₃ hr₂)
  rw [hvG hd] at h8
  rw [hvG he] at h9
  refine BoundedFormula.realize_not.1 h9 ((h1 ⟨G.Ext⟩ _).1 (HE G _ ?_ h8))
  by_contra h11
  refine BoundedFormula.realize_not.1 h10 ((h3 ⟨G.Ext⟩ _).1 ?_)
  exact fun h12 => h11 (mem_Rl.2 h12)

/-- **The pointwise image of a branch** of a tree in a transitive set is a branch of the image of
the tree. -/
theorem SigmaElem.exists_isBranch (h : SigmaElem m N j) (hm : 1 ≤ m) (hN : IsTrans N) {S Y x b : V}
    (hS : S ∈ N) (hY : Y ∈ N) (hx : IsFunc x omega omega) (hb : IsBranch S Y x b) :
    ∃ b', IsBranch (app j S) (app j Y) x b' := by
  -- the embedding fixes the natural numbers
  have h0 : ∀ k, k ∈ (omega : V) → k ∈ N ∧ app j k = k := fun k hk => by
    refine omega_induction (P := fun k => k ∈ N ∧ app j k = k) (by prove_def) ?_ (fun k _ ih => ?_) hk
    · have h1 := h.s1t hm hN (f := fun _ (_ : Fin 0 → _) => ∅) .empty (c := ![]) fun i => i.elim0
      exact h1
    · have h1 := h.s1t hm hN (f := fun _ c => SetModel.succ (c 0)) (.succ (.var 0)) (c := ![k])
        fun i => by fin_cases i; exact ih.1
      refine ⟨h1.1, h1.2.trans ?_⟩
      change succ (app j k) = succ k
      rw [ih.2]
  have happ : ∀ {u i}, u ∈ N → i ∈ (omega : V) → app (app j u) i = app j (app u i) := fun {u i} hu hi => by
    have h1 := (h.s1t hm hN (f := fun _ c => SetModel.app (c 0) (c 1)) (.app (.var 0) (.var 1))
      (c := ![u, i]) fun k => by
        fin_cases k
        exacts [hu, (h0 i hi).1]).2
    change app j (app u i) = app (app j u) (app j i) at h1
    rw [h1, (h0 i hi).2]
  have hω : (omega : V) ∈ N ∧ app j omega = omega :=
    h.s1t hm hN (f := fun _ (_ : Fin 0 → _) => omega) .omega (c := ![]) fun i => i.elim0
  have hfun : ∀ {u k A}, u ∈ N → k ∈ (omega : V) → A ∈ N → IsFunc u k A → IsFunc (app j u) k (app j A) :=
    fun {u k A} hu hk hA h1 => by
      have h2 := (h.d1 hm hN (P := fun A (c : Fin 3 → A) => IsFunc (c 0) (c 1) (c 2)) (by prove_s1)
        (c := ![u, k, A]) fun i => by
          fin_cases i
          exacts [hu, (h0 k hk).1, hA]).2 h1
      change IsFunc (app j u) (app j k) (app j A) at h2
      rwa [(h0 k hk).2] at h2
  have hmem : ∀ {u v}, u ∈ N → v ∈ N → u ∈ v → app j u ∈ app j v := fun hu hv h1 =>
    (h.d1 hm hN (P := fun A (c : Fin 2 → A) => c 0 ∈ c 1) (by prove_s1) (c := ![_, _]) fun i => by
      fin_cases i
      exacts [hu, hv]).2 h1
  obtain ⟨hb1, hb2⟩ := hb
  have hb' : ∀ {k}, k ∈ (omega : V) → app (lam omega fun k => app j (app b k)) k = app j (app b k) :=
    fun hk => app_lam hk
  have hbf : IsFunc (lam omega fun k => app j (app b k)) omega (app j Y) :=
    (isFn_lam _).isFunc fun k hk => by
      rw [hb' hk]; exact hmem (hN _ hY _ (hb1.app_mem hk)) hY (hb1.app_mem hk)
  refine ⟨lam omega fun k => app j (app b k), hbf, fun k hk => ?_⟩
  have hks := mem_omega_subset hk
  have h1 := hN _ hS _ (hb2 k hk)
  obtain ⟨hu, hv⟩ := hN.of_opair_mem h1
  have h2 := hmem h1 hS (hb2 k hk)
  have h3 : app j (opair (rst x k) (rst b k)) = opair (app j (rst x k)) (app j (rst b k)) :=
    (h.s1t hm hN (f := fun _ c => SetModel.opair (c 0) (c 1)) (.opair (.var 0) (.var 1))
      (c := ![rst x k, rst b k]) fun i => by
        fin_cases i
        exacts [hu, hv]).2
  have h4 : app j (rst x k) = rst x k := by
    have h5 := hfun hu hk hω.1 (hx.rst hks)
    rw [hω.2] at h5
    refine h5.ext (hx.rst hks) fun i hi => ?_
    rw [happ hu (hks i hi), hx.app_rst hks hi, (h0 _ (hx.app_mem (hks i hi))).2]
  have h5 : app j (rst b k) = rst (lam omega fun k => app j (app b k)) k := by
    refine (hfun hv hk hY (hb1.rst hks)).ext (hbf.rst hks) fun i hi => ?_
    rw [happ hv (hks i hi), hb1.app_rst hks hi, hbf.app_rst hks hi, hb' (hks i hi)]
  rwa [h3, h4, h5] at h2

end Transfer

section Correct

/-- One `Σ₁` formula expresses that a tree given by a component of a code has a branch over a
real. -/
theorem s1_exists_isBranch {S Y : ∀ A : ZModel.{u}, (Fin 1 → A) → A} (hS : S1T S) (hY : S1T Y) :
    S1 fun A (e : Fin 2 → A) => ∃ b, IsBranch (S A ![e 1]) (Y A ![e 1]) (e 0) b := by
  refine S1.ex (P := fun A (e : Fin 2 → A) b => IsBranch (S A ![e 1]) (Y A ![e 1]) (e 0) b)
    (D1.pos (D1.comp d1_isBranch (θ := ![fun A e => S A ![e 1], fun A e => Y A ![e 1],
      fun _ e => e 0, fun _ e => e 2]) fun i => ?_))
  have hr : ∀ {f : ∀ A : ZModel.{u}, (Fin 1 → A) → A}, S1T f →
      S1T fun A (e : Fin 3 → A) => f A ![e 1] := fun hf => (hf.rename ![1]).congr fun A e =>
    congrArg _ (by funext i; fin_cases i; rfl)
  fin_cases i
  exacts [hr hS, hr hY, .var 0, .var 2]

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {m n : ℕ} {κ M σ a b c X N j P R g x : V}
  {φ : L.BoundedFormula Empty 2}

/-- Let `N[g] ⊨ ψ[x, b]`. If the reals with `ψ(y, j(b))` are in the projection of the image under
`j` of a tree with the code `c`, in the generic extensions by the image of the poset, then `x` is in
the projection of the image of the tree, in the universe. -/
theorem SetGen.mem_proj_image (h : SetGen m N j P R g) (hm : 5 ≤ m) (hx : x ∈ repl N (ev g))
    (hxR : x ∈ Rl V) (hb : b ∈ N) (hc : c ∈ N) (hP : InHk κ (app j P))
    {S Y : ∀ A : ZModel.{u}, (Fin 1 → A) → A} (hS : S1T S) (hY : S1T Y) {k : ℕ}
    {ψ : L.BoundedFormula Empty 2} (hk : k + 3 ≤ m) (hψ : IsSigmaF k ψ)
    (H : RIn (repl N (ev g)) ψ ![x, b])
    (HE : ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → ∀ (G : Generic ℙ) (y : G.Ext), y ∈ Rl G.Ext →
      HoldsAt ψ y (G.chkEmb (app j b)) →
        y ∈ proj (G.chkEmb (S ⟨V⟩ ![app j c])) (G.chkEmb (Y ⟨V⟩ ![app j c]))) :
    x ∈ proj (S ⟨V⟩ ![app j c]) (Y ⟨V⟩ ![app j c]) := by
  have h1 := h.transfer hk hm hψ (E := fun A e => ∃ b, IsBranch (S A ![e 1]) (Y A ![e 1]) (e 0) b)
    (s1_exists_isBranch hS hY) hx hxR hb hc H fun G y hy h1 => by
      obtain ⟨-, d, hd⟩ := mem_proj.1 (HE ⟨app j P, app j R, h.isPoset_image (by omega)⟩ hP G y hy h1)
      have hs : ∀ {f : ∀ A : ZModel.{u}, (Fin 1 → A) → A}, S1T f →
          G.chkEmb (f ⟨V⟩ ![app j c]) = f ⟨G.Ext⟩ ![G.chkEmb (app j c)] := fun {f} hf => by
        refine (S1T.map hf G.chkEmb ![app j c]).trans (congrArg (f ⟨G.Ext⟩) ?_)
        funext i; fin_cases i; rfl
      rw [hs hS, hs hY] at hd
      exact ⟨d, hd⟩
  change ∃ d, IsBranch (S ⟨V⟩ ![c]) (Y ⟨V⟩ ![c]) x d at h1
  obtain ⟨d, hd⟩ := h1
  have hs : ∀ {f : ∀ A : ZModel.{u}, (Fin 1 → A) → A}, S1T f →
      f ⟨V⟩ ![c] ∈ N ∧ app j (f ⟨V⟩ ![c]) = f ⟨V⟩ ![app j c] := fun {f} hf => by
    have h5 := h.elem.s1t (by omega) h.trans hf (c := ![c]) fun i => by fin_cases i; exact hc
    refine ⟨h5.1, h5.2.trans (congrArg (f ⟨V⟩) ?_)⟩
    funext i; fin_cases i; rfl
  obtain ⟨d', hd'⟩ := h.elem.exists_isBranch (by omega) h.trans (hs hS).1 (hs hY).1 (mem_Rl.1 hxR) hd
  rw [(hs hS).2, (hs hY).2] at hd'
  exact mem_proj.2 ⟨mem_Rl.1 hxR, d', hd'⟩

/-- If the images under `j` of the trees in `N` are correct, the truth of `φ(x, b)` in `N[g]` and
the truth of `φ(x, j(b))` in the universe agree. -/
theorem SetGen.rIn_iff_of_codeGood (h : SetGen (n + 5) N j P R g) (hφ : IsSigmaF n φ)
    (hx : x ∈ repl N (ev g)) (hxR : x ∈ Rl V) (hb : b ∈ N) (hc : c ∈ N) (hP : InHk κ (app j P))
    (hT : CodeGood φ (app j b) κ (app j c)) :
    RIn (repl N (ev g)) φ ![x, b] ↔ HoldsAt φ x (app j b) := by
  obtain ⟨hproj, hgen⟩ := hT
  obtain ⟨h1, h2⟩ := hproj x hxR
  constructor
  · intro H
    exact h1.1 (h.mem_proj_image (by omega) hx hxR hb hc hP
      (S := fun _ e => SetModel.pfst (SetModel.psnd (SetModel.psnd (e 0))))
      (Y := fun _ e => SetModel.pfst (e 0)) (by prove_s1) (by prove_s1) (by omega) hφ H
        fun ℙ hP G y hy h3 => (hgen ℙ hP G y hy).1.2 h3)
  · intro H
    by_contra H'
    exact h2.1 (h.mem_proj_image (by omega) hx hxR hb hc hP
      (S := fun _ e => SetModel.psnd (SetModel.psnd (SetModel.psnd (e 0))))
      (Y := fun _ e => SetModel.pfst (SetModel.psnd (e 0))) (by prove_s1) (by prove_s1) (k := n + 1)
        (by omega) (IsSigmaF.neg hφ) H'
          fun ℙ hP G y hy h3 => (hgen ℙ hP G y hy).2.2 (holdsAt_not.1 h3)) H

omit [Countable V] in
/-- The composition of the inverse of the collapse of `X ≺ M` with `σ : M → V` is
`Σ_{n+5}`-elementary. -/
theorem ElemSub.exists_emb (hX : ElemSub X M) (h : HullEmb n κ M σ) : ∃ j,
    SigmaElem (n + 5) (repl X (col X)) j ∧ ∀ w, w ∈ X → app j (col X w) = app σ w := by
  have hext := hX.isExt h.trans
  obtain ⟨j, hj, hj'⟩ := exists_fn (R := fun z y => ∀ w, w ∈ X → col X w = z → y = app σ w)
    (repl X (col X)) fun z hz => by
      obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
      exact ⟨app σ w, fun w' hw' h1 => by rw [hext.col_inj hw' hw h1]⟩
  have hjσ : ∀ w, w ∈ X → app j (col X w) = app σ w := fun w hw =>
    hj' _ ((mem_repl).2 ⟨_, hw, rfl⟩) _ hw rfl
  refine ⟨j, ⟨hj, fun {k} ψ hψ d hd => ?_⟩, hjσ⟩
  choose w hw hw' using fun i => (mem_repl).1 (hd i)
  obtain rfl : d = fun i => col X (w i) := funext hw'
  rw [rIn_col_iff hext ψ hw, hX.2 ψ w hw, h.elem.2 ψ hψ w fun i => hX.1 _ (hw i)]
  exact iff_of_eq (congrArg _ (funext fun i => (hjσ _ (hw i)).symm))

/-- **Every countable `X ≺ M` with the trees is generically correct.** Let `κ`, `b` and the code `c`
of two trees belong to a countable elementary submodel `X` of `M`, where `σ(b) = a` and the images
of the trees under `σ` project to `{x : φ(x, a)}` and to its complement in the universe and in the
generic extensions by posets with conditions in `H_κ`. Then `σ''X` is generically correct.

Let `N` be the collapse of `X` and `j : N → V` the composition of the inverse of the collapse with
`σ`. If `N[g] ⊨ φ[x, ā]`, then a condition in `g` forces it, and its image forces `φ(j(ẋ), a)` over
`V`. So `x` is in the projection of the collapse of the first tree. The pointwise image of the
branch under `j` shows that `x` is in the projection of the image of the tree under `σ`, and
`φ(x, a)` holds. -/
theorem correct_of_elemSub (h : HullEmb n κ M σ) (hφ : IsSigmaF n φ) (hba : app σ b = a)
    (hX : ElemSub X M) (hXω : X ≼ᶜ omega) (hκX : κ ∈ X) (hbX : b ∈ X) (hcX : c ∈ X)
    (hT : CodeGood φ a κ (app σ c)) : Correct φ a κ (repl X (app σ)) := by
  have hext := hX.isExt h.trans
  have hN : IsTrans (repl X (col X)) := fun x hx y hy => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hx
    obtain ⟨z, -, hz, rfl⟩ := mem_col.1 hy
    exact (mem_repl).2 ⟨z, hz, rfl⟩
  have hNm : ∀ {w}, w ∈ X → col X w ∈ repl X (col X) := fun hw => (mem_repl).2 ⟨_, hw, rfl⟩
  obtain ⟨j, hjE, hjσ⟩ := hX.exists_emb h
  -- the collapse of the image of `X`
  have hσX : ∀ {w}, w ∈ X → app σ w ∈ repl X (app σ) := fun hw => (mem_repl).2 ⟨_, hw, rfl⟩
  obtain ⟨c', hc', hc''⟩ := exists_fn (R := fun z y => ∀ w, w ∈ X → app σ w = z → y = col X w)
    (repl X (app σ)) fun z hz => by
      obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
      exact ⟨col X w, fun w' hw' h1 => by rw [h.elem.inj (hX.1 _ hw') (hX.1 _ hw) h1]⟩
  have hcσ : ∀ {w}, w ∈ X → app c' (app σ w) = col X w := fun hw => hc'' _ (hσX hw) _ hw rfl
  have hκ : app c' κ = col X κ := by rw [← hcσ hκX, h.app_κ]
  have ha : app c' a = col X b := by rw [← hcσ hbX, hba]
  refine ⟨(repl_leC_of_leC_ord isOrd_omega hXω (by prove_def)).trans hXω, h.app_κ ▸ hσX hκX,
    hba ▸ hσX hbX, repl X (col X), c', hN, hc'.isFunc fun z hz => ?_, fun z hz => ?_,
      fun x y hx hy => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
    rw [hcσ hw]; exact hNm hw
  · obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
    exact ⟨_, hσX hw, hcσ hw⟩
  · obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hx
    obtain ⟨v, hv, rfl⟩ := (mem_repl).1 hy
    rw [hcσ hw, hcσ hv, hext.col_mem_iff hw, h.elem.mem_app_iff (hX.1 _ hw) (hX.1 _ hv)]
  rintro P R g hPR hpo ⟨f, α, hf, hα, hfi⟩ hg x hxR hx
  rw [hκ] at hα
  rw [ha]
  obtain ⟨hPN, hRN⟩ := hN.of_opair_mem hPR
  have hS : SetGen (n + 5) (repl X (col X)) j P R g := ⟨hN, hjE, hPN, hRN, hpo, hg⟩
  have hαN := hN _ (hNm hκX) _ hα
  have hP : InHk κ (app j P) := by
    refine ⟨app j α, ?_, app j f, ?_⟩
    · have h1 := (hS.app_mem_iff (by omega) hαN (hNm hκX)).2 hα
      rwa [hjσ _ hκX, h.app_κ] at h1
    · exact (hjE.d1 (by omega) hN (P := fun A (c : Fin 3 → A) => IsInj (c 0) (tc (c 1)) (c 2))
        (by prove_s1) (c := ![f, P, α]) fun i => by
          fin_cases i
          exacts [hf, hPN, hαN]).2 hfi
  have h1 := hS.rIn_iff_of_codeGood (φ := φ) hφ hx hxR (hNm hbX) (hNm hcX) hP
    (by rw [hjσ _ hbX, hba, hjσ _ hcX]; exact hT)
  rwa [hjσ _ hbX, hba] at h1

/-- **Trees give a club of generically correct hulls.** If there are trees that project to
`{x : φ(x, a)}` and to its complement, then some trees in `M` have images with this property,
because `σ` is sufficiently elementary, and every countable `X ≺ M` that contains `κ`, `σ⁻¹(a)` and
these trees is generically correct. -/
theorem exists_clubCorrect_of_trees {Y Z T U : V} (h : HullEmb n κ M σ) (hφ : IsSigmaF n φ) (hb : b ∈ M)
    (hba : app σ b = a) (hT : GoodTrees φ a κ Y Z T U) : ∃ F, ClubCorrect φ a κ M σ F := by
  obtain ⟨d, hd, hd'⟩ := exists_codeGood_mem h hφ hb hba (c := opair Y (opair Z (opair T U)))
    ⟨by simpa using hT.proj, by simpa using hT.generic⟩
  refine exists_clubCorrect_of_hull h (opair b d) fun W _ _ _ e H y hy hyω hκY hMY hσY ht => ?_
  rw [show e (opair b d) = opair (e b) (e d) from
    (UP.map_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) e ![opair b d, b, d]).2 rfl] at ht
  obtain ⟨hbY, hdY⟩ := Sub.of_opair_mem ht
  have h1 : HullEmb n (e κ) (e M) (e σ) := (HullEmb.map_iff e).2 h
  have hmem : ∀ {x z : V}, x ∈ z → e x ∈ e z := fun {x z} hx =>
    (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) e ![x, z]).2 hx
  have happ : ∀ x : V, e (app σ x) = app (e σ) (e x) := fun x =>
    (UP.map_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) e ![app σ x, σ, x]).2 rfl
  have hin : ∀ {x}, x ∈ M → e x ∈ H → e x ∈ y ∩ e M := fun hx hx' =>
    mem_inter.2 ⟨(hy _).2 hx', hmem hx⟩
  exact correct_of_elemSub h1 hφ (by rw [← happ, hba]) (Sub.elemSub hy ⟨e M, hMY⟩)
    ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hyω) (hin h.mem hκY) (hin hb hbY)
      (hin hd hdY) (by rw [← happ]; exact (CodeGood.map_iff e hφ).2 hd')

end Correct

end DerivedModel
