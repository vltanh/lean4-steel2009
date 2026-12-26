module

public import DerivedModel.Section5.TreeProductionHulls
public import DerivedModel.Section5.TreeProductionTrees

/-!
# Trees from generically correct hulls

* `not_mem_missK`: a countable elementary submodel `Y` for which `σ''(Y ∩ M)` is generically correct
  does not miss a real.
* `not_isStat_missK`: if there are club many countable `X ⊆ M` such that `σ''X` is generically correct,
  then the sets that miss a real for a poset in `H_κ` are not stationary.
* `ClubCorrect φ a κ M σ F`: condition (1) of Lemma 5.1 of J. R. Steel, *The derived model theorem*, with
  the function `F` as a witness.
* `exists_trees_of_clubCorrect`: this condition gives trees for the posets in `H_κ`, for `κ > ω`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

section Hull

variable {U : Type u} [L.Structure U] [IsZFC U] {Y : L.ElementarySubstructure U} {y : U}

/-- The components of a pair in an elementary submodel. -/
theorem Sub.of_opair_mem {u v : U} (h : opair u v ∈ Y) : u ∈ Y ∧ v ∈ Y :=
  ⟨by simpa using Sub.mem_of₁ (M := Y) (F := pfst) (F' := pfst) (by unfold pfst; prove_same) h,
    by simpa using Sub.mem_of₁ (M := Y) (F := psnd) (F' := psnd) (by unfold psnd; prove_same) h⟩

/-- The collapse of an elementary submodel fixes the natural numbers. -/
theorem Sub.colEmb_nat (hy : ∀ x, x ∈ y ↔ x ∈ Y) {k : Y} (hk : (k : U) ∈ (omega : U)) :
    Sub.colEmb y hy k = k :=
  col_eq_self isOrd_omega.1 (fun x hx => (hy x).2 (Sub.nat_mem hx hy)) (isOrd_omega.1 _ hk)

/-- The finite sequences of elements of a subset of an elementary submodel belong to it. -/
theorem Sub.finSeq_mem (hy : ∀ x, x ∈ y ↔ x ∈ Y) {X s : U} (hX : X ⊆ y) (hs : s ∈ FinSeq X) :
    s ∈ Y := by
  rw [← hy]
  refine FinSeq_induction (M := X) (Q := fun s => s ∈ y) ((hy _).2 Sub.empty_mem)
    (fun s x hx ih => (hy _).2 ?_) hs
  exact Sub.mem_of₂ (F := snoc) (F' := snoc) (by unfold snoc; prove_same) ((hy _).1 ih)
    ((hy _).1 (hX x hx))

variable (hy : ∀ x, x ∈ y ↔ x ∈ Y) {n : ℕ} {κ M σ a b K ρ : Y} (h : HullEmb n κ M σ)
  (hb : b ∈ M) (hba : app σ b = a) {φ ψ : L.BoundedFormula Empty 2}

include hy h hb hba

/-- **Correct hulls miss no real.** -/
theorem not_mem_missK (hκω : omega ∈ κ) (hφ : IsSigmaF n φ) (hψ : ψ = φ ∨ ψ = ∼φ)
    (hcor : Correct φ (a : U) (κ : U) (repl (y ∩ (M : U)) (app (σ : U)))) (hρ : IsLim (ρ : U))
    (hK : ∀ P R, opair P R ∈ K → InHk κ P ∧ InHk κ R) :
    y ∩ Vs (succ (ρ : U)) ∉ missK ψ (a : U) (K : U) (ρ : U) := fun hmem => by
  obtain ⟨-, -, P, R, τ, s, z, hPR, hm⟩ := mem_missK.1 hmem
  have hup : ∀ {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (_ : UP P) (c : Fin m → Y),
      P ⟨U⟩ (fun i => (c i : U)) ↔ P ⟨Y⟩ c := fun hP c => hP.map_iff (Sub.inc Y) c
  have hxY : ∀ {u}, u ∈ y ∩ Vs (succ (ρ : U)) → ∃ v : Y, u = v := fun {u} hu =>
    ⟨⟨u, (hy u).1 (mem_inter.1 hu).1⟩, rfl⟩
  obtain ⟨P, rfl⟩ := hxY hm.P_mem.1
  obtain ⟨R, rfl⟩ := hxY hm.R_mem.1
  obtain ⟨τ, rfl⟩ := hxY hm.τ_mem
  have hPR' : opair P R ∈ K :=
    (hup (P := fun _ c => opair (c 0) (c 1) ∈ c 2) (by prove_up) ![P, R, K]).1 hPR
  obtain ⟨hPκ, hRκ⟩ := hK P R hPR'
  let ℙ : ForcingNotion Y :=
    ⟨P, R, (hup (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) ![P, R]).1 hm.poset⟩
  have hcoh : Coh P R τ :=
    (hup (P := fun _ c => Coh (c 0) (c 1) (c 2)) (by unfold Coh; prove_up) ![P, R, τ]).1 hm.coh
  have hle : ∀ {p q : Y}, Le (P : U) (R : U) (p : U) (q : U) ↔ Le P R p q := fun {p q} =>
    hup (P := fun _ c => Le (c 0) (c 1) (c 2) (c 3)) (by prove_up) ![P, R, p, q]
  let e := Sub.colEmb y hy
  have hnat : ∀ k, k ∈ (omega : U) → ∃ l : Y, k = l ∧ e l = k := fun k hk =>
    ⟨⟨k, Sub.nat_mem hk hy⟩, rfl, Sub.colEmb_nat hy hk⟩
  have hs : ∀ k, k ∈ (omega : U) → ∃ p : Y, app s k = p ∧
      app (lam omega fun k => col y (app s k)) k = e p := fun k hk => by
    obtain ⟨p, hp⟩ := hxY (hm.func.app_mem hk)
    exact ⟨p, hp, by rw [app_lam hk, hp]; rfl⟩
  have hzR := mem_Rl.1 hm.fail.1
  obtain ⟨G, g, hg, hG0, -, hrd⟩ := exists_isImg_of_seq e (ℙ := ℙ) (τ := τ)
    (s := lam omega fun k => col y (app s k)) (y := z) hcoh
    (fun k hk => by
      obtain ⟨p, h1, h2⟩ := hs k hk
      obtain ⟨q, h3, h4⟩ := hs _ (succ_mem_omega hk)
      rw [h2, h4]
      exact e.le_iff.2 (hle.1 (by rw [← h1, ← h3]; exact hm.desc k hk)))
    (fun D hD => by
      have hDU : Dns (P : U) (R : U) (D : U) :=
        (hup (P := fun _ c => Dns (c 0) (c 1) (c 2)) (by unfold Dns; prove_up) ![P, R, D]).2 hD
      have hDρ : (D : U) ∈ Vs (succ (ρ : U)) := by
        rw [Vs_succ hρ.1, mem_power]
        exact fun w hw => isTrans_Vs hρ.1 _ hm.P_mem.2 _ (hDU.1 w hw)
      obtain ⟨k, hk, d, hd, hdx, h1⟩ :=
        hm.meets _ (mem_inter.2 ⟨(hy _).2 D.property, hDρ⟩) hDU
      obtain ⟨d, rfl⟩ := hxY hdx
      obtain ⟨p, h2, h3⟩ := hs k hk
      exact ⟨k, hk, d, Sub.coe_mem.1 hd, h3 ▸ e.le_iff.2 (hle.1 (h2 ▸ h1))⟩)
    (fun k hk => by
      obtain ⟨m, hm', h1⟩ := hm.dec k hk
      obtain ⟨k', hk1, hk2⟩ := hnat k hk
      obtain ⟨l, hl1, hl2⟩ := hnat _ (hzR.app_mem hk)
      obtain ⟨p, h2, h3⟩ := hs m hm'
      rw [hl1, h2, hk1] at h1
      obtain ⟨q, h4, h5⟩ := (hup (P := fun _ c => Dec (c 0) (c 1) (c 2) (c 3) (c 4) (c 5))
        (by unfold Dec; prove_up) ![P, R, τ, k', l, p]).1 h1
      refine ⟨m, hm', e q, h3 ▸ e.le_iff.2 h4, ?_⟩
      rw [← hl2, ← hk2, ← e.map_opair, ← e.map_opair]
      exact e.mem_iff.2 h5) hzR
  -- the formula holds in the extension of `Y`
  obtain ⟨p₀, h1, h2⟩ := hs ∅ empty_mem_omega
  have h3 : FcN ψ P R τ a p₀ := by
    refine (hup (P := fun _ d => FcN ψ (d 0) (d 1) (d 2) (d 3) (d 4)) (by prove_up)
      ![P, R, τ, a, p₀]).1 ?_
    have := hm.forces
    rwa [h1] at this
  let x : G.Ext := rdn (G.chkEmb τ) G.gen
  have h4 : HoldsAt ψ x (G.chkEmb a) := (holdsAt_rdn_iff G).2 ⟨p₀, hG0 p₀ h2.symm, h3⟩
  have hx : hg.emb x = z := by
    rw [EndEmb.map_rdn, IsImg.emb_chk, IsImg.emb_gen]; exact hrd
  have hxR : x ∈ Rl G.Ext := mem_Rl.2 (hg.emb.isReal_iff.1 (hx ▸ hzR))
  -- the real has a name in `M`
  obtain ⟨τ', hτ', h5⟩ := h.exists_name G hPκ hκω hxR
  have h6 := hcor.holdsAt_iff hy h hb hba hφ (ℙ := ℙ) hPκ (h.hk _ hRκ) hg hτ' (h5 ▸ hxR)
  rw [← h5, hx] at h6
  refine hm.fail.2 ?_
  rcases hψ with rfl | rfl
  · exact h6.1 h4
  · exact holdsAt_not.2 fun h7 => holdsAt_not.1 h4 (h6.2 h7)

end Hull

section Stat

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {n : ℕ} {κ M σ a b F K ρ : V}
  {φ ψ : L.BoundedFormula Empty 2}

/-- One formula defines the truth of `φ` in a transitive set, at two points. -/
@[defnu] theorem UP.rIn_pair (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => RIn (f A c) φ ![g A c, h A c] :=
  (UP.rIn φ (v := ![g, h]) hf fun i => by fin_cases i <;> assumption).congr fun A c =>
    iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))

/-- One formula defines the truth of `φ` in all models, at two points. -/
@[defnu] theorem UP.realize_pair (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => φ.Realize Empty.elim ![f A c, g A c] :=
  (UP.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩ (t := ![f, g])
    fun i => by fin_cases i <;> assumption).congr fun A c =>
      iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))

/-- One formula defines generic correctness in all models. -/
@[defnu] theorem UP.correct (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => Correct φ (f A c) (g A c) (h A c) := by
  unfold DerivedModel.Correct DerivedModel.IsGenOver
  prove_up

/-- Closure of a hull under the function `F` gives generic correctness. -/
def ClubCorrect {V : Type u} [L.Structure V] [IsZF V] (φ : L.BoundedFormula Empty 2)
    (a κ M σ F : V) : Prop :=
  IsFunc F (FinSeq M) M ∧ ∀ X, X ⊆ M → X ≼ᶜ omega → κ ∈ X → (∃ b, b ∈ X ∧ app σ b = a) →
    (∀ s, s ∈ FinSeq X → app F s ∈ X) → Correct φ a κ (repl X (app σ))

@[defnu] theorem UP.clubCorrect (φ : L.BoundedFormula Empty 2) {m : ℕ}
    {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃)
    (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => ClubCorrect φ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold DerivedModel.ClubCorrect; prove_up

/-- **The sets that miss a real are not stationary.** Suppose that `σ''X` is generically correct for all
countable `X ⊆ M` closed under a function. Then the countable subsets of `V_{ρ+1}` that miss a
real for a poset in `K ⊆ H_κ` do not form a stationary set. -/
theorem not_isStat_missK (h : HullEmb n κ M σ) (hκω : omega ∈ κ) (hφ : IsSigmaF n φ)
    (hψ : ψ = φ ∨ ψ = ∼φ) (hF : ClubCorrect φ a κ M σ F) (hb : b ∈ M) (hba : app σ b = a)
    (hρ : IsLim ρ) (hK : ∀ P R, opair P R ∈ K → InHk κ P ∧ InHk κ R) :
    ¬ (IsStat (missK ψ a K ρ) ∧ sUnion (missK ψ a K ρ) = Vs (succ ρ)) := fun ⟨hst, hU⟩ => by
  obtain ⟨W, _, _, _, e, Y, y, hy, hyω, hyS, ht⟩ := exists_elementary_of_isStat hst
    (fun x hx => (mem_missK.1 hx).2.1)
    (opair F (opair κ (opair M (opair σ (opair a (opair b (opair K ρ)))))))
  have hop : ∀ x z : V, e (opair x z) = opair (e x) (e z) := fun x z =>
    (UP.map_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) e ![opair x z, x, z]).2 rfl
  simp only [hop] at ht
  obtain ⟨hFY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hκY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hMY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hσY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨haY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hbY, ht⟩ := Sub.of_opair_mem ht
  obtain ⟨hKY, hρY⟩ := Sub.of_opair_mem ht
  rw [hU] at hyS
  have h1 : e (Vs (succ ρ)) = Vs (succ (e ρ)) :=
    (UP.map_iff (P := fun _ c => c 0 = Vs (succ (c 1))) (by prove_up) e ![Vs (succ ρ), ρ]).2 rfl
  have h2 : e (missK ψ a K ρ) = missK ψ (e a) (e K) (e ρ) :=
    (UP.map_iff (P := fun _ c => c 0 = missK ψ (c 1) (c 2) (c 3)) (by prove_up) e
      ![missK ψ a K ρ, a, K, ρ]).2 rfl
  rw [h1, h2] at hyS
  have h3 : HullEmb n (e κ) (e M) (e σ) := (HullEmb.map_iff e).2 h
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := (UP.map_iff (P := fun _ c =>
    ClubCorrect φ (c 4) (c 1) (c 2) (c 3) (c 0) ∧ omega ∈ c 1 ∧ c 5 ∈ c 2 ∧ app (c 3) (c 5) = c 4 ∧
      IsLim (c 7) ∧ ∀ P R, opair P R ∈ c 6 → InHk (c 1) P ∧ InHk (c 1) R)
        (by unfold DerivedModel.InHk; prove_up) e ![F, κ, M, σ, a, b, K, ρ]).2 ⟨hF, hκω, hb, hba, hρ, hK⟩
  change ClubCorrect φ (e a) (e κ) (e M) (e σ) (e F) at h4
  change omega ∈ e κ at h5
  change e b ∈ e M at h6
  change app (e σ) (e b) = e a at h7
  change IsLim (e ρ) at h8
  change ∀ P R, opair P R ∈ e K → InHk (e κ) P ∧ InHk (e κ) R at h9
  -- the trace of the submodel on `M` is closed under the function
  have h10 : Correct φ (e a) (e κ) (repl (y ∩ e M) (app (e σ))) := by
    refine h4.2 _ (fun z hz => (mem_inter.1 hz).2)
      ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hyω)
      (mem_inter.2 ⟨(hy _).2 hκY, h3.mem⟩) ⟨e b, mem_inter.2 ⟨(hy _).2 hbY, h6⟩, h7⟩ fun s hs => ?_
    refine mem_inter.2 ⟨(hy _).2 (Sub.app_mem hFY
      (Sub.finSeq_mem hy (fun z hz => (mem_inter.1 hz).1) hs)),
        h4.1.app_mem (FinSeq_mono (fun z hz => (mem_inter.1 hz).2) s hs)⟩
  have hup : ∀ {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (_ : UP P) (c : Fin m → Y),
      P ⟨W⟩ (fun i => (c i : W)) → P ⟨Y⟩ c := fun hP c => (hP.map_iff (Sub.inc Y) c).1
  exact not_mem_missK (Y := Y) hy (κ := ⟨e κ, hκY⟩) (M := ⟨e M, hMY⟩) (σ := ⟨e σ, hσY⟩)
    (a := ⟨e a, haY⟩) (b := ⟨e b, hbY⟩) (K := ⟨e K, hKY⟩) (ρ := ⟨e ρ, hρY⟩)
    ((HullEmb.map_iff (Sub.inc Y)).1 h3) (Sub.coe_mem.1 h6)
    (hup (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up)
      ![⟨e σ, hσY⟩, ⟨e b, hbY⟩, ⟨e a, haY⟩] h7)
    (hup (P := fun _ c => omega ∈ c 0) (by prove_up) ![⟨e κ, hκY⟩] h5) hφ hψ h10 h8
    (hup (P := fun _ c => ∀ P R, opair P R ∈ c 0 → InHk (c 1) P ∧ InHk (c 1) R)
      (by unfold DerivedModel.InHk; prove_up) ![⟨e K, hKY⟩, ⟨e κ, hκY⟩] h9) hyS

/-- **Lemma 5.1, (1) implies (2)**, for `κ > ω`. -/
theorem exists_trees_of_clubCorrect (h : HullEmb n κ M σ) (hκω : omega ∈ κ) (hφ : IsSigmaF n φ)
    (hF : ClubCorrect φ a κ M σ F) (hb : b ∈ M) (hba : app σ b = a) :
    ∃ Y Z T U, IsTreeOn T Y ∧ IsTreeOn U Z ∧ ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → InHk κ ℙ.R →
      ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        (x ∈ proj (G.chkEmb T) (G.chkEmb Y) ↔ HoldsAt φ x (G.chkEmb a)) ∧
          (x ∈ proj (G.chkEmb U) (G.chkEmb Z) ↔ ¬ HoldsAt φ x (G.chkEmb a)) := by
  obtain ⟨ρ, -, hρ, hM, -⟩ := exists_isAlg_mem M
  let K : V := sep (prod M M) fun z => ∃ P R, z = opair P R ∧ InHk κ P ∧ InHk κ R
  have hd : DP fun c : Fin 1 → V => ∃ P R, c 0 = opair P R ∧ InHk κ P ∧ InHk κ R := by
    unfold DerivedModel.InHk; prove_def
  have hK : ∀ P R, opair P R ∈ K ↔ InHk κ P ∧ InHk κ R := fun P R => by
    rw [mem_sep hd]
    constructor
    · rintro ⟨-, P', R', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
      exact h2
    · exact fun h1 => ⟨opair_mem_prod.2 ⟨h.hk _ h1.1, h.hk _ h1.2⟩, P, R, rfl, h1⟩
  have hK' := fun P R => (hK P R).1
  obtain ⟨Y, Z, T, U, hT, hU, h1⟩ := exists_trees_missK (φ := φ) (c := a) (K := K) hρ
    (fun P R h1 => ⟨isTrans_Vs hρ.1 _ hM _ (h.hk _ (hK' _ _ h1).1),
      isTrans_Vs hρ.1 _ hM _ (h.hk _ (hK' _ _ h1).2)⟩)
    (not_isStat_missK h hκω hφ (.inl rfl) hF hb hba hρ hK')
    (not_isStat_missK h hκω hφ (.inr rfl) hF hb hba hρ hK')
  exact ⟨Y, Z, T, U, hT, hU, fun ℙ hP hR => h1 ℙ ((hK _ _).2 ⟨hP, hR⟩)⟩

end Stat

end DerivedModel
