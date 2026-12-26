module

public import DerivedModel.Section5.TreeProductionStages
public import DerivedModel.Section6.Absorption
public import SetModel.StationaryTower.ImageOfTrees
public import SetModel.UniversallyBaire.CountableSystem

/-!
# The generically correct hulls contain a club

Let `σ : M → V` be a `Σ_{n+5}`-elementary embedding as in Lemma 5.1, with `M ∈ V_δ`.

* `correct_image`: let `j : V → N` be an elementary embedding in an inner model of an extension `U`
  of `V` such that `j''M` belongs to `N`. The image of `j''M` under `j(σ)` collapses to `M`. If the
  truth of `φ(x, a)` in the generic extensions of `V` by filters in `N` agrees with the truth of
  `φ(x, j(a))` in `N`, then this image is generically correct in `N`.
* `exists_clubCorrect_of_tower`: under the hypotheses of Theorem 5.2, club many hulls are
  generically correct.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Image

variable {V A U : Type u} [L.Structure V] [L.Structure A] [L.Structure U] [Countable V] [IsZFC V]
  [IsZFC A] [IsZF U] {n : ℕ} {κ M σ a b : V} {φ : L.BoundedFormula Empty 2}

omit [Countable V] in
/-- **The collapse of `j(σ)''j''M` is `M`.** -/
theorem col_image (i : EndEmb V U) (E : EndEmb A U) (j : V ↪ₑ[L] A) (h : HullEmb n κ M σ) {X : A}
    (hX : ∀ w, w ∈ X ↔ ∃ v, v ∈ M ∧ w = j (app σ v)) {c : U}
    (hc : ∀ x, x ∈ repl M (app σ) → app c (i x) = E (j x)) {v : V} (hv : v ∈ M) :
    E (col X (j (app σ v))) = i v := by
  have hjm : ∀ {x y}, j x ∈ j y ↔ x ∈ y := fun {x y} =>
    UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) j ![x, y]
  have hσM : ∀ {v}, v ∈ M → app σ v ∈ repl M (app σ) := fun hv => (mem_repl).2 ⟨_, hv, rfl⟩
  have h1 : ∀ v, v ∈ M → app c (app (i σ) (i v)) = E (j (app σ v)) := fun v hv => by
    rw [← i.map_app, hc _ (hσM hv)]
  have h2 := mem_induction (P := fun w => w ∈ i M → col (E X) (app c (app (i σ) w)) = w) (by prove_def)
    (fun w ih hw => by
      obtain ⟨v, hv, rfl⟩ := i.mem_map.1 hw
      rw [h1 v hv]
      refine SetModel.ext fun z => ?_
      rw [mem_col, i.mem_map]
      constructor
      · rintro ⟨y, h3, h4, rfl⟩
        obtain ⟨y, h5, rfl⟩ := E.mem_map.1 h3
        obtain ⟨v', hv', rfl⟩ := (hX y).1 (E.mem_iff.1 h4)
        have h6 := (h.elem.mem_app_iff hv' hv).1 (hjm.1 h5)
        refine ⟨v', h6, ?_⟩
        rw [← h1 v' hv']; exact (ih _ (i.mem_iff.2 h6) (i.mem_iff.2 hv')).symm ▸ rfl
      · rintro ⟨v', h6, rfl⟩
        have hv' := h.trans _ hv _ h6
        refine ⟨E (j (app σ v')), E.mem_iff.2 (hjm.2 ((h.elem.mem_app_iff hv' hv).2 h6)),
          E.mem_iff.2 ((hX _).2 ⟨v', hv', rfl⟩), ?_⟩
        rw [← h1 v' hv']; exact (ih _ (i.mem_iff.2 h6) (i.mem_iff.2 hv')).symm) (i v) (i.mem_iff.2 hv)
  rw [h1 v hv] at h2
  rw [E.map_col]; exact h2

omit [Countable V] in
/-- **The image of `M` in the ultrapower is generically correct.** Let `j : V → A` be an elementary
embedding, where `V` and `A` are inner models of `U`, such that the set `u = j''M` belongs to `A`
and is countable there. Suppose that the truth of `φ(x, a)` in `V[G]` and the truth of `φ(x, j(a))`
in `A` agree, for the filters `G`, generic over `V` for a poset in `H_κ`, and the reals `x` of
`V[G]` in `A`. Then `j(σ)''j''M` is generically correct in `A` for `φ`, `j(a)` and `j(κ)`. -/
theorem correct_image (i : EndEmb V U) (E : EndEmb A U) (j : V ↪ₑ[L] A) (h : HullEmb n κ M σ)
    (hφ : IsSigmaF n φ) (hb : b ∈ M) (hba : app σ b = a) {u : A} (huω : u ≼ᶜ omega)
    (hu : ∀ w, w ∈ u ↔ ∃ v, v ∈ M ∧ w = j v) {c : U}
    (hc : ∀ x, x ∈ repl M (app σ) → app c (i x) = E (j x))
    (H : ∀ ℙ : ForcingNotion V, InHk κ ℙ.P → ∀ (G : Generic ℙ) (s : U) (hs : IsImg i G s)
      (x : G.Ext) (y : A), x ∈ Rl G.Ext → hs.emb x = E y →
        (HoldsAt φ x (G.chkEmb a) ↔ HoldsAt φ y (j a))) :
    Correct φ (j a) (j κ) (repl u (app (j σ))) := by
  have hja : ∀ v, app (j σ) (j v) = j (app σ v) := fun v =>
    ((UP.map_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) j ![app σ v, σ, v]).2 rfl).symm
  have hjm : ∀ {x y}, j x ∈ j y ↔ x ∈ y := fun {x y} =>
    UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) j ![x, y]
  have hX : ∀ w, w ∈ repl u (app (j σ)) ↔ ∃ v, v ∈ M ∧ w = j (app σ v) := fun w => by
    rw [mem_repl]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (hu z).1 hz
      exact ⟨v, hv, hja v⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, (hu _).2 ⟨v, hv, rfl⟩, (hja v).symm⟩
  have hXω : repl u (app (j σ)) ≼ᶜ omega := (repl_leC_of_leC_ord isOrd_omega huω (by prove_def)).trans huω
  generalize repl u (app (j σ)) = X at hX hXω
  -- the collapse
  have key : ∀ {v}, v ∈ M → E (col X (j (app σ v))) = i v := fun hv => col_image i E j h hX hc hv
  have hcκ := key h.mem
  have hcb := key hb
  rw [h.app_κ] at hcκ
  rw [hba] at hcb
  have hext : IsExt X := fun x y hx hy hxy => by
    obtain ⟨v, hv, rfl⟩ := (hX x).1 hx
    obtain ⟨w, hw, rfl⟩ := (hX y).1 hy
    have h1 : ∀ z, z ∈ M → (z ∈ v ↔ z ∈ w) := fun z hz => by
      rw [← h.elem.mem_app_iff hz hv, ← h.elem.mem_app_iff hz hw, ← hjm, ← hjm]
      exact hxy _ ((hX _).2 ⟨z, hz, rfl⟩)
    rw [SetModel.ext fun z => ⟨fun hz => (h1 z (h.trans _ hv _ hz)).1 hz,
      fun hz => (h1 z (h.trans _ hw _ hz)).2 hz⟩]
  have hN : IsTrans (repl X (col X)) := fun x hx y hy => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hx
    obtain ⟨z, -, hz, rfl⟩ := mem_col.1 hy
    exact (mem_repl).2 ⟨z, hz, rfl⟩
  have hNm : ∀ {v}, v ∈ M → col X (j (app σ v)) ∈ repl X (col X) := fun {v} hv =>
    (mem_repl).2 ⟨_, (hX _).2 ⟨v, hv, rfl⟩, rfl⟩
  have hNe : ∀ {z}, z ∈ repl X (col X) → ∃ v, v ∈ M ∧ z = col X (j (app σ v)) ∧ E z = i v := fun {z} hz => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
    obtain ⟨v, hv, rfl⟩ := (hX w).1 hw
    exact ⟨v, hv, rfl, key hv⟩
  have hEN : E (repl X (col X)) = i M := SetModel.ext fun z => by
    rw [E.mem_map, i.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, -, h1⟩ := hNe hw
      exact ⟨v, hv, h1⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, hNm hv, (key hv).symm⟩
  have hκX : j κ ∈ X := (hX _).2 ⟨κ, h.mem, by rw [h.app_κ]⟩
  have haX : j a ∈ X := (hX _).2 ⟨b, hb, by rw [hba]⟩
  have hcl : ∀ {x}, x ∈ X → app (lam X (col X)) x = col X x := fun hx => app_lam hx
  refine ⟨hXω, hκX, haX, repl X (col X), lam X (col X), hN, (isFn_lam _).isFunc fun x hx => ?_,
    fun z hz => ?_, fun x y hx hy => ?_, ?_⟩
  · rw [hcl hx]; exact (mem_repl).2 ⟨x, hx, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
    exact ⟨w, hw, hcl hw⟩
  · rw [hcl hx, hcl hy, hext.col_mem_iff hx]
  -- a filter over the collapse gives a generic filter over `V`
  rintro P R g hPR hpo ⟨f, α, hf, hα, hfi⟩ hg x hxR hx
  rw [hcl hκX] at hα
  rw [hcl haX]
  obtain ⟨hPN, hRN⟩ := hN.of_opair_mem hPR
  obtain ⟨P₀, hP₀, -, hEP⟩ := hNe hPN
  obtain ⟨R₀, hR₀, -, hER⟩ := hNe hRN
  obtain ⟨f₀, hf₀, -, hEf⟩ := hNe hf
  obtain ⟨α₀, hα₀, hEα⟩ := i.mem_map.1 (show E α ∈ i κ from hcκ ▸ E.mem_iff.2 hα)
  let ℙ : ForcingNotion V := ⟨P₀, R₀, by
    rw [← i.isPoset_iff, ← hEP, ← hER, E.isPoset_iff]; exact hpo⟩
  have hP : InHk κ ℙ.P := ⟨α₀, hα₀, f₀, by
    have h1 := E.isInj_iff.2 hfi
    rw [E.map_tc, hEf, hEP, hEα, ← i.map_tc] at h1
    exact i.isInj_iff.1 h1⟩
  have hle : ∀ {p q : V} {p' q' : A}, E p' = i p → E q' = i q → (Le P R p' q' ↔ Le ℙ.P ℙ.R p q) :=
      fun {p q p' q'} h1 h2 => by
    rw [← E.le_iff, hEP, hER, h1, h2]; exact i.le_iff
  have hgi : ∀ {p'}, p' ∈ P → ∃ p, p ∈ ℙ.P ∧ E p' = i p := fun hp' =>
    i.mem_map.1 (hEP ▸ E.mem_iff.2 hp')
  have hiP : ∀ {p}, p ∈ ℙ.P → ∃ p', p' ∈ P ∧ E p' = i p := fun {p} hp => by
    obtain ⟨p', h1, h2⟩ := E.mem_map.1 (hEP.symm ▸ i.mem_iff.2 hp : i p ∈ E P)
    exact ⟨p', h1, h2.symm⟩
  let G : Generic ℙ := {
    carrier := {p | ∃ p', p' ∈ g ∧ E p' = i p}
    mem_P := fun {p} ⟨p', h1, h2⟩ => i.mem_iff.1 (by rw [← h2, ← hEP]; exact E.mem_iff.2 (hg.1 _ h1))
    up := fun {p q} ⟨p', h1, h2⟩ hpq => by
      obtain ⟨q', -, h4⟩ := hiP hpq.2.1
      exact ⟨q', hg.2.1 _ _ h1 ((hle h2 h4).2 hpq), h4⟩
    dir := fun {p q} ⟨p', h1, h2⟩ ⟨q', h3, h4⟩ => by
      obtain ⟨r', h5, h6, h7⟩ := hg.2.2.1 _ _ h1 h3
      obtain ⟨r, -, h8⟩ := hgi (hg.1 _ h5)
      exact ⟨r, ⟨r', h5, h8⟩, (hle h8 h2).1 h6, (hle h8 h4).1 h7⟩
    meets := fun D hD => by
      have hs : SizeLt ℙ.P κ := .mono (leC_of_subset (subset_tc _)) hP
      have hDM : D ∩ ℙ.P ∈ M := h.mem_of_subset hP₀ hs fun z hz => (mem_inter.1 hz).2
      obtain ⟨d', h1, h2⟩ := hg.2.2.2 _ (hNm hDM) fun p' hp' => by
        obtain ⟨p, hp, h3⟩ := hgi hp'
        obtain ⟨d, h4, h5⟩ := hD p hp
        obtain ⟨d', -, h6⟩ := hiP h5.1
        exact ⟨d', E.mem_iff.1 (by rw [key hDM, h6]; exact i.mem_iff.2 (mem_inter.2 ⟨h4, h5.1⟩)),
          (hle h6 h3).2 h5⟩
      obtain ⟨d, h3, h4⟩ := i.mem_map.1 (key hDM ▸ E.mem_iff.2 h1)
      exact ⟨d, (mem_inter.1 h3).1, d', h2, h4⟩ }
  have hG : IsImg i G (E g) := fun z => by
    rw [E.mem_map]
    constructor
    · rintro ⟨p', h1, rfl⟩
      obtain ⟨p, -, h2⟩ := hgi (hg.1 _ h1)
      exact ⟨p, ⟨p', h1, h2⟩, h2⟩
    · rintro ⟨p, ⟨p', h1, h2⟩, rfl⟩
      exact ⟨p', h1, h2.symm⟩
  -- the extension of the collapse is the extension of `M`
  have h1 : hG.emb (G.sExt M) = E (repl (repl X (col X)) (ev g)) := SetModel.ext fun z => by
    rw [hG.emb.mem_map, E.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := G.mem_sExt.1 hw
      exact ⟨_, (mem_repl).2 ⟨_, hNm hτ, rfl⟩, by rw [E.map_ev, key hτ, hG.emb_val]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hw
      obtain ⟨τ, hτ, -, h2⟩ := hNe ht
      exact ⟨_, G.mem_sExt.2 ⟨τ, hτ, rfl⟩, by rw [E.map_ev, h2, hG.emb_val]⟩
  obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hx
  obtain ⟨τ, hτ, -, h2⟩ := hNe ht
  have h3 : hG.emb (G.val τ) = E (ev g t) := by rw [E.map_ev, h2, hG.emb_val]
  have h4 : G.val τ ∈ Rl G.Ext :=
    mem_Rl.2 (hG.emb.isReal_iff.1 (h3 ▸ E.isReal_iff.2 (mem_Rl.1 hxR)))
  have h5 := h.rIn_iff G hP hR₀ hφ hτ h4 hb
  rw [hba, ← hG.emb.rIn_iff, h1] at h5
  have h6 := (h5.trans (H ℙ hP G _ hG _ _ h4 h3))
  refine Iff.trans ?_ h6
  rw [← E.rIn_iff]
  refine iff_of_eq (congrArg _ ?_)
  funext k; fin_cases k
  · exact h3.symm
  · exact hcb.trans (hG.emb_chk b).symm

end Image

section Tower

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {n : ℕ} {δ κ M σ a b : V}
  {φ : L.BoundedFormula Empty 2}

/-- The embedding of the universe in the ultrapower, as an elementary embedding of structures. -/
noncomputable def _root_.SetModel.TowerUF.emb (K : TowerUF V) : V ↪ₑ[L] K.Ult where
  toFun := K.j
  map_formula' m φ c := by
    have key : ∀ {W : Type u} [L.Structure W] (c : Fin m → W),
        (BoundedFormula.relabel Sum.inr φ : L.BoundedFormula Empty m).Realize Empty.elim c ↔
          φ.Realize c :=
      fun c => Formula.realize_relabel_sumInr φ
    exact (key _).symm.trans ((K.realize_j _ c).trans (key _))

/-- Let `V[G] ⊆ V[J]`, for a poset of size less than `δ`. By the generic absoluteness and the
stationary tower correctness, `V[G] ⊨ φ[x, a]` if and only if `φ[x, j(a)]` holds in the
ultrapower. -/
theorem holdsAt_iff_ultrapower (hδ : IsInacc δ) (hl : IsLim δ)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (HoldsAt φ x (G.chkEmb a) ↔ HoldsAt φ (H.chkEmb x) (H.chkEmb (G.chkEmb a))))
    (h2 : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        (HoldsAt φ (π d) (J.chkEmb a) ↔ HoldsAt φ d ((J.uf (.countable hl)).j a)))
    {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hl) π) {ℙ : ForcingNotion V} (hP : SizeLt ℙ.P δ) {G : Generic ℙ}
    {s : J.Ext} (hs : IsImg J.chkEmb G s) {x : G.Ext} {y : (J.uf (.countable hl)).Ult} (hx : x ∈ Rl G.Ext)
    (hxy : hs.emb x = π y) :
    HoldsAt φ x (G.chkEmb a) ↔ HoldsAt φ y ((J.uf (.countable hl)).j a) := by
  obtain ⟨𝕋, h𝕋, J', e, he, he'⟩ := exists_quotient_equiv hs
  have hsize : 𝕋.P ≼ᶜ G.chkEmb δ :=
    (leC_of_subset h𝕋).trans (G.chkEmb.leC
      ((leC_of_subset fun z hz => (mem_condQ.1 hz).1).trans hδ.Vs_leC))
  have h5 := h1 ℙ hP G 𝕋 hsize J' x hx
  have h6 := UP.iff_equiv (P := fun _ c => HoldsAt φ (c 0) (c 1)) (by prove_up) e
    ![J'.chkEmb x, J'.chkEmb (G.chkEmb a)]
  change HoldsAt φ (e (J'.chkEmb x)) (e (J'.chkEmb (G.chkEmb a))) ↔ _ at h6
  rw [he, he', hxy] at h6
  exact h5.trans (h6.symm.trans (h2 J π hπ y
    (mem_Rl.2 (hxy ▸ hs.emb.isReal_iff.2 (mem_Rl.1 hx)))))

/-- **Club many hulls are generically correct**, under the hypotheses (1) and (2) of Theorem 5.2,
for a `Σ_n` formula `φ`, a transitive set `M ∈ V_δ` and a `Σ_{n+5}`-elementary embedding `σ : M → V`
with `σ(b) = a`.

If not, the set of the hulls that are not generically correct is a condition of the countable tower.
Let `J` be generic below it, with the embedding `j : V → N`. The set `j''M` belongs to its image
under `j`, so `j(σ)''j''M` is not generically correct in `N`. But it collapses to `M`, and for a
filter `g ∈ N`, generic over `M` for a poset in `H_κ`, and a real `x ∈ M[g]`, `M[g] ⊨ φ[x, b]` if
and only if `V[g] ⊨ φ[x, a]`, because `σ` lifts, if and only if `V[J] ⊨ φ[x, a]`, by generic
absoluteness, if and only if `N ⊨ φ[x, j(a)]`, by stationary tower correctness. -/
theorem exists_clubCorrect_of_tower (hδ : IsInacc δ) (hδ' : HasStrongEmb δ) (hl : IsLim δ)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (HoldsAt φ x (G.chkEmb a) ↔ HoldsAt φ (H.chkEmb x) (H.chkEmb (G.chkEmb a))))
    (h2 : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        (HoldsAt φ (π d) (J.chkEmb a) ↔ HoldsAt φ d ((J.uf (.countable hl)).j a)))
    (h : HullEmb n κ M σ) (hφ : IsSigmaF n φ) (hM : M ∈ Vs δ) (hb : b ∈ M) (hba : app σ b = a) :
    ∃ F, ClubCorrect φ a κ M σ F := by
  refine exists_clubCorrect_of_not_isStat h fun ⟨hst, hU⟩ => ?_
  -- the set of the hulls that are not generically correct is a condition
  have hS : incH φ a κ M σ ∈ (towerQ δ hl).P :=
    mem_condQ.2 ⟨isTrans_mem_Vs hl (fun x hx => mem_power.2 (mem_incH.1 hx).1) (power_mem_Vs hl hM), hst,
      fun x hx => (mem_incH.1 hx).2.1⟩
  obtain ⟨J, hJ⟩ := exists_generic (towerQ δ hl) hS
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl hδ'
  obtain ⟨u, hu, hu'⟩ := hπ.exists_image hJ
  rw [hU] at hu'
  -- the pointwise image of `M` is not generically correct in the ultrapower
  have h3 : (J.uf (.countable hl)).j (incH φ a κ M σ) = incH φ ((J.uf (.countable hl)).j a)
      ((J.uf (.countable hl)).j κ) ((J.uf (.countable hl)).j M) ((J.uf (.countable hl)).j σ) :=
    (up_j_iff (P := fun _ c => c 0 = incH φ (c 1) (c 2) (c 3) (c 4)) (by prove_up) _
      ![incH φ a κ M σ, a, κ, M, σ]).2 rfl
  rw [h3] at hu
  obtain ⟨-, huω, -, h4⟩ := mem_incH.1 hu
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap (repl M (app σ))
  refine h4 (correct_image J.chkEmb hπ.emb (J.uf (.countable hl)).emb h hφ hb hba huω (fun w => ?_) hc
    fun ℙ hP G s hs x y hx hxy => holdsAt_iff_ultrapower hδ hl h1 h2 hπ
      (.mono (leC_of_subset (h.trans _ (h.hk _ hP))) (hδ.sizeLt_of_mem hM)) hs hx hxy)
  rw [← hπ.emb.mem_iff]
  exact (hu' _).trans (exists_congr fun v => and_congr_right fun _ => hπ.emb.eq_iff)

end Tower

end DerivedModel
