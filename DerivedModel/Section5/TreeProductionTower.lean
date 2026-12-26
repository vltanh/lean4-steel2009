module

public import DerivedModel.Section5.TreeProductionNames
public import SetModel.UniversallyBaire.CountableSystem
public import SetModel.UniversallyBaire.MissedNames
public import SetModel.StationaryTower.ImageOfTrees

/-!
# The hulls that are not generically correct are not stationary

* `not_isStat_missN`: let `δ` be a Woodin cardinal, and `φ` and `a` a formula and a parameter with
  the properties (1) and (2) of Theorem 5.2. For a limit ordinal `ρ < δ`, the countable sets
  `x ⊆ V_{ρ+1}` that are not generically correct for `φ` (`missN φ a ρ`) do not form a condition of
  the countable tower `ℚ_{<δ}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ a ρ : V}

/-- **The tower argument.** The countable `x ⊆ V_{ρ+1}` with a filter that is generic over the
collapse of `x`, and that contains a condition that forces `φ(τ, a)` for the name `τ` of a real `y`
with `¬ φ(y, a)`, do not form a condition of `ℚ_{<δ}`. -/
theorem not_isStat_missN (hδ : IsInacc δ) (hδ' : HasStrongEmb δ) (hl : IsLim δ)
    (φ : L.BoundedFormula Empty 2)
    (h1 : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P δ → ∀ (G : Generic ℙ) (ℚ : ForcingNotion G.Ext),
      ℚ.P ≼ᶜ G.chkEmb δ → ∀ (H : Generic ℚ) (x : G.Ext), x ∈ Rl G.Ext →
        (HoldsAt φ x (G.chkEmb a) ↔ HoldsAt φ (H.chkEmb x) (H.chkEmb (G.chkEmb a))))
    (h2 : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext),
      J.IsCollapse (.countable hl) π → ∀ d, π d ∈ Rl J.Ext →
        (HoldsAt φ (π d) (J.chkEmb a) ↔ HoldsAt φ d ((J.uf (.countable hl)).j a)))
    (hρ : IsLim ρ) (hρδ : ρ ∈ δ) :
    ¬ (IsStat (missN φ a ρ) ∧ sUnion (missN φ a ρ) = Vs (succ ρ)) := fun ⟨hst, hU⟩ => by
  -- the set of the missed sets is a condition
  have hS : missN φ a ρ ∈ (towerQ δ hl).P := by
    refine mem_condQ.2 ⟨isTrans_mem_Vs hl (fun x hx => mem_power.2 (mem_missN.1 hx).1)
      (power_mem_Vs hl (Vs_mem_Vs hl (hl.2.2 ρ hρδ))), hst, fun x hx => (mem_missN.1 hx).2.1⟩
  obtain ⟨J, hJ⟩ := exists_generic (towerQ δ hl) hS
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl hδ'
  let K := J.uf (.countable hl)
  let E : EndEmb K.Ult J.Ext := hπ.emb
  let i := J.chkEmb
  obtain ⟨u, hu, hu'⟩ := hπ.exists_image hJ
  rw [hU] at hu'
  -- the pointwise image of `V_{ρ+1}` is missed in the ultrapower
  have h3 : K.j (missN φ a ρ) = missN φ (K.j a) (K.j ρ) :=
    (up_j_iff (P := fun _ c => c 0 = missN φ (c 1) (c 2)) (by prove_up) K ![missN φ a ρ, a, ρ]).2 rfl
  obtain ⟨-, -, P, R, τ, s, y, hm⟩ := mem_missN.1 (h3 ▸ hu : u ∈ missN φ (K.j a) (K.j ρ))
  have hju : ∀ {w}, w ∈ u → ∃ v, v ∈ Vs (succ ρ) ∧ w = K.j v := fun {w} hw => by
    obtain ⟨v, hv, h⟩ := (hu' (E w)).1 (E.mem_iff.2 hw)
    exact ⟨v, hv, E.eq_iff.1 h⟩
  have huj : ∀ {v}, v ∈ Vs (succ ρ) → K.j v ∈ u := fun {v} hv =>
    E.mem_iff.1 ((hu' (E (K.j v))).2 ⟨v, hv, rfl⟩)
  obtain ⟨P, -, rfl⟩ := hju hm.P_mem.1
  obtain ⟨R, -, rfl⟩ := hju hm.R_mem.1
  obtain ⟨τ, -, rfl⟩ := hju hm.τ_mem
  have hPρ : P ∈ Vs ρ :=
    (up_j_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) K ![P, ρ]).1 hm.P_mem.2
  let ℙ : ForcingNotion V :=
    ⟨P, R, (up_j_iff (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) K ![P, R]).1 hm.poset⟩
  have hcoh : Coh P R τ :=
    (up_j_iff (P := fun _ c => Coh (c 0) (c 1) (c 2)) (by unfold Coh; prove_up) K ![P, R, τ]).1 hm.coh
  have hjm : ∀ {x y}, K.j x ∈ K.j y ↔ x ∈ y := fun {x y} =>
    up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) K ![x, y]
  have hje : ∀ {x y}, K.j x = K.j y ↔ x = y := fun {x y} =>
    up_j_iff (P := fun _ c => c 0 = c 1) (by prove_up) K ![x, y]
  have hjle : ∀ {p q}, Le (K.j P) (K.j R) (K.j p) (K.j q) ↔ Le P R p q := fun {p q} =>
    up_j_iff (P := fun _ c => Le (c 0) (c 1) (c 2) (c 3)) (by prove_up) K ![P, R, p, q]
  -- the sequence of the conditions, in `V[J]`
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap P
  have hsP : ∀ n, n ∈ (omega : K.Ult) → ∃ p, p ∈ P ∧ app s n = K.j p := fun n hn => by
    obtain ⟨p, -, hp⟩ := hju (hm.func.app_mem hn)
    exact ⟨p, hjm.1 (hp ▸ (hm.desc n hn).2.1), hp⟩
  obtain ⟨t, -, ht⟩ := exists_fn (V := J.Ext)
      (R := fun n x => x ∈ i P ∧ app c x = app (E s) n) omega fun n hn => by
    obtain ⟨n, hn, rfl⟩ := E.exists_omega hn
    obtain ⟨p, hp, h4⟩ := hsP n (E.mem_omega_iff.1 hn)
    exact ⟨i p, i.mem_iff.2 hp, by rw [hc p hp, ← E.map_app, h4]; rfl⟩
  have ht' : ∀ n, n ∈ (omega : K.Ult) → ∃ p, p ∈ P ∧ app s n = K.j p ∧ app t (E n) = i p :=
      fun n hn => by
    obtain ⟨h4, h5⟩ := ht (E n) (E.mem_omega_iff.2 hn)
    obtain ⟨p, hp, h6⟩ := i.mem_map.1 h4
    rw [h6, hc p hp, ← E.map_app] at h5
    exact ⟨p, hp, (E.eq_iff.1 h5).symm, h6⟩
  have hnat : ∀ n, n ∈ (omega : J.Ext) → ∃ k, k ∈ (omega : V) ∧ n = i k ∧ n = E (K.j k) :=
      fun n hn => by
    obtain ⟨k, hk, rfl⟩ := i.exists_omega hn
    exact ⟨k, hk, rfl, (hπ.j_omega hk).symm⟩
  have hjω : ∀ k, k ∈ (omega : V) → K.j k ∈ (omega : K.Ult) := fun k hk => by
    refine E.mem_omega_iff.1 ?_
    rw [show E (K.j k) = i k from hπ.j_omega hk]; exact i.mem_omega_iff.2 hk
  have hyR : IsFunc y omega omega := mem_Rl.1 hm.fail.1
  obtain ⟨G, g, hG, hG0, -, hrd⟩ := exists_isImg_of_seq i (ℙ := ℙ) (τ := τ) (s := t) (y := E y) hcoh
    (fun n hn => by
      obtain ⟨n, hn, rfl⟩ := E.exists_omega hn
      have hn := E.mem_omega_iff.1 hn
      obtain ⟨p, -, h4, h5⟩ := ht' n hn
      obtain ⟨q, -, h6, h7⟩ := ht' _ (succ_mem_omega hn)
      rw [← E.map_succ, h5, h7]
      refine i.le_iff.2 (hjle.1 ?_)
      rw [← h4, ← h6]; exact hm.desc n hn)
    (fun D hD => by
      have hDρ : D ∈ Vs (succ ρ) := by
        rw [Vs_succ hρ.1, mem_power]
        exact fun z hz => isTrans_Vs hρ.1 _ hPρ _ (hD.1 z hz)
      obtain ⟨n, hn, d, hd, hdu, h4⟩ := hm.meets _ (huj hDρ)
        ((up_j_iff (P := fun _ c => Dns (c 0) (c 1) (c 2)) (by unfold Dns; prove_up) K
          ![P, R, D]).2 hD)
      obtain ⟨d, -, rfl⟩ := hju hdu
      obtain ⟨p, -, h5, h6⟩ := ht' n hn
      refine ⟨E n, E.mem_omega_iff.2 hn, d, hjm.1 hd, ?_⟩
      rw [h6]; exact i.le_iff.2 (hjle.1 (h5 ▸ h4)))
    (fun n hn => by
      obtain ⟨k, hk, rfl, h4⟩ := hnat n hn
      obtain ⟨l, hl', h5⟩ := hm.dec _ (hjω k hk)
      obtain ⟨m, hm', h6, h7⟩ := hnat _ (E.mem_omega_iff.2 (hyR.app_mem (hjω k hk)))
      obtain ⟨p, -, h8, h9⟩ := ht' l hl'
      rw [E.eq_iff.1 h7, h8] at h5
      obtain ⟨q, h10, h11⟩ := (up_j_iff (P := fun _ c => Dec (c 0) (c 1) (c 2) (c 3) (c 4) (c 5))
        (by unfold Dec; prove_up) K ![P, R, τ, k, m, p]).1 h5
      refine ⟨E l, E.mem_omega_iff.2 hl', i q, h9 ▸ i.le_iff.2 h10, ?_⟩
      rw [h4, ← E.map_app, h6, ← h4, ← i.map_opair, ← i.map_opair]
      exact i.mem_iff.2 h11) (E.isReal_iff.2 hyR)
  -- the formula holds in `V[G]`, by the forcing theorem
  obtain ⟨p₀, -, h4, h5⟩ := ht' ∅ empty_mem_omega
  have h6 : FcN φ P R τ a p₀ := by
    refine (up_j_iff (P := fun _ d => FcN φ (d 0) (d 1) (d 2) (d 3) (d 4)) (by prove_up) K
      ![P, R, τ, a, p₀]).1 ?_
    change FcN φ (K.j P) (K.j R) (K.j τ) (K.j a) (K.j p₀)
    rw [← h4]; exact hm.forces
  let x : G.Ext := rdn (G.chkEmb τ) G.gen
  have h7 : HoldsAt φ x (G.chkEmb a) :=
    (holdsAt_rdn_iff G).2 ⟨p₀, hG0 p₀ (by rw [← h5, E.map_empty]), h6⟩
  have hx : IsImg.emb hG x = E y := by
    rw [EndEmb.map_rdn, IsImg.emb_chk, IsImg.emb_gen]; exact hrd
  have hxR : x ∈ Rl G.Ext := mem_Rl.2 ((IsImg.emb hG).isReal_iff.1 (hx ▸ E.isReal_iff.2 hyR))
  -- it holds in `V[J]`, by the generic absoluteness, and in the ultrapower
  obtain ⟨𝕋, h𝕋, J', e, he, he'⟩ := exists_quotient_equiv hG
  have hsize : 𝕋.P ≼ᶜ G.chkEmb δ :=
    (leC_of_subset h𝕋).trans (G.chkEmb.leC
      ((leC_of_subset fun z hz => (mem_condQ.1 hz).1).trans hδ.Vs_leC))
  have h8 := (h1 ℙ (hδ.sizeLt_of_mem (Vs_mono hρ.1 hl.1 (hl.1.1 _ hρδ) _ hPρ)) G 𝕋 hsize J' x hxR).1 h7
  have h9 := (UP.iff_equiv (P := fun _ c => HoldsAt φ (c 0) (c 1)) (by prove_up) e
    ![J'.chkEmb x, J'.chkEmb (G.chkEmb a)]).2 h8
  have h10 : HoldsAt φ (π y) (i a) := by
    have h11 : HoldsAt φ (e (J'.chkEmb x)) (e (J'.chkEmb (G.chkEmb a))) := h9
    rw [he, he', hx] at h11
    exact h11
  exact hm.fail.2 ((h2 J π hπ y (mem_Rl.2 (E.isReal_iff.2 hyR))).1 h10)

end DerivedModel
