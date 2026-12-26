module

public import DerivedModel.Basic.CollapseOmega

/-!
# The collapse of a cardinal to `ω`

* `countable_of_colOm`: the set `μ` is countable in the extensions by `Col(ω, μ)`.
* `omP_mem_Vs`: the forcing notion `Col(ω, μ)` belongs to `V_l` for a limit ordinal `l > μ`.
* `isLim_of_isCard_omega`: an uncountable cardinal is a limit ordinal.
* `mem_of_leC_Vs`: a cardinal `μ` that injects into a set in `V_l` is less than `l = |V_l|`.
  `sizeLt_of_mem_Vs`: the elements of `V_l` have size less than `l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l μ p n v : V}

/-- A condition has a finite domain. -/
theorem exists_notMem_omP (hp : p ∈ omP μ) : ∃ n, n ∈ (omega : V) ∧ ∀ v, opair n v ∉ p := by
  by_contra hcon
  push Not at hcon
  refine not_omega_leC_of_mem_fins (mem_omP.1 hp).1 (leC_of (F := fun n => opair n (app p n))
    (fun n hn => ?_) fun a b _ _ h => (opair_inj.1 h).1)
  obtain ⟨v, hv⟩ := hcon n hn
  have h1 : app p n = v := by
    have hmem : ∀ y, y ∈ sep (ran p) (fun y => opair n y ∈ p) ↔ y = v := fun y => by
      rw [mem_sep]
      exact ⟨fun hy => (mem_omP.1 hp).2 n y v hy.2 hv, fun hy => hy ▸ ⟨mem_ran.2 ⟨n, hv⟩, hv⟩⟩
    exact ext fun y => by simp [app, hmem]
  show opair n (app p n) ∈ p
  rw [h1]; exact hv

theorem insert_mem_omP (hp : p ∈ omP μ) (hn : n ∈ (omega : V)) (hv : v ∈ μ)
    (h : ∀ w, opair n w ∉ p) : p ∪ upair (opair n v) (opair n v) ∈ omP μ := by
  obtain ⟨h1, h2⟩ := mem_omP.1 hp
  have hm : ∀ {z w : V}, opair z w ∈ p ∪ upair (opair n v) (opair n v) →
      opair z w ∈ p ∨ (z = n ∧ w = v) := fun hz => by
    rcases mem_union.1 hz with hz | hz
    · exact .inl hz
    · exact .inr (opair_inj.1 ((mem_upair.1 hz).elim id id))
  refine mem_omP.2 ⟨insert_mem_fins h1 (opair_mem_prod.2 ⟨hn, hv⟩), fun m a b ha hb => ?_⟩
  rcases hm ha with ha | ⟨rfl, rfl⟩ <;> rcases hm hb with hb | ⟨h3, rfl⟩
  · exact h2 _ _ _ ha hb
  · exact (h a (by rwa [← h3])).elim
  · exact (h b (by assumption)).elim
  · rfl

/-- **The collapse makes `μ` countable.** -/
theorem countable_of_colOm (G : Generic (colOm μ)) : G.chkEmb μ ≼ᶜ omega := by
  have hP : ∀ {p}, p ∈ G → p ∈ omP μ := fun hp => G.mem_P hp
  -- each element of `μ` is a value of the generic function
  have h1 : ∀ v, v ∈ μ → ∃ n, n ∈ (omega : V) ∧ ∃ p, p ∈ G ∧ opair n v ∈ p := fun v hv => by
    obtain ⟨p, h2, hp⟩ := G.meets (sep (omP μ) fun p => ∃ n, n ∈ (omega : V) ∧ opair n v ∈ p)
      fun p hp => by
        obtain ⟨n, hn, h2⟩ := exists_notMem_omP hp
        have h3 := insert_mem_omP hp hn hv h2
        exact ⟨_, (mem_sep).2 ⟨h3, n, hn, mem_union.2 (.inr (mem_upair.2 (.inl rfl)))⟩,
          le_omR.2 ⟨h3, hp, fun z hz => mem_union.2 (.inl hz)⟩⟩
    obtain ⟨-, n, hn, h3⟩ := (mem_sep).1 h2
    exact ⟨n, hn, p, hp, h3⟩
  -- the least place of a value
  let R : G.Ext → G.Ext → Prop := fun v n => n ∈ (omega : G.Ext) ∧ ∃ p, p ∈ G.gen ∧ opair n v ∈ p
  obtain ⟨f, -, hf⟩ := exists_fn (R := R) (G.chkEmb μ) fun v hv => by
    obtain ⟨v, hv', rfl⟩ := G.chkEmb.mem_map.1 hv
    obtain ⟨n, hn, p, hp, h2⟩ := h1 v hv'
    exact ⟨G.chkEmb n, G.chkEmb.mem_omega_iff.2 hn, G.chkEmb p, G.chk_mem_gen.2 hp, by
      rw [← G.chkEmb.map_opair, G.chkEmb.mem_iff]; exact h2⟩
  refine leC_of (F := app f) (fun v hv => (hf v hv).1) fun v w hv hw h2 => ?_
  obtain ⟨-, p, hp, h3⟩ := hf v hv
  obtain ⟨hn, q, hq, h4⟩ := hf w hw
  rw [h2] at h3
  obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
  obtain ⟨q, hq', rfl⟩ := G.mem_gen.1 hq
  obtain ⟨v, hv, rfl⟩ := G.chkEmb.mem_map.1 hv
  obtain ⟨w, hw, rfl⟩ := G.chkEmb.mem_map.1 hw
  obtain ⟨n, hn, h5⟩ := G.chkEmb.exists_omega hn
  have h3' : opair n v ∈ p := by
    rw [← G.chkEmb.mem_iff, G.chkEmb.map_opair, ← h5]; exact h3
  have h4' : opair n w ∈ q := by
    rw [← G.chkEmb.mem_iff, G.chkEmb.map_opair, ← h5]; exact h4
  obtain ⟨r, hr, h6, h7⟩ := G.dir hp' hq'
  rw [(mem_omP.1 (hP hr)).2 n v w ((le_omR.1 h6).2.2 _ h3') ((le_omR.1 h7).2.2 _ h4')]

theorem isLim_of_isCard_omega (hl : IsCard l) (hω : omega ∈ l) : IsLim l := by
  refine ⟨hl.1, ⟨_, hω⟩, fun α hα => ?_⟩
  have hα' := hl.1.mem hα
  refine (hα'.succ.mem_or_subset hl.1).resolve_right fun h => ?_
  -- an infinite ordinal below `l` that has the size of its successor
  have h1 : succ α = l := ext fun z => ⟨fun hz => by
    rcases mem_succ.1 hz with hz | rfl
    · exact hl.1.trans hz hα
    · exact hα, fun hz => h z hz⟩
  have h2 : omega ⊆ α := by
    rcases hα'.mem_or_subset isOrd_omega with h3 | h3
    · have h4 := succ_mem_omega h3
      rw [h1] at h4
      exact (mem_irrefl _ (isOrd_omega.trans hω h4)).elim
    · exact h3
  have h3 := (succ_leC_square (h2 _ empty_mem_omega) (h2 _ (succ_mem_omega empty_mem_omega))).trans
    (square_leC_ord hα' h2)
  rw [h1] at h3
  exact hl.2 α hα h3

theorem fins_mem_Vs {X : V} (hl : IsLim l) (hX : X ∈ Vs l) : fins X ∈ Vs l :=
  isTrans_mem_Vs hl (fun _ hs => mem_power.2 (fins_subset hs)) (power_mem_Vs hl hX)

theorem omP_mem_Vs (hl : IsLim l) (hω : omega ∈ l) (hμ : μ ∈ l) : omP μ ∈ Vs l :=
  isTrans_mem_Vs hl (fun _ hp => (mem_omP.1 hp).1) (fins_mem_Vs hl
    (prod_mem_Vs hl (ord_mem_Vs hl hω) (ord_mem_Vs hl hμ)))

/-- A cardinal that injects into a set in `V_l` is less than `l = |V_l|`. -/
theorem mem_of_leC_Vs (hl : IsLim l) (hlV : Vs l ≼ᶜ l) {X : V} (hX : X ∈ Vs l) (hμ : IsCard μ)
    (h : μ ≼ᶜ X) : μ ∈ l := by
  refine (hμ.1.mem_or_subset hl.1).resolve_right fun h1 => ?_
  have h2 : power X ⊆ Vs l := fun Y hY => isTrans_mem_Vs hl (mem_power.1 hY) hX
  exact not_power_leC X ((((leC_of_subset h2).trans hlV).trans (leC_of_subset h1)).trans h)

theorem sizeLt_of_mem_Vs (hl : IsLim l) (hlV : Vs l ≼ᶜ l) {X : V} (hX : X ∈ Vs l) : SizeLt X l := by
  obtain ⟨μ, hμ, h1, h2⟩ := exists_card X
  exact ⟨μ, mem_of_leC_Vs hl hlV hX hμ h2, h1⟩

end DerivedModel
