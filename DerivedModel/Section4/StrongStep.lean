module

public import DerivedModel.Section4.StrongAbsorb
public import DerivedModel.Section4.StrongClass
public import DerivedModel.Section4.StrongCol

/-!
# One real quantifier for each strong cardinal

* `Prj B n D`: the set `D` arises from the sets in the class `B` by complements, intersections,
  preimages and nested real quantifiers of depth at most `n`.
* `HasTr.of_prj`: let `κ_0 < … < κ_{n-1}` be strong cardinals of `V`, let there be trees in `V` for
  the sets in `B`, and let the sets `P(P(κ_i))` of `V` be countable in `V[G]`. Then there are trees
  in `V[G]` for all sets `D` with `Prj B n D`.

For the quantifier of depth `n + 1` the model `V[G]` is an extension of `V[g]`, for a filter `g`
that collapses `P(P(κ_{n-1}))`. In `V[g]` there are trees for the sets of depth `n`, and `κ_n` is
strong there.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The set `D` arises from the sets in `B` by complements, intersections, preimages and nested real
quantifiers of depth at most `n`. -/
inductive Prj (B : RSet.{u} → Prop) : ℕ → RSet.{u} → Prop
  | base {D} : B D → Prj B 0 D
  | mono {n D} : Prj B n D → Prj B (n + 1) D
  | compl {n D} : Prj B n D → Prj B n D.compl
  | inter {n D D'} : Prj B n D → Prj B n D' → Prj B n (D.inter D')
  | cps {n D} (a : DMap.{u}) : Prj B n D → Prj B n (D.cps a)
  | ex {n D} : Prj B n D → Prj B (n + 1) D.ex

theorem Prj.mono_le {B : RSet.{u} → Prop} {n m : ℕ} (h : n ≤ m) {D : RSet.{u}} (hD : Prj B n D) :
    Prj B m D := by
  induction h with
  | refl => exact hD
  | step _ ih => exact ih.mono

variable {V : Type u} [L.Structure V] [IsZFC V] {B : RSet.{u} → Prop}

theorem HasTr.of_prj_zero (hB : ∀ D, B D → HasTr V D) {D : RSet.{u}} (hD : Prj B 0 D) :
    HasTr V D := by
  suffices h : ∀ n D, Prj B n D → n = 0 → HasTr V D from h 0 D hD rfl
  intro n D hD
  induction hD with
  | base h => exact fun _ => hB _ h
  | mono _ _ => exact fun h => (Nat.succ_ne_zero _ h).elim
  | compl _ ih => exact fun h => (ih h).compl
  | inter _ _ ih ih' => exact fun h => (ih h).inter (ih' h)
  | cps a _ ih => exact fun h => (ih h).cps a
  | ex _ _ => exact fun h => (Nat.succ_ne_zero _ h).elim

/-- A property of the sets of depth `n + 1` that holds for the sets of depth `n` and for the real
quantifier in front of them. -/
theorem Prj.succ_cases {n : ℕ} (h0 : ∀ D, Prj B n D → HasTr V D)
    (h1 : ∀ D, Prj B n D → HasTr V D.ex) {D : RSet.{u}} (hD : Prj B (n + 1) D) : HasTr V D := by
  suffices h : ∀ k D, Prj B k D → k = n + 1 → HasTr V D from h _ D hD rfl
  intro k D hD
  induction hD with
  | base h => exact fun h => (Nat.succ_ne_zero _ h.symm).elim
  | mono h _ => exact fun e => h0 _ (Nat.succ_injective e ▸ h)
  | compl _ ih => exact fun h => (ih h).compl
  | inter _ _ ih ih' => exact fun h => (ih h).inter (ih' h)
  | cps a _ ih => exact fun h => (ih h).cps a
  | ex h _ => exact fun e => h1 _ (Nat.succ_injective e ▸ h)

theorem leC_power (x : V) : x ≼ᶜ power x := leC_of (F := fun p => upair p p)
  (fun p hp => mem_power.2 fun z hz => (mem_upair.1 hz).elim (· ▸ hp) (· ▸ hp))
  fun p q _ _ h => (mem_upair.1 (h ▸ mem_upair.2 (.inl rfl) : p ∈ upair q q)).elim id id

theorem omR_mem_Vs {l μ : V} (hl : IsLim l) (hω : omega ∈ l) (hμ : μ ∈ l) : omR μ ∈ Vs l :=
  have h := omP_mem_Vs hl hω hμ
  isTrans_mem_Vs hl (fun _ hz => ((mem_sep).1 hz).1) (prod_mem_Vs hl h h)

/-- An isomorphism preserves countability. -/
theorem leC_omega_of_map {A : Type u} [L.Structure A] [IsZF A] {B : Type u} [L.Structure B] [IsZF B]
    (E : EndEmb A B) (hE : Function.Surjective E) {x : A} (h : E x ≼ᶜ omega) : x ≼ᶜ omega := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f, rfl⟩ := hE f
  exact ⟨f, E.isInj_iff.1 (by rw [E.map_omega]; exact hf)⟩

/-- **One real quantifier for each strong cardinal.** -/
theorem HasTr.of_prj [Countable V] (hB : ∀ D, B D → HasTr V D) (f : ℕ → V) : ∀ (n : ℕ),
    (∀ i, i < n → IsStrongEmb (f i) ∧ IsOrd (f i)) → (∀ i j, i < j → j < n → f i ∈ f j) →
    ∀ {ℚ : ForcingNotion V} (G : Generic ℚ), (∀ i, i < n → G.chkEmb (power (power (f i))) ≼ᶜ omega) →
      ∀ D, Prj B n D → HasTr G.Ext D := by
  intro n
  induction n with
  | zero => exact fun _ _ _ G _ D hD => (HasTr.of_prj_zero hB hD).ext G
  | succ n ih =>
    intro hf hlt ℚ G hc D hD
    have ih := fun {ℚ : ForcingNotion V} (G : Generic ℚ) =>
      ih (fun i hi => hf i (hi.trans n.lt_succ_self))
        (fun i j hij hj => hlt i j hij (hj.trans n.lt_succ_self)) G
    refine hD.succ_cases (fun D hD => ih G (fun i hi => hc i (hi.trans n.lt_succ_self)) D hD)
      fun D hD => ?_
    obtain ⟨hκ, hκO⟩ := hf n n.lt_succ_self
    rcases n with _ | m
    · exact (HasTr.of_prj_zero hB hD).ex hκ hκO G (hc 0 (Nat.lt_succ_self 0))
    -- the collapse of `P(P(κ))` for the next smaller strong cardinal
    have hin := hκ.isInacc hκO
    have hl := hin.isLim
    have hm : f m ∈ f (m + 1) := hlt m (m + 1) (Nat.lt_succ_self m) (Nat.lt_succ_self _)
    obtain ⟨μ, hμ, hμ1, hμ2⟩ := exists_card (power (power (f m)))
    have hμκ : μ ∈ f (m + 1) := mem_of_leC_Vs hl hin.Vs_leC
      (power_mem_Vs hl (power_mem_Vs hl (ord_mem_Vs hl hm))) hμ hμ2
    have hP : (colOm μ).P ∈ Vs (f (m + 1)) := omP_mem_Vs hl hin.2.1 hμκ
    have hR : (colOm μ).R ∈ Vs (f (m + 1)) := omR_mem_Vs hl hin.2.1 hμκ
    have hPc : power (colOm μ).P ≼ᶜ power (power (f (m + 1))) :=
      (((leC_of_subset fun z hz => isTrans_Vs hl.1 _ (power_mem_Vs hl hP) _ hz).trans hin.Vs_leC).trans
        (leC_power _)).trans (leC_power _)
    obtain ⟨g, 𝕋, G', E, hE, hE'⟩ := G.exists_intermediate (colOm μ)
      ((G.chkEmb.leC hPc).trans (hc _ (Nat.lt_succ_self _)))
    have h1 : HasTr g.Ext D := ih g (fun i hi => by
      have h2 : f i ⊆ f m := by
        rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with h2 | rfl
        · exact (hf m (Nat.lt_succ_of_lt (Nat.lt_succ_self m))).2.1 _
            (hlt i m h2 (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))
        · exact fun z hz => hz
      exact (g.chkEmb.leC ((SetModel.power_leC (SetModel.power_leC (leC_of_subset h2))).trans hμ1)).trans
        (countable_of_colOm g)) D hD
    have hPκ : (colOm μ).P ≼ᶜ f (m + 1) :=
      (leC_of_subset fun z hz => isTrans_Vs hl.1 _ hP _ hz).trans hin.Vs_leC
    refine (h1.ex (hκ.ext hκO hP hR g) (g.chkEmb.isOrd_iff.2 hκO) G' ?_).iso E hE
    refine (G'.chkEmb.leC (g.power_power_leC hPκ (leC_of_subset (hκO.1 _ hin.2.1)))).trans ?_
    refine leC_omega_of_map E hE ?_
    rw [hE']; exact hc _ (Nat.lt_succ_self _)

end DerivedModel
