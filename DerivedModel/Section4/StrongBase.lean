module

public import DerivedModel.Section4.StrongPi2
public import DerivedModel.Section3.ClosureClopen

/-!
# Trees for `Σ¹₂` sets from a strong cardinal

* `StrongAt.exists_isNrm`: the critical point of a strong embedding has a normal ultrafilter.
* `LPred`: a sequence of locally constant properties `P_j` of reals that is defined in the same way
  in all models. `LPred.sig` is the `Σ¹₂` set `{z : ∃ y ∀ y' ∃ j, P_j(⟨⟨z, y⟩, y'⟩)}`.
* `HasTr.sig`: if there is a strong cardinal, then there are pairs of trees for these sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Normal ultrafilters -/

theorem isNrm_iff {V : Type u} [L.Structure V] [IsZF V] {κ U : V} : IsNrm κ U ↔ IsInacc κ ∧
    U ∈ cms κ (Vs κ) ∧ κ ∈ U ∧ (∀ γ, γ ∈ κ → sep κ (fun β => γ ∈ β) ∈ U) ∧
      ∀ F, (∀ α, α ∈ κ → app F α ∈ U) → sep κ (fun β => ∀ α, α ∈ β → β ∈ app F α) ∈ U :=
  ⟨fun h => ⟨h.inacc, mem_cms.2 h.cm, h.self, h.gt, h.diag⟩,
    fun h => ⟨h.1, mem_cms.1 h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

theorem UP.isNrm : UP.{u} fun _ (c : Fin 2 → _) => IsNrm (c 0) (c 1) := by
  simp only [isNrm_iff]; prove_up

section Normal

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l : V} {W : Type u} [L.Structure W] [IsZFC W]
  {i : EndEmb W V} {J : V ↪ₑ[L] W}

/-- The critical point of a strong embedding has a normal ultrafilter. -/
theorem StrongAt.exists_isNrm (h : StrongAt κ l i J) : ∃ U, IsNrm κ U := by
  obtain ⟨d, hd⟩ := h.exists_der
  have hκ := h.isInacc
  obtain ⟨k, hk, hk'⟩ := i.mem_map.1 h.moved
  have hkX : ∀ X, κ ∈ i X ↔ k ∈ X := fun X => by rw [hk', i.mem_iff]
  have hκ' : κ ∈ i (J (Vs κ)) := by
    rw [StrongAt.emb_Vs, hkX]; exact ord_mem_Vs h.isLim_J.1 hk
  obtain ⟨h1, h2⟩ := hd κ hκ'
  have hV : κ ⊆ Vs κ := fun z hz => ord_mem_Vs hκ.isLim hz
  have hsep : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) → sep κ P ⊆ Vs κ :=
    fun hP z hz => hV z ((mem_sep hP).1 hz).1
  have hα : ∀ {α}, α ∈ k → ∃ α', α' ∈ κ ∧ J α' = α := fun {α} hα => by
    have h3 : i α ∈ κ := by rw [hk']; exact i.mem_iff.2 hα
    exact ⟨i α, h3, i.eq_iff.1 (h.crit _ h3)⟩
  refine ⟨app d κ, hκ, mem_cms.1 h1, (h2 _).2 ⟨hV, h.moved⟩, fun γ hγ => (h2 _).2
    ⟨hsep (by prove_def), ?_⟩, fun F hF => (h2 _).2 ⟨hsep (by prove_def), ?_⟩⟩
  · have h3 : J (sep κ fun β => γ ∈ β) = sep (J κ) fun β => J γ ∈ β :=
      UT.map_eq (f := fun _ c => sep (c 0) fun β => c 1 ∈ β) (by prove_up) J ![κ, γ]
    rw [h3, hkX, mem_sep]
    refine ⟨hk, ?_⟩
    rw [← i.mem_iff, ← hk', h.crit γ hγ]; exact hγ
  · have h3 : J (sep κ fun β => ∀ α, α ∈ β → β ∈ app F α) =
        sep (J κ) fun β => ∀ α, α ∈ β → β ∈ app (J F) α :=
      UT.map_eq (f := fun _ c => sep (c 0) fun β => ∀ α, α ∈ β → β ∈ app (c 1) α) (by prove_up) J
        ![κ, F]
    rw [h3, hkX, mem_sep]
    refine ⟨hk, fun α hαk => ?_⟩
    obtain ⟨α, hακ, rfl⟩ := hα hαk
    have h4 := ((h2 _).1 (hF α hακ)).2
    rwa [emb_app, hkX] at h4

/-- The image of a normal ultrafilter is a normal ultrafilter. -/
theorem IsNrm.map {U : V} (h : IsNrm κ U) (J : V ↪ₑ[L] W) : IsNrm (J κ) (J U) :=
  (UP.isNrm.map_iff J ![κ, U]).2 h

end Normal

/-! ### Uniform `Σ¹₂` sets -/

/-- A sequence of locally constant properties of reals that is defined in the same way in all
models. -/
structure LPred where
  /-- The property with the index `j` of the real `x`. -/
  P : ∀ M : ZModel.{u}, M → M → Prop
  dp : ∀ M : ZModel.{u}, DP fun c : Fin 2 → (M : Type u) => P M (c 0) (c 1)
  map : ∀ {A B : ZModel.{u}} (E : EndEmb A B) {j x : A}, j ∈ (omega : A) → x ∈ Rl (A : Type u) →
    (P B (E j) (E x) ↔ P A j x)
  lc : ∀ (M : ZModel.{u}) {j : M}, j ∈ (omega : M) → LCP (P M j)

namespace LPred

variable (Q : LPred.{u})

section Defs

variable {B : Type u} [L.Structure B] [IsZF B]

/-- The property with the index `j` of the real `x`, in the model `B`. -/
def At (j x : B) : Prop := Q.P ⟨B⟩ j x

@[defn] protected theorem _root_.SetModel.DP.lpredAt {Q : LPred.{u}} {n : ℕ} {f g : (Fin n → B) → B}
    (hf : DT f) (hg : DT g) : DP fun c => Q.At (f c) (g c) := DP.comp₂ (Q.dp ⟨B⟩) hf hg

variable (B) in
/-- The finite sequences that are compatible with the failure of all properties. -/
noncomputable def segR : B :=
  sep (prod (FinSeq omega) (prod (FinSeq omega) (FinSeq omega))) fun p => ∀ j, j ∈ dom (pfst p) →
    ∃ s, s ∈ FinSeq (omega : B) ∧ ∃ t, t ∈ FinSeq (omega : B) ∧ ∃ u, u ∈ FinSeq (omega : B) ∧
      (rst s (dom (pfst p)) = pfst p ∧ rst t (dom (pfst p)) = pfst (psnd p) ∧
        rst u (dom (pfst p)) = psnd (psnd p)) ∧ ¬ Q.At j (jn (jn (pad s) (pad t)) (pad u))

theorem opair_mem_segR {s₀ t₀ u₀ : B} : opair s₀ (opair t₀ u₀) ∈ Q.segR B ↔
    (s₀ ∈ FinSeq (omega : B) ∧ t₀ ∈ FinSeq (omega : B) ∧ u₀ ∈ FinSeq (omega : B)) ∧ ∀ j, j ∈ dom s₀ →
      ∃ s, s ∈ FinSeq (omega : B) ∧ ∃ t, t ∈ FinSeq (omega : B) ∧ ∃ u, u ∈ FinSeq (omega : B) ∧
        (rst s (dom s₀) = s₀ ∧ rst t (dom s₀) = t₀ ∧ rst u (dom s₀) = u₀) ∧
          ¬ Q.At j (jn (jn (pad s) (pad t)) (pad u)) := by
  rw [segR, mem_sep]
  simp only [opair_mem_prod, pfst_opair, psnd_opair]

end Defs

variable {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (E : EndEmb A B)

theorem map_at {j x : A} (hj : j ∈ (omega : A)) (hx : x ∈ Rl A) : Q.At (E j) (E x) ↔ Q.At j x :=
  Q.map (A := ⟨A⟩) (B := ⟨B⟩) E hj hx

theorem map_segR : E (Q.segR A) = Q.segR B := by
  have hF : E (FinSeq omega) = FinSeq (omega : B) := by rw [E.map_FinSeq, E.map_omega]
  refine E.eq_of fun p => ⟨fun hp => ?_, ?_⟩
  · obtain ⟨s₀, q, hs₀, hq, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
    obtain ⟨t₀, u₀, ht₀, hu₀, rfl⟩ := mem_prod.1 hq
    obtain ⟨-, h⟩ := (Q.opair_mem_segR).1 hp
    rw [← hF] at hs₀ ht₀ hu₀
    obtain ⟨s₀, hs₁, rfl⟩ := E.mem_map.1 hs₀
    obtain ⟨t₀, ht₁, rfl⟩ := E.mem_map.1 ht₀
    obtain ⟨u₀, hu₁, rfl⟩ := E.mem_map.1 hu₀
    refine ⟨opair s₀ (opair t₀ u₀), (Q.opair_mem_segR).2 ⟨⟨hs₁, ht₁, hu₁⟩, fun j hj => ?_⟩, by
      rw [E.map_opair, E.map_opair]⟩
    obtain ⟨s, hs, t, ht, u, hu, ⟨h1, h2, h3⟩, h4⟩ := h (E j) (by rw [← E.map_dom]; exact E.mem_iff.2 hj)
    rw [← hF] at hs ht hu
    obtain ⟨s, hs₂, rfl⟩ := E.mem_map.1 hs
    obtain ⟨t, ht₂, rfl⟩ := E.mem_map.1 ht
    obtain ⟨u, hu₂, rfl⟩ := E.mem_map.1 hu
    rw [← E.map_dom, ← E.map_rst, E.eq_iff] at h1 h2 h3
    have hs' := (pad_mem hs₂).1
    have ht' := (pad_mem ht₂).1
    have hu' := (pad_mem hu₂).1
    rw [← E.map_pad, ← E.map_pad, ← E.map_pad, ← E.map_jn hs' ht', ← E.map_jn (jn_mem hs' ht') hu', Q.map_at E
      (mem_omega_subset (mem_FinSeq_dom hs₁).1 _ hj) (jn_mem (jn_mem hs' ht') hu')] at h4
    exact ⟨s, hs₂, t, ht₂, u, hu₂, ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨s₀, q, hs₀, hq, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
    obtain ⟨t₀, u₀, ht₀, hu₀, rfl⟩ := mem_prod.1 hq
    obtain ⟨-, h⟩ := (Q.opair_mem_segR).1 hp
    rw [E.map_opair, E.map_opair]
    refine (Q.opair_mem_segR).2 ⟨by rw [← hF, E.mem_iff, E.mem_iff, E.mem_iff]; exact ⟨hs₀, ht₀, hu₀⟩, ?_⟩
    rw [← E.map_dom, E.forall_mem]
    intro j hj
    obtain ⟨s, hs, t, ht, u, hu, ⟨h1, h2, h3⟩, h4⟩ := h j hj
    have hs' := (pad_mem hs).1
    have ht' := (pad_mem ht).1
    have hu' := (pad_mem hu).1
    rw [← hF]
    refine ⟨E s, E.mem_iff.2 hs, E t, E.mem_iff.2 ht, E u, E.mem_iff.2 hu, ?_, ?_⟩
    · rw [← E.map_rst, ← E.map_rst, ← E.map_rst, h1, h2, h3]; exact ⟨rfl, rfl, rfl⟩
    · rwa [← E.map_pad, ← E.map_pad, ← E.map_pad, ← E.map_jn hs' ht', ← E.map_jn (jn_mem hs' ht') hu', Q.map_at E
        (mem_omega_subset (mem_FinSeq_dom hs₀).1 _ hj) (jn_mem (jn_mem hs' ht') hu')]

/-- The `Σ¹₂` set of the sequence of properties, in the model `B`. -/
noncomputable def sigS (B : Type u) [L.Structure B] [IsZF B] : B := sep (Rl B) fun z =>
  ∃ y, y ∈ Rl B ∧ ∀ y', y' ∈ Rl B → ∃ j, j ∈ (omega : B) ∧ Q.At j (jn (jn z y) y')

theorem mem_sigS {z : B} : z ∈ Q.sigS B ↔ z ∈ Rl B ∧
    ∃ y, y ∈ Rl B ∧ ∀ y', y' ∈ Rl B → ∃ j, j ∈ (omega : B) ∧ Q.At j (jn (jn z y) y') := mem_sep

theorem map_sigS (hE : ∀ x, x ∈ Rl B → ∃ a, E a = x) : E (Q.sigS A) = Q.sigS B := by
  rw [sigS, E.map_sep (P' := fun z => ∃ y, y ∈ Rl B ∧ ∀ y', y' ∈ Rl B →
    ∃ j, j ∈ (omega : B) ∧ Q.At j (jn (jn z y) y')) fun z hz => ?_, EndEmb.map_Rl_eq E hE, sigS]
  have key : ∀ y, y ∈ Rl A → ((∀ y', y' ∈ Rl B → ∃ j, j ∈ (omega : B) ∧
      Q.At j (jn (jn (E z) (E y)) y')) ↔ ∀ y', y' ∈ Rl A → ∃ j, j ∈ (omega : A) ∧
        Q.At j (jn (jn z y) y')) := fun y hy => by
    have h1 : ∀ y', y' ∈ Rl A → ((∃ j, j ∈ (omega : B) ∧ Q.At j (jn (jn (E z) (E y)) (E y'))) ↔
        ∃ j, j ∈ (omega : A) ∧ Q.At j (jn (jn z y) y')) := fun y' hy' => by
      rw [← E.map_jn hz hy, ← E.map_jn (jn_mem hz hy) hy']
      constructor
      · rintro ⟨j, hj, h⟩
        obtain ⟨j, hj', rfl⟩ := E.exists_omega hj
        exact ⟨j, hj', (Q.map_at E hj' (jn_mem (jn_mem hz hy) hy')).1 h⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨E j, E.mem_omega_iff.2 hj, (Q.map_at E hj (jn_mem (jn_mem hz hy) hy')).2 h⟩
    constructor
    · exact fun h y' hy' => (h1 y' hy').1 (h _ (E.mem_Rl_iff.2 hy'))
    · intro h y' hy'
      obtain ⟨y', rfl⟩ := hE y' hy'
      have hy' := E.mem_Rl_iff.1 hy'
      exact (h1 y' hy').2 (h y' hy')
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨y, rfl⟩ := hE y hy
    have hy := E.mem_Rl_iff.1 hy
    exact ⟨y, hy, (key y hy).1 h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨E y, E.mem_Rl_iff.2 hy, (key y hy).2 h⟩

/-- The `Σ¹₂` set of the sequence of properties. -/
noncomputable def sig : RSet.{u} where
  S M := Q.sigS M
  sub _ _ h := (Q.mem_sigS.1 h).1
  inv E hE := Q.map_sigS E hE

/-- A set in `Σ¹₂` form. -/
theorem sig12_segR : sig12 omega (Q.segR B) = Q.sigS B := SetModel.ext fun x => by
  rw [mem_sig12, mem_sigS]
  refine and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy =>
    forall_congr' fun z => (imp_congr mem_Rl.symm Iff.rfl).trans (imp_congr_right fun hz => ?_)
  have hw := jn_mem (jn_mem hx hy) hz
  have hF : ∀ {v n}, v ∈ Rl B → n ∈ (omega : B) → rst v n ∈ FinSeq omega ∧ dom (rst v n) = n ∧
      ∀ {w}, w ∈ Rl B → rst w n = rst v n → ∀ {k}, k ⊆ n → rst w k = rst v k := fun {v n} hv hn =>
    have h1 := (mem_Rl.1 hv).rst (mem_omega_subset hn)
    ⟨mem_FinSeq.2 ⟨n, hn, h1⟩, h1.dom_eq, fun {_} _ h2 {k} hk => by rw [← rst_rst hk, h2, rst_rst hk]⟩
  -- a finite sequence that extends an initial segment
  have hext : ∀ {v s n k}, v ∈ Rl B → n ∈ (omega : B) → s ∈ FinSeq omega → rst s n = rst v n → k ⊆ n →
      rst (pad s) k = rst v k := fun {v s n k} hv hn hs h hk => by
    have h1 : n ⊆ dom s := fun i hi => by
      have h2 := (hF hv hn).2.1
      rw [← h2, ← h] at hi
      obtain ⟨a, ha⟩ := mem_dom.1 hi
      exact mem_dom.2 ⟨a, rst_subset _ ha⟩
    refine (hF hv hn).2.2 (pad_mem hs).1 ?_ hk
    rw [← h, ← rst_rst h1, (pad_mem hs).2]
  constructor
  · rintro ⟨n, hn, h⟩
    by_contra hcon
    push Not at hcon
    refine h (Q.opair_mem_segR.2 ⟨⟨(hF hx hn).1, (hF hy hn).1, (hF hz hn).1⟩, fun j hj => ?_⟩)
    rw [(hF hx hn).2.1] at hj ⊢
    have hjω := mem_omega_subset hn j hj
    obtain ⟨k, hk, h1⟩ := Q.lc ⟨B⟩ hjω _ hw
    obtain ⟨m, hm, hnm, hkm⟩ := exists_omega_max hn hk
    have hkm := (isOrd_of_mem_omega hm).1 _ hkm
    refine ⟨_, (hF hx hm).1, _, (hF hy hm).1, _, (hF hz hm).1,
      ⟨rst_rst hnm, rst_rst hnm, rst_rst hnm⟩, fun h2 => hcon j hjω ?_⟩
    have h3 : ∀ {v}, v ∈ Rl B → rst (pad (rst v m)) k = rst v k := fun hv =>
      hext hv hm (hF hv hm).1 (rst_rst (Subset.refl m)) hkm
    have h4 := fun {v} (hv : v ∈ Rl B) => (pad_mem (hF hv hm).1).1
    exact (h1 _ (jn_mem (jn_mem (h4 hx) (h4 hy)) (h4 hz)) (rst_jn_eq (jn_mem hx hy) hz
      (jn_mem (h4 hx) (h4 hy)) (h4 hz) hk (rst_jn_eq hx hy (h4 hx) (h4 hy) hk (h3 hx) (h3 hy))
      (h3 hz))).1 h2
  · rintro ⟨j, hj, h⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk, h1⟩ := Q.lc ⟨B⟩ hj _ hw
    obtain ⟨n, hn, hkn, hjn⟩ := exists_omega_max hk hj
    obtain ⟨-, h2⟩ := Q.opair_mem_segR.1 (hcon n hn)
    rw [(hF hx hn).2.1] at h2
    obtain ⟨s, hs, t, ht, u, hu, ⟨h3, h4, h5⟩, h6⟩ := h2 j hjn
    have hs' := (pad_mem hs).1
    have ht' := (pad_mem ht).1
    have hu' := (pad_mem hu).1
    exact h6 ((h1 _ (jn_mem (jn_mem hs' ht') hu') (rst_jn_eq (jn_mem hx hy) hz (jn_mem hs' ht') hu' hk
      (rst_jn_eq hx hy hs' ht' hk (hext hx hn hs h3 hkn) (hext hy hn ht h4 hkn))
      (hext hz hn hu h5 hkn))).2 h)

end LPred

/-! ### The trees -/

/-- The projection of a tree in a larger model with the same reals. -/
theorem proj_of_range {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZF B]
    (E : EndEmb A B) (hE : ∀ x, x ∈ Rl B → ∃ a, E a = x) {T Y : A} (hT : IsTreeOn T Y) :
    proj (E T) (E Y) = E (proj T Y) := SetModel.ext fun x => by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := hE x (mem_Rl.2 (mem_proj.1 hx).1)
    exact E.mem_iff.2 ((E.mem_proj_iff hT).1 hx)
  · intro hx
    obtain ⟨a, ha, rfl⟩ := E.mem_map.1 hx
    exact (E.mem_proj_iff hT).2 ha

/-- **The base of Corollary 4.7.** If there is a strong cardinal, then for every ordinal `η` there
is a pair of trees for a `Σ¹₂` set and the extensions by forcing notions of size less than `η`: the
Shoenfield tree and the Martin-Solovay tree of the image of the strong cardinal. -/
theorem HasTr.sig {V : Type u} [L.Structure V] [IsZFC V] {κ : V} (hκ : IsStrongEmb κ) (hκO : IsOrd κ)
    (Q : LPred.{u}) : HasTr V Q.sig := fun η hη => by
  obtain ⟨l, hl', hl, W, _, _, i, J, h⟩ := hκ (κ ∪ η) (hκO.union hη)
  have hlt : ∀ {γ}, IsOrd γ → γ ⊆ κ ∪ η → γ ∈ l := fun hγ h2 =>
    ((hγ.subset_iff (hκO.union hη)).1 h2).elim (fun h3 => hl.1.trans h3 hl') fun h3 => h3 ▸ hl'
  have hηl : η ∈ l := hlt hη fun z hz => mem_union.2 (.inr hz)
  have hω : omega ∈ l := hl.1.trans h.isInacc.2.1 (hlt hκO fun z hz => mem_union.2 (.inl hz))
  obtain ⟨U, hU⟩ := h.exists_isNrm
  have hU' := hU.map J
  have hκ' := hU'.inacc
  obtain ⟨c, hc⟩ := FinSeq_omega_leC (V := W)
  let T : W := shT c omega (Q.segR W) (J κ)
  have hT : IsTreeOn T (prod omega (J κ)) := isTreeOn_shT _ _ _ _
  obtain ⟨S, θ, hS, hSc⟩ := hU'.exists_msCompl hT fun s t t' h1 h2 h3 => shT_sim h1 h2 h3
  refine ⟨i (prod omega (J κ)), i θ, i T, i S, i.isTreeOn hT, i.isTreeOn hS, fun ℙ hℙ K => ?_⟩
  -- a copy of the forcing notion in `V_l`
  obtain ⟨α, hα, f, hf⟩ := hℙ
  obtain ⟨𝕊, hP, hR, h1⟩ := Generic.exists_iso ℙ hf
  obtain ⟨K₁, E₁, hE₁, hs⟩ := h1 K
  have hαV : α ∈ Vs l := ord_mem_Vs hl (hl.1.trans hα hηl)
  obtain ⟨ℙ', K', E, hP', -, hE, hE'⟩ := h.exists_pullK hl hω K₁ (isTrans_mem_Vs hl hP hαV)
    (isTrans_mem_Vs hl hR (prod_mem_Vs hl hαV hαV))
  have hE' : ∀ x, x ∈ Rl K₁.Ext → ∃ a, E a = x := fun x hx => hE' x (mem_Rl.1 hx)
  -- the trees in the extension of `W`
  have h2 : proj (K'.chkEmb T) (K'.chkEmb (prod omega (J κ))) = Q.sigS K'.Ext := by
    rw [K'.chkEmb.map_shT, K'.chkEmb.map_prod, K'.chkEmb.map_omega, Q.map_segR, ← projM_omega,
      projM_shT ?_ (K'.chkEmb.isOrd_iff.2 hκ'.isLim.1) ?_, Q.sig12_segR]
    · rw [← K'.chkEmb.map_omega, ← K'.chkEmb.map_FinSeq, K'.chkEmb.isInj_iff]; exact hc
    · have h3 := MS.not_leC_chk K' hκ'.1.isCard (hκ'.sizeLt_of_mem hP') hκ'.isLim.1 (Subset.refl _)
        (hκ'.1.isCard.2 _ hκ'.2.1)
      rwa [K'.chkEmb.map_omega] at h3
  have h3 : proj (K'.chkEmb S) (K'.chkEmb θ) = Rl K'.Ext \ Q.sigS K'.Ext := SetModel.ext fun x => by
    rw [mem_sdiff, ← h2]
    constructor
    · intro hx
      have hx' := (mem_proj.1 hx).1
      exact ⟨mem_Rl.2 hx', (hSc ℙ' hP' K' x hx').1 hx⟩
    · rintro ⟨hx, hx'⟩
      exact (hSc ℙ' hP' K' x (mem_Rl.1 hx)).2 hx'
  have h4 : ∀ {T Y : W}, IsTreeOn T Y → proj (K₁.chkEmb (i T)) (K₁.chkEmb (i Y)) =
      E (proj (K'.chkEmb T) (K'.chkEmb Y)) := fun {T Y} hT => by
    rw [← hE, ← hE]; exact proj_of_range E hE' (K'.chkEmb.isTreeOn hT)
  have h5 : ∀ {T Y : V} {X : K.Ext}, IsTreeOn T Y →
      proj (K₁.chkEmb T) (K₁.chkEmb Y) = E₁ X → proj (K.chkEmb T) (K.chkEmb Y) = X :=
    fun {T Y X} hT h6 => by
      rw [← hE₁, ← hE₁, proj_of_range E₁ (fun x _ => hs x) (K.chkEmb.isTreeOn hT), E₁.eq_iff] at h6
      exact h6
  constructor
  · refine h5 (i.isTreeOn hT) ?_
    rw [h4 hT, h2, Q.map_sigS E hE']
    exact (Q.map_sigS E₁ fun x _ => hs x).symm
  · refine h5 (i.isTreeOn hS) ?_
    rw [h4 hS, h3, E.map_sdiff, Q.map_sigS E hE', EndEmb.map_Rl_eq E hE', E₁.map_sdiff,
      EndEmb.map_Rl_eq E₁ fun x _ => hs x]
    exact congrArg _ (Q.map_sigS E₁ fun x _ => hs x).symm

end DerivedModel
