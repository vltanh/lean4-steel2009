module

public import DerivedModel.Section2.RegularityArith

/-!
# Null sets and closed sets in the Cantor space of a model

The points of the space are the subsets `u` of `ω`, and the basic open sets are given by the nodes
`(n, v)` with `n ∈ ω` and `v ⊆ n`: the point `u` extends the node if `u ∩ n = v`. The measure is the
one for which the node `(n, v)` has the measure `2^{-n}`.

* `trc K m`: the set of the restrictions `u ∩ m` of the points `u ∈ K`.
* `hit W m`: the set of the `t ⊆ m` that extend a node of `W` of length at most `m`. The measure of the
  open set given by `W` is the supremum of `|hit W m| / 2^m`.
* `SmallC W X`: this measure is at most `1 / |X|`, for a finite set `X`.
* `NullC N`: the set `N` has the outer measure `0`. `ClosedC K`: the set `K` is closed.
* `NullC.sUnion`: a countable union of null sets is null.
* `exists_konig`: König's lemma for the nodes. `ClosedC.exists_disjoint`: disjoint closed sets have
  disjoint sets of restrictions to some `m`. This is the compactness of the space.
* `not_nullC_power`: the whole space is not null.
* `leC_omega_of_disjoint`: a set of pairwise disjoint closed sets that are not null is countable.
* `exists_closed_subset`: if the difference of a closed set and the union of countably many closed
  sets is not null, then it contains a closed set that is not null.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V]

/-- The set of the restrictions of the elements of `K` to `m`. -/
noncomputable def trc (K m : V) : V := repl K fun x => x ∩ m

@[defn] protected theorem _root_.SetModel.DT.trc {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => trc (f c) (g c) := by unfold DerivedModel.trc; prove_def

theorem mem_trc {K m t : V} : t ∈ trc K m ↔ ∃ x, x ∈ K ∧ t = x ∩ m := by rw [trc, mem_repl]

/-- The subsets of `m` that extend a node of `W`. -/
noncomputable def hit (W m : V) : V :=
  sep (power m) fun t => ∃ n, n ∈ (omega : V) ∧ n ⊆ m ∧ opair n (t ∩ n) ∈ W

@[defn] protected theorem _root_.SetModel.DT.hit {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => hit (f c) (g c) := by unfold DerivedModel.hit; prove_def

theorem mem_hit {W m t : V} : t ∈ hit W m ↔
    t ⊆ m ∧ ∃ n, n ∈ (omega : V) ∧ n ⊆ m ∧ opair n (t ∩ n) ∈ W := by rw [hit, mem_sep, mem_power]

/-- The open set given by the nodes in `W` has at most the measure `1 / |X|`. -/
def SmallC (W X : V) : Prop := ∀ m, m ∈ (omega : V) → prod (hit W m) X ≼ᶜ power m

@[defn] protected theorem _root_.SetModel.DP.smallC {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DP fun c => SmallC (f c) (g c) := by unfold DerivedModel.SmallC; prove_def

/-- Each element of `N` extends a node of `W`. -/
def CovC (W N : V) : Prop := ∀ u, u ∈ N → ∃ n, n ∈ (omega : V) ∧ opair n (u ∩ n) ∈ W

@[defn] protected theorem _root_.SetModel.DP.covC {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DP fun c => CovC (f c) (g c) := by unfold DerivedModel.CovC; prove_def

/-- The set `N` has the outer measure `0`. -/
def NullC (N : V) : Prop := ∀ k, k ∈ (omega : V) → ∃ W, SmallC W (power k) ∧ CovC W N

@[defn] protected theorem _root_.SetModel.DP.nullC {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => NullC (f c) := by unfold DerivedModel.NullC; prove_def

/-- The set `K` of subsets of `ω` is closed. -/
def ClosedC (K : V) : Prop := K ⊆ power omega ∧
  ∀ u, u ⊆ (omega : V) → (∀ m, m ∈ (omega : V) → u ∩ m ∈ trc K m) → u ∈ K

@[defn] protected theorem _root_.SetModel.DP.closedC {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => ClosedC (f c) := by unfold DerivedModel.ClosedC; prove_def

theorem inter_inter_of_subset {x m n : V} (h : n ⊆ m) : (x ∩ m) ∩ n = x ∩ n := SetModel.ext fun z => by
  simp only [mem_inter]
  exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, h z h1.2⟩, h1.2⟩⟩

theorem inter_eq_self {x m : V} (h : x ⊆ m) : x ∩ m = x := SetModel.ext fun z => by
  rw [mem_inter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h z h1⟩⟩

theorem inter_mem_trc {K x : V} (m : V) (hx : x ∈ K) : x ∩ m ∈ trc K m := mem_trc.2 ⟨x, hx, rfl⟩

theorem trc_down {K t m n : V} (ht : t ∈ trc K m) (h : n ⊆ m) : t ∩ n ∈ trc K n := by
  obtain ⟨x, hx, rfl⟩ := mem_trc.1 ht
  rw [inter_inter_of_subset h]; exact inter_mem_trc n hx

theorem trc_subset {K m : V} : trc K m ⊆ power m := fun t ht => by
  obtain ⟨x, -, rfl⟩ := mem_trc.1 ht; exact mem_power.2 fun z hz => (mem_inter.1 hz).2

theorem trc_mono {K K' m : V} (h : K ⊆ K') : trc K m ⊆ trc K' m := fun t ht => by
  obtain ⟨x, hx, rfl⟩ := mem_trc.1 ht; exact inter_mem_trc m (h x hx)

theorem NullC.mono {N N' : V} (h : N' ⊆ N) (hN : NullC N) : NullC N' := fun k hk =>
  let ⟨W, h1, h2⟩ := hN k hk; ⟨W, h1, fun u hu => h2 u (h u hu)⟩

/-! ### Closed sets -/

theorem closedC_power : ClosedC (power (omega : V)) := ⟨Subset.refl _, fun _ hu _ => mem_power.2 hu⟩

theorem closedC_empty : ClosedC (∅ : V) := ⟨fun z hz => (notMem_empty z hz).elim, fun u _ h => by
  obtain ⟨x, hx, -⟩ := mem_trc.1 (h ∅ empty_mem_omega); exact (notMem_empty x hx).elim⟩

theorem ClosedC.inter {K K' : V} (hK : ClosedC K) (hK' : ClosedC K') : ClosedC (K ∩ K') :=
  ⟨fun z hz => hK.1 z (mem_inter.1 hz).1, fun u hu h => mem_inter.2
    ⟨hK.2 u hu fun m hm => trc_mono (fun _ hz => (mem_inter.1 hz).1) _ (h m hm),
      hK'.2 u hu fun m hm => trc_mono (fun _ hz => (mem_inter.1 hz).2) _ (h m hm)⟩⟩

theorem closedC_singleton {v : V} (hv : v ⊆ omega) : ClosedC (upair v v) := by
  have h : ∀ z, z ∈ upair v v ↔ z = v := fun z => by rw [mem_upair, or_self]
  refine ⟨fun z hz => mem_power.2 ((h z).1 hz ▸ hv), fun u hu h1 => (h u).2 (SetModel.ext fun z => ?_)⟩
  have key : ∀ m, m ∈ (omega : V) → u ∩ m = v ∩ m := fun m hm => by
    obtain ⟨x, hx, h2⟩ := mem_trc.1 (h1 m hm); rwa [(h x).1 hx] at h2
  constructor
  · intro hz
    have := key _ (succ_mem_omega (hu z hz))
    exact (mem_inter.1 (this ▸ mem_inter.2 ⟨hz, mem_succ.2 (.inr rfl)⟩ : z ∈ v ∩ succ z)).1
  · intro hz
    have := key _ (succ_mem_omega (hv z hz))
    exact (mem_inter.1 (this ▸ mem_inter.2 ⟨hz, mem_succ.2 (.inr rfl)⟩ : z ∈ u ∩ succ z)).1

/-- Two points with the same restrictions are equal. -/
theorem eq_of_inter_eq {u v : V} (hu : u ⊆ omega) (hv : v ⊆ omega)
    (h : ∀ m, m ∈ (omega : V) → u ∩ m = v ∩ m) : u = v := by
  have h1 := (closedC_singleton hv).2 u hu fun m hm => by
    rw [h m hm]; exact inter_mem_trc m (by simp)
  rwa [mem_upair, or_self] at h1

open Classical in
/-- **König's lemma.** If a property `B n v` of nodes is closed under restriction and some node of each
length has it, then all restrictions of some point have it. -/
theorem exists_konig {B : V → V → Prop} (hBd : DP fun c : Fin 2 → V => B (c 0) (c 1))
    (hsub : ∀ n v, B n v → v ⊆ n)
    (hdown : ∀ m n v, m ∈ (omega : V) → n ∈ (omega : V) → n ⊆ m → B m v → B n (v ∩ n))
    (h0 : ∀ n, n ∈ (omega : V) → ∃ v, B n v) :
    ∃ u, u ⊆ (omega : V) ∧ ∀ n, n ∈ (omega : V) → B n (u ∩ n) := by
  have hB' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => B (f c) (g c) :=
    fun hf hg => DP.comp₂ hBd hf hg
  -- the nodes with extensions of every length
  let Gd : V → V → Prop := fun m v => ∀ l, l ∈ (omega : V) → m ⊆ l → ∃ t, B l t ∧ t ∩ m = v
  let T : V → V → V := fun i r => if Gd (succ i) r then r else r ∪ upair i i
  have hT : DT fun c : Fin 2 → V => T (c 0) (c 1) :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  let v : V → V := natRec ∅ T
  have hv0 : v ∅ = ∅ := natRec_empty hT
  have hvs : ∀ i, i ∈ (omega : V) → v (succ i) = T i (v i) := fun i hi => natRec_succ hT hi
  have hvd : DT fun c : Fin 1 → V => v (c 0)  := by
    have hT' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => T (f c) (g c) :=
      fun {n f g} hf hg => hT.subst (t := ![f, g]) fun i => by fin_cases i <;> assumption
    exact .natRec (by prove_def) (hT' (by prove_def) (by prove_def)) (.var 0)
  have hvd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => v (f c) :=
    fun hf => hvd.subst (t := fun _ => _) fun _ => hf
  -- the restriction of a set to `i + 1`
  have hin : ∀ t i : V, t ∩ succ i = if i ∈ t then (t ∩ i) ∪ upair i i else t ∩ i := fun t i => by
    refine SetModel.ext fun z => ?_
    split_ifs with h1
    · rw [mem_inter, mem_succ, mem_union, mem_inter, mem_upair, or_self]
      constructor
      · rintro ⟨h2, h3 | rfl⟩
        · exact .inl ⟨h2, h3⟩
        · exact .inr rfl
      · rintro (h2 | rfl)
        · exact ⟨h2.1, .inl h2.2⟩
        · exact ⟨h1, .inr rfl⟩
    · rw [mem_inter, mem_succ, mem_inter]
      constructor
      · rintro ⟨h2, h3 | rfl⟩
        · exact ⟨h2, h3⟩
        · exact (h1 h2).elim
      · exact fun h2 => ⟨h2.1, .inl h2.2⟩
  have hGd : ∀ i, i ∈ (omega : V) → Gd i (v i) := fun i hi => by
    refine omega_induction (P := fun i => Gd i (v i)) (by prove_def) ?_ (fun i hi ih => ?_) hi
    · intro l hl _
      obtain ⟨t, ht⟩ := h0 l hl
      exact ⟨t, ht, by rw [hv0]; exact SetModel.ext fun z => by rw [mem_inter]; simp [notMem_empty]⟩
    · show Gd (succ i) (v (succ i))
      rw [hvs i hi]
      by_cases h1 : Gd (succ i) (v i)
      · rw [show T i (v i) = v i from ite_eq_left h1]; exact h1
      · rw [show T i (v i) = v i ∪ upair i i from ite_eq_right h1]
        intro l hl hil
        have h1' : ∃ l', l' ∈ (omega : V) ∧ succ i ⊆ l' ∧
            ∀ t, B l' t → t ∩ succ i ≠ v i := by
          by_contra h2
          refine h1 fun l' hl' hil' => ?_
          by_contra h3
          exact h2 ⟨l', hl', hil', fun t ht ht' => h3 ⟨t, ht, ht'⟩⟩
        obtain ⟨l', hl', hil', h2⟩ := h1'
        obtain ⟨N, hN, hlN, hl'N⟩ : ∃ N : V, N ∈ (omega : V) ∧ l ⊆ N ∧ l' ⊆ N :=
          (omega_total hl hl').elim (fun h => ⟨l', hl', h, Subset.refl _⟩)
            fun h => ⟨l, hl, Subset.refl _, h⟩
        have hiN : i ⊆ N := fun z hz => hlN z (hil z (mem_succ.2 (.inl hz)))
        obtain ⟨t, ht, ht'⟩ := ih N hN hiN
        have h3 := h2 (t ∩ l') (hdown _ _ _ hN hl' hl'N ht)
        rw [inter_inter_of_subset hil', hin] at h3
        refine ⟨t ∩ l, hdown _ _ _ hN hl hlN ht, ?_⟩
        rw [inter_inter_of_subset hil, hin]
        by_cases h4 : i ∈ t
        · rw [ite_eq_left h4, ht']
        · rw [ite_eq_right h4] at h3; exact (h3 ht').elim
  have hvsub : ∀ i, i ∈ (omega : V) → v i ⊆ i := fun i hi => by
    obtain ⟨t, -, ht⟩ := hGd i hi i hi (Subset.refl i)
    exact ht ▸ fun z hz => (mem_inter.1 hz).2
  have hstep : ∀ i, i ∈ (omega : V) → v (succ i) ∩ i = v i := fun i hi => by
    rw [hvs i hi]
    by_cases h1 : Gd (succ i) (v i)
    · rw [show T i (v i) = v i from ite_eq_left h1]; exact inter_eq_self (hvsub i hi)
    · rw [show T i (v i) = v i ∪ upair i i from ite_eq_right h1]
      refine SetModel.ext fun z => ?_
      rw [mem_inter, mem_union, mem_upair, or_self]
      constructor
      · rintro ⟨h2 | rfl, h3⟩
        · exact h2
        · exact (mem_irrefl _ h3).elim
      · exact fun h2 => ⟨.inl h2, hvsub i hi z h2⟩
  have hcoh : ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → n ⊆ m → v m ∩ n = v n :=
      fun n m hn hm => by
    refine omega_induction (P := fun m => n ⊆ m → v m ∩ n = v n) (by prove_def) (fun h1 => ?_)
      (fun m hm ih h1 => ?_) hm
    · obtain rfl : n = ∅ := Subset.antisymm h1 fun z hz => (notMem_empty z hz).elim
      exact inter_eq_self (hvsub _ hn)
    · rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega (succ_mem_omega hm))
        with h2 | h2
      · have h3 : n ⊆ m := (mem_succ.1 h2).elim (fun h => (isOrd_of_mem_omega hm).1 n h)
          fun h => h ▸ Subset.refl _
        rw [← inter_inter_of_subset h3, hstep m hm, ih h3]
      · rw [Subset.antisymm h1 h2]; exact inter_eq_self (hvsub _ (succ_mem_omega hm))
  -- the union of the nodes
  have hu : ∀ n, n ∈ (omega : V) → bigU omega v ∩ n = v n := fun n hn => by
    refine SetModel.ext fun z => ?_
    rw [mem_inter, mem_bigU hvd]
    constructor
    · rintro ⟨⟨m, hm, h1⟩, h2⟩
      rcases omega_total hn hm with h3 | h3
      · rw [← hcoh n m hn hm h3]; exact mem_inter.2 ⟨h1, h2⟩
      · rw [← hcoh m n hm hn h3] at h1; exact (mem_inter.1 h1).1
    · exact fun h1 => ⟨⟨n, hn, h1⟩, hvsub n hn z h1⟩
  have hus : bigU omega v ⊆ (omega : V) := fun z hz => by
    obtain ⟨m, hm, h1⟩ := (mem_bigU hvd).1 hz
    exact mem_omega_subset hm z (hvsub m hm z h1)
  refine ⟨bigU omega v, hus, fun n hn => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hGd n hn n hn (Subset.refl n)
  rw [inter_eq_self (hsub _ _ ht)] at ht'
  rw [hu n hn, ← ht']; exact ht

/-- **Compactness.** Disjoint closed sets have disjoint sets of restrictions to some `m`. -/
theorem ClosedC.exists_disjoint {K K' : V} (hK : ClosedC K) (hK' : ClosedC K')
    (h : ∀ u, u ∈ K → u ∉ K') :
    ∃ m, m ∈ (omega : V) ∧ ∀ t, t ∈ trc K m → t ∉ trc K' m := by
  by_contra hcon
  obtain ⟨u, hu, h1⟩ := exists_konig (B := fun n v => v ∈ trc K n ∧ v ∈ trc K' n) (by prove_def)
    (fun n v h => mem_power.1 (trc_subset _ h.1))
    (fun m n v _ _ hnm h => ⟨trc_down h.1 hnm, trc_down h.2 hnm⟩) fun m hm => by
      by_contra h1; exact hcon ⟨m, hm, fun t ht ht' => h1 ⟨t, ht, ht'⟩⟩
  exact h u (hK.2 u hu fun n hn => (h1 n hn).1) (hK'.2 u hu fun n hn => (h1 n hn).2)

end Defs

/-! ### Counting -/

section Counting

variable [IsZFC V]

theorem trc_fi {K m : V} (hm : m ∈ (omega : V)) : Fi (trc K m) :=
  (fi_of_mem_omega hm).power.subset trc_subset

theorem hit_fi {W m : V} (hm : m ∈ (omega : V)) : Fi (hit W m) :=
  (fi_of_mem_omega hm).power.subset fun _ ht => mem_power.2 (mem_hit.1 ht).1

theorem nc_pos {a x : V} (ha : Fi a) (hx : x ∈ a) : 0 < nc a := by
  refine not_le.1 fun h => ?_
  rw [← nc_empty, nc_le_iff ha (fi_of_mem_omega empty_mem_omega)] at h
  obtain ⟨f, hf, -⟩ := h
  exact notMem_empty _ (hf.app_mem hx)

theorem nm_one_le {a : Nm V} (h : 0 < a) : 1 ≤ a := by
  have := nm_lt_iff.1 h; rwa [zero_add] at this

theorem smallC_iff {W X : V} (hX : Fi X) :
    SmallC W X ↔ ∀ m : Nm V, nc (hit W m.1) * nc X ≤ pow2 m := by
  have h : ∀ m : Nm V, nc (hit W m.1) * nc X ≤ pow2 m ↔ prod (hit W m.1) X ≼ᶜ power m.1 := fun m => by
    rw [← nc_prod (hit_fi m.2) hX]
    exact nc_le_iff ((hit_fi m.2).prod hX) (nm_fi m).power
  exact ⟨fun h1 m => (h m).2 (h1 m.1 m.2), fun h1 m hm => (h ⟨m, hm⟩).1 (h1 ⟨m, hm⟩)⟩

/-- Subsets of `m` with a restriction to `n` in `A`: their number is `|A| · 2^{m-n}`. -/
theorem nc_ext_le {A : V} {n m : Nm V} (hnm : n.1 ⊆ m.1) (hA : A ⊆ power n.1) :
    nc (sep (power m.1) fun t => t ∩ n.1 ∈ A) * pow2 n ≤ nc A * pow2 m := by
  have hm := (nm_fi m).power
  have hE : sep (power m.1) (fun t => t ∩ n.1 ∈ A) ⊆ power m.1 := fun t ht => ((mem_sep).1 ht).1
  have hA' := (nm_fi n).power.subset hA
  show nc _ * nc (power n.1) ≤ nc A * nc (power m.1)
  rw [← nc_prod (hm.subset hE) (nm_fi n).power, ← nc_prod hA' hm,
    nc_le_iff ((hm.subset hE).prod (nm_fi n).power) (hA'.prod hm)]
  refine leC_of (F := fun p => opair (pfst p ∩ n.1) (psnd p ∪ (pfst p \ n.1))) (fun p hp => ?_)
    fun p q hp hq h => ?_
  · obtain ⟨t, s, ht, hs, rfl⟩ := mem_prod.1 hp
    obtain ⟨h1, h2⟩ := (mem_sep).1 ht
    rw [pfst_opair, psnd_opair]
    refine opair_mem_prod.2 ⟨h2, mem_power.2 fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact hnm z (mem_power.1 hs z hz)
    · exact mem_power.1 h1 z (mem_sdiff.1 hz).1
  · obtain ⟨t, s, ht, hs, rfl⟩ := mem_prod.1 hp
    obtain ⟨t', s', ht', hs', rfl⟩ := mem_prod.1 hq
    simp only [pfst_opair, psnd_opair, opair_inj] at h
    obtain ⟨h1, h2⟩ := h
    have key : ∀ {t s t' s' : V}, s ∈ power n.1 → s' ∈ power n.1 → t ∩ n.1 = t' ∩ n.1 →
        s ∪ (t \ n.1) = s' ∪ (t' \ n.1) → t ⊆ t' ∧ s ⊆ s' := fun {t s t' s'} hs hs' h1 h2 => by
      constructor
      · intro z hz
        by_cases hzn : z ∈ n.1
        · exact (mem_inter.1 (h1 ▸ mem_inter.2 ⟨hz, hzn⟩ : z ∈ t' ∩ n.1)).1
        · have h3 : z ∈ s' ∪ (t' \ n.1) := h2 ▸ mem_union.2 (.inr (mem_sdiff.2 ⟨hz, hzn⟩))
          rcases mem_union.1 h3 with h4 | h4
          · exact (hzn (mem_power.1 hs' z h4)).elim
          · exact (mem_sdiff.1 h4).1
      · intro z hz
        have h3 : z ∈ s' ∪ (t' \ n.1) := h2 ▸ mem_union.2 (.inl hz)
        exact (mem_union.1 h3).resolve_right fun h4 => (mem_sdiff.1 h4).2 (mem_power.1 hs z hz)
    obtain ⟨h3, h4⟩ := key hs hs' h1 h2
    obtain ⟨h5, h6⟩ := key hs' hs h1.symm h2.symm
    rw [Subset.antisymm h3 h5, Subset.antisymm h4 h6]

/-- The measure of a union of open sets is at most the sum of the measures. -/
theorem smallC_bigU {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) {X : V} (hX : Fi X)
    (h : ∀ i m : Nm V, nc (hit (F i.1) m.1) * (nc X * (2 * pow2 i)) ≤ pow2 m) :
    SmallC (bigU omega F) X := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  refine (smallC_iff hX).2 fun m => ?_
  set x := nc X with hx
  rcases (nm_zero_le x).eq_or_lt with hx0 | hx0
  · rw [← hx0, mul_zero]; exact nm_zero_le _
  let A : V → V := fun l => bigU l fun i => hit (F i) m.1
  have hA : ∀ l z, z ∈ A l ↔ ∃ i, i ∈ l ∧ z ∈ hit (F i) m.1 := fun l z => mem_bigU
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => by
    simp only [A]; prove_def
  have hAfi : ∀ l, l ∈ (omega : V) → Fi (A l) := fun l hl => (nm_fi m).power.subset fun z hz => by
    obtain ⟨i, -, h1⟩ := (hA l z).1 hz; exact mem_power.2 (mem_hit.1 h1).1
  have key : ∀ l : Nm V, nc (A l.1) * x * pow2 (nc l.1) + pow2 m ≤ pow2 m * pow2 (nc l.1) :=
      fun l => by
    refine nm_induction (P := fun l => nc (A l) * nc X * pow2 (nc l) + pow2 m ≤ pow2 m * pow2 (nc l))
      (by prove_def) ?_ (fun l ih => ?_) l
    · have h1 : A (0 : Nm V).1 = ∅ := SetModel.ext fun z => ⟨fun hz => by
        obtain ⟨i, hi, -⟩ := (hA _ z).1 hz; exact (notMem_empty i hi).elim,
          fun hz => (notMem_empty z hz).elim⟩
      rw [h1, nc_self, nc_empty, pow2_zero, zero_mul, zero_mul, zero_add, mul_one]
    · rw [nc_self] at ih ⊢
      have h1 : A (l + 1).1 = A l.1 ∪ hit (F l.1) m.1 := SetModel.ext fun z => by
        rw [hA, mem_union, hA, nm_succ]
        constructor
        · rintro ⟨i, hi, h1⟩
          rcases mem_succ.1 hi with h2 | rfl
          · exact .inl ⟨i, h2, h1⟩
          · exact .inr h1
        · rintro (⟨i, hi, h1⟩ | h1)
          · exact ⟨i, mem_succ.2 (.inl hi), h1⟩
          · exact ⟨_, mem_succ.2 (.inr rfl), h1⟩
      have h2 : nc (A (l + 1).1) ≤ nc (A l.1) + nc (hit (F l.1) m.1) := by
        rw [h1]; exact nc_union_le (hAfi _ l.2) (hit_fi m.2)
      have h3 := h l m
      rw [pow2_succ]
      calc nc (A (l + 1).1) * nc X * (2 * pow2 l) + pow2 m
          ≤ (nc (A l.1) + nc (hit (F l.1) m.1)) * nc X * (2 * pow2 l) + pow2 m := by gcongr
        _ = 2 * (nc (A l.1) * nc X * pow2 l) + pow2 m +
            nc (hit (F l.1) m.1) * (nc X * (2 * pow2 l)) := by ring
        _ ≤ 2 * (nc (A l.1) * nc X * pow2 l) + pow2 m + pow2 m := by gcongr
        _ = 2 * (nc (A l.1) * nc X * pow2 l + pow2 m) := by ring
        _ ≤ 2 * (pow2 m * pow2 l) := by gcongr
        _ = pow2 m * (2 * pow2 l) := by ring
  have h1 : hit (bigU omega F) m.1 ⊆ A m.1 := fun t ht => by
    obtain ⟨h2, n, hn, hnm, h3⟩ := mem_hit.1 ht
    obtain ⟨i, hi, h4⟩ := (mem_bigU hF).1 h3
    have h5 : t ∈ hit (F i) m.1 := mem_hit.2 ⟨h2, n, hn, hnm, h4⟩
    refine (hA _ t).2 ⟨i, ?_, h5⟩
    by_contra h6
    have h7 : m ≤ (⟨i, hi⟩ : Nm V) := not_lt.1 fun h => h6 (nm_lt_iff_mem.1 h)
    have h8 := h ⟨i, hi⟩ m
    have h9 : 1 * (1 * (2 * pow2 (⟨i, hi⟩ : Nm V))) ≤ pow2 (⟨i, hi⟩ : Nm V) :=
      (mul_le_mul' (nm_one_le (nc_pos (hit_fi m.2) h5)) (mul_le_mul' (nm_one_le hx0)
        le_rfl)).trans (h8.trans (pow2_mono h7))
    rw [one_mul, one_mul, two_mul] at h9
    exact absurd h9 (not_le.2 (lt_add_of_pos_left _ (pow2_pos _)))
  have h2 := key m
  rw [nc_self] at h2
  have h3 : nc (A m.1) * x ≤ pow2 m :=
    le_of_mul_le_mul_right ((le_add_of_nonneg_right (nm_zero_le _)).trans h2) (pow2_pos m)
  exact (mul_le_mul' (nc_mono (hAfi _ m.2) h1) le_rfl).trans h3

theorem NullC.exists_small {N X : V} (hN : NullC N) (hX : Fi X) : ∃ W, SmallC W X ∧ CovC W N := by
  obtain ⟨W, h1, h2⟩ := hN (nc X).1 (nc X).2
  refine ⟨W, (smallC_iff hX).2 fun m => ?_, h2⟩
  exact (mul_le_mul' le_rfl (lt_pow2 (nc X)).le).trans ((smallC_iff (nm_fi _).power).1 h1 m)

theorem nullC_empty : NullC (∅ : V) := fun k hk => ⟨∅, (smallC_iff (fi_of_mem_omega hk).power).2
  fun m => by
    have : hit (∅ : V) m.1 = ∅ := SetModel.ext fun z => ⟨fun hz => by
      obtain ⟨-, n, -, -, h⟩ := mem_hit.1 hz; exact (notMem_empty _ h).elim,
        fun hz => (notMem_empty z hz).elim⟩
    rw [this, nc_empty, zero_mul]; exact nm_zero_le _, fun u hu => (notMem_empty u hu).elim⟩

/-- The set `X × 2^{i+1}`, which gives the weight of the member `i` of a sequence. -/
theorem nc_weight {X : V} (hX : Fi X) (i : Nm V) : Fi (prod X (power (succ i.1))) ∧
    nc (prod X (power (succ i.1))) = nc X * (2 * pow2 i) := by
  have h : power (succ i.1) = power (i + 1).1 := by rw [nm_succ]
  rw [h, nc_prod hX (nm_fi _).power, ← pow2_succ]
  exact ⟨hX.prod (nm_fi _).power, rfl⟩

theorem nullC_bigU {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h : ∀ i, i ∈ (omega : V) → NullC (F i)) : NullC (bigU omega F) := fun k hk => by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hX := (fi_of_mem_omega hk).power
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun i W => SmallC W (prod (power k) (power (succ i))) ∧
    CovC W (F i)) omega fun i hi => (h i hi).exists_small (nc_weight hX ⟨i, hi⟩).1
  refine ⟨bigU omega (app g), smallC_bigU (by prove_def) hX fun i m => ?_, fun u hu => ?_⟩
  · have h1 := (smallC_iff (nc_weight hX i).1).1 (hg i.1 i.2).1 m
    rwa [(nc_weight hX i).2] at h1
  · obtain ⟨i, hi, h1⟩ := (mem_bigU hF).1 hu
    obtain ⟨n, hn, h2⟩ := (hg i hi).2 u h1
    exact ⟨n, hn, (mem_bigU).2 ⟨i, hi, h2⟩⟩

/-- A countable union of null sets is null. -/
theorem NullC.sUnion {J : V} (hJ : J ≼ᶜ omega) (h : ∀ N, N ∈ J → NullC N) : NullC (sUnion J) := by
  obtain ⟨f, -, hf, hf'⟩ := exists_enum_omega ∅ hJ
  refine (nullC_bigU (F := app f) (by prove_def) fun i hi => ?_).mono fun u hu => ?_
  · rcases hf i hi with h1 | h1
    · exact h _ h1
    · rw [h1]; exact nullC_empty
  · obtain ⟨N, hN, h1⟩ := mem_sUnion.1 hu
    obtain ⟨k, hk, rfl⟩ := hf' N hN
    exact (mem_bigU).2 ⟨k, hk, h1⟩

/-- The whole space is not null. -/
theorem not_nullC_power : ¬ NullC (power (omega : V)) := fun h => by
  obtain ⟨W, hW, hWc⟩ := h (1 : Nm V).1 (1 : Nm V).2
  obtain ⟨u, hu, h1⟩ := exists_konig (B := fun n v => v ⊆ n ∧ v ∉ hit W n) (by prove_def)
    (fun n v h => h.1) (fun m n v _ hn hnm h => ⟨fun z hz => (mem_inter.1 hz).2, fun h1 => h.2 (by
      obtain ⟨-, l, hl, hln, h2⟩ := mem_hit.1 h1
      rw [inter_inter_of_subset hln] at h2
      exact mem_hit.2 ⟨h.1, l, hl, fun z hz => hnm z (hln z hz), h2⟩)⟩) fun n hn => by
    by_contra h1
    have h2 : power n ⊆ hit W n := fun t ht => by_contra fun h3 => h1 ⟨t, mem_power.1 ht, h3⟩
    have h3 := (smallC_iff (nm_fi (1 : Nm V)).power).1 hW ⟨n, hn⟩
    have h4 : pow2 (⟨n, hn⟩ : Nm V) ≤ nc (hit W n) := nc_mono (hit_fi hn) h2
    have h5 : pow2 (⟨n, hn⟩ : Nm V) * 2 ≤ pow2 ⟨n, hn⟩ :=
      (mul_le_mul' h4 (pow2_one (V := V)).ge).trans h3
    rw [mul_two] at h5
    exact absurd h5 (not_le.2 (lt_add_of_pos_left _ (pow2_pos _)))
  obtain ⟨n, hn, h2⟩ := hWc u (mem_power.2 hu)
  refine (h1 n hn).2 (mem_hit.2 ⟨fun z hz => (mem_inter.1 hz).2, n, hn, Subset.refl n, ?_⟩)
  rwa [inter_inter_of_subset (Subset.refl n)]

/-! ### Closed sets that are not null -/

/-- The restrictions of a closed set that is not null are a fixed fraction of all nodes. -/
theorem ClosedC.exists_big {K : V} (h : ¬ NullC K) :
    ∃ k : Nm V, ∀ m : Nm V, pow2 m ≤ nc (trc K m.1) * pow2 k := by
  by_contra hcon
  refine h fun k hk => ?_
  have h1 : ∃ m : Nm V, nc (trc K m.1) * pow2 ⟨k, hk⟩ ≤ pow2 m := by
    by_contra h2
    exact hcon ⟨⟨k, hk⟩, fun m => (not_le.1 fun h3 => h2 ⟨m, h3⟩).le⟩
  obtain ⟨m, hm⟩ := h1
  refine ⟨prod (upair m.1 m.1) (trc K m.1), (smallC_iff (fi_of_mem_omega hk).power).2 fun l => ?_,
    fun u hu => ⟨m.1, m.2, opair_mem_prod.2 ⟨by simp, inter_mem_trc _ hu⟩⟩⟩
  have h2 : ∀ t, t ∈ hit (prod (upair m.1 m.1) (trc K m.1)) l.1 →
      m.1 ⊆ l.1 ∧ t ∈ sep (power l.1) fun t => t ∩ m.1 ∈ trc K m.1 := fun t ht => by
    obtain ⟨h3, n, -, h4, h5⟩ := mem_hit.1 ht
    obtain ⟨h6, h7⟩ := opair_mem_prod.1 h5
    rw [mem_upair, or_self] at h6
    subst h6
    exact ⟨h4, (mem_sep).2 ⟨mem_power.2 h3, h7⟩⟩
  by_cases hml : m.1 ⊆ l.1
  · have h3 := nc_ext_le (A := trc K m.1) hml trc_subset
    have h4 := nc_mono ((nm_fi l).power.subset fun t ht => ((mem_sep).1 ht).1)
      fun t ht => (h2 t ht).2
    refine le_of_mul_le_mul_right ?_ (pow2_pos m)
    calc nc (hit (prod (upair m.1 m.1) (trc K m.1)) l.1) * pow2 ⟨k, hk⟩ * pow2 m
        ≤ nc (sep (power l.1) fun t => t ∩ m.1 ∈ trc K m.1) * pow2 ⟨k, hk⟩ * pow2 m := by gcongr
      _ = (nc (sep (power l.1) fun t => t ∩ m.1 ∈ trc K m.1) * pow2 m) * pow2 ⟨k, hk⟩ := by ring
      _ ≤ nc (trc K m.1) * pow2 l * pow2 ⟨k, hk⟩ := by gcongr
      _ = (nc (trc K m.1) * pow2 ⟨k, hk⟩) * pow2 l := by ring
      _ ≤ pow2 m * pow2 l := by gcongr
      _ = pow2 l * pow2 m := by ring
  · have : hit (prod (upair m.1 m.1) (trc K m.1)) l.1 = ∅ := SetModel.ext fun t =>
      ⟨fun ht => (hml (h2 t ht).1).elim, fun ht => (notMem_empty t ht).elim⟩
    rw [this, nc_empty, zero_mul]; exact nm_zero_le _

/-- **The countable chain condition.** A set of pairwise disjoint closed sets that are not null is
countable. -/
theorem leC_omega_of_disjoint {F : V} (hF : ∀ K, K ∈ F → ClosedC K ∧ ¬ NullC K)
    (hd : ∀ K K', K ∈ F → K' ∈ F → K ≠ K' → ∀ u, u ∈ K → u ∉ K') : F ≼ᶜ omega := by
  let Fk : V → V := fun k => sep F fun K => ∀ m, m ∈ (omega : V) →
    power m ≼ᶜ prod (trc K m) (power k)
  have hFk : ∀ k K, K ∈ Fk k ↔ K ∈ F ∧ ∀ m, m ∈ (omega : V) →
    power m ≼ᶜ prod (trc K m) (power k) := fun k K => mem_sep
  have hcov : F ⊆ bigU omega Fk := fun K hK => by
    obtain ⟨k, hk⟩ := ClosedC.exists_big (hF K hK).2
    refine (mem_bigU).2 ⟨k.1, k.2, (hFk _ _).2 ⟨hK, fun m hm => ?_⟩⟩
    have h1 : nc (power m) ≤ nc (trc K m) * nc (power k.1) := hk ⟨m, hm⟩
    rw [← nc_prod (trc_fi hm) (nm_fi k).power] at h1
    exact (nc_le_iff (fi_of_mem_omega hm).power ((trc_fi hm).prod (nm_fi k).power)).1 h1
  refine (leC_of_subset hcov).trans ((bigU_leC (by prove_def) fun k hk => ?_).trans omega_prod_leC)
  refine (leC_total (Fk k) omega).elim id fun ⟨e, he, hei⟩ => ?_
  exfalso
  let κ : Nm V := ⟨k, hk⟩
  let N : Nm V := pow2 κ + 1
  have heF : ∀ i, i ∈ N.1 → app e i ∈ Fk k := fun i hi => he.app_mem (mem_omega_subset N.2 i hi)
  obtain ⟨m, hm, h1⟩ := fi_bound ((nm_fi N).prod (nm_fi N)) (R := fun p m => pfst p ≠ psnd p →
    ∀ t, t ∈ trc (app e (pfst p)) m → t ∉ trc (app e (psnd p)) m) (by prove_def)
    (fun p m n hm hn hmn h1 h2 t ht ht' => h1 h2 (t ∩ m) (trc_down ht hmn) (trc_down ht' hmn))
      fun p hp => by
        obtain ⟨i, j, hi, hj, rfl⟩ := mem_prod.1 hp
        rw [pfst_opair, psnd_opair]
        by_cases hij : i = j
        · exact ⟨∅, empty_mem_omega, fun h => (h hij).elim⟩
        · obtain ⟨m, hm, h2⟩ := (hF _ ((hFk _ _).1 (heF i hi)).1).1.exists_disjoint
            (hF _ ((hFk _ _).1 (heF j hj)).1).1 (hd _ _ ((hFk _ _).1 (heF i hi)).1
              ((hFk _ _).1 (heF j hj)).1 fun h => hij (hei _ _ (mem_omega_subset N.2 i hi)
                (mem_omega_subset N.2 j hj) h))
          exact ⟨m, hm, fun _ => h2⟩
  have h1' : ∀ i j, i ∈ N.1 → j ∈ N.1 → i ≠ j → ∀ t, t ∈ trc (app e i) m → t ∉ trc (app e j) m :=
    fun i j hi hj hij => by
      have := h1 (opair i j) (opair_mem_prod.2 ⟨hi, hj⟩)
      rw [pfst_opair, psnd_opair] at this; exact this hij
  let μ : Nm V := ⟨m, hm⟩
  let A : V → V := fun n => bigU n fun i => trc (app e i) m
  have hA : ∀ n z, z ∈ A n ↔ ∃ i, i ∈ n ∧ z ∈ trc (app e i) m := fun n z => mem_bigU
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => by
    simp only [A]; prove_def
  have hAs : ∀ n, A n ⊆ power m := fun n z hz => by
    obtain ⟨i, -, h2⟩ := (hA n z).1 hz; exact trc_subset z h2
  have hAfi : ∀ n, Fi (A n) := fun n => (nm_fi μ).power.subset (hAs n)
  have key : ∀ n : Nm V, n.1 ⊆ N.1 → nc n.1 * pow2 μ ≤ nc (A n.1) * pow2 κ := fun n => by
    refine nm_induction (P := fun n => n ⊆ N.1 → nc n * pow2 μ ≤ nc (A n) * pow2 κ)
      (by prove_def) (fun _ => ?_) (fun n ih h2 => ?_) n
    · rw [nc_self, zero_mul]; exact nm_zero_le _
    · rw [nm_succ] at h2
      have hn : n.1 ∈ N.1 := h2 _ (mem_succ.2 (.inr rfl))
      have h3 := ih fun z hz => h2 z (mem_succ.2 (.inl hz))
      have h4 : A (n + 1).1 = A n.1 ∪ trc (app e n.1) m := SetModel.ext fun z => by
        rw [hA, mem_union, hA, nm_succ]
        constructor
        · rintro ⟨i, hi, h1⟩
          rcases mem_succ.1 hi with h2 | rfl
          · exact .inl ⟨i, h2, h1⟩
          · exact .inr h1
        · rintro (⟨i, hi, h1⟩ | h1)
          · exact ⟨i, mem_succ.2 (.inl hi), h1⟩
          · exact ⟨_, mem_succ.2 (.inr rfl), h1⟩
      have h5 : pow2 μ ≤ nc (trc (app e n.1) m) * pow2 κ := by
        have := ((hFk _ _).1 (heF _ hn)).2 m hm
        show nc (power m) ≤ nc (trc (app e n.1) m) * nc (power κ.1)
        rw [← nc_prod (trc_fi hm) (nm_fi κ).power]
        exact (nc_le_iff (nm_fi μ).power ((trc_fi hm).prod (nm_fi κ).power)).2 this
      rw [nc_self] at h3 ⊢
      rw [h4, nc_union (hAfi _) (trc_fi hm) fun z hz => by
        obtain ⟨i, hi, h6⟩ := (hA _ z).1 hz
        exact h1' i n.1 (h2 i (mem_succ.2 (.inl hi))) hn (fun h => mem_irrefl _ (h ▸ hi)) z h6,
        add_mul, add_mul, one_mul]
      exact add_le_add h3 h5
  have h2 := key N (Subset.refl _)
  rw [nc_self] at h2
  have h3 : nc (A N.1) ≤ pow2 μ := nc_mono (nm_fi μ).power (hAs _)
  have h4 : N * pow2 μ ≤ pow2 κ * pow2 μ := h2.trans ((mul_le_mul' h3 le_rfl).trans (mul_comm _ _).le)
  exact absurd (le_of_mul_le_mul_right h4 (pow2_pos μ)) (not_le.2 (lt_add_one _))

/-- A closed set `K` has a neighborhood, given by the nodes of some length `n`, such that the difference
of the neighborhood and `K` has a small measure. -/
theorem ClosedC.exists_tail {K X : V} (hK : ClosedC K) (hX : Fi X) :
    ∃ n, n ∈ (omega : V) ∧ ∃ W, SmallC W X ∧ ∀ u, u ⊆ (omega : V) → u ∩ n ∈ trc K n → u ∉ K →
      ∃ l, l ∈ (omega : V) ∧ opair l (u ∩ l) ∈ W := by
  -- the least `r` with `|K ↾ n| · |X| ≤ r · 2^n` for some `n`
  obtain ⟨r, ⟨n₀, hn₀, hr⟩, hmin⟩ := exists_min (V := V) (P := fun r => ∃ n, n ∈ (omega : V) ∧
      nc (trc K n) * nc X ≤ nc r * pow2 (nc n)) (by prove_def) ⟨nc X, ∅, empty_mem_omega, by
    rw [nc_self, nc_empty, pow2_zero, mul_one]
    have : nc (trc K ∅) ≤ 1 := by
      rw [← pow2_zero]; exact nc_mono (nm_fi (0 : Nm V)).power trc_subset
    calc nc (trc K ∅) * nc X ≤ 1 * nc X := by gcongr
      _ = nc X := one_mul _⟩
  let n : Nm V := ⟨n₀, hn₀⟩
  have hr' : nc (trc K n.1) * nc X ≤ r * pow2 n := by
    have := hr; rwa [nc_self, show nc n₀ = n from nc_self n] at this
  let W : V := sep (prod omega (power omega)) fun p => n.1 ⊆ pfst p ∧ psnd p ∩ n.1 ∈ trc K n.1 ∧
    psnd p ∉ trc K (pfst p)
  have hW : ∀ l v, opair l v ∈ W ↔ (l ∈ (omega : V) ∧ v ⊆ omega) ∧ n.1 ⊆ l ∧ v ∩ n.1 ∈ trc K n.1 ∧
      v ∉ trc K l := fun l v => by
    rw [show opair l v ∈ W ↔ _ from mem_sep, opair_mem_prod, pfst_opair, psnd_opair, mem_power]
  refine ⟨n.1, n.2, W, (smallC_iff hX).2 fun m => ?_, fun u hu h1 h2 => ?_⟩
  · by_cases hnm : n.1 ⊆ m.1
    · let E : V := sep (power m.1) fun t => t ∩ n.1 ∈ trc K n.1
      have hE : ∀ t, t ∈ E ↔ t ⊆ m.1 ∧ t ∩ n.1 ∈ trc K n.1 := fun t => by
        rw [show t ∈ E ↔ _ from mem_sep, mem_power]
      have hEfi : Fi E := (nm_fi m).power.subset fun t ht => ((mem_sep).1 ht).1
      have h1 : nc E * pow2 n ≤ nc (trc K n.1) * pow2 m := nc_ext_le hnm trc_subset
      have h2 : nc (hit W m.1) + nc (trc K m.1) ≤ nc E := by
        rw [← nc_union (hit_fi m.2) (trc_fi m.2)]
        · refine nc_mono hEfi fun t ht => (hE t).2 ?_
          rcases mem_union.1 ht with ht | ht
          · obtain ⟨h3, l, -, -, h4⟩ := mem_hit.1 ht
            obtain ⟨-, h5, h6, -⟩ := (hW _ _).1 h4
            rw [inter_inter_of_subset h5] at h6
            exact ⟨h3, h6⟩
          · exact ⟨mem_power.1 (trc_subset _ ht), trc_down ht hnm⟩
        · intro t ht ht'
          obtain ⟨h3, l, -, h5, h4⟩ := mem_hit.1 ht
          exact ((hW _ _).1 h4).2.2.2 (trc_down ht' h5)
      by_contra h3
      have h3 := not_le.1 h3
      have h4 : nc (hit W m.1) * nc X + nc (trc K m.1) * nc X ≤ r * pow2 m := by
        refine le_of_mul_le_mul_right ?_ (pow2_pos n)
        calc (nc (hit W m.1) * nc X + nc (trc K m.1) * nc X) * pow2 n
            = ((nc (hit W m.1) + nc (trc K m.1)) * pow2 n) * nc X := by ring
          _ ≤ (nc E * pow2 n) * nc X := by gcongr
          _ ≤ (nc (trc K n.1) * pow2 m) * nc X := by gcongr
          _ = (nc (trc K n.1) * nc X) * pow2 m := by ring
          _ ≤ (r * pow2 n) * pow2 m := by gcongr
          _ = r * pow2 m * pow2 n := by ring
      have h5 : pow2 m + nc (trc K m.1) * nc X < r * pow2 m :=
        lt_of_lt_of_le (by gcongr) h4
      rcases (nm_zero_le r).eq_or_lt with h6 | h6
      · rw [← h6, zero_mul] at h5; exact absurd h5 (not_lt.2 (nm_zero_le _))
      · obtain ⟨s, rfl⟩ : ∃ s : Nm V, r = s + 1 := by
          rcases omega_cases r.2 with h7 | ⟨j, hj, h7⟩
          · exact absurd h6 (not_lt.2 (le_of_eq (nm_ext h7)))
          · exact ⟨⟨j, hj⟩, nm_ext (h7.trans (nm_succ ⟨j, hj⟩).symm)⟩
        rw [add_mul, one_mul, add_comm] at h5
        refine hmin s (lt_add_one s) ⟨m.1, m.2, ?_⟩
        rw [nc_self, nc_self]
        exact (lt_of_add_lt_add_right h5).le
    · have : hit W m.1 = ∅ := SetModel.ext fun t => ⟨fun ht => by
        obtain ⟨-, l, -, h5, h4⟩ := mem_hit.1 ht
        exact (hnm fun z hz => h5 z (((hW _ _).1 h4).2.1 z hz)).elim,
          fun ht => (notMem_empty t ht).elim⟩
      rw [this, nc_empty, zero_mul]; exact nm_zero_le _
  · obtain ⟨l, hl, h3⟩ : ∃ l, l ∈ (omega : V) ∧ u ∩ l ∉ trc K l := by
      by_contra h3
      exact h2 (hK.2 u hu fun m hm => by_contra fun h4 => h3 ⟨m, hm, h4⟩)
    have h4 : n.1 ⊆ l := (omega_total n.2 hl).resolve_right fun h4 => h3 (by
      rw [← inter_inter_of_subset h4]; exact trc_down h1 h4)
    exact ⟨l, hl, (hW _ _).2 ⟨⟨hl, fun z hz => hu z (mem_inter.1 hz).1⟩, h4, by
      rwa [inter_inter_of_subset h4], h3⟩⟩

theorem hit_union (W W' m : V) : hit (W ∪ W') m ⊆ hit W m ∪ hit W' m := fun t ht => by
  obtain ⟨h1, n, hn, hnm, h2⟩ := mem_hit.1 ht
  exact mem_union.2 ((mem_union.1 h2).imp (fun h => mem_hit.2 ⟨h1, n, hn, hnm, h⟩)
    fun h => mem_hit.2 ⟨h1, n, hn, hnm, h⟩)

/-- **Inner regularity.** Let `U` be closed and let `M` be a countable set of closed sets. If `U \ ⋃ M`
is not null, then it contains a closed set that is not null. -/
theorem exists_closed_subset {U M : V} (hU : ClosedC U) (hM : M ≼ᶜ omega)
    (h : ∀ K, K ∈ M → ClosedC K) (hN : ¬ NullC (U \ sUnion M)) :
    ∃ Z, ClosedC Z ∧ ¬ NullC Z ∧ Z ⊆ U \ sUnion M := by
  by_contra hcon
  have hcon' : ∀ Z, ClosedC Z → Z ⊆ U \ sUnion M → NullC Z := fun Z h1 h2 =>
    by_contra fun h3 => hcon ⟨Z, h1, h3, h2⟩
  obtain ⟨f, -, hf, hf'⟩ := exists_enum_omega ∅ hM
  have hfc : ∀ i, i ∈ (omega : V) → ClosedC (app f i) := fun i hi => by
    rcases hf i hi with h1 | h1
    · exact h _ h1
    · rw [h1]; exact closedC_empty
  refine hN fun k hk => ?_
  have hX := (fi_of_mem_omega (succ_mem_omega hk)).power
  -- small open sets around the differences of neighborhoods and closed sets
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun i p => pfst p ∈ (omega : V) ∧
      SmallC (psnd p) (prod (power (succ k)) (power (succ i))) ∧ ∀ u, u ⊆ (omega : V) →
        u ∩ pfst p ∈ trc (app f i) (pfst p) → u ∉ app f i →
          ∃ l, l ∈ (omega : V) ∧ opair l (u ∩ l) ∈ psnd p) omega fun i hi => by
    obtain ⟨n, hn, W, h1, h2⟩ := (hfc i hi).exists_tail (nc_weight hX ⟨i, hi⟩).1
    exact ⟨opair n W, by rw [pfst_opair]; exact hn, by rw [psnd_opair]; exact h1, by
      rw [pfst_opair, psnd_opair]; exact h2⟩
  let Z : V := sep U fun u => ∀ i, i ∈ (omega : V) →
    u ∩ pfst (app g i) ∉ trc (app f i) (pfst (app g i))
  have hZ : ∀ u, u ∈ Z ↔ u ∈ U ∧ ∀ i, i ∈ (omega : V) →
    u ∩ pfst (app g i) ∉ trc (app f i) (pfst (app g i)) := fun u => mem_sep
  have hZU : Z ⊆ U := fun u hu => ((hZ u).1 hu).1
  have hZc : ClosedC Z := ⟨fun u hu => hU.1 u (hZU u hu), fun u hu h1 => (hZ u).2
    ⟨hU.2 u hu fun m hm => trc_mono hZU _ (h1 m hm), fun i hi => by
      obtain ⟨x, hx, h2⟩ := mem_trc.1 (h1 _ (hg i hi).1)
      rw [h2]; exact ((hZ x).1 hx).2 i hi⟩⟩
  obtain ⟨W, hW, hWZ⟩ := hcon' Z hZc (fun u hu => mem_sdiff.2 ⟨hZU u hu, fun h1 => by
    obtain ⟨K, hK, h2⟩ := mem_sUnion.1 h1
    obtain ⟨i, hi, rfl⟩ := hf' K hK
    exact ((hZ u).1 hu).2 i hi (inter_mem_trc _ h2)⟩) (succ k) (succ_mem_omega hk)
  have hW' : SmallC (bigU omega fun i => psnd (app g i)) (power (succ k)) :=
    smallC_bigU (by prove_def) hX fun i m => by
      have h1 := (smallC_iff (nc_weight hX i).1).1 (hg i.1 i.2).2.1 m
      rwa [(nc_weight hX i).2] at h1
  refine ⟨W ∪ bigU omega fun i => psnd (app g i), (smallC_iff (fi_of_mem_omega hk).power).2 fun m => ?_,
    fun u hu => ?_⟩
  · have h1 := (smallC_iff hX).1 hW m
    have h2 := (smallC_iff hX).1 hW' m
    have h3 : nc (power (succ k)) = 2 * nc (power k) := by
      let κ : Nm V := ⟨k, hk⟩
      have h5 : nc (power (κ + 1).1) = 2 * nc (power k) := pow2_succ κ
      rwa [nm_succ] at h5
    rw [h3] at h1 h2
    have h4 := (nc_mono ((hit_fi m.2).union (hit_fi m.2)) (hit_union W
      (bigU omega fun i => psnd (app g i)) m.1)).trans (nc_union_le (hit_fi m.2) (hit_fi m.2))
    refine le_of_mul_le_mul_left ?_ (zero_lt_two (α := Nm V))
    calc 2 * (nc (hit (W ∪ bigU omega fun i => psnd (app g i)) m.1) * nc (power k))
        ≤ 2 * ((nc (hit W m.1) + nc (hit (bigU omega fun i => psnd (app g i)) m.1)) *
            nc (power k)) := by gcongr
      _ = nc (hit W m.1) * (2 * nc (power k)) +
          nc (hit (bigU omega fun i => psnd (app g i)) m.1) * (2 * nc (power k)) := by ring
      _ ≤ pow2 m + pow2 m := add_le_add h1 h2
      _ = 2 * pow2 m := (two_mul _).symm
  · obtain ⟨huU, huM⟩ := mem_sdiff.1 hu
    by_cases huZ : u ∈ Z
    · obtain ⟨n, hn, h1⟩ := hWZ u huZ
      exact ⟨n, hn, mem_union.2 (.inl h1)⟩
    · obtain ⟨i, hi, h1⟩ : ∃ i, i ∈ (omega : V) ∧
          u ∩ pfst (app g i) ∈ trc (app f i) (pfst (app g i)) := by
        by_contra h1
        exact huZ ((hZ u).2 ⟨huU, fun i hi h2 => h1 ⟨i, hi, h2⟩⟩)
      obtain ⟨l, hl, h2⟩ := (hg i hi).2.2 u (mem_power.1 (hU.1 u huU)) h1 fun h2 => by
        rcases hf i hi with h3 | h3
        · exact huM (mem_sUnion.2 ⟨_, h3, h2⟩)
        · rw [h3] at h2; exact notMem_empty u h2
      exact ⟨l, hl, mem_union.2 (.inr ((mem_bigU).2 ⟨i, hi, h2⟩))⟩

end Counting

end DerivedModel
