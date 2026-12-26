module

public import DerivedModel.Section2.MeasureLemmas
public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Arithmetic of the natural numbers of a model

The natural numbers of a model `V` of ZFC form the type `Nm V`. It is an ordered commutative semiring:
the sum and the product are the cardinalities of the disjoint union and of the product of sets. The
type can contain nonstandard numbers, and induction is available for definable properties only
(`omega_induction`).

* `nc a`: the cardinality of the set `a` if `a` is finite (`Fi a`), and `0` if not.
* `nc_le_iff`: for finite sets, `nc a ≤ nc b` if and only if `a ≼ᶜ b`.
* `nc_union`, `nc_union_le`, `nc_prod`, `pow2_succ`: the cardinalities of unions, products and power sets.
* `pow2 m = nc (power m)`: the power `2^m`.
* `fi_bound`: a finite family of monotone properties of numbers, each with a witness, has a common
  witness.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

/-! ### Finite sets -/

section Finite

variable [IsZF V]

/-- The set `a` is finite. -/
def Fi (a : V) : Prop := a ∈ fins a

@[defn] protected theorem _root_.SetModel.DP.fi {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => Fi (f c) := by unfold DerivedModel.Fi; prove_def

theorem Fi.not_omega_leC {a : V} (h : Fi a) : ¬ omega ≼ᶜ a := not_omega_leC_of_mem_fins h

theorem fi_of_mem_omega {n : V} (hn : n ∈ (omega : V)) : Fi n := self_mem_fins hn

theorem Fi.subset {a b : V} (h : Fi b) (hab : a ⊆ b) : Fi a :=
  mem_fins_of_subset (fins_of_subset h hab) (Subset.refl a)

theorem Fi.union {a b : V} (ha : Fi a) (hb : Fi b) : Fi (a ∪ b) :=
  union_mem_fins (fins_mono (fun _ hz => mem_union.2 (.inl hz)) _ ha)
    (fins_mono (fun _ hz => mem_union.2 (.inr hz)) _ hb)

theorem Fi.power {a : V} (ha : Fi a) : Fi (power a) := power_mem_fins ha

theorem Fi.prod {a b : V} (ha : Fi a) (hb : Fi b) : Fi (prod a b) :=
  (ha.union hb).power.power.subset fun z hz => prod_subset_power _ z (by
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hz
    exact opair_mem_prod.2 ⟨mem_union.2 (.inl hx), mem_union.2 (.inr hy)⟩)

/-- A number does not inject into a smaller number. -/
theorem succ_not_leC {n : V} (hn : n ∈ (omega : V)) : ¬ succ n ≼ᶜ n := by
  classical
  refine omega_induction (P := fun n => ¬ succ n ≼ᶜ n) (by prove_def)
    (fun ⟨f, hf, _⟩ => notMem_empty _ (hf.app_mem (mem_succ.2 (.inr rfl)))) (fun n _ ih => ?_) hn
  rintro ⟨f, hf, hi⟩
  have ht : succ n ∈ succ (succ n) := mem_succ.2 (.inr rfl)
  have hs : ∀ i, i ∈ succ n → i ∈ succ (succ n) := fun i hi => mem_succ.2 (.inl hi)
  have hne : ∀ i, i ∈ succ n → i ≠ succ n := fun i hi h => mem_irrefl _ (h ▸ hi)
  refine ih (leC_of (F := fun i => if app f i = n then app f (succ n) else app f i)
    (fun i hin => ?_) fun i j hin hjn h => ?_)
  · split_ifs with h
    · exact (mem_succ.1 (hf.app_mem ht)).resolve_right fun h' =>
        hne i hin (hi _ _ (hs i hin) ht (h.trans h'.symm))
    · exact (mem_succ.1 (hf.app_mem (hs i hin))).resolve_right h
  · split_ifs at h with h1 h2 h2
    · exact hi _ _ (hs i hin) (hs j hjn) (h1.trans h2.symm)
    · exact (hne j hjn (hi _ _ (hs j hjn) ht h.symm)).elim
    · exact (hne i hin (hi _ _ (hs i hin) ht h)).elim
    · exact hi _ _ (hs i hin) (hs j hjn) h

theorem leC_iff_subset {m n : V} (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) :
    m ≼ᶜ n ↔ m ⊆ n := by
  refine ⟨fun h => ?_, leC_of_subset⟩
  rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h1 | h1
  · refine (succ_not_leC hn ((leC_of_subset fun z hz => ?_).trans h)).elim
    rcases mem_succ.1 hz with h2 | rfl
    · exact (isOrd_of_mem_omega hm).1 n h1 z h2
    · exact h1
  · exact h1

open Classical in
/-- The cardinality of a finite set, and `0` for an infinite set. -/
noncomputable def cdn (a : V) : V :=
  if sep omega (fun n => succ n ≼ᶜ a) ∈ (omega : V) then sep omega (fun n => succ n ≼ᶜ a) else ∅

open Classical in
@[defn] protected theorem _root_.SetModel.DT.cdn {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cdn (f c) := by
  unfold DerivedModel.cdn
  exact .ite (by prove_def) (by prove_def) (by prove_def)

theorem cdn_mem (a : V) : cdn a ∈ (omega : V) := by
  unfold cdn; split_ifs with h
  · exact h
  · exact empty_mem_omega

theorem cdn_eq_of_leC {a k : V} (hk : k ∈ (omega : V)) (h1 : a ≼ᶜ k) (h2 : k ≼ᶜ a) :
    cdn a = k := by
  have h : sep omega (fun n => succ n ≼ᶜ a) = k := SetModel.ext fun n => by
    rw [mem_sep]
    constructor
    · rintro ⟨hn, h3⟩
      exact (leC_iff_subset (succ_mem_omega hn) hk).1 (h3.trans h1) n (mem_succ.2 (.inr rfl))
    · intro hn
      refine ⟨mem_omega_subset hk n hn, (leC_of_subset fun z hz => ?_).trans h2⟩
      rcases mem_succ.1 hz with h3 | rfl
      · exact (isOrd_of_mem_omega hk).1 n hn z h3
      · exact hn
  unfold cdn; rw [h, ite_eq_left hk]

end Finite

/-! ### The semiring of the numbers -/

/-- The type of the natural numbers of the model. -/
def Nm (V : Type u) [L.Structure V] [IsZF V] : Type u := {n : V // n ∈ (omega : V)}

section Numbers

variable [IsZF V]

/-- The cardinality of a finite set as a number of the model. -/
noncomputable def nc (a : V) : Nm V := ⟨cdn a, cdn_mem a⟩

/-- The disjoint union of two sets. -/
noncomputable def dsum (a b : V) : V := prod (succ ∅) a ∪ prod (upair (succ ∅) (succ ∅)) b

@[defn] protected theorem _root_.SetModel.DT.dsum {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DT fun c => dsum (f c) (g c) := by unfold DerivedModel.dsum; prove_def

noncomputable instance : Zero (Nm V) := ⟨⟨∅, empty_mem_omega⟩⟩
noncomputable instance : One (Nm V) := ⟨⟨succ ∅, succ_mem_omega empty_mem_omega⟩⟩
noncomputable instance : Add (Nm V) := ⟨fun a b => nc (dsum a.1 b.1)⟩
noncomputable instance : Mul (Nm V) := ⟨fun a b => nc (prod a.1 b.1)⟩
instance : LE (Nm V) := ⟨fun a b => a.1 ⊆ b.1⟩

/-- The power `2^m`. -/
noncomputable def pow2 (m : Nm V) : Nm V := nc (power m.1)

theorem nm_ext {a b : Nm V} (h : a.1 = b.1) : a = b := Subtype.ext h
theorem nm_add_val (a b : Nm V) : (a + b).1 = cdn (dsum a.1 b.1) := rfl
theorem nm_mul_val (a b : Nm V) : (a * b).1 = cdn (prod a.1 b.1) := rfl
theorem nc_val (a : V) : (nc a).1 = cdn a := rfl
theorem pow2_val (m : Nm V) : (pow2 m).1 = cdn (power m.1) := rfl

@[defn] protected theorem _root_.SetModel.DT.nmAdd {n : ℕ} {f g : (Fin n → V) → Nm V}
    (hf : DT fun c => (f c).1) (hg : DT fun c => (g c).1) : DT fun c => (f c + g c).1 := by
  show DT fun c => cdn (dsum (f c).1 (g c).1); prove_def

@[defn] protected theorem _root_.SetModel.DT.nmMul {n : ℕ} {f g : (Fin n → V) → Nm V}
    (hf : DT fun c => (f c).1) (hg : DT fun c => (g c).1) : DT fun c => (f c * g c).1 := by
  show DT fun c => cdn (prod (f c).1 (g c).1); prove_def

@[defn] protected theorem _root_.SetModel.DT.nmPow2 {n : ℕ} {f : (Fin n → V) → Nm V}
    (hf : DT fun c => (f c).1) : DT fun c => (pow2 (f c)).1 := by
  show DT fun c => cdn (power (f c).1); prove_def

@[defn] protected theorem _root_.SetModel.DT.nmNc {n : ℕ} {f : (Fin n → V) → V}
    (hf : DT f) : DT fun c => (nc (f c)).1 := by
  show DT fun c => cdn (f c); prove_def

@[defn] protected theorem _root_.SetModel.DP.nmLe {n : ℕ} {f g : (Fin n → V) → Nm V}
    (hf : DT fun c => (f c).1) (hg : DT fun c => (g c).1) : DP fun c => f c ≤ g c := by
  show DP fun c => (f c).1 ⊆ (g c).1; prove_def

end Numbers

section Semiring

variable [IsZFC V]

theorem Fi.exists_equiv {a : V} (h : Fi a) : ∃ k, k ∈ (omega : V) ∧ a ≼ᶜ k ∧ k ≼ᶜ a := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card a
  rcases hκ.1.mem_or_subset isOrd_omega with h3 | h3
  · exact ⟨κ, h3, h1, h2⟩
  · exact (h.not_omega_leC ((leC_of_subset h3).trans h2)).elim

theorem Fi.of_leC {a b : V} (h : Fi b) (hab : a ≼ᶜ b) : Fi a :=
  (mem_fins_or_omega_leC a).resolve_right fun h1 => h.not_omega_leC (h1.trans hab)

theorem leC_nc {a : V} (h : Fi a) : a ≼ᶜ (nc a).1 := by
  obtain ⟨k, hk, h1, h2⟩ := h.exists_equiv
  rwa [nc_val, cdn_eq_of_leC hk h1 h2]

theorem nc_leC {a : V} (h : Fi a) : (nc a).1 ≼ᶜ a := by
  obtain ⟨k, hk, h1, h2⟩ := h.exists_equiv
  rwa [nc_val, cdn_eq_of_leC hk h1 h2]

theorem nc_le_iff {a b : V} (ha : Fi a) (hb : Fi b) : nc a ≤ nc b ↔ a ≼ᶜ b := by
  show (nc a).1 ⊆ (nc b).1 ↔ _
  rw [← leC_iff_subset (nc a).2 (nc b).2]
  exact ⟨fun h => ((leC_nc ha).trans h).trans (nc_leC hb),
    fun h => ((nc_leC ha).trans h).trans (leC_nc hb)⟩

theorem nc_eq {a b : V} (ha : Fi a) (h1 : a ≼ᶜ b) (h2 : b ≼ᶜ a) : nc a = nc b :=
  nm_ext (cdn_eq_of_leC (nc b).2 (h1.trans (leC_nc (ha.of_leC h2)))
    ((nc_leC (ha.of_leC h2)).trans h2))

theorem nm_fi (a : Nm V) : Fi a.1 := fi_of_mem_omega a.2

theorem nc_self (a : Nm V) : nc a.1 = a := nm_ext (cdn_eq_of_leC a.2 (.refl _) (.refl _))

theorem nc_empty : nc (∅ : V) = 0 := nc_self (0 : Nm V)

theorem dsum_fi {a b : V} (ha : Fi a) (hb : Fi b) : Fi (dsum a b) :=
  (Fi.prod (fi_of_mem_omega (succ_mem_omega empty_mem_omega)) ha).union
    (Fi.prod ((fi_of_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega))).subset
      fun z hz => by rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)) hb)

theorem mem_dsum {a b z : V} : z ∈ dsum a b ↔ (∃ x, x ∈ a ∧ z = opair ∅ x) ∨
    ∃ y, y ∈ b ∧ z = opair (succ ∅) y := by
  rw [dsum, mem_union, mem_prod, mem_prod]
  constructor
  · rintro (⟨i, x, hi, hx, rfl⟩ | ⟨i, x, hi, hx, rfl⟩)
    · obtain rfl := (mem_succ.1 hi).resolve_left (notMem_empty i); exact .inl ⟨x, hx, rfl⟩
    · rw [mem_upair, or_self] at hi; exact .inr ⟨x, hx, by rw [hi]⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact .inl ⟨∅, x, mem_succ.2 (.inr rfl), hx, rfl⟩
    · exact .inr ⟨succ ∅, x, by simp, hx, rfl⟩

/-- Injections of two sets into disjoint sets give an injection of the disjoint union. -/
theorem dsum_leC {a b a' b' : V} (h1 : a ≼ᶜ a') (h2 : b ≼ᶜ b') (hd : ∀ z, z ∈ a' → z ∉ b') :
    dsum a b ≼ᶜ a' ∪ b' := by
  classical
  obtain ⟨f, hf, hfi⟩ := h1
  obtain ⟨g, hg, hgi⟩ := h2
  refine leC_of (F := fun z => if pfst z = ∅ then app f (psnd z) else app g (psnd z))
    (fun z hz => ?_) fun z w hz hw h => ?_
  · rcases mem_dsum.1 hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [pfst_opair, psnd_opair, ite_eq_left rfl]; exact mem_union.2 (.inl (hf.app_mem hx))
    · rw [pfst_opair, psnd_opair, ite_eq_right (succ_ne_empty _)]
      exact mem_union.2 (.inr (hg.app_mem hx))
  · rcases mem_dsum.1 hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases mem_dsum.1 hw with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    simp only [pfst_opair, psnd_opair, succ_ne_empty, ite_true, ite_false] at h
    · rw [hfi _ _ hx hy h]
    · exact (hd _ (hf.app_mem hx) (h ▸ hg.app_mem hy)).elim
    · exact (hd _ (hf.app_mem hy) (h ▸ hg.app_mem hx)).elim
    · rw [hgi _ _ hx hy h]

/-- The union of two sets injects into the disjoint union of larger sets. -/
theorem union_leC_dsum {a b a' b' : V} (h1 : a ≼ᶜ a') (h2 : b ≼ᶜ b') : a ∪ b ≼ᶜ dsum a' b' := by
  classical
  obtain ⟨f, hf, hfi⟩ := h1
  obtain ⟨g, hg, hgi⟩ := h2
  refine leC_of (F := fun z => if z ∈ a then opair ∅ (app f z) else opair (succ ∅) (app g z))
    (fun z hz => ?_) fun z w hz hw h => ?_
  · split_ifs with h
    · exact mem_dsum.2 (.inl ⟨_, hf.app_mem h, rfl⟩)
    · exact mem_dsum.2 (.inr ⟨_, hg.app_mem ((mem_union.1 hz).resolve_left h), rfl⟩)
  · split_ifs at h with h3 h4 h4
    · exact hfi z w h3 h4 (opair_inj.1 h).2
    · exact (succ_ne_empty _ (opair_inj.1 h).1.symm).elim
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact hgi z w ((mem_union.1 hz).resolve_left h3) ((mem_union.1 hw).resolve_left h4)
        (opair_inj.1 h).2

theorem nc_union {a b : V} (ha : Fi a) (hb : Fi b) (h : ∀ z, z ∈ a → z ∉ b) :
    nc (a ∪ b) = nc a + nc b :=
  nc_eq (ha.union hb) (union_leC_dsum (leC_nc ha) (leC_nc hb)) (dsum_leC (nc_leC ha) (nc_leC hb) h)

theorem nc_union_le {a b : V} (ha : Fi a) (hb : Fi b) : nc (a ∪ b) ≤ nc a + nc b :=
  (nc_le_iff (ha.union hb) (dsum_fi (nm_fi _) (nm_fi _))).2 (union_leC_dsum (leC_nc ha) (leC_nc hb))

theorem nc_prod {a b : V} (ha : Fi a) (hb : Fi b) : nc (prod a b) = nc a * nc b :=
  nc_eq (ha.prod hb) (prod_leC (leC_nc ha) (leC_nc hb)) (prod_leC (nc_leC ha) (nc_leC hb))

theorem nc_power {a : V} (ha : Fi a) : nc (power a) = pow2 (nc a) :=
  nc_eq ha.power (power_leC (leC_nc ha)) (power_leC (nc_leC ha))

/-- The copy of the set `a` with the tag `i`. -/
theorem nc_tag {a : V} (ha : Fi a) (i : V) : Fi (prod (upair i i) a) ∧
    nc (prod (upair i i) a) = nc a := by
  have h1 : prod (upair i i) a ≼ᶜ a := leC_of (F := psnd) (fun z hz => by
    obtain ⟨j, x, -, hx, rfl⟩ := mem_prod.1 hz; rwa [psnd_opair]) fun z w hz hw h => by
      obtain ⟨j, x, hj, hx, rfl⟩ := mem_prod.1 hz
      obtain ⟨j', y, hj', hy, rfl⟩ := mem_prod.1 hw
      rw [mem_upair, or_self] at hj hj'
      rw [psnd_opair, psnd_opair] at h
      rw [hj, hj', h]
  have h2 : a ≼ᶜ prod (upair i i) a := leC_of (F := fun x => opair i x)
    (fun x hx => opair_mem_prod.2 ⟨by simp, hx⟩) fun x y _ _ h => (opair_inj.1 h).2
  exact ⟨ha.of_leC h1, nc_eq (ha.of_leC h1) h1 h2⟩

theorem tag_disjoint {a b i j : V} (h : i ≠ j) :
    ∀ z, z ∈ prod (upair i i) a → z ∉ prod (upair j j) b := fun z hz hz' => by
  obtain ⟨k, x, hk, -, rfl⟩ := mem_prod.1 hz
  have h1 := (opair_mem_prod.1 hz').1
  rw [mem_upair, or_self] at hk h1
  exact h (hk.symm.trans h1)

/-- Numbers are the cardinalities of disjoint sets. -/
theorem exists_nc₃ (a b c : Nm V) : ∃ A B C : V, (Fi A ∧ Fi B ∧ Fi C) ∧
    (nc A = a ∧ nc B = b ∧ nc C = c) ∧ (∀ z, z ∈ A → z ∉ B) ∧ (∀ z, z ∈ A → z ∉ C) ∧
      ∀ z, z ∈ B → z ∉ C := by
  have h01 : (∅ : V) ≠ succ ∅ := (succ_ne_empty _).symm
  have h02 : (∅ : V) ≠ succ (succ ∅) := (succ_ne_empty _).symm
  have h12 : succ (∅ : V) ≠ succ (succ ∅) := fun h => h01 (succ_inj h)
  exact ⟨_, _, _, ⟨(nc_tag (nm_fi a) ∅).1, (nc_tag (nm_fi b) (succ ∅)).1,
    (nc_tag (nm_fi c) (succ (succ ∅))).1⟩, ⟨(nc_tag (nm_fi a) _).2.trans (nc_self a),
      (nc_tag (nm_fi b) _).2.trans (nc_self b), (nc_tag (nm_fi c) _).2.trans (nc_self c)⟩,
        tag_disjoint h01, tag_disjoint h02, tag_disjoint h12⟩

theorem union_comm' (a b : V) : a ∪ b = b ∪ a := SetModel.ext fun z => by
  rw [mem_union, mem_union, or_comm]

theorem nm_add_comm (a b : Nm V) : a + b = b + a := by
  obtain ⟨A, B, -, ⟨hA, hB, -⟩, ⟨rfl, rfl, -⟩, h, -, -⟩ := exists_nc₃ a b 0
  rw [← nc_union hA hB h, union_comm', nc_union hB hA fun z hz hz' => h z hz' hz]

theorem nm_add_assoc (a b c : Nm V) : a + b + c = a + (b + c) := by
  obtain ⟨A, B, C, ⟨hA, hB, hC⟩, ⟨rfl, rfl, rfl⟩, h1, h2, h3⟩ := exists_nc₃ a b c
  rw [← nc_union hA hB h1, ← nc_union hB hC h3, ← nc_union (hA.union hB) hC, ← nc_union hA
    (hB.union hC)]
  · congr 1
    refine SetModel.ext fun z => ?_
    simp only [mem_union, or_assoc]
  · intro z hz; rw [mem_union, not_or]; exact ⟨h1 z hz, h2 z hz⟩
  · intro z hz; exact (mem_union.1 hz).elim (h2 z) (h3 z)

theorem nm_zero_add (a : Nm V) : 0 + a = a := by
  conv_rhs => rw [← nc_self a]
  conv_lhs => rw [← nc_self a, ← nc_empty, ← nc_union (fi_of_mem_omega empty_mem_omega) (nm_fi a)
    fun z hz => (notMem_empty z hz).elim]
  congr 1
  exact SetModel.ext fun z => by rw [mem_union]; simp [notMem_empty]

theorem nm_mul_comm (a b : Nm V) : a * b = b * a := by
  have h : ∀ a b : V, prod a b ≼ᶜ prod b a := fun a b =>
    leC_of (F := fun p => opair (psnd p) (pfst p)) (fun p hp => by
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hp
      rw [pfst_opair, psnd_opair]; exact opair_mem_prod.2 ⟨hy, hx⟩) fun p q hp hq h => by
        obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hp
        obtain ⟨x', y', hx', hy', rfl⟩ := mem_prod.1 hq
        simp only [pfst_opair, psnd_opair, opair_inj] at h
        rw [h.1, h.2]
  exact nc_eq ((nm_fi a).prod (nm_fi b)) (h _ _) (h _ _)

theorem nm_mul_assoc (a b c : Nm V) : a * b * c = a * (b * c) := by
  rw [← nc_self a, ← nc_self b, ← nc_self c]
  have ha := nm_fi a
  have hb := nm_fi b
  have hc := nm_fi c
  rw [← nc_prod ha hb, ← nc_prod hb hc, ← nc_prod (ha.prod hb) hc, ← nc_prod ha (hb.prod hc)]
  refine nc_eq ((ha.prod hb).prod hc)
    (leC_of (F := fun p => opair (pfst (pfst p)) (opair (psnd (pfst p)) (psnd p)))
      (fun p hp => ?_) fun p q hp hq h => ?_)
    (leC_of (F := fun p => opair (opair (pfst p) (pfst (psnd p))) (psnd (psnd p)))
      (fun p hp => ?_) fun p q hp hq h => ?_)
  · obtain ⟨r, z, hr, hz, rfl⟩ := mem_prod.1 hp
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hr
    simp only [pfst_opair, psnd_opair, opair_mem_prod]; exact ⟨hx, hy, hz⟩
  · obtain ⟨r, z, hr, hz, rfl⟩ := mem_prod.1 hp
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hr
    obtain ⟨r', z', hr', hz', rfl⟩ := mem_prod.1 hq
    obtain ⟨x', y', hx', hy', rfl⟩ := mem_prod.1 hr'
    simp only [pfst_opair, psnd_opair, opair_inj] at h
    rw [h.1, h.2.1, h.2.2]
  · obtain ⟨x, r, hx, hr, rfl⟩ := mem_prod.1 hp
    obtain ⟨y, z, hy, hz, rfl⟩ := mem_prod.1 hr
    simp only [pfst_opair, psnd_opair, opair_mem_prod]; exact ⟨⟨hx, hy⟩, hz⟩
  · obtain ⟨x, r, hx, hr, rfl⟩ := mem_prod.1 hp
    obtain ⟨y, z, hy, hz, rfl⟩ := mem_prod.1 hr
    obtain ⟨x', r', hx', hr', rfl⟩ := mem_prod.1 hq
    obtain ⟨y', z', hy', hz', rfl⟩ := mem_prod.1 hr'
    simp only [pfst_opair, psnd_opair, opair_inj] at h
    rw [h.1.1, h.1.2, h.2]

theorem nm_one_mul (a : Nm V) : 1 * a = a := by
  conv_rhs => rw [← nc_self a, ← (nc_tag (nm_fi a) ∅).2]
  show nc (prod (succ ∅) a.1) = _
  congr 2
  exact SetModel.ext fun z => by rw [mem_succ, mem_upair]; simp [notMem_empty]

theorem nm_zero_mul (a : Nm V) : 0 * a = 0 := by
  show nc (prod ∅ a.1) = 0
  rw [← nc_empty]
  congr 1
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => (notMem_empty z hz).elim⟩
  obtain ⟨x, y, hx, -, -⟩ := mem_prod.1 hz
  exact (notMem_empty x hx).elim

theorem nm_mul_add (a b c : Nm V) : a * (b + c) = a * b + a * c := by
  obtain ⟨A, B, C, ⟨hA, hB, hC⟩, ⟨rfl, rfl, rfl⟩, -, -, h⟩ := exists_nc₃ a b c
  rw [← nc_union hB hC h, ← nc_prod hA hB, ← nc_prod hA hC, ← nc_prod hA (hB.union hC),
    ← nc_union (hA.prod hB) (hA.prod hC)]
  · congr 1
    refine SetModel.ext fun z => ?_
    constructor
    · intro hz
      obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hz
      rcases mem_union.1 hy with hy | hy
      · exact mem_union.2 (.inl (opair_mem_prod.2 ⟨hx, hy⟩))
      · exact mem_union.2 (.inr (opair_mem_prod.2 ⟨hx, hy⟩))
    · intro hz
      rcases mem_union.1 hz with hz | hz <;> obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hz
      · exact opair_mem_prod.2 ⟨hx, mem_union.2 (.inl hy)⟩
      · exact opair_mem_prod.2 ⟨hx, mem_union.2 (.inr hy)⟩
  · intro z hz hz'
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hz
    exact h y hy (opair_mem_prod.1 hz').2

noncomputable instance : CommSemiring (Nm V) where
  add_assoc := nm_add_assoc
  zero_add := nm_zero_add
  add_zero a := (nm_add_comm _ _).trans (nm_zero_add a)
  add_comm := nm_add_comm
  nsmul := nsmulRec
  left_distrib := nm_mul_add
  right_distrib a b c := by rw [nm_mul_comm, nm_mul_add, nm_mul_comm c, nm_mul_comm c]
  zero_mul := nm_zero_mul
  mul_zero a := (nm_mul_comm _ _).trans (nm_zero_mul a)
  mul_assoc := nm_mul_assoc
  one_mul := nm_one_mul
  mul_one a := (nm_mul_comm _ _).trans (nm_one_mul a)
  mul_comm := nm_mul_comm
  npow := npowRec

/-! ### The order -/

theorem nm_ord (a : Nm V) : IsOrd a.1 := isOrd_of_mem_omega a.2

noncomputable instance : LinearOrder (Nm V) where
  le_refl a := Subset.refl a.1
  le_trans _ _ _ h1 h2 z hz := h2 z (h1 z hz)
  le_antisymm _ _ h1 h2 := nm_ext (Subset.antisymm h1 h2)
  le_total a b := ((nm_ord a).mem_or_subset (nm_ord b)).imp (fun h => (nm_ord b).1 _ h) id
  toDecidableLE := Classical.decRel _

/-- The successor is the addition of `1`. -/
theorem nm_succ (a : Nm V) : (a + 1).1 = succ a.1 := by
  have h1 : succ a.1 = a.1 ∪ upair a.1 a.1 := rfl
  have h2 : upair a.1 a.1 ≼ᶜ succ (∅ : V) := leC_of (F := fun _ => (∅ : V))
    (fun _ _ => mem_succ.2 (.inr rfl)) fun x y hx hy _ => by
      rw [mem_upair, or_self] at hx hy; rw [hx, hy]
  have h3 : succ (∅ : V) ≼ᶜ upair a.1 a.1 := leC_of (F := fun _ => a.1) (fun _ _ => by simp)
    fun x y hx hy _ => by
      rw [(mem_succ.1 hx).resolve_left (notMem_empty x),
        (mem_succ.1 hy).resolve_left (notMem_empty y)]
  have h4 := (nm_fi (1 : Nm V)).of_leC h2
  have h5 : nc (succ a.1) = a + 1 := by
    rw [h1, nc_union (nm_fi a) h4 fun z hz hz' => by
      rw [mem_upair, or_self] at hz'; exact mem_irrefl a.1 (hz' ▸ hz), nc_self, nc_eq h4 h2 h3]
    congr 1
    exact nc_self (1 : Nm V)
  rw [← h5]
  exact congrArg Subtype.val (nc_self ⟨succ a.1, succ_mem_omega a.2⟩)

theorem nm_lt_iff_mem {a b : Nm V} : a < b ↔ a.1 ∈ b.1 := by
  rw [lt_iff_not_ge]
  exact (not_congr ((nm_ord a).not_mem_iff (nm_ord b)).symm).trans not_not

theorem nm_lt_iff {a b : Nm V} : a < b ↔ a + 1 ≤ b := by
  rw [nm_lt_iff_mem]
  show _ ↔ (a + 1).1 ⊆ b.1
  rw [nm_succ]
  constructor
  · intro h z hz
    rcases mem_succ.1 hz with h1 | rfl
    · exact (nm_ord b).1 _ h z h1
    · exact h
  · exact fun h => h _ (mem_succ.2 (.inr rfl))

theorem nm_add_le {a b : Nm V} (h : a ≤ b) (c : Nm V) : a + c ≤ b + c := by
  refine (nc_le_iff (dsum_fi (nm_fi _) (nm_fi _)) (dsum_fi (nm_fi _) (nm_fi _))).2
    (leC_of_subset fun z hz => ?_)
  rcases mem_dsum.1 hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact mem_dsum.2 (.inl ⟨x, h x hx, rfl⟩)
  · exact mem_dsum.2 (.inr ⟨x, hx, rfl⟩)

theorem nm_mul_le {a b : Nm V} (h : a ≤ b) (c : Nm V) : a * c ≤ b * c :=
  (nc_le_iff ((nm_fi _).prod (nm_fi _)) ((nm_fi _).prod (nm_fi _))).2
    (prod_leC (leC_of_subset h) (.refl _))

theorem nm_zero_le (a : Nm V) : 0 ≤ a := fun z hz => (notMem_empty z hz).elim

theorem nm_add_lt {a b : Nm V} (h : a < b) (c : Nm V) : a + c < b + c := by
  rw [nm_lt_iff] at h ⊢
  have := nm_add_le h c
  rwa [add_right_comm] at this

theorem nm_mul_lt {a b c : Nm V} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 := nm_mul_le (nm_lt_iff.1 h) c
  rw [add_mul, one_mul] at h1
  refine lt_of_lt_of_le ?_ h1
  have := nm_add_lt hc (a * c)
  rwa [zero_add, add_comm] at this

instance : IsStrictOrderedRing (Nm V) where
  add_le_add_left a b h c := nm_add_le h c
  le_of_add_le_add_left a b c h := by
    by_contra h1
    have := nm_add_lt (not_le.1 h1) a
    rw [add_comm c, add_comm b] at this
    exact absurd h (not_le.2 this)
  zero_le_one := nm_zero_le 1
  exists_pair_ne := ⟨0, 1, fun h => succ_ne_empty (∅ : V) (congrArg Subtype.val h).symm⟩
  mul_lt_mul_of_pos_left := fun a ha b c h => by
    show a * b < a * c
    rw [mul_comm a, mul_comm a]; exact nm_mul_lt h ha
  mul_lt_mul_of_pos_right := fun a ha b c h => nm_mul_lt h ha

theorem nm_induction {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) (h0 : P (0 : Nm V).1)
    (hs : ∀ n : Nm V, P n.1 → P (n + 1).1) (n : Nm V) : P n.1 :=
  omega_induction hP h0 (fun k hk h => nm_succ (⟨k, hk⟩ : Nm V) ▸ hs ⟨k, hk⟩ h) n.2

theorem nc_mono {a b : V} (hb : Fi b) (h : a ⊆ b) : nc a ≤ nc b :=
  (nc_le_iff (hb.subset h) hb).2 (leC_of_subset h)

instance : CanonicallyOrderedAdd (Nm V) where
  exists_add_of_le {a b} h := ⟨nc (b.1 \ a.1), by
    have h1 : b.1 = a.1 ∪ (b.1 \ a.1) := SetModel.ext fun z => by
      rw [mem_union, mem_sdiff]
      exact ⟨fun hz => (Classical.em (z ∈ a.1)).imp id fun h => ⟨hz, h⟩,
        fun hz => hz.elim (h z) And.left⟩
    conv_lhs => rw [← nc_self b, h1]
    rw [nc_union (nm_fi a) ((nm_fi b).subset fun z hz => (mem_sdiff.1 hz).1)
      fun z hz hz' => (mem_sdiff.1 hz').2 hz, nc_self]⟩
  le_self_add a b := by
    have h := nm_add_le (nm_zero_le b) a
    rwa [zero_add, add_comm] at h
  le_add_self a b := by
    have h := nm_add_le (nm_zero_le b) a
    rwa [zero_add] at h

/-! ### Powers of two -/

theorem pow2_zero : pow2 (0 : Nm V) = 1 := by
  have h : power (∅ : V) = succ ∅ := SetModel.ext fun z => by
    rw [mem_power, mem_succ]
    exact ⟨fun h => .inr (Subset.antisymm h fun x hx => (notMem_empty x hx).elim),
      fun h => h.elim (fun h => (notMem_empty z h).elim) fun h => h ▸ Subset.refl _⟩
  show nc (power ∅) = 1
  rw [h]; exact nc_self (1 : Nm V)

/-- The power set of a disjoint union. -/
theorem nc_power_union {a b : V} (ha : Fi a) (hb : Fi b) (h : ∀ z, z ∈ a → z ∉ b) :
    nc (power (a ∪ b)) = nc (power a) * nc (power b) := by
  rw [← nc_prod ha.power hb.power]
  refine nc_eq (ha.union hb).power (leC_of (F := fun s => opair (s ∩ a) (s ∩ b)) (fun s hs => ?_)
    fun s t hs ht h1 => ?_) (leC_of (F := fun p => pfst p ∪ psnd p) (fun p hp => ?_)
      fun p q hp hq h1 => ?_)
  · exact opair_mem_prod.2 ⟨mem_power.2 fun z hz => (mem_inter.1 hz).2,
      mem_power.2 fun z hz => (mem_inter.1 hz).2⟩
  · obtain ⟨h2, h3⟩ := opair_inj.1 h1
    have key : ∀ s t, s ∈ power (a ∪ b) → s ∩ a = t ∩ a → s ∩ b = t ∩ b → s ⊆ t :=
      fun s t hs h2 h3 z hz => by
        rcases mem_union.1 (mem_power.1 hs z hz) with h4 | h4
        · exact (mem_inter.1 (h2 ▸ mem_inter.2 ⟨hz, h4⟩ : z ∈ t ∩ a)).1
        · exact (mem_inter.1 (h3 ▸ mem_inter.2 ⟨hz, h4⟩ : z ∈ t ∩ b)).1
    exact Subset.antisymm (key s t hs h2 h3) (key t s ht h2.symm h3.symm)
  · obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]
    exact mem_power.2 fun z hz => mem_union.2 ((mem_union.1 hz).imp (mem_power.1 hs z)
      (mem_power.1 ht z))
  · obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 hp
    obtain ⟨s', t', hs', ht', rfl⟩ := mem_prod.1 hq
    rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair] at h1
    have key : ∀ {s t s' t' : V}, s ∈ power a → t ∈ power b → s' ∈ power a → t' ∈ power b →
        s ∪ t = s' ∪ t' → s ⊆ s' ∧ t ⊆ t' := fun hs ht hs' ht' h1 => ⟨fun z hz =>
          (mem_union.1 (h1 ▸ mem_union.2 (.inl hz))).resolve_right fun h2 =>
            h z (mem_power.1 hs z hz) (mem_power.1 ht' z h2), fun z hz =>
          (mem_union.1 (h1 ▸ mem_union.2 (.inr hz))).resolve_left fun h2 =>
            h z (mem_power.1 hs' z h2) (mem_power.1 ht z hz)⟩
    obtain ⟨h2, h3⟩ := key hs ht hs' ht' h1
    obtain ⟨h4, h5⟩ := key hs' ht' hs ht h1.symm
    rw [Subset.antisymm h2 h4, Subset.antisymm h3 h5]

theorem pow2_add (a b : Nm V) : pow2 (a + b) = pow2 a * pow2 b := by
  obtain ⟨A, B, -, ⟨hA, hB, -⟩, ⟨rfl, rfl, -⟩, h, -, -⟩ := exists_nc₃ a b 0
  rw [← nc_union hA hB h, ← nc_power (hA.union hB), ← nc_power hA, ← nc_power hB,
    nc_power_union hA hB h]

theorem pow2_one : pow2 (1 : Nm V) = 2 := by
  have h : power (succ (∅ : V)) = succ (succ ∅) := SetModel.ext fun z => by
    rw [mem_power, mem_succ, mem_succ]
    constructor
    · intro h
      by_cases h1 : (∅ : V) ∈ z
      · exact .inr (Subset.antisymm h fun x hx => by
          rwa [(mem_succ.1 hx).resolve_left (notMem_empty x)])
      · refine .inl (.inr (SetModel.ext fun x => ⟨fun hx => ?_, fun hx => (notMem_empty x hx).elim⟩))
        exact (h1 ((mem_succ.1 (h x hx)).resolve_left (notMem_empty x) ▸ hx)).elim
    · rintro ((h | rfl) | rfl)
      · exact (notMem_empty z h).elim
      · exact fun x hx => (notMem_empty x hx).elim
      · exact Subset.refl _
  show nc (power (succ ∅)) = 2
  rw [h, ← one_add_one_eq_two]
  refine nm_ext ?_
  rw [nm_succ]
  exact congrArg Subtype.val (nc_self ⟨succ (succ (∅ : V)), succ_mem_omega (1 : Nm V).2⟩)

theorem pow2_succ (a : Nm V) : pow2 (a + 1) = 2 * pow2 a := by rw [pow2_add, pow2_one, mul_comm]

theorem pow2_mono {a b : Nm V} (h : a ≤ b) : pow2 a ≤ pow2 b :=
  nc_mono (nm_fi b).power fun _ hz => mem_power.2 fun x hx => h x (mem_power.1 hz x hx)

theorem pow2_pos (a : Nm V) : 0 < pow2 a :=
  lt_of_lt_of_le (by rw [pow2_zero]; exact zero_lt_one) (pow2_mono (nm_zero_le a))

theorem lt_pow2 (a : Nm V) : a < pow2 a := by
  refine not_le.1 fun h => not_power_leC a.1 ?_
  rw [← nc_le_iff (nm_fi a).power (nm_fi a), nc_self]; exact h

/-! ### Bounds of finite families -/

/-- If each element `s` of a finite set has a number `n` with the monotone property `R s n`, then some
number has the property for all elements. -/
theorem fi_bound {S : V} (hS : Fi S) {R : V → V → Prop}
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (hm : ∀ s m n, m ∈ (omega : V) → n ∈ (omega : V) → m ⊆ n → R s m → R s n)
    (h : ∀ s, s ∈ S → ∃ n, n ∈ (omega : V) ∧ R s n) :
    ∃ n, n ∈ (omega : V) ∧ ∀ s, s ∈ S → R s n := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  refine fins_induction (X := S) (P := fun T => ∃ n, n ∈ (omega : V) ∧ ∀ s, s ∈ T → R s n)
    ⟨∅, empty_mem_omega, fun s hs => (notMem_empty s hs).elim⟩ (fun T x _ hx ⟨n, hn, h1⟩ => ?_) hS
  obtain ⟨m, hm', h2⟩ := h x hx
  obtain ⟨N, hN, h3, h4⟩ : ∃ N : V, N ∈ (omega : V) ∧ m ⊆ N ∧ n ⊆ N := by
    rcases (isOrd_of_mem_omega hm').mem_or_subset (isOrd_of_mem_omega hn) with h3 | h3
    · exact ⟨n, hn, (isOrd_of_mem_omega hn).1 m h3, Subset.refl n⟩
    · exact ⟨m, hm', Subset.refl m, h3⟩
  refine ⟨N, hN, fun s hs => ?_⟩
  rcases mem_union.1 hs with hs | hs
  · exact hm s n N hn hN h4 (h1 s hs)
  · rw [mem_upair, or_self] at hs; subst hs; exact hm s m N hm' hN h3 h2

/-- A definable property of numbers that some number has, has a least number. -/
theorem exists_min {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) (h : ∃ n : Nm V, P n.1) :
    ∃ n : Nm V, P n.1 ∧ ∀ m : Nm V, m < n → ¬ P m.1 := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, -, h1, h2⟩ := (nm_ord n).exists_least
    (P := fun n => n ∈ (omega : V) ∧ P n) ⟨n.2, hn⟩
  exact ⟨⟨k, h1.1⟩, h1.2, fun m hm h3 => h2 m.1 (nm_lt_iff_mem.1 hm) ⟨m.2, h3⟩⟩

end Semiring

end DerivedModel
