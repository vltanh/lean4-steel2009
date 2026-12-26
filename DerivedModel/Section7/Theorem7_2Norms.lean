module

public import DerivedModel.Section7.Theorem7_2Choice
public import SetModel.Reflection.Setting
public import SetModel.Suslin.GoodTree

/-!
# One Suslin set for the relations of a norm

Let `X` be a complete Suslin set with a norm `φ` whose relations `≤*` and `<*` are Suslin. One
Suslin set `A` of reals codes the set `X`, the relations `≤*`, `<*`, their restrictions to initial
segments, and the continuous preimages of `X`. The first digit of an element of `A` says which part
it belongs to.

* `PtA A z`: the real `z` belongs to `X`. `LtA A u v`: `u <* v`. `LeA A v u`: `v ≤* u`.
* `RiA A y w`: the real `w` codes a pair `u <* v` with `v ≤* y`. `RoA A y w`: `y ∈ X`, and `w` does
  not code such a pair. For `y ∈ X` the sections of `A` at `y` given by `RiA` and `RoA` are
  complements.
* `UnA A c w`: the value at `w` of the function with the code `c` belongs to `X`.
* `NRel R A`: the relations between these parts for the reals in `R`. `WfA A`: a nonempty subset of
  `X` has a `≤*`-least element.
* `SuslinTop.exists_nmSet`: such a set `A` exists for the complete set of a largest Suslin class.
* `nRel_map_iff`: the relations pass between models along end embeddings.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The real `z` belongs to the complete set. -/
def PtA (A z : V) : Prop := mk (num 0) z ∈ A

/-- The relation `u <* v`. -/
def LtA (A u v : V) : Prop := mk (num 1) (jn v u) ∈ A

/-- The relation `v ≤* u`. -/
def LeA (A v u : V) : Prop := mk (num 2) (jn v u) ∈ A

/-- The real `w` codes a pair `u <* v` with `v ≤* y`. -/
def RiA (A y w : V) : Prop := mk (num 3) (jn y w) ∈ A

/-- The real `y` belongs to the complete set, and `w` does not code a pair `u <* v` with `v ≤* y`.
-/
def RoA (A y w : V) : Prop := mk (num 4) (jn y w) ∈ A

/-- The value at `w` of the function with the code `c` belongs to the complete set. -/
def UnA (A c w : V) : Prop := mk (num 5) (jn c w) ∈ A

/-- The relations between the parts of the set `A`, for the reals in `R`. -/
structure NRel (R A : V) : Prop where
  lt_left : ∀ u v, u ∈ R → v ∈ R → LtA A u v → PtA A u
  out : ∀ u v, u ∈ R → v ∈ R → PtA A u → ¬ PtA A v → LtA A u v
  lt_or : ∀ u v, u ∈ R → v ∈ R → PtA A v → LtA A u v ∨ LeA A v u
  not_both : ∀ u v, u ∈ R → v ∈ R → LtA A u v → ¬ LeA A v u
  trans : ∀ u v w, u ∈ R → v ∈ R → w ∈ R → LtA A u v → LeA A v w → LeA A u w
  rel : ∀ y w, y ∈ R → w ∈ R → (RiA A y w ↔ LtA A (evn w) (odd w) ∧ LeA A (odd w) y)
  rel_or : ∀ y w, y ∈ R → w ∈ R → PtA A y → RiA A y w ∨ RoA A y w
  rel_not : ∀ y w, y ∈ R → w ∈ R → RiA A y w → ¬ RoA A y w
  un : ∀ c w, c ∈ R → w ∈ R → (UnA A c w ↔ PtA A (cf c w))

/-- A nonempty set of reals of the complete set has a least element for `≤*`. -/
def WfA (A : V) : Prop := ∀ Z, Z ⊆ Rl V → (∃ z, z ∈ Z) → (∀ z, z ∈ Z → PtA A z) →
  ∃ z, z ∈ Z ∧ ∀ z', z' ∈ Z → LeA A z z'

theorem nRel_iff {R A : V} : NRel R A ↔
    (∀ u v, u ∈ R → v ∈ R → LtA A u v → PtA A u) ∧
    (∀ u v, u ∈ R → v ∈ R → PtA A u → ¬ PtA A v → LtA A u v) ∧
    (∀ u v, u ∈ R → v ∈ R → PtA A v → LtA A u v ∨ LeA A v u) ∧
    (∀ u v, u ∈ R → v ∈ R → LtA A u v → ¬ LeA A v u) ∧
    (∀ u v w, u ∈ R → v ∈ R → w ∈ R → LtA A u v → LeA A v w → LeA A u w) ∧
    (∀ y w, y ∈ R → w ∈ R → (RiA A y w ↔ LtA A (evn w) (odd w) ∧ LeA A (odd w) y)) ∧
    (∀ y w, y ∈ R → w ∈ R → PtA A y → RiA A y w ∨ RoA A y w) ∧
    (∀ y w, y ∈ R → w ∈ R → RiA A y w → ¬ RoA A y w) ∧
    ∀ c w, c ∈ R → w ∈ R → (UnA A c w ↔ PtA A (cf c w)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.ptA (hf : UT f) (hg : UT g) : UP fun A c => PtA (f A c) (g A c) := by
  unfold PtA; simp only [num]; prove_up

@[defnu] protected theorem UP.ltA (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => LtA (f A c) (g A c) (h A c) := by unfold LtA; simp only [num]; prove_up

@[defnu] protected theorem UP.leA (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => LeA (f A c) (g A c) (h A c) := by unfold LeA; simp only [num]; prove_up

@[defnu] protected theorem UP.riA (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => RiA (f A c) (g A c) (h A c) := by unfold RiA; simp only [num]; prove_up

@[defnu] protected theorem UP.roA (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => RoA (f A c) (g A c) (h A c) := by unfold RoA; simp only [num]; prove_up

@[defnu] protected theorem UP.unA (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => UnA (f A c) (g A c) (h A c) := by unfold UnA; simp only [num]; prove_up

@[defnu] protected theorem UP.nRel (hf : UT f) (hg : UT g) : UP fun A c => NRel (f A c) (g A c) := by
  simp only [nRel_iff]; prove_up

@[defnu] protected theorem UP.wfA (hf : UT f) : UP fun A c => WfA (f A c) := by
  unfold WfA; prove_up

end Uniform

theorem NRel.mono {R R' A : V} (h : NRel R A) (hR : R' ⊆ R) : NRel R' A where
  lt_left u v hu hv := h.lt_left u v (hR u hu) (hR v hv)
  out u v hu hv := h.out u v (hR u hu) (hR v hv)
  lt_or u v hu hv := h.lt_or u v (hR u hu) (hR v hv)
  not_both u v hu hv := h.not_both u v (hR u hu) (hR v hv)
  trans u v w hu hv hw := h.trans u v w (hR u hu) (hR v hv) (hR w hw)
  rel y w hy hw := h.rel y w (hR y hy) (hR w hw)
  rel_or y w hy hw := h.rel_or y w (hR y hy) (hR w hw)
  rel_not y w hy hw := h.rel_not y w (hR y hy) (hR w hw)
  un c w hc hw := h.un c w (hR c hc) (hR w hw)

end Defs

/-! ### Transfer between models -/

section Transfer

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZF V] [IsZF U] (e : EndEmb V U) {A R : V} {A' : U}
  (hA : ∀ x, x ∈ Rl V → (e x ∈ A' ↔ x ∈ A)) {x y z : V}

include hA

theorem ptA_map_iff (hx : x ∈ Rl V) : PtA A' (e x) ↔ PtA A x := by
  rw [PtA, ← e.map_num 0, ← e.map_mk (num_mem_omega _) hx, hA _ (mk_mem (num_mem_omega _) hx)]; rfl

theorem ltA_map_iff (hx : x ∈ Rl V) (hy : y ∈ Rl V) : LtA A' (e x) (e y) ↔ LtA A x y := by
  rw [LtA, ← e.map_num 1, ← e.map_jn hy hx, ← e.map_mk (num_mem_omega _) (jn_mem hy hx),
    hA _ (mk_mem (num_mem_omega _) (jn_mem hy hx))]; rfl

theorem leA_map_iff (hx : x ∈ Rl V) (hy : y ∈ Rl V) : LeA A' (e x) (e y) ↔ LeA A x y := by
  rw [LeA, ← e.map_num 2, ← e.map_jn hx hy, ← e.map_mk (num_mem_omega _) (jn_mem hx hy),
    hA _ (mk_mem (num_mem_omega _) (jn_mem hx hy))]; rfl

theorem riA_map_iff (hx : x ∈ Rl V) (hy : y ∈ Rl V) : RiA A' (e x) (e y) ↔ RiA A x y := by
  rw [RiA, ← e.map_num 3, ← e.map_jn hx hy, ← e.map_mk (num_mem_omega _) (jn_mem hx hy),
    hA _ (mk_mem (num_mem_omega _) (jn_mem hx hy))]; rfl

theorem roA_map_iff (hx : x ∈ Rl V) (hy : y ∈ Rl V) : RoA A' (e x) (e y) ↔ RoA A x y := by
  rw [RoA, ← e.map_num 4, ← e.map_jn hx hy, ← e.map_mk (num_mem_omega _) (jn_mem hx hy),
    hA _ (mk_mem (num_mem_omega _) (jn_mem hx hy))]; rfl

theorem unA_map_iff (hx : x ∈ Rl V) (hy : y ∈ Rl V) : UnA A' (e x) (e y) ↔ UnA A x y := by
  rw [UnA, ← e.map_num 5, ← e.map_jn hx hy, ← e.map_mk (num_mem_omega _) (jn_mem hx hy),
    hA _ (mk_mem (num_mem_omega _) (jn_mem hx hy))]; rfl

/-- **Transfer of the relations** along an end embedding. -/
theorem nRel_map_iff (hR : R ⊆ Rl V) : NRel (e R) A' ↔ NRel R A := by
  have h2 : ∀ {P : U → U → Prop}, (∀ u v, u ∈ e R → v ∈ e R → P u v) ↔
      ∀ u v, u ∈ R → v ∈ R → P (e u) (e v) := fun {P} => by
    constructor
    · intro h u v hu hv; exact h _ _ (e.mem_iff.2 hu) (e.mem_iff.2 hv)
    · intro h u v hu hv
      obtain ⟨u, hu, rfl⟩ := e.mem_map.1 hu
      obtain ⟨v, hv, rfl⟩ := e.mem_map.1 hv
      exact h u v (e.mem_iff.1 hu) (e.mem_iff.1 hv)
  have h3 : ∀ {P : U → U → U → Prop}, (∀ u v w, u ∈ e R → v ∈ e R → w ∈ e R → P u v w) ↔
      ∀ u v w, u ∈ R → v ∈ R → w ∈ R → P (e u) (e v) (e w) := fun {P} => by
    constructor
    · intro h u v w hu hv hw; exact h _ _ _ (e.mem_iff.2 hu) (e.mem_iff.2 hv) (e.mem_iff.2 hw)
    · intro h u v w hu hv hw
      obtain ⟨u, hu, rfl⟩ := e.mem_map.1 hu
      obtain ⟨v, hv, rfl⟩ := e.mem_map.1 hv
      obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hw
      exact h u v w (e.mem_iff.1 hu) (e.mem_iff.1 hv) (e.mem_iff.1 hw)
  rw [nRel_iff, nRel_iff, h2, h2, h2, h2, h3, h2, h2, h2, h2]
  have hc : ∀ {P Q : V → V → Prop}, (∀ u v, u ∈ Rl V → v ∈ Rl V → (P u v ↔ Q u v)) →
      ((∀ u v, u ∈ R → v ∈ R → P u v) ↔ ∀ u v, u ∈ R → v ∈ R → Q u v) := fun h =>
    forall₂_congr fun u v => forall₂_congr fun hu hv => h u v (hR u hu) (hR v hv)
  refine and_congr (hc fun u v hu hv => ?_) (and_congr (hc fun u v hu hv => ?_) (and_congr
    (hc fun u v hu hv => ?_) (and_congr (hc fun u v hu hv => ?_) (and_congr (forall₃_congr fun u v w =>
      forall₃_congr fun hu hv hw => ?_) (and_congr (hc fun u v hu hv => ?_) (and_congr
        (hc fun u v hu hv => ?_) (and_congr (hc fun u v hu hv => ?_) (hc fun u v hu hv => ?_))))))))
  · rw [ltA_map_iff e hA hu hv, ptA_map_iff e hA hu]
  · rw [ltA_map_iff e hA hu hv, ptA_map_iff e hA hu, ptA_map_iff e hA hv]
  · rw [ltA_map_iff e hA hu hv, ptA_map_iff e hA hv, leA_map_iff e hA hv hu]
  · rw [ltA_map_iff e hA hu hv, leA_map_iff e hA hv hu]
  · rw [ltA_map_iff e hA (hR u hu) (hR v hv), leA_map_iff e hA (hR v hv) (hR w hw),
      leA_map_iff e hA (hR u hu) (hR w hw)]
  · rw [riA_map_iff e hA hu hv, ← e.map_evn, ← e.map_odd, ltA_map_iff e hA (evn_mem hv) (odd_mem hv),
      leA_map_iff e hA (odd_mem hv) hu]
  · rw [riA_map_iff e hA hu hv, roA_map_iff e hA hu hv, ptA_map_iff e hA hu]
  · rw [riA_map_iff e hA hu hv, roA_map_iff e hA hu hv]
  · rw [unA_map_iff e hA hu hv, ← e.map_cf, ptA_map_iff e hA (cf_mem hu hv)]

end Transfer

/-! ### The set of a largest Suslin class -/

section Exists

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The relation `u <* v` of the norm `φ` on `X`. -/
def LtN (X φ u v : V) : Prop := u ∈ X ∧ (v ∉ X ∨ app φ u ∈ app φ v)

/-- The relation `u ≤* v` of the norm `φ` on `X`. -/
def LeN' (X φ u v : V) : Prop := u ∈ X ∧ (v ∉ X ∨ app φ u ⊆ app φ v)

/-- The set that codes the relations of the norm `φ` on `X`. -/
def InNm (X φ v : V) : Prop :=
  (tg v = num 0 ∧ odd v ∈ X) ∨ (tg v = num 1 ∧ LtN X φ (odd (odd v)) (evn (odd v))) ∨
  (tg v = num 2 ∧ LeN' X φ (evn (odd v)) (odd (odd v))) ∨
  (tg v = num 3 ∧ LtN X φ (evn (odd (odd v))) (odd (odd (odd v))) ∧
    LeN' X φ (odd (odd (odd v))) (evn (odd v))) ∨
  (tg v = num 4 ∧ evn (odd v) ∈ X ∧ (LeN' X φ (odd (odd (odd v))) (evn (odd (odd v))) ∨
    LtN X φ (evn (odd v)) (odd (odd (odd v))))) ∨
  (tg v = num 5 ∧ cf (evn (odd v)) (odd (odd v)) ∈ X)

theorem inNm_mk {X φ v : V} (hv : v ∈ Rl V) :
    (InNm X φ (mk (num 0) v) ↔ v ∈ X) ∧
    (InNm X φ (mk (num 1) v) ↔ LtN X φ (odd v) (evn v)) ∧
    (InNm X φ (mk (num 2) v) ↔ LeN' X φ (evn v) (odd v)) ∧
    (InNm X φ (mk (num 3) v) ↔ LtN X φ (evn (odd v)) (odd (odd v)) ∧ LeN' X φ (odd (odd v)) (evn v)) ∧
    (InNm X φ (mk (num 4) v) ↔ evn v ∈ X ∧ (LeN' X φ (odd (odd v)) (evn (odd v)) ∨
      LtN X φ (evn v) (odd (odd v)))) ∧
    (InNm X φ (mk (num 5) v) ↔ cf (evn v) (odd v) ∈ X) := by
  unfold InNm
  simp only [tg_mk (num_mem_omega _) hv, odd_mk (num_mem_omega _) hv, num_eq_iff]
  simp

/-- **One Suslin set for the relations of the norm** of a complete Suslin set. -/
theorem _root_.SetModel.SuslinTop.exists_nmSet (S : SuslinTop V) : ∃ A : V, IsSuslin A ∧ NRel (Rl V) A ∧
    (∀ z, z ∈ Rl V → (PtA A z ↔ z ∈ S.X)) ∧
    ∀ u v, u ∈ Rl V → v ∈ Rl V → (LeA A u v ↔ LeN' S.X S.φ u v) := by
  have hΓ := S.ptCl
  have hX : ∀ {x : V → V}, InR (susC V) x → InP (susC V) fun v => x v ∈ S.X := fun h => hΓ.comp S.inP_X h
  have hle : ∀ {x y : V → V}, InR (susC V) x → InR (susC V) y →
      InP (susC V) fun v => LeN' S.X S.φ (x v) (y v) := fun {x y} hx hy =>
    (hΓ.comp S.inP_le (x := fun w => jn (x w) (y w)) (hΓ.inR_jn hx hy)).congr fun w hw => by
      rw [evn_jn (hx.mem hw) (hy.mem hw), odd_jn (hx.mem hw) (hy.mem hw)]; rfl
  have hlt : ∀ {x y : V → V}, InR (susC V) x → InR (susC V) y →
      InP (susC V) fun v => LtN S.X S.φ (x v) (y v) := fun {x y} hx hy =>
    (hΓ.comp S.inP_lt (x := fun w => jn (x w) (y w)) (hΓ.inR_jn hx hy)).congr fun w hw => by
      rw [evn_jn (hx.mem hw) (hy.mem hw), odd_jn (hx.mem hw) (hy.mem hw)]; rfl
  have h1 : InP (susC V) (InNm S.X S.φ) := by
    unfold InNm
    exact hΓ.or (hΓ.and (by prove_inp) (hX (by prove_inp)))
      (hΓ.or (hΓ.and (by prove_inp) (hlt (by prove_inp) (by prove_inp)))
      (hΓ.or (hΓ.and (by prove_inp) (hle (by prove_inp) (by prove_inp)))
      (hΓ.or (hΓ.and (by prove_inp) (hΓ.and (hlt (by prove_inp) (by prove_inp))
        (hle (by prove_inp) (by prove_inp))))
      (hΓ.or (hΓ.and (by prove_inp) (hΓ.and (hX (by prove_inp)) (hΓ.or (hle (by prove_inp) (by prove_inp))
        (hlt (by prove_inp) (by prove_inp))))) (hΓ.and (by prove_inp) (hX (by prove_inp)))))))
  obtain ⟨A, hA, hAm⟩ := h1
  have hm : ∀ (k : ℕ) z, z ∈ Rl V → (mk (num k) z ∈ A ↔ InNm S.X S.φ (mk (num k) z)) := fun k z hz =>
    hAm _ (mk_mem (num_mem_omega _) hz)
  have hpt : ∀ z, z ∈ Rl V → (PtA A z ↔ z ∈ S.X) := fun z hz => (hm _ _ hz).trans (inNm_mk hz).1
  have hltA : ∀ u v, u ∈ Rl V → v ∈ Rl V → (LtA A u v ↔ LtN S.X S.φ u v) := fun u v hu hv => by
    rw [LtA, hm _ _ (jn_mem hv hu), (inNm_mk (jn_mem hv hu)).2.1, evn_jn hv hu, odd_jn hv hu]
  have hleA : ∀ u v, u ∈ Rl V → v ∈ Rl V → (LeA A u v ↔ LeN' S.X S.φ u v) := fun u v hu hv => by
    rw [LeA, hm _ _ (jn_mem hu hv), (inNm_mk (jn_mem hu hv)).2.2.1, evn_jn hu hv, odd_jn hu hv]
  have hri : ∀ y w, y ∈ Rl V → w ∈ Rl V → (RiA A y w ↔ LtN S.X S.φ (evn w) (odd w) ∧
      LeN' S.X S.φ (odd w) y) := fun y w hy hw => by
    rw [RiA, hm _ _ (jn_mem hy hw), (inNm_mk (jn_mem hy hw)).2.2.2.1, evn_jn hy hw, odd_jn hy hw]
  have hro : ∀ y w, y ∈ Rl V → w ∈ Rl V → (RoA A y w ↔ y ∈ S.X ∧ (LeN' S.X S.φ (odd w) (evn w) ∨
      LtN S.X S.φ y (odd w))) := fun y w hy hw => by
    rw [RoA, hm _ _ (jn_mem hy hw), (inNm_mk (jn_mem hy hw)).2.2.2.2.1, evn_jn hy hw, odd_jn hy hw]
  have hO : ∀ {x}, x ∈ S.X → IsOrd (app S.φ x) := fun hx => S.norm.1.mem (S.norm.2.1.app_mem hx)
  have key : ∀ {u v}, v ∈ S.X → (LtN S.X S.φ u v ↔ ¬ LeN' S.X S.φ v u) := fun {u v} hv => by
    unfold LtN LeN'
    by_cases hu : u ∈ S.X
    · simp only [hu, hv, true_and, not_true, false_or]
      constructor
      · intro h1 h2; exact mem_irrefl _ (h2 _ h1)
      · intro h1
        exact ((hO hu).mem_or_subset (hO hv)).resolve_right h1
    · simp [hu, hv]
  refine ⟨A, mem_susC.1 hA, ⟨fun u v hu hv h => ?_, fun u v hu hv h h' => ?_, fun u v hu hv h => ?_,
    fun u v hu hv h => ?_, fun u v w hu hv hw h h' => ?_, fun y w hy hw => ?_, fun y w hy hw h => ?_,
    fun y w hy hw h => ?_, fun c w hc hw => ?_⟩, hpt, hleA⟩
  · exact (hpt u hu).2 ((hltA u v hu hv).1 h).1
  · exact (hltA u v hu hv).2 ⟨(hpt u hu).1 h, .inl fun h1 => h' ((hpt v hv).2 h1)⟩
  · rw [hltA u v hu hv, hleA v u hv hu, key ((hpt v hv).1 h)]; exact (em _).symm
  · rw [hltA u v hu hv] at h
    rw [hleA v u hv hu]
    intro h1
    exact (key h1.1).1 h h1
  · rw [hltA u v hu hv] at h
    rw [hleA v w hv hw] at h'
    rw [hleA u w hu hw]
    refine ⟨h.1, h'.2.imp id fun h1 => ?_⟩
    exact Subset.trans ((hO h'.1).1 _ (h.2.resolve_left fun h2 => h2 h'.1)) h1
  · rw [hri y w hy hw, hltA _ _ (evn_mem hw) (odd_mem hw), hleA _ _ (odd_mem hw) hy]
  · rw [hpt y hy] at h
    rw [hri y w hy hw, hro y w hy hw, and_iff_right h]
    by_cases h1 : LeN' S.X S.φ (odd w) y
    · rw [key h1.1, and_iff_left h1]
      exact (em _).symm.imp id .inl
    · refine .inr (.inr ?_)
      by_cases h2 : odd w ∈ S.X
      · exact (key h2).2 h1
      · exact ⟨h, .inl h2⟩
  · rw [hri y w hy hw] at h
    rw [hro y w hy hw]
    rintro ⟨-, h1 | h1⟩
    · exact (key h.2.1).1 h.1 h1
    · exact (key h.2.1).1 h1 h.2
  · rw [UnA, hm _ _ (jn_mem hc hw), (inNm_mk (jn_mem hc hw)).2.2.2.2.2, evn_jn hc hw, odd_jn hc hw,
      hpt _ (cf_mem hc hw)]

end Exists

end DerivedModel
