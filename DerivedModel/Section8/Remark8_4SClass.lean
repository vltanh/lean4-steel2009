module

public import DerivedModel.Basic.SharpHC
public import DerivedModel.Section8.Remark8_4SSmall
public import SetModel.HODWoodin.Vopenka
public import SetModel.Reflection.CompareTrees

/-!
# The hereditarily ordinal definable sets of `L(P)` are a class `L(X)`

Let `W` be a countable model of ZF such that `W = L(P)`, and let `N = HM P` be the class of the sets of `W` that are
hereditarily ordinal definable from `P`. Then `N = L(X)` for an element `X` of `N` (`exists_forall_inL_HM`).

* `vkF hT h0`: the nonempty open sets of the forcing notion `Col(ω, T)`, where `T` is the transitive closure of `{P}`,
  that are ordinal definable from `P`, ordered by inclusion. As in the algebra of Vopěnka they are listed by an ordinal in
  the order of their definitions, and the order on the ordinal belongs to `N`.
* `vkGen`: a generic filter `c` on `Col(ω, T)` gives a filter on this forcing notion that is generic over `N`.
* The filter `c` gives a function of `ω` onto `T`, and the relation `∈` between the values of this function can be
  computed from the generic filter over `N` by a relation of `N`. Let `X` be the pair of the forcing notion and this
  relation. Then the extension of `L(X)` contains a real that codes `P`, so it contains `L(P) = W` and `N`.
* If a set `Z` of `N` with elements in `L(X)` is the value of a name `σ` of `L(X)`, then a condition forces this over `N`,
  and `Z` is the set of the elements that this condition forces to belong to `σ`. The forcing relation is that of `L(X)`,
  so `Z` is in `L(X)`.

`exists_forall_inL_parP` is the case of the Prikry forcing: the model `N` of the `HomModel` is a class `L(X)`.

## References

* P. Vopěnka, P. Hájek, *The theory of semisets*, North-Holland (1972).
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 3. The model there is a class `L[X]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The definable open sets of finite sequences -/

section Open

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {P T D ξ η i j : V}

/-- The nonempty open sets of finite sequences in `T` that are ordinal definable from `P`. -/
noncomputable def vkS (P T : V) : V := sep (power (FinSeq T)) fun A =>
  A ≠ ∅ ∧ IsOD P A ∧ ∀ p, p ∈ A → ∀ q, q ∈ FinSeq T → p ⊆ q → q ∈ A

/-- The length of the enumeration of the definable open sets. -/
noncomputable def vkN (P T : V) : V := enN P (vkS P T)

/-- The definable open set with the index `ξ`. -/
noncomputable def vkI (P T ξ : V) : V := enI P (vkS P T) ξ

/-- The order: the inclusion of the open sets. -/
noncomputable def vkR (P T : V) : V :=
  sep (prod (vkN P T) (vkN P T)) fun w => vkI P T (pfst w) ⊆ vkI P T (psnd w)

/-- The finite sequences whose values at `i` and `j` satisfy `p(i) ∈ p(j)`. -/
noncomputable def vkB (T i j : V) : V := sep (FinSeq T) fun p => i ∈ dom p ∧ j ∈ dom p ∧ app p i ∈ app p j

/-- The set of the `⟨⟨i, j⟩, ξ⟩` such that `ξ` is the index of the set `{p : p(i) ∈ p(j)}`. -/
noncomputable def vkE (P T : V) : V := sep (prod (prod omega omega) (vkN P T)) fun w =>
  vkI P T (psnd w) = vkB T (pfst (pfst w)) (psnd (pfst w))

section Def

variable {f g h : (Fin n → V) → V} {f' g' h' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.vkS (hf : DT f) (hg : DT g) : DT fun c => vkS (f c) (g c) := by
  unfold DerivedModel.vkS; prove_def

@[defnu] protected theorem UT.vkS (hf : UT f') (hg : UT g') : UT fun A c => vkS (f' A c) (g' A c) := by
  unfold DerivedModel.vkS; prove_up

@[defn] protected theorem DT.vkN (hf : DT f) (hg : DT g) : DT fun c => vkN (f c) (g c) := by
  unfold DerivedModel.vkN; prove_def

@[defnu] protected theorem UT.vkN (hf : UT f') (hg : UT g') : UT fun A c => vkN (f' A c) (g' A c) := by
  unfold DerivedModel.vkN; prove_up

@[defn] protected theorem DT.vkI (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => vkI (f c) (g c) (h c) := by
  unfold DerivedModel.vkI; prove_def

@[defnu] protected theorem UT.vkI (hf : UT f') (hg : UT g') (hh : UT h') :
    UT fun A c => vkI (f' A c) (g' A c) (h' A c) := by unfold DerivedModel.vkI; prove_up

@[defnu] protected theorem UT.vkR (hf : UT f') (hg : UT g') : UT fun A c => vkR (f' A c) (g' A c) := by
  unfold DerivedModel.vkR; prove_up

@[defn] protected theorem DT.vkB (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => vkB (f c) (g c) (h c) := by
  unfold DerivedModel.vkB; prove_def

@[defnu] protected theorem UT.vkB (hf : UT f') (hg : UT g') (hh : UT h') :
    UT fun A c => vkB (f' A c) (g' A c) (h' A c) := by unfold DerivedModel.vkB; prove_up

@[defnu] protected theorem UT.vkE (hf : UT f') (hg : UT g') : UT fun A c => vkE (f' A c) (g' A c) := by
  unfold DerivedModel.vkE; prove_up

end Def

theorem mem_vkS {A : V} : A ∈ vkS P T ↔ A ⊆ FinSeq T ∧ A ≠ ∅ ∧ IsOD P A ∧
    ∀ p, p ∈ A → ∀ q, q ∈ FinSeq T → p ⊆ q → q ∈ A := by rw [vkS, mem_sep, mem_power]

theorem isOD_of_mem_vkS (P T : V) : ∀ A, A ∈ vkS P T → IsOD P A := fun _ h => (mem_vkS.1 h).2.2.1

theorem isOrd_vkN (P T : V) : IsOrd (vkN P T) := isOrd_enN _ _

theorem vkI_spec (hξ : ξ ∈ vkN P T) : vkI P T ξ ⊆ FinSeq T ∧ vkI P T ξ ≠ ∅ ∧ IsOD P (vkI P T ξ) ∧
    ∀ p, p ∈ vkI P T ξ → ∀ q, q ∈ FinSeq T → p ⊆ q → q ∈ vkI P T ξ :=
  mem_vkS.1 (enI_mem (isOD_of_mem_vkS P T) hξ)

theorem exists_vkI {A : V} (hA : A ∈ vkS P T) : ∃ ξ, ξ ∈ vkN P T ∧ vkI P T ξ = A :=
  enI_surj (isOD_of_mem_vkS P T) hA

theorem le_vkR : Le (vkN P T) (vkR P T) ξ η ↔ ξ ∈ vkN P T ∧ η ∈ vkN P T ∧ vkI P T ξ ⊆ vkI P T η := by
  rw [Le, vkR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]; tauto

theorem mem_vkB {p : V} : p ∈ vkB T i j ↔ p ∈ FinSeq T ∧ i ∈ dom p ∧ j ∈ dom p ∧ app p i ∈ app p j := mem_sep

theorem mem_vkE : opair (opair i j) ξ ∈ vkE P T ↔
    (i ∈ (omega : V) ∧ j ∈ (omega : V)) ∧ ξ ∈ vkN P T ∧ vkI P T ξ = vkB T i j := by
  rw [vkE, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair, and_assoc]

theorem hD_vkR (hT : IsOD P T) : HD P (vkR P T) :=
  .of_subset_prod (isOrd_vkN P T) (isOrd_vkN P T) (fun _ hw => ((mem_sep).1 hw).1)
    (IsOD.op₂ (F := fun _ P T => vkR P T) (by prove_up) (.self P) hT)

theorem hD_vkE (hT : IsOD P T) : HD P (vkE P T) :=
  .of_subset (IsOD.op₂ (F := fun _ P T => vkE P T) (by prove_up) (.self P) hT) fun u hu => by
    obtain ⟨w, ξ, hw, hξ, rfl⟩ := mem_prod.1 ((mem_sep).1 hu).1
    obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 hw
    exact ((HD.ord (isOrd_of_mem_omega hk)).opair (.ord (isOrd_of_mem_omega hm))).opair
      (.ord ((isOrd_vkN P T).mem hξ))

theorem isPoset_vk (hT : IsOD P T) : IsPoset (vkN P T) (vkR P T) := by
  have h0 : FinSeq T ∈ vkS P T := mem_vkS.2 ⟨Subset.refl _, nonempty_iff.2 ⟨∅, empty_mem_FinSeq T⟩,
    IsOD.op₁ (F := fun _ T => FinSeq T) (by prove_up) hT, fun _ _ q hq _ => hq⟩
  obtain ⟨ξ, hξ, -⟩ := exists_vkI h0
  refine ⟨⟨ξ, hξ⟩, fun ξ hξ => le_vkR.2 ⟨hξ, hξ, Subset.refl _⟩, fun a b c h1 h2 => ?_⟩
  obtain ⟨h3, -, h4⟩ := le_vkR.1 h1
  obtain ⟨-, h5, h6⟩ := le_vkR.1 h2
  exact le_vkR.2 ⟨h3, h5, fun x hx => h6 x (h4 x hx)⟩

/-- The forcing notion of the definable open sets, in the model `HM P`. -/
noncomputable def vkF (hT : IsOD P T) : ForcingNotion (HM P) where
  P := ⟨vkN P T, .ord (isOrd_vkN P T)⟩
  R := ⟨vkR P T, hD_vkR hT⟩
  isPoset := (HM.emb P).isPoset_iff.1 (isPoset_vk hT)

/-- **A generic filter on `Col(ω, T)` gives a generic filter over `HM P`**: the set of the definable open sets that it
meets. The union of a definable dense set of definable open sets is dense, because the set of the conditions without an
extension in the union is open and definable. -/
noncomputable def vkGen (hT : IsOD P T) (c : Generic (seqCol T)) : Generic (vkF hT) where
  carrier := {ξ | (ξ : V) ∈ vkN P T ∧ ∃ p, p ∈ c ∧ p ∈ vkI P T (ξ : V)}
  mem_P h := SetModel.coe_mem_coe.1 h.1
  up := fun {ξ η} ⟨_, p, hp, h⟩ h' => by
    obtain ⟨-, h1, h2⟩ := le_vkR.1 ((HM.emb P).le_iff.2 h')
    exact ⟨h1, p, hp, h2 _ h⟩
  dir := fun {ξ η} ⟨h1, p, hp, h2⟩ ⟨h3, q, hq, h4⟩ => by
    obtain ⟨r, hr, hrp, hrq⟩ := c.dir hp hq
    obtain ⟨a1, -, a2, a3⟩ := vkI_spec h1
    obtain ⟨b1, -, b2, b3⟩ := vkI_spec h3
    have hr' : r ∈ vkI P T (ξ : V) ∩ vkI P T (η : V) := mem_inter.2
      ⟨a3 _ h2 r (c.mem_P hr) (le_sqR.1 hrp).2.2, b3 _ h4 r (c.mem_P hr) (le_sqR.1 hrq).2.2⟩
    obtain ⟨ζ, hζ, h5⟩ := exists_vkI (P := P) (T := T) (A := vkI P T (ξ : V) ∩ vkI P T (η : V)) (mem_vkS.2
      ⟨fun x hx => a1 x (mem_inter.1 hx).1, nonempty_iff.2 ⟨r, hr'⟩, a2.inter b2, fun x hx y hy hxy =>
        mem_inter.2 ⟨a3 x (mem_inter.1 hx).1 y hy hxy, b3 x (mem_inter.1 hx).2 y hy hxy⟩⟩)
    refine ⟨⟨ζ, .ord ((isOrd_vkN P T).mem hζ)⟩, ⟨hζ, r, hr, h5 ▸ hr'⟩, (HM.emb P).le_iff.1 (le_vkR.2 ⟨hζ, h1, ?_⟩),
      (HM.emb P).le_iff.1 (le_vkR.2 ⟨hζ, h3, ?_⟩)⟩
    · exact fun x hx => (mem_inter.1 (h5 ▸ hx)).1
    · exact fun x hx => (mem_inter.1 (h5 ▸ hx)).2
  meets := fun D h => by
    have hDP : IsOD P (D : V) := D.property.isOD
    obtain ⟨p, hp, ξ, hξ, hξN, h1⟩ := c.meets' (D := fun p => ∃ ξ, ξ ∈ (D : V) ∧ ξ ∈ vkN P T ∧ p ∈ vkI P T ξ)
      (by prove_def) fun p hp => by
        by_contra hcon
        push Not at hcon
        have hm : ∀ q, q ∈ sep (FinSeq T) (fun q => ∀ r, r ∈ FinSeq T → q ⊆ r → ∀ ξ, ξ ∈ (D : V) → ξ ∈ vkN P T →
            r ∉ vkI P T ξ) ↔ q ∈ FinSeq T ∧ ∀ r, r ∈ FinSeq T → q ⊆ r → ∀ ξ, ξ ∈ (D : V) → ξ ∈ vkN P T →
              r ∉ vkI P T ξ := fun q => mem_sep
        obtain ⟨ζ, hζ, h2⟩ := exists_vkI (P := P) (T := T) (A := sep (FinSeq T) fun q => ∀ r, r ∈ FinSeq T → q ⊆ r →
            ∀ ξ, ξ ∈ (D : V) → ξ ∈ vkN P T → r ∉ vkI P T ξ) (mem_vkS.2 ⟨fun q hq => ((hm q).1 hq).1,
          nonempty_iff.2 ⟨p, (hm p).2 ⟨hp, fun r hr hpr ξ h3 h4 h5 =>
            hcon r (le_sqR.2 ⟨hr, hp, hpr⟩) ξ h3 h4 h5⟩⟩,
          IsOD.op₃ (F := fun _ P T D => sep (FinSeq T) fun q => ∀ r, r ∈ FinSeq T → q ⊆ r →
            ∀ ξ, ξ ∈ D → ξ ∈ vkN P T → r ∉ vkI P T ξ) (by prove_up) (.self P) hT hDP,
          fun q hq r hr hqr => (hm r).2 ⟨hr, fun s hs hrs =>
            ((hm q).1 hq).2 s hs fun z hz => hrs z (hqr z hz)⟩⟩)
        obtain ⟨η, hη, h3⟩ := h ⟨ζ, .ord ((isOrd_vkN P T).mem hζ)⟩ (SetModel.coe_mem_coe.1 hζ)
        obtain ⟨h4, -, h5⟩ := le_vkR.1 ((HM.emb P).le_iff.2 h3)
        obtain ⟨q, hq⟩ := nonempty_iff.1 (vkI_spec h4).2.1
        obtain ⟨h6, h7⟩ := (hm q).1 (h2 ▸ h5 q hq)
        exact h7 q h6 (Subset.refl _) _ (SetModel.coe_mem_coe.2 hη) h4 hq
    exact ⟨⟨ξ, D.property.mem hξ⟩, SetModel.coe_mem_coe.1 hξ, hξN, p, hp, h1⟩

theorem mem_vkGen {hT : IsOD P T} {c : Generic (seqCol T)} {ξ : HM P} :
    ξ ∈ vkGen hT c ↔ (ξ : V) ∈ vkN P T ∧ ∃ p, p ∈ c ∧ p ∈ vkI P T (ξ : V) := Iff.rfl

end Open

/-! ### Codes from enumerations -/

/-- Let `e` be an enumeration, in the order type `ω`, of a transitive set. A real `z` that gives the relation
`e(i) ∈ e(j)` codes the set `e(0)`. -/
theorem nodeCode_of_enum {V : Type u} [L.Structure V] [IsZF V] {e z : V} (hz : z ∈ Rl V)
    (h : ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (NodeRel z i j ↔ app e i ∈ app e j))
    (he : ∀ i, i ∈ (omega : V) → ∀ w, w ∈ app e i → ∃ j, j ∈ (omega : V) ∧ w = app e j) : NodeCode z (app e ∅) := by
  refine ⟨hz, ?_, e, fun i hi w => ⟨fun hw => ?_, ?_⟩, rfl⟩
  · rintro ⟨d, hd, h1⟩
    have hdm : ∀ {m}, m ∈ (omega : V) → app d m ∈ (omega : V) := fun hm => (mem_Rl.1 hd).app_mem hm
    obtain ⟨w, hw, -, hmin⟩ := exists_minimal (x := repl omega fun m => app e (app d m)) (P := fun _ => True)
      ⟨_, (mem_repl).2 ⟨∅, empty_mem_omega, rfl⟩, trivial⟩
    obtain ⟨m, hm, rfl⟩ := (mem_repl).1 hw
    exact hmin _ ((h _ (hdm (succ_mem_omega hm)) _ (hdm hm)).1 (h1 m hm))
      ((mem_repl).2 ⟨_, succ_mem_omega hm, rfl⟩) trivial
  · obtain ⟨j, hj, rfl⟩ := he i hi w hw
    exact ⟨j, hj, (h j hj i hi).2 hw, rfl⟩
  · rintro ⟨j, hj, h1, rfl⟩
    exact (h j hj i hi).1 h1

/-! ### Sets of names -/

/-- The extension of a submodel is contained in the extension of the model, and the values of the names are the same. -/
theorem exists_pullEmb_val {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (e : EndEmb A B)
    {ℚ : ForcingNotion A} (K : Generic (e.mapF ℚ)) :
    ∃ E : EndEmb (K.pull e).Ext K.Ext, (∀ x, E ((K.pull e).chkEmb x) = K.chkEmb (e x)) ∧
      ∀ a, E ((K.pull e).val a) = K.val (e a) := by
  obtain ⟨E, hE⟩ := K.exists_pullEmb e
  have h3 : E ((K.pull e).gen) = K.gen := E.eq_of fun u => by
    rw [K.mem_gen]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨q, -, rfl⟩ := e.mem_map.1 (K.mem_P hq)
      exact ⟨_, (K.pull e).chk_mem_gen.2 hq, (hE q).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, hq, rfl⟩ := (K.pull e).mem_gen.1 hw
      exact ⟨e q, hq, hE q⟩
  exact ⟨E, hE, fun a => by rw [← (K.pull e).ev_gen, E.map_ev, h3, hE, K.ev_gen]⟩

/-- **Sets of the ground model with a name in a smaller model.** Let `ℚ` be a forcing notion of the class `L(X)` of the
countable model `N`, and let `k` be a filter on `ℚ` that is generic over `N`. If a set `Z` of `N` with elements in `L(X)`
belongs to the extension of `L(X)` by `k`, then `Z` is in `L(X)`. -/
theorem inL_of_name {N : Type u} [L.Structure N] [IsZF N] [Countable N] {X Z : N}
    {ℚ : ForcingNotion (classSub (InL X))} (k : Generic ((InL.emb X).mapF ℚ)) (hZ : ∀ w, w ∈ Z → InL X w)
    {σ : classSub (InL X)} (h : k.val (σ : N) = k.chkEmb Z) : InL X Z := by
  let j := InL.emb X
  obtain ⟨p', hp', hF⟩ := k.val_eq.1 (show k.val (j σ) = k.val (chk Z) from h)
  obtain ⟨p, hp, rfl⟩ := j.mem_map.1 (k.mem_P hp')
  obtain ⟨β, hβ, h1⟩ := InL.exists_bound (X := X) Z
  -- the values of the name in the extensions of the two models
  have hE : ∀ (K : Generic ((InL.emb X).mapF ℚ)) (w : classSub (InL X)), j p ∈ K →
      ((K.pull j).chkEmb w ∈ (K.pull j).val σ ↔ (w : N) ∈ Z) := fun K w hK => by
    obtain ⟨E, hE, hE'⟩ := exists_pullEmb_val j K
    have h2 : E ((K.pull j).val σ) = K.chkEmb Z := (hE' σ).trans (K.val_eq.2 ⟨_, hK, hF⟩)
    rw [← E.mem_iff, h2, hE, K.chkEmb.mem_iff]; rfl
  let Z₀ : classSub (InL X) := sep ⟨Lv X β, inL_Lv hβ⟩ fun w => FMem ℚ.P ℚ.R p (chk w) σ
  have h2 : ∀ w, w ∈ Z₀ ↔ (w : N) ∈ Lv X β ∧ FMem ℚ.P ℚ.R p (chk w) σ := fun w =>
    (mem_sep).trans (and_congr_left' SetModel.coe_mem_coe.symm)
  have h3 : ∀ w, w ∈ Z₀ ↔ (w : N) ∈ Z := fun w => by
    rw [h2]
    constructor
    · rintro ⟨-, h3⟩
      exact (hE k w hp').1 ((k.pull j).val_mem_val.2 ⟨p, hp', h3⟩)
    · intro hw
      refine ⟨h1 _ hw w.property, FMem.of_dense ℚ.isPoset hp fun q hq => ?_⟩
      obtain ⟨K, hK⟩ := exists_generic ((InL.emb X).mapF ℚ) (p := j q) (j.mem_iff.2 hq.1)
      obtain ⟨r, hr, h4⟩ := (K.pull j).val_mem_val.1 ((hE K w (K.up hK (j.le_iff.2 hq))).2 hw)
      obtain ⟨s, -, hsq, hsr⟩ := (K.pull j).dir (show q ∈ K.pull j from hK) hr
      exact ⟨s, hsq, h4.mono ℚ.isPoset hsr⟩
  have h4 : (Z₀ : N) = Z := SetModel.ext fun w => ⟨fun hw => (h3 ⟨w, Z₀.property.mem hw⟩).1 (SetModel.coe_mem_coe.1 hw),
    fun hw => SetModel.coe_mem_coe.2 ((h3 ⟨w, hZ w hw⟩).2 hw)⟩
  exact h4 ▸ Z₀.property

/-! ### The class `HM P` -/

section Class

variable {W : Type u} [L.Structure W] [IsZF W] {P : W}

/-- Every finite sequence has an extension that is defined at a given number. -/
theorem exists_FinSeq_mem_dom {T z q m : W} (hz : z ∈ T) (hm : m ∈ (omega : W)) (hq : q ∈ FinSeq T) :
    ∃ r, r ∈ FinSeq T ∧ q ⊆ r ∧ m ∈ dom r := by
  refine omega_induction (P := fun m => ∀ q, q ∈ FinSeq T → ∃ r, r ∈ FinSeq T ∧ q ⊆ r ∧ m ∈ dom r)
    (by prove_def) (fun q hq => ?_) (fun m hm ih q hq => ?_) hm q hq
  · obtain ⟨h1, h2⟩ := mem_FinSeq_dom hq
    refine ⟨snoc q z, snoc_mem_FinSeq hq hz, fun w hw => mem_union.2 (.inl hw), ?_⟩
    rw [(isFunc_snoc h2 hz).dom_eq]; exact empty_mem_succ h1
  · obtain ⟨r, h1, h2, h3⟩ := ih q hq
    obtain ⟨h4, h5⟩ := mem_FinSeq_dom h1
    refine ⟨snoc r z, snoc_mem_FinSeq h1 hz, fun w hw => mem_union.2 (.inl (h2 w hw)), ?_⟩
    rw [(isFunc_snoc h5 hz).dom_eq, (isOrd_of_mem_omega (succ_mem_omega hm)).mem_succ_iff (isOrd_of_mem_omega h4)]
    exact succ_subset_of_mem h4 h3

/-- The set of the finite sequences with `p(i) ∈ p(j)` is a definable open set, if it is not empty. -/
theorem vkB_mem_vkS {T i j p : W} (hT : IsOD P T) (hi : i ∈ (omega : W)) (hj : j ∈ (omega : W)) (hp : p ∈ vkB T i j) :
    vkB T i j ∈ vkS P T := by
  refine mem_vkS.2 ⟨fun q hq => (mem_vkB.1 hq).1, nonempty_iff.2 ⟨p, hp⟩,
    IsOD.op₃ (F := fun _ T i j => vkB T i j) (by prove_up) hT (.ord (isOrd_of_mem_omega hi)) (.ord (isOrd_of_mem_omega hj)),
    fun q hq r hr hqr => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_vkB.1 hq
  have h5 : ∀ {m}, m ∈ dom q → m ∈ dom r ∧ app r m = app q m := fun hm => by
    have h6 := hqr _ ((mem_FinSeq_dom h1).2.opair_app_mem hm)
    have h7 := (opair_mem_prod.1 ((mem_FinSeq_dom hr).2.1 _ h6)).1
    exact ⟨h7, (((mem_FinSeq_dom hr).2.opair_mem_iff h7).1 h6).symm⟩
  exact mem_vkB.2 ⟨hr, (h5 h2).1, (h5 h3).1, by rw [(h5 h2).2, (h5 h3).2]; exact h4⟩

/-- **The hereditarily ordinal definable sets of `L(P)` are a class `L(X)`.** Let `W` be a countable model of ZF with
`W = L(P)`. Then `HM P` satisfies `V = L(X)` for some `X`. -/
theorem exists_forall_inL_HM [Countable W] (hL : ∀ x : W, InL P x) : ∃ X : HM P, ∀ x : HM P, InL X x := by
  let T : W := tc (upair P P)
  have hT : IsOD P T := IsOD.op₁ (F := fun _ P => tc (upair P P)) (by prove_up) (.self P)
  have hPT : P ∈ T := subset_tc _ _ (by simp)
  let ν : HM P := ⟨vkN P T, .ord (isOrd_vkN P T)⟩
  let ro : HM P := ⟨vkR P T, hD_vkR hT⟩
  let E : HM P := ⟨vkE P T, hD_vkE hT⟩
  let X : HM P := opair (opair ν ro) E
  let j := InL.emb X
  let ℚ : ForcingNotion (classSub (InL X)) := ⟨⟨ν, InL.trans (inL_left _ _) (inL_left _ _)⟩,
    ⟨ro, InL.trans (inL_left _ _) (inL_right _ _)⟩, j.isPoset_iff.1 (vkF hT).isPoset⟩
  let E₀ : classSub (InL X) := ⟨E, inL_right _ _⟩
  -- a generic enumeration of `T` with the value `P` at `0`
  have h0 : snoc ∅ P ∈ FinSeq T := snoc_mem_FinSeq (empty_mem_FinSeq T) hPT
  obtain ⟨c, hc⟩ := exists_generic (seqCol T) h0
  obtain ⟨κ, hκ, hκs, hκp⟩ := c.exists_onto ⟨P, hPT⟩
  have hκ0 : app κ ∅ = c.chkEmb P := by
    have h1 : opair ∅ P ∈ snoc ∅ P := by
      have h2 := (opair_mem_snoc (s := (∅ : W)) (x := P) (mem_FinSeq_dom (empty_mem_FinSeq T)).2 (i := ∅) (y := P)).2
      rw [dom_empty] at h2
      exact h2 (.inr ⟨rfl, rfl⟩)
    have h3 := (mem_FinSeq_dom h0).2
    have h4 := (opair_mem_prod.1 (h3.1 _ h1)).1
    have h5 := hκp _ hc _ h4
    rwa [c.chkEmb.map_empty, ← (h3.opair_mem_iff h4).1 h1] at h5
  let k : Generic (j.mapF ℚ) := vkGen hT c
  -- the relation between the values, from the generic filter over `HM P`
  have hdig : ∀ i j' : W, i ∈ (omega : W) → j' ∈ (omega : W) →
      ((∃ ξ, ξ ∈ k ∧ opair (opair i j') (ξ : W) ∈ vkE P T) ↔ app κ (c.chkEmb i) ∈ app κ (c.chkEmb j')) := by
    intro i j' hi hj
    constructor
    · rintro ⟨ξ, ⟨-, p, hp, h1⟩, h2⟩
      obtain ⟨-, h3, h4, h5⟩ := mem_vkB.1 ((mem_vkE.1 h2).2.2 ▸ h1)
      rw [hκp p hp _ h3, hκp p hp _ h4, c.chkEmb.mem_iff]; exact h5
    · intro h1
      obtain ⟨p, hp, h2, h3⟩ := c.meets' (D := fun p => i ∈ dom p ∧ j' ∈ dom p) (by prove_def) fun q hq => by
        obtain ⟨r, hr, h2, h3⟩ := exists_FinSeq_mem_dom hPT hi hq
        obtain ⟨s, hs, h4, h5⟩ := exists_FinSeq_mem_dom hPT hj hr
        exact ⟨s, le_sqR.2 ⟨hs, hq, fun z hz => h4 z (h2 z hz)⟩, dom_subset h4 _ h3, h5⟩
      rw [hκp p hp _ h2, hκp p hp _ h3, c.chkEmb.mem_iff] at h1
      have h4 : p ∈ vkB T i j' := mem_vkB.2 ⟨c.mem_P hp, h2, h3, h1⟩
      obtain ⟨ξ, hξ, h5⟩ := exists_vkI (vkB_mem_vkS hT hi hj h4)
      exact ⟨⟨ξ, .ord ((isOrd_vkN P T).mem hξ)⟩, ⟨hξ, p, hp, h5 ▸ h4⟩, mem_vkE.2 ⟨⟨hi, hj⟩, hξ, h5⟩⟩
  -- the extension of `HM P` in the extension of `W`
  let F : W := lam (vkN P T) (vkI P T)
  have hx : IsImg (c.chkEmb.comp (HM.emb P)) k (sep (c.chkEmb (vkN P T)) fun u => ∃ p, p ∈ c.gen ∧
      p ∈ app (c.chkEmb F) u) := fun u => by
    rw [mem_sep]
    constructor
    · rintro ⟨hu, p, hp, h1⟩
      obtain ⟨ξ, hξ, rfl⟩ := c.chkEmb.mem_map.1 hu
      obtain ⟨p, hp', rfl⟩ := c.mem_gen.1 hp
      rw [← c.chkEmb.map_app, app_lam hξ] at h1
      exact ⟨⟨ξ, .ord ((isOrd_vkN P T).mem hξ)⟩, ⟨hξ, p, hp', c.chkEmb.mem_iff.1 h1⟩, rfl⟩
    · rintro ⟨ξ, ⟨hξ, p, hp, h1⟩, rfl⟩
      refine ⟨c.chkEmb.mem_iff.2 hξ, c.chkEmb p, c.chk_mem_gen.2 hp, ?_⟩
      change c.chkEmb p ∈ app (c.chkEmb F) (c.chkEmb (ξ : W))
      rw [← c.chkEmb.map_app, app_lam hξ]
      exact c.chkEmb.mem_iff.2 h1
  -- the extension of `L(X)` in it
  obtain ⟨E₁, hE₁, hE₁'⟩ := exists_pullEmb_val j k
  let e := hx.emb.comp E₁
  have he : ∀ a : classSub (InL X), e ((k.pull j).chkEmb a) = c.chkEmb ((a : HM P) : W) := fun a =>
    (congrArg hx.emb (hE₁ a)).trans (hx.emb_chk _)
  have heO : ∀ α : c.Ext, IsOrd α → ∃ β, e β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := c.exists_eq_chk_of_isOrd hα
    have hβ := c.chkEmb.isOrd_iff.1 hα
    exact ⟨_, he ⟨⟨β, .ord hβ⟩, InL.ord X ((HM.emb P).isOrd_iff.1 hβ)⟩⟩
  -- a real of it that codes `P`
  obtain ⟨z, hz, hz'⟩ := exists_nodeRel (V := (k.pull j).Ext) fun u v => ∃ ξ, ξ ∈ (k.pull j).gen ∧
    opair (opair u v) ξ ∈ (k.pull j).chkEmb E₀
  have hcode : NodeCode (e z) (c.chkEmb P) := by
    rw [← hκ0]
    refine nodeCode_of_enum (e.mem_Rl_iff.2 hz) (fun u hu v hv => ?_) fun i hi w hw => ?_
    · obtain ⟨u, hu', rfl⟩ := e.exists_omega hu
      obtain ⟨v, hv', rfl⟩ := e.exists_omega hv
      obtain ⟨u, hu₁, rfl⟩ := (k.pull j).chkEmb.exists_omega hu'
      obtain ⟨v, hv₁, rfl⟩ := (k.pull j).chkEmb.exists_omega hv'
      rw [nodeRel_iff_map, hz' _ _ (e.mem_omega_iff.1 hu) (e.mem_omega_iff.1 hv), he, he,
        ← hdig (u : HM P) (v : HM P) ((HM.emb P).mem_omega_iff.2 (j.mem_omega_iff.2 hu₁))
          ((HM.emb P).mem_omega_iff.2 (j.mem_omega_iff.2 hv₁))]
      have h1 : ∀ q : classSub (InL X), opair (opair u v) q ∈ E₀ ↔
          opair (opair ((u : HM P) : W) ((v : HM P) : W)) ((q : HM P) : W) ∈ vkE P T := fun q => by
        rw [← j.mem_iff, ← (HM.emb P).mem_iff, j.map_opair, j.map_opair, (HM.emb P).map_opair, (HM.emb P).map_opair]
        rfl
      constructor
      · rintro ⟨w, hw, h2⟩
        obtain ⟨q, hq, rfl⟩ := (k.pull j).mem_gen.1 hw
        change opair _ ((k.pull j).chkEmb q) ∈ _ at h2
        rw [← (k.pull j).chkEmb.map_opair, ← (k.pull j).chkEmb.map_opair, (k.pull j).chkEmb.mem_iff, h1] at h2
        exact ⟨_, hq, h2⟩
      · rintro ⟨ξ, hξ, h2⟩
        obtain ⟨q, -, rfl⟩ := j.mem_map.1 (show ξ ∈ j ℚ.P from k.mem_P hξ)
        refine ⟨(k.pull j).chkEmb q, (k.pull j).chk_mem_gen.2 hξ, ?_⟩
        rw [← (k.pull j).chkEmb.map_opair, ← (k.pull j).chkEmb.map_opair, (k.pull j).chkEmb.mem_iff, h1]
        exact h2
    · obtain ⟨m, hm, h1⟩ := hκs w (c.chkEmb.isTrans_iff.2 (isTrans_tc _) _ (hκ.app_mem hi) w hw)
      exact ⟨m, hm, h1.symm⟩
  obtain ⟨P', -, hP'⟩ := e.exists_of_nodeCode hcode
  -- every set of `W` has a name in `L(X)`
  refine ⟨X, fun Z => mem_induction (P := fun Z => InL X Z) (by prove_def) (fun Z ih => ?_) Z⟩
  obtain ⟨y, hy⟩ := InL.exists_of_emb e heO ⟨P', hP'⟩ ((c.chkEmb.inL_iff fun α hα => c.exists_eq_chk_of_isOrd hα).2
    (hL (Z : W)))
  obtain ⟨σ, rfl⟩ := (k.pull j).val_surjective y
  refine inL_of_name k ih (σ := σ) (hx.emb.inj ?_)
  rw [hx.emb_chk, ← show E₁ ((k.pull j).val σ) = k.val (σ : HM P) from hE₁' σ]
  exact hy

end Class

/-! ### The model of the Prikry forcing -/

section Prikry

/-- The condition `x = (p, Φ)` belongs to the filter that the sequence `s` gives: `p` is an initial segment of `s`, and
the later terms of `s` are in the sets that `Φ` gives. -/
def SegT {A : Type u} [L.Structure A] [IsZF A] (s x : A) : Prop := ∃ k, k ∈ (omega : A) ∧ pfst x = rst s k ∧
  ∀ i, i ∈ (omega : A) → k ⊆ i → app s i ∈ app (psnd x) (rst s i)

@[defn] protected theorem DP.segT {A : Type u} [L.Structure A] [IsZF A] {n : ℕ} {f g : (Fin n → A) → A} (hf : DT f)
    (hg : DT g) : DP fun c => SegT (f c) (g c) := by unfold DerivedModel.SegT; prove_def

theorem segT_iff_map {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (e : EndEmb A B) {s x : A} :
    SegT (e s) (e x) ↔ SegT s x := by
  have h1 : ∀ {k : A}, (∀ i, i ∈ (omega : B) → e k ⊆ i → app (e s) i ∈ app (psnd (e x)) (rst (e s) i)) ↔
      ∀ i, i ∈ (omega : A) → k ⊆ i → app s i ∈ app (psnd x) (rst s i) := fun {k} => by
    constructor
    · intro h i hi hki
      have h2 := h (e i) (e.mem_omega_iff.2 hi) (e.subset_iff.2 hki)
      rwa [← e.map_app, ← e.map_psnd, ← e.map_rst, ← e.map_app, e.mem_iff] at h2
    · intro h i hi hki
      obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
      rw [← e.map_app, ← e.map_psnd, ← e.map_rst, ← e.map_app, e.mem_iff]
      exact h i hi' (e.subset_iff.1 hki)
  constructor
  · rintro ⟨k, hk, h2, h3⟩
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    rw [← e.map_pfst, ← e.map_rst, e.eq_iff] at h2
    exact ⟨k, hk', h2, h1.1 h3⟩
  · rintro ⟨k, hk, h2, h3⟩
    exact ⟨e k, e.mem_omega_iff.2 hk, by rw [← e.map_pfst, h2, e.map_rst], h1.2 h3⟩

variable {V : Type u} [L.Structure V] [IsZF V] {D U : V} {hU : IsNodeUlt D U}

/-- **The generic filter is given by the generic sequence.** -/
theorem mem_iff_segT (G : Generic (npk hU)) {x : V} (hx : x ∈ npkP D U) :
    x ∈ G ↔ SegT (prkSeq G.gen) (G.chkEmb x) := by
  obtain ⟨p, Φ, hp, hΦ, rfl⟩ := exists_of_mem_npkP hx
  obtain ⟨hdp, hpf⟩ := mem_FinSeq_dom hp
  constructor
  · intro h
    refine ⟨G.chkEmb (dom p), G.chkEmb.mem_omega_iff.2 hdp, ?_, fun i hi hki => ?_⟩
    · rw [NPrikry.rst_seq h (Subset.refl _), rst_dom_of_subset hp hp (Subset.refl _), ← G.chkEmb.map_pfst, pfst_opair]
    · obtain ⟨i, hi', rfl⟩ := G.chkEmb.exists_omega hi
      rw [← G.chkEmb.map_psnd, psnd_opair]
      exact NPrikry.app_seq_mem h hi' fun h1 => mem_irrefl i (G.chkEmb.subset_iff.1 hki i h1)
  · rintro ⟨k, hk, h1, h2⟩
    obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    obtain ⟨p₀, Ψ, hG, h3⟩ := NPrikry.exists_mem_le G hΦ
    obtain ⟨q, Ψ', hq, h4, hkq, h5⟩ := NPrikry.exists_segment hG hk'
    obtain ⟨⟨hqF, hΨ'⟩, -, -, -, h6⟩ := le_npk.1 h4
    rw [← G.chkEmb.map_pfst, pfst_opair, h5, G.chkEmb.eq_iff] at h1
    have hdk : dom p = k := h1 ▸ (rst_mem_FinSeq_of_subset hqF hk' hkq).2
    refine G.up hq (le_npk.2 ⟨⟨hqF, hΨ'⟩, ⟨hp, hΦ⟩, h1 ▸ rst_subset_self q k, fun i hi hip => ?_,
      fun s hs d hd => h3 s hs d (h6 s hs d hd)⟩)
    obtain ⟨hdq, hqf⟩ := mem_FinSeq_dom hqF
    have hiω : i ∈ (omega : V) := isOrd_omega.trans hi hdq
    have hki : k ⊆ i := by
      rcases (isOrd_of_mem_omega hk').mem_or_subset (isOrd_of_mem_omega hiω) with h7 | h7
      · exact (isOrd_of_mem_omega hiω).1 _ h7
      · rcases (isOrd_of_mem_omega hiω).subset_iff (isOrd_of_mem_omega hk') |>.1 h7 with h8 | h8
        · exact (hip (hdk ▸ h8)).elim
        · exact h8 ▸ Subset.refl _
    have h7 := h2 (G.chkEmb i) (G.chkEmb.mem_omega_iff.2 hiω) (G.chkEmb.subset_iff.2 hki)
    rwa [NPrikry.app_seq hq hi, NPrikry.rst_seq hq ((isOrd_of_mem_omega hdq).1 i hi), ← G.chkEmb.map_psnd, psnd_opair,
      ← G.chkEmb.map_app, G.chkEmb.mem_iff] at h7

/-- The extension of `V = L(P(ℝ))` by the Prikry forcing is the class `L(P)` of the parameter `P = parP G E`. -/
theorem forall_inL_parP (hL : ∀ x : V, InL (power (Rl V)) x) (G : Generic (npk hU)) (E : V) (x : G.Ext) :
    InL (parP G E) x := by
  let i := InL.emb (parP G E)
  have h1 : ∀ a : V, InL (parP G E) (G.chkEmb a) := fun a =>
    InL.trans (InL.trans (inL_right _ _) (inL_right _ _))
      ((G.chkEmb.inL_iff fun _ hα => G.exists_eq_chk_of_isOrd hα).2 (hL a))
  let s : classSub (InL (parP G E)) := ⟨prkSeq G.gen, inL_left _ _⟩
  let g : classSub (InL (parP G E)) := sep ⟨G.chkEmb (npkP D U), h1 _⟩ fun u => SegT s u
  have h2 : i g = G.gen := i.eq_of fun u => by
    rw [G.mem_gen]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨G.chkEmb p, h1 p⟩, (mem_sep).2 ⟨SetModel.coe_mem_coe.1 (G.chkEmb.mem_iff.2 (G.mem_P hp)), ?_⟩, rfl⟩
      exact (segT_iff_map i).1 ((mem_iff_segT G (G.mem_P hp)).1 hp)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h3, h4⟩ := (mem_sep).1 hw
      obtain ⟨p, hp, h5⟩ : ∃ p, p ∈ npkP D U ∧ G.chkEmb p = i w :=
        G.chkEmb.mem_map.1 (SetModel.coe_mem_coe.2 h3 : (w : G.Ext) ∈ G.chkEmb (npkP D U)) |>.imp fun _ h => ⟨h.1, h.2.symm⟩
      exact ⟨p, (mem_iff_segT G hp).2 (h5 ▸ (segT_iff_map i).2 h4), h5.symm⟩
  obtain ⟨a, rfl⟩ := G.val_surjective x
  have h3 : i (ev g ⟨G.chkEmb a, h1 a⟩) = G.val a := by
    rw [i.map_ev, h2]; exact G.ev_gen a
  rw [← h3]
  exact (ev g ⟨G.chkEmb a, h1 a⟩).property

/-- **The model of the Prikry forcing is a class `L(X)`** for an element `X` of the model. -/
theorem exists_forall_inL_parP [Countable V] (hL : ∀ x : V, InL (power (Rl V)) x) (G : Generic (npk hU)) (E : V) :
    ∃ X : HM (parP G E), ∀ x : HM (parP G E), InL X x := exists_forall_inL_HM (forall_inL_parP hL G E)

end Prikry

end DerivedModel
