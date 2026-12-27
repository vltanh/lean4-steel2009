module

public import DerivedModel.Section9.Theorem9_1Rank

/-!
# Ordinal definable conditions

Let `P` be a set. The conditions of the game that Theorem 9.1 uses are the nonempty sets of
positions of one length that are ordinal definable from `P`.

* `Cdn P`: the set of these conditions, with the enumeration `enI P (Cdn P)` by the ordinals below
  `enN P (Cdn P)`.
* `Qs P X`: the conditions with an index in `X`.
* `AD.enN_cdn_mem`: if every set of reals is Suslin, then the number of the conditions is less than
  `Θ`. A set of reals that is not ordinal definable from `P` and a real bounds the Wadge ranks of
  the sets that are ordinal definable from `P`.
* `Lg.isCds`: for almost all countable sets `X` of ordinals the set `Qs P X` has the closure
  properties that the ranks need.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 13.3, where a partial order
  from `HOD` has the role of the conditions, and Theorems 6.28 and 6.30 for the bound on their
  number.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set of the conditions that are ordinal definable from `P`. -/
noncomputable def Cdn (P : V) : V := sep (power (FinSeq (Rl V))) fun C =>
  (∃ p, p ∈ C) ∧ (∃ k, k ∈ (omega : V) ∧ C ⊆ pw (Rl V) k) ∧ IsOD P C

@[defn] protected theorem DT.cdn {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Cdn (f c) := by
  unfold DerivedModel.Cdn; prove_def

@[defnu] protected theorem UT.cdn {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => Cdn (f A c) := by unfold DerivedModel.Cdn; prove_up

/-- The condition with the index `ξ`. -/
noncomputable def cdI (P ξ : V) : V := enI P (Cdn P) ξ

@[defn] protected theorem DT.cdI {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cdI (f c) (g c) := by unfold DerivedModel.cdI; prove_def

@[defnu] protected theorem UT.cdI {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => cdI (f A c) (g A c) := by unfold DerivedModel.cdI; prove_up

/-- The set of the conditions with an index in `X`. -/
noncomputable def Qs (P X : V) : V := repl (X ∩ enN P (Cdn P)) (cdI P)

@[defn] protected theorem DT.qs {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => Qs (f c) (g c) := by unfold DerivedModel.Qs; prove_def

@[defnu] protected theorem UT.qs {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => Qs (f A c) (g A c) := by unfold DerivedModel.Qs; prove_up

section Basic

variable {P C X ξ l : V}

theorem mem_Cdn : C ∈ Cdn P ↔ (∃ p, p ∈ C) ∧ (∃ k, k ∈ (omega : V) ∧ C ⊆ pw (Rl V) k) ∧ IsOD P C := by
  rw [Cdn, mem_sep, mem_power]
  exact and_iff_right_of_imp fun ⟨_, ⟨k, _, h⟩, _⟩ => Subset.trans h pw_subset

theorem isOD_of_mem_Cdn : ∀ z, z ∈ Cdn P → IsOD P z := fun _ hz => (mem_Cdn.1 hz).2.2

theorem mem_Qs : C ∈ Qs P X ↔ ∃ ξ, ξ ∈ X ∧ ξ ∈ enN P (Cdn P) ∧ C = cdI P ξ := by
  rw [Qs, mem_repl]; simp only [mem_inter, and_assoc]

theorem cdI_mem (hξ : ξ ∈ enN P (Cdn P)) : cdI P ξ ∈ Cdn P := enI_mem isOD_of_mem_Cdn hξ

theorem exists_cdI (hC : C ∈ Cdn P) : ∃ ξ, ξ ∈ enN P (Cdn P) ∧ cdI P ξ = C :=
  enI_surj isOD_of_mem_Cdn hC

theorem Qs_subset : Qs P X ⊆ Cdn P := fun C hC => by
  obtain ⟨ξ, -, hξ, rfl⟩ := mem_Qs.1 hC; exact cdI_mem hξ

/-- The set of the conditions is an image of the reals for a countable set `X`. -/
theorem isImR_Qs (hX : X ≼ᶜ omega) (h0 : ∃ C, C ∈ Qs P X) : IsImR (Qs P X) := by
  obtain ⟨C, hC⟩ := h0
  have h1 : X ∩ enN P (Cdn P) ≼ᶜ omega := (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hX
  obtain ⟨ξ, hξ, hξ', -⟩ := mem_Qs.1 hC
  have h2 : IsImR (X ∩ enN P (Cdn P)) := isImR_of_leC h1 isImR_omega ⟨ξ, mem_inter.2 ⟨hξ, hξ'⟩⟩
  exact h2.image (F := cdI P) (fun ξ hξ => mem_repl_of_mem hξ) fun C hC => by
    obtain ⟨ξ, h3, h4, h5⟩ := mem_Qs.1 hC
    exact ⟨ξ, mem_inter.2 ⟨h3, h4⟩, h5.symm⟩

end Basic

@[defn] protected theorem DP.isCds {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsCds (f c) := by
  have h1 : DP fun c => (∀ C, C ∈ f c → ∃ p, p ∈ C) ∧
      (∀ C, C ∈ f c → ∃ k, k ∈ (omega : V) ∧ C ⊆ pw (Rl V) k) ∧ pw (Rl V) ∅ ∈ f c ∧
      (∀ p, p ∈ FinSeq (Rl V) → sep (pw (Rl V) (dom p)) (fun q => dgs q = dgs p) ∈ f c) ∧
      (∀ C C', C ∈ f c → C' ∈ f c → (∃ p, p ∈ C ∧ p ∈ C') → C ∩ C' ∈ f c) ∧
      (∀ D k, D ∈ f c → k ∈ (omega : V) → D ⊆ pw (Rl V) (succ k) →
        repl D (fun u => rst u k) ∈ f c) ∧
      (∀ C k, C ∈ f c → k ∈ (omega : V) → C ⊆ pw (Rl V) k →
        sep (pw (Rl V) (succ k)) (fun u => rst u k ∈ C) ∈ f c) := by prove_def
  exact h1.congr fun c => ⟨fun h => ⟨h.ne, h.sub, h.one, h.dig, h.inter, h.proj, h.lift⟩,
    fun ⟨a, b, d, e, f, g, h⟩ => ⟨a, b, d, e, f, g, h⟩⟩

/-! ### Closure -/

section Closure

variable {P l : V}

/-- A condition belongs to almost all sets `Qs P X`. -/
theorem Lg.cnd_mem_Qs (h : LgHyp l) (hl : enN P (Cdn P) ⊆ l) {C : V} (hC : C ∈ Cdn P) :
    Lg l fun X => C ∈ Qs P X := by
  obtain ⟨ξ, hξ, rfl⟩ := exists_cdI hC
  exact (Lg.mem h (hl ξ hξ)).mono fun X _ hX => mem_Qs.2 ⟨ξ, hX, hξ, rfl⟩

open Classical in
/-- **Closure under operations.** Almost all sets `Qs P X` are closed under an operation of two
variables, where its values are conditions. -/
theorem Lg.cnd_closed (h : LgHyp l) (hl : enN P (Cdn P) ⊆ l) (O : V → V → V)
    (hO : DT fun c : Fin 2 → V => O (c 0) (c 1) := by prove_def) :
    Lg l fun X => ∀ C C', C ∈ Qs P X → C' ∈ Qs P X → O C C' ∈ Cdn P → O C C' ∈ Qs P X := by
  have hO' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => O (f c) (g c) :=
    fun hf hg => hO.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨a, ha⟩ := h.ne
  -- the index of the value
  let G : V → V := fun s => if O (cdI P (app s ∅)) (cdI P (app s (succ ∅))) ∈ Cdn P then
    lst fun ξ => ξ ∈ enN P (Cdn P) ∧ cdI P ξ = O (cdI P (app s ∅)) (cdI P (app s (succ ∅))) else a
  have hG : ∀ s, O (cdI P (app s ∅)) (cdI P (app s (succ ∅))) ∈ Cdn P → G s ∈ enN P (Cdn P) ∧
      cdI P (G s) = O (cdI P (app s ∅)) (cdI P (app s (succ ∅))) := fun s hs => by
    obtain ⟨ξ, hξ, h1⟩ := exists_cdI hs
    simp only [G, ite_eq_left hs]
    exact (lst_spec (P := fun ξ => ξ ∈ enN P (Cdn P) ∧
      cdI P ξ = O (cdI P (app s ∅)) (cdI P (app s (succ ∅)))) ((isOrd_enN _ _).mem hξ) ⟨hξ, h1⟩).2.1
  refine (Lg.closed h (G := G) (fun s _ => ?_) (by prove_def)).mono fun X _ hX C C' hC hC' hOC => ?_
  · by_cases hs : O (cdI P (app s ∅)) (cdI P (app s (succ ∅))) ∈ Cdn P
    · exact hl _ (hG s hs).1
    · simp only [G, ite_eq_right hs]; exact ha
  · obtain ⟨ξ, hξ, hξ', rfl⟩ := mem_Qs.1 hC
    obtain ⟨η, hη, hη', rfl⟩ := mem_Qs.1 hC'
    have h1 : snoc ∅ ξ ∈ FinSeq X := snoc_mem_FinSeq (empty_mem_FinSeq _) hξ
    have h2 := snoc_mem_FinSeq h1 hη
    have hd1 : dom (snoc (∅ : V) ξ) = succ ∅ := by rw [dom_snoc (empty_mem_FinSeq X) hξ, dom_empty]
    have hf0 := mem_FinSeq_dom (empty_mem_FinSeq X)
    rw [dom_empty] at hf0
    have hf1 := mem_FinSeq_dom h1
    rw [hd1] at hf1
    have h3 : app (snoc (snoc ∅ ξ) η) ∅ = ξ := by
      rw [app_snoc_of_mem hf1.2 hη (mem_succ.2 (.inr rfl)), app_snoc_last hf0.2 hξ]
    have h4 : app (snoc (snoc ∅ ξ) η) (succ ∅) = η := app_snoc_last hf1.2 hη
    have h5 := hG (snoc (snoc ∅ ξ) η) (by rwa [h3, h4])
    rw [h3, h4] at h5
    exact mem_Qs.2 ⟨_, hX _ h2, h5.1, h5.2.symm⟩

/-- **Closure of the conditions.** -/
theorem Lg.isCds (h : LgHyp l) (hl : enN P (Cdn P) ⊆ l) : Lg l fun X => IsCds (Qs P X) := by
  have hpw : ∀ k, k ∈ (omega : V) → pw (Rl V) k ⊆ FinSeq (Rl V) := fun k _ => pw_subset
  have h1 : pw (Rl V) ∅ ∈ Cdn P := mem_Cdn.2 ⟨⟨∅, mem_pw_zero.2 rfl⟩, ⟨∅, empty_mem_omega, Subset.refl _⟩,
    .of_UT (f := fun _ (_ : Fin 0 → _) => pw (Rl _) ∅) (by prove_up) (c := ![]) fun i => i.elim0⟩
  -- the positions with the digits with the code `n`
  let S : V → V := fun n => sep (pw (Rl V) (dom (dcs n))) fun q => dgs q = dcs n
  have hS : DT fun c : Fin 1 → V => S (c 0) := by prove_def
  have h2 := Lg.all h (P := fun n X => S n ∈ Cdn P → S n ∈ Qs P X) fun n _ => by
    by_cases hn : S n ∈ Cdn P
    · exact (Lg.cnd_mem_Qs h hl hn).mono fun _ _ h _ => h
    · exact Lg.of_forall h fun _ _ h' => (hn h').elim
  have h3 := Lg.cnd_closed (P := P) h hl (fun C C' => C ∩ C')
  have h4 := Lg.all h (P := fun k X => ∀ D D', D ∈ Qs P X → D' ∈ Qs P X →
    repl D (fun u => rst u k) ∈ Cdn P → repl D (fun u => rst u k) ∈ Qs P X) fun k _ =>
      Lg.cnd_closed (P := P) h hl (fun D _ => repl D (fun u => rst u k))
  have h5 := Lg.all h (P := fun k X => ∀ C C', C ∈ Qs P X → C' ∈ Qs P X →
    sep (pw (Rl V) (succ k)) (fun u => rst u k ∈ C) ∈ Cdn P →
      sep (pw (Rl V) (succ k)) (fun u => rst u k ∈ C) ∈ Qs P X) fun k _ =>
      Lg.cnd_closed (P := P) h hl (fun C _ => sep (pw (Rl V) (succ k)) (fun u => rst u k ∈ C))
  refine ((Lg.cnd_mem_Qs h hl h1).and h (h2.and h (h3.and h (h4.and h h5)))).mono
    fun X _ ⟨h1, h2, h3, h4, h5⟩ => ?_
  have hC := fun C (hC : C ∈ Qs P X) => mem_Cdn.1 (Qs_subset C hC)
  refine ⟨fun C h => (hC C h).1, fun C h => (hC C h).2.1, h1, fun p hp => ?_, fun C C' h6 h7 h8 => ?_,
    fun D k h6 hk h7 => ?_, fun C k h6 hk h7 => ?_⟩
  · have hs := dgs_mem_pw (mem_pw_dom hp)
    have hs' := mem_pw.1 hs
    have h6 : S (cs (dgs p)) = sep (pw (Rl V) (dom p)) fun q => dgs q = dgs p := by
      simp only [S, dcs_cs hs'.1, hs'.2]
    refine h6 ▸ h2 _ (cs_mem hs'.1) (h6.symm ▸ mem_Cdn.2 ⟨⟨p, (mem_sep).2 ⟨mem_pw_dom hp, rfl⟩⟩,
      ⟨_, dom_mem_omega hp, fun q hq => ((mem_sep).1 hq).1⟩, ?_⟩)
    exact h6 ▸ .op₁ (F := fun _ n => sep (pw (Rl _) (dom (dcs n))) fun q => dgs q = dcs n) (by prove_up)
      (.ord (isOrd_of_mem_omega (cs_mem hs'.1)))
  · obtain ⟨p, h9, h10⟩ := h8
    obtain ⟨k, hk, h11⟩ := (hC C h6).2.1
    exact h3 C C' h6 h7 (mem_Cdn.2 ⟨⟨p, mem_inter.2 ⟨h9, h10⟩⟩,
      ⟨k, hk, fun q hq => h11 q (mem_inter.1 hq).1⟩, (hC C h6).2.2.inter (hC C' h7).2.2⟩)
  · obtain ⟨u, hu⟩ := (hC D h6).1
    refine h4 k hk D D h6 h6 (mem_Cdn.2 ⟨⟨_, mem_repl_of_mem hu (by prove_def)⟩, ⟨k, hk, fun z hz => ?_⟩,
      .op₂ (F := fun _ D k => repl D fun u => rst u k) (by prove_up) (hC D h6).2.2
        (.ord (isOrd_of_mem_omega hk))⟩)
    obtain ⟨v, hv, rfl⟩ := (mem_repl).1 hz
    exact rst_mem_pw (h7 v hv) hk (subset_succ_self k)
  · obtain ⟨q, hq⟩ := (hC C h6).1
    have hq' := mem_pw.1 (h7 q hq)
    have hz : cstR ∅ ∈ Rl V := cstR_mem empty_mem_omega
    refine h5 k hk C C h6 h6 (mem_Cdn.2 ⟨⟨snoc q (cstR ∅), (mem_sep).2 ⟨mem_pw.2 ⟨snoc_mem_FinSeq hq'.1 hz,
      by rw [dom_snoc hq'.1 hz, hq'.2]⟩, ?_⟩⟩, ⟨_, succ_mem_omega hk, fun z hz => ((mem_sep).1 hz).1⟩,
      .op₂ (F := fun _ C k => sep (pw (Rl _) (succ k)) fun u => rst u k ∈ C) (by prove_up)
        (hC C h6).2.2 (.ord (isOrd_of_mem_omega hk))⟩)
    rwa [((mem_pw_iff hk).1 (h7 q hq)).rst_snoc hz]

end Closure

/-! ### The number of conditions -/

section Number

variable {P θ : V}

/-- The finite sequence of reals with the code `r`. -/
noncomputable def dcR (r : V) : V := lam (tg (evn r)) fun i => row i (odd r)

@[defn] protected theorem DT.dcR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dcR (f c) := by
  unfold DerivedModel.dcR; prove_def

@[defnu] protected theorem UT.dcR {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UT fun A c => dcR (f A c) := by unfold DerivedModel.dcR; prove_up

theorem exists_dcR {p : V} (hp : p ∈ FinSeq (Rl V)) : ∃ r, r ∈ Rl V ∧ dcR r = p := by
  obtain ⟨n, hn, hp⟩ := mem_FinSeq.1 hp
  obtain ⟨r, hr, h1⟩ := exists_row_fin (R := fun i x => x = app p i) hn fun i hi =>
    ⟨_, hp.app_mem hi, rfl⟩
  refine ⟨jn (cstR n) r, jn_mem (cstR_mem hn) hr, ?_⟩
  rw [dcR, evn_jn (cstR_mem hn) hr, odd_jn (cstR_mem hn) hr, tg, app_cstR empty_mem_omega]
  exact (isFn_lam n).ext hp.isFn fun i hi => by rw [app_lam hi, h1 i hi]

/-- If every set of reals is Suslin, then for each `P` some set of reals is not ordinal definable
from `P` and a real. -/
theorem AD.exists_not_isODR (h : AD V) (hS : ∀ A : V, A ⊆ Rl V → IsSuslin A) (P : V) :
    ∃ E, E ⊆ Rl V ∧ ¬ IsODR P E := by
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hE, h1⟩ := h.exists_not_isSuslin hcon
  exact h1 (hS E hE)

/-- **The number of the conditions is less than `Θ`.** -/
theorem AD.enN_cdn_mem (h : AD V) (hS : ∀ A : V, A ⊆ Rl V → IsSuslin A) (hθ : IsTheta θ) (P : V) :
    enN P (Cdn P) ∈ θ := by
  obtain ⟨E, hE, hE'⟩ := AD.exists_not_isODR h hS P
  -- the set of the codes of the elements of a condition
  let c : V → V := fun C => sep (Rl V) fun r => dcR r ∈ C
  have hc : ∀ C r, r ∈ c C ↔ r ∈ Rl V ∧ dcR r ∈ C := fun C r => mem_sep
  have hcd : DT fun a : Fin 1 → V => c (a 0) := by prove_def
  have hW : ∀ C, C ∈ Cdn P → c C ∈ sep (power (Rl V)) fun B => WLe B E := fun C hC => by
    have hsub : c C ⊆ Rl V := fun r hr => ((hc C r).1 hr).1
    refine (mem_sep).2 ⟨mem_power.2 hsub, (h.wLe_total hsub hE).resolve_right fun h1 => hE' ?_⟩
    obtain ⟨e, he, -, h2⟩ := h1.exists_rd
    rw [h2]
    exact .op₂ (F := fun _ A c => rd A c) (by prove_up)
      (.of_isOD (.op₁ (F := fun _ C => sep (Rl _) fun r => dcR r ∈ C) (by prove_up)
        (isOD_of_mem_Cdn C hC))) (.real he)
  have hinj : ∀ C C', C ∈ Cdn P → C' ∈ Cdn P → c C = c C' → C = C' := fun C C' hC hC' he => by
    have h1 : ∀ C, C ∈ Cdn P → C ⊆ FinSeq (Rl V) := fun C hC =>
      let ⟨_, _, h⟩ := (mem_Cdn.1 hC).2.1; Subset.trans h pw_subset
    refine SetModel.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := exists_dcR (h1 C hC p hp)
      exact ((hc C' r).1 (he ▸ (hc C r).2 ⟨hr, hp⟩)).2
    · obtain ⟨r, hr, rfl⟩ := exists_dcR (h1 C' hC' p hp)
      exact ((hc C r).1 (he.symm ▸ (hc C' r).2 ⟨hr, hp⟩)).2
  by_cases h0 : ∃ ξ, ξ ∈ enN P (Cdn P)
  · refine hθ.mem_of_isImR (isOrd_enN _ _) ((isImR_wLe hE).of_cover h0
      (F := fun B => lst fun ξ => ξ ∈ enN P (Cdn P) ∧ c (cdI P ξ) = B) fun ξ hξ =>
        ⟨_, hW _ (cdI_mem hξ), ?_⟩)
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := lst_spec
      (P := fun η => η ∈ enN P (Cdn P) ∧ c (cdI P η) = c (cdI P ξ))
      ((isOrd_enN _ _).mem hξ) ⟨hξ, rfl⟩
    exact enI_inj isOD_of_mem_Cdn h1 hξ (hinj _ _ (cdI_mem h1) (cdI_mem hξ) h2)
  · push Not at h0
    rw [eq_empty_iff.2 h0]
    exact hθ.isOrd.trans empty_mem_omega hθ.omega_mem

end Number

end DerivedModel
