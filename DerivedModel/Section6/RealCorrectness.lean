module

public import DerivedModel.Section4.StrongCol
public import DerivedModel.Section6.Correctness
public import DerivedModel.Section6.Homogeneous
public import DerivedModel.Section6.UniversalFormula
public import DerivedModel.Section7.ReflectionParameters

/-!
# Correctness for real formulas, and reals that are definable in small extensions

* `exists_UR_iff_ext`: Theorem 6.1 of J. R. Steel, *The derived model theorem*, for relations that
  one real formula defines, with real parameters.
* `exists_isImg_colOm`: every generic filter on a poset of size less than `l`, `l` a limit of Woodin
  cardinals, belongs to an extension by a collapse `Col(ω, κ)`, `κ < l`.
* `exists_chk_of_index`: footnote 5 of the paper. If a real of `V[G]` is `(Σ²₁)^{Hom_{<l}}` in a
  countable ordinal, by the universal formula, then it belongs to `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

theorem URT.vals : ∀ {n : ℕ} (i : Fin n) {m : ℕ} {f : ∀ A : ZModel.{u}, A → (Fin m → A) → A}, URT f →
    URT fun A E c => vals n (f A E c) i
  | 0, i, _, _, _ => i.elim0
  | n + 1, i, _, f, hf => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hf.odd
    · simpa using URT.vals i hf.evn

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {ℙ : ForcingNotion V}

/-- **Theorem 6.1 for real formulas** (`thm:6.1`). For a relation `P` that one real formula
defines, there is a set `E ∈ Hom_{<l}` with `P(E, c)` in `V` if and only if there is one in
`V[G]`. -/
theorem exists_UR_iff_ext (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {n : ℕ}
    {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop} (hP : UR P) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) :
    (∃ E, E ∈ HomLt l omega ∧ P ⟨V⟩ E c) ↔
      ∃ E, E ∈ HomLt (G.chkEmb l) omega ∧ P ⟨G.Ext⟩ E fun i => G.chkEmb (c i) := by
  obtain ⟨z, hz, rfl⟩ := exists_vals c hc
  obtain ⟨ψ, hψ⟩ : UR.{u} fun A E (d : Fin 1 → A) => P A E (vals n (d 0)) :=
    hP.comp fun i => URT.vals i (.var 0)
  obtain ⟨φ, hφ⟩ := HP.exists_real.{u} (1 : Fin 2) ψ
  obtain ⟨Φ, hΦ⟩ : HP.{u} fun A (E : Fin 2 → A) (_ : Fin 0 → HC A) => ∃ x : HC A, x.1 ∈ E 0 ∧
      HCSat E φ ![x] := by
    refine .ex (.and (.pred 0 (Fin.last 0)) ⟨φ, fun A E d => iff_of_eq (congrArg _ (funext fun i => ?_))⟩)
    have h : i = Fin.last 0 := Subsingleton.elim _ _
    subst h; rfl
  -- the sentence `Φ` for the singleton of a real
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A B x : W}, x ∈ Rl W →
      (∀ y, y ∈ A ↔ y = x) → (HCSat ![A, B] Φ ![] ↔ P ⟨W⟩ B (vals n x)) := fun {W} _ _ {A B x} hx hA => by
    refine (hΦ ⟨W⟩ ![A, B] ![]).symm.trans (Iff.trans ?_
      ((hφ ⟨W⟩ ![A, B] ![x] fun i => by fin_cases i; exact hx).trans
        (hψ ⟨W⟩ B ![x] fun i => by fin_cases i; exact hx).symm))
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨![w], fun i => ?_, h⟩
      fin_cases i
      exact (hA _).1 hw
    · rintro ⟨d, hd, h⟩
      refine ⟨d 0, (hA _).2 (hd 0), ?_⟩
      rwa [show (![d 0] : Fin 1 → HC W) = d from funext fun i => by fin_cases i; rfl]
  have hA : ∀ y, y ∈ upair z z ↔ y = z := fun y => by simp
  have hAl := singleton_mem_HomLt hl hz
  obtain ⟨A', hA'⟩ := exists_continues hl hAl G
  have hA'' : ∀ y, y ∈ A' ↔ y = G.chkEmb z := by
    obtain ⟨χ, hχ⟩ : UR.{u} fun A E (d : Fin 1 → A) => ∀ y, y ∈ Rl A → (y ∈ E ↔ y = d 0) := by prove_ur
    have h1 := (IsExtn.of_continues hl hℙ hAl hA').real_iff hl hℙ χ (c := ![z]) fun i => by
      fin_cases i; exact hz
    have hz' : G.chkEmb z ∈ Rl G.Ext := G.chkEmb.mem_Rl_iff.2 hz
    have h2 : χ.Real A' ![G.chkEmb z] := by
      rw [show (![G.chkEmb z] : Fin 1 → G.Ext) = fun i => G.chkEmb (![z] i) from
        funext fun i => by fin_cases i; rfl]
      exact h1.2 ((hχ ⟨V⟩ (upair z z) ![z] fun i => by fin_cases i; exact hz).1 fun y _ => hA y)
    have h3 := (hχ ⟨G.Ext⟩ A' ![G.chkEmb z] fun i => by fin_cases i; exact hz').2 h2
    intro y
    refine ⟨fun hy => (h3 y ?_).1 hy, fun hy => ?_⟩
    · exact (IsExtn.of_continues hl hℙ hAl hA').subset y hy
    · subst hy; exact (h3 _ hz').2 rfl
  have h1 := sigHom_iff_ext hl hAl hℙ G hA' Φ
  refine Iff.trans ?_ (h1.trans ?_)
  · exact exists_congr fun E => and_congr_right fun _ => (key hz hA).symm
  · refine exists_congr fun E => and_congr_right fun _ => (key (G.chkEmb.mem_Rl_iff.2 hz) hA'').trans ?_
    rw [show vals n (G.chkEmb z) = fun i => G.chkEmb (vals n z i) from
      funext fun i => (map_vals G.chkEmb z i).symm]

/-! ### The relations of the universal formula in all models -/

@[defnu] protected theorem _root_.SetModel.UP.wfr {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UP fun A c => WFR (f A c) := by unfold DerivedModel.WFR NodeRel; prove_up

@[defnu] protected theorem _root_.SetModel.UP.nodeCode {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) : UP fun A c => NodeCode (f A c) (g A c) := by
  unfold DerivedModel.NodeCode IsCo NodeRel; prove_up

@[defnu] protected theorem _root_.SetModel.UP.isIdx {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) : UP fun A c => IsIdx (f A c) := by unfold DerivedModel.IsIdx; prove_up

@[defnu] protected theorem _root_.SetModel.UP.unRel {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => UnRel (f A c) (g A c) (h A c) := by
  unfold DerivedModel.UnRel IsTrSeq TrStep Bis NodeRel; prove_up

/-- The index `a` defines the real `x`, for the sets `E` in `H`. -/
def IdxOf {W : Type u} [L.Structure W] [IsZF W] (H a x : W) : Prop :=
  ∀ y, y ∈ Rl W → ((∃ E, E ∈ H ∧ UnRel E a y) ↔ y = x)

@[defnu] protected theorem _root_.SetModel.UP.idxOf {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => IdxOf (f A c) (g A c) (h A c) := by
  unfold DerivedModel.IdxOf; prove_up

/-- An index defines the same real in every small extension. -/
theorem IdxOf.ext (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {a x : V} (ha : a ∈ Rl V)
    (hx : x ∈ Rl V) (h : IdxOf (HomLt l omega) a x) :
    IdxOf (HomLt (G.chkEmb l) omega) (G.chkEmb a) (G.chkEmb x) := by
  have h2 : ∀ i : Fin 2, (![a, x] : Fin 2 → V) i ∈ Rl V := fun i => by fin_cases i <;> assumption
  have hU : ∀ i j : Fin 3, UR.{u} fun A E (c : Fin 3 → A) => UnRel E (c i) (c j) := fun i j =>
    UR.unRel.rename ![i, j]
  have h3 := exists_UR_iff_ext hl hℙ G (P := fun _ E c => UnRel E (c 0) (c 1)) UR.unRel h2
  have h4 := exists_UR_iff_ext hl hℙ G (P := fun A E c => ∃ y, y ∈ Rl A ∧ y ≠ c 1 ∧ UnRel E (c 0) y)
    (.ex (.and (.not (by prove_ur)) (hU 0 (Fin.last 2)))) h2
  intro y hy
  constructor
  · intro ⟨E, hE, h5⟩
    by_contra hne
    obtain ⟨E, hE, y, hy, hne, h6⟩ := h4.2 ⟨E, hE, y, hy, hne, h5⟩
    exact hne ((h y hy).1 ⟨E, hE, h6⟩)
  · rintro rfl
    exact h3.1 ((h x hx).2 rfl)

/-! ### Absorption in a collapse, and footnote 5 -/

/-- **Absorption in `Col(ω, κ)`.** A generic filter on a poset of size less than `l` belongs to an
extension by `Col(ω, κ)` for some `κ < l`. -/
theorem exists_isImg_colOm (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) :
    ∃ κ, κ ∈ l ∧ SizeLt (colOm κ).P l ∧ ∃ (K : Generic (colOm κ)) (s : K.Ext), IsImg K.chkEmb G s := by
  obtain ⟨α, hα, h1⟩ := hℙ
  obtain ⟨δ, hδl, hαδ, hωδ, hδ⟩ := hl.exists_above hα hl.omega_mem
  obtain ⟨κ, hκ, h2⟩ := hδ.1.2.2 α hαδ
  have h3 : power ℙ.P ≼ᶜ κ := (SetModel.power_leC h1).trans h2
  have h4 : ℙ.P ≼ᶜ κ := (leC_of (F := fun p => upair p p)
    (fun p hp => mem_power.2 fun z hz => by obtain rfl : z = p := by simpa using hz
                                            exact hp)
    fun p q _ _ h => by simpa using (h ▸ mem_upair.2 (.inl rfl) : p ∈ upair q q)).trans h3
  have hlim : IsLim δ := hδ.1.1.1
  refine ⟨κ, hl.isOrd.1 _ hδl _ hκ, ⟨δ, hδl, ?_⟩, ?_⟩
  · obtain ⟨μ, hμ, h5⟩ := sizeLt_of_mem_Vs hlim hδ.1.Vs_leC (omP_mem_Vs hlim hωδ hκ)
    exact h5.trans (leC_of_subset (hδ.1.1.1.1.1 _ hμ))
  refine exists_isImg_of_dense (fun p hp => ?_) G
  obtain ⟨K, -⟩ := exists_generic (colOm κ) (colOm κ).isPoset.1.choose_spec
  have hc : ∀ {S : V}, S ≼ᶜ κ → K.chkEmb S ≼ᶜ omega := fun ⟨f, hf⟩ =>
    LeC.trans ⟨K.chkEmb f, K.chkEmb.isInj_iff.2 hf⟩ (countable_of_colOm K)
  obtain ⟨s, hps, hs⟩ := exists_genIn (P := K.chkEmb ℙ.P) (R := K.chkEmb ℙ.R)
    (𝒟 := K.chkEmb (power ℙ.P)) (q := K.chkEmb p) (K.chkEmb.isPoset_iff.2 ℙ.isPoset)
    (hc h4) (hc h3) (K.chkEmb.mem_iff.2 hp)
  obtain ⟨H, hH⟩ := K.chkEmb.genIn_iff.1 hs
  exact ⟨K, H, s, IsImg.mem_iff (e := K.chkEmb) hH |>.1 hps, hH⟩

/-- **Footnote 5.** A real of `V[G]` that has an index in `V[G]` belongs to `V`. The filter `G`
belongs to the extension by a collapse `Col(ω, κ)`, `κ < l`. By Theorem 6.1 the index defines the
same real there, so the real is definable from ordinals in a homogeneous extension. -/
theorem exists_chk_of_index (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {a x : G.Ext}
    (ha : a ∈ Rl G.Ext) (hI : IsIdx a) (hx : x ∈ Rl G.Ext) (h : IdxOf (HomLt (G.chkEmb l) omega) a x) :
    ∃ y, x = G.chkEmb y := by
  obtain ⟨κ, hκ, hS, K, s, hs⟩ := exists_isImg_colOm hl hℙ G
  obtain ⟨𝕋, h𝕋, J, e, he, he'⟩ := exists_quotient_equiv hs
  have h𝕋' : SizeLt 𝕋.P (G.chkEmb l) := by
    obtain ⟨α, hα, f, hf⟩ := hS
    exact ⟨G.chkEmb α, G.chkEmb.mem_iff.2 hα,
      LeC.trans (leC_of_subset h𝕋) ⟨G.chkEmb f, G.chkEmb.isInj_iff.2 hf⟩⟩
  let E := IsImg.emb hs
  -- the index defines the real in the extension by the collapse
  have h1 : IdxOf (HomLt (K.chkEmb l) omega) (E a) (E x) := by
    have h2 := h.ext (hl.ext hℙ G) h𝕋' J ha hx
    have h3 := (UP.iff_equiv (P := fun _ c => IdxOf (HomLt (c 0) omega) (c 1) (c 2)) (by prove_up) e
      ![J.chkEmb (G.chkEmb l), J.chkEmb a, J.chkEmb x]).2 h2
    change IdxOf (HomLt (e (J.chkEmb (G.chkEmb l))) omega) (e (J.chkEmb a)) (e (J.chkEmb x)) at h3
    rwa [he', he, he] at h3
  obtain ⟨α, hα, hαO⟩ := hI
  obtain ⟨α₀, rfl⟩ := G.exists_eq_chk_of_isOrd hαO
  have haR : E a ∈ Rl K.Ext := E.mem_Rl_iff.2 ha
  have hxR : E x ∈ Rl K.Ext := E.mem_Rl_iff.2 hx
  have hα' : NodeCode (odd (E a)) (K.chkEmb α₀) := by
    have h2 := hα.map E
    rwa [E.map_odd, IsImg.emb_chk hs] at h2
  obtain ⟨m, hm, hm'⟩ := K.chkEmb.exists_omega (tg_mem haR)
  -- so the real is definable from `l`, the ordinal of the index and its number
  obtain ⟨y, hy⟩ := (isHomogP_colOm κ).exists_ground K (n := 3) (Q := fun A c => ∃ y, y ∈ Rl A ∧
    (∃ b, b ∈ Rl A ∧ NodeCode (odd b) (c 2) ∧ tg b = c 3 ∧ ∃ E, E ∈ HomLt (c 1) omega ∧ UnRel E b y) ∧
      c 0 ∈ y) (by prove_up) ![l, α₀, m] (prod omega omega) (x := E x) (fun z hz => by
        rw [K.chkEmb.map_prod, K.chkEmb.map_omega]; exact (mem_Rl.1 hxR).1 z hz) fun w hw => by
    change _ ↔ ∃ y, y ∈ Rl K.Ext ∧ (∃ b, b ∈ Rl K.Ext ∧ NodeCode (odd b) (K.chkEmb α₀) ∧
      tg b = K.chkEmb m ∧ ∃ E, E ∈ HomLt (K.chkEmb l) omega ∧ UnRel E b y) ∧ K.chkEmb w ∈ y
    constructor
    · exact fun hw => ⟨E x, hxR, ⟨E a, haR, hα', hm', (h1 _ hxR).2 rfl⟩, hw⟩
    · rintro ⟨y, hy, ⟨b, hb, h2, h3, B, hB, h4⟩, hw⟩
      have h5 := (h1 y hy).1 ⟨B, hB, (hα'.unRel_congr h2 (hm'.trans h3.symm)).2 h4⟩
      rwa [← h5]
  exact ⟨y, E.inj (hy.trans (IsImg.emb_chk hs y).symm)⟩

end DerivedModel
