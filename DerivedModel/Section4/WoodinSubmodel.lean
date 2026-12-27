module

public import DerivedModel.Section4.WoodinCountable

/-!
# Measures in countable elementary submodels

The auxiliary facts for Remark 4.2 of J. R. Steel, *The derived model theorem*: if `X ≺ V_θ` is
countable and contains the parameters, then the measures in `X` are witnesses for weak homogeneity.

* `IsElemSub X θ`: the set `X` is an elementary submodel of `V_θ`, that is, the inclusion of `X` in
  `V_θ` is an elementary embedding. `IsElemSub.exists_forall`: elementarity for the formulas
  `∃ y ∀ z P` with a bounded formula `P`. `IsElemSub.mem_of_unique`, `IsElemSub.mem_of_iff`: sets
  that are defined in `V_θ` from elements of `X` belong to `X`.
* `IsElemSub.omega_mem`, `IsElemSub.omega_subset`, `IsElemSub.Vs_mem`, `IsElemSub.meas_mem`: the
  sets `ω`, `V_δ` and `meas_κ(κ)` belong to `X`. `IsElemSub.subset_of_countable`: the elements of a
  countable element of `X` belong to `X`.
* `MeasIn`, `TowIn`, `WitIn`: the conditions for measures, for towers and for witnesses, as formulas
  with quantifiers that are bounded by a set `W`; `MeasIn.isMeasOn`, `IsMeasOn.measIn`, and, for
  `W = V_δ`, `measIn_iff`, `towIn_iff`, `witIn_of`, `WitIn.exists_cTw`.
* `IsElemSub.exists_witness`: if there is a countable set of witnesses in `meas_κ(κ)`, then `X` has
  such a set as an element and as a subset.
* `preT_id`, `woodinData_id`: the data for the proof of Theorem 4.1 for a tree on `ω × δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Measures and bounded formulas -/

section MeasIn

variable {V : Type u} [L.Structure V] [IsZF V] {δ κ : V}

/-- The conditions for a `κ`-additive measure on `F`, with quantifiers that are bounded by a set
`W`. -/
def MeasIn {A : Type u} [L.Structure A] [IsZF A] (κ F W μ : A) : Prop :=
  (∀ a, a ∈ μ → ∀ u, u ∈ a → u ∈ F) ∧ (∀ a, a ∈ μ → ∃ u, u ∈ a ∧ u = u) ∧
    (∀ a, a ∈ μ → ∀ b, b ∈ W → (∀ u, u ∈ a → u ∈ b) → (∀ u, u ∈ b → u ∈ F) → b ∈ μ) ∧
      (∀ a, a ∈ W → (∀ u, u ∈ a → u ∈ F) → a ∈ μ ∨ ∃ b, b ∈ μ ∧ ∀ u, u ∈ b → u ∉ a) ∧
        ∀ G, G ∈ W → (∀ a, a ∈ G → a ∈ μ) →
          (∃ α, α ∈ κ ∧ ∃ g, g ∈ W ∧ IsFunc g G α ∧ ∀ a, a ∈ G → ∀ b, b ∈ G → ∀ c, c ∈ α →
            c = app g a → c = app g b → a = b) → ∃ c, c ∈ μ ∧ ∀ u, u ∈ c → ∀ a, a ∈ G → u ∈ a

theorem D0.measIn : D0 fun A (v : Fin 6 → A) =>
    (v 5 ∈ v 4 ↔ v 5 ∈ v 2 ∧ MeasIn (v 0) (v 1) (v 2) (v 5)) := by
  unfold MeasIn; prove_d0'

/-- The conditions `MeasIn` give a `κ`-additive measure if `W` contains the subsets of `F`, the
families of subsets of `F`, and the functions from such families to elements of `κ`. -/
theorem MeasIn.isMeasOn {F W μ : V} (h : MeasIn κ F W μ) (hω : omega ∈ κ)
    (hsub : ∀ a, a ⊆ F → a ∈ W) (hfam : ∀ G, G ⊆ power F → G ∈ W)
    (hfun : ∀ G α g, G ⊆ power F → α ∈ κ → g ⊆ prod G α → g ∈ W) : IsMeasOn κ F μ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hμ : μ ⊆ power F := fun a ha => mem_power.2 (h1 a ha)
  have hadd : ∀ G, G ⊆ μ → SizeLt G κ → sep F (fun u => ∀ A, A ∈ G → u ∈ A) ∈ μ :=
      fun G hG ⟨α, hα, g, hg, hinj⟩ => by
    have hG' : G ⊆ power F := fun a ha => hμ a (hG a ha)
    obtain ⟨c, hc, h6⟩ := h5 G (hfam G hG') hG ⟨α, hα, g, hfun G α g hG' hα hg.1, hg,
      fun a ha b hb c _ h6 h7 => hinj a b ha hb (h6.symm.trans h7)⟩
    exact h3 c hc _ (hsub _ fun u hu => ((mem_sep).1 hu).1)
      (fun u hu => (mem_sep).2 ⟨h1 c hc u hu, h6 u hu⟩) fun u hu => ((mem_sep).1 hu).1
  refine ⟨⟨h1, fun a b ha hab hb => h3 a ha b (hsub b hb) hab hb, fun a b ha hb => ?_,
    fun a ha => ?_, fun h6 => ?_⟩, hadd⟩
  · have h6 := hadd (upair a b) (fun z hz => by
      rcases mem_upair.1 hz with rfl | rfl <;> assumption) ⟨omega, hω, upair_leC_omega a b⟩
    rwa [show sep F (fun u => ∀ A, A ∈ upair a b → u ∈ A) = a ∩ b from SetModel.ext fun u => by
      rw [mem_sep, mem_inter]
      exact ⟨fun h => ⟨h.2 a (mem_upair.2 (.inl rfl)), h.2 b (mem_upair.2 (.inr rfl))⟩,
        fun h => ⟨h1 a ha u h.1, fun c hc => by
          rcases mem_upair.1 hc with rfl | rfl
          exacts [h.1, h.2]⟩⟩] at h6
  · refine (h4 a (hsub a ha) ha).imp id fun ⟨b, hb, h6⟩ => ?_
    exact h3 b hb _ (hsub _ fun u hu => (mem_sdiff.1 hu).1)
      (fun u hu => mem_sdiff.2 ⟨h1 b hb u hu, h6 u hu⟩) fun u hu => (mem_sdiff.1 hu).1
  · obtain ⟨u, hu, -⟩ := h2 _ h6; exact notMem_empty u hu

/-- A `κ`-additive measure satisfies the conditions `MeasIn`, for every `W`. -/
theorem IsMeasOn.measIn {F W μ : V} (h : IsMeasOn κ F μ) : MeasIn κ F W μ := by
  refine ⟨h.ult.sub, fun a ha => ?_, fun a ha b _ hab hb => h.ult.up a b ha hab hb,
    fun a _ ha => (h.ult.dich a ha).imp id fun h1 => ⟨_, h1, fun u hu => (mem_sdiff.1 hu).2⟩,
    fun G _ hG ⟨α, hα, g, _, hg, hinj⟩ => ⟨_, h.add G hG ⟨α, hα, g, hg, fun a b ha hb h1 =>
      hinj a ha b hb _ (hg.app_mem ha) rfl h1⟩, fun u hu => ((mem_sep).1 hu).2⟩⟩
  obtain ⟨u, hu⟩ := h.ult.nonempty ha
  exact ⟨u, hu, rfl⟩

/-- The conditions `MeasIn` characterize the `κ`-additive measures if `W = V_δ`. -/
theorem measIn_iff {F μ : V} (hδ : IsLim δ) (hκ : κ ∈ δ) (hω : omega ∈ κ) (hF : F ∈ Vs δ) :
    MeasIn κ F (Vs δ) μ ↔ IsMeasOn κ F μ := by
  have hP := power_mem_Vs hδ hF
  exact ⟨fun h => h.isMeasOn hω (fun a ha => isTrans_mem_Vs hδ ha hF)
    (fun G hG => isTrans_mem_Vs hδ hG hP) fun G α g hG hα hg => isTrans_mem_Vs hδ hg
      (prod_mem_Vs hδ (isTrans_mem_Vs hδ hG hP) (ord_mem_Vs hδ (hδ.1.1 _ hκ _ hα))),
    IsMeasOn.measIn⟩

end MeasIn

/-! ### Elementary submodels -/

/-- The set `X` is an elementary submodel of `V_θ`. -/
def IsElemSub {V : Type u} [L.Structure V] [IsZF V] (X θ : V) : Prop :=
  IsElemEmb (lam X fun x => x) X (Vs θ)

namespace IsElemSub

variable {V : Type u} [L.Structure V] [IsZF V] {X θ δ κ : V}

theorem subset (h : IsElemSub X θ) : X ⊆ Vs θ := fun x hx => by
  have := h.1.app_mem hx; rwa [app_lam hx] at this

/-- **Elementarity** for formulas with an existential, a universal, and bounded quantifiers. -/
theorem exists_forall (h : IsElemSub X θ) (hθ : IsLim θ) {n : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → Prop} (hP : D0 P) {c : Fin n → V}
    (hc : ∀ i, c i ∈ X)
    (h1 : ∃ y, y ∈ Vs θ ∧ ∀ z, z ∈ Vs θ → P ⟨V⟩ (Fin.snoc (Fin.snoc c y : Fin (n + 1) → V) z)) :
    ∃ y, y ∈ X ∧ ∀ z, z ∈ Vs θ → P ⟨V⟩ (Fin.snoc (Fin.snoc c y : Fin (n + 1) → V) z) := by
  obtain ⟨φ, hφ, hP⟩ := hP
  have hE := IsElemEmb.setEmb h
  have hid : ∀ {m : ℕ} {d : Fin m → V}, (∀ i, d i ∈ X) →
      (fun i => app (lam X fun x => x) (d i)) = d := fun hd => funext fun i => app_lam (hd i)
  have hN : IsTrans (Vs θ) := isTrans_Vs hθ.1
  have hsn : ∀ {m : ℕ} {Y : V} {d : Fin m → V} {y : V}, (∀ i, d i ∈ Y) → y ∈ Y →
      ∀ i, (Fin.snoc d y : Fin (m + 1) → V) i ∈ Y := fun hd hy =>
    Fin.lastCases (by simpa using hy) fun i => by simpa using hd i
  have key : ∀ y, y ∈ Vs θ → (RIn (Vs θ) (∀' φ) (Fin.snoc c y : Fin (n + 1) → V) ↔
      ∀ z, z ∈ Vs θ → P ⟨V⟩ (Fin.snoc (Fin.snoc c y : Fin (n + 1) → V) z)) := fun y hy =>
    forall_congr' fun z => imp_congr_right fun hz => by
      rw [hP]
      exact rIn_iff_of_delta0 hN hφ (hsn (hsn (fun i => h.subset _ (hc i)) hy) hz)
  obtain ⟨y, hy, h2⟩ := h1
  have h3 : RIn (Vs θ) (∃' ∀' φ) c := rIn_ex.2 ⟨y, hy, (key y hy).2 h2⟩
  have h4 := hE.rIn (∃' ∀' φ) c hc
  rw [hid hc] at h4
  obtain ⟨y, hy, h5⟩ := rIn_ex.1 (h4.1 h3)
  have h6 := hE.rIn (∀' φ) _ (hsn hc hy)
  rw [hid (hsn hc hy)] at h6
  exact ⟨y, hy, (key y (h.subset y hy)).1 (h6.2 h5)⟩

omit [L.Structure V] [IsZF V] in
theorem snoc_eq (a b c d y z : V) : (Fin.snoc (Fin.snoc ![a, b, c, d] y : Fin 5 → V) z :
    Fin 6 → V) = ![a, b, c, d, y, z] := by
  funext i; fin_cases i <;> rfl

theorem exists_forall₄ (h : IsElemSub X θ) (hθ : IsLim θ)
    {P : ∀ A : ZModel.{u}, (Fin 6 → A) → Prop} (hP : D0 P) {a b c d : V}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h1 : ∃ y, y ∈ Vs θ ∧ ∀ z, z ∈ Vs θ → P ⟨V⟩ ![a, b, c, d, y, z]) :
    ∃ y, y ∈ X ∧ ∀ z, z ∈ Vs θ → P ⟨V⟩ ![a, b, c, d, y, z] := by
  have h2 := h.exists_forall hθ hP (c := ![a, b, c, d]) (fun i => by
    fin_cases i <;> assumption)
  simp only [snoc_eq] at h2
  exact h2 h1

/-- A set that is defined in `V_θ` from elements of `X` belongs to `X`. -/
theorem mem_of_unique (h : IsElemSub X θ) (hθ : IsLim θ)
    {P : ∀ A : ZModel.{u}, (Fin 6 → A) → Prop} (hP : D0 P) {a b c d y₀ : V}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (hy : y₀ ∈ Vs θ)
    (h1 : ∀ z, z ∈ Vs θ → P ⟨V⟩ ![a, b, c, d, y₀, z])
    (h2 : ∀ y, y ∈ Vs θ → (∀ z, z ∈ Vs θ → P ⟨V⟩ ![a, b, c, d, y, z]) → y = y₀) : y₀ ∈ X := by
  obtain ⟨y, hy', h3⟩ := h.exists_forall₄ hθ hP ha hb hc hd ⟨y₀, hy, h1⟩
  exact h2 y (h.subset y hy') h3 ▸ hy'

/-- The special case of the sets that are defined by their elements. -/
theorem mem_of_iff (h : IsElemSub X θ) (hθ : IsLim θ)
    {Q : ∀ A : ZModel.{u}, A → A → A → A → A → Prop}
    (hQ : D0 fun A (v : Fin 6 → A) => (v 5 ∈ v 4 ↔ Q A (v 0) (v 1) (v 2) (v 3) (v 5)))
    {a b c d y₀ : V}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (hy : y₀ ∈ Vs θ)
    (h1 : ∀ z, z ∈ Vs θ → (z ∈ y₀ ↔ Q ⟨V⟩ a b c d z)) : y₀ ∈ X :=
  h.mem_of_unique hθ hQ ha hb hc hd hy h1 fun _ hy' h2 => SetModel.ext fun z =>
    ⟨fun hz => have hz' := isTrans_Vs hθ.1 _ hy' z hz; (h1 z hz').2 ((h2 z hz').1 hz),
      fun hz => have hz' := isTrans_Vs hθ.1 _ hy z hz; (h2 z hz').2 ((h1 z hz').1 hz)⟩

/-! ### Some elements of `X` -/

variable (h : IsElemSub X θ) (hθ : IsLim θ)
include h hθ

theorem omega_mem (hω : omega ∈ θ) (hδ : δ ∈ X) : omega ∈ X :=
  h.mem_of_unique hθ (P := fun _ v => v 4 = omega) (by prove_d0) hδ hδ hδ hδ (ord_mem_Vs hθ hω)
    (fun _ _ => rfl) fun _ hy h1 => h1 _ hy

theorem Vs_mem (hδl : IsLim δ) (hδθ : δ ∈ θ) (hδ : δ ∈ X) : Vs δ ∈ X := by
  have hVδ := Vs_mem_Vs hθ hδθ
  let F : V := lam δ Vs
  have hF : ∀ α, α ∈ δ → app F α = Vs α := fun α hα => app_lam hα
  have hFV : F ∈ Vs θ := isTrans_mem_Vs hθ ((isFn_lam _).isFunc fun α hα => by
      rw [app_lam hα]; exact Vs_mem_Vs hδl hα : IsFunc F δ (Vs δ)).1
    (prod_mem_Vs hθ (ord_mem_Vs hθ hδθ) hVδ)
  have hFX : F ∈ X := h.mem_of_unique hθ (P := fun _ v => IsFn (v 4) (v 0) ∧ ∀ α, α ∈ v 0 →
      (v 5 ∈ app (v 4) α ↔ ∃ β, β ∈ α ∧ ∀ w, w ∈ v 5 → w ∈ app (v 4) β)) (by prove_d0')
      hδ hδ hδ hδ hFV (fun z _ => ⟨isFn_lam _, fun α hα => by
        change z ∈ app F α ↔ ∃ β, β ∈ α ∧ ∀ w, w ∈ z → w ∈ app F β
        rw [hF α hα, mem_Vs']
        exact exists_congr fun β => and_congr_right fun hβ => by
          rw [hF β (hδl.1.1 α hα β hβ)]; rfl⟩)
      fun y hy h1 => by
    have h2 : IsFn y δ := (h1 ∅ (ord_mem_Vs hθ (empty_mem_lim hθ))).1
    have hyV : ∀ {α z}, z ∈ app y α → z ∈ Vs θ := fun hz => by
      obtain ⟨w, hw, hz⟩ := mem_app.1 hz
      exact isTrans_Vs hθ.1 _ ((isTrans_Vs hθ.1).of_opair_mem (isTrans_Vs hθ.1 _ hy _ hw)).2 _ hz
    suffices key : ∀ α, IsOrd α → α ∈ δ → app y α = app F α from
      h2.ext (isFn_lam _) fun α hα => key α (hδl.1.mem hα) hα
    refine fun α hα => IsOrd.induction (P := fun α => α ∈ δ → app y α = app F α)
      (fun α _ ih hα => ?_) hα
    · have hβ : ∀ β, β ∈ α → app y β = Vs β := fun β hβ => by
        have := hδl.1.1 α hα β hβ
        rw [ih β hβ this, hF β this]
      have h3 : ∀ z, z ∈ Vs θ → (z ∈ app y α ↔ z ∈ app F α) := fun z hz => by
        refine ((h1 z hz).2 α hα).trans ?_
        rw [hF α hα, mem_Vs']
        exact exists_congr fun β => and_congr_right fun h4 => by
          change (∀ w, w ∈ z → w ∈ app y β) ↔ _
          rw [hβ β h4]; rfl
      refine SetModel.ext fun z => ⟨fun hz => (h3 z (hyV hz)).1 hz, fun hz => (h3 z ?_).2 hz⟩
      rw [hF α hα] at hz
      exact isTrans_Vs hθ.1 _ (Vs_mem_Vs hθ (hθ.1.1 δ hδθ α hα)) z hz
  refine h.mem_of_iff hθ (Q := fun _ δ F _ _ z => ∃ α, α ∈ δ ∧ z ∈ app F α) (by prove_d0')
    hδ hFX hδ hδ hVδ fun z _ => ?_
  constructor
  · intro hz
    obtain ⟨α, hα, h1⟩ := mem_Vs'.1 hz
    have h2 := hδl.2.2 α hα
    exact ⟨succ α, h2, by rw [hF _ h2]; exact mem_Vs'.2 ⟨α, mem_succ.2 (.inr rfl), h1⟩⟩
  · rintro ⟨α, hα, h1⟩
    rw [hF α hα] at h1
    obtain ⟨β, hβ, h2⟩ := mem_Vs'.1 h1
    exact mem_Vs'.2 ⟨β, hδl.1.1 α hα β hβ, h2⟩

/-- The empty set and the natural numbers belong to `X`. -/
theorem omega_subset (hω : omega ∈ θ) : omega ⊆ X := by
  have hωV := ord_mem_Vs hθ hω
  have hnV : ∀ n, n ∈ (omega : V) → n ∈ Vs θ := fun n hn => isTrans_Vs hθ.1 _ hωV n hn
  have h0 : ∅ ∈ X := by
    obtain ⟨y, hy, h1⟩ := h.exists_forall hθ (n := 0) (P := fun _ v => v 1 ∉ v 0) (by prove_d0)
      (c := ![]) (fun i => i.elim0) ⟨∅, ord_mem_Vs hθ (empty_mem_lim hθ), fun z _ =>
        notMem_empty z⟩
    have : y = ∅ := eq_empty_iff.2 fun z hz => h1 z (isTrans_Vs hθ.1 _ (h.subset y hy) z hz) hz
    exact this ▸ hy
  refine fun n hn => omega_induction (P := fun n => n ∈ X) (by prove_def) h0 (fun n hn ih => ?_) hn
  exact h.mem_of_iff hθ (Q := fun _ a _ _ _ z => z ∈ a ∨ z = a) (by prove_d0) ih ih ih ih
    (hnV _ (succ_mem_omega hn)) fun z _ => mem_succ

/-- The set `meas_κ(κ)` belongs to `X`. -/
theorem meas_mem (hδl : IsLim δ) (hδθ : δ ∈ θ) (hδ : δ ∈ X) (hκ : κ ∈ δ) (hω : omega ∈ κ)
    (hκX : κ ∈ X) : meas κ κ ∈ X := by
  have hωδ := hδl.1.1 _ hκ _ hω
  have hωθ := hθ.1.1 _ hδθ _ hωδ
  have hW := h.Vs_mem hθ hδl hδθ hδ
  have hVθ := Vs_mem_Vs hθ hδθ
  have hsub : Vs δ ⊆ Vs θ := isTrans_Vs hθ.1 _ hVθ
  have hF : FinSeq κ ∈ Vs δ := FinSeq_mem_Vs hδl hωδ (ord_mem_Vs hδl hκ)
  have hFX : FinSeq κ ∈ X := h.mem_of_iff hθ
    (Q := fun _ W o k _ z => z ∈ W ∧ ∃ n, n ∈ o ∧ IsFunc z n k) (by prove_d0')
    hW (h.omega_mem hθ hωθ hδ) hκX hκX (hsub _ hF) fun z _ =>
      ⟨fun hz => ⟨isTrans_Vs hδl.1 _ hF z hz, mem_FinSeq.1 hz⟩, fun hz => mem_FinSeq.2 hz.2⟩
  have hS : meas κ κ ∈ Vs δ := isTrans_mem_Vs hδl (fun z hz => by
    unfold meas at hz; exact ((mem_sep).1 hz).1) (power_mem_Vs hδl (power_mem_Vs hδl hF))
  exact h.mem_of_iff hθ (Q := fun _ k F W _ z => z ∈ W ∧ MeasIn k F W z) D0.measIn hκX hFX hW hW
    (hsub _ hS) fun z _ => ⟨fun hz => ⟨isTrans_Vs hδl.1 _ hS z hz,
      (measIn_iff hδl hκ hω hF).2 (mem_meas.1 hz)⟩,
      fun hz => mem_meas.2 ((measIn_iff hδl hκ hω hF).1 hz.2)⟩

/-- The elements of a countable element of `X` belong to `X`. -/
theorem subset_of_countable (hω : omega ∈ θ) {σ : V} (hσX : σ ∈ X) (hσ : σ ≼ᶜ omega) :
    σ ⊆ X := by
  have hσV := h.subset σ hσX
  have hωV := ord_mem_Vs hθ hω
  have hoX := h.omega_mem hθ hω hσX
  obtain ⟨g, hg, hinj⟩ := hσ
  obtain ⟨g, hgX, h1⟩ := h.exists_forall₄ hθ (P := fun _ v => IsFunc (v 4) (v 0) (v 1) ∧
      ∀ a, a ∈ v 0 → ∀ b, b ∈ v 0 → ∀ n, n ∈ v 1 → n = app (v 4) a → n = app (v 4) b → a = b)
    (by prove_d0') hσX hoX hoX hoX ⟨g, isTrans_mem_Vs hθ hg.1 (prod_mem_Vs hθ hσV hωV),
      fun _ _ => ⟨hg, fun a ha b hb _ _ h1 h2 => hinj a b ha hb (h1.symm.trans h2)⟩⟩
  obtain ⟨h2, h3⟩ := h1 ∅ (ord_mem_Vs hθ (empty_mem_lim hθ))
  intro μ hμ
  have hn := h2.app_mem hμ
  exact h.mem_of_unique hθ (P := fun _ v => v 4 ∈ v 0 ∧ v 1 = app (v 2) (v 4)) (by prove_d0)
    hσX (h.omega_subset hθ hω _ hn) hgX hgX (isTrans_Vs hθ.1 _ hσV _ hμ) (fun _ _ => ⟨hμ, rfl⟩)
    fun y _ h4 => h3 y (h4 ∅ (ord_mem_Vs hθ (empty_mem_lim hθ))).1 μ hμ _ hn
      (h4 ∅ (ord_mem_Vs hθ (empty_mem_lim hθ))).2 rfl

end IsElemSub

/-! ### Witnesses for weak homogeneity inside `V_δ` -/

/-- The tower conditions for `t` and `x`, with quantifiers that are bounded by `W` and by
`o = ω`. -/
def TowIn {A : Type u} [L.Structure A] [IsZF A] (W T o x t : A) : Prop :=
  (∀ n, n ∈ o → ∃ a, a ∈ W ∧ a ∈ app t n ∧ ∀ u, u ∈ a → IsFn u n) ∧
  (∀ n, n ∈ o → ∀ m, m ∈ o → (∀ i, i ∈ m → i ∈ n) → ∀ a, a ∈ W → a ∈ app t m →
    ∃ b, b ∈ W ∧ b ∈ app t n ∧ ∀ u, u ∈ b → ∃ v, v ∈ a ∧ IsFn v m ∧ ∀ p, p ∈ v → p ∈ u) ∧
  (∀ B, B ∈ W → IsFn B o → (∀ n, n ∈ o → app B n ∈ app t n) →
    ∃ f, f ∈ W ∧ IsFn f o ∧ ∀ n, n ∈ o → ∃ v, v ∈ W ∧ v ∈ app B n ∧ IsFn v n ∧
      ∀ p, p ∈ v → p ∈ f) ∧
  ∀ n, n ∈ o → ∃ b, b ∈ W ∧ b ∈ app t n ∧ ∀ u, u ∈ b →
    ∃ s, s ∈ W ∧ opair s u ∈ T ∧ IsFn s n ∧ ∀ p, p ∈ s → p ∈ x

/-- `σ` is a countable subset of `S`, and each `x ∈ p[T]` has a countably complete tower of elements
of `σ` that concentrates on `T_x`, with quantifiers that are bounded by `W` and by `o = ω`. -/
def WitIn {A : Type u} [L.Structure A] [IsZF A] (S W T o σ : A) : Prop :=
  (∀ μ, μ ∈ σ → μ ∈ S) ∧
  (∃ g, g ∈ W ∧ IsFunc g σ o ∧ ∀ a, a ∈ σ → ∀ b, b ∈ σ → ∀ n, n ∈ o → n = app g a → n = app g b →
    a = b) ∧
  ∀ x, x ∈ W → ∀ f, f ∈ W → IsFunc x o o → IsFn f o →
    (∀ n, n ∈ o → ∃ s, s ∈ W ∧ ∃ u, u ∈ W ∧ opair s u ∈ T ∧ (IsFn s n ∧ ∀ p, p ∈ s → p ∈ x) ∧
      IsFn u n ∧ ∀ p, p ∈ u → p ∈ f) → ∃ t, t ∈ W ∧ IsFunc t o σ ∧ TowIn W T o x t

theorem D0.witIn : D0 fun A (v : Fin 6 → A) => WitIn (v 0) (v 1) (v 2) (v 3) (v 4) := by
  unfold WitIn TowIn; prove_d0'

section Witness

variable {V : Type u} [L.Structure V] [IsZFC V] {δ κ T x t σ : V}

theorem towIn_iff (hδ : IsLim δ) (hκ : κ ∈ δ) (hω : omega ∈ κ)
    (hx : IsFunc x omega omega) (ht : IsFunc t omega (meas κ κ)) :
    TowIn (Vs δ) T omega x t ↔ IsMeasTower κ omega t ∧ CtblComplete t ∧
      ∀ n, n ∈ (omega : V) → sect κ T (rst x n) ∈ app t n := by
  have hωδ := hδ.1.1 _ hκ _ hω
  have hωV := ord_mem_Vs hδ hωδ
  have hκV := ord_mem_Vs hδ hκ
  have hF : FinSeq κ ∈ Vs δ := FinSeq_mem_Vs hδ hωδ hκV
  have hxV : x ∈ Vs δ := isTrans_mem_Vs hδ hx.1 (prod_mem_Vs hδ hωV hωV)
  have hsub : ∀ {a}, a ⊆ FinSeq κ → a ∈ Vs δ := fun ha => isTrans_mem_Vs hδ ha hF
  have hM : ∀ {n}, n ∈ (omega : V) → IsMeasOn κ (FinSeq κ) (app t n) := fun hn =>
    mem_meas.1 (ht.app_mem hn)
  have hdom : ∀ {v m u}, IsFn v m → u ∈ FinSeq κ → (∀ p, p ∈ v → p ∈ u) → v = rst u m :=
      fun {v m u} hv hu h => by
    have h1 := isFunc_of_mem_FinSeq hu
    refine hv.eq_rst h1.isFn ?_ h
    rw [← hv.dom_eq]; exact dom_subset h
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hdim : ∀ {n}, n ∈ (omega : V) → IsDim κ (app t n) n := fun {n} hn => by
      obtain ⟨a, -, ha, h5⟩ := h1 n hn
      exact ⟨hn, (hM hn).ult.up a _ ha (fun u hu =>
        mem_pw.2 ⟨(hM hn).ult.sub a ha u hu, (h5 u hu).dom_eq⟩) pw_subset⟩
    have htow : IsMeasTower κ omega t := ⟨Subset.refl _, fun n hn =>
      ⟨(hM hn).isMeasOn₁ hω, hdim hn, fun m hmn hm => projects_of (hM hn).ult (hM hm).ult (hdim hn)
        (hdim hm) hmn fun A hA => by
          obtain ⟨b, -, hb, h5⟩ := h2 n hn m hm hmn A (hsub ((hM hm).ult.sub A hA)) hA
          refine ae_of_mem (hM hn).ult hb fun u hu => ?_
          obtain ⟨v, hv, h6, h7⟩ := h5 u hu
          rwa [← hdom h6 ((hM hn).ult.sub b hb u hu) h7]⟩⟩
    refine ⟨htow, fun A hA => ?_, fun n hn => ?_⟩
    · let B : V := lam omega (app A)
      have hB : ∀ n, n ∈ (omega : V) → app B n = app A n := fun n hn => app_lam hn
      have hBV : B ∈ Vs δ := isTrans_mem_Vs hδ (((isFn_lam _).isFunc fun n hn => by
          rw [app_lam hn]; exact mem_power.2 ((hM hn).ult.sub _ (hA n hn))) :
            IsFunc B omega (power (FinSeq κ))).1 (prod_mem_Vs hδ hωV (power_mem_Vs hδ hF))
      obtain ⟨f, -, hf, h5⟩ := h3 B hBV (isFn_lam _) fun n hn => by rw [hB n hn]; exact hA n hn
      refine ⟨f, hf, fun n hn => ?_⟩
      obtain ⟨v, -, hv, h6, h7⟩ := h5 n hn
      rw [hB n hn] at hv
      rwa [← h6.eq_rst hf (mem_omega_subset hn) h7]
    · obtain ⟨b, -, hb, h5⟩ := h4 n hn
      refine (hM hn).ult.up b _ hb (fun u hu => ?_) sect_subset
      obtain ⟨s, -, h6, h7, h8⟩ := h5 u hu
      rw [← h7.eq_rst hx.isFn (mem_omega_subset hn) h8]
      exact mem_sect.2 ⟨(hM hn).ult.sub b hb u hu, h6⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun n hn => ⟨pw κ n, hsub pw_subset, (h1.isDim hn).2, fun u hu =>
      ((mem_pw_iff hn).1 hu).isFn⟩, fun n hn m hm hmn a haV ha => ?_, fun B hB _ hBt => ?_,
      fun n hn => ⟨_, hsub sect_subset, h3 n hn, fun u hu => ⟨rst x n, ?_, (mem_sect.1 hu).2,
        hx.isFn.rst (mem_omega_subset hn), fun p hp => rst_subset p hp⟩⟩⟩
    · have h4 : sep (FinSeq κ) (fun u => u ∈ a ∧ dom u = m) ∈ app t m :=
        ae_and (hM hm).ult (ae_of_mem (hM hm).ult ha fun _ h => h)
          (ae_of_mem (hM hm).ult (h1.isDim hm).2 fun u hu => (mem_pw.1 hu).2)
      have h5 := (Projects.ae_iff (hM hn).ult (hM hm).ult (h1.projects hn hmn hm)
        (h1.isDim hm)).1 h4
      refine ⟨_, hsub fun u hu => ((mem_sep).1 hu).1, h5, fun u hu => ?_⟩
      obtain ⟨h6, h7, h8⟩ := (mem_sep).1 hu
      refine ⟨rst u m, h7, ?_, fun p hp => rst_subset p hp⟩
      have h9 := (isFunc_of_mem_FinSeq (rst_mem_FinSeq_of_mem_omega h6 hm)).isFn
      rwa [h8] at h9
    · obtain ⟨f, hf, h4⟩ := h1.ctblComplete_iff.1 h2 B hBt
      refine ⟨f, isTrans_mem_Vs hδ hf.1 (prod_mem_Vs hδ hωV hκV), hf.isFn, fun n hn =>
        ⟨rst f n, isTrans_Vs hδ.1 _ hF _ (hf.rst_mem_FinSeq hn), h4 n hn,
          hf.isFn.rst (mem_omega_subset hn), fun p hp => rst_subset p hp⟩⟩
    · exact isTrans_mem_Vs hδ (fun p hp => rst_subset p hp) hxV

/-- A countable subset of `meas_κ(κ)` with towers for all `x ∈ p[T]` has the property `WitIn`. -/
theorem witIn_of (hδ : IsLim δ) (hκ : κ ∈ δ) (hω : omega ∈ κ)
    (hT : IsTr omega δ T) (hσ : σ ⊆ meas κ κ) (hσω : σ ≼ᶜ omega)
    (h : ∀ x, x ∈ projM T omega δ → ∃ t, CTw κ T σ x t) :
    σ ∈ Vs δ ∧ WitIn (meas κ κ) (Vs δ) T omega σ := by
  have hωδ := hδ.1.1 _ hκ _ hω
  have hωV := ord_mem_Vs hδ hωδ
  have hF : FinSeq κ ∈ Vs δ := FinSeq_mem_Vs hδ hωδ (ord_mem_Vs hδ hκ)
  have hσV : σ ∈ Vs δ := isTrans_mem_Vs hδ (fun z hz => by
    have hz := hσ z hz
    unfold meas at hz; exact ((mem_sep).1 hz).1) (power_mem_Vs hδ (power_mem_Vs hδ hF))
  obtain ⟨g, hg, hinj⟩ := hσω
  refine ⟨hσV, hσ, ⟨g, isTrans_mem_Vs hδ hg.1 (prod_mem_Vs hδ hσV hωV), hg,
    fun a ha b hb _ _ h1 h2 => hinj a b ha hb (h1.symm.trans h2)⟩, fun x _ f _ hx hf h1 => ?_⟩
  have h2 : ∀ n, n ∈ (omega : V) → opair (rst x n) (rst f n) ∈ T := fun n hn => by
    obtain ⟨s, -, u, -, h2, ⟨h3, h4⟩, h5, h6⟩ := h1 n hn
    rwa [h3.eq_rst hx.isFn (mem_omega_subset hn) h4, h5.eq_rst hf (mem_omega_subset hn) h6] at h2
  have hf' : IsFunc f omega δ := hf.isFunc fun n hn => by
    have h3 := (hT.of_mem (h2 _ (succ_mem_omega hn))).2.1
    have hs : succ n ⊆ omega := mem_omega_subset (succ_mem_omega hn)
    have hns : n ∈ succ n := mem_succ.2 (.inr rfl)
    rw [← hf.app_rst hs hns]
    refine (isFunc_of_mem_FinSeq h3).app_mem ?_
    rwa [(hf.rst hs).dom_eq]
  obtain ⟨t, ht⟩ := h x (mem_projM.2 ⟨hx, f, hf', h2⟩)
  exact ⟨t, isTrans_mem_Vs hδ ht.1.1 (prod_mem_Vs hδ hωV hσV), ht.1,
    (towIn_iff hδ hκ hω hx (ht.1.isFn.isFunc fun n hn => hσ _ (ht.1.app_mem hn))).2 ht.2⟩

/-- A set with the property `WitIn` has towers for all `x ∈ p[T]`. -/
theorem WitIn.exists_cTw (h : WitIn (meas κ κ) (Vs δ) T omega σ) (hδ : IsLim δ)
    (hs : SmallCard δ) (hκ : κ ∈ δ) (hω : omega ∈ κ) (hx : x ∈ projM T omega δ) :
    ∃ t, CTw κ T σ x t := by
  have hωδ := hδ.1.1 _ hκ _ hω
  have hωV := ord_mem_Vs hδ hωδ
  obtain ⟨hx, f, hf, h1⟩ := mem_projM.1 hx
  obtain ⟨β, hβ, h2⟩ := hs.bounded hs.omega_lt (F := app f) (by prove_def) fun n hn => hf.app_mem hn
  have hfV : f ∈ Vs δ := isTrans_mem_Vs hδ (hf.isFn.isFunc h2 : IsFunc f omega β).1
    (prod_mem_Vs hδ hωV (ord_mem_Vs hδ hβ))
  have hxV : x ∈ Vs δ := isTrans_mem_Vs hδ hx.1 (prod_mem_Vs hδ hωV hωV)
  obtain ⟨t, -, ht, h3⟩ := h.2.2 x hxV f hfV hx hf.isFn fun n hn =>
    ⟨rst x n, isTrans_mem_Vs hδ (fun p hp => rst_subset p hp) hxV, rst f n,
      isTrans_mem_Vs hδ (fun p hp => rst_subset p hp) hfV, h1 n hn,
      ⟨hx.isFn.rst (mem_omega_subset hn), fun p hp => rst_subset p hp⟩,
      hf.isFn.rst (mem_omega_subset hn), fun p hp => rst_subset p hp⟩
  exact ⟨t, ht, (towIn_iff hδ hκ hω hx (ht.isFn.isFunc fun n hn => h.1 _ (ht.app_mem hn))).1 h3⟩

/-- **The measures in an elementary submodel.** Let `X` be an elementary submodel of `V_θ` that
contains `κ`, `δ` and `T`. If some countable set of `κ`-additive measures has towers for all
`x ∈ p[T]`, then `X` has such a set as an element and as a subset. -/
theorem IsElemSub.exists_witness {X θ : V} (h : IsElemSub X θ) (hθ : IsLim θ) (hδθ : δ ∈ θ)
    (hδ : IsLim δ) (hs : SmallCard δ) (hκ : κ ∈ δ) (hω : omega ∈ κ) (hT : IsTr omega δ T)
    (hκX : κ ∈ X) (hδX : δ ∈ X) (hTX : T ∈ X) (hσ : σ ⊆ meas κ κ) (hσω : σ ≼ᶜ omega)
    (h1 : ∀ x, x ∈ projM T omega δ → ∃ t, CTw κ T σ x t) :
    ∃ σ₀, σ₀ ∈ X ∧ σ₀ ⊆ X ∧ σ₀ ⊆ meas κ κ ∧ σ₀ ≼ᶜ omega ∧
      ∀ x, x ∈ projM T omega δ → ∃ t, CTw κ T σ₀ x t := by
  have hωθ := hθ.1.1 _ hδθ _ (hδ.1.1 _ hκ _ hω)
  obtain ⟨h2, h3⟩ := witIn_of hδ hκ hω hT hσ hσω h1
  obtain ⟨σ₀, h4, h5⟩ := h.exists_forall₄ hθ D0.witIn (h.meas_mem hθ hδ hδθ hδX hκ hω hκX)
    (h.Vs_mem hθ hδ hδθ hδX) hTX (h.omega_mem hθ hωθ hδX)
    ⟨σ, isTrans_Vs hθ.1 _ (Vs_mem_Vs hθ hδθ) _ h2, fun _ _ => h3⟩
  have h6 : WitIn (meas κ κ) (Vs δ) T omega σ₀ := h5 ∅ (ord_mem_Vs hθ (empty_mem_lim hθ))
  have h7 : σ₀ ≼ᶜ omega := by
    obtain ⟨-, ⟨g, -, hg, hinj⟩, -⟩ := h6
    exact ⟨g, hg, fun a b ha hb h8 => hinj a ha b hb _ (hg.app_mem ha) rfl h8⟩
  exact ⟨σ₀, h4, h.subset_of_countable hθ hωθ h4 h7, h6.1, h7,
    fun x hx => h6.exists_cTw hδ hs hκ hω hx⟩

end Witness

/-! ### The tree on `ω × δ` -/

section Id

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' α κ T U Z' : V}

theorem WT.cmp_id {X u : V} (hu : u ∈ FinSeq X) : cmp (lam X fun x => x) u = u :=
  have h := isFunc_of_mem_FinSeq hu
  (isFn_cmpS h).ext h.isFn fun i hi => by rw [app_cmp_of_isFunc h hi, app_lam (h.app_mem hi)]

/-- For a tree on `α × δ` the reduction by the identity maps is the tree itself. -/
theorem preT_id (hT : IsTr α δ T) :
    preT α δ (lam α fun x => x) (lam δ fun x => x) T = T := by
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · unfold preT at hz
    obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    have h1 := (opair_mem_preT.1 hz).2.2
    rwa [WT.cmp_id hs, WT.cmp_id ht] at h1
  · obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 z hz
    have hs' := mem_FinSeq.2 ⟨n, hn, hs⟩
    have ht' := mem_FinSeq.2 ⟨n, hn, ht⟩
    exact opair_mem_preT.2 ⟨⟨hs', ht'⟩, hs.dom_eq.trans ht.dom_eq.symm, by
      rwa [WT.cmp_id hs', WT.cmp_id ht']⟩

/-- The data for a tree `T` on `ω × δ` and a `T`-reflecting cardinal `κ`. -/
theorem woodinData_id [Countable V] (hδ : IsWoodin δ) (hδ' : IsPlus δ δ')
    (h : AbsCompl δ' omega δ Z' T U) (hκ : κ ∈ δ)
    (hr : ∀ l, l ∈ δ → ∃ μ N j, StrongEmb T κ l μ N j) :
    WoodinData δ omega omega δ Z' T U (lam omega fun x => x) (lam δ fun x => x) κ := by
  have hl : IsLim δ := hδ.hasStrongEmb.1.1.1
  obtain ⟨_, _, _, hj⟩ := hr κ hκ
  refine woodinData_of hδ.hasStrongEmb hδ' h (fun n hn => by rwa [app_lam hn])
    (fun n hn => by rwa [app_lam hn]) (fun J x hx => ?_) hκ hj.omega_sub (by rwa [preT_id h.left])
  obtain ⟨hx, f, hf, h1⟩ := mem_projM.1 hx
  refine ⟨f, hf, fun n hn => ?_⟩
  have hr := hf.rst (mem_omega_subset hn)
  rw [show cmp (J.chkEmb (lam δ fun x => x)) (rst f n) = rst f n from
    (isFn_cmpS hr).ext hr.isFn fun k hk => by
      rw [app_cmp_of_isFunc hr hk]
      obtain ⟨z, hz, h4⟩ := J.chkEmb.mem_map.1 (hr.app_mem hk)
      rw [h4, ← J.chkEmb.map_app, app_lam hz] ]
  exact h1 n hn

end Id

end DerivedModel
