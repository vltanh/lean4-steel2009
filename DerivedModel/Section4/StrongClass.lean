module

public import DerivedModel.Section3.ClosureComb
public import DerivedModel.Section4.StrongLift
public import DerivedModel.Section4.StrongPairs

/-!
# Trees for sets of reals that are defined in the same way in all models

* `RSet`: a set of reals of each model, such that isomorphic sets of reals give the same set. The
  operations `RSet.compl`, `RSet.inter`, `RSet.cps` (the preimage under a map `x ↦ x ∘ a`) and
  `RSet.ex` (the real quantifier `∃^ℝ`).
* `TrPair D η Y Z T U`: the trees `T` and `U` project to the set `D` and to its complement in all
  extensions by forcing notions of size less than `η`.
* `HasTr D V`: there are such trees in `V` for every ordinal `η`. The property is closed under
  complements, intersections and preimages (`HasTr.compl`, `HasTr.inter`, `HasTr.cps`), and it goes
  to the generic extensions and to isomorphic models (`HasTr.ext`, `HasTr.iso`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Uniform sets of reals -/

/-- A set of reals in each model. If all reals of `B` are in the range of an end embedding of `A` in
`B`, then the set of `A` is mapped to the set of `B`. -/
structure RSet where
  /-- The set in the model `M`. -/
  S : ∀ M : ZModel.{u}, M
  sub : ∀ M, S M ⊆ Rl M
  inv : ∀ {A B : ZModel.{u}} (E : EndEmb A B), (∀ x, x ∈ Rl (B : Type u) → ∃ a, E a = x) →
    E (S A) = S B

/-- A function from `ω` to `ω` that is defined in the same way in all models. -/
structure DMap where
  /-- The function in the model `M`. -/
  a : ∀ M : ZModel.{u}, M
  isFunc : ∀ M, IsFunc (a M) omega omega
  map : ∀ {A B : ZModel.{u}} (E : EndEmb A B), E (a A) = a B

section Ops

variable {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B]

theorem map_Rl_of (E : EndEmb A B) (hE : ∀ x, x ∈ Rl B → ∃ a, E a = x) : E (Rl A) = Rl B :=
  E.eq_of fun u => by
    constructor
    · intro hu
      obtain ⟨a, rfl⟩ := hE u hu
      exact ⟨a, E.mem_Rl_iff.1 hu, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact E.mem_Rl_iff.2 ha

namespace RSet

/-- The complement. -/
noncomputable def compl (D : RSet.{u}) : RSet.{u} where
  S M := Rl M \ D.S M
  sub _ _ h := (mem_sdiff.1 h).1
  inv E hE := by rw [E.map_sdiff, map_Rl_of E hE, D.inv E hE]

/-- The intersection. -/
noncomputable def inter (D D' : RSet.{u}) : RSet.{u} where
  S M := D.S M ∩ D'.S M
  sub M _ h := D.sub M _ (mem_inter.1 h).1
  inv E hE := by rw [E.map_inter, D.inv E hE, D'.inv E hE]

/-- The set of the reals `x` with `x ∘ a` in `D`. -/
noncomputable def cps (D : RSet.{u}) (a : DMap.{u}) : RSet.{u} where
  S M := sep (Rl M) fun x => DerivedModel.cps x (a.a M) ∈ D.S M
  sub _ _ h := ((mem_sep).1 h).1
  inv {A B} E hE := by
    rw [E.map_sep (P' := fun x => DerivedModel.cps x (a.a B) ∈ D.S B) fun x _ => ?_, map_Rl_of E hE]
    rw [← a.map E, ← map_cps, ← D.inv E hE, E.mem_iff]

/-- The real quantifier. -/
noncomputable def ex (D : RSet.{u}) : RSet.{u} where
  S M := exRl (D.S M)
  sub _ _ h := ((mem_sep).1 h).1
  inv {A B} E hE := by
    rw [exRl, exRl, E.map_sep (P' := fun x => ∃ y, y ∈ Rl (B : Type u) ∧ jn x y ∈ D.S B)
      fun x hx => ?_, map_Rl_of E hE]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨y, rfl⟩ := hE y hy
      have hy := E.mem_Rl_iff.1 hy
      exact ⟨y, hy, by rwa [← D.inv E hE, ← E.map_jn hx hy, E.mem_iff] at h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨E y, E.mem_Rl_iff.2 hy, by rwa [← D.inv E hE, ← E.map_jn hx hy, E.mem_iff]⟩

theorem ext' {D D' : RSet.{u}} (h : ∀ M, D.S M = D'.S M) : D = D' := by
  obtain ⟨S, _, _⟩ := D
  obtain ⟨S', _, _⟩ := D'
  obtain rfl : S = S' := funext h
  rfl

end RSet

end Ops

/-! ### Pairs of trees -/

section Pairs

variable {V : Type u} [L.Structure V] [IsZFC V] {η η' Y Z T U l : V} {D D' : RSet.{u}}

/-- The trees `T` and `U` project to the set `D` and to its complement in all extensions by forcing
notions of size less than `η`. -/
structure TrPair (D : RSet.{u}) (η Y Z T U : V) : Prop where
  left : IsTreeOn T Y
  right : IsTreeOn U Z
  gen : ∀ ℙ : ForcingNotion V, SizeLt ℙ.P η → ∀ G : Generic ℙ,
    proj (G.chkEmb T) (G.chkEmb Y) = D.S ⟨G.Ext⟩ ∧
      proj (G.chkEmb U) (G.chkEmb Z) = Rl G.Ext \ D.S ⟨G.Ext⟩

variable (V) in
/-- For every ordinal `η` there is a pair of trees for the set `D` and the extensions by forcing
notions of size less than `η`. -/
def HasTr (D : RSet.{u}) : Prop := ∀ η : V, IsOrd η → ∃ Y Z T U, TrPair D η Y Z T U

theorem TrPair.mono (h : TrPair D η Y Z T U) (hη : η' ⊆ η) : TrPair D η' Y Z T U :=
  ⟨h.left, h.right, fun ℙ ⟨α, hα, h1⟩ G => h.gen ℙ ⟨α, hη α hα, h1⟩ G⟩

theorem TrPair.absCompl (h : TrPair D η Y Z T U) : AbsCompl η omega Y Z T U :=
  ⟨h.left, h.right, fun ℙ hℙ G => by
    obtain ⟨h1, h2⟩ := h.gen ℙ hℙ G
    rw [G.chkEmb.map_omega, projM_omega, projM_omega, h1, h2, show funcs omega omega = Rl G.Ext from
      SetModel.ext fun x => by rw [mem_funcs, mem_Rl], sdiff_sdiff_of_subset (D.sub ⟨G.Ext⟩)]⟩

theorem TrPair.compl (h : TrPair D η Y Z T U) : TrPair D.compl η Z Y U T :=
  ⟨h.right, h.left, fun ℙ hℙ G => by
    obtain ⟨h1, h2⟩ := h.gen ℙ hℙ G
    exact ⟨h2, by rw [h1]; exact (sdiff_sdiff_of_subset (D.sub ⟨G.Ext⟩)).symm⟩⟩

theorem HasTr.compl (h : HasTr V D) : HasTr V D.compl := fun η hη =>
  let ⟨Y, Z, T, U, h1⟩ := h η hη
  ⟨Z, Y, U, T, h1.compl⟩

theorem mem_proj_comb {a₁ a₂ Y₁ Y₂ T₁ T₂ : V} (ha₁ : IsFunc a₁ omega omega)
    (ha₂ : IsFunc a₂ omega omega) {B : Type u} [L.Structure B] [IsZF B] (e : EndEmb V B) {x : B} :
    x ∈ proj (e (comb a₁ Y₁ T₁ a₂ Y₂ T₂)) (e (prod Y₁ Y₂)) ↔ x ∈ Rl B ∧
      cps x (e a₁) ∈ proj (e T₁) (e Y₁) ∧ cps x (e a₂) ∈ proj (e T₂) (e Y₂) := by
  rw [map_comb, e.map_prod, ← projM_omega, ← projM_omega, ← projM_omega,
    mem_projM_comb (e.isReal_iff.2 ha₁) (e.isReal_iff.2 ha₂), mem_Rl]

theorem TrPair.cps (h : TrPair D η Y Z T U) (a : DMap.{u}) : TrPair (D.cps a) η (prod Y Y) (prod Z Z)
    (comb (a.a ⟨V⟩) Y T (a.a ⟨V⟩) Y T) (comb (a.a ⟨V⟩) Z U (a.a ⟨V⟩) Z U) := by
  have ha := a.isFunc ⟨V⟩
  refine ⟨isTr_comb, isTr_comb, fun ℙ hℙ G => ?_⟩
  obtain ⟨h1, h2⟩ := h.gen ℙ hℙ G
  have h3 : G.chkEmb (a.a ⟨V⟩) = a.a ⟨G.Ext⟩ := a.map (A := ⟨V⟩) (B := ⟨G.Ext⟩) G.chkEmb
  have h4 : ∀ x : G.Ext, x ∈ Rl G.Ext → DerivedModel.cps x (a.a ⟨G.Ext⟩) ∈ Rl G.Ext := fun x hx =>
    mem_Rl.2 (isFunc_cps (mem_Rl.1 hx) (a.isFunc ⟨G.Ext⟩))
  constructor <;> refine SetModel.ext fun x => ?_
  · rw [mem_proj_comb ha ha, h1, h3, and_self, show (D.cps a).S ⟨G.Ext⟩ = sep (Rl G.Ext) fun x =>
      DerivedModel.cps x (a.a ⟨G.Ext⟩) ∈ D.S ⟨G.Ext⟩ from rfl, mem_sep]
  · rw [mem_proj_comb ha ha, h2, h3, and_self, mem_sdiff, mem_sdiff]
    refine and_congr_right fun hx => ?_
    rw [and_iff_right (h4 x hx), show (D.cps a).S ⟨G.Ext⟩ = sep (Rl G.Ext) fun x =>
      DerivedModel.cps x (a.a ⟨G.Ext⟩) ∈ D.S ⟨G.Ext⟩ from rfl, mem_sep, and_iff_right hx]

theorem HasTr.cps (h : HasTr V D) (a : DMap.{u}) : HasTr V (D.cps a) := fun η hη =>
  let ⟨_, _, _, _, h1⟩ := h η hη
  ⟨_, _, _, _, h1.cps a⟩

/-- The identity function on `ω`. -/
noncomputable def DMap.id : DMap.{u} where
  a _ := lam omega fun k => k
  isFunc _ := (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hk
  map E := by rw [E.map_lam (F' := fun k => k) fun _ _ => rfl, E.map_omega]

theorem cps_id {B : Type u} [L.Structure B] [IsZF B] {x : B} (hx : x ∈ Rl B) :
    cps x (DMap.id.a ⟨B⟩) = x :=
  (isFunc_cps (mem_Rl.1 hx) (DMap.id.isFunc ⟨B⟩)).ext (mem_Rl.1 hx) fun k hk => by
    rw [app_cps hk, show app (DMap.id.a ⟨B⟩) k = k from app_lam (F := fun k => k) hk]

theorem TrPair.inter {Y' Z' T' U' : V} (h : TrPair D η Y Z T U) (h' : TrPair D' η Y' Z' T' U') :
    TrPair (D.inter D') η (prod Y Y') (prod omega (Z ∪ Z'))
      (comb (DMap.id.a ⟨V⟩) Y T (DMap.id.a ⟨V⟩) Y' T') (unionTree U U' Z Z') := by
  have ha := DMap.id.{u}.isFunc ⟨V⟩
  refine ⟨isTr_comb, isTreeOn_unionTree _ _ _ _, fun ℙ hℙ G => ?_⟩
  obtain ⟨h1, h2⟩ := h.gen ℙ hℙ G
  obtain ⟨h1', h2'⟩ := h'.gen ℙ hℙ G
  have h3 : G.chkEmb (DMap.id.a ⟨V⟩) = DMap.id.a ⟨G.Ext⟩ :=
    DMap.id.map (A := ⟨V⟩) (B := ⟨G.Ext⟩) G.chkEmb
  constructor
  · refine SetModel.ext fun x => ?_
    rw [mem_proj_comb ha ha, h1, h1', h3]
    constructor
    · rintro ⟨hx, h4, h5⟩
      rw [cps_id hx] at h4 h5
      exact mem_inter.2 ⟨h4, h5⟩
    · intro hx
      obtain ⟨h4, h5⟩ := mem_inter.1 hx
      have hx := D.sub _ _ h4
      rw [cps_id hx]
      exact ⟨hx, h4, h5⟩
  · rw [G.chkEmb.proj_unionTree h.right h'.right, h2, h2']
    refine SetModel.ext fun x => ?_
    rw [mem_union, mem_sdiff, mem_sdiff, mem_sdiff, show (D.inter D').S ⟨G.Ext⟩ =
      D.S ⟨G.Ext⟩ ∩ D'.S ⟨G.Ext⟩ from rfl, mem_inter]
    tauto

theorem HasTr.inter (h : HasTr V D) (h' : HasTr V D') : HasTr V (D.inter D') := fun η hη =>
  let ⟨_, _, _, _, h1⟩ := h η hη
  let ⟨_, _, _, _, h2⟩ := h' η hη
  ⟨_, _, _, _, h1.inter h2⟩

/-! ### Changes of the model -/

/-- A set belongs to `V_l` for a limit ordinal `l` above a given ordinal. -/
theorem exists_isLim_mem (x : V) {α : V} (hα : IsOrd α) :
    ∃ l : V, IsLim l ∧ omega ∈ l ∧ α ∈ l ∧ x ∈ Vs l := by
  obtain ⟨β, hβ, h⟩ : ∃ β, IsOrd β ∧ x ∈ Vs β :=
    let ⟨β, hβ, h⟩ := exists_Vs_bound ![x]
    ⟨β, hβ, h 0⟩
  obtain ⟨l, hl, h1, -⟩ := exists_add_omega ((hβ.union hα).union isOrd_omega)
  have h2 : ∀ {γ}, IsOrd γ → γ ⊆ (β ∪ α) ∪ omega → γ ∈ l := fun hγ h2 =>
    (((hγ.subset_iff ((hβ.union hα).union isOrd_omega)).1 h2).elim (fun h3 => hl.1.trans h3 h1)
      fun h3 => h3 ▸ h1)
  have h3 : β ∈ l := h2 hβ fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))
  exact ⟨l, hl, h2 isOrd_omega fun z hz => mem_union.2 (.inr hz),
    h2 hα fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))),
    Vs_mono hβ hl.1 (hl.1.1 _ h3) _ h⟩

/-- There is a cardinal greater than the sizes of the elements of `V_l`. -/
theorem exists_sizeLt_Vs {l : V} (hl : IsLim l) : ∃ η, IsOrd η ∧ l ⊆ η ∧
    ∀ X, X ∈ Vs l → SizeLt X η := by
  obtain ⟨η, hη, h⟩ := exists_hartogs (Vs l)
  obtain ⟨γ, hγ, h1, h2⟩ := exists_card (Vs l)
  have h3 : γ ∈ η := (h γ).2 ⟨hγ.1, h2⟩
  refine ⟨η, hη.1, fun α hα => (h α).2 ⟨hl.1.mem hα, leC_of_subset fun β hβ =>
    ord_mem_Vs hl (hl.1.trans hβ hα)⟩, fun X hX => ⟨γ, h3, (leC_of_subset fun z hz =>
      isTrans_Vs hl.1 _ hX _ hz).trans h1⟩⟩

theorem TrPair.ext [Countable V] {ζ : V} (h1 : TrPair D ζ Y Z T U) (hl : IsLim l)
    (hsz : ∀ X, X ∈ Vs l → SizeLt X ζ) {ℚ : ForcingNotion V} (hQ : ℚ.P ∈ Vs l) (G : Generic ℚ) :
    TrPair D (G.chkEmb l) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T) (G.chkEmb U) := by
  refine ⟨G.chkEmb.isTreeOn h1.left, G.chkEmb.isTreeOn h1.right, fun 𝕊 h𝕊 H => ?_⟩
  obtain ⟨ℙ, hP, hR, h2⟩ := G.exists_iteration_small hl hQ h𝕊
  obtain ⟨K, E, hE1, hE2⟩ := h2 H
  obtain ⟨h3, h4⟩ := h1.gen ℙ (hsz _ hP) K
  have h5 : E (D.S ⟨H.Ext⟩) = D.S ⟨K.Ext⟩ :=
    D.inv (A := ⟨H.Ext⟩) (B := ⟨K.Ext⟩) E fun x _ => hE2 x
  have h6 : E (Rl H.Ext) = Rl K.Ext := map_Rl_of E fun x _ => hE2 x
  constructor <;> refine SetModel.ext fun x => ?_
  · rw [← E.mem_proj_iff (H.chkEmb.isTreeOn (G.chkEmb.isTreeOn h1.left)), hE1, hE1, h3, ← h5,
      E.mem_iff]
  · rw [← E.mem_proj_iff (H.chkEmb.isTreeOn (G.chkEmb.isTreeOn h1.right)), hE1, hE1, h4, ← h5, ← h6,
      ← E.map_sdiff, E.mem_iff]

/-- **Generic extensions.** The pairs of trees of `V` are pairs of trees of `V[G]`. -/
theorem HasTr.ext [Countable V] (h : HasTr V D) {ℚ : ForcingNotion V} (G : Generic ℚ) :
    HasTr G.Ext D := fun η hη => by
  obtain ⟨η, rfl⟩ := G.exists_eq_chk_of_isOrd hη
  obtain ⟨l, hl, hω, hηl, hQ⟩ := exists_isLim_mem ℚ.P (G.chkEmb.isOrd_iff.1 hη)
  obtain ⟨ζ, hζ, -, hsz⟩ := exists_sizeLt_Vs hl
  obtain ⟨Y, Z, T, U, h1⟩ := h ζ hζ
  exact ⟨_, _, _, _, (h1.ext hl hsz hQ G).mono (G.chkEmb.subset_iff.2 (hl.1.1 _ hηl))⟩

/-- **Isomorphic models.** -/
theorem HasTr.iso {B : Type u} [L.Structure B] [IsZFC B] (h : HasTr V D) (E : EndEmb V B)
    (hE : Function.Surjective E) : HasTr B D := fun η hη => by
  obtain ⟨η, rfl⟩ := hE η
  obtain ⟨Y, Z, T, U, h1⟩ := h η (E.isOrd_iff.1 hη)
  refine ⟨E Y, E Z, E T, E U, E.isTreeOn h1.left, E.isTreeOn h1.right, fun 𝕊 h𝕊 H => ?_⟩
  obtain ⟨𝕊, rfl⟩ := Generic.exists_mapF E 𝕊 (hE _) (hE _)
  obtain ⟨F, hF1, hF2⟩ := H.exists_pullExt E
  have hF : Function.Surjective F := by
    refine Generic.surjective_of F (fun x => ?_) ?_
    · obtain ⟨x, rfl⟩ := hE x
      exact ⟨_, hF2 x⟩
    · obtain ⟨g, hg⟩ := hE (genN (E.mapF 𝕊).P)
      exact ⟨_, (hF1 g).trans (congrArg H.val hg)⟩
  have h𝕊' : SizeLt 𝕊.P η := by
    obtain ⟨α, hα, f, hf⟩ := h𝕊
    obtain ⟨α, hα', rfl⟩ := E.mem_map.1 hα
    obtain ⟨f, rfl⟩ := hE f
    exact ⟨α, hα', f, E.isInj_iff.1 hf⟩
  obtain ⟨h3, h4⟩ := h1.gen 𝕊 h𝕊' (H.pull E)
  have h5 : F (D.S ⟨(H.pull E).Ext⟩) = D.S ⟨H.Ext⟩ :=
    D.inv (A := ⟨(H.pull E).Ext⟩) (B := ⟨H.Ext⟩) F fun x _ => hF x
  have h6 : F (Rl (H.pull E).Ext) = Rl H.Ext := map_Rl_of F fun x _ => hF x
  constructor <;> refine SetModel.ext fun x => ?_ <;> obtain ⟨x, rfl⟩ := hF x
  · rw [← hF2, ← hF2, F.mem_proj_iff ((H.pull E).chkEmb.isTreeOn h1.left), h3, ← h5, F.mem_iff]
  · rw [← hF2, ← hF2, F.mem_proj_iff ((H.pull E).chkEmb.isTreeOn h1.right), h4, ← h5, ← h6,
      ← F.map_sdiff, F.mem_iff]

/-! ### Strong cardinals -/

/-- The cardinal `κ` is `l`-strong for arbitrarily large limit ordinals `l`. -/
def IsStrongEmb (κ : V) : Prop := ∀ α, IsOrd α → ∃ l, α ∈ l ∧ IsLim l ∧ ∃ (W : Type u)
  (_ : L.Structure W) (_ : IsZFC W) (i : EndEmb W V) (J : V ↪ₑ[L] W), StrongAt κ l i J

theorem IsStrongEmb.exists_strongAt {κ : V} (h : IsStrongEmb κ) (hκ : IsOrd κ) {α : V} (hα : IsOrd α) :
    ∃ μ, α ∈ μ ∧ κ ∈ μ ∧ SmallCard μ ∧ ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W)
      (i : EndEmb W V) (J : V ↪ₑ[L] W), StrongAt κ μ i J := by
  obtain ⟨μ, hμ, h1⟩ := exists_smallCard_mem (hα.union hκ)
  obtain ⟨l, hμl, hl, W, hW, hW', i, J, hJ⟩ := h μ hμ.isOrd
  have hlt : ∀ {γ}, IsOrd γ → γ ⊆ α ∪ κ → γ ∈ μ := fun hγ h2 =>
    ((hγ.subset_iff (hα.union hκ)).1 h2).elim (fun h3 => hμ.isOrd.trans h3 h1) fun h3 => h3 ▸ h1
  exact ⟨μ, hlt hα fun z hz => mem_union.2 (.inl hz), hlt hκ fun z hz => mem_union.2 (.inr hz), hμ,
    W, hW, hW', i, J, hJ.mono hl.1 hμl⟩

theorem IsStrongEmb.isInacc {κ : V} (h : IsStrongEmb κ) (hκ : IsOrd κ) : IsInacc κ := by
  obtain ⟨μ, -, -, -, W, _, _, i, J, hJ⟩ := h.exists_strongAt hκ hκ
  exact hJ.isInacc

/-- A strong cardinal is strong in the extensions by the forcing notions in `V_κ`. -/
theorem IsStrongEmb.ext {κ : V} (h : IsStrongEmb κ) (hκ : IsOrd κ) {ℚ : ForcingNotion V} (hP : ℚ.P ∈ Vs κ)
    (hR : ℚ.R ∈ Vs κ) (G : Generic ℚ) : IsStrongEmb (G.chkEmb κ) := fun α hα => by
  obtain ⟨α, rfl⟩ := G.exists_eq_chk_of_isOrd hα
  obtain ⟨μ, hαμ, hκμ, hμ, W, _, _, i, J, hJ⟩ := h.exists_strongAt hκ (G.chkEmb.isOrd_iff.1 hα)
  exact ⟨G.chkEmb μ, G.chkEmb.mem_iff.2 hαμ, G.chkEmb.isLim_iff.2 hμ.1.1,
    hJ.exists_lift hμ.1 hκμ hP hR G⟩

/-- **The step of Corollary 4.7.** If `κ` is strong and there are trees for `D` in `V`, then there
are trees for `∃^ℝ D` in the extensions `V[G]` in which `P(P(κ))` is countable. -/
theorem HasTr.ex [Countable V] (h : HasTr V D) {κ : V} (hκ : IsStrongEmb κ) (hκO : IsOrd κ)
    {ℚ : ForcingNotion V} (G : Generic ℚ) (hc : G.chkEmb (power (power κ)) ≼ᶜ omega) :
    HasTr G.Ext D.ex := fun η hη => by
  obtain ⟨η, rfl⟩ := G.exists_eq_chk_of_isOrd hη
  obtain ⟨l₀, hl₀, -, hηl, hQ₀⟩ := exists_isLim_mem ℚ.P ((G.chkEmb.isOrd_iff.1 hη).union hκO)
  obtain ⟨l, hl₀l, hl, W, _, _, i, J, hJ⟩ := hκ l₀ hl₀.1
  have hηκ : η ∪ κ ∈ l := hl.1.trans hηl hl₀l
  have hlt : ∀ {γ}, IsOrd γ → γ ⊆ η ∪ κ → γ ∈ l := fun hγ h2 =>
    ((hγ.subset_iff ((G.chkEmb.isOrd_iff.1 hη).union hκO)).1 h2).elim
      (fun h3 => hl.1.trans h3 hηκ) fun h3 => h3 ▸ hηκ
  have hκl : κ ∈ l := hlt hκO fun z hz => mem_union.2 (.inr hz)
  have hηl : η ∈ l := hlt (G.chkEmb.isOrd_iff.1 hη) fun z hz => mem_union.2 (.inl hz)
  have hQ : ℚ.P ∈ Vs l := Vs_mono hl₀.1 hl.1 (hl.1.1 _ hl₀l) _ hQ₀
  obtain ⟨ζ, hζ, hlζ, hsz⟩ := exists_sizeLt_Vs hl
  obtain ⟨Y, Z, T, U, h1⟩ := h ζ hζ
  have h2 := h1.ext hl hsz hQ G
  obtain ⟨θ, R, h3⟩ := hJ.exists_exTree_compl hl hκl (fun z hz => hlζ z (hl.1.1 _ hκl z hz)) hsz hQ G
    hc h1.absCompl
  refine ⟨_, _, _, _, TrPair.mono (η := G.chkEmb l) ⟨h3.left, h3.right, fun 𝕊 h𝕊 H => ?_⟩
    (G.chkEmb.subset_iff.2 (hl.1.1 _ hηl))⟩
  have h4 : proj (H.chkEmb (G.chkEmb (exTree T Y))) (H.chkEmb (G.chkEmb (prod omega Y))) =
      D.ex.S ⟨H.Ext⟩ := SetModel.ext fun x => by
    refine ((H.chkEmb.comp G.chkEmb).mem_proj_exTree h1.left).trans ?_
    rw [show (H.chkEmb.comp G.chkEmb) T = H.chkEmb (G.chkEmb T) from rfl,
      show (H.chkEmb.comp G.chkEmb) Y = H.chkEmb (G.chkEmb Y) from rfl, (h2.gen 𝕊 h𝕊 H).1,
      show D.ex.S ⟨H.Ext⟩ = exRl (D.S ⟨H.Ext⟩) from rfl, exRl, mem_sep]
  have h5 := h3.symm.generic 𝕊 h𝕊 H
  rw [H.chkEmb.map_omega, projM_omega, projM_omega, h4, show funcs omega omega = Rl H.Ext from
    SetModel.ext fun x => by rw [mem_funcs, mem_Rl] ] at h5
  exact ⟨h4, h5⟩

end Pairs

end DerivedModel
