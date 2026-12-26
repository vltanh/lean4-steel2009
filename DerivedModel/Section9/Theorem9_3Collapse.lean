module

public import DerivedModel.Section5.TreeProductionNormal
public import DerivedModel.Section7.HomstarScales
public import DerivedModel.Section7.Lemma7_4
public import DerivedModel.Section7.Lemma7_4Compare
public import DerivedModel.Section8.Lemma8_2Formulas
public import DerivedModel.Section8.Theorem8_1Level
public import DerivedModel.Section9.Theorem9_3Uniform

/-!
# The statement about the collapse in the proof of Theorem 9.3

In the proof of Theorem 9.3 of J. R. Steel, *The derived model theorem*, a model `M[g][h]` satisfies
"`p[j(T)] ∩ ℝ* = {x | ∃ B ∈ L(ℝ*, Hom*) (HC*, ∈, B) ⊨ φ[x]}`", and "this statement is phrased as a
statement about the collapse up to `λ`". This file has that statement for a countable model of ZFC,
with a tree `S` for the set `A` (`CollapseEq`), and its properties.

* `lemma7_4_real`: Lemma 7.4 with a real parameter.
* `ProjEq φ R H Y S γ T`: the equation for the sets `R` and `H` in place of `ℝ*` and `Hom*`.
* `CollapseEq φ l Y S γ T`: the equation holds in the extensions by `Col(ω, <l)`.
* `CollapseEq.map`: elementary embeddings preserve the statement, because one formula defines it in
  all models (`exists_up_collapseEq`).
* `CollapseEq.ext`: the statement passes to small extensions.
* `IsRestr.collapseEq`: the equation in `V[G]` for trees of `V[G ↾ α]` gives the statement over
  `V[G ↾ α]`.
* `CollapseEq.mem_proj_iff`: by Lemmas 7.4 and 7.3 the witnesses can be taken in `Hom_{<l}` of the
  ground model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Lemma 7.4 with a real parameter -/

section RealParameter

/-- A formula at a real `x` as a sentence. The set `{x}` is a section of the first predicate. -/
theorem exists_sentence_sections (φ : (LP 2).BoundedFormula Empty 1) : ∃ χ : (LP 2).BoundedFormula Empty 0,
    ∀ {W : Type u} [L.Structure W] [IsZF W] {E D B x : W}, secR E (num 0) = D → secR E (num 1) = upair x x →
      (HCSat ![E, B] χ ![] ↔ HCSatR ![D, B] φ ![x]) := by
  obtain ⟨χ, hχ⟩ : HP.{u} fun M (E : Fin 2 → M) (_ : Fin 0 → HC M) => ∃ y : HC M,
      y.1 ∈ secR (E 0) (num 1) ∧ HCSat ![secR (E 0) (num 0), E 1] φ ![y] := by
    refine .ex (.and (.mem_secR 0 1 (Fin.last 0)) ?_)
    refine (HP.subst φ (fun M E => ![secR (E 0) (num 0), E 1]) fun i {m} j => ?_).congr
      fun M E c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))
    fin_cases i
    · exact .mem_secR 0 0 j
    · exact .pred 1 j
  refine ⟨χ, fun {W} _ _ {E D B x} h0 h1 => ?_⟩
  rw [← hχ ⟨W⟩ ![E, B] ![] ]
  change (∃ y : HC W, y.1 ∈ secR E (num 1) ∧ HCSat ![secR E (num 0), B] φ ![y]) ↔ _
  rw [h0, h1]
  constructor
  · rintro ⟨y, hy, h1⟩
    rw [mem_upair, or_self] at hy
    exact ⟨![y], fun i => by fin_cases i; exact hy, h1⟩
  · rintro ⟨c, hc, h1⟩
    refine ⟨c 0, by rw [mem_upair, or_self]; exact hc 0, ?_⟩
    rwa [show ![c 0] = c from funext fun i => by fin_cases i; rfl]

theorem hcSatR_real_iff {W : Type u} [L.Structure W] [IsZF W] {k : ℕ} {E : Fin k → W}
    {φ : (LP k).BoundedFormula Empty 1} {x : W} (hx : x ∈ Rl W) :
    HCSatR E φ ![x] ↔ HCSat E φ fun _ => ⟨x, isHC_of_real hx⟩ := by
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ⟨_, fun i => by fin_cases i; rfl, h⟩⟩
  rwa [show c = fun _ => ⟨x, isHC_of_real hx⟩ from funext fun i => by
    fin_cases i; exact Subtype.ext (hc 0)] at h

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {G : Generic (levyCol l)}
  {K : Generic (levyCol α)}

omit [Countable V] in
/-- Two sets in `Hom_{<l}` are sections of one. -/
theorem exists_sections_mem_HomLt (hl : IsLimWoodin l) {A C : V} (hA : A ∈ HomLt l omega) (hC : C ∈ HomLt l omega) :
    ∃ E, E ∈ HomLt l omega ∧ secR E (num 0) = A ∧ secR E (num 1) = C := by
  obtain ⟨F, hF, h2⟩ := exists_fn_of_unique (R := fun m g => (m = ∅ ∧ g = A) ∨ (m ≠ ∅ ∧ g = C))
    (omega : V) (fun m _ => (em (m = ∅)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩)
    (by rintro m - g g' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩) <;>
          first | rfl | exact (h h').elim | exact (h' h).elim)
  obtain ⟨E, hE, h3⟩ := exists_code_HomLt hl (hF.isFunc fun m hm => by
    rcases h2 m hm with ⟨-, h4⟩ | ⟨-, h4⟩ <;> rw [h4]
    exacts [hA, hC])
  have key : ∀ {n : ℕ} {D : V}, D ⊆ Rl V → app F (num n) = D → secR E (num n) = D := fun {n D} hD h =>
    SetModel.ext fun x => by
      rw [secR, mem_sep]
      constructor
      · rintro ⟨hx, h4⟩
        exact h ▸ (h3 _ x (num_mem_omega n) hx).2 h4
      · exact fun hx => ⟨hD x hx, (h3 _ x (num_mem_omega n) (hD x hx)).1 (h.symm ▸ hx)⟩
  refine ⟨E, hE, key (HomLt.subset hA) ?_, key (HomLt.subset hC) ?_⟩
  · exact (h2 _ (num_mem_omega 0)).elim (fun h => h.2) fun h => (h.1 rfl).elim
  · exact (h2 _ (num_mem_omega 1)).elim (fun h => (succ_ne_empty _ h.1).elim) fun h => h.2

/-- For `A ∈ Hom_{<l}` of `V[G ↾ α]` the real `y` of `V[G ↾ α]` satisfies `φ` in `(HC, ∈, A, B)` if
and only if it does in `(HC*, ∈, A*, B*)`. This is Lemma 7.3. -/
theorem hcSatR_isStar_pair (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A B : K.Ext}
    {A' B' : DerivedM G} (hA : IsStar h A A') (hB : IsStar h B B') (φ : (LP 2).BoundedFormula Empty 1)
    {y : K.Ext} {z : DerivedM G} (hy : y ∈ Rl K.Ext) (hz : (z : G.Ext) = h.emb y) :
    HCSatR ![A, B] φ ![y] ↔ HCSatR ![A', B'] φ ![z] := by
  have hzR : z ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G z).2 (hz ▸ (h.emb_mem_Rstar hl.1.1 hα).2 hy)
  rw [hcSatR_real_iff hy, hcSatR_real_iff hzR]
  exact hcSat_isStar_pair hl hα h hA hB φ _ _ fun _ => hz

/-- **Lemma 7.4 with a real parameter.** Lemma 7.4 is stated for sentences, and the proof of Theorem
9.3 applies it to `φ[x]` for a real `x`. The real `x` of `V[G ↾ α]` is coded in the set `A`: the
sets `A` and `{x}` are sections of one set in `Hom_{<l}`. -/
theorem lemma7_4_real (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {A : K.Ext}
    (hA : A ∈ HomLt (K.chkEmb l) omega) {A' : DerivedM G} (hA' : IsStar h A A')
    (φ : (LP 2).BoundedFormula Empty 1) {x : K.Ext} (hx : x ∈ Rl K.Ext) {x' : DerivedM G}
    (hx' : (x' : G.Ext) = h.emb x) (hB : ∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSatR ![A', B] φ ![x']) :
    ∃ B, B ∈ HomLt (K.chkEmb l) (omega : K.Ext) ∧ HCSatR ![A, B] φ ![x] := by
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  obtain ⟨E, hE, h0, h1⟩ := exists_sections_mem_HomLt hlK hA (singleton_mem_HomLt hlK hx)
  obtain ⟨E', hE', hEs⟩ := exists_isStar hl hα h hE
  have hxR : x' ∈ Rl (DerivedM G) := (mem_Rl_derivedM_iff hl.1 G _).2 (hx' ▸ (h.emb_mem_Rstar hl.1.1 hα).2 hx)
  have hAR : A' ⊆ Rl (DerivedM G) :=
    subset_Rl_of_mem_Homstar hl ((mem_Homstar_iff_exists_isStar hl _).2 ⟨α, hα, K, h, A, hA, hA'⟩)
  -- the sections of `E*` are `A*` and `{x}`
  obtain ⟨ψ, hψ⟩ : HP.{u} fun M (E : Fin 2 → M) (c : Fin 1 → HC M) => ∀ y : HC M,
      (y.1 ∈ secR (E 1) (num 0) ↔ y.1 ∈ E 0) ∧ (y.1 ∈ secR (E 1) (num 1) ↔ y.1 = (c 0).1) :=
    .all (.and (.iff (.mem_secR 1 0 (Fin.last 1)) (.pred 0 (Fin.last 1)))
      (.iff (.mem_secR 1 1 (Fin.last 1)) (.eq (Fin.last 1) 0)))
  have h2 := (hψ ⟨DerivedM G⟩ ![A', E'] fun _ => ⟨x', isHC_of_real hxR⟩).2 ((hcSat_isStar_pair hl hα h hA' hEs ψ
    (fun _ => ⟨x, isHC_of_real hx⟩) _ fun _ => hx').1 ((hψ ⟨K.Ext⟩ ![A, E] _).1 fun y => by
      change (y.1 ∈ secR E (num 0) ↔ y.1 ∈ A) ∧ (y.1 ∈ secR E (num 1) ↔ y.1 = x)
      rw [h0, h1, mem_upair, or_self]; exact ⟨Iff.rfl, Iff.rfl⟩))
  have h3 : secR E' (num 0) = A' := SetModel.ext fun z =>
    ⟨fun hz => (h2 ⟨z, isHC_of_real ((mem_sep (by prove_def)).1 hz).1⟩).1.1 hz,
      fun hz => (h2 ⟨z, isHC_of_real (hAR z hz)⟩).1.2 hz⟩
  have h4 : secR E' (num 1) = upair x' x' := SetModel.ext fun z => by
    rw [mem_upair, or_self]
    exact ⟨fun hz => (h2 ⟨z, isHC_of_real ((mem_sep (by prove_def)).1 hz).1⟩).2.1 hz,
      fun hz => (h2 ⟨z, isHC_of_real (hz ▸ hxR)⟩).2.2 hz⟩
  obtain ⟨χ, hχ⟩ := exists_sentence_sections.{u} φ
  obtain ⟨B, hB, hφ⟩ := hB
  obtain ⟨D, hD, h5⟩ := lemma7_4 hl hα h hE hEs χ ⟨B, hB, (hχ h3 h4).2 hφ⟩
  exact ⟨D, hD, (hχ h0 h1).1 h5⟩

end RealParameter

/-! ### The statement -/

section Statement

/-- In a model with the reals `ℝ`, the set `A` of reals and the real `x`: there is a set `B` of
reals with `(HC, ∈, A, B) ⊨ φ[x]`. -/
def HasWitness (φ : (LP 2).BoundedFormula Empty 1) (M : ZModel.{u}) (c : Fin 2 → M) : Prop :=
  ∃ B, B ⊆ Rl M ∧ HCSatR ![c 0, B] φ ![c 1]

/-- The equation `p[T] ∩ R = {x ∈ R | ∃ B ∈ L(R, H) (HC, ∈, p[S] ∩ R, B) ⊨ φ[x]}`, for trees `T` on
`ω × γ` and `S` on `ω × Y`. The satisfaction is that of the model `L(R, H)`. -/
def ProjEq {U : Type u} [L.Structure U] [IsZF U] (φ : (LP 2).BoundedFormula Empty 1) (R H Y S γ T : U) : Prop :=
  ∀ x, x ∈ R → (x ∈ proj T γ ↔ relP (InL (opair R H)) (HasWitness φ) ![proj S Y ∩ R, x])

theorem UP.hasWitness (φ : (LP 2).BoundedFormula Empty 1) : UP.{u} (HasWitness φ) := by
  have h1 : UP.{u} fun M (c : Fin 3 → M) => HCSat' ![c 0, c 2] φ ![c 1] :=
    (UP.hcSat φ (A := ![fun M c => c 0, fun M c => c 2]) (x := ![fun M c => c 1])
      (Fin.forall_fin_two.2 ⟨UT.var _, UT.var _⟩) fun i => by fin_cases i; exact UT.var _).congr fun M c => by
        refine iff_of_eq ?_
        congr 1
        · funext i; fin_cases i <;> rfl
        · funext i; fin_cases i; rfl
  have h2 : UP.{u} fun M (c : Fin 3 → M) => c 2 ⊆ Rl M := by prove_up
  exact .ex (h2.and h1)

theorem UP.projEq (φ : (LP 2).BoundedFormula Empty 1) :
    UP.{u} fun _ (c : Fin 6 → _) => ProjEq φ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  have h1 : UP.{u} fun M (c : Fin 7 → M) => relP (InL (opair (c 0) (c 1))) (HasWitness φ)
      ![proj (c 3) (c 2) ∩ c 0, c 6] :=
    .relP_InL (UP.hasWitness φ) (by prove_up) fun i => by
      fin_cases i
      · exact show UT fun M (c : Fin 7 → M) => proj (c 3) (c 2) ∩ c 0 by prove_up
      · exact UT.var _
  have h2 : UP.{u} fun M (c : Fin 7 → M) => c 6 ∈ proj (c 5) (c 4) := by prove_up
  have h3 : UP.{u} fun M (c : Fin 7 → M) => c 6 ∈ c 0 := by prove_up
  exact .all (h3.imp (h2.iff h1))

/-- The equation is absolute between transitive models with the same ordinals. -/
theorem ProjEq.iff_of_emb {A U : Type u} [L.Structure A] [L.Structure U] [IsZFC A] [IsZF U] (e : EndEmb A U)
    (hO : ∀ α : U, IsOrd α → ∃ β, e β = α) {φ : (LP 2).BoundedFormula Empty 1} {R H Y S γ T : A}
    (hS : IsTreeOn S Y) (hT : IsTreeOn T γ) :
    ProjEq φ (e R) (e H) (e Y) (e S) (e γ) (e T) ↔ ProjEq φ R H Y S γ T := by
  have h1 : proj (e S) (e Y) ∩ e R = e (proj S Y ∩ R) := SetModel.ext fun x => by
    rw [mem_inter, e.mem_map, e.mem_map]
    constructor
    · rintro ⟨h1, x, hx, rfl⟩
      exact ⟨x, mem_inter.2 ⟨(e.mem_proj_iff hS).1 h1, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(e.mem_proj_iff hS).2 (mem_inter.1 hx).1, x, (mem_inter.1 hx).2, rfl⟩
  have h2 : ∀ x, relP (InL (opair (e R) (e H))) (HasWitness φ) ![proj (e S) (e Y) ∩ e R, e x] ↔
      relP (InL (opair R H)) (HasWitness φ) ![proj S Y ∩ R, x] := fun x => by
    rw [h1, ← e.map_opair, ← relP_inL_iff e hO (UP.hasWitness φ)]
    refine iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  constructor
  · intro h x hx
    rw [← h2, ← h (e x) (e.mem_iff.2 hx), e.mem_proj_iff hT]
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := e.mem_map.1 hx
    rw [h2, ← h y hy, e.mem_proj_iff hT]

/-- **The statement about the collapse up to `l`.** In the extensions by `Col(ω, <l)`,
`p[T] ∩ ℝ* = {x | ∃ B ∈ L(ℝ*, Hom*) (HC*, ∈, p[S] ∩ ℝ*, B) ⊨ φ[x]}`. In the proof of Theorem 9.3 of
the paper this is the statement that `M[g][h]` satisfies for the tree `j(T)`. -/
def CollapseEq {V : Type u} [L.Structure V] [Countable V] [IsZFC V] (φ : (LP 2).BoundedFormula Empty 1)
    (l Y S γ T : V) : Prop :=
  ∀ G : Generic (levyCol l), ProjEq φ (Rstar G) (Homstar G) (G.chkEmb Y) (G.chkEmb S) (G.chkEmb γ) (G.chkEmb T)

/-- One formula defines the statement about the collapse in all countable models of ZFC, and it is
enough to verify the equation for one filter. -/
theorem exists_up_collapseEq (φ : (LP 2).BoundedFormula Empty 1) :
    ∃ P : ∀ A : ZModel.{u}, (Fin 5 → A) → Prop, UP.{u} P ∧
      ∀ (A : Type u) [L.Structure A] [IsZFC A] [Countable A] (l Y S γ T : A), IsOrd l →
        (P ⟨A⟩ ![l, Y, S, γ, T] ↔ CollapseEq φ l Y S γ T) ∧ ∀ G : Generic (levyCol l),
          ProjEq φ (Rstar G) (Homstar G) (G.chkEmb Y) (G.chkEmb S) (G.chkEmb γ) (G.chkEmb T) →
            CollapseEq φ l Y S γ T := by
  obtain ⟨P, hP, h⟩ := exists_up_homstar (UP.projEq.{u} φ)
  refine ⟨P, hP, fun A _ _ _ l Y S γ T hl => ?_⟩
  have h1 : ∀ G : Generic (levyCol l), P ⟨A⟩ ![l, Y, S, γ, T] ↔
      ProjEq φ (Rstar G) (Homstar G) (G.chkEmb Y) (G.chkEmb S) (G.chkEmb γ) (G.chkEmb T) := h A l ![Y, S, γ, T] hl
  obtain ⟨G₀, -⟩ := exists_generic (levyCol l) (empty_mem_colP l)
  exact ⟨⟨fun h2 G => (h1 G).1 h2, fun h2 => (h1 G₀).2 (h2 G₀)⟩, fun G h2 G' => (h1 G').1 ((h1 G).2 h2)⟩

theorem CollapseEq.of_projEq {V : Type u} [L.Structure V] [Countable V] [IsZFC V]
    {φ : (LP 2).BoundedFormula Empty 1} {l Y S γ T : V} (hl : IsOrd l) (G : Generic (levyCol l))
    (h : ProjEq φ (Rstar G) (Homstar G) (G.chkEmb Y) (G.chkEmb S) (G.chkEmb γ) (G.chkEmb T)) :
    CollapseEq φ l Y S γ T :=
  let ⟨_, _, h1⟩ := exists_up_collapseEq.{u} φ
  (h1 V l Y S γ T hl).2 G h

/-- Elementary embeddings preserve the statement about the collapse. -/
theorem CollapseEq.map {V W : Type u} [L.Structure V] [Countable V] [IsZFC V] [L.Structure W] [Countable W]
    [IsZFC W] (J : V ↪ₑ[L] W) {φ : (LP 2).BoundedFormula Empty 1} {l Y S γ T : V} (hl : IsOrd l)
    (h : CollapseEq φ l Y S γ T) :
    CollapseEq φ (J l) (J Y) (J S) (J γ) (J T) := by
  obtain ⟨P, hP, h1⟩ := exists_up_collapseEq.{u} φ
  have hl' : IsOrd (J l) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) J ![l]).2 hl
  refine (h1 W _ _ _ _ _ hl').1.1 ?_
  convert (UP.map_iff hP J ![l, Y, S, γ, T]).2 ((h1 V l Y S γ T hl).1.2 h) using 1
  funext i; fin_cases i <;> rfl

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V} {φ : (LP 2).BoundedFormula Empty 1}

/-- **Small extensions.** The statement about the collapse passes to `V[g]`, for a poset of size
less than `l`, because a filter on `Col(ω, <l)` over `V[g]` has the same `ℝ*` and `Hom*` as a filter
over `V`. -/
theorem CollapseEq.ext (hl : IsLimWoodin l) {Y S γ T : V} (hS : IsTreeOn S Y) (hT : IsTreeOn T γ)
    (h : CollapseEq φ l Y S γ T) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (g : Generic ℙ) :
    CollapseEq φ (g.chkEmb l) (g.chkEmb Y) (g.chkEmb S) (g.chkEmb γ) (g.chkEmb T) := fun J => by
  obtain ⟨ℍ, K, H, e, he⟩ := exists_symPair hl hℙ g J
  have hO : ∀ β : K.Ext, IsOrd β → ∃ x, K.chkEmb (J.chkEmb (g.chkEmb x)) = β := fun β hβ => by
    obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hβ
    obtain ⟨β, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hβ)
    obtain ⟨β, rfl⟩ := g.exists_eq_chk_of_isOrd (J.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hβ))
    exact ⟨β, rfl⟩
  have h1 := (ProjEq.iff_of_emb e (fun β hβ => by
    obtain ⟨x, hx⟩ := hO β hβ
    exact ⟨_, (he.chk x).trans hx⟩) (H.chkEmb.isTreeOn hS) (H.chkEmb.isTreeOn hT)).2 (h H)
  rw [he.rstar hl.1.1, he.homstar hl hℙ, he.chk, he.chk, he.chk, he.chk] at h1
  exact (ProjEq.iff_of_emb K.chkEmb (fun β hβ => let ⟨x, hx⟩ := hO β hβ; ⟨_, hx⟩)
    (J.chkEmb.isTreeOn (g.chkEmb.isTreeOn hS)) (J.chkEmb.isTreeOn (g.chkEmb.isTreeOn hT))).1 h1

/-- **The models `V[G ↾ α]`.** The equation in `V[G]` for trees of `V[G ↾ α]` gives the statement
about the collapse over `V[G ↾ α]`, because there is a filter on `Col(ω, <l)` over `V[G ↾ α]` with
the same `ℝ*` and `Hom*` as `G`. -/
theorem IsRestr.collapseEq (hl : IsLimWoodin l) (hα : α ∈ l) {G : Generic (levyCol l)} {K : Generic (levyCol α)}
    (h : IsRestr G K) {Y S γ T : K.Ext} (hS : IsTreeOn S Y) (hT : IsTreeOn T γ)
    (h0 : ProjEq φ (Rstar G) (Homstar G) (h.emb Y) (h.emb S) (h.emb γ) (h.emb T)) :
    CollapseEq φ (K.chkEmb l) Y S γ T := by
  obtain ⟨ℍ, M, J, e, he, hJ⟩ := h.exists_symPair hl hα
  have hO : ∀ β : M.Ext, IsOrd β → ∃ x, M.chkEmb (G.chkEmb x) = β := fun β hβ => by
    obtain ⟨β, rfl⟩ := M.exists_eq_chk_of_isOrd hβ
    obtain ⟨β, rfl⟩ := G.exists_eq_chk_of_isOrd (M.chkEmb.isOrd_iff.1 hβ)
    exact ⟨β, rfl⟩
  have h1 := (ProjEq.iff_of_emb M.chkEmb (fun β hβ => let ⟨x, hx⟩ := hO β hβ; ⟨_, hx⟩) (h.emb.isTreeOn hS)
    (h.emb.isTreeOn hT)).2 h0
  rw [he.rstar hl.1.1, he.homstar hl (sizeLt_levyCol hl hα), ← hJ, ← hJ, ← hJ, ← hJ] at h1
  refine .of_projEq (K.chkEmb.isOrd_iff.2 hl.1.1) J ((ProjEq.iff_of_emb e (fun β hβ => ?_)
    (J.chkEmb.isTreeOn hS) (J.chkEmb.isTreeOn hT)).1 h1)
  obtain ⟨x, hx⟩ := hO β hβ
  exact ⟨_, (he.chk x).symm.trans hx⟩

end Statement

/-! ### Witnesses in the ground model -/

section Ground

/-- Satisfaction in `(HC, ∈, A, B)` at a real, for two models with the same reals. -/
theorem hcSatR_iff_of_emb {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (e : EndEmb A B)
    (hR : ∀ r, r ∈ Rl B → ∃ x, e x = r) {C D : A} {C' D' : B} (hC : ∀ x, e x ∈ C' ↔ x ∈ C)
    (hD : ∀ x, e x ∈ D' ↔ x ∈ D) (φ : (LP 2).BoundedFormula Empty 1) {x : A} (hx : x ∈ Rl A) :
    HCSatR ![C, D] φ ![x] ↔ HCSatR ![C', D'] φ ![e x] := by
  rw [hcSatR_real_iff hx, hcSatR_real_iff (e.mem_Rl_iff.2 hx)]
  refine HCSat.iff_of_emb e hR (fun i x _ => ?_) φ _ _ fun _ => rfl
  fin_cases i
  exacts [hC x, hD x]

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {φ : (LP 2).BoundedFormula Empty 1}

omit [Countable V] in
/-- The forcing notion `Col(ω, <0)` has one condition, so its extension is the ground model. -/
theorem chkEmb_surjective_levyCol_empty (K : Generic (levyCol (∅ : V))) : Function.Surjective K.chkEmb := by
  refine chkEmb_surjective_of_finite K ⟨succ ∅, succ_mem_omega empty_mem_omega, leC_of_subset fun p hp => ?_⟩
  refine mem_succ.2 (.inr (SetModel.ext fun z => ⟨fun hz => ?_, fun hz => (notMem_empty z hz).elim⟩))
  obtain ⟨β, n, v, ⟨hβ, -, -⟩, -⟩ := mem_colS.1 (colP_subset' hp z hz)
  exact (notMem_empty β hβ).elim

/-- **The witnesses in `Hom_{<l}`.** Let the statement about the collapse up to `l` hold for the
trees `T` and `S`, where `S` is `l`-absolutely complemented. A real `x` is in `p[T]` if and only if
there is a `B ∈ Hom_{<l}` with `(HC, ∈, p[S], B) ⊨ φ[x]`. From left to right this is Lemma 7.4, and
from right to left it is Lemma 7.3, both for the ground model `V = V[G ↾ 0]`. -/
theorem CollapseEq.mem_proj_iff (hl : IsLimWoodin l) {Y S γ T : V} (hS : IsAbsCompl l omega Y S) (hT : IsTreeOn T γ)
    (h : CollapseEq φ l Y S γ T) {x : V} (hx : x ∈ Rl V) :
    x ∈ proj T γ ↔ ∃ B, B ∈ HomLt l omega ∧ HCSatR ![proj S Y, B] φ ![x] := by
  obtain ⟨G, -⟩ := exists_generic (levyCol l) (empty_mem_colP l)
  have h0 : ∅ ∈ l := empty_mem_lim hl.1
  obtain ⟨K, hK⟩ := exists_isRestr G isOrd_empty (hl.1.1.1 _ h0)
  have hsurj := chkEmb_surjective_levyCol_empty K
  have hStr : IsTreeOn S Y := let ⟨_, _, h1⟩ := hS; h1.left
  have hSK := hS.ext hl (sizeLt_levyCol hl h0) K
  rw [K.chkEmb.map_omega] at hSK
  have hA : proj (K.chkEmb S) (K.chkEmb Y) ∈ HomLt (K.chkEmb l) omega := by
    rw [homLt_eq_uBk (hl.ext (sizeLt_levyCol hl h0) K)]; exact mem_UBk.2 ⟨_, _, hSK, rfl⟩
  obtain ⟨A', hA', hAs⟩ : ∃ A' : DerivedM G, (A' : G.Ext) = proj (G.chkEmb S) (G.chkEmb Y) ∩ Rstar G ∧
      IsStar hK (proj (K.chkEmb S) (K.chkEmb Y)) A' := by
    have h2 : proj (G.chkEmb S) (G.chkEmb Y) ∩ Rstar G ∈ Homstar G :=
      (mem_Homstar hl.1.1 G).2 ⟨∅, h0, K, hK, _, _, hSK, by rw [hK.emb_chk, hK.emb_chk]⟩
    exact ⟨⟨_, (inL_right _ _).mem h2⟩, rfl, _, _, hSK, rfl, by rw [hK.emb_chk, hK.emb_chk]⟩
  have hxK : K.chkEmb x ∈ Rl K.Ext := K.chkEmb.mem_Rl_iff.2 hx
  obtain ⟨x', hxR, hx'⟩ := exists_real_derivedM hl h0 hK hxK
  have hxG : G.chkEmb x = x' := (hK.emb_chk x).symm.trans hx'.symm
  -- the equation at the real `x`
  have h1 : x ∈ proj T γ ↔ ∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSatR ![A', B] φ ![x'] := by
    rw [← G.chkEmb.mem_proj_iff hT, h G _ (hxG ▸ (mem_Rl_derivedM_iff hl.1 G x').1 hxR), ← hA', hxG]
    exact relP_iff ![A', x'] fun i => by fin_cases i <;> rfl
  -- Lemmas 7.4 and 7.3
  have h2 : (∃ B : DerivedM G, B ⊆ Rl (DerivedM G) ∧ HCSatR ![A', B] φ ![x']) ↔
      ∃ B, B ∈ HomLt (K.chkEmb l) omega ∧ HCSatR ![proj (K.chkEmb S) (K.chkEmb Y), B] φ ![K.chkEmb x] := by
    refine ⟨lemma7_4_real hl h0 hK hA hAs φ hxK hx', ?_⟩
    rintro ⟨B, hB, hφ⟩
    obtain ⟨B', hB', hBs⟩ := exists_isStar hl h0 hK hB
    exact ⟨B', subset_Rl_of_mem_Homstar hl hB', (hcSatR_isStar_pair hl h0 hK hAs hBs φ hxK hx').1 hφ⟩
  rw [h1, h2]
  -- the ground model and its trivial extension
  let e : V ≃[L] K.Ext := equivOfMem (Equiv.ofBijective K.chkEmb ⟨K.chkEmb.inj, hsurj⟩) fun _ _ => K.chkEmb.mem_iff
  have h3 : ∀ B, HCSatR ![proj S Y, B] φ ![x] ↔
      HCSatR ![proj (K.chkEmb S) (K.chkEmb Y), K.chkEmb B] φ ![K.chkEmb x] := fun B =>
    hcSatR_iff_of_emb K.chkEmb (fun r _ => hsurj r) (fun y => K.chkEmb.mem_proj_iff hStr)
      (fun y => K.chkEmb.mem_iff) φ hx
  have h4 : ∀ B, K.chkEmb B ∈ HomLt (K.chkEmb l) omega ↔ B ∈ HomLt l omega := fun B =>
    UP.iff_equiv (P := fun _ c => c 0 ∈ HomLt (c 1) omega) (by prove_up) e ![B, l]
  constructor
  · rintro ⟨B, hB, hφ⟩
    obtain ⟨B, rfl⟩ := hsurj B
    exact ⟨B, (h4 B).1 hB, (h3 B).2 hφ⟩
  · rintro ⟨B, hB, hφ⟩
    exact ⟨_, (h4 B).2 hB, (h3 B).1 hφ⟩

end Ground

end DerivedModel
