module

public import DerivedModel.Section7.Lemma7_4Claim3
public import DerivedModel.Section8.Lemma8_3Scale
public import DerivedModel.Section8.Remark8_4SDerived
public import DerivedModel.Section8.Remark8_4SExtension
public import DerivedModel.Section8.Remark8_4SSeal

/-!
# The ultrapower of Lemma 7.6 and the model `V`

Let `N` be the model of a `HomModel` for `V`. Lemma 7.6 gives an elementary embedding `j` of `N` into an ultrapower
whose reals are the reals of `V`. The ultrapower and `V` are not submodels of one model, and the ultrapower can be
ill-founded. The structure `UltComp M γ` lists what they have in common.

* `UltComp.R d x`: the real `d` of the ultrapower is the real `x` of `V`.
* `UltComp.S D A`: the set `D` of the ultrapower and the set `A` of `V` have the same reals as elements.
* `UltComp.star`, `UltComp.hom`, `UltComp.initial`: `j(p[T])` is the set given by the tree `T`. Each set of reals of `V`
  belongs to `j(Hom_{<l})`, and these sets are an initial segment of `j(Hom_{<l})` in the Wadge order.
* `UltComp.hcSatR_iff`: the ultrapower and `V` satisfy the same formulas over `(HC, ∈, A, B)` with real parameters.
* `UltComp.level`: the ultrapower computes the level `L_γ(P(ℝ))` of `V`.
* `UltComp.eq_or_wlow`: the sets of reals of `V` are `j(Hom_{<l})` or the sets below one of its elements.
* `HomModel.exists_ultComp`: such an ultrapower exists for each ordinal `γ` of `V`.

## References

* J. R. Steel, *The derived model theorem*, Lemma 7.6 and Claim 3 in the proof of Lemma 7.4.
* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemma 26.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Formulas over the hereditarily countable sets in two models with a common initial part -/

section Span

/-- The bounded form of the truth of a formula over `(HC, ∈, A, B)` at real parameters. -/
theorem hcSatR_iff_realV {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} (φ : (LP 2).BoundedFormula Empty n) {A B : V}
    {y : Fin n → V} (hA : A ⊆ Rl V) (hB : B ⊆ Rl V) (hy : ∀ i, y i ∈ Rl V) :
    (exists_real_of_HCSatR.{u} φ).choose.realV (Rl V) omega (join2 (Rl V) A B) y ↔ HCSatR ![A, B] φ y := by
  obtain ⟨h2, h3⟩ := secR_join2 hA hB
  rw [RF.realV_iff (fun _ h => h) _ hy, ← (exists_real_of_HCSatR.{u} φ).choose_spec ⟨V⟩ _ _ join2_subset hy]
  refine iff_of_eq (congrArg (fun E => HCSatR E φ y) (funext fun i => ?_))
  fin_cases i
  · exact h2
  · exact h3

/-- The statement that two hereditarily countable sets are reals with a relation given by a real formula, for one of the
predicates. -/
theorem HP.real₂ {k n : ℕ} (p : Fin k) (ψ : RF 2) (i j : Fin n) : HP fun A (E : Fin k → A) (c : Fin n → HC A) =>
    ((c i).1 ∈ Rl A ∧ (c j).1 ∈ Rl A) ∧ ψ.Real (E p) ![(c i).1, (c j).1] := by
  refine HP.congr (P := fun A E c => ∃ w : HC A, w.1 = omega ∧ (IsFunc (c i).1 w.1 w.1 ∧ IsFunc (c j).1 w.1 w.1) ∧
    DerivedModel.realH w.1 (E p) ψ (fun m => c ((![i, j] : Fin 2 → Fin n) m)))
    (.ex (.and (.of_d0 (.isOmega ⟨Fin.last n, fun _ _ => rfl⟩))
      (.and (.and (.isFunc i.castSucc (Fin.last n)) (.isFunc j.castSucc (Fin.last n)))
        (.realH p ψ (Fin.last n) fun m => ((![i, j] : Fin 2 → Fin n) m).castSucc)))) fun A E c => ?_
  have h1 : (c i).1 ∈ Rl A ∧ (c j).1 ∈ Rl A → (DerivedModel.realH omega (E p) ψ
      (fun m => c ((![i, j] : Fin 2 → Fin n) m)) ↔ ψ.Real (E p) ![(c i).1, (c j).1]) := fun h => by
    rw [realH_iff ψ fun m => by fin_cases m <;> [exact h.1; exact h.2] ]
    exact iff_of_eq (congrArg _ (funext fun m => by fin_cases m <;> rfl))
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨⟨omega, isHC_omega⟩, rfl, ⟨mem_Rl.1 h2.1, mem_Rl.1 h2.2⟩, (h1 h2).2 h3⟩
  · rintro ⟨w, hw, h2, h3⟩
    rw [hw] at h2 h3
    exact ⟨⟨mem_Rl.2 h2.1, mem_Rl.2 h2.2⟩, (h1 ⟨mem_Rl.2 h2.1, mem_Rl.2 h2.2⟩).1 h3⟩

/-- The set `B` of reals with the code `c` relative to `C`, as a formula over `(HC, ∈, B, C)`. -/
theorem exists_formula_rd : ∃ φ : (LP 2).BoundedFormula Empty 1, ∀ (A : ZModel.{u}) (B C c : A), B ⊆ Rl A →
    c ∈ Rl A → (HCSatR ![B, C] φ ![c] ↔ B = rd C c) := by
  obtain ⟨ψ, hψ⟩ : UR.{u} fun A E (c : Fin 2 → A) => tg (c 0) = ∅ ↔ cf (odd (c 0)) (c 1) ∈ E := by
    unfold tg; prove_ur
  obtain ⟨φ, hφ⟩ : HP.{u} fun A (E : Fin 2 → A) (c : Fin 1 → HC A) => ∀ x : HC A,
      x.1 ∈ E 0 ↔ ((c 0).1 ∈ Rl A ∧ x.1 ∈ Rl A) ∧ ψ.Real (E 1) ![(c 0).1, x.1] :=
    .all (.iff (.pred 0 (Fin.last 1)) (.real₂ 1 ψ 0 (Fin.last 1)))
  refine ⟨φ, fun A B C c hB hc => ?_⟩
  have key : ∀ x, x ∈ Rl A → (ψ.Real C ![c, x] ↔ x ∈ rd C c) := fun x hx => by
    rw [← hψ A C ![c, x] fun i => by fin_cases i <;> [exact hc; exact hx], mem_rd, and_iff_right hx]; rfl
  constructor
  · rintro ⟨d, hd, h⟩
    have h1 := (hφ A _ d).2 h
    obtain rfl : (d 0).1 = c := hd 0
    refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · exact (key x (hB x hx)).1 ((h1 ⟨x, isHC_real (hB x hx)⟩).1 hx).2
    · have hxR := rd_subset _ _ x hx
      exact (h1 ⟨x, isHC_real hxR⟩).2 ⟨⟨hc, hxR⟩, (key x hxR).2 hx⟩
  · intro h
    refine ⟨![⟨c, isHC_real hc⟩], fun i => by fin_cases i; rfl, (hφ A _ _).1 fun x => ?_⟩
    change x.1 ∈ B ↔ (c ∈ Rl A ∧ x.1 ∈ Rl A) ∧ ψ.Real C ![c, x.1]
    constructor
    · intro hx
      exact ⟨⟨hc, hB _ hx⟩, (key _ (hB _ hx)).2 (h ▸ hx)⟩
    · rintro ⟨⟨-, hx⟩, h1⟩
      rw [h]; exact (key _ hx).1 h1

variable {D U E : Type u} [L.Structure D] [L.Structure U] [L.Structure E] [IsZF U] [IsZF E] {e₁ : EndEmb D U}
  {e₂ : EndEmb D E} {o R A B : D}

/-- **Real formulas about two sets of reals and real parameters** have the same truth value in two models whose common
initial part contains the reals and the sets of reals of `U`. -/
theorem realV_join_span_param {n : ℕ} (ψ : RF n) (t : Fin n → D) (ho : e₁ o = omega) (hR : e₁ R = Rl U)
    (hR' : e₂ R ⊆ Rl E) (hD : ∀ u, u ⊆ Rl U → ∃ d, e₁ d = u) :
    ψ.realV (e₁ R) omega (join2 (e₁ R) (e₁ A) (e₁ B)) (fun i => e₁ (t i)) ↔
      ψ.realV (e₂ R) omega (join2 (e₂ R) (e₂ A) (e₂ B)) fun i => e₂ (t i) := by
  have ho' : e₂ o = omega := (span_omega (e₁ := e₁) (e₂ := e₂)).1 ho
  obtain ⟨J, hJ⟩ := hD (join2 (Rl U) (e₁ A) (e₁ B)) join2_subset
  have h1 := d0_joinW.{u}.span e₁ e₂ ![o, R, A, B, J]
  change JoinW (e₁ o) (e₁ R) (e₁ A) (e₁ B) (e₁ J) ↔ JoinW (e₂ o) (e₂ R) (e₂ A) (e₂ B) (e₂ J) at h1
  rw [ho, ho', hR, hJ] at h1
  have h2 := (h1.1 joinW_join2).eq hR'
  have h3 := (D0.realV ψ (m := n + 3) (f := fun _ c => c (Fin.last _)) (g := fun _ c => c (Fin.last _).castSucc)
    (h := fun _ c => c (Fin.last n).castSucc.castSucc) (t := fun i _ c => c i.castSucc.castSucc.castSucc)
      ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ fun i => ⟨_, fun _ _ => rfl⟩).span e₁ e₂
        (Fin.snoc (α := fun _ => D) (Fin.snoc (α := fun _ => D) (Fin.snoc (α := fun _ => D) t J) o) R)
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at h3
  rwa [ho, ho', hJ, h2, ← hR] at h3

end Span

/-! ### The comparison -/

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V]

/-- An ultrapower of the model `N` of `M` as in Lemma 7.6, compared with `V`. The level `L_γ(P(ℝ))` of `V` is in the
well-founded part of the ultrapower. -/
structure UltComp (M : HomModel V) (γ : V) where
  /-- The ultrafilter on the tower. -/
  G : TowerUF M.N
  /-- The equality of reals. -/
  R : G.Ult → V → Prop
  /-- The equality of sets of reals. -/
  S : G.Ult → V → Prop
  mem_Rl : ∀ {d x}, R d x → d ∈ Rl G.Ult ∧ x ∈ Rl V
  exists_real : ∀ {d}, d ∈ Rl G.Ult → ∃ x, R d x
  exists_of_real : ∀ {x}, x ∈ Rl V → ∃ d, R d x
  subset : ∀ {D A}, S D A → D ⊆ Rl G.Ult ∧ A ⊆ Rl V
  mem_iff : ∀ {D A d x}, S D A → R d x → (d ∈ D ↔ x ∈ A)
  rd : ∀ {D A d x}, S D A → R d x → S (rd D d) (rd A x)
  star : ∀ {Y T A}, M.Star Y T A → S (G.j (proj T Y)) A
  hom : ∀ {B}, B ⊆ Rl V → ∃ D, D ∈ G.j (HomLt M.l omega) ∧ S D B
  initial : ∀ {D A D'}, S D A → D' ∈ G.j (HomLt M.l omega) → WLe D' D → ∃ A', S D' A'
  wLe_iff : ∀ {D₁ D₂ A₁ A₂}, S D₁ A₁ → S D₂ A₂ → (WLe D₁ D₂ ↔ WLe A₁ A₂)
  hcSatR_iff : ∀ {n} (φ : (LP 2).BoundedFormula Empty n) {D₁ D₂ A₁ A₂} {d : Fin n → G.Ult} {x : Fin n → V},
    S D₁ A₁ → S D₂ A₂ → (∀ i, R (d i) (x i)) → (HCSatR ![D₁, D₂] φ d ↔ HCSatR ![A₁, A₂] φ x)
  level : ∀ (φ : L.BoundedFormula Empty 2) {Q D A}, (∀ D, D ∈ Q ↔ ∃ B, S D B) → S D A →
    RIn (Lv (power (Rl V)) γ) φ ![A, power (Rl V)] → ∃ ζ, IsOrd ζ ∧ RIn (Lv Q ζ) φ ![D, Q]
  eq_or_wlow : (∀ D, D ∈ G.j (HomLt M.l omega) ↔ ∃ B, S D B) ∨
    ∃ C, C ∈ G.j (HomLt M.l omega) ∧ ∀ D, D ∈ wlow C ↔ ∃ B, S D B

/-! ### The construction -/

section Construction

variable {M : HomModel V} (F : V ≃[L] DerivedM M.H)
  {ℍ : ForcingNotion M.H.Ext} (K : Generic ℍ)

/-- The embedding of `V` in the model with the ultrapower. -/
noncomputable def uEmb : EndEmb V K.Ext := (dEmb K).comp (equivEmb F)

theorem uEmb_apply (x : V) : uEmb F K x = dEmb K (F x) := rfl

variable {F K}

theorem uEmb_Rl : uEmb F K (Rl V) = K.chkEmb (Rstar M.H) := by
  rw [← InPart.dEmb_Rl M.lim, uEmb_apply]
  exact congrArg _ ((UP.iff_equiv (P := fun _ c => c 0 = Rl _) (by prove_up) F ![Rl V]).2 rfl)

variable (hF : ∀ x, M.f ((F x : DerivedM M.H) : M.H.Ext) = M.G.chkEmb x)

include hF

theorem mem_homD_iff_of_equiv (hL : ∀ x : V, InL (power (Rl V)) x) {A : V} : F A ∈ homD M.H ↔ A ⊆ Rl V := by
  rw [mem_homD, ← M.f.mem_iff, hF, M.homstar_eq hL, M.G.chkEmb.mem_iff, mem_power]

theorem map_power_of_equiv (hL : ∀ x : V, InL (power (Rl V)) x) : F (power (Rl V)) = homD M.H :=
  SetModel.ext fun x => by
    obtain ⟨A, rfl⟩ := F.surjective x
    rw [mem_homD_iff_of_equiv hF hL, ← mem_power]
    exact mem_equiv F

end Construction

/-- **The ultrapower of Lemma 7.6 and `V`.** The model `N[H]` of the symmetric collapse is a submodel of a model with
the ultrapower, and `V` is isomorphic to the derived model `L(ℝ*, Hom*)` (`HomModel.exists_equiv_outer`). The ordinal `α` of
Lemma 7.6 is above the rank of the level `L_γ(Hom*)` and above the Wadge ranks of the sets in `Hom*`. -/
theorem HomModel.exists_ultComp (M : HomModel V) (hL : ∀ x : V, InL (power (Rl V)) x) {γ : V} (hγ : IsOrd γ) :
    Nonempty (UltComp M γ) := by
  have hl := M.lim
  obtain ⟨F, hF⟩ := M.exists_equiv_outer hL
  have hhom : ∀ {A : V}, F A ∈ homD M.H ↔ A ⊆ Rl V := mem_homD_iff_of_equiv hF hL
  -- the height of `Hom*`
  obtain ⟨τ, hτ⟩ := exists_wFam_Homstar hl M.H
  obtain ⟨θ, hθ, hθm⟩ := hτ.exists_height
  have hγ' : IsOrd ((F γ : DerivedM M.H) : M.H.Ext) := M.f.isOrd_iff.1 (hF γ ▸ M.G.chkEmb.isOrd_iff.2 hγ)
  have hθ' : IsOrd (θ : M.H.Ext) := (InL.emb _).isOrd_iff.2 hθ
  obtain ⟨ℍ, K, g, G, α, β₀, E, ht, hi, hα, hω, hβ₀, hβe, hρ⟩ := exists_towerReals hl M.H (Homstar M.H) (hγ'.union hθ')
  have hβO : IsOrd β₀ := hα.1.mem hβ₀
  have hsub : ∀ {η : M.H.Ext}, IsOrd η → η ⊆ ((F γ : DerivedM M.H) : M.H.Ext) ∪ θ → ∃ η₀, M.H.chkEmb η₀ = η ∧
      η₀ ∈ succ β₀ ∧ η₀ ∈ α := fun hη h1 => by
    obtain ⟨η₀, rfl⟩ := M.H.exists_eq_chk_of_isOrd hη
    rw [← hβe, M.H.chkEmb.subset_iff] at h1
    have h2 := ((M.H.chkEmb.isOrd_iff.1 hη).subset_iff hβO).1 h1
    exact ⟨η₀, rfl, mem_succ.2 h2, h2.elim (fun h3 => hα.1.trans h3 hβ₀) fun h3 => h3 ▸ hβ₀⟩
  obtain ⟨γ₀, hγ₀, hγβ, hγα⟩ := hsub hγ' fun z hz => mem_union.2 (.inl hz)
  obtain ⟨θ₀, hθ₀, -, hθα⟩ := hsub hθ' fun z hz => mem_union.2 (.inr hz)
  obtain ⟨e, he⟩ := hi.exists_emb ht.mem_iff hα
  have h : InPart M.l α K g G E e := ⟨ht, hi, hα, hω, he⟩
  let u := uEmb F K
  have hu : ∀ x, u x = K.chkEmb ((F x : DerivedM M.H) : M.H.Ext) := fun x => rfl
  have huR : u (Rl V) = K.chkEmb (Rstar M.H) := uEmb_Rl
  let i : EndEmb M.N K.Ext := K.chkEmb.comp M.H.chkEmb
  let R : G.Ult → V → Prop := fun d x => RealOf G i d (u x)
  let S : G.Ult → V → Prop := fun D A => RepD K G D (F A)
  have hmem : ∀ {d x}, R d x → d ∈ Rl G.Ult ∧ x ∈ Rl V := fun hx => ⟨hx.1, u.mem_Rl_iff.1 hx.2.1⟩
  have hreal : ∀ {d}, d ∈ Rl G.Ult → ∃ x, R d x := fun {d} hd => by
    obtain ⟨x, hx⟩ := ht.exists_realOf d hd
    have h1 := (ht.realOf_iff x hx.2.1).1 ⟨d, hx⟩
    rw [← huR] at h1
    obtain ⟨y, -, rfl⟩ := u.mem_map.1 h1
    exact ⟨y, hx⟩
  have hreal' : ∀ {x}, x ∈ Rl V → ∃ d, R d x := fun {x} hx =>
    (ht.realOf_iff (u x) (u.mem_Rl_iff.2 hx)).2 (huR ▸ u.mem_iff.2 hx)
  have hsubs : ∀ {D A}, S D A → D ⊆ Rl G.Ult ∧ A ⊆ Rl V := fun {D A} hD => ⟨hD.1, fun x hx => by
    obtain ⟨d, hd⟩ := hD.2.1 (u x) (u.mem_iff.2 hx)
    exact (hmem hd).2⟩
  have hSm : ∀ {D A d x}, S D A → R d x → (d ∈ D ↔ x ∈ A) := fun hD hd => (hD.2.2 _ _ hd).trans u.mem_iff
  have hSof : ∀ {D A}, D ⊆ Rl G.Ult → A ⊆ Rl V → (∀ d x, R d x → (d ∈ D ↔ x ∈ A)) → S D A := fun {D A} hD hA h1 => by
    refine ⟨hD, fun z hz => ?_, fun d z hz => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := u.mem_map.1 hz
      exact hreal' (hA x hx)
    · obtain ⟨x, hx⟩ := hreal hz.1
      obtain rfl := hx.unique hz
      exact (h1 d x hx).trans u.mem_iff.symm
  have hhomS : ∀ {B}, B ⊆ Rl V → ∃ D, D ∈ G.j (HomLt M.l omega) ∧ S D B := fun hB => h.exists_repD hl (hhom.2 hB)
  have hrep : ∀ {D : G.Ult}, (∃ A : DerivedM M.H, A ∈ homD M.H ∧ RepD K G D A) ↔ ∃ B, S D B := fun {D} => by
    constructor
    · rintro ⟨A, -, h1⟩
      obtain ⟨B, rfl⟩ := F.surjective A
      exact ⟨B, h1⟩
    · rintro ⟨B, h1⟩
      exact ⟨F B, hhom.2 (hsubs h1).2, h1⟩
  have hRl : ∀ {A : V}, F A ⊆ Rl (DerivedM M.H) ↔ A ⊆ Rl V := fun {A} =>
    UP.iff_equiv (P := fun _ c => c 0 ⊆ Rl _) (by prove_up) F ![A]
  -- formulas over the hereditarily countable sets
  have hHC : ∀ {n} (φ : (LP 2).BoundedFormula Empty n) {D₁ D₂ A₁ A₂} {d : Fin n → G.Ult} {x : Fin n → V},
      S D₁ A₁ → S D₂ A₂ → (∀ i, R (d i) (x i)) → (HCSatR ![D₁, D₂] φ d ↔ HCSatR ![A₁, A₂] φ x) := by
    intro n φ D₁ D₂ A₁ A₂ d x h1 h2 h3
    let e₁ := setEmb (isTrans_Vs h.isLim_F.1)
    let o : setSub (Vs (E α)) := ⟨E omega, ord_mem_Vs h.isLim_F (h.init.mem_F (mem_succ.2 (.inr rfl)) h.omega_mem)⟩
    let R' : setSub (Vs (E α)) := ⟨_, h.Rl_mem⟩
    let a : setSub (Vs (E α)) := ⟨D₁, h.mem_of_subset h1.1⟩
    let b : setSub (Vs (E α)) := ⟨D₂, h.mem_of_subset h2.1⟩
    let t : Fin n → setSub (Vs (E α)) := fun i => ⟨d i, isTrans_Vs h.isLim_F.1 _ h.Rl_mem _ (h3 i).1⟩
    have hR : e R' = u (Rl V) := (h.col_Rl hl rfl).trans huR.symm
    have ha : e a = u A₁ := h.col_set (d := a) h1
    have hb : e b = u A₂ := h.col_set (d := b) h2
    have hd : ∀ i, e (t i) = u (x i) := fun i =>
      (h.init.collapse_real h.col h.lim h.omega_mem (d := t i) (h3 i).1).unique (h3 i)
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (exists_real_of_HCSatR.{u} φ).choose := ⟨_, rfl⟩
    have h4 := realV_join_span_param (e₁ := e₁) (e₂ := e) (o := o) (R := R') (A := a) (B := b) ψ t
      (h.init.F_omega h.lim h.omega_mem) rfl (fun x hx => by
        rw [hR] at hx
        obtain ⟨y, hy, rfl⟩ := u.mem_map.1 hx
        exact u.mem_Rl_iff.2 hy) fun u hu => ⟨⟨u, h.mem_of_subset hu⟩, rfl⟩
    rw [hR, ha, hb, funext hd] at h4
    have h5 := hcSatR_iff_realV φ h1.1 h2.1 fun i => (h3 i).1
    have h6 := hcSatR_iff_realV φ (hsubs h1).2 (hsubs h2).2 fun i => (hmem (h3 i)).2
    rw [← hψ] at h5 h6
    refine h5.symm.trans (h4.trans (Iff.trans ?_ h6))
    have h7 := (D1.realV (n := n + 3) (f := fun _ c => c (Fin.last _))
      (g := fun _ c => join2 (c (Fin.last _)) (c (Fin.last _).castSucc) (c (Fin.last n).castSucc.castSucc))
      (t := fun i _ c => c i.castSucc.castSucc.castSucc) ψ (.var _) (.join2 (.var _) (.var _) (.var _))
      fun i => .var _).endEmb_iff u (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
        (Fin.snoc (α := fun _ => V) x A₂) A₁) (Rl V))
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h7
  refine ⟨⟨G, R, S, hmem, hreal, hreal', hsubs, hSm, ?_, fun {Y T A} hT => ?_, hhomS, fun {D A D'} hD hD' h1 => ?_,
    fun {D₁ D₂ A₁ A₂} h1 h2 => ?_, hHC, ?_, ?_⟩⟩
  · intro D A d x hD hx
    obtain ⟨φ, hφ⟩ := exists_formula_rd.{u}
    obtain ⟨D', -, h1⟩ := hhomS (rd_subset A x)
    have h2 := (hHC φ (d := ![d]) (x := ![x]) h1 hD fun i => by fin_cases i; exact hx).2
      ((hφ ⟨V⟩ _ _ _ (rd_subset A x) (hmem hx).2).2 rfl)
    rw [← (hφ ⟨G.Ult⟩ _ _ _ h1.1 hx.1).1 h2]; exact h1
  · refine IsBStar.repD (A' := F A) hl ⟨Y, T, hT.1, rfl, M.f.inj ?_⟩ ht rfl
    exact (hF A).trans hT.2.symm
  · exact hrep.1 (h.exists_of_wLe hl (hhom.2 (hsubs hD).2) hD hD' h1)
  · refine (h.wLe_iff hl h1 h2 (hRl.2 (hsubs h1).2) (hRl.2 (hsubs h2).2)).trans ?_
    exact UP.iff_equiv (P := fun _ c => WLe (c 0) (c 1)) (by prove_up) F ![A₁, A₂]
  · intro φ Q D A hQ hD h1
    let e₁ := setEmb (isTrans_Vs h.isLim_F.1)
    have hQ' : ∀ D, D ∈ Q ↔ ∃ A : DerivedM M.H, A ∈ homD M.H ∧ RepD K G D A := fun D => (hQ D).trans hrep.symm
    let P₀ : setSub (Vs (E α)) := ⟨Q, h.mem_of_family fun D hD => let ⟨_, h1⟩ := (hQ D).1 hD; h1.1⟩
    have hP₀ : e P₀ = u (power (Rl V)) :=
      (h.col_family hl hQ').trans (congrArg (dEmb K) (map_power_of_equiv hF hL).symm)
    let a : setSub (Vs (E α)) := ⟨D, h.mem_of_subset hD.1⟩
    have ha : e a = u A := h.col_set (d := a) hD
    have hP₁ : u (power (Rl V)) = K.chkEmb (Homstar M.H) := congrArg (dEmb K) (map_power_of_equiv hF hL)
    have hγu : u γ = i γ₀ := congrArg K.chkEmb hγ₀.symm
    have hrk : rk (Lv (e P₀) (i β₀)) ∈ i α := by
      rw [hP₀, hP₁]
      change rk (Lv (K.chkEmb _) (K.chkEmb (M.H.chkEmb β₀))) ∈ K.chkEmb (M.H.chkEmb α)
      rw [← K.chkEmb.map_Lv, ← K.chkEmb.map_rk, hβe]
      exact K.chkEmb.mem_iff.2 hρ
    let N : setSub (Vs (E α)) := ⟨_, h.init.lv_mem h.tower.mem_iff h.col h.lim h.omega_mem hβ₀ hrk hγβ⟩
    have hN : e N = u (Lv (power (Rl V)) γ) := by
      rw [h.init.collapse_lv h.tower.mem_iff h.col h.lim h.omega_mem hβ₀ hrk hγβ (Q := N) rfl, hP₀, u.map_Lv, hγu]
    refine ⟨E γ₀, h.init.isOrd_F h.lim.1 (mem_succ.2 (.inl hγα)), ?_⟩
    have h2 := (u.rIn_iff φ _).2 h1
    rw [← hN] at h2
    have h3 : (fun j => u ((![A, power (Rl V)] : Fin 2 → V) j)) = fun j => e ((![a, P₀] : Fin 2 → _) j) := by
      funext j; fin_cases j <;> [exact ha.symm; exact hP₀.symm]
    rw [h3, e.rIn_iff φ, ← e₁.rIn_iff φ] at h2
    change RIn (Lv Q (E γ₀)) φ _ at h2
    convert h2 using 1
    funext j; fin_cases j <;> rfl
  · by_cases hcon : ∀ D, D ∈ G.j (HomLt M.l omega) → ∃ B, S D B
    · exact .inl fun D => ⟨hcon D, fun ⟨B, hB⟩ => h.mem_of_repD hl (hhom.2 (hsubs hB).2) hB⟩
    · push Not at hcon
      obtain ⟨D, hD, hD'⟩ := hcon
      obtain ⟨ρ, hρ'⟩ := exists_wFam_HomLt hl
      have hρ' : WFam (G.j (HomLt M.l omega)) (G.j ρ) := (up_j_iff up_wFam G ![HomLt M.l omega, ρ]).2 hρ'
      obtain ⟨C, hC, h1⟩ := h.exists_segW hl hρ' hτ hθm (congrArg K.chkEmb hθ₀.symm) hθα hD fun A hA h1 =>
        let ⟨B, hB⟩ := hrep.1 ⟨A, hA, h1⟩; hD' B hB
      exact .inr ⟨C, hC, fun D => by rw [wlow_eq_segW]; exact (h1 D).trans hrep⟩

/-! ### Consequences -/

namespace UltComp

variable {M : HomModel V} {γ : V} (U : UltComp M γ) {D D' : U.G.Ult} {A A' : V}

include U

theorem eq_right (h : U.S D A) (h' : U.S D A') : A = A' := SetModel.ext fun x => by
  constructor <;> intro hx
  · obtain ⟨d, hd⟩ := U.exists_of_real ((U.subset h).2 x hx)
    exact (U.mem_iff h' hd).1 ((U.mem_iff h hd).2 hx)
  · obtain ⟨d, hd⟩ := U.exists_of_real ((U.subset h').2 x hx)
    exact (U.mem_iff h hd).1 ((U.mem_iff h' hd).2 hx)

theorem eq_left (h : U.S D A) (h' : U.S D' A) : D = D' := SetModel.ext fun x => by
  constructor <;> intro hx
  · obtain ⟨d, hd⟩ := U.exists_real ((U.subset h).1 x hx)
    exact (U.mem_iff h' hd).2 ((U.mem_iff h hd).1 hx)
  · obtain ⟨d, hd⟩ := U.exists_real ((U.subset h').1 x hx)
    exact (U.mem_iff h hd).2 ((U.mem_iff h' hd).1 hx)

/-- The sets of reals of `V` belong to `j(Hom_{<l})`. -/
theorem mem_of_S (h : U.S D A) : D ∈ U.G.j (HomLt M.l omega) := by
  obtain ⟨D', h1, h2⟩ := U.hom (U.subset h).2
  rwa [U.eq_left h h2]

theorem mem_wlow_iff {C : U.G.Ult} {C' : V} (h : U.S D A) (h' : U.S C C') : D ∈ wlow C ↔ A ∈ wlow C' := by
  rw [mem_wlow, mem_wlow, U.wLe_iff h h', U.wLe_iff h' h, and_iff_right (U.subset h).1, and_iff_right (U.subset h).2]

end UltComp

end DerivedModel
