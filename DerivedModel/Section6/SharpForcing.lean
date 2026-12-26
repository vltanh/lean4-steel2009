module

public import DerivedModel.Section3.ClosureHom
public import DerivedModel.Section4.StrongBase
public import DerivedModel.Section6.HullAgreement
public import DerivedModel.Section6.SharpDefs
public import DerivedModel.Section6.Stretch
public import DerivedModel.Section6.TowerHullPoints
public import DerivedModel.Section7.Lemma7_4Collapse
public import DerivedModel.Section7.Theorem7_2Homstar

/-!
# The sharp of the reals and the symmetric collapse

Let `l` be a limit of Woodin cardinals and let `U` be a normal ultrafilter on `κ > l`. A formula
about a real of `V` and indiscernibles is true in `L_κ(ℝ)` if and only if it is true in `L_κ(ℝ*)`,
for the reals `ℝ*` of the symmetric collapse by `Col(ω, <l)` (`nrmTr_iff_rstar`).

The proof takes a countable elementary submodel `M` of the universe that captures the maximal
antichains of the countable towers at the Woodin cardinals below `l`, the elementary submodel
`Y ⊇ M` of the values of functions of `M` at the traces of `M`, whose reals are the set `ℝ*` for a
generic filter over the collapse of `M`, and the submodels `M[C]` and `Y[C]` for a set `C ∈ U` that
is contained in all the elements of `U` in `Y`. The collapses of both submodels fix `κ` and many
elements of `C`, so that `L_κ(ℝ*)` is the image of `L_κ(ℝ)` under the collapse of `Y[C]` and the
value of `L_κ(ℝ*)` in the extension of the collapse of `M[C]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### The forced statement -/

theorem up_satL_rstar : UP.{u} fun _ (d : Fin 5 → _) => SatL (d 1) (d 0) (d 2) (d 3) (d 4) := by
  prove_up

/-- The level `L_κ(ℝ*)` of the symmetric collapse by `Col(ω, <l)` satisfies the formula coded by `c`
at `x` and `s`, as a property of `![l, κ, c, x, s]` in the ground model. -/
def StarSat : ∀ A : ZModel.{u}, (Fin 5 → A) → Prop := (exists_up_rstar up_satL_rstar.{u}).choose

theorem UP.starSat : UP.{u} StarSat.{u} := (exists_up_rstar up_satL_rstar.{u}).choose_spec.1

/-- The statement `NrmTr` for the symmetric collapse, as a property in the ground model. -/
def StarTr {V : Type u} [L.Structure V] [IsZF V] (l κ U n c x : V) : Prop :=
  ∃ C, C ∈ U ∧ C ⊆ κ ∧ ∀ s, s ∈ fins C → osz s = n → StarSat ⟨V⟩ ![l, κ, c, x, s]

theorem up_starSat_vec {n : ℕ} {f : Fin 5 → ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : ∀ i, UT (f i)) :
    UP.{u} fun A c => StarSat A ![f 0 A c, f 1 A c, f 2 A c, f 3 A c, f 4 A c] :=
  (UP.starSat.{u}.subst (t := f) hf).congr fun A d =>
    iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

section Forced

variable {V : Type u} [L.Structure V] [IsZFC V] {l κ U n c x s : V}

theorem starSat_iff [Countable V] (hl : IsOrd l) (H : Generic (levyCol l)) :
    StarSat ⟨V⟩ ![l, κ, c, x, s] ↔
      SatL (H.chkEmb κ) (Rstar H) (H.chkEmb c) (H.chkEmb x) (H.chkEmb s) :=
  (exists_up_rstar up_satL_rstar.{u}).choose_spec.2 V l ![κ, c, x, s] hl H

theorem starTr_iff [Countable V] (hl : IsOrd l) (H : Generic (levyCol l)) :
    StarTr l κ U n c x ↔
      NrmTr (H.chkEmb κ) (H.chkEmb U) (Rstar H) (H.chkEmb n) (H.chkEmb c) (H.chkEmb x) := by
  rw [NrmTr, H.chkEmb.exists_mem]
  refine exists_congr fun C => and_congr_right fun _ => and_congr H.chkEmb.subset_iff.symm ?_
  rw [← H.chkEmb.map_fins, H.chkEmb.forall_mem]
  refine forall_congr' fun s => imp_congr_right fun _ => imp_congr ?_ (starSat_iff hl H)
  rw [← H.chkEmb.map_osz, H.chkEmb.eq_iff]

end Forced

theorem up_starTr : UP.{u} fun _ (d : Fin 6 → _) => StarTr (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) := by
  have h1 : UP.{u} fun A (d : Fin 8 → A) => StarSat A ![d 0, d 1, d 4, d 5, d 7] :=
    up_starSat_vec (f := ![fun _ d => d 0, fun _ d => d 1, fun _ d => d 4, fun _ d => d 5,
      fun _ d => d 7]) fun i => by fin_cases i <;> exact .var _
  unfold StarTr
  refine .ex (.and (by prove_up) (.and (by prove_up) (.all (.imp (by prove_up) (.imp (by prove_up) ?_)))))
  exact h1

/-! ### The comparison in the hull -/

section Hull

variable {W : Type u} [L.Structure W] [IsZFC W] [Countable W] {l b κ U n c x : W}

omit [Countable W] in
theorem opair_mem_sub {M : L.ElementarySubstructure W} {a d : W} (h : opair a d ∈ M) :
    a ∈ M ∧ d ∈ M := by
  constructor
  · have := UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) M ![opair a d]
      (by intro i; fin_cases i; exact h)
    simpa using this
  · have := UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) M ![opair a d]
      (by intro i; fin_cases i; exact h)
    simpa using this

omit [Countable W] in
theorem real_subset_Vs_omega {r : W} (hr : r ∈ Rl W) : r ⊆ Vs (omega : W) := fun z hz => by
  obtain ⟨i, j, hi, hj, rfl⟩ := mem_prod.1 ((mem_Rl.1 hr).1 z hz)
  exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega hi) (ord_mem_Vs isLim_omega hj)

omit [Countable W] in
/-- The collapse of an elementary submodel that is a set fixes the reals. -/
theorem col_real {M : L.ElementarySubstructure W} {m r : W} (hm : ∀ z, z ∈ m ↔ z ∈ M) (hr : r ∈ Rl W) :
    col m r = r :=
  col_eq_self (isTrans_Vs isOrd_omega) (fun z hz => (hm z).2 (mem_of_mem_Vs_omega hm hz))
    (real_subset_Vs_omega hr)

omit [Countable W] in
theorem col_hf {M : L.ElementarySubstructure W} {m r : W} (hm : ∀ z, z ∈ m ↔ z ∈ M)
    (hr : r ∈ Vs (omega : W)) : col m r = r :=
  col_eq_self (isTrans_Vs isOrd_omega) (fun z hz => (hm z).2 (mem_of_mem_Vs_omega hm hz))
    (isTrans_Vs isOrd_omega r hr)

/-- If `L_κ(ℝ)` satisfies a formula at indiscernibles, then so does `L_κ(ℝ*)`. -/
theorem TowerHull.starTr (h : TowerHull l b (opair κ (opair U (opair n (opair c x)))))
    (hl : IsLimWoodin l) (hb : b ∈ condQ l) (hU : IsNrm κ U) (hlκ : l ∈ κ) (hn : n ∈ (omega : W))
    (hc : c ∈ Vs (omega : W)) (hx : x ∈ Rl W) (ht : NrmTr κ U (Rl W) n c x) :
    StarTr l κ U n c x := by
  have hκ := hU.inacc.isLim
  have hω := hl.omega_mem
  -- the parameters belong to `M`
  obtain ⟨hκM, h1⟩ : κ ∈ h.M ∧ opair U (opair n (opair c x)) ∈ h.M :=
    opair_mem_sub h.α_mem
  obtain ⟨hUM, hnM, hcM, hxM⟩ : U ∈ h.M ∧ n ∈ h.M ∧ c ∈ h.M ∧ x ∈ h.M :=
    ⟨(opair_mem_sub h1).1, (opair_mem_sub (opair_mem_sub h1).2).1,
      opair_mem_sub (opair_mem_sub (opair_mem_sub h1).2).2⟩
  have hlM := h.l_mem
  -- the submodels `Y`, `M[C]` and `Y[C]`
  let Y := h.ptY hl.1
  let y := h.ptY'
  have hy : ∀ z, z ∈ y ↔ z ∈ Y := h.mem_ptY' hl.1
  have hMY : ∀ z, z ∈ h.M → z ∈ Y := fun z hz => h.subset_ptY hl.1 hz
  have hC := hU.sInter_mem h.ptY'_leC
  let C : W := sep κ fun α => ∀ Z, Z ∈ U → Z ∈ y → α ∈ Z
  have hCκ : C ⊆ κ := fun z hz => ((mem_sep).1 hz).1
  have hCU : ∀ Z, Z ∈ U → Z ∈ Y → C ⊆ Z := fun Z hZ hZY z hz => ((mem_sep).1 hz).2 Z hZ ((hy Z).2 hZY)
  have hdM := directed_fins h.mem_m hU.isOrd hκM hCκ
  have hdY := directed_fins hy hU.isOrd (hMY κ hκM) hCκ
  let M₁ := hdM.span
  let Y₁ := hdY.span
  let m₁ := spn h.m (fins C)
  let y₁ := spn y (fins C)
  have hm₁ : ∀ z, z ∈ m₁ ↔ z ∈ M₁ := hdM.mem_spn_iff h.mem_m
  have hy₁ : ∀ z, z ∈ y₁ ↔ z ∈ Y₁ := hdY.mem_spn_iff hy
  obtain ⟨E, hE, hEC, hfix⟩ := hU.exists_col_eq hC hCκ
  obtain ⟨hMκ, hME⟩ := hfix m₁ fun z hz => (hm₁ z).2 (subset_span_fins hdM hz)
  obtain ⟨hYκ, hYE⟩ := hfix y₁ fun z hz => (hy₁ z).2 (subset_span_fins hdY hz)
  -- the generic filter and the set `ℝ*`
  obtain ⟨H, S, hS, hR⟩ := h.exists_collapse hl hb
  have hag : ∀ z, z ∈ M₁ → z ⊆ Vs l → z ∈ h.M := fun z hz hzl => by
    refine mem_of_mem_span_fins hdM h.mem_m hU hUM hCκ (fun Z hZ hZM => hCU Z hZ (hMY Z hZM))
      (Sub.succ_mem hlM) (hκ.2.2 l hlκ) hz ?_
    rw [Vs_succ hl.1.1]; exact mem_power.2 hzl
  obtain ⟨H₁, hS₁, hR₁⟩ := exists_generic_of_agree h.mem_m hm₁ (fun z hz => hdM.subset_span hz) hlM hl.1 hω
    hag H hS
  have hRl : ∀ z, z ∈ Rl W → z ∈ Vs l := fun z hz => isTrans_mem_Vs hl.1 (mem_Rl.1 hz).1
    (prod_mem_Vs hl.1 (ord_mem_Vs hl.1 hω) (ord_mem_Vs hl.1 hω))
  have hRY : hS₁.emb (Rstar H₁) = col y₁ (Rl W) := SetModel.ext fun z => by
    rw [hR₁, mem_col]
    constructor
    · rintro ⟨hz, hz'⟩
      have h2 := (h.mem_ptY_iff hl hb hz).2 ((hR z hz).1 hz')
      exact ⟨z, hz, (hy₁ z).2 (hdY.subset_span h2), (col_real hy₁ hz).symm⟩
    · rintro ⟨r, hr, hry, rfl⟩
      rw [col_real hy₁ hr]
      refine ⟨hr, (hR r hr).2 ((h.mem_ptY_iff hl hb hr).1 ?_)⟩
      exact mem_of_mem_span_fins hdY hy hU (hMY U hUM) hCκ hCU (hMY l hlM) hlκ ((hy₁ r).1 hry) (hRl r hr)
  -- homogeneous sets in `M`
  obtain ⟨Z, hZM, hZU, hZκ, hZ⟩ := exists_mem_of_UP (P := fun A (d : Fin 5 → A) Z => Z ∈ d 1 ∧ Z ⊆ d 0 ∧
    ∀ s, s ∈ fins Z → osz s = d 2 → SatL (d 0) (Rl A) (d 3) (d 4) s) (by prove_up) h.M ![κ, U, n, c, x]
      (by intro i; fin_cases i <;> assumption) ht
  obtain ⟨Z', hZM', hZU', hZκ', hZ'⟩ := exists_mem_of_UP (P := fun A (d : Fin 6 → A) Z => Z ∈ d 1 ∧ Z ⊆ d 0 ∧
    ((∀ s, s ∈ fins Z → osz s = d 2 → StarSat A ![d 5, d 0, d 3, d 4, s]) ∨
      ∀ s, s ∈ fins Z → osz s = d 2 → ¬ StarSat A ![d 5, d 0, d 3, d 4, s])) (by
        have h2 : UP.{u} fun A (d : Fin 8 → A) => StarSat A ![d 5, d 0, d 3, d 4, d 7] :=
          up_starSat_vec (f := ![fun _ d => d 5, fun _ d => d 0, fun _ d => d 3, fun _ d => d 4,
            fun _ d => d 7]) fun i => by fin_cases i <;> exact .var _
        refine .and (by prove_up) (.and (by prove_up) (.or ?_ ?_))
        · exact .all (.imp (by prove_up) (.imp (by prove_up) h2))
        · exact .all (.imp (by prove_up) (.imp (by prove_up) h2.not))) h.M ![κ, U, n, c, x, l]
      (by intro i; fin_cases i <;> assumption)
      (hU.exists_homog_fins hn (P := fun s => StarSat ⟨W⟩ ![l, κ, c, x, s]) (by
        have h2 : UP.{u} fun A (d : Fin 5 → A) => StarSat A ![d 0, d 1, d 2, d 3, d 4] :=
          up_starSat_vec (f := ![fun _ d => d 0, fun _ d => d 1, fun _ d => d 2, fun _ d => d 3,
            fun _ d => d 4]) fun i => by fin_cases i <;> exact .var _
        exact (h2.dp ⟨W⟩).subst (t := ![fun _ => l, fun _ => κ, fun _ => c, fun _ => x, fun d => d 0])
          fun i => by fin_cases i <;> first | exact .const _ | exact .var _))
  refine ⟨Z', hZU', hZκ', hZ'.resolve_right fun h2 => ?_⟩
  obtain ⟨s, hs, hsn⟩ := hU.exists_fins hE hn
  have hsC : s ∈ fins C := fins_mono hEC s hs
  refine h2 s (fins_mono (hCU Z' hZU' (hMY Z' hZM')) s hsC) hsn ?_
  have hsat : SatL κ (Rl W) c x s := hZ s (fins_mono (hCU Z hZU (hMY Z hZM)) s hsC) hsn
  have hcol : ∀ m' : W, C ⊆ m' → (∀ α, α ∈ E → col m' α = α) → col m' s = s := fun m' h3 h4 =>
    SetModel.ext fun z => by
      rw [mem_col]
      constructor
      · rintro ⟨α, hα, -, rfl⟩; rwa [h4 α (fins_subset hs α hα)]
      · exact fun hz => ⟨z, hz, h3 z (fins_subset hsC z hz), (h4 z (fins_subset hs z hz)).symm⟩
  -- the comparison in `Y[C]`
  have h3 : SatL κ (col y₁ (Rl W)) c x s := by
    have hsY : s ∈ Y₁ := hdY.point_mem_span hsC
    have hY₁ : ∀ {z}, z ∈ h.M → z ∈ Y₁ := fun hz => hdY.subset_span (hMY _ hz)
    have h4 := (UP.map_iff (P := fun A d => SatL (d 0) (Rl A) (d 1) (d 2) (d 3)) (by prove_up)
      (Sub.inc Y₁) ![⟨κ, hY₁ hκM⟩, ⟨c, hY₁ hcM⟩, ⟨x, hY₁ hxM⟩, ⟨s, hsY⟩]).1 hsat
    have h5 := (Sub.colEmb y₁ hy₁).satL_iff.2 h4
    have h6 : ((Rl Y₁ : Y₁) : W) = Rl W :=
      UT.map_eq (n := 0) (f := fun A _ => Rl A) (by prove_up) (Sub.inc Y₁) ![]
    simp only [Sub.colEmb_apply] at h5
    change SatL (col y₁ κ) (col y₁ ((Rl Y₁ : Y₁) : W)) (col y₁ c) (col y₁ x) (col y₁ s) at h5
    rwa [hYκ, h6, col_hf hy₁ hc, col_real hy₁ hx,
      hcol y₁ (fun z hz => (hy₁ z).2 (subset_span_fins hdY hz)) hYE] at h5
  -- the comparison in the extension of `M[C]`
  have hsM : s ∈ M₁ := hdM.point_mem_span hsC
  have hM₁ : ∀ {z}, z ∈ h.M → z ∈ M₁ := fun hz => hdM.subset_span hz
  have hl₁ : IsOrd (⟨l, hM₁ hlM⟩ : M₁) :=
    (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc M₁) ![⟨l, hM₁ hlM⟩]).1 hl.1.1
  have h4 : StarSat ⟨M₁⟩ ![⟨l, hM₁ hlM⟩, ⟨κ, hM₁ hκM⟩, ⟨c, hM₁ hcM⟩, ⟨x, hM₁ hxM⟩, ⟨s, hsM⟩] := by
    refine (starSat_iff hl₁ H₁).2 (hS₁.emb.satL_iff.1 ?_)
    rw [hS₁.emb_chk, hS₁.emb_chk, hS₁.emb_chk, hS₁.emb_chk, hRY]
    change SatL (col m₁ κ) _ (col m₁ c) (col m₁ x) (col m₁ s)
    rwa [hMκ, col_hf hm₁ hc, col_real hm₁ hx,
      hcol m₁ (fun z hz => (hm₁ z).2 (subset_span_fins hdM hz)) hME]
  have h5 := (UP.starSat.map_iff (Sub.inc M₁) _).2 h4
  convert h5 using 1
  funext i; fin_cases i <;> rfl

end Hull

/-! ### The transfer to the symmetric collapse and to small extensions -/

section Transfer

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l κ U B n c x : V}

/-- If `L_κ(ℝ)` satisfies a formula at indiscernibles, then so does `L_κ(ℝ*)`. -/
theorem NrmTr.starTr (hl : IsLimWoodin l) (hU : IsNrm κ U) (hlκ : l ∈ κ) (hn : n ∈ (omega : V))
    (hc : c ∈ Vs (omega : V)) (hx : x ∈ Rl V) (ht : NrmTr κ U (Rl V) n c x) : StarTr l κ U n c x := by
  obtain ⟨b, hb⟩ := (towerQ l hl.1).isPoset.1
  obtain ⟨W, _, _, _, e, hl', ⟨h⟩⟩ :=
    exists_towerHull (α := opair κ (opair U (opair n (opair c x)))) hl hb
  have hb' : e b ∈ condQ (e l) :=
    (UP.map_iff (P := fun _ c => c 0 ∈ condQ (c 1)) (by prove_up) e ![b, l]).2 hb
  rw [show e (opair κ (opair U (opair n (opair c x)))) =
      opair (e κ) (opair (e U) (opair (e n) (opair (e c) (e x)))) from
    UT.map_eq (f := fun _ d => opair (d 0) (opair (d 1) (opair (d 2) (opair (d 3) (d 4)))))
      (by prove_up) e ![κ, U, n, c, x] ] at h
  have h1 := h.starTr hl' hb' (hU.map e) ((UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) e
    ![l, κ]).2 hlκ) ((UP.map_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) e ![n]).2 hn)
      ((UP.map_iff (P := fun _ c => c 0 ∈ Vs omega) (by prove_up) e ![c]).2 hc)
      ((UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) e ![x]).2 hx)
      ((UP.map_iff (P := fun A c => NrmTr (c 0) (c 1) (Rl A) (c 2) (c 3) (c 4)) (by prove_up) e
        ![κ, U, n, c, x]).2 ht)
  exact (up_starTr.map_iff e ![l, κ, U, n, c, x]).1 h1

/-- **The symmetric collapse.** A formula about a real of `V` and indiscernibles is true in `L_κ(ℝ)`
if and only if it is true in `L_κ(ℝ*)`. -/
theorem nrmTr_iff_rstar (hl : IsLimWoodin l) (hB : NrmBase κ B) (hlκ : l ∈ κ) (hn : n ∈ (omega : V))
    (hc : c ∈ Vs (omega : V)) (hx : x ∈ Rl V) (H : Generic (levyCol l)) :
    NrmTr κ B (Rl V) n c x ↔
      NrmTr (H.chkEmb κ) (H.chkEmb B) (Rstar H) (H.chkEmb n) (H.chkEmb c) (H.chkEmb x) := by
  obtain ⟨U, hU, h1, h2⟩ := hB
  have h3 : ∀ {c}, NrmTr (H.chkEmb κ) (H.chkEmb B) (Rstar H) (H.chkEmb n) (H.chkEmb c) (H.chkEmb x) ↔
      StarTr l κ U n c x := fun {c} => by
    rw [starTr_iff hl.1.1 H]
    refine ⟨.mono fun Z hZ _ => ⟨Z, H.chkEmb.subset_iff.2 h1 _ hZ, Subset.refl _⟩, .mono fun Z hZ _ => ?_⟩
    obtain ⟨Z, hZ, rfl⟩ := H.chkEmb.mem_map.1 hZ
    obtain ⟨C, hC, h4, -⟩ := h2 Z (H.chkEmb.mem_iff.1 hZ)
    exact ⟨_, H.chkEmb.mem_iff.2 hC, H.chkEmb.subset_iff.2 h4⟩
  have h4 : ∀ {c}, c ∈ Vs (omega : V) → NrmTr κ B (Rl V) n c x → StarTr l κ U n c x := fun hc h =>
    ((NrmBase.nrmTr_iff h1 h2).1 h).starTr hl hU hlκ hn hc hx
  rw [h3]
  refine ⟨h4 hc, fun h5 => by_contra fun h6 => ?_⟩
  have hc' : negC c ∈ Vs (omega : V) :=
    opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega (succ_mem_omega (succ_mem_omega empty_mem_omega)))
      (opair_mem_Vs isLim_omega hc (ord_mem_Vs isLim_omega empty_mem_omega))
  obtain ⟨C, hC, hCκ, h7⟩ := h5
  obtain ⟨C', hC', hCκ', h8⟩ := h4 hc' ((NrmBase.nrmTr_neg_iff ⟨U, hU, h1, h2⟩ hn hx).2 h6)
  obtain ⟨s, hs, hsn⟩ := hU.exists_fins (hU.inter_mem hC hC') hn
  have h9 := (starSat_iff hl.1.1 H).1 (h7 s (fins_mono (fun z hz => (mem_inter.1 hz).1) s hs) hsn)
  have h10 := (starSat_iff hl.1.1 H).1 (h8 s (fins_mono (fun z hz => (mem_inter.1 hz).2) s hs) hsn)
  rw [H.chkEmb.map_negC] at h10
  refine (satL_neg_iff (H.chkEmb.isLim_iff.2 hU.inacc.isLim) ?_ ?_).1 h10 h9
  · exact chk_mem_Rstar hl H hx
  · rw [← H.chkEmb.map_fins, H.chkEmb.mem_iff]
    exact fins_mono (fun z hz => hCκ z (mem_inter.1 hz).1) s hs

/-- **Small generic extensions.** A formula about a real of `V` and indiscernibles is true in
`L_κ(ℝ)` for the reals of `V` if and only if it is true for the reals of an extension by a partial
order of size less than `l`. -/
theorem nrmTr_iff_ext (hl : IsLimWoodin l) (hB : NrmBase κ B) (hlκ : l ∈ κ) (hn : n ∈ (omega : V))
    (hc : c ∈ Vs (omega : V)) (hx : x ∈ Rl V) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (G : Generic ℙ)
    (hBG : NrmBase (G.chkEmb κ) (G.chkEmb B)) :
    NrmTr κ B (Rl V) n c x ↔
      NrmTr (G.chkEmb κ) (G.chkEmb B) (Rl G.Ext) (G.chkEmb n) (G.chkEmb c) (G.chkEmb x) := by
  have hlG := hl.ext hℙ G
  obtain ⟨J⟩ : Nonempty (Generic (levyCol (G.chkEmb l))) := by
    obtain ⟨p, hp⟩ := (levyCol (G.chkEmb l)).isPoset.1
    exact ⟨(exists_generic _ hp).choose⟩
  rw [nrmTr_iff_rstar hlG hBG (G.chkEmb.mem_iff.2 hlκ) (G.chkEmb.mem_omega_iff.2 hn)
    (by rw [← G.chkEmb.map_Vs_omega, G.chkEmb.mem_iff]; exact hc) (G.chkEmb.mem_Rl_iff.2 hx) J]
  obtain ⟨ℍ, K, H, S, hS, h⟩ := lemma7_4_case1_claim_collapse hl hℙ G J
  rw [nrmTr_iff_rstar hl hB hlκ hn hc hx H, ← hS.emb.nrmTr_iff, ← K.chkEmb.nrmTr_iff,
    lemma7_4_case1_claim_Rstar hl.1.1 hS h]
  simp only [hS.emb_chk, EndEmb.comp_apply]

end Transfer

end DerivedModel
