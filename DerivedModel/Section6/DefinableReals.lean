module

public import DerivedModel.Basic.HCFormulas
public import DerivedModel.Basic.HCTransfer
public import DerivedModel.Basic.Homogeneous
public import DerivedModel.Section2.MeasureLemmas
public import DerivedModel.Section6.Defs

/-!
# Definable reals in homogeneous extensions

* `UP.sigHom`: one formula defines `SigHom l φ` in all models.
* `exists_chk_of_sigHom`: a real of a homogeneous extension that is `(Σ²₁)^{Hom_{<l}}` in an ordinal
  belongs to `V`. This is the argument of the footnote to Remark 6.3.
* `not_realsSigHom_of_isHomogP`: `RealsSigHom` fails in a homogeneous extension with a new real.
* `exists_new_real_colOm`: an extension by `Col(ω, κ)` has a new real.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The property `∃ B ∈ Hom_{<l}, (HC, ∈, B) ⊨ φ[x]` is defined by one formula in all models. -/
theorem UP.sigHom {n m : ℕ} (φ : (LP 1).BoundedFormula Empty n) {l : ∀ M : ZModel.{u}, (Fin m → M) → M}
    {x : Fin n → ∀ M : ZModel.{u}, (Fin m → M) → M} (hl : UT l) (hx : ∀ i, UT (x i)) :
    UP.{u} fun M c => ∃ B, B ∈ HomLt (l M c) omega ∧ HCSatR ![B] φ fun i => x i M c := by
  refine .ex (.and (.mem (.var _) (UT.HomLt hl.comp_init .omega)) ?_)
  refine (UP.hcSat φ (A := ![fun M c => c (Fin.last m)]) (x := fun i M c => x i M (Fin.init c))
    (fun i => ?_) fun i => (hx i).comp_init).congr fun M c => ?_
  · exact Fin.cases (.var _) (fun i => i.elim0) i
  · refine iff_of_eq (congrArg (fun A => HCSatR A φ _) (funext fun i => ?_))
    exact Fin.cases rfl (fun i => i.elim0) i

theorem sigHom_iff' {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {l : V}
    {φ : (LP 1).BoundedFormula Empty n} {c : Fin n → HC V} : SigHom l φ c ↔
      ∃ B, B ∈ HomLt l omega ∧ HCSatR ![B] φ fun i => (c i).1 :=
  exists_congr fun _ => and_congr_right fun _ => hcSatR_iff.symm

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V]

/-- **Definable reals of a homogeneous extension.** A real of `V[G]` that is `(Σ²₁)^{Hom_{<l}}` in
an ordinal, for an ordinal `l` of `V`, belongs to `V`, if `ℙ` is homogeneous. -/
theorem exists_chk_of_sigHom {ℙ : ForcingNotion V} (hh : IsHomogP ℙ) (G : Generic ℙ) {l : V}
    {x : HC G.Ext} (hx : x.1 ∈ Rl G.Ext) {φ : (LP 1).BoundedFormula Empty 2} {α : HC G.Ext}
    (hα : IsOrd α.1)
    (h : ∀ y : HC G.Ext, y.1 ∈ Rl G.Ext → (SigHom (G.chkEmb l) φ ![α, y] ↔ y = x)) :
    ∃ y, x.1 = G.chkEmb y := by
  obtain ⟨α₀, hα₀⟩ := G.exists_eq_chk_of_isOrd hα
  have hQ : UP.{u} fun M (c : Fin 3 → M) => ∃ y, y ∈ Rl M ∧
      (∃ B, B ∈ HomLt (c 1) omega ∧ HCSatR ![B] φ ![c 2, y]) ∧ c 0 ∈ y := by
    refine .ex (.and (by prove_up) (.and ?_ (.mem (.var 0) (.var 3))))
    refine (UP.sigHom φ (l := fun M c => c 1) (x := ![fun M c => c 2, fun M c => c 3]) (.var _)
      fun i => ?_).congr fun M c => ?_
    · refine Fin.cases (.var _) (fun i => ?_) i
      exact Fin.cases (.var _) (fun i => i.elim0) i
    · refine exists_congr fun B => and_congr_right fun _ =>
        iff_of_eq (congrArg (HCSatR _ φ) (funext fun i => ?_))
      refine Fin.cases rfl (fun i => ?_) i
      exact Fin.cases rfl (fun i => i.elim0) i
  refine hh.exists_ground G hQ ![l, α₀] (prod omega omega) (fun z hz => ?_) fun w hw => ?_
  · rw [G.chkEmb.map_prod, G.chkEmb.map_omega]
    exact (mem_Rl.1 hx).1 z hz
  · have key : ∀ y : HC G.Ext, ((∃ B, B ∈ HomLt (G.chkEmb l) omega ∧
        HCSatR ![B] φ ![G.chkEmb α₀, y.1]) ↔ SigHom (G.chkEmb l) φ ![α, y]) := fun y => by
      rw [sigHom_iff']
      refine exists_congr fun B => and_congr_right fun _ =>
        iff_of_eq (congrArg (HCSatR _ φ) (funext fun i => ?_))
      refine Fin.cases hα₀ (fun i => ?_) i
      exact Fin.cases rfl (fun i => i.elim0) i
    change G.chkEmb w ∈ x.1 ↔ ∃ y, y ∈ Rl G.Ext ∧ (∃ B, B ∈ HomLt (G.chkEmb l) omega ∧
      HCSatR ![B] φ ![G.chkEmb α₀, y]) ∧ G.chkEmb w ∈ y
    constructor
    · exact fun h1 => ⟨x.1, hx, (key x).2 ((h x hx).2 rfl), h1⟩
    · rintro ⟨y, hy, h1, h2⟩
      have h3 := (h ⟨y, isHC_real hy⟩ hy).1 ((key ⟨y, isHC_real hy⟩).1 h1)
      rwa [← h3]

/-- In a homogeneous extension with a new real, some real is not `(Σ²₁)^{Hom_{<l}}` in a countable
ordinal. -/
theorem not_realsSigHom_of_isHomogP {ℙ : ForcingNotion V} (hh : IsHomogP ℙ) (G : Generic ℙ) (l : V)
    (hnew : ∃ x, x ∈ Rl G.Ext ∧ ∀ y, x ≠ G.chkEmb y) : ¬ RealsSigHom (G.chkEmb l) := fun h => by
  obtain ⟨x, hx, hx'⟩ := hnew
  obtain ⟨φ, α, hα, h1⟩ := h ⟨x, isHC_real hx⟩ hx
  obtain ⟨y, hy⟩ := exists_chk_of_sigHom hh G (x := ⟨x, isHC_real hx⟩) hx hα h1
  exact hx' y hy

omit [Countable V] in
/-- A finite partial function on `ω` is not total. -/
theorem exists_notMem_dom_omP {κ p : V} (hp : p ∈ omP κ) : ∃ n, n ∈ (omega : V) ∧ n ∉ dom p := by
  by_contra hcon
  push Not at hcon
  have h1 : repl p pfst ∈ fins (omega : V) := repl_mem_fins (mem_omP.1 hp).1 fun z hz => by
    obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (fins_subset (mem_omP.1 hp).1 z hz)
    rwa [pfst_opair]
  refine not_omega_leC_of_mem_fins h1 (leC_of_subset fun n hn => ?_)
  obtain ⟨b, hb⟩ := mem_dom.1 (hcon n hn)
  exact (mem_repl).2 ⟨_, hb, by rw [pfst_opair]⟩

omit [Countable V] in
/-- An extension by `Col(ω, κ)` has a new real, if `κ` has two elements: the set of the arguments at
which the generic function has a given value. -/
theorem exists_new_real_colOm {κ : V} (h : ∃ a b, a ∈ κ ∧ b ∈ κ ∧ a ≠ b) (G : Generic (colOm κ)) :
    ∃ x, x ∈ Rl G.Ext ∧ ∀ y, x ≠ G.chkEmb y := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have hF := isFinFun_colOm κ
  have hd : DT fun c : Fin 1 → G.Ext => if ∃ p, p ∈ G.gen ∧ opair (c 0) (G.chkEmb a) ∈ p then
      succ (∅ : G.Ext) else ∅ := .ite (by prove_def) (by prove_def) (by prove_def)
  let x : G.Ext := lam omega fun n => if ∃ p, p ∈ G.gen ∧ opair n (G.chkEmb a) ∈ p then
    succ (∅ : G.Ext) else ∅
  have hx : ∀ n, n ∈ (omega : V) → ((∃ p, p ∈ G ∧ opair n a ∈ p) ↔ app x (G.chkEmb n) ≠ ∅) := by
    intro n hn
    have h1 : (∃ p, p ∈ G.gen ∧ opair (G.chkEmb n) (G.chkEmb a) ∈ p) ↔ ∃ p, p ∈ G ∧ opair n a ∈ p := by
      constructor
      · rintro ⟨p, hp, h2⟩
        obtain ⟨p', hp', rfl⟩ := G.mem_gen.1 hp
        refine ⟨p', hp', ?_⟩
        change _ ∈ G.chkEmb p' at h2
        rwa [← G.chkEmb.map_opair, G.chkEmb.mem_iff] at h2
      · rintro ⟨p, hp, h2⟩
        exact ⟨G.chkEmb p, G.chk_mem_gen.2 hp, by
          rw [← G.chkEmb.map_opair, G.chkEmb.mem_iff]; exact h2⟩
    rw [app_lam (G.chkEmb.mem_omega_iff.2 hn) hd, ← h1]
    by_cases h2 : ∃ p, p ∈ G.gen ∧ opair (G.chkEmb n) (G.chkEmb a) ∈ p
    · rw [ite_eq_left h2]; exact iff_of_true h2 (succ_ne_empty _)
    · rw [ite_eq_right h2]; exact iff_of_false h2 fun h3 => h3 rfl
  refine ⟨x, mem_Rl.2 (isFunc_lam (fun n _ => ?_) hd), fun y hy => ?_⟩
  · by_cases h2 : ∃ p, p ∈ G.gen ∧ opair n (G.chkEmb a) ∈ p
    · rw [ite_eq_left h2]; exact succ_mem_omega empty_mem_omega
    · rw [ite_eq_right h2]; exact empty_mem_omega
  · rw [hy] at hx
    have hy' : ∀ n, app (G.chkEmb y) (G.chkEmb n) ≠ ∅ ↔ app y n ≠ ∅ := fun n => by
      rw [← G.chkEmb.map_app, ← G.chkEmb.map_empty, Ne, G.chkEmb.eq_iff]
    obtain ⟨q₀, hq₀⟩ := G.exists_mem
    obtain ⟨r, hr, -, n, hn, h1⟩ := G.meets_below
      (D := fun r => ∃ n, n ∈ (omega : V) ∧ (opair n a ∈ r ∧ app y n = ∅ ∨
        opair n b ∈ r ∧ app y n ≠ ∅)) (by prove_def) hq₀ fun q hq => by
      obtain ⟨n, hn, hnq⟩ := exists_notMem_dom_omP hq.1
      have hs : ∀ c, c ∈ κ → upair (opair n c) (opair n c) ∈ omP κ := fun c hc => by
        have hm : ∀ {w}, w ∈ upair (opair n c) (opair n c) ↔ w = opair n c := by simp
        exact mem_omP.2 ⟨singleton_mem_fins (opair_mem_prod.2 ⟨hn, hc⟩), fun m u w h1 h2 => by
          rw [(opair_inj.1 (hm.1 h1)).2, (opair_inj.1 (hm.1 h2)).2]⟩
      have h2 : ∀ c, c ∈ κ → Le (omP κ) (omR κ) (mdf q (upair (opair n c) (opair n c))) q ∧
          opair n c ∈ mdf q (upair (opair n c) (opair n c)) := fun c hc =>
        ⟨le_omR.2 ⟨hF.mod _ _ hq.1 (hs c hc), hq.1, subset_mdf⟩,
          mem_mdf.2 (.inr ⟨by simp, by rwa [pfst_opair]⟩)⟩
      by_cases h3 : app y n = ∅
      · exact ⟨_, (h2 a ha).1, n, hn, .inl ⟨(h2 a ha).2, h3⟩⟩
      · exact ⟨_, (h2 b hb).1, n, hn, .inr ⟨(h2 b hb).2, h3⟩⟩
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hy' n).1 ((hx n hn).1 ⟨r, hr, h1⟩) h2
    · obtain ⟨p, hp, h3⟩ := (hx n hn).2 ((hy' n).2 h2)
      obtain ⟨s, hs, h4, h5⟩ := hF.exists_sup G hr hp
      exact hab ((mem_omP.1 (G.mem_P hs)).2 n a b (h5 _ h3) (h4 _ h1))

end DerivedModel
