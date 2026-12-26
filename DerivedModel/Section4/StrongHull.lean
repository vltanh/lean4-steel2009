module

public import SetModel

/-!
# Small trees with the same projection in the extensions by small forcing

Let `κ` be an inaccessible cardinal. For every tree `T` on `ω × Z` there is a tree `T₀` on `ω × κ`
that has the same projection in the generic extensions by the forcing notions in `V_κ`
(`exists_hullTree`). The tree `T₀` is a copy of the restriction of `T` to a set of size at most `κ`
that is closed under names of branches: if a condition `p` forces that a name `τ` of a real in `V_κ`
has a branch through `T`, then all possible values of the digits of one such branch belong to the
set.

`EqBelow κ T X S Z` says that all forcing notions in `V_κ` force `p[T] = p[S]`. It is given by one
formula in all models (`UP.eqBelow`), so an elementary embedding preserves it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel

universe u

theorem UP.eq_proj :
    UP.{u} fun _ (c : Fin 4 → _) => proj (c 0) (c 1) = proj (c 2) (c 3) := by prove_up

theorem UP.isBranch₄ :
    UP.{u} fun _ (c : Fin 4 → _) => IsBranch (c 2) (c 3) (c 0) (c 1) := by prove_up

theorem UP.app_eq₃ : UP.{u} fun _ (c : Fin 3 → _) => app (c 0) (c 1) = c 2 := by prove_up

/-- A formula that says that the projections of two trees are equal. -/
noncomputable def eqF : L.BoundedFormula Empty 4 := UP.eq_proj.{u}.choose

/-- A formula that says that one set is a branch over a real. -/
noncomputable def brF : L.BoundedFormula Empty 4 := UP.isBranch₄.{u}.choose

/-- A formula for the value of a function. -/
noncomputable def apF : L.BoundedFormula Empty 3 := UP.app_eq₃.{u}.choose

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The condition `p` forces that the trees `T` on `ω × X` and `S` on `ω × Z` have the same
projection. -/
def EqP (P R p T X S Z : V) : Prop := Forces P R eqF.{u} p ![chk T, chk X, chk S, chk Z]

@[defnu] protected theorem UP.eqP {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) :
    UP fun A c => EqP (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by
  refine (UP.forces eqF.{u} (v := ![fun A c => chk (f₄ A c), fun A c => chk (f₅ A c),
    fun A c => chk (f₆ A c), fun A c => chk (f₇ A c)]) h₁ h₂ h₃ ?_).congr fun A c =>
      iff_of_eq (congrArg (Forces (f₁ A c) (f₂ A c) eqF.{u} (f₃ A c)) ?_)
  · intro i; fin_cases i
    · exact h₄.chk
    · exact h₅.chk
    · exact h₆.chk
    · exact h₇.chk
  · ext i; fin_cases i <;> rfl

/-- The forcing notions in `V_κ` force that the trees `T` on `ω × X` and `S` on `ω × Z` have the
same projection. -/
def EqBelow (κ T X S Z : V) : Prop :=
  ∀ P, P ∈ Vs κ → ∀ R, R ∈ Vs κ → IsPoset P R → ∀ p, p ∈ P → EqP P R p T X S Z

theorem UP.eqBelow : UP.{u} fun _ (c : Fin 5 → _) => EqBelow (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold EqBelow; prove_up

theorem EqBelow.proj_eq {κ T X S Z : V} (h : EqBelow κ T X S Z) {ℙ : ForcingNotion V}
    (hP : ℙ.P ∈ Vs κ) (hR : ℙ.R ∈ Vs κ) (G : Generic ℙ) :
    proj (G.chkEmb T) (G.chkEmb X) = proj (G.chkEmb S) (G.chkEmb Z) := by
  obtain ⟨p, hp⟩ := G.exists_mem
  have h1 := (G.realize_iff eqF.{u} ![chk T, chk X, chk S, chk Z]).2
    ⟨p, hp, h _ hP _ hR ℙ.isPoset p (G.mem_P hp)⟩
  rw [show (fun j => G.val ((![chk T, chk X, chk S, chk Z] : Fin 4 → V) j)) =
    ![G.chkEmb T, G.chkEmb X, G.chkEmb S, G.chkEmb Z] from by funext j; fin_cases j <;> rfl] at h1
  exact (UP.eq_proj.{u}.choose_spec ⟨G.Ext⟩ ![G.chkEmb T, G.chkEmb X, G.chkEmb S, G.chkEmb Z]).2 h1

theorem eqBelow_of_forall [Countable V] {κ T X S Z : V} (h : ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs κ →
    ℙ.R ∈ Vs κ → ∀ G : Generic ℙ,
      proj (G.chkEmb T) (G.chkEmb X) = proj (G.chkEmb S) (G.chkEmb Z)) : EqBelow κ T X S Z := by
  intro P hP R hR hPR p hp
  refine (forces_iff (ℙ := ⟨P, R, hPR⟩)).2 ⟨hp, fun G _ => ?_⟩
  rw [show (fun j => G.val ((![chk T, chk X, chk S, chk Z] : Fin 4 → V) j)) =
    ![G.chkEmb T, G.chkEmb X, G.chkEmb S, G.chkEmb Z] from by funext j; fin_cases j <;> rfl]
  exact (UP.eq_proj.{u}.choose_spec ⟨G.Ext⟩ ![G.chkEmb T, G.chkEmb X, G.chkEmb S, G.chkEmb Z]).1
    (h ⟨P, R, hPR⟩ hP hR G)

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **The Skolem hull argument.** For an inaccessible cardinal `κ`, every tree on `ω × Z` has the
projection of a tree on `ω × κ` in the generic extensions by the forcing notions in `V_κ`. -/
theorem exists_hullTree [Countable V] {κ T Z : V} (hκ : IsInacc κ) (hT : IsTreeOn T Z) :
    ∃ T₀, IsTreeOn T₀ κ ∧ EqBelow κ T₀ κ T Z := by
  have hl := hκ.isLim
  have hω : (omega : V) ∈ Vs κ := ord_mem_Vs hl hκ.2.1
  -- the names of the branches
  let Q : V → V → Prop := fun e σ => Forces (pfst (pfst e)) (psnd (pfst e)) brF.{u} (pfst (psnd e))
    ![selN (psnd (psnd e)), σ, chk T, chk Z]
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun {n f g} hf hg => by
    refine (DP.forces brF.{u} (v := ![fun c => selN (psnd (psnd (f c))), g, fun _ => chk T,
      fun _ => chk Z]) hf.pfst.pfst hf.pfst.psnd hf.psnd.pfst ?_).congr fun c =>
        iff_of_eq (congrArg (Forces _ _ brF.{u} _) ?_)
    · intro i; fin_cases i
      · exact hf.psnd.psnd.selN
      · exact hg
      · exact .const _
      · exact .const _
    · ext i; fin_cases i <;> rfl
  obtain ⟨σ, -, hσ⟩ := exists_fn (R := fun e s => (∃ s', Q e s') → Q e s) (Vs κ) fun e _ => by
    by_cases h : ∃ s, Q e s
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  -- the possible values of their digits
  let D : V → V → Prop := fun w z => Forces (pfst (pfst (pfst w))) (psnd (pfst (pfst w))) apF.{u}
    (psnd (psnd w)) ![app σ (pfst w), chk (pfst (psnd w)), chk z]
  have hD : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) :=
    fun {n f g} hf hg => by
    refine (DP.forces apF.{u} (v := ![fun c => app σ (pfst (f c)), fun c => chk (pfst (psnd (f c))),
      fun c => chk (g c)]) hf.pfst.pfst.pfst hf.pfst.pfst.psnd hf.psnd.psnd ?_).congr fun c =>
        iff_of_eq (congrArg (Forces _ _ apF.{u} _) ?_)
    · intro i; fin_cases i
      · exact (DT.const σ).app hf.pfst
      · exact hf.psnd.pfst.chk
      · exact hg.chk
    · ext i; fin_cases i <;> rfl
  obtain ⟨ζ, -, hζ⟩ := exists_fn (R := fun w z => (∃ z', D w z') → D w z) (Vs κ) fun w _ => by
    by_cases h : ∃ s, D w s
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  let Z₀ : V := sep Z fun z => ∃ w, w ∈ Vs κ ∧ z = app ζ w
  have hZ₀ : Z₀ ≼ᶜ κ := (leC_of_surj (x := Vs κ) (F := app ζ) fun z hz => by
    obtain ⟨-, w, hw, h⟩ := (mem_sep).1 hz; exact ⟨w, hw, h.symm⟩).trans hκ.Vs_leC
  let T' : V := sep T fun z => psnd z ∈ FinSeq Z₀
  have hT'm : ∀ {s t}, opair s t ∈ T' ↔ opair s t ∈ T ∧ t ∈ FinSeq Z₀ := fun {s t} => by
    rw [mem_sep, psnd_opair]
  have hT' : IsTreeOn T' Z₀ := by
    refine ⟨fun z hz => ?_, fun s t n h hn => ?_⟩
    · obtain ⟨h1, h2⟩ := (mem_sep).1 hz
      obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 z h1
      rw [psnd_opair] at h2
      obtain ⟨-, h3⟩ := mem_FinSeq_dom h2
      rw [ht.dom_eq] at h3
      exact ⟨n, hn, s, t, hs, h3, rfl⟩
    · obtain ⟨h1, h2⟩ := hT'm.1 h
      have h3 := hT.2 _ _ _ h1 hn
      obtain ⟨m, hm, -, h4⟩ := hT.exists_of_mem h3
      refine hT'm.2 ⟨h3, mem_FinSeq.2 ⟨m, hm, fun z hz => ?_, h4.2⟩⟩
      obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (h4.1 z hz)
      have h5 := (mem_FinSeq_dom h2).2.1 _ (rst_subset _ hz)
      exact opair_mem_prod.2 ⟨ha, (opair_mem_prod.1 h5).2⟩
  obtain ⟨f, hf⟩ := hZ₀
  refine ⟨ordTree f T' Z₀ κ, isTreeOn_ordTree _ _ _ _, eqBelow_of_forall fun ℙ hP hR G => ?_⟩
  rw [G.chkEmb.proj_ordTree hT' hf]
  let i := G.chkEmb
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hx, y, hy, h⟩ := mem_proj.1 hx
    refine mem_proj.2 ⟨hx, y, ⟨fun z hz => ?_, hy.2⟩, fun n hn => ?_⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hy.1 z hz)
      exact opair_mem_prod.2 ⟨ha, i.subset_iff.2 (fun z hz => ((mem_sep).1 hz).1 : Z₀ ⊆ Z) _ hb⟩
    · exact i.subset_iff.2 (fun z hz => ((mem_sep).1 hz).1 : T' ⊆ T) _ (h n hn)
  · obtain ⟨hx, y, hy⟩ := mem_proj.1 hx
    obtain ⟨ρ, rfl⟩ := G.val_surjective y
    obtain ⟨τ, hτ, rfl⟩ := G.exists_sel_eq (X := prod omega omega) (x := x) (by
      rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact hx.1)
    have hbr : ∀ ρ, IsBranch (i T) (i Z) (G.sel τ) (G.val ρ) ↔
        ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R brF.{u} p ![selN τ, ρ, chk T, chk Z] := fun ρ => by
      have h1 := G.realize_iff brF.{u} ![selN τ, ρ, chk T, chk Z]
      rw [show (fun j => G.val ((![selN τ, ρ, chk T, chk Z] : Fin 4 → V) j)) =
        ![G.sel τ, G.val ρ, i T, i Z] from by funext j; fin_cases j <;> rfl] at h1
      exact (UP.isBranch₄.{u}.choose_spec ⟨G.Ext⟩ ![G.sel τ, G.val ρ, i T, i Z]).trans h1
    have hap : ∀ ρ n z, app (G.val ρ) (i n) = i z ↔
        ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R apF.{u} p ![ρ, chk n, chk z] := fun ρ n z => by
      have h1 := G.realize_iff apF.{u} ![ρ, chk n, chk z]
      rw [show (fun j => G.val ((![ρ, chk n, chk z] : Fin 3 → V) j)) =
        ![G.val ρ, i n, i z] from by funext j; fin_cases j <;> rfl] at h1
      exact (UP.app_eq₃.{u}.choose_spec ⟨G.Ext⟩ ![G.val ρ, i n, i z]).trans h1
    obtain ⟨p, hp, h1⟩ := (hbr ρ).1 hy
    have hpκ : ∀ {q}, q ∈ G → q ∈ Vs κ := fun hq => isTrans_Vs hl.1 _ hP _ (G.mem_P hq)
    have hτκ : τ ∈ Vs κ := isTrans_mem_Vs hl hτ (prod_mem_Vs hl (prod_mem_Vs hl hω hω) hP)
    let e : V := opair (opair ℙ.P ℙ.R) (opair p τ)
    have he : e ∈ Vs κ := opair_mem_Vs hl (opair_mem_Vs hl hP hR) (opair_mem_Vs hl (hpκ hp) hτκ)
    have h2 : Q e (app σ e) := hσ e he ⟨ρ, by simpa [Q, e] using h1⟩
    let y : G.Ext := G.val (app σ e)
    have hy : IsBranch (i T) (i Z) (G.sel τ) y := (hbr _).2 ⟨p, hp, by simpa [Q, e] using h2⟩
    have hyZ : IsFunc y omega (i Z₀) := hy.1.isFn.isFunc fun n hn => by
      obtain ⟨z, hz, h3⟩ := i.mem_map.1 (hy.1.app_mem hn)
      obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
      obtain ⟨q, hq, h4⟩ := (hap _ _ _).1 h3
      let w : V := opair e (opair n q)
      have hw : w ∈ Vs κ :=
        opair_mem_Vs hl he (opair_mem_Vs hl (isTrans_Vs hl.1 _ hω _ hn') (hpκ hq))
      have h5 : D w (app ζ w) := hζ w hw ⟨z, by simpa [D, w, e] using h4⟩
      have h6 : app y (i n) = i (app ζ w) := (hap _ _ _).2 ⟨q, hq, by simpa [D, w, e] using h5⟩
      have h7 := i.eq_iff.1 (h3.symm.trans h6)
      rw [h3, i.mem_iff]
      exact (mem_sep).2 ⟨hz, w, hw, h7⟩
    refine mem_proj.2 ⟨hx, y, hyZ, fun n hn => ?_⟩
    obtain ⟨z, hz, h3⟩ := i.mem_map.1 (hy.2 n hn)
    obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := hT.1 z hz
    rw [i.map_opair, opair_inj] at h3
    rw [h3.1, h3.2, ← i.map_opair, i.mem_iff]
    refine hT'm.2 ⟨hz, mem_FinSeq.2 ⟨m, hm, fun z hz => ?_, ht.2⟩⟩
    obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (ht.1 z hz)
    have h4 : opair (i a) (i b) ∈ rst y n := by rw [h3.2, ← i.map_opair, i.mem_iff]; exact hz
    have h5 := hyZ.1 _ (rst_subset _ h4)
    exact opair_mem_prod.2 ⟨ha, i.mem_iff.1 (opair_mem_prod.1 h5).2⟩

end SetModel
