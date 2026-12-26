module

public import DerivedModel.Basic.ForcedSets
public import DerivedModel.Basic.UniformEvaluation
public import DerivedModel.Section2.AbsComplFormula
public import DerivedModel.Section7.Rstar

/-!
# The set `Hom*`

The sets `p[T] ∩ ℝ*`, for the trees `T` that are `l`-absolutely complemented in some `V[G ↾ α]`,
`α < l`, form a set of `V[G]` (`mem_Homstar`). The filter `G ↾ α` contains a condition that forces the
tree to be absolutely complemented, so membership is decided by a definable relation of `V` between
names and conditions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V}

omit [Countable V] in
theorem IsRestr.mem_iff {G : Generic (levyCol l)} {K : Generic (levyCol α)} (h : IsRestr G K)
    {p : V} : p ∈ K ↔ p ∈ G ∧ p ∈ colP α := by
  rw [← IsImg.mem_iff h, mem_gRestr]
  constructor
  · rintro ⟨q, h1, h2, h3⟩; rw [G.chkEmb.eq_iff.1 h3]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨p, h1, h2, rfl⟩

omit [Countable V] in
theorem IsRestr.emb_val {G : Generic (levyCol l)} {K : Generic (levyCol α)} (h : IsRestr G K)
    (a : V) : h.emb (K.val a) = ev (gRestr G α) (G.chkEmb a) := IsImg.emb_val h a

/-- The set `A` is in `Hom*` if and only if a condition in `G ↾ α`, for some `α < l`, forces the tree
given by a name `t` to be absolutely complemented, and `A` is its projection. -/
theorem isHomstar_iff (hl : IsOrd l) {χ : L.BoundedFormula Empty 4}
    (hχ : ∀ (V : Type u) [L.Structure V] [IsZF V] [Countable V] (c : Fin 4 → V),
      IsAbsCompl (c 0) (c 1) (c 2) (c 3) ↔ χ.Realize Empty.elim c)
    (G : Generic (levyCol l)) (A : G.Ext) : IsHomstar G A ↔ ∃ α, α ∈ l ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧
      ∃ t y, Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧
        A = proj (ev (gRestr G α) (G.chkEmb t)) (ev (gRestr G α) (G.chkEmb y)) ∩ Rstar G := by
  have key : ∀ {α} (K : Generic (levyCol α)) (y t : V), IsAbsCompl (K.chkEmb l) omega (K.val y)
      (K.val t) ↔ χ.Realize Empty.elim fun i => K.val (![chk l, chk omega, y, t] i) := by
    intro α K y t
    rw [← K.chkEmb.map_omega]
    refine (hχ K.Ext ![K.chkEmb l, K.chkEmb omega, K.val y, K.val t]).trans (iff_of_eq ?_)
    congr 1; ext i; fin_cases i <;> rfl
  refine exists_congr fun α => and_congr_right fun hα => ?_
  constructor
  · rintro ⟨K, h, Y, T, h1, h2⟩
    obtain ⟨y, rfl⟩ := K.val_surjective Y
    obtain ⟨t, rfl⟩ := K.val_surjective T
    obtain ⟨p, hp, h3⟩ := (K.realize_iff χ _).1 ((key K y t).1 h1)
    refine ⟨p, (h.mem_iff.1 hp).1, (h.mem_iff.1 hp).2, t, y, h3, ?_⟩
    rw [h2, h.emb_val, h.emb_val]
  · rintro ⟨p, hp, hpα, t, y, h3, h2⟩
    obtain ⟨K, h⟩ := exists_isRestr G (hl.mem hα) (hl.1 _ hα)
    refine ⟨K, h, K.val y, K.val t, (key K y t).2 ((K.realize_iff χ _).2
      ⟨p, h.mem_iff.2 ⟨hp, hpα⟩, h3⟩), ?_⟩
    rw [h2, h.emb_val, h.emb_val]

/-- **The set `Hom*`** belongs to `V[G]`. -/
theorem exists_Homstar (hl : IsOrd l) (G : Generic (levyCol l)) :
    ∃ b : G.Ext, ∀ A, A ∈ b ↔ A ∈ power (Rstar G) ∧ IsHomstar G A := by
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  obtain ⟨ρ, hρ⟩ := G.val_surjective (Rstar G)
  -- the forced statement about the value of a name `σ`
  have hUP : UP.{u} fun M (c : Fin 6 → M) => c 0 =
      proj (ev (c 1 ∩ c 2) (c 3)) (ev (c 1 ∩ c 2) (c 4)) ∩ c 5 := by prove_up
  obtain ⟨ψ, hψ⟩ := hUP
  refine exists_set_of_forced G _ (S := fun σ q => ∃ α, α ∈ l ∧ ∃ p, p ∈ colP α ∧ p ⊆ q ∧ ∃ t y,
      Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧
      Forces (colP l) (colR l) ψ q ![σ, genN (colP l), chk (colP α), chk t, chk y, ρ]) ?_
    fun σ _ => ?_
  · refine DP.ex (DP.and (by prove_def) (DP.ex (DP.and (by prove_def) (DP.and (by prove_def)
      (DP.ex (DP.ex (DP.and (DP.forces χ (by prove_def) (by prove_def) (by prove_def) fun i => ?_)
        (DP.forces ψ (.const _) (.const _) (by prove_def) fun i => ?_))))))))
    · fin_cases i <;> prove_def
    · fin_cases i <;> prove_def
  have key : ∀ α t y : V, G.val σ = proj (ev (gRestr G α) (G.chkEmb t))
      (ev (gRestr G α) (G.chkEmb y)) ∩ Rstar G ↔ ψ.Realize Empty.elim fun i =>
        G.val (![σ, genN (colP l), chk (colP α), chk t, chk y, ρ] i) := fun α t y => by
    rw [← hρ]
    refine (hψ ⟨G.Ext⟩ ![G.val σ, G.gen, G.chkEmb (colP α), G.chkEmb t, G.chkEmb y, G.val ρ]).trans
      (iff_of_eq ?_)
    congr 1; ext i; fin_cases i <;> rfl
  rw [isHomstar_iff hl hχ]
  constructor
  · rintro ⟨α, hα, p, hp, hpα, t, y, h1, h2⟩
    obtain ⟨q, hq, h3⟩ := (G.realize_iff ψ _).1 ((key α t y).1 h2)
    obtain ⟨r, hr, h4, h5⟩ := G.dir hp hq
    exact ⟨r, hr, α, hα, p, hpα, (le_colR.1 h4).2.2, t, y, h1, h3.mono (levyCol l).isPoset h5⟩
  · rintro ⟨q, hq, α, hα, p, hpα, hpq, t, y, h1, h2⟩
    exact ⟨α, hα, p, G.up hq (le_colR.2 ⟨G.mem_P hq, colP_mono (hl.1 _ hα) _ hpα, hpq⟩), hpα, t, y,
      h1, (key α t y).2 ((G.realize_iff ψ _).2 ⟨q, hq, h2⟩)⟩

theorem mem_Homstar (hl : IsOrd l) (G : Generic (levyCol l)) {A : G.Ext} :
    A ∈ Homstar G ↔ IsHomstar G A := by
  rw [Homstar, mem_cut (exists_Homstar hl G), mem_power]
  exact and_iff_right_of_imp fun ⟨_, _, _, _, _, _, _, h⟩ x hx =>
    (mem_inter.1 (h ▸ hx)).2

end DerivedModel
