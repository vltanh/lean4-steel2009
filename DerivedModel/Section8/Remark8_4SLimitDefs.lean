module

public import DerivedModel.Section7.Homstar

/-!
# The image of `Hom_{<l}` in a symmetric collapse below `l`

Let `κ < l` be limits of Woodin cardinals and let `G` be a generic filter on `Col(ω, <κ)`. This module defines the set
`HomSym l G` of the sets `p[T] ∩ ℝ*_κ`, where `T` is a tree in some `V[G ↾ α]`, `α < κ`, that is `l`-absolutely
complemented in `V[G ↾ α]`. The ordinal `κ` bounds the models that contain the trees, and `l` bounds the forcing notions
for which the trees are complements. For `κ = l` this is the set `Hom*` of Section 7.

If `Hom_{<l}` is sealed, then `HomSym l G` is the image of `Hom_{<l}` under the direct limit of the generic ultrapowers
by the countable towers at the Woodin cardinals below `κ`. This is a step of the reflection theorem of Remark 8.4 for
singular `Θ`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, statement (16.1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {κ : V}

/-- The set `A` of `V[G]` is `p[T] ∩ ℝ*` for a tree `T` on some `ω × Y` that belongs to `V[G ↾ α]` for some `α < κ` and
is `l`-absolutely complemented there. -/
noncomputable def IsHomSym (l : V) (G : Generic (levyCol κ)) (A : G.Ext) : Prop :=
  ∃ α, α ∈ κ ∧ ∃ (K : Generic (levyCol α)) (h : IsRestr G K) (Y T : K.Ext),
    IsAbsCompl (K.chkEmb l) omega Y T ∧ A = proj (h.emb T) (h.emb Y) ∩ Rstar G

/-- The set of the sets `p[T] ∩ ℝ*`, where `T` is `l`-absolutely complemented in some `V[G ↾ α]`, `α < κ`. -/
noncomputable def HomSym (l : V) (G : Generic (levyCol κ)) : G.Ext :=
  cut (power (Rstar G)) (IsHomSym l G)

/-- The set `A` is in `HomSym l G` if and only if a condition in `G ↾ α`, for some `α < κ`, forces the tree given by a
name `t` to be `l`-absolutely complemented, and `A` is its projection. -/
theorem isHomSym_iff (hκ : IsOrd κ) {χ : L.BoundedFormula Empty 4}
    (hχ : ∀ (V : Type u) [L.Structure V] [IsZF V] [Countable V] (c : Fin 4 → V),
      IsAbsCompl (c 0) (c 1) (c 2) (c 3) ↔ χ.Realize Empty.elim c)
    (l : V) (G : Generic (levyCol κ)) (A : G.Ext) : IsHomSym l G A ↔ ∃ α, α ∈ κ ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧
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
    obtain ⟨K, h⟩ := exists_isRestr G (hκ.mem hα) (hκ.1 _ hα)
    refine ⟨K, h, K.val y, K.val t, (key K y t).2 ((K.realize_iff χ _).2
      ⟨p, h.mem_iff.2 ⟨hp, hpα⟩, h3⟩), ?_⟩
    rw [h2, h.emb_val, h.emb_val]

/-- The set `HomSym l G` belongs to `V[G]`. -/
theorem exists_homSym (hκ : IsOrd κ) (l : V) (G : Generic (levyCol κ)) :
    ∃ b : G.Ext, ∀ A, A ∈ b ↔ A ∈ power (Rstar G) ∧ IsHomSym l G A := by
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  obtain ⟨ρ, hρ⟩ := G.val_surjective (Rstar G)
  have hUP : UP.{u} fun M (c : Fin 6 → M) => c 0 =
      proj (ev (c 1 ∩ c 2) (c 3)) (ev (c 1 ∩ c 2) (c 4)) ∩ c 5 := by prove_up
  obtain ⟨ψ, hψ⟩ := hUP
  refine exists_set_of_forced G _ (S := fun σ q => ∃ α, α ∈ κ ∧ ∃ p, p ∈ colP α ∧ p ⊆ q ∧ ∃ t y,
      Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧
      Forces (colP κ) (colR κ) ψ q ![σ, genN (colP κ), chk (colP α), chk t, chk y, ρ]) ?_
    fun σ _ => ?_
  · refine DP.ex (DP.and (by prove_def) (DP.ex (DP.and (by prove_def) (DP.and (by prove_def)
      (DP.ex (DP.ex (DP.and (DP.forces χ (by prove_def) (by prove_def) (by prove_def) fun i => ?_)
        (DP.forces ψ (.const _) (.const _) (by prove_def) fun i => ?_))))))))
    · fin_cases i <;> prove_def
    · fin_cases i <;> prove_def
  have key : ∀ α t y : V, G.val σ = proj (ev (gRestr G α) (G.chkEmb t))
      (ev (gRestr G α) (G.chkEmb y)) ∩ Rstar G ↔ ψ.Realize Empty.elim fun i =>
        G.val (![σ, genN (colP κ), chk (colP α), chk t, chk y, ρ] i) := fun α t y => by
    rw [← hρ]
    refine (hψ ⟨G.Ext⟩ ![G.val σ, G.gen, G.chkEmb (colP α), G.chkEmb t, G.chkEmb y, G.val ρ]).trans
      (iff_of_eq ?_)
    congr 1; ext i; fin_cases i <;> rfl
  rw [isHomSym_iff hκ hχ]
  constructor
  · rintro ⟨α, hα, p, hp, hpα, t, y, h1, h2⟩
    obtain ⟨q, hq, h3⟩ := (G.realize_iff ψ _).1 ((key α t y).1 h2)
    obtain ⟨r, hr, h4, h5⟩ := G.dir hp hq
    exact ⟨r, hr, α, hα, p, hpα, (le_colR.1 h4).2.2, t, y, h1, h3.mono (levyCol κ).isPoset h5⟩
  · rintro ⟨q, hq, α, hα, p, hpα, hpq, t, y, h1, h2⟩
    exact ⟨α, hα, p, G.up hq (le_colR.2 ⟨G.mem_P hq, colP_mono (hκ.1 _ hα) _ hpα, hpq⟩), hpα, t, y,
      h1, (key α t y).2 ((G.realize_iff ψ _).2 ⟨q, hq, h2⟩)⟩

theorem mem_homSym (hκ : IsOrd κ) (l : V) (G : Generic (levyCol κ)) {A : G.Ext} :
    A ∈ HomSym l G ↔ IsHomSym l G A := by
  rw [HomSym, mem_cut (exists_homSym hκ l G), mem_power]
  exact and_iff_right_of_imp fun ⟨_, _, _, _, _, _, _, h⟩ x hx =>
    (mem_inter.1 (h ▸ hx)).2

end DerivedModel
