module

public import DerivedModel.Basic.SharpCountable

/-!
# Remarkable sequences of indiscernibles from homogeneous sets

Let `κ` be a limit ordinal with a notion of large subsets (`Sharp.IsLrg`), for example the sets in a
normal ultrafilter or the sets that contain the points of cofinality `ω` of a club. Let `S` be a
large set such that all increasing sequences of its elements of the length `κ` are sequences of
indiscernibles with the same type. If the functions that are given by the terms are constant on the
finite increasing sequences of a large set, then the sequences of the elements of `S` are
remarkable.

* `Sharp.fv_move`: the values of terms when the indices are moved to another sequence with the same
  type.
* `Sharp.IsLrg.isRem`: remarkable sequences.
* `Sharp.isSharp_of_isRem`: a remarkable sequence of indiscernibles whose length is above all
  countable limit ordinals gives the sharp.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V]
  {c s B C D S X κ α β d e g i i' j k n p r t u v v' : V} {Lg : V → Prop}

/-- An increasing function on an ordinal is above the identity. -/
theorem IncS.subset_app (hκ : IsOrd κ) (hj : IncS j κ D) (hD : ∀ α, α ∈ D → IsOrd α) (hr : r ∈ κ) :
    r ⊆ app j r := by
  refine ((hD _ (hj.app_mem hr)).mem_or_subset (hκ.mem hr)).resolve_left fun h1 => ?_
  obtain ⟨η, -, ⟨h2, h3⟩, h4⟩ := (hκ.mem hr).exists_least (P := fun η => η ∈ κ ∧ app j η ∈ η) ⟨hr, h1⟩
  exact h4 _ h3 ⟨hκ.trans h3 h2, hj.mono h3 h2⟩

/-- The increasing function on `κ` that is given by a definable operation. -/
theorem incS_lam {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hκ : IsTrans κ)
    (h1 : ∀ r, r ∈ κ → F r ∈ S) (h2 : ∀ b, b ∈ κ → ∀ a, a ∈ b → F a ∈ F b) : IncS (lam κ F) κ S :=
  ⟨(isFn_lam _ hF).isFunc fun r hr => (app_lam hr hF).symm ▸ h1 r hr, fun b hb a ha => by
    rw [app_lam hb hF, app_lam (hκ b hb a ha) hF]; exact h2 b hb a ha⟩

/-- **Values of terms under a move of the indices.** The type decides if the value of a term is in
the level that is given by `e`, and if a term has the same value at two sequences of indices. So
this does not change when the indices are moved by an increasing function `g` and the sequence of
indiscernibles is replaced by another one with the same type. -/
theorem fv_move (hi : IsLoc c s B κ i) (hi' : IsLoc c s B κ i') (hg : IncS g κ κ) (he : e ∈ κ)
    (hn : n ∈ (omega : V)) (hv : IncS v (succ n) κ) (hv' : IncS v' (succ n) κ) (ht : t ∈ s) :
    (Fv (opair c s) (cmp i v) n t ∈ Lv (opair c s) (app i e) ↔
      Fv (opair c s) (cmp i' (cmp g v)) n t ∈ Lv (opair c s) (app i' (app g e))) ∧
    (Fv (opair c s) (cmp i v') n t = Fv (opair c s) (cmp i v) n t ↔
      Fv (opair c s) (cmp i' (cmp g v')) n t = Fv (opair c s) (cmp i' (cmp g v)) n t) := by
  have hκ := hi.lim
  have hsn := succ_mem_omega hn
  have h1ω : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h2ω := succ_mem_omega h1ω
  have hran : ∀ {m u : V}, m ∈ (omega : V) → IncS u m κ → repl m (app u) ∈ fins κ := fun hm hu =>
    repl_mem_fins (self_mem_fins hm) fun k hk => hu.app_mem hk
  have hmr : ∀ {m u k : V}, k ∈ m → app u k ∈ repl m (app u) := fun hk => (mem_repl).2 ⟨_, hk, rfl⟩
  have hw := incS_pair hκ he
  set w := snoc (snoc ∅ e) (succ e) with hwd
  have hw0 : app w ∅ = e := by
    rw [hwd, app_snoc_of_mem (incS_single he).1 (hκ.succ_mem he) (mem_succ.2 (.inr rfl)),
      app_snoc_last (isFunc_empty _) he]
  let D : V := (repl (succ n) (app v) ∪ repl (succ n) (app v')) ∪ repl (succ (succ ∅)) (app w)
  have hD : D ∈ fins κ := union_mem_fins (union_mem_fins (hran hsn hv) (hran hsn hv')) (hran h2ω hw)
  have hDκ : ∀ x, x ∈ D → x ∈ κ := fins_subset hD
  have hDv : ∀ k, k ∈ succ n → app v k ∈ D := fun k hk => mem_union.2 (.inl (mem_union.2 (.inl (hmr hk))))
  have hDv' : ∀ k, k ∈ succ n → app v' k ∈ D := fun k hk => mem_union.2 (.inl (mem_union.2 (.inr (hmr hk))))
  have hDw : ∀ k, k ∈ succ (succ ∅) → app w k ∈ D := fun k hk => mem_union.2 (.inr (hmr hk))
  have hga : ∀ {x}, x ∈ D → app (lam D (app g)) x = app g x := fun hx => app_lam hx
  have hg1 : IsFunc (lam D (app g)) D κ := (isFn_lam _).isFunc fun x hx => by
    rw [app_lam hx]; exact hg.app_mem (hDκ x hx)
  have hg2 : ∀ y, y ∈ D → ∀ x, x ∈ D → x ∈ y → app (lam D (app g)) x ∈ app (lam D (app g)) y :=
    fun y hy x hx hxy => by rw [hga hy, hga hx]; exact hg.mono hxy (hDκ y hy)
  have hcmp : ∀ {m u : V}, IncS u m κ → (∀ k, k ∈ m → app u k ∈ D) → cmp (lam D (app g)) u = cmp g u :=
    fun hu hu' => by
      rw [SetModel.cmp, SetModel.cmp, hu.1.dom_eq]
      exact lam_congr fun k hk => hga (hu' k hk)
  constructor
  · obtain ⟨K, hK⟩ := exists_fv_lv.{u}
    have h0 : SetModel.mk (num K) (cstR ∅) ∈ s := hi.tag_mem (num_mem_omega K) (hi.cst_mem empty_mem_omega)
    have h1 := fv_iff_move (P := fun A c => c 0 ∈ c 1) (.mem (.var 0) (.var 1)) hi hi' hD hg1 hg2 hn hv hDv ht ht
      h1ω hw hDw h0 h0
    rw [hcmp hv hDv, hcmp hw hDw] at h1
    have h2 := hK ⟨V⟩ hi hw
    have h3 := hK ⟨V⟩ hi' (hw.cmp hg (isOrd_of_mem_omega h2ω).1)
    rw [hw.app_cmp (mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))), hw0] at h3
    rw [hw0] at h2
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3] using h1
  · have h1 := fv_iff_move (P := fun A c => c 0 = c 1) (.eq (.var 0) (.var 1)) hi hi' hD hg1 hg2 hn hv' hDv' ht ht
      hn hv hDv ht ht
    rw [hcmp hv hDv, hcmp hv' hDv'] at h1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using h1

/-! ### Large sets -/

/-- A notion of large subsets of the limit ordinal `κ`: they are closed under intersections, each of
them has an increasing enumeration of the length `κ`, and the limit ordinals that are closed under a
function on `κ` form a large set. -/
structure IsLrg (κ : V) (Lg : V → Prop) : Prop where
  lim : IsLim κ
  sub : ∀ S, Lg S → S ⊆ κ
  inter : ∀ S S', Lg S → Lg S' → Lg (S ∩ S')
  enum : ∀ S, Lg S → ∃ j, IncS j κ S
  closed : ∀ f, (∀ ξ, ξ ∈ κ → app f ξ ∈ κ) → Lg (sep κ fun α => IsLim α ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ α)

/-- The sequence of the length `n` with the values of `u` at the places in `d` and the values of `p`
at the other places. -/
noncomputable def mix (n d p u : V) : V :=
  open Classical in lam n fun k => if k ∈ d then app u k else app p k

@[defn] theorem _root_.SetModel.DT.sharpMix {m : ℕ} {f₁ f₂ f₃ f₄ : (Fin m → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => mix (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  classical
  unfold mix
  refine .lam h₁ ?_
  exact .ite (by prove_def) (by prove_def) (by prove_def)

/-- The value of the term `t` at the sequence `mix`, if it is in the level `L_α(X)`, and this level
in the other case. -/
noncomputable def mixFv (X α n t d p u : V) : V :=
  open Classical in if Fv X (mix (succ n) d p u) n t ∈ Lv X α then Fv X (mix (succ n) d p u) n t else Lv X α

/-- The functions that are given by the terms are constant on the finite increasing sequences of
large sets. -/
def IsHmg (κ X : V) (Lg : V → Prop) : Prop :=
  ∀ n, n ∈ (omega : V) → ∀ t, t ∈ Rl V → ∀ α, α ∈ κ → ∀ p, IsFunc p (succ n) κ → ∀ d, d ⊆ succ n →
    ∃ S a, Lg S ∧ ∀ u, IncS u (succ n) S → mixFv X α n t d p u = a

/-- If the values of a term are in the level that is given by `e`, then they do not depend on the
indices above `e`. -/
theorem IsLrg.fv_eq_of_lt (h : IsLrg κ Lg) (hS : Lg S) (hloc : ∀ i, IncS i κ S → IsLoc c (Rl V) B κ i)
    (hhom : IsHmg κ (opair c (Rl V)) Lg) (hi : IncS i κ S) (he : e ∈ κ) (hn : n ∈ (omega : V))
    (hv : IncS v (succ n) κ) (hv' : IncS v' (succ n) κ)
    (hvv : ∀ k, k ∈ succ n → app v k = app v' k ∨ (e ∈ app v k ∧ e ∈ app v' k)) (ht : t ∈ Rl V)
    (hin : Fv (opair c (Rl V)) (cmp i v) n t ∈ Lv (opair c (Rl V)) (app i e)) :
    Fv (opair c (Rl V)) (cmp i v') n t = Fv (opair c (Rl V)) (cmp i v) n t := by
  classical
  have hκ := h.lim
  have hSκ := h.sub S hS
  have hsn := succ_mem_omega hn
  have hsnT := (isOrd_of_mem_omega hsn).1
  have hieκ := hSκ _ (hi.app_mem he)
  have hiO : ∀ {ξ}, ξ ∈ κ → IsOrd (app i ξ) := fun hξ => hκ.1.mem (hSκ _ (hi.app_mem hξ))
  set X : V := opair c (Rl V) with hX
  let d : V := sep (succ n) fun k => e ∈ app v k
  have hd : ∀ {k}, k ∈ succ n → (k ∈ d ↔ e ∈ app v k) := fun {k} hk =>
    (mem_sep (P := fun k => e ∈ app v k)).trans (and_iff_right hk)
  obtain ⟨S₁, a, hS₁, ha⟩ := hhom n hn t ht _ hieκ (cmp i v)
    (hv.isFn_cmp.isFunc fun k hk => by rw [hv.app_cmp hk]; exact hSκ _ (hi.app_mem (hv.app_mem hk))) d
    fun k hk => ((mem_sep).1 hk).1
  -- the elements of `S` and `S₁` above the value at `e`
  have hcl := h.closed (lam κ fun _ => app i e) fun ξ hξ => by rwa [app_lam hξ]
  obtain ⟨j, hj⟩ := h.enum _ (h.inter _ _ (h.inter _ _ hS hS₁) hcl)
  have hjS : ∀ {ξ}, ξ ∈ κ → app j ξ ∈ S ∧ app j ξ ∈ S₁ ∧ app i e ∈ app j ξ := fun {ξ} hξ => by
    obtain ⟨h1, h2⟩ := mem_inter.1 (hj.app_mem hξ)
    obtain ⟨h1, h3⟩ := mem_inter.1 h1
    obtain ⟨h4, h5, h6⟩ := (mem_sep).1 h2
    obtain ⟨η, hη⟩ := h5.2.1
    have h7 := h6 η hη
    rw [app_lam (hκ.1.trans hη h4)] at h7
    exact ⟨h1, h3, h7⟩
  have hF : DT fun c : Fin 1 → V => if e ∈ c 0 then app j (c 0) else app i (c 0) :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  have hi'S : IncS (lam κ fun ξ => if e ∈ ξ then app j ξ else app i ξ) κ S := by
    refine incS_lam hF hκ.1.1 (fun ξ hξ => ?_) fun b hb a hab => ?_
    · split_ifs
      · exact (hjS hξ).1
      · exact hi.app_mem hξ
    · have haκ := hκ.1.trans hab hb
      by_cases h1 : e ∈ a
      · rw [ite_eq_left h1, ite_eq_left ((hκ.1.mem hb).trans h1 hab)]; exact hj.mono hab hb
      · rw [ite_eq_right h1]
        split_ifs with h2
        · rcases ((hκ.1.mem haκ).mem_or_subset (hκ.1.mem he)) with h3 | h3
          · exact (hκ.1.mem (hSκ _ (hjS hb).1)).trans (hi.mono h3 he) (hjS hb).2.2
          · rcases (hκ.1.mem haκ).trichotomy (hκ.1.mem he) with h4 | h4 | h4
            · exact (mem_irrefl a (h3 a h4)).elim
            · rw [h4]; exact (hjS hb).2.2
            · exact (h1 h4).elim
        · exact hi.mono hab hb
  set i' : V := lam κ fun ξ => if e ∈ ξ then app j ξ else app i ξ with hi'
  have hi'a : ∀ {ξ}, ξ ∈ κ → app i' ξ = if e ∈ ξ then app j ξ else app i ξ := fun hξ => app_lam hξ hF
  -- the values of the function `mixFv` at the images of `v` and `v'` in `S₁`
  have hg : IncS (lam κ fun ξ => ξ) κ κ := incS_lam (.var 0) hκ.1.1 (fun _ h => h) fun _ _ _ h => h
  have hgc : ∀ {u}, IncS u (succ n) κ → cmp (lam κ fun ξ => ξ) u = u := fun hu =>
    hu.isFn_cmp.ext hu.1.isFn fun k hk => by rw [hu.app_cmp hk, app_lam (hu.app_mem hk)]
  have hFv : ∀ u, IncS u (succ n) κ → (∀ k, k ∈ succ n → app v k = app u k ∨ (e ∈ app v k ∧ e ∈ app u k)) →
      (if Fv X (cmp i' u) n t ∈ Lv X (app i e) then Fv X (cmp i' u) n t else Lv X (app i e)) = a :=
    fun u hu huv => by
      have h1 := ha (cmp j u) (hu.cmp (hj.subset fun z hz => (mem_inter.1 (mem_inter.1 hz).1).2) hsnT)
      have h2 : mix (succ n) d (cmp i v) (cmp j u) = cmp i' u := by
        rw [mix, SetModel.cmp, SetModel.cmp, SetModel.cmp, hu.1.dom_eq, hv.1.dom_eq]
        refine lam_congr (hF := .ite (by prove_def) (by prove_def) (by prove_def)) (hF' := by prove_def)
          fun k hk => ?_
        rw [app_lam hk, app_lam hk, hi'a (hu.app_mem hk)]
        rcases huv k hk with h3 | ⟨h3, h4⟩
        · rw [← h3]; exact if_congr (hd hk) rfl rfl
        · rw [ite_eq_left h4, ite_eq_left ((hd hk).2 h3)]
      rw [mixFv, h2] at h1
      exact h1
  obtain ⟨h1, h2⟩ := fv_move (hloc i hi) (hloc i' hi'S) hg he hn hv hv' ht
  rw [hgc hv, app_lam he, hi'a he, ite_eq_right (mem_irrefl e)] at h1
  rw [hgc hv, hgc hv'] at h2
  have h3 := h1.1 hin
  have h4 := hFv v hv fun k _ => .inl rfl
  have h5 := hFv v' hv' hvv
  rw [ite_eq_left h3] at h4
  refine h2.2 ?_
  by_cases h6 : Fv X (cmp i' v') n t ∈ Lv X (app i e)
  · rw [ite_eq_left h6] at h5; exact h5.trans h4.symm
  · rw [ite_eq_right h6] at h5
    rw [h4, ← h5] at h3
    exact (mem_irrefl _ h3).elim

/-- **Remarkable sequences.** If the value of a term is in the level that is given by `e`, then it
does not change when the indices that are at least `e` are replaced by other indices that are at
least `e`. The index `e` moves to an ordinal `γ` that is closed under the sequence `i` and is itself
an indiscernible. The value is in the level `L_γ(X)`, so it is in the level that is given by an
index `β < γ`. -/
theorem IsLrg.isRem (h : IsLrg κ Lg) (hS : Lg S) (hloc : ∀ i, IncS i κ S → IsLoc c (Rl V) B κ i)
    (hhom : IsHmg κ (opair c (Rl V)) Lg) (hi : IncS i κ S) : IsRem c (Rl V) κ i := by
  classical
  intro e he n hn v hv v' hv' hvv t ht hin
  have hκ := h.lim
  have hSκ := h.sub S hS
  have hsnT := (isOrd_of_mem_omega (succ_mem_omega hn)).1
  have hS' := h.inter _ _ hS (h.closed i fun ξ hξ => hSκ _ (hi.app_mem hξ))
  have hS'κ := h.sub _ hS'
  obtain ⟨j, hj⟩ := h.enum _ hS'
  have hup : ∀ {D j' : V}, D ⊆ κ → IncS j' κ D → ∀ {ξ}, ξ ∈ κ → ξ ⊆ app j' ξ := fun hD hj' ξ hξ =>
    hj'.subset_app hκ.1 (fun α hα => hκ.1.mem (hD _ hα)) hξ
  set γ := app j e with hγ
  obtain ⟨hγS, h1⟩ := mem_inter.1 (hj.app_mem he)
  obtain ⟨hγκ, hγl, hγc⟩ := (mem_sep).1 h1
  -- the sequence of indiscernibles with the value `γ` at `γ`
  have hI : DT fun c : Fin 1 → V => if c 0 = γ then γ else app i (c 0) :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  have hi'S : IncS (lam κ fun ξ => if ξ = γ then γ else app i ξ) κ S := by
    refine incS_lam hI hκ.1.1 (fun ξ hξ => ?_) fun b hb a hab => ?_
    · split_ifs
      · exact hγS
      · exact hi.app_mem hξ
    · by_cases h3 : a = γ
      · have h4 : b ≠ γ := fun h4 => mem_irrefl a (by rw [h3] at hab ⊢; rwa [h4] at hab)
        rw [ite_eq_left h3, ite_eq_right h4]
        exact hup hSκ hi hb _ (h3 ▸ hab)
      · rw [ite_eq_right h3]
        split_ifs with h4
        · have h5 : a ∈ γ := h4 ▸ hab
          exact hγc a h5
        · exact hi.mono hab hb
  set i' := lam κ fun ξ => if ξ = γ then γ else app i ξ with hi'
  have hi'a : ∀ {ξ}, ξ ∈ κ → app i' ξ = if ξ = γ then γ else app i ξ := fun hξ => app_lam hξ hI
  have hG : DT fun c : Fin 1 → V => if e ⊆ c 0 then app j (c 0) else c 0 :=
    .ite (by prove_def) (by prove_def) (by prove_def)
  have hg : IncS (lam κ fun d => if e ⊆ d then app j d else d) κ κ := by
    refine incS_lam hG hκ.1.1 (fun d hd => ?_) fun d hd d' hdd => ?_
    · split_ifs
      · exact hS'κ _ (hj.app_mem hd)
      · exact hd
    · by_cases h1 : e ⊆ d'
      · have h2 : e ⊆ d := fun z hz => (hκ.1.mem hd).trans (h1 z hz) hdd
        rw [ite_eq_left h1, ite_eq_left h2]; exact hj.mono hdd hd
      · rw [ite_eq_right h1]
        split_ifs with h2
        · exact hup hS'κ hj hd _ hdd
        · exact hdd
  set g := lam κ fun d => if e ⊆ d then app j d else d with hgd
  have hga : ∀ {d}, d ∈ κ → app g d = if e ⊆ d then app j d else d := fun hd => app_lam hd hG
  have hge : ∀ d, d ∈ κ → e ⊆ d → γ ⊆ app g d := fun d hd hed => by
    rw [hga hd, ite_eq_left hed]
    rcases (hκ.1.mem he).trichotomy (hκ.1.mem hd) with h3 | h3 | h3
    · exact (hκ.1.mem (hS'κ _ (hj.app_mem hd))).1 _ (hj.mono h3 hd)
    · rw [← h3]; exact Subset.refl _
    · exact (mem_irrefl d (hed d h3)).elim
  obtain ⟨h3, h4⟩ := fv_move (hloc i hi) (hloc i' hi'S) hg he hn hv hv' ht
  have h5 := h3.1 hin
  rw [hga he, ite_eq_left (Subset.refl _), ← hγ, hi'a hγκ, ite_eq_left rfl, Lv_lim hγl, mem_bigU] at h5
  obtain ⟨β, hβ, h5⟩ := h5
  have hβκ := hκ.1.trans hβ hγκ
  refine h4.2 (h.fv_eq_of_lt hS hloc hhom hi'S hβκ hn (hv.cmp hg hsnT) (hv'.cmp hg hsnT) (fun k hk => ?_) ht ?_)
  · rw [hv.app_cmp hk, hv'.app_cmp hk]
    rcases hvv k hk with h6 | ⟨h6, h7⟩
    · exact .inl (by rw [h6])
    · exact .inr ⟨hge _ (hv.app_mem hk) h6 _ hβ, hge _ (hv'.app_mem hk) h7 _ hβ⟩
  · rw [hi'a hβκ, ite_eq_right fun h6 : β = γ => mem_irrefl β (h6.symm ▸ hβ)]
    exact Lv_mono (hup hSκ hi hβκ) _ h5

/-! ### The sharp -/

/-- The restriction of a sequence to an initial segment of the indices. -/
theorem cmp_rst_of_incS (hi : IsFn i κ) (hβ : β ⊆ κ) (hv : IncS v n β) : cmp (rst i β) v = cmp i v := by
  rw [SetModel.cmp, SetModel.cmp, hv.1.dom_eq]
  exact lam_congr fun k hk => IsFunc.app_rst hi hβ (hv.app_mem hk)

/-- **The sharp from one sequence.** Assume dependent choice for the reals. The type of a remarkable
sequence of indiscernibles for `L(C, ℝ)` is `C^#`, if the length of the sequence is above all
countable limit ordinals. -/
theorem isSharp_of_isRem (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (hB : B ⊆ Rl V)
    (hω : ∀ β : V, IsLim β → β ≼ᶜ omega → β ∈ κ) (hi : IsLoc C (Rl V) B κ i) (hr : IsRem C (Rl V) κ i) :
    IsSharp C B := by
  refine isSharp_of_local hdc hC hB fun r hr' β hβ hβω _ => ⟨Rl V, rst i β, hr', ?_⟩
  rw [inter_Rl hC]
  have hβκ : β ⊆ κ := hi.lim.1.1 _ (hω β hβ hβω)
  have ha : ∀ {ξ}, ξ ∈ β → app (rst i β) ξ = app i ξ := fun hξ => IsFunc.app_rst hi.isFn hβκ hξ
  constructor
  · refine IsInd.isLoc ⟨hβ, hi.isFn.rst hβκ, fun ξ hξ => ?_, fun η hη ξ hξ => ?_, fun ξ hξ => ?_,
      fun η hη ξ hξ => ?_, fun y hy v hv => ?_⟩
    · rw [ha hξ]; exact hi.isOrd ξ (hβκ ξ hξ)
    · rw [ha hη, ha (hβ.1.trans hξ hη)]; exact hi.mono η (hβκ η hη) ξ hξ
    · rw [ha hξ]; exact hi.isZFs ξ (hβκ ξ hξ)
    · rw [ha hη, ha (hβ.1.trans hξ hη)]; exact hi.chain η (hβκ η hη) ξ hξ
    · rw [cmp_rst_of_incS hi.isFn hβκ hv]; exact hi.type y hy v (hv.subset hβκ)
  · intro e he n hn v hv v' hv' hvv t ht
    rw [cmp_rst_of_incS hi.isFn hβκ hv, cmp_rst_of_incS hi.isFn hβκ hv', ha he]
    exact hr e (hβκ e he) n hn v (hv.subset hβκ) v' (hv'.subset hβκ) hvv t ht

end Sharp

end DerivedModel
