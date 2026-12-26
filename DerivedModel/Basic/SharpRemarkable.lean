module

public import DerivedModel.Basic.SharpUnique

/-!
# Sharps: the sequences of indiscernibles are remarkable

* `Sharp.fv_iff_move`: the values of two terms have the same `Δ₁` relations when the indices are moved by an
  increasing function to another sequence with the same type.
* `Sharp.IsGam.isRem`: a sequence that generates the levels up to its limits is remarkable.

The argument is that for the sharp of a real in A. Kanamori, *The Higher Infinite*, Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V]
  {c c' s s' C S D E A B B' α α' β γ ζ δ ξ e i i' j g v v' w n n' m r t t' a b d x y z X F : V}

/-! ### Moving the indices -/

/-- An increasing function on a finite set of indices gives an environment. -/
theorem IsLoc.envOf (h : IsLoc c s B β i) (hD : D ∈ fins α) (hg : IsFunc g D β)
    (hm : ∀ y, y ∈ D → ∀ x, x ∈ D → x ∈ y → app g x ∈ app g y) : IsEnv₀ c B α β s i g := by
  have hd : dom g = D := hg.dom_eq
  exact ⟨h, by rwa [hd], by rwa [hd], by rwa [hd]⟩

/-- **Comparison of two sequences with the same type**, with a move of the indices. -/
theorem fv_iff_move {P : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop} (hP : D1 P) (h : IsLoc c s B α i)
    (h' : IsLoc c' s' B β i') (hD : D ∈ fins α) (hg : IsFunc g D β)
    (hgm : ∀ y, y ∈ D → ∀ x, x ∈ D → x ∈ y → app g x ∈ app g y)
    (hn : n ∈ (omega : V)) (hv : IncS v (succ n) α) (hvD : ∀ k, k ∈ succ n → app v k ∈ D)
    (ht : t ∈ s) (ht' : t ∈ s')
    (hm : m ∈ (omega : V)) (hw : IncS w (succ m) α) (hwD : ∀ k, k ∈ succ m → app w k ∈ D)
    (hr : r ∈ s) (hr' : r ∈ s') :
    P ⟨V⟩ ![Fv (opair c s) (cmp i v) n t, Fv (opair c s) (cmp i w) m r] ↔
      P ⟨V⟩ ![Fv (opair c' s') (cmp i' (cmp g v)) n t, Fv (opair c' s') (cmp i' (cmp g w)) m r] := by
  obtain ⟨h1, h2⟩ := h.env hD
  have h1' := h'.envOf hD hg hgm
  have hfit : ∀ {s g : V}, dom g = D → t ∈ s → r ∈ s → ∀ j, Fits s g
      ((![opair t v, opair r w] : Fin 2 → V) j) := fun hg ht hr => by
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change pfst (opair t v) ∈ _; rwa [pfst_opair]
    · change ∀ k, k ∈ dom (psnd (opair t v)) → app (psnd (opair t v)) k ∈ _
      rw [psnd_opair, hv.1.dom_eq, hg]; exact hvD
    · change pfst (opair r w) ∈ _; rwa [pfst_opair]
    · change ∀ k, k ∈ dom (psnd (opair r w)) → app (psnd (opair r w)) k ∈ _
      rw [psnd_opair, hw.1.dom_eq, hg]; exact hwD
  have h3 := ev_iff hP (S := s ∩ s') (a := ![opair t v, opair r w]) h.lim.1
    (fun x hx => h.sub x (mem_inter.1 hx).1) (Fin.forall_fin_two.2
      ⟨mem_Dt.2 ⟨_, _, _, mem_inter.2 ⟨ht, ht'⟩, hn, hv, rfl⟩,
        mem_Dt.2 ⟨_, _, _, mem_inter.2 ⟨hr, hr'⟩, hm, hw, rfl⟩⟩) h1 h1' (hfit h2 ht hr)
      (hfit hg.dom_eq ht' hr')
  have h4 : ∀ {X i : V}, (fun j => ev X i (lam D fun x => x)
      ((![opair t v, opair r w] : Fin 2 → V) j)) = ![Fv X (cmp i v) n t, Fv X (cmp i w) m r] := fun {X i} => by
    funext j
    fin_cases j
    · exact ev_id hn hv hvD
    · exact ev_id hm hw hwD
  have h5 : ∀ {X i : V}, (fun j => ev X i g ((![opair t v, opair r w] : Fin 2 → V) j)) =
      ![Fv X (cmp i (cmp g v)) n t, Fv X (cmp i (cmp g w)) m r] := fun {X i} => by
    funext j
    fin_cases j
    · exact ev_opair hn hv
    · exact ev_opair hm hw
  rwa [h4, h5] at h3

/-- The levels given by the indiscernibles are values of terms. -/
theorem exists_fv_lv : ∃ K : ℕ, ∀ (A : ZModel.{u}) {c s B α i u : A}, IsLoc c s B α i →
    IncS u (succ (succ ∅)) α → Fv (opair c s) (cmp i u) (succ ∅) (SetModel.mk (num K) (cstR ∅)) =
      Lv (opair c s) (app i (app u ∅)) := by
  have hf : S1T fun (A : ZModel.{u}) (c : Fin 3 → A) => Lv (c 0) (app (c 2) ∅) := by prove_s1
  obtain ⟨K, hK⟩ := exists_term.{u} (G := fun A c => c 3 = Lv (c 0) (app (c 2) ∅)) (by prove_s1)
  refine ⟨K, fun A c s B α i u h hu => ?_⟩
  have h01 : (∅ : A) ∈ succ ∅ := mem_succ.2 (.inr rfl)
  have h02 : (∅ : A) ∈ succ (succ ∅) := mem_succ.2 (.inl h01)
  have h1ω : succ (∅ : A) ∈ (omega : A) := succ_mem_omega empty_mem_omega
  have hu1 := hu.app_mem (mem_succ.2 (.inr rfl) : succ (∅ : A) ∈ succ (succ ∅))
  have he : app (rst (cmp i u) (succ ∅)) ∅ = app i (app u ∅) := by
    rw [app_rst_of hu.isFn_cmp (fun z hz => mem_succ.2 (.inl hz)) h01, hu.app_cmp h02]
  refine hK A h h1ω hu (h.cst_mem empty_mem_omega) ?_ fun y _ => ?_
  · rw [← he]
    refine mem_of_s1t (h.isZFs _ hu1) hf (c := ![opair c s, ∅, rst (cmp i u) (succ ∅)]) fun j => ?_
    fin_cases j
    exacts [self_mem_Lv _ _, empty_mem (h.isZFs _ hu1), h.seq_mem h1ω hu]
  · change y = Lv (opair c s) (app (rst (cmp i u) (succ ∅)) ∅) ↔ _
    rw [he]

/-- A finite set of indices moves into a limit ordinal `β > ω` by an increasing function that maps `e` to
`ω`. -/
theorem exists_shift_omega (hα : IsOrd α) (hβ : IsLim β) (hω : (omega : V) ∈ β) (hD : D ∈ fins α)
    (he : IsOrd e) : ∃ h, IsFunc h D β ∧ (∀ y, y ∈ D → ∀ x, x ∈ D → x ∈ y → app h x ∈ app h y) ∧
      (∀ y, y ∈ D → y ∈ e → app h y ∈ (omega : V)) ∧ (∀ y, y ∈ D → y ∉ e → omega ⊆ app h y) ∧
        (e ∈ D → app h e = omega) := by
  have hDO : ∀ y, y ∈ D → IsOrd y := fun y h => hα.mem (fins_subset hD y h)
  set D' : V := sep D fun y => y ∉ e with hD'def
  have hD' : D' ∈ fins α := fins_of_subset hD fun y hy => ((mem_sep).1 hy).1
  have hm' : ∀ {y}, y ∈ D' ↔ y ∈ D ∧ y ∉ e := by rw [hD'def]; exact mem_sep
  have h1 : ∀ {y}, y ∈ D → col D y ∈ (omega : V) := fun hy =>
    isOrd_omega.trans (col_mem_col hy hy) (col_self_mem_omega hα hD)
  have h2 : ∀ {y}, y ∈ D' → col D' y ∈ (omega : V) := fun hy =>
    isOrd_omega.trans (col_mem_col hy hy) (col_self_mem_omega hα hD')
  obtain ⟨h, hh, hR⟩ := exists_fn_of_unique (R := fun y z => (y ∈ e ∧ z = col D y) ∨
      (y ∉ e ∧ z = adn omega (col D' y))) D (fun y hy => by
    by_cases h : y ∈ e
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨h, rfl⟩⟩) (fun y hy z z' h h' => by
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | rfl | exact (h h').elim | exact (h' h).elim)
  have hR1 : ∀ {y}, y ∈ D → y ∈ e → app h y = col D y := fun hy hye =>
    (hR _ hy).elim And.right fun h => (h.1 hye).elim
  have hR2 : ∀ {y}, y ∈ D → y ∉ e → app h y = adn omega (col D' y) := fun hy hye =>
    (hR _ hy).elim (fun h => (hye h.1).elim) And.right
  refine ⟨h, hh.isFunc fun y hy => ?_, fun y hy x hx hxy => ?_, fun y hy hye => ?_, fun y hy hye => ?_,
    fun heD => ?_⟩
  · by_cases hye : y ∈ e
    · rw [hR1 hy hye]; exact hβ.1.trans (h1 hy) hω
    · rw [hR2 hy hye]; exact adn_mem_of_isLim hβ hω (h2 (hm'.2 ⟨hy, hye⟩))
  · by_cases hye : y ∈ e
    · rw [hR1 hy hye, hR1 hx (he.trans hxy hye)]; exact col_mem_col hxy hx
    · have hy' := hm'.2 ⟨hy, hye⟩
      rw [hR2 hy hye]
      by_cases hxe : x ∈ e
      · rw [hR1 hx hxe]; exact subset_adn _ (h2 hy') _ (h1 hx)
      · have hx' := hm'.2 ⟨hx, hxe⟩
        rw [hR2 hx hxe]; exact adn_mem_adn _ (h2 hy') (col_mem_col hxy hx')
  · rw [hR1 hy hye]; exact h1 hy
  · rw [hR2 hy hye]; exact subset_adn _ (h2 (hm'.2 ⟨hy, hye⟩))
  · rw [hR2 heD (mem_irrefl e), show col D' e = ∅ from eq_empty_iff.2 fun z hz => ?_, adn_empty]
    obtain ⟨y, hy, hy', -⟩ := mem_col.1 hz
    exact (hm'.1 hy').2 hy

/-- Two increasing sequences `v`, `v'` that differ only at values that are at least `γ` differ by an
increasing function, which is the identity on a given set `E` of ordinals below `γ`. -/
theorem exists_replace (hα : IsOrd α) (hn : n ∈ (omega : V)) (hv : IncS v n α) (hv' : IncS v' n α)
    (hγ : IsOrd γ) (hγα : γ ⊆ α) (hk : ∀ k, k ∈ n → app v k = app v' k ∨ (γ ⊆ app v k ∧ γ ⊆ app v' k))
    (hE : E ⊆ γ) : ∃ g, IsFunc g (ran v ∪ E) α ∧
      (∀ y, y ∈ ran v ∪ E → ∀ x, x ∈ ran v ∪ E → x ∈ y → app g x ∈ app g y) ∧
        (∀ k, k ∈ n → app g (app v k) = app v' k) ∧ ∀ y, y ∈ E → app g y = y := by
  have hnO := isOrd_of_mem_omega hn
  have hr : ∀ {y}, y ∈ ran v ↔ ∃ k, k ∈ n ∧ app v k = y := fun {y} => by
    rw [mem_ran]
    constructor
    · rintro ⟨k, hk⟩
      have hkn : k ∈ n := by
        have := mem_dom.2 ⟨y, hk⟩
        rwa [hv.1.dom_eq] at this
      exact ⟨k, hkn, ((hv.1.opair_mem_iff hkn).1 hk).symm⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hv.1.opair_app_mem hk⟩
  have hO : ∀ {y}, y ∈ ran v → IsOrd y := fun hy => by
    obtain ⟨k, hk, rfl⟩ := hr.1 hy; exact hα.mem (hv.app_mem hk)
  obtain ⟨g, hg, hR⟩ := exists_fn_of_unique (R := fun y z => (y ∈ γ ∧ z = y) ∨
      (y ∉ γ ∧ ∃ k, k ∈ n ∧ app v k = y ∧ z = app v' k)) (ran v ∪ E) (fun y hy => by
    by_cases h : y ∈ γ
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · rcases mem_union.1 hy with hy | hy
      · obtain ⟨k, hk, hk'⟩ := hr.1 hy
        exact ⟨_, .inr ⟨h, k, hk, hk', rfl⟩⟩
      · exact (h (hE y hy)).elim) (fun y hy z z' h h' => by
    rcases h with ⟨h, rfl⟩ | ⟨h, k, hk, h1, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', k', hk', h1', rfl⟩
    · rfl
    · exact (h' h).elim
    · exact (h h').elim
    · rw [hv.inj hnO hk hk' (h1.trans h1'.symm)])
  have hR1 : ∀ {y}, y ∈ ran v ∪ E → y ∈ γ → app g y = y := fun hy hyγ =>
    (hR _ hy).elim And.right fun h => (h.1 hyγ).elim
  have hvu : ∀ {k}, k ∈ n → app v k ∈ ran v ∪ E := fun hk => mem_union.2 (.inl (hr.2 ⟨_, hk, rfl⟩))
  have hR2 : ∀ k, k ∈ n → app g (app v k) = app v' k := fun k hkn => by
    rcases hR _ (hvu hkn) with ⟨h1, h2⟩ | ⟨h1, k', hk', h2, h3⟩
    · rw [h2]
      rcases hk k hkn with h3 | ⟨h3, -⟩
      · exact h3
      · exact (mem_irrefl _ (h3 _ h1)).elim
    · rw [h3, hv.inj hnO hk' hkn h2]
  have hcase : ∀ {y}, y ∈ ran v ∪ E → y ∉ γ → ∃ k, k ∈ n ∧ app v k = y ∧ γ ⊆ app v' k := fun {y} hy hyγ => by
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨k, hkn, rfl⟩ := hr.1 hy
      refine ⟨k, hkn, rfl, ?_⟩
      rcases hk k hkn with h | h
      · rw [← h]
        exact ((hO hy).mem_or_subset hγ).resolve_left hyγ
      · exact h.2
    · exact (hyγ (hE y hy)).elim
  refine ⟨g, hg.isFunc fun y hy => ?_, fun y hy x hx hxy => ?_, hR2, fun y hy =>
    hR1 (mem_union.2 (.inr hy)) (hE y hy)⟩
  · by_cases hyγ : y ∈ γ
    · rw [hR1 hy hyγ]; exact hγα _ hyγ
    · obtain ⟨k, hkn, rfl, -⟩ := hcase hy hyγ
      rw [hR2 k hkn]; exact hv'.app_mem hkn
  · by_cases hyγ : y ∈ γ
    · rw [hR1 hy hyγ, hR1 hx (hγ.trans hxy hyγ)]; exact hxy
    · obtain ⟨k, hkn, rfl, h1⟩ := hcase hy hyγ
      rw [hR2 k hkn]
      by_cases hxγ : x ∈ γ
      · rw [hR1 hx hxγ]; exact h1 _ hxγ
      · obtain ⟨l, hln, rfl, -⟩ := hcase hx hxγ
        rw [hR2 l hln]
        exact hv'.mono ((hv.lt_iff hnO hln hkn).1 hxy) hkn

theorem mem_ran_of_incS (hv : IncS v n α) {k : V} (hk : k ∈ n) : app v k ∈ ran v :=
  mem_ran.2 ⟨k, hv.1.opair_app_mem hk⟩

/-- An element of a level given by a limit index is in the level of a smaller index. -/
theorem IsGam.exists_lt (h : IsGam c s B α i) (hγ : γ ∈ α) (hγl : IsLim γ)
    (hx : x ∈ Lv (opair c s) (app i γ)) : ∃ ξ, ξ ∈ γ ∧ x ∈ Lv (opair c s) (app i ξ) := by
  rw [Lv_lim ((h.isZFs _ hγ).isLim (h.isOrd _ hγ)), mem_bigU] at hx
  obtain ⟨δ, hδ, hx⟩ := hx
  obtain ⟨ξ, hξ, h1⟩ := h.cont _ hγ hγl δ hδ
  exact ⟨ξ, hξ, Lv_mono ((h.isOrd _ (h.lim.1.trans hξ hγ)).1 _ h1) _ hx⟩

/-- **The sequences of a sharp are remarkable.** Let a value of a term be in the level of the index `e`. The
indices move so that `e` moves to the limit `ω`. Then the value is also the value of a term with indices
below `ω`, so that it does not depend on the indices above `ω`. -/
theorem IsGam.isRem (h : IsGam c s B α i) (hl : IsLoc c s B α i) (hω : (omega : V) ∈ α) :
    IsRem c s α i := by
  intro e he n hn v hv v' hv' hk t ht hmem
  obtain ⟨K, hK⟩ := exists_fv_lv.{u}
  have hαO := h.lim.1
  have hsn := succ_mem_omega hn
  have hnO := (isOrd_of_mem_omega hsn).1
  have hωα : (omega : V) ⊆ α := hαO.1 _ hω
  set q : V := SetModel.mk (num K) (cstR ∅) with hq
  have hqs : q ∈ s := hl.tag_mem (num_mem_omega K) (hl.cst_mem empty_mem_omega)
  have h1ω : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  -- the pair of indices for the level of `e`
  have hu := incS_pair h.lim he
  set u : V := snoc (snoc ∅ e) (succ e) with hudef
  have h02 : (∅ : V) ∈ succ (succ ∅) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
  have hu0 : app u ∅ = e := by
    rw [hudef, app_snoc_of_mem (incS_single he).1 (h.lim.succ_mem he) (mem_succ.2 (.inr rfl)),
      app_snoc_last (isFunc_empty _) he]
  -- the first move
  set D : V := (ran v ∪ ran v') ∪ ran u with hDdef
  have hD : D ∈ fins α := union_mem_fins (union_mem_fins (ran_mem_fins hsn hv.1) (ran_mem_fins hsn hv'.1))
    (ran_mem_fins (succ_mem_omega h1ω) hu.1)
  have hvD : ∀ k, k ∈ succ n → app v k ∈ D := fun k hk =>
    mem_union.2 (.inl (mem_union.2 (.inl (mem_ran_of_incS hv hk))))
  have hv'D : ∀ k, k ∈ succ n → app v' k ∈ D := fun k hk =>
    mem_union.2 (.inl (mem_union.2 (.inr (mem_ran_of_incS hv' hk))))
  have huD : ∀ k, k ∈ succ (succ (∅ : V)) → app u k ∈ D := fun k hk =>
    mem_union.2 (.inr (mem_ran_of_incS hu hk))
  have heD : e ∈ D := hu0 ▸ huD ∅ h02
  obtain ⟨g, hg, hgm, hg1, hg2, hg3⟩ := exists_shift_omega hαO h.lim hω hD (hαO.mem he)
  have hgv := hv.move hnO hvD (fun y hy => hg.app_mem hy) hgm
  have hgv' := hv'.move hnO hv'D (fun y hy => hg.app_mem hy) hgm
  have hgu := hu.move (isOrd_of_mem_omega (succ_mem_omega h1ω)).1 huD (fun y hy => hg.app_mem hy) hgm
  have h1 := (fv_iff_move (P := fun A c => c 0 ∈ c 1) (.mem (.var 0) (.var 1)) hl hl hD hg hgm hn hv hvD ht ht
    h1ω hu huD hqs hqs).1 (by
      change _ ∈ Fv (opair c s) (cmp i u) (succ ∅) q
      rw [hK ⟨V⟩ hl hu, hu0]; exact hmem)
  change Fv (opair c s) (cmp i (cmp g v)) n t ∈ Fv (opair c s) (cmp i (cmp g u)) (succ ∅) q at h1
  rw [hK ⟨V⟩ hl hgu, hu.app_cmp h02, hu0, hg3 heD] at h1
  -- the value is the value of a term with indices below `ω`
  obtain ⟨ξ, hξ, h2⟩ := h.exists_lt hω isLim_omega h1
  obtain ⟨m, hm, w, hw, r, hr, h3⟩ := h.gen omega (mem_succ.2 (.inl hω)) isLim_omega ξ hξ _ h2
  have hsm := succ_mem_omega hm
  have hw' := hw.subset hωα
  -- the second move
  have hrw : ran w ⊆ omega := fun y hy => by
    obtain ⟨k, hk⟩ := mem_ran.1 hy
    have hk' : k ∈ succ m := by
      have := mem_dom.2 ⟨y, hk⟩
      rwa [hw.1.dom_eq] at this
    rw [(hw.1.opair_mem_iff hk').1 hk]; exact hw.app_mem hk'
  obtain ⟨g', hg', hgm', hg1', hg2'⟩ := exists_replace hαO hsn hgv hgv' isOrd_omega hωα (fun k hkn => by
    rw [hv.app_cmp hkn, hv'.app_cmp hkn]
    rcases hk k hkn with h4 | ⟨h4, h5⟩
    · exact .inl (by rw [h4])
    · exact .inr ⟨hg2 _ (hvD k hkn) fun h6 => mem_irrefl _ (h4 _ h6),
        hg2 _ (hv'D k hkn) fun h6 => mem_irrefl _ (h5 _ h6)⟩) hrw
  have hD' : ran (cmp g v) ∪ ran w ∈ fins α := union_mem_fins (ran_mem_fins hsn hgv.1) (ran_mem_fins hsm hw'.1)
  have h4 := (fv_iff_move (P := fun A c => c 0 = c 1) (.eq (.var 0) (.var 1)) hl hl hD' hg' hgm' hn hgv
    (fun k hk => mem_union.2 (.inl (mem_ran_of_incS hgv hk))) ht ht hm hw'
      (fun k hk => mem_union.2 (.inr (mem_ran_of_incS hw hk))) hr hr).1 h3
  change Fv (opair c s) (cmp i (cmp g' (cmp g v))) n t = Fv (opair c s) (cmp i (cmp g' w)) m r at h4
  rw [show cmp g' (cmp g v) = cmp g v' from hgv.isFn_cmp.ext hv'.isFn_cmp fun k hk => by
      rw [hgv.app_cmp hk, hg1' k hk], show cmp g' w = w from hw.isFn_cmp.ext hw.1.isFn fun k hk => by
      rw [hw.app_cmp hk, hg2' _ (mem_ran_of_incS hw hk)], ← h3] at h4
  exact (fv_iff_move (P := fun A c => c 0 = c 1) (.eq (.var 0) (.var 1)) hl hl hD hg hgm hn hv' hv'D ht ht
    hn hv hvD ht ht).2 h4

end Sharp

end DerivedModel
