module

public import SetModel

/-!
# Martin-Solovay trees for countable sets of measures

Let `κ` be a limit ordinal, and let `T` be a tree on `ω × Q` with `Q ⊆ V_κ`. The measures are the
elements of `cms κ (V_κ)`, the `κ`-complete ultrafilters on `V_κ`, and `χ` is an uncountable regular
cardinal above the size of `V_κ`.

* `lkS κ T`: the set of the triples `(s, (u, u'))` such that `s` has length `n + 1`, `T_{s ↾ n}` has
  measure one for `u`, `T_s` has measure one for `u'`, and `u'` projects to `u` along `v ↦ v ↾ n`.
* `rjS κ χ`: the set of the tuples `((n, (u, u')), (α, β))` such that `β` is below the image of `α` under
  the map from the ultrapower by `u` to the ultrapower by `u'` that is given by `v ↦ v ↾ n`.
* `msT m L R θ`: for a function `m` that enumerates pairs `(n, u)`, the tree of the attempts to build a
  real `x` and ordinals `α_e` such that `α_j` is below the image of `α_i` when `i < j`, `m(i) = (n, u)`,
  `m(j) = (n + 1, u')`, `n + 1 ≤ j`, and `(x ↾ (n + 1), (u, u'))` belongs to `L`.

Results:

* `not_desc_of_cc`: there is no descending sequence of ordinals along a countably complete tower, also
  in outer models.
* `exists_msFun`: let `ℙ ∈ V_κ`, and let `x` be a real of a `ℙ`-generic extension that is not in the
  projection of `T`. The rank function of the tree `T_x` agrees, on sets of measure one, with functions
  of the ground model (`Generic.exists_mem_agree_on`), and these functions represent ordinals that
  descend along the projections between all the measures that concentrate on `T_x`.
* `mem_proj_msT`: these ordinals give a branch of `msT` over `x`. `exists_desc_of_msT`: a branch of `msT`
  over `x` gives a descending sequence of ordinals along each tower of measures that concentrates on
  the tree `T_x` and that `m` enumerates with infinitely many repetitions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

namespace StrongMS

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The pairs of measures that concentrate on the tree `T` along `s` and form a tower. -/
noncomputable def lkS (κ T : V) : V :=
  sep (prod (FinSeq omega) (prod (cms κ (Vs κ)) (cms κ (Vs κ)))) fun p =>
    ∃ n, n ∈ (omega : V) ∧ dom (pfst p) = succ n ∧
      sep (Vs κ) (fun v => opair (rst (pfst p) n) v ∈ T) ∈ pfst (psnd p) ∧
        sep (Vs κ) (fun v => opair (pfst p) v ∈ T) ∈ psnd (psnd p) ∧
          ∀ X, X ∈ pfst (psnd p) → sep (Vs κ) (fun v => rst v n ∈ X) ∈ psnd (psnd p)

/-- The pairs of ordinals that descend along the projection of one measure to another. -/
noncomputable def rjS (κ χ : V) : V :=
  sep (prod (prod omega (prod (cms κ (Vs κ)) (cms κ (Vs κ))))
    (prod (jS (Vs κ) χ (cms κ (Vs κ))) (jS (Vs κ) χ (cms κ (Vs κ))))) fun p =>
      psnd (psnd p) ∈ jj (Vs κ) χ (pfst (psnd (pfst p))) (psnd (psnd (pfst p))) (pfst (pfst p))
        (pfst (psnd p))

variable {κ χ T s u u' α β k : V}

theorem mem_lkS (hs : IsFunc s (succ k) omega) (hk : k ∈ (omega : V)) :
    opair s (opair u u') ∈ lkS κ T ↔ (u ∈ cms κ (Vs κ) ∧ u' ∈ cms κ (Vs κ)) ∧
      sep (Vs κ) (fun v => opair (rst s k) v ∈ T) ∈ u ∧ sep (Vs κ) (fun v => opair s v ∈ T) ∈ u' ∧
        ∀ X, X ∈ u → sep (Vs κ) (fun v => rst v k ∈ X) ∈ u' := by
  have h1 : s ∈ FinSeq (omega : V) := mem_FinSeq.2 ⟨_, succ_mem_omega hk, hs⟩
  rw [lkS, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair,
    hs.dom_eq, and_iff_right h1]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨k, hk, rfl, h⟩⟩
  rintro ⟨n, hn, h2, h3⟩
  obtain rfl := succ_inj h2
  exact h3

theorem mem_rjS : opair (opair k (opair u u')) (opair α β) ∈ rjS κ χ ↔
    (k ∈ (omega : V) ∧ u ∈ cms κ (Vs κ) ∧ u' ∈ cms κ (Vs κ)) ∧
      (α ∈ jS (Vs κ) χ (cms κ (Vs κ)) ∧ β ∈ jS (Vs κ) χ (cms κ (Vs κ))) ∧
        β ∈ jj (Vs κ) χ u u' k α := by
  rw [rjS, mem_sep]
  simp only [opair_mem_prod, pfst_opair, psnd_opair, and_assoc]

/-- The condition of the tree `msT`. -/
def msC (m L R k s t : V) : Prop := ∀ i j n, i ∈ succ k → j ∈ succ k → i ∈ j →
  pfst (app m i) = n → pfst (app m j) = succ n → succ n ⊆ j →
    opair (rst s (succ n)) (opair (psnd (app m i)) (psnd (app m j))) ∈ L →
      opair (opair n (opair (psnd (app m i)) (psnd (app m j)))) (opair (app t i) (app t j)) ∈ R

@[defn] protected theorem DP.msC {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => msC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold msC; prove_def

/-- The Martin-Solovay tree of a sequence `m` of pairs of a natural number and a measure. -/
noncomputable def msT (m L R θ : V) : V := iniTree θ (msC m L R)

theorem isTreeOn_msT (m L R θ : V) : IsTreeOn (msT m L R θ) θ := isTreeOn_iniTree (by prove_def)

end Defs

/-! ### Threads in outer models -/

/-- The existence of a function on `ω` with initial segments in a given set is absolute. -/
theorem exists_thread {A U : Type u} [L.Structure A] [L.Structure U] [IsZFC A] [IsZF U]
    (e : EndEmb A U) {Y c : A} {y : U} (hy : IsFunc y omega (e Y))
    (h : ∀ k, k ∈ (omega : U) → rst y (succ k) ∈ e c) :
    ∃ y', IsFunc y' omega Y ∧ ∀ k, k ∈ (omega : A) → rst y' (succ k) ∈ c := by
  let x : A := lam omega fun _ => ∅
  have hx : IsFunc x omega omega :=
    (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact empty_mem_omega
  have h1 : e x ∈ proj (e (iniTree Y fun _ _ t => t ∈ c)) (e Y) := by
    refine (e.mem_proj_iniTree_iff (by prove_def)).2 ⟨e.isReal_iff.2 hx, y, hy, ?_⟩
    intro k s t hk _ _ _ ht
    rw [← e.mem_iff, ht, e.map_succ]
    exact h _ (e.mem_omega_iff.2 hk)
  rw [e.mem_proj_iff (isTreeOn_iniTree (by prove_def))] at h1
  exact ((mem_proj_iniTree_iff (by prove_def)).1 h1).2

/-! ### Descending sequences along a tower -/

section Tower

variable {A : Type u} [L.Structure A] [IsZFC A] {κ χ ν : A}

theorem isUlp_of_mem (hκ : IsLim κ) (hω : omega ∈ κ) (hχ : IsOrd χ) {u : A}
    (hu : u ∈ cms κ (Vs κ)) : IsUlp (Vs κ) χ u := (mem_cms.1 hu).isUlp hκ hω hχ

theorem rst_mem_Vs (hκ : IsLim κ) (k : A) : ∀ v, v ∈ Vs κ → rst v k ∈ Vs κ :=
  fun _ hv => isTrans_mem_Vs hκ rst_subset hv

/-- There is no descending sequence of ordinals along a countably complete tower of measures. -/
theorem not_desc_of_cc₀ (hκ : IsLim κ) (hω : omega ∈ κ) (hχ : IsOrd χ)
    (hν : ∀ n, n ∈ (omega : A) → app ν n ∈ cms κ (Vs κ))
    (hc : ∀ n, n ∈ (omega : A) → ∀ X, X ∈ app ν n → sep (Vs κ) (fun v => rst v n ∈ X) ∈ app ν (succ n))
    (hcc : CC ν) {β : A} (hβ : ∀ n, n ∈ (omega : A) →
      opair (opair n (opair (app ν n) (app ν (succ n)))) (opair (app β n) (app β (succ n))) ∈
        rjS κ χ) : False := by
  have hU := fun n hn => isUlp_of_mem hκ hω hχ (hν n hn)
  have hr := fun k => rst_mem_Vs hκ k
  obtain ⟨φ, -, hφ⟩ := exists_fn (R := fun n f => f ∈ funcs (Vs κ) χ ∧ ur (Vs κ) χ (app ν n) f = app β n)
    omega fun n hn => by
      obtain ⟨f, g, h1, h2, -⟩ := ((hU n hn).mem_jj (hU _ (succ_mem_omega hn)) (hr n) (hc n hn)).1
        (mem_rjS.1 (hβ n hn)).2.2
      exact ⟨f, h1.1, h2.1⟩
  have h1 : ∀ n, n ∈ (omega : A) →
      sep (Vs κ) (fun v => app (app φ (succ n)) v ∈ app (app φ n) (rst v n)) ∈ app ν (succ n) :=
    fun n hn => by
      have hn' := succ_mem_omega hn
      refine ((hU n hn).ur_mem_jj_iff (hU _ hn') (hr n) (hc n hn) (hφ n hn).1 (hφ _ hn').1).1 ?_
      rw [(hφ n hn).2, (hφ _ hn').2]
      exact (mem_rjS.1 (hβ n hn)).2.2
  let B : A := lam omega fun n => sep (Vs κ) fun v =>
    ∀ k, k ∈ (omega : A) → n = succ k → app (app φ n) v ∈ app (app φ k) (rst v k)
  have hB : ∀ n, n ∈ (omega : A) → app B n = sep (Vs κ) fun v =>
    ∀ k, k ∈ (omega : A) → n = succ k → app (app φ n) v ∈ app (app φ k) (rst v k) :=
      fun n hn => app_lam hn
  obtain ⟨t, -, m, hm, ht⟩ := hcc B fun n hn => by
    have hU' := (hU n hn).ult
    rw [hB n hn]
    by_cases h : ∃ k, k ∈ (omega : A) ∧ n = succ k
    · obtain ⟨k, hk, rfl⟩ := h
      refine hU'.sep_of (h1 k hk) (by prove_def) fun v hv j hj h2 => ?_
      obtain rfl := succ_inj h2
      exact ((mem_sep).1 hv).2
    · exact hU'.sep_of hU'.top_mem (by prove_def) fun v hv j hj h2 => (h ⟨j, hj, h2⟩).elim
  refine not_descending_from (F := fun n => app (app φ n) (rst t n)) (by prove_def) hm fun n hn hmn => ?_
  have hn' := succ_mem_omega hn
  have h2 := ht _ hn' fun z hz => mem_succ.2 (.inl (hmn z hz))
  rw [hB _ hn'] at h2
  have h3 := ((mem_sep).1 h2).2 n hn rfl
  rwa [rst_rst (subset_succ_self n)] at h3

theorem of_mem_rjS {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb A U) {z α β : U}
    (h : opair z (opair α β) ∈ e (rjS κ χ)) : α ∈ e (jS (Vs κ) χ (cms κ (Vs κ))) ∧
      β ∈ e (jS (Vs κ) χ (cms κ (Vs κ))) := by
  obtain ⟨x, y, h1, -, h2⟩ := e.opair_mem.1 h
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h1).1).2
  rw [e.map_opair, opair_inj] at h2
  rw [h2.1, h2.2]
  exact ⟨e.mem_iff.2 ha, e.mem_iff.2 hb⟩

/-- There is no descending sequence of ordinals along a countably complete tower of measures, also in
outer models. -/
theorem not_desc_of_cc {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb A U) (hκ : IsLim κ)
    (hω : omega ∈ κ) (hχ : IsOrd χ) (hν : ∀ n, n ∈ (omega : A) → app ν n ∈ cms κ (Vs κ))
    (hc : ∀ n, n ∈ (omega : A) → ∀ X, X ∈ app ν n → sep (Vs κ) (fun v => rst v n ∈ X) ∈ app ν (succ n))
    (hcc : CC ν) {β : U} (hβ : ∀ n, n ∈ (omega : U) →
      opair (opair n (opair (app (e ν) n) (app (e ν) (succ n)))) (opair (app β n) (app β (succ n))) ∈
        e (rjS κ χ)) : False := by
  let θ := jS (Vs κ) χ (cms κ (Vs κ))
  let c : A := sep (FinSeq θ) fun t => ∀ n, succ n ∈ dom t →
    opair (opair n (opair (app ν n) (app ν (succ n)))) (opair (app t n) (app t (succ n))) ∈ rjS κ χ
  let β' : U := lam omega (app β)
  have hβ' : ∀ n, n ∈ (omega : U) → app β' n = app β n := fun n hn => app_lam hn
  have h1 : IsFunc β' omega (e θ) := (isFn_lam _).isFunc fun n hn => by
    rw [hβ' n hn]; exact (of_mem_rjS e (hβ n hn)).1
  obtain ⟨b, hb, h2⟩ := exists_thread e (c := c) h1 fun k hk => by
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    obtain ⟨t, ht, h2⟩ := e.exists_rst h1 hk'
    rw [← e.map_succ, ← h2, e.mem_iff]
    have hk1 := succ_mem_omega hk'
    refine (mem_sep).2 ⟨mem_FinSeq.2 ⟨_, hk1, ht⟩, fun n hn => ?_⟩
    rw [ht.dom_eq] at hn
    have hn2 := mem_omega_subset hk1 _ hn
    have hn1 : n ∈ (omega : A) := isOrd_omega.trans (mem_succ.2 (.inr rfl)) hn2
    have h3 : ∀ {j}, j ∈ succ k → e (app t j) = app β (e j) := fun {j} hj => by
      have hj' := e.mem_omega_iff.2 (mem_omega_subset hk1 _ hj)
      rw [e.map_app, h2, h1.app_rst (mem_omega_subset (e.mem_omega_iff.2 hk1)) (e.mem_iff.2 hj),
        hβ' _ hj']
    have hn3 : n ∈ succ k := (isOrd_of_mem_omega hk1).trans (mem_succ.2 (.inr rfl)) hn
    have h4 := hβ _ (e.mem_omega_iff.2 hn1)
    rwa [← e.map_succ, ← h3 hn, ← h3 hn3, ← e.map_app, ← e.map_app, ← e.map_opair, ← e.map_opair,
      ← e.map_opair, ← e.map_opair, e.mem_iff] at h4
  refine not_desc_of_cc₀ hκ hω hχ hν hc hcc (β := b) fun n hn => ?_
  have hn1 := succ_mem_omega hn
  have hn2 := succ_mem_omega hn1
  have h3 := h2 _ hn1
  obtain ⟨-, h3⟩ := (mem_sep).1 h3
  have h4 := h3 n (by rw [(hb.rst (mem_omega_subset hn2)).dom_eq]; exact mem_succ.2 (.inr rfl))
  rwa [hb.app_rst (mem_omega_subset hn2) (mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))),
    hb.app_rst (mem_omega_subset hn2) (mem_succ.2 (.inr rfl))] at h4

end Tower

/-! ### The ordinals of the measures over a real outside the projection -/

theorem not_thr_of_notMem_proj {V : Type u} [L.Structure V] [IsZF V] {T Q Y x : V}
    (hT : IsTreeOn T Q) (hx : IsFunc x omega omega) (hxT : x ∉ proj T Q) :
    ¬ Thr (lam omega fun n => sep Y fun v => opair (rst x n) v ∈ T) := by
  rintro ⟨t, ht, m, hm, h⟩
  have h1 : ∀ n, n ∈ (omega : V) → ∃ n', n' ∈ (omega : V) ∧ n ⊆ n' ∧ IsFunc (rst t n') n' Q ∧
      opair (rst x n') (rst t n') ∈ T := fun n hn => by
    obtain ⟨n', h2, hmn, hnn⟩ : ∃ n', n' ∈ (omega : V) ∧ m ⊆ n' ∧ n ⊆ n' := by
      rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn) with h3 | h3
      · exact ⟨n, hn, (isOrd_of_mem_omega hn).1 _ h3, Subset.refl _⟩
      · exact ⟨m, hm, Subset.refl _, h3⟩
    have h3 := h _ h2 hmn
    rw [app_lam h2] at h3
    have h4 := ((mem_sep).1 h3).2
    refine ⟨_, h2, hnn, ?_, h4⟩
    obtain ⟨k, -, h5, h6⟩ := hT.exists_of_mem h4
    rwa [← h5.dom_eq, (hx.rst (mem_omega_subset h2)).dom_eq] at h6
  refine hxT (mem_proj.2 ⟨hx, t, ht.isFunc fun n hn => ?_, fun n hn => ?_⟩)
  · obtain ⟨n', hn', h2, h3, -⟩ := h1 _ (succ_mem_omega hn)
    have h4 := h2 n (mem_succ.2 (.inr rfl))
    have h5 := h3.app_mem h4
    rwa [ht.app_rst (mem_omega_subset hn') h4] at h5
  · obtain ⟨n', hn', h2, -, h3⟩ := h1 n hn
    have h4 := hT.2 _ _ n h3 hn
    rwa [rst_rst h2, rst_rst h2] at h4

/-- **The ordinals of the measures.** Let `x` be a real of a `ℙ`-generic extension, `ℙ ∈ V_κ`, that is
not in the projection of the tree `T`. There is a function in the extension that assigns ordinals to
the pairs of a natural number and a measure, and these ordinals descend along the projections between
measures that concentrate on `T_x`. -/
theorem exists_msFun {A : Type u} [L.Structure A] [IsZFC A] {ℙ : ForcingNotion A} (G : Generic ℙ)
    {κ χ T Q : A} (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) (hχ : SmallCard χ)
    (hκχ : SizeLt (Vs κ) χ) (hκχ' : κ ∈ χ) (hT : IsTreeOn T Q) {x : G.Ext}
    (hx : IsFunc x omega omega) (hxT : x ∉ proj (G.chkEmb T) (G.chkEmb Q)) : ∃ F : G.Ext,
      (∀ n u, n ∈ (omega : G.Ext) → u ∈ G.chkEmb (cms κ (Vs κ)) →
        app F (opair n u) ∈ G.chkEmb (jS (Vs κ) χ (cms κ (Vs κ)))) ∧
      ∀ n u u', n ∈ (omega : G.Ext) → opair (rst x (succ n)) (opair u u') ∈ G.chkEmb (lkS κ T) →
        opair (opair n (opair u u')) (opair (app F (opair n u)) (app F (opair (succ n) u'))) ∈
          G.chkEmb (rjS κ χ) := by
  let i := G.chkEmb
  have hPχ : SizeLt ℙ.P χ := hκχ.of_subset (isTrans_Vs hκ.1 _ hP)
  have hχ' := G.smallCard_chk hχ hPχ
  have hT' := i.isTreeOn hT
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_ranks (Y := i (Vs κ)) (not_thr_of_notMem_proj hT' hx hxT
    (Y := i (Vs κ)))
  have hB : ∀ {n v}, n ∈ (omega : G.Ext) →
      (v ∈ app (lam omega fun n => sep (i (Vs κ)) fun v => opair (rst x n) v ∈ i T) n ↔
        v ∈ i (Vs κ) ∧ opair (rst x n) v ∈ i T) := fun {n v} hn => by rw [app_lam hn, mem_sep]
  have hrχ : ∀ n v, n ∈ (omega : G.Ext) → v ∈ i (Vs κ) → rk (app (app r n) v) ∈ i χ :=
    fun n v hn hv => by
      have h1 := hr2 (i χ) hχ' ((i.mem_Vs_iff hχ.isOrd).2 (Vs_mem_Vs hχ.1.1 hκχ')) (by
        obtain ⟨β, hβ, h1⟩ := hκχ
        exact ⟨i β, i.mem_iff.2 hβ, i.leC h1⟩) n hn
      have h2 := isTrans_Vs hχ'.isOrd _ h1 _ ((hr1 n hn).opair_app_mem hv)
      exact (mem_Vs hχ'.isOrd).1 ((isTrans_Vs hχ'.isOrd).snd_mem h2)
  -- the functions of the ground model
  let O : A := lam (prod (cms κ (Vs κ)) (funcs (Vs κ) χ)) fun p => ur (Vs κ) χ (pfst p) (psnd p)
  have hO : ∀ {U f}, U ∈ cms κ (Vs κ) → f ∈ funcs (Vs κ) χ → app O (opair U f) = ur (Vs κ) χ U f :=
    fun hU hf => by
      simp only [O]; rw [app_lam (opair_mem_prod.2 ⟨hU, hf⟩), pfst_opair, psnd_opair]
  have hex : ∀ c, c ∈ prod omega (i (cms κ (Vs κ))) → ∃ α, ∃ X g, X ∈ psnd c ∧
      g ∈ i (funcs (Vs κ) χ) ∧ (∀ v, v ∈ X → app g v = rk (app (app r (pfst c)) v)) ∧
        α = app (i O) (opair (psnd c) g) := fun c hc => by
    obtain ⟨n, u, hn, hu, rfl⟩ := mem_prod.1 hc
    obtain ⟨U, hU, rfl⟩ := i.mem_map.1 hu
    rw [pfst_opair, psnd_opair]
    let f : G.Ext := lam (i (Vs κ)) fun v => rk (app (app r n) v)
    have hf : ∀ v, v ∈ i (Vs κ) → app f v = rk (app (app r n) v) := fun v hv => app_lam hv
    obtain ⟨X, f', hX, hf'⟩ := G.exists_mem_agree_on hκ hP (mem_cms.1 hU) (f := f) fun v hv => by
      have h1 := hrχ n (i v) hn (i.mem_iff.2 hv)
      obtain ⟨w, -, h2⟩ := i.mem_map.1 h1
      exact ⟨w, (hf _ (i.mem_iff.2 hv)).trans h2⟩
    have hXκ := (mem_cms.1 hU).sub X hX
    let g : A := lam (Vs κ) fun v => sep (app f' v) fun _ => app f' v ∈ χ
    have hg : ∀ v, v ∈ Vs κ → app g v = sep (app f' v) fun _ => app f' v ∈ χ := fun v hv => app_lam hv
    have hg1 : ∀ {v}, v ∈ Vs κ → app f' v ∈ χ → app g v = app f' v := fun {v} hv h => by
      rw [hg v hv]; exact SetModel.ext fun z => by rw [mem_sep]; exact and_iff_left h
    refine ⟨_, i X, i g, i.mem_iff.2 hX, i.mem_iff.2 (mem_funcs.2 ((isFn_lam _).isFunc fun v hv => ?_)),
      fun v hv => ?_, rfl⟩
    · by_cases h : app f' v ∈ χ
      · rw [show app (lam (Vs κ) _) v = _ from hg1 hv h]; exact h
      · rw [show app (lam (Vs κ) _) v = ∅ from (hg v hv).trans (eq_empty_iff.2 fun z hz =>
          h ((mem_sep).1 hz).2)]
        exact empty_mem_lim hχ.1.1
    · obtain ⟨v, hv', rfl⟩ := i.mem_map.1 hv
      replace hv := hv'
      have h1 := i.mem_iff.2 (hXκ v hv)
      have h2 := hf' v hv
      rw [hf _ h1] at h2
      have h3 := hrχ n _ hn h1
      rw [h2, i.mem_iff] at h3
      rw [← i.map_app, hg1 (hXκ v hv) h3, h2]
  obtain ⟨F, -, hF⟩ := exists_fn (prod omega (i (cms κ (Vs κ)))) hex
  have hF' : ∀ n U, n ∈ (omega : G.Ext) → U ∈ cms κ (Vs κ) → ∃ X g, X ∈ U ∧ g ∈ funcs (Vs κ) χ ∧
      (∀ v, v ∈ X → i (app g v) = rk (app (app r n) (i v))) ∧
        app F (opair n (i U)) = i (ur (Vs κ) χ U g) := fun n U hn hU => by
    obtain ⟨X, g, h1, h2, h3, h4⟩ := hF _ (opair_mem_prod.2 ⟨hn, i.mem_iff.2 hU⟩)
    rw [psnd_opair] at h1 h4
    rw [pfst_opair] at h3
    obtain ⟨X, hX, rfl⟩ := i.mem_map.1 h1
    obtain ⟨g, hg, rfl⟩ := i.mem_map.1 h2
    refine ⟨X, g, hX, hg, fun v hv => by rw [i.map_app, h3 _ (i.mem_iff.2 hv)], ?_⟩
    rw [h4, ← i.map_opair, ← i.map_app, hO hU hg]
  have hUlp := fun U hU => isUlp_of_mem hκ hω hχ.isOrd (u := U) hU
  refine ⟨F, fun n u hn hu => ?_, fun n u u' hn h => ?_⟩
  · obtain ⟨U, hU, rfl⟩ := i.mem_map.1 hu
    obtain ⟨X, g, -, hg, -, h1⟩ := hF' n U hn hU
    rw [h1]
    exact i.mem_iff.2 (mem_jS.2 ⟨U, hU, (hUlp U hU).ur_mem_jO hg⟩)
  obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
  have hn1 := succ_mem_omega hn'
  obtain ⟨s, hs, hs'⟩ := i.exists_rst_real hx hn'
  obtain ⟨s', w, h1, h2, h3⟩ := i.opair_mem.1 h
  rw [← i.map_succ, ← hs'] at h2
  obtain rfl := i.eq_iff.1 h2
  obtain ⟨U, U', hU, hU', rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h1).1).2
  rw [i.map_opair, opair_inj] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨-, h4, h5, h6⟩ := (mem_lkS hs hn').1 h1
  obtain ⟨X, g, hX, hg, h7, h8⟩ := hF' _ U hn hU
  obtain ⟨X', g', hX', hg', h9, h10⟩ := hF' _ U' (succ_mem_omega hn) hU'
  rw [h8, h10, ← i.map_opair, ← i.map_opair, ← i.map_opair, ← i.map_opair, i.mem_iff]
  refine mem_rjS.2 ⟨⟨hn', hU, hU'⟩, ⟨mem_jS.2 ⟨U, hU, (hUlp U hU).ur_mem_jO hg⟩,
    mem_jS.2 ⟨U', hU', (hUlp U' hU').ur_mem_jO hg'⟩⟩, ?_⟩
  refine ((hUlp U hU).ur_mem_jj_iff (hUlp U' hU') (rst_mem_Vs hκ n) h6 hg hg').2 ?_
  have hu := (hUlp U' hU').ult
  refine hu.sep_of (hu.inter _ _ hX' (hu.inter _ _ h5 (h6 X hX))) (by prove_def) fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
  obtain ⟨hv2, hv3⟩ := mem_inter.1 hv2
  obtain ⟨hvκ, hv2⟩ := (mem_sep).1 hv2
  have hv3 := ((mem_sep).1 hv3).2
  rw [← i.mem_iff, h9 v hv1, h7 _ hv3]
  obtain ⟨k, -, h11, h12⟩ := hT.exists_of_mem hv2
  have h13 : succ n = k := by rw [← hs.dom_eq, h11.dom_eq]
  subst h13
  have hvn : IsFunc (rst v n) n Q := h12.rst (subset_succ_self n)
  have h14 : opair (rst s n) (rst v n) ∈ T := hT.2 _ _ n hv2 hn'
  have h15 : opair (rst x (i n)) (i (rst v n)) ∈ i T := by
    rw [← rst_rst (subset_succ_self (i n)), ← i.map_succ, ← hs', ← i.map_rst, ← i.map_opair,
      i.mem_iff]
    exact h14
  have h16 : opair (rst x (succ (i n))) (i v) ∈ i T := by
    rw [← i.map_succ, ← hs', ← i.map_opair, i.mem_iff]; exact hv2
  refine rk_mem (hr3 (i n) hn _ _ ((hB hn).2 ⟨i.mem_iff.2 (rst_mem_Vs hκ n v hvκ), h15⟩)
    ((hB (succ_mem_omega hn)).2 ⟨i.mem_iff.2 hvκ, h16⟩) (i.mem_iff.2 (rst_mem_Vs hκ n v hvκ))
    (i.mem_iff.2 hvκ) (i.isFn_iff.2 hvn.isFn) (by rw [← i.map_succ]; exact i.isFn_iff.2 h12.isFn)
    (i.subset_iff.2 rst_subset))

/-! ### Branches of the Martin-Solovay tree -/

section Branches

variable {B : Type u} [L.Structure B] [IsZF B] {m L' R θ : B}

/-- Ordinals that descend along the projections between the measures over `x` give a branch of the
Martin-Solovay tree over `x`, in any outer model. -/
theorem mem_proj_msT {U : Type u} [L.Structure U] [IsZF U] (e : EndEmb B U) {x F : U}
    (hx : IsFunc x omega omega) (hm : ∀ i, i ∈ (omega : B) → ∃ n u, app m i = opair n u)
    (hF : ∀ i, i ∈ (omega : U) → app F (app (e m) i) ∈ e θ)
    (h : ∀ n u u', n ∈ (omega : U) → opair (rst x (succ n)) (opair u u') ∈ e L' →
      opair (opair n (opair u u')) (opair (app F (opair n u)) (app F (opair (succ n) u'))) ∈ e R) :
    x ∈ proj (e (msT m L' R θ)) (e θ) := by
  refine (e.mem_proj_iniTree_iff (by prove_def)).2 ⟨hx, lam omega fun i => app F (app (e m) i),
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hF i hi, ?_⟩
  intro k s t hk hs ht hs' ht' i j n hi hj hij hin hjn hnj hL
  have hk1 := succ_mem_omega hk
  have hω := fun {i} hi => mem_omega_subset hk1 i hi
  have hyt : ∀ {i}, i ∈ succ k → e (app t i) = app F (app (e m) (e i)) := fun {i} hi => by
    have hi' := e.mem_omega_iff.2 (hω hi)
    rw [e.map_app, ht', IsFunc.app_rst (x := omega) (y := e θ) ((isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact hF i hi) (mem_omega_subset (e.mem_omega_iff.2 hk1)) (e.mem_iff.2 hi),
      app_lam hi']
  have hjk : succ n ⊆ succ k := fun z hz => (isOrd_of_mem_omega hk1).trans (hnj z hz) hj
  have hn : n ∈ (omega : B) := hω (hjk n (mem_succ.2 (.inr rfl)))
  obtain ⟨n₁, u, h1⟩ := hm i (hω hi)
  obtain ⟨n₂, u', h2⟩ := hm j (hω hj)
  rw [h1, pfst_opair] at hin
  rw [h2, pfst_opair] at hjn
  subst hin hjn
  rw [h1, h2, psnd_opair, psnd_opair] at hL ⊢
  rw [← e.mem_iff] at hL ⊢
  simp only [e.map_opair, hyt hi, hyt hj]
  rw [← e.map_app, ← e.map_app, h1, h2, e.map_opair, e.map_opair, e.map_succ]
  refine h _ _ _ (e.mem_omega_iff.2 hn) ?_
  rw [e.map_opair, e.map_opair, e.map_rst, hs', rst_rst (e.subset_iff.2 hjk), e.map_succ] at hL
  exact hL

/-- A branch of the Martin-Solovay tree over `x` gives a descending sequence along each tower that
concentrates on the tree over `x` and that the enumeration lists infinitely often. -/
theorem exists_desc_of_msT {x u : B} (hx : x ∈ proj (msT m L' R θ) θ)
    (hu : ∀ n, n ∈ (omega : B) →
      opair (rst x (succ n)) (opair (app u n) (app u (succ n))) ∈ L')
    (hm : ∀ n k, n ∈ (omega : B) → k ∈ (omega : B) → ∃ i, i ∈ (omega : B) ∧ k ∈ i ∧
      app m i = opair n (app u n)) :
    ∃ β, ∀ n, n ∈ (omega : B) →
      opair (opair n (opair (app u n) (app u (succ n)))) (opair (app β n) (app β (succ n))) ∈ R := by
  obtain ⟨hx, α, hα, h⟩ := (mem_proj_iniTree_iff (by prove_def)).1 hx
  -- the places of the measures in the enumeration
  let N : B → B → B := fun n k => lst fun i => i ∈ (omega : B) ∧ k ∈ i ∧ app m i = opair n (app u n)
  have hN : ∀ n k, n ∈ (omega : B) → k ∈ (omega : B) → N n k ∈ (omega : B) ∧ k ∈ N n k ∧
      app m (N n k) = opair n (app u n) := fun n k hn hk => by
    obtain ⟨i, hi⟩ := hm n k hn hk
    exact (lst_spec (P := fun i => i ∈ (omega : B) ∧ k ∈ i ∧ app m i = opair n (app u n))
      (isOrd_of_mem_omega hi.1) hi).2.1
  obtain ⟨I, -, hI0, hI1⟩ := exists_rec_omega (N ∅ ∅) (T := fun n k => N (succ n) k)
    (by simp only [N]; prove_def)
  have hI : ∀ n, n ∈ (omega : B) → app I n ∈ (omega : B) ∧ app m (app I n) = opair n (app u n) ∧
      n ⊆ app I n := fun n hn => by
    refine omega_induction (P := fun n => app I n ∈ (omega : B) ∧ app m (app I n) =
      opair n (app u n) ∧ n ⊆ app I n) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · obtain ⟨h1, -, h2⟩ := hN ∅ ∅ empty_mem_omega empty_mem_omega
      rw [hI0]; exact ⟨h1, h2, fun z hz => (notMem_empty z hz).elim⟩
    · obtain ⟨h1, h2, h3⟩ := hN (succ n) (app I n) (succ_mem_omega hn) ih.1
      rw [hI1 n hn]
      refine ⟨h1, h3, fun z hz => ?_⟩
      have hO := isOrd_of_mem_omega h1
      rcases mem_succ.1 hz with h4 | rfl
      · exact hO.trans (ih.2.2 z h4) h2
      · exact (isOrd_of_mem_omega hn).mem_of_subset_of_mem hO ih.2.2 h2
  refine ⟨lam omega fun n => app α (app I n), fun n hn => ?_⟩
  have hn1 := succ_mem_omega hn
  obtain ⟨h1, h2, -⟩ := hI n hn
  obtain ⟨h3, h4, h5⟩ := hI _ hn1
  have h6 : app I n ∈ app I (succ n) := by
    rw [hI1 n hn]; exact (hN (succ n) (app I n) hn1 h1).2.1
  have h7 := succ_mem_omega h3
  have h8 := mem_omega_subset h7
  have h9 : app I (succ n) ∈ succ (app I (succ n)) := mem_succ.2 (.inr rfl)
  have h10 : app I n ∈ succ (app I (succ n)) := mem_succ.2 (.inl h6)
  have h11 := h _ h3 (app I n) (app I (succ n)) n h10 h9 h6 (by rw [h2, pfst_opair])
    (by rw [h4, pfst_opair]) h5
  rw [h2, h4, psnd_opair, psnd_opair, rst_rst fun z hz => mem_succ.2 (.inl (h5 z hz)),
    hα.app_rst h8 h10, hα.app_rst h8 h9] at h11
  rw [app_lam hn, app_lam hn1]
  exact h11 (hu n hn)

end Branches

end StrongMS

end DerivedModel
