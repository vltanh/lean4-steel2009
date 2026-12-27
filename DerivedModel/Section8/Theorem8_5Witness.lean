module

public import DerivedModel.Section8.Theorem8_5Game

/-!
# Witnesses and amalgamations

Facts on the game of `Theorem8_5Game` that the claims in the proof of Theorem 8.5 share.

* `GmHyp.mem_stA_iff`: a real is in `A*` if and only if it has no witness. `exists_leftmost_wtn`:
  the leftmost witness.
* `Tle.refl`, `Lle.trans_tle`, `Tle.trans_lle`: the orders of witnesses.
* `zpS x f`: the sequence of the pairs `(x_i, f_i)`. `wtn_zpS`: a real and a branch give a witness.
* `wtn_mix_cases`: a witness for an amalgamation is a witness for the default code, or it comes from
  a witness for the embedded code that is smaller at the exit. `wtn_mix_of_wtn`, `mem_stA_of_mix`,
  `mix_mem_stA`.
* `gle_mix`: over a finite code the embedded code is below the amalgamation in the relations
  `Gle φ m`.
* `wtn_mixF_cases`, `mem_stA_of_mixF`, `gle_mixF`: the same for the amalgamation of a sequence of
  codes.
* `win_iff_src`: the winning condition `Win` is the one of the source.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
  {A φ Θ l S κ N N' B H X Y P P' Q R b d e e' x y f h i j k m p q r ρ σ τ : V}

theorem fsq_mem (hP : IsFunc P omega (prod omega κ)) : fsq P ∈ Rl V := mem_Rl.2 (isFunc_fsq hP)

/-- The sequence of the pairs `(x_i, f_i)`. -/
noncomputable def zpS (x f : V) : V := lam omega fun i => opair (app x i) (app f i)

@[defn] protected theorem DT.zpS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => zpS (f c) (g c) := by unfold DerivedModel.zpS; prove_def

theorem isFunc_zpS (hx : x ∈ Rl V) (hf : IsFunc f omega κ) : IsFunc (zpS x f) omega (prod omega κ) :=
  (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact opair_mem_prod.2 ⟨(mem_Rl.1 hx).app_mem hi, hf.app_mem hi⟩

theorem app_zpS (x f : V) (hi : i ∈ (omega : V)) : app (zpS x f) i = opair (app x i) (app f i) := app_lam hi

theorem fsq_zpS (hx : x ∈ Rl V) (hf : IsFunc f omega κ) : fsq (zpS x f) = x :=
  (isFunc_fsq (isFunc_zpS hx hf)).ext (mem_Rl.1 hx) fun i hi => by
    rw [app_fsq (isFunc_zpS hx hf) hi, app_zpS _ _ hi, pfst_opair]

theorem snq_zpS (hx : x ∈ Rl V) (hf : IsFunc f omega κ) : snq (zpS x f) = f :=
  (isFunc_snq (isFunc_zpS hx hf)).ext hf fun i hi => by
    rw [app_snq (isFunc_zpS hx hf) hi, app_zpS _ _ hi, psnd_opair]

theorem zpS_fsq_snq (hP : IsFunc P omega (prod omega κ)) : zpS (fsq P) (snq P) = P :=
  (isFn_lam _).ext hP.isFn fun i hi => by
    change app (zpS (fsq P) (snq P)) i = _
    obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (hP.app_mem hi)
    rw [app_zpS _ _ hi, app_fsq hP hi, app_snq hP hi, h, pfst_opair, psnd_opair]

/-! ### The orders -/

theorem isWellOn_ple (hκ : IsOrd κ) :
    IsWellOn (lexR (memR omega) omega (memR κ) κ) (prod (omega : V) κ) :=
  isWellOn_lexR (isWellOn_memR isOrd_omega) (isWellOn_memR hκ)

theorem Ple.trans (hκ : IsOrd κ) (hp : p ∈ prod (omega : V) κ) (hq : q ∈ prod (omega : V) κ)
    (hr : r ∈ prod (omega : V) κ) (h : Ple κ p q) (h' : Ple κ q r) : Ple κ p r := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact .inr h
    · exact .inr ((isWellOn_ple hκ).1 _ hp _ hq _ hr h h')

theorem Ple.antisymm (hκ : IsOrd κ) (hp : p ∈ prod (omega : V) κ) (hq : q ∈ prod (omega : V) κ)
    (h : Ple κ p q) (h' : Ple κ q p) : p = q := by
  rcases h with h | h
  · exact h
  · rcases h' with h' | h'
    · exact h'.symm
    · exact ((isWellOn_ple hκ).irrefl hp ((isWellOn_ple hκ).1 _ hp _ hq _ hp h h')).elim

/-- The order of pairs with the same second component. -/
theorem ple_of_subset (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (hk : k ∈ κ) (h : i ⊆ j) :
    Ple κ (opair i k) (opair j k) := by
  rcases (nat_subset_iff hi hj).1 h with h | rfl
  · exact .inr (opair_mem_lexR.2 ⟨⟨⟨hi, hk⟩, hj, hk⟩, .inl (opair_mem_memR.2 ⟨hi, hj, h⟩)⟩)
  · exact .inl rfl

/-- The first component is monotone. -/
theorem Ple.subset_fst (hq : q ∈ prod (omega : V) κ) (h : Ple κ p q) : pfst p ⊆ pfst q := by
  rcases h with rfl | h
  · exact Subset.refl _
  · have h1 := ((mem_sep).1 h).1
    obtain ⟨a, b, hp', -, h2⟩ := mem_prod.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 hp'
    obtain ⟨j, y, hj, hy, rfl⟩ := mem_prod.1 hq
    rw [pfst_opair, pfst_opair]
    rcases (opair_mem_lexR.1 h).2 with h3 | ⟨rfl, -⟩
    · exact subset_of_mem_omega hj (opair_mem_memR.1 h3).2.2
    · exact Subset.refl _

/-- Two sequences agree up to `k`, or there is a first place at which they differ. -/
theorem exists_ne_at (hP : IsFunc P omega X) (hQ : IsFunc Q omega X) (hk : k ∈ (omega : V)) :
    rst P k = rst Q k ∨ ∃ i, i ∈ k ∧ rst P i = rst Q i ∧ app P i ≠ app Q i := by
  refine omega_induction (P := fun k => rst P k = rst Q k ∨ ∃ i, i ∈ k ∧ rst P i = rst Q i ∧
    app P i ≠ app Q i) (by prove_def) (.inl (by rw [rst_empty, rst_empty])) (fun k hk ih => ?_) hk
  rcases ih with h | ⟨i, hi, h⟩
  · by_cases h1 : app P k = app Q k
    · left; rw [← hP.snoc_rst hk, ← hQ.snoc_rst hk, h, h1]
    · exact .inr ⟨k, mem_succ.2 (.inr rfl), h, h1⟩
  · exact .inr ⟨i, mem_succ.2 (.inl hi), h⟩

theorem fsq_congr (hP : IsFunc P omega (prod omega κ)) (hQ : IsFunc Q omega (prod omega κ))
    (hk : k ∈ (omega : V)) (h : rst P k = rst Q k) : ∀ i, i ∈ k → app (fsq P) i = app (fsq Q) i :=
  fun i hi => by
    have h1 := mem_omega_subset hk
    rw [app_fsq hP (h1 i hi), app_fsq hQ (h1 i hi), ← hP.app_rst h1 hi, h, hQ.app_rst h1 hi]

theorem Tle.refl : Tle κ N P P := fun _ _ _ _ => .inl rfl

theorem Lle.tle (h : Lle κ P Q) : Tle κ N P Q := fun i hi _ => h i hi

theorem Lle.trans_tle (hκ : IsOrd κ) (hN : N ∈ (omega : V)) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (hR : IsFunc R omega (prod omega κ)) (h : Lle κ P Q)
    (h' : Tle κ N Q R) : Tle κ N P R := fun i hi hd hPR => by
  rcases exists_ne_at hP hQ hi with h1 | ⟨j, hj, h1, h2⟩
  · refine (h i hi h1).trans hκ (hP.app_mem hi) (hQ.app_mem hi) (hR.app_mem hi) (h' i hi ?_ (h1 ▸ hPR))
    rwa [← encn_congr' hi (fsq_congr hP hQ hi h1)]
  · have hjω := mem_omega_of_mem hi hj
    have hji := subset_of_mem_omega hi hj
    have h3 := rst_eq_of_subset hji hPR
    have h4 : app P j = app R j := by
      rw [← hP.app_rst (mem_omega_subset hi) hj, hPR, hR.app_rst (mem_omega_subset hi) hj]
    refine (h2 ((h j hjω h1).antisymm hκ (hP.app_mem hjω) (hQ.app_mem hjω) ?_)).elim
    rw [h4]
    refine h' j hjω ?_ (h1 ▸ h3)
    rw [← encn_congr' hjω (fsq_congr hP hQ hjω h1)]
    exact hd.of_subset hN (encn_mem (fsq_mem hP) hi) (encn_mem (fsq_mem hP) hjω)
      (encn_subset_encn (fsq_mem hP) hi hjω hji)

theorem Tle.trans_lle (hκ : IsOrd κ) (hN : N ∈ (omega : V)) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (hR : IsFunc R omega (prod omega κ)) (h : Tle κ N P Q)
    (h' : Lle κ Q R) : Tle κ N P R := fun i hi hd hPR => by
  rcases exists_ne_at hP hQ hi with h1 | ⟨j, hj, h1, h2⟩
  · exact (h i hi hd h1).trans hκ (hP.app_mem hi) (hQ.app_mem hi) (hR.app_mem hi) (h' i hi (h1 ▸ hPR))
  · have hjω := mem_omega_of_mem hi hj
    have hji := subset_of_mem_omega hi hj
    have h3 := rst_eq_of_subset hji hPR
    have h4 : app P j = app R j := by
      rw [← hP.app_rst (mem_omega_subset hi) hj, hPR, hR.app_rst (mem_omega_subset hi) hj]
    refine (h2 (Ple.antisymm hκ (hP.app_mem hjω) (hQ.app_mem hjω) (h j hjω ?_ h1) ?_)).elim
    · exact hd.of_subset hN (encn_mem (fsq_mem hP) hi) (encn_mem (fsq_mem hP) hjω)
        (encn_subset_encn (fsq_mem hP) hi hjω hji)
    · rw [h4]; exact h' j hjω (h1 ▸ h3)

/-! ### Witnesses -/

theorem Wtn.isFunc_snq (hP : Wtn S κ σ P) : IsFunc (snq P) omega κ := SetModel.isFunc_snq hP.1

/-- A real `x` and a branch over `σ*(x)` give a witness. -/
theorem wtn_zpS (hx : x ∈ Rl V) (hf : IsFunc f omega κ)
    (h : ∀ n, n ∈ (omega : V) → opair (rst (lpa σ x) n) (rst f n) ∈ S) : Wtn S κ σ (zpS x f) :=
  ⟨isFunc_zpS hx hf, fun n hn => by rw [fsq_zpS hx hf, snq_zpS hx hf]; exact h n hn⟩

theorem GmHyp.mem_stA_iff (H : GmHyp A φ Θ l S κ) (hσ : σ ∈ Rl V) : σ ∈ stA A ↔ ¬ ∃ P, Wtn S κ σ P := by
  have h1 : ∀ y, y ∈ Rl V → (y ∉ A ↔ y ∈ proj S κ) := fun y hy => by
    rw [← H.compl, mem_sdiff, and_iff_right hy]
  rw [mem_stA, and_iff_right hσ]
  constructor
  · rintro h ⟨P, hP, h2⟩
    have hx := fsq_mem hP
    exact (h1 _ (lpa_mem hσ hx)).2 (mem_proj.2 ⟨mem_Rl.1 (lpa_mem hσ hx), snq P, SetModel.isFunc_snq hP, h2⟩)
      (h _ hx)
  · refine fun h x hx => by_contra fun h2 => h ?_
    obtain ⟨-, f, hf, h3⟩ := mem_proj.1 ((h1 _ (lpa_mem hσ hx)).1 h2)
    exact ⟨_, wtn_zpS hx hf h3⟩

/-- **The leftmost witness.** -/
theorem exists_leftmost_wtn (hκ : IsOrd κ) (hσ : σ ∈ Rl V) (h : ∃ P, Wtn S κ σ P) :
    ∃ P, Wtn S κ σ P ∧ ∀ Q, Wtn S κ σ Q → Lle κ P Q := by
  obtain ⟨T, hT⟩ : ∃ T : V, T = sep (FinSeq (prod omega κ)) fun t => ∃ P, IsFunc P omega (prod omega κ) ∧
      rst P (dom t) = t ∧ opair (rst (lpa σ (fsq P)) (dom t)) (rst (snq P) (dom t)) ∈ S := ⟨_, rfl⟩
  have h1 : ∀ Q, IsFunc Q omega (prod omega κ) →
      ((∀ n, n ∈ (omega : V) → rst Q n ∈ T) ↔ Wtn S κ σ Q) := fun Q hQ => by
    rw [Wtn, and_iff_right hQ]
    refine forall_congr' fun n => imp_congr_right fun hn => ?_
    have hd : dom (rst Q n) = n := (hQ.rst (mem_omega_subset hn)).dom_eq
    rw [hT, mem_sep, hd, and_iff_right (hQ.rst_mem_FinSeq hn)]
    refine ⟨fun ⟨P, hP, h2, h3⟩ => ?_, fun h2 => ⟨Q, hQ, rfl, h2⟩⟩
    have h4 := fsq_congr hP hQ hn h2
    have h5 : rst (lpa σ (fsq P)) n = rst (lpa σ (fsq Q)) n :=
      (rst_eq_iff (lpa_mem hσ (fsq_mem hP)) (lpa_mem hσ (fsq_mem hQ)) hn).2 fun i hi =>
        app_lpa_congr (mem_omega_of_mem hn hi) fun j hj => h4 j ((mem_succ.1 hj).elim
          (fun h6 => (isOrd_of_mem_omega hn).trans h6 hi) fun h6 => h6 ▸ hi)
    have h6 : rst (snq P) n = rst (snq Q) n := by
      have hs := mem_omega_subset hn
      refine ((SetModel.isFunc_snq hP).rst hs).ext ((SetModel.isFunc_snq hQ).rst hs) fun i hi => ?_
      rw [(SetModel.isFunc_snq hP).app_rst hs hi, (SetModel.isFunc_snq hQ).app_rst hs hi, app_snq hP (hs i hi),
        app_snq hQ (hs i hi), ← hP.app_rst hs hi, h2, hQ.app_rst hs hi]
    rwa [← h5, ← h6]
  obtain ⟨P, hP⟩ := h
  obtain ⟨⟨h2, h3⟩, h4⟩ := exists_leftmost (isWellOn_ple hκ) ⟨P, hP.1, (h1 P hP.1).2 hP⟩
  exact ⟨_, (h1 _ h2).1 h3, fun Q hQ i hi h5 => h4 Q hQ.1 ((h1 Q hQ.1).2 hQ) i hi h5⟩

section Mix

variable (hN : N ∈ (omega : V)) (hN' : N' ∈ (omega : V)) (hNN : N ⊆ N') (hh : IsSh N' h)
  (hd : d ∈ Rl V) (hb : b ∈ Rl V) (hdb : ∀ i, i ∈ N → app d i = app b i)
include hN hN' hNN hh hd hb hdb

omit hd in
/-- **Witnesses for amalgamations.** A witness `Q` for the amalgamation is a witness for the default
code `d`, or it comes from a witness `P` for the embedded code `b`. Then `P` and `Q` agree up to the
exit `e` from the domain, and the first component of `P` is smaller at `e`. -/
theorem wtn_mix_cases (hQ : Wtn S κ (mix N h d b) Q) : Wtn S κ d Q ∨
    ∃ P e, Wtn S κ b P ∧ IsEx N (fsq P) e ∧ fsq Q = embR N h (fsq P) ∧ rst P e = rst Q e ∧
      snq P = snq Q ∧ app (fsq P) e ∈ app (fsq Q) e := by
  have hx := fsq_mem hQ.1
  have hf := hQ.isFunc_snq
  by_cases h1 : ∃ y, y ∈ Rl V ∧ embR N h y = fsq Q
  · obtain ⟨y, hy, h1⟩ := h1
    obtain ⟨e, he⟩ := exists_isEx hN hy
    refine .inr ⟨zpS y (snq Q), e, wtn_zpS hy hf fun n hn => ?_, ?_, ?_, ?_, snq_zpS hy hf, ?_⟩
    · rw [← lpa_mix_embR hN hh hN' hNN hb hdb hy, h1]; exact hQ.2 n hn
    · rwa [fsq_zpS hy hf]
    · rw [fsq_zpS hy hf, h1]
    · have hs := mem_omega_subset he.1
      refine ((isFunc_zpS hy hf).rst hs).ext (hQ.1.rst hs) fun i hi => ?_
      have hi' := hs i hi
      rw [(isFunc_zpS hy hf).app_rst hs hi, hQ.1.app_rst hs hi, ← zpS_fsq_snq hQ.1, app_zpS _ _ hi',
        app_zpS _ _ hi', snq_zpS hx hf, ← h1,
        app_emb_of_ne h hN hy he hi' fun h2 => mem_irrefl e (h2 ▸ hi)]
    · rw [fsq_zpS hy hf, ← h1, app_emb_of_isEx h he]; exact hh.lt _ ((mem_Rl.1 hy).app_mem he.1)
  · refine .inl ⟨hQ.1, fun n hn => ?_⟩
    rw [← lpa_mix_of_notMem hN hh hx fun y hy h2 => h1 ⟨y, hy, h2⟩]; exact hQ.2 n hn

omit hd in
/-- A witness for the embedded code gives a witness for the amalgamation. -/
theorem wtn_mix_of_wtn (hP : Wtn S κ b P) : ∃ Q, Wtn S κ (mix N h d b) Q := by
  have hy := fsq_mem hP.1
  exact ⟨_, wtn_zpS (embR_mem hh.func hy) hP.isFunc_snq fun n hn => by
    rw [lpa_mix_embR hN hh hN' hNN hb hdb hy]; exact hP.2 n hn⟩

omit hd in
/-- The amalgamation is above the embedded code in the relations for the elements of the domain. -/
theorem gle_mix (hmN : InDm N m) : Gle φ m b (mix N h d b) := by
  refine ⟨_, isLip_embR (N := N) hh, fun x k hx hk hxk => ?_⟩
  rw [app_lam hx, lpa_mix_embR hN hh hN' hNN hb hdb hx]
  obtain ⟨e, he⟩ := exists_isEx hN hx
  refine ⟨?_, Subset.refl _⟩
  rw [← hxk] at hmN ⊢
  have h1 := (he.dm hN hx hk).1 hmN
  exact encn_congr' hk fun i hi => app_emb_of_ne h hN hx he (mem_omega_of_mem hk hi) fun h2 =>
    mem_irrefl e (h1 e (h2 ▸ hi))

omit hd in
/-- The embedded code of an amalgamation in `A*` is in `A*`. -/
theorem mem_stA_of_mix (h1 : mix N h d b ∈ stA A) : b ∈ stA A :=
  mem_stA.2 ⟨hb, fun y hy => by
    rw [← lpa_mix_embR hN hh hN' hNN hb hdb hy]; exact (mem_stA.1 h1).2 _ (embR_mem hh.func hy)⟩

/-- An amalgamation of codes in `A*` is in `A*`. -/
theorem mix_mem_stA (h1 : d ∈ stA A) (h2 : b ∈ stA A) : mix N h d b ∈ stA A :=
  mem_stA.2 ⟨mix_mem hN hh hd hb, fun x hx => by
    by_cases h3 : ∃ y, y ∈ Rl V ∧ embR N h y = x
    · obtain ⟨y, hy, rfl⟩ := h3
      rw [lpa_mix_embR hN hh hN' hNN hb hdb hy]; exact (mem_stA.1 h2).2 y hy
    · rw [lpa_mix_of_notMem hN hh hx fun y hy h4 => h3 ⟨y, hy, h4⟩]; exact (mem_stA.1 h1).2 x hx⟩

end Mix

section MixF

variable (hN : N ∈ (omega : V)) (hH : IsFam N H) (hB : ∀ i, i ∈ (omega : V) → app B i ∈ Rl V)
  (hdB : ∀ i, i ∈ (omega : V) → ∀ j, j ∈ N → app d j = app (app B i) j)
include hN hH hB hdB

/-- A witness for the amalgamation of the codes `B_i` is a witness for the default code, or it comes
from a witness for some `B_i` that is smaller at the exit. -/
theorem wtn_mixF_cases (hQ : Wtn S κ (mixF N H d B) Q) : Wtn S κ d Q ∨
    ∃ i P e, i ∈ (omega : V) ∧ Wtn S κ (app B i) P ∧ IsEx N (fsq P) e ∧ rst P e = rst Q e ∧
      app (fsq P) e ∈ app (fsq Q) e := by
  have hx := fsq_mem hQ.1
  by_cases h1 : ∃ i y, i ∈ (omega : V) ∧ y ∈ Rl V ∧ embR N (app H i) y = fsq Q
  · obtain ⟨i, y, hi, hy, h1⟩ := h1
    have h2 : lpa (mixF N H d B) (fsq Q) = lpa (mix N (app H i) d (app B i)) (fsq Q) := by
      rw [← h1, lpa_mixF_embR hN hH hB hdB hi hy,
        lpa_mix_embR hN (hH.sh i hi) hN (Subset.refl _) (hB i hi) (hdB i hi) hy]
    rcases wtn_mix_cases hN hN (Subset.refl _) (hH.sh i hi) (hB i hi) (hdB i hi)
      (Q := Q) (S := S) (κ := κ) ⟨hQ.1, fun n hn => h2 ▸ hQ.2 n hn⟩ with h3 | ⟨P, e, h3, h4, -, h5, -, h6⟩
    · exact .inl h3
    · exact .inr ⟨i, P, e, hi, h3, h4, h5, h6⟩
  · refine .inl ⟨hQ.1, fun n hn => ?_⟩
    rw [← lpa_mixF_of_not (B := B) hN hH hx fun i y hi hy h2 => h1 ⟨i, y, hi, hy, h2⟩]; exact hQ.2 n hn

/-- The amalgamation is above each embedded code in the relations for the elements of the domain. -/
theorem gle_mixF (hi : i ∈ (omega : V)) (hmN : InDm N m) : Gle φ m (app B i) (mixF N H d B) := by
  refine ⟨_, isLip_embR (N := N) (hH.sh i hi), fun x k hx hk hxk => ?_⟩
  rw [app_lam hx, lpa_mixF_embR hN hH hB hdB hi hx]
  obtain ⟨e, he⟩ := exists_isEx hN hx
  refine ⟨?_, Subset.refl _⟩
  rw [← hxk] at hmN ⊢
  have h1 := (he.dm hN hx hk).1 hmN
  exact encn_congr' hk fun i hi => app_emb_of_ne _ hN hx he (mem_omega_of_mem hk hi) fun h2 =>
    mem_irrefl e (h1 e (h2 ▸ hi))

/-- The embedded codes of an amalgamation in `A*` are in `A*`. -/
theorem mem_stA_of_mixF (hi : i ∈ (omega : V)) (h1 : mixF N H d B ∈ stA A) : app B i ∈ stA A :=
  mem_stA.2 ⟨hB i hi, fun y hy => by
    rw [← lpa_mixF_embR hN hH hB hdB hi hy]
    exact (mem_stA.1 h1).2 _ (embR_mem (hH.sh i hi).func hy)⟩

end MixF

/-! ### The payoff of the source -/

/-- The order up to the exit is the lexicographic order of the pairs that end with the exit. -/
theorem tle_iff_exLex (hκ : IsOrd κ) (hN : N ∈ (omega : V)) (hP : IsFunc P omega (prod omega κ))
    (hQ : IsFunc Q omega (prod omega κ)) (he : IsEx N (fsq P) e) (he' : IsEx N (fsq Q) e') :
    Tle κ N P Q ↔ ExLex κ P e Q e' := by
  have hse := succ_mem_omega he.1
  constructor
  · intro h
    rcases exists_ne_at hP hQ hse with h1 | ⟨i, hi, h1, h2⟩
    · have h3 : e = e' := (he.congr (fsq_congr hP hQ hse h1)).unique he' hN (fsq_mem hQ)
      exact .inl ⟨h3, h3 ▸ h1⟩
    · have hiω := mem_omega_of_mem hse hi
      have h3 : InDm N (encn (fsq P) i) := (he.dm hN (fsq_mem hP) hiω).2
        ((mem_succ.1 hi).elim (subset_of_mem_omega he.1) fun h => h ▸ Subset.refl _)
      have h4 : InDm N (encn (fsq Q) i) := by
        rwa [← encn_congr' hiω (fsq_congr hP hQ hiω h1)]
      have h5 := (he'.dm hN (fsq_mem hQ) hiω).1 h4
      exact .inr ⟨i, hi, mem_succ.2 ((nat_subset_iff hiω he'.1).1 h5), h1, (h i hiω h3 h1).resolve_left h2⟩
  · intro h i hi hd h1
    have hie : i ∈ succ e := mem_succ.2 ((nat_subset_iff hi he.1).1 ((he.dm hN (fsq_mem hP) hi).1 hd))
    rcases h with ⟨rfl, h2⟩ | ⟨j, hj, -, h2, h3⟩
    · left; rw [← hP.app_rst (mem_omega_subset hse) hie, h2, hQ.app_rst (mem_omega_subset hse) hie]
    · have hjω := mem_omega_of_mem hse hj
      rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega hjω) with h4 | rfl | h4
      · left; rw [← hP.app_rst (mem_omega_subset hjω) h4, h2, hQ.app_rst (mem_omega_subset hjω) h4]
      · exact .inr h3
      · have h5 : app P j = app Q j := by
          rw [← hP.app_rst (mem_omega_subset hi) h4, h1, hQ.app_rst (mem_omega_subset hi) h4]
        rw [h5] at h3
        exact ((isWellOn_ple hκ).irrefl (hQ.app_mem hjω) h3).elim

/-- **The payoff is the one of the source**: the conditions (1), (2) and (3) on p. 4 of the
preprint. -/
theorem win_iff_src (H : GmHyp A φ Θ l S κ) (hN : N ∈ (omega : V)) (hσ : σ ∈ Rl V) (hτ : τ ∈ Rl V) :
    Win A Θ S κ N X σ τ ↔ SrcWin A Θ S κ N X σ τ := by
  have hσ' := H.mem_stA_iff hσ
  have hτ' := H.mem_stA_iff hτ
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hs : σ ∈ stA A
    · refine .inr (.inr ⟨hs, hτ'.2 fun ⟨P, hP⟩ => ?_, h2 hs⟩)
      obtain ⟨Q, hQ, -⟩ := h1 P hP
      exact hσ'.1 hs ⟨Q, hQ⟩
    · by_cases ht : τ ∈ stA A
      · exact .inl ⟨hs, ht⟩
      · obtain ⟨P, hP⟩ := exists_leftmost_wtn H.ordS hσ (not_not.1 fun h => hs (hσ'.2 h))
        obtain ⟨Q, hQ⟩ := exists_leftmost_wtn H.ordS hτ (not_not.1 fun h => ht (hτ'.2 h))
        obtain ⟨e, he⟩ := exists_isEx hN (fsq_mem hP.1.1)
        obtain ⟨e', he'⟩ := exists_isEx hN (fsq_mem hQ.1.1)
        obtain ⟨R, hR, h3⟩ := h1 Q hQ.1
        exact .inr (.inl ⟨hs, ht, P, Q, e, e', hP, hQ, he, he', (tle_iff_exLex H.ordS hN hP.1.1 hQ.1.1 he he').1
          ((hP.2 R hR).trans_tle H.ordS hN hP.1.1 hR.1 hQ.1.1 h3)⟩)
  · rintro (⟨hs, ht⟩ | ⟨hs, ht, P, Q, e, e', hP, hQ, he, he', h⟩ | ⟨hs, ht, h⟩)
    · exact ⟨fun P hP => (hτ'.1 ht ⟨P, hP⟩).elim, fun h => (hs h).elim⟩
    · refine ⟨fun R hR => ⟨P, hP.1, ?_⟩, fun h => (hs h).elim⟩
      exact ((tle_iff_exLex H.ordS hN hP.1.1 hQ.1.1 he he').2 h).trans_lle H.ordS hN hP.1.1 hQ.1.1 hR.1 (hQ.2 R hR)
    · exact ⟨fun P hP => (hτ'.1 ht ⟨P, hP⟩).elim, fun _ => h⟩

end DerivedModel
