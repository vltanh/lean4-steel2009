module

public import SetModel.Suslin.LargestSuslin

/-!
# The lengths of the prewellorders in a larger pointclass

Let `Λ` and `Γ` be pointclasses that are closed under complements and quantifiers over the reals. The
ordinal `supNm Λ` is the supremum of the lengths of the prewellorders of the reals in `Λ`.

* `AD.supNm_mem_supNm`: if some set `E ∈ Γ` is not in `Λ`, then `supNm Λ ∈ supNm Γ`.

All prewellorders in `Λ` are continuous preimages of `E` or of its complement, by Wadge's lemma. Let
`rkR R x` be the rank of the real `x` in the prewellorder `R` (`IsPwo R`). The rank of `x` in the preimage of
`E` with the code `c`, as a function of `c` and `x`, is a norm with values that cover `supNm Λ`. Its
prewellorder is in `Γ`, because the comparison of the ranks in two prewellorders has a definition that is
uniform in the prewellorders: by the Coding Lemma there is a real that codes a set of pairs of reals of the
same rank (`AD.app_subset_app_iff`).

This is used in the proof that every Suslin and co-Suslin set of reals is in the largest good class.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {R R' E Λ Γ g g' α α' x y u e w c : V}

/-! ### Ranks in a prewellorder -/

/-- The set `R` of reals codes a prewellorder of the reals. -/
def IsPwo (R : V) : Prop := ∃ g α, IsNm (Rl V) g α ∧ nmR g = R

/-- The rank of the real `x` in the prewellorder that `R` codes. -/
noncomputable def rkR (R x : V) : V := lst fun ξ => ∃ g α, IsNm (Rl V) g α ∧ nmR g = R ∧ ξ = app g x

@[defn] protected theorem DP.isPwo {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsPwo (f c) := by
  unfold DerivedModel.IsPwo; prove_def

@[defn] protected theorem DT.rkR {f h : (Fin n → V) → V} (hf : DT f) (hh : DT h) :
    DT fun c => rkR (f c) (h c) := by unfold DerivedModel.rkR; prove_def

theorem rkR_eq (hg : IsNm (Rl V) g α) (h : nmR g = R) (hx : x ∈ Rl V) : rkR R x = app g x := by
  obtain ⟨-, ⟨g', α', hg', h1, h2⟩, -⟩ :=
    lst_spec (P := fun ξ => ∃ g α, IsNm (Rl V) g α ∧ nmR g = R ∧ ξ = app g x) (hg.isOrd_app hx)
      ⟨g, α, hg, h, rfl⟩
  rw [rkR, h2, (hg'.unique_of_nmR hg (h1.trans h.symm)).1]

/-- The prewellorders of the reals, in terms of quantifiers over the reals. -/
theorem isPwo_iff (hdc : DCon (Rl V)) (hR : R ⊆ Rl V) : IsPwo R ↔
    (∀ x, x ∈ Rl V → ∀ y, y ∈ Rl V → jn x y ∈ R ∨ jn y x ∈ R) ∧
    (∀ x, x ∈ Rl V → ∀ y, y ∈ Rl V → ∀ z, z ∈ Rl V → jn x y ∈ R → jn y z ∈ R → jn x z ∈ R) ∧
    ¬ ∃ s, s ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → jn (row k s) (row (succ k) s) ∉ R := by
  constructor
  · rintro ⟨g, α, hg, rfl⟩
    refine ⟨fun x hx y hy => ?_, fun x hx y hy z hz h1 h2 => ?_, fun ⟨s, hs, h1⟩ => ?_⟩
    · rw [jn_mem_nmR hx hy, jn_mem_nmR hy hx]
      exact ((hg.isOrd_app hx).mem_or_subset (hg.isOrd_app hy)).imp
        (fun h => (hg.isOrd_app hy).1 _ h) id
    · rw [jn_mem_nmR hx hy] at h1
      rw [jn_mem_nmR hy hz] at h2
      rw [jn_mem_nmR hx hz]; exact Subset.trans h1 h2
    · refine not_descending_from (F := fun k => app g (row k s)) (by prove_def) empty_mem_omega
        fun k hk _ => ?_
      have h2 := row_mem hs hk
      have h3 := row_mem hs (succ_mem_omega hk)
      have h4 := h1 k hk
      rw [jn_mem_nmR h2 h3] at h4
      exact (hg.mem_iff h3 h2).2 h4
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨g, α, hg, h4⟩ := exists_norm (X := Rl V) (R := fun x y => jn x y ∈ R)
      (fun x y hx hy => h1 x hx y hy) (fun x y z hx hy hz => h2 x hx y hy z hz) fun B hB ⟨x₀, hx₀⟩ => by
        by_contra hn
        push Not at hn
        obtain ⟨f, hf, -, h5⟩ := (hdc.sub hB).exists_seq (R := fun x y => jn x y ∉ R) hx₀ hn
        obtain ⟨s, hs, h6⟩ := exists_row (hf.isFn.isFunc fun k hk => hB _ (hf.app_mem hk))
        exact h3 ⟨s, hs, fun k hk => by rw [h6 k hk, h6 _ (succ_mem_omega hk)]; exact h5 k hk⟩
    refine ⟨g, α, hg, SetModel.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · have hw' := nmR_subset g w hw
      rw [← jn_evn_odd hw'] at hw ⊢
      rw [jn_mem_nmR (evn_mem hw') (odd_mem hw')] at hw
      exact (h4 _ _ (evn_mem hw') (odd_mem hw')).2 hw
    · have hw' := hR w hw
      rw [← jn_evn_odd hw'] at hw ⊢
      rw [jn_mem_nmR (evn_mem hw') (odd_mem hw')]
      exact (h4 _ _ (evn_mem hw') (odd_mem hw')).1 hw

/-! ### The comparison of ranks -/

/-- The reals of the same rank as `u` in the prewellorder `R`. -/
noncomputable def fbR (R u : V) : V := sep (Rl V) fun b => jn b u ∈ R ∧ jn u b ∈ R

/-- The reals of a larger rank than `u` in the prewellorder `R`. -/
noncomputable def abR (R u : V) : V := sep (Rl V) fun b => jn b u ∉ R

@[defn] protected theorem DT.fbR {f h : (Fin n → V) → V} (hf : DT f) (hh : DT h) :
    DT fun c => fbR (f c) (h c) := by unfold DerivedModel.fbR; prove_def

@[defn] protected theorem DT.abR {f h : (Fin n → V) → V} (hf : DT f) (hh : DT h) :
    DT fun c => abR (f c) (h c) := by unfold DerivedModel.abR; prove_def

theorem fbR_nmR (hu : u ∈ Rl V) : fbR (nmR g) u = fib (Rl V) g (app g u) := SetModel.ext fun b => by
  rw [fbR, mem_sep, mem_fib]
  refine and_congr_right fun hb => ?_
  rw [jn_mem_nmR hb hu, jn_mem_nmR hu hb]
  exact ⟨fun h => SetModel.ext fun z => ⟨h.1 z, h.2 z⟩, fun h => h ▸ ⟨Subset.refl _, Subset.refl _⟩⟩

theorem abR_nmR (hg : IsNm (Rl V) g α) (hu : u ∈ Rl V) :
    abR (nmR g) u = abv (Rl V) g (app g u) := SetModel.ext fun b => by
  rw [abR, mem_sep, mem_abv]
  refine and_congr_right fun hb => ?_
  rw [or_iff_right (not_not.2 hb), jn_mem_nmR hb hu, hg.mem_iff hu hb]

/-- The real `e` codes a comparison of the prewellorder `R` up to `x` with the prewellorder `R'` up to `y`. -/
def CmpR (R x R' y e : V) : Prop :=
  (∀ u, u ∈ Rl V → jn u x ∈ R → ∃ q, q ∈ Rl V ∧ q ∈ Uc (fbR R u) (abR R u) e ∧ jn (odd q) y ∈ R') ∧
    ∀ u, u ∈ Rl V → ∀ u', u' ∈ Rl V → ∀ q, q ∈ Rl V → ∀ q', q' ∈ Rl V → jn u' u ∉ R →
      q ∈ Uc (fbR R u) (abR R u) e → q' ∈ Uc (fbR R u') (abR R u') e → jn (odd q') (odd q) ∉ R'

@[defn] protected theorem DP.cmpR {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => CmpR (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold DerivedModel.CmpR; prove_def

/-- **The comparison of the ranks in two prewellorders** by a real that codes a set of pairs of reals of the
same rank. -/
theorem AD.app_subset_app_iff (h : AD V) (hg : IsNm (Rl V) g α) (hg' : IsNm (Rl V) g' α')
    (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    app g x ⊆ app g' y ↔ ∃ e, e ∈ Rl V ∧ CmpR (nmR g) x (nmR g') y e := by
  constructor
  · intro hxy
    have hZ : ∀ {q}, q ∈ sep (Rl V) (fun q => app g (evn q) = app g' (odd q)) ↔
        q ∈ Rl V ∧ app g (evn q) = app g' (odd q) := mem_sep
    generalize sep (Rl V) (fun q => app g (evn q) = app g' (odd q)) = Z at hZ
    obtain ⟨e, he, h1⟩ := h.coding (X := Rl V) (l := α) (π := g) (Z := Z) (Subset.refl _) hg.1
      fun q hq => (hZ.1 hq).1
    have h2 : ∀ u, u ∈ Rl V → ∀ q, q ∈ Uc (fbR (nmR g) u) (abR (nmR g) u) e →
        q ∈ Rl V ∧ app g' (odd q) = app g u := fun u hu q hq => by
      rw [fbR_nmR hu, abR_nmR hg hu] at hq
      obtain ⟨h3, h4⟩ := (h1 _ (hg.2.1.app_mem hu)).1 q hq
      obtain ⟨h5, h6⟩ := hZ.1 h3
      exact ⟨h5, h6 ▸ (mem_fib.1 h4).2⟩
    refine ⟨e, he, fun u hu hux => ?_, fun u hu u' hu' q _ q' _ huu hq hq' => ?_⟩
    · rw [jn_mem_nmR hu hx] at hux
      have h3 : app g u ∈ α' := (hg.isOrd_app hu).mem_of_subset_of_mem hg'.1
        (Subset.trans hux hxy) (hg'.2.1.app_mem hy)
      obtain ⟨v, hv, h4⟩ := hg'.2.2 _ h3
      obtain ⟨q, hq⟩ := (h1 _ (hg.2.1.app_mem hu)).2 ⟨jn u v, hZ.2 ⟨jn_mem hu hv, by
        rw [evn_jn hu hv, odd_jn hu hv, h4]⟩, mem_fib.2 ⟨by rw [evn_jn hu hv]; exact hu, by
        rw [evn_jn hu hv]⟩⟩
      rw [← fbR_nmR hu, ← abR_nmR hg hu] at hq
      obtain ⟨h5, h6⟩ := h2 u hu q hq
      exact ⟨q, h5, hq, by rw [jn_mem_nmR (odd_mem h5) hy, h6]; exact Subset.trans hux hxy⟩
    · obtain ⟨h5, h6⟩ := h2 u hu q hq
      obtain ⟨h5', h6'⟩ := h2 u' hu' q' hq'
      rw [jn_mem_nmR hu' hu] at huu
      rw [jn_mem_nmR (odd_mem h5') (odd_mem h5), h6, h6']; exact huu
  · rintro ⟨e, he, h1, h2⟩
    have key : ∀ ξ, IsOrd ξ → ∀ u, u ∈ Rl V → app g u = ξ → ξ ⊆ app g x → ∀ q, q ∈ Rl V →
        q ∈ Uc (fbR (nmR g) u) (abR (nmR g) u) e → ξ ⊆ app g' (odd q) := fun ξ hξ => by
      refine IsOrd.induction (P := fun ξ => ∀ u, u ∈ Rl V → app g u = ξ → ξ ⊆ app g x →
        ∀ q, q ∈ Rl V → q ∈ Uc (fbR (nmR g) u) (abR (nmR g) u) e → ξ ⊆ app g' (odd q))
        (fun ξ hξ ih u hu huξ hξx q hq hqe η hη => ?_) hξ (by prove_def)
      obtain ⟨u', hu', h3⟩ := hg.2.2 η (hg.1.trans (hξx η hη) (hg.2.1.app_mem hx))
      have h4 : app g u' ⊆ app g x := by
        rw [h3]; exact (hg.isOrd_app hx).1 _ (hξx η hη)
      obtain ⟨q', hq', h5, -⟩ := h1 u' hu' ((jn_mem_nmR hu' hx).2 h4)
      have h6 := ih η hη u' hu' h3 (h3 ▸ h4) q' hq' h5
      have h7 := h2 u' hu' u hu q' hq' q hq (by
        rw [jn_mem_nmR hu hu', h3, huξ]; exact fun h => mem_irrefl _ (h _ hη)) h5 hqe
      rw [jn_mem_nmR (odd_mem hq) (odd_mem hq')] at h7
      exact (hξ.mem hη).mem_of_subset_of_mem (hg'.isOrd_app (odd_mem hq)) h6
        ((hg'.mem_iff (odd_mem hq') (odd_mem hq)).2 h7)
    obtain ⟨q, hq, h3, h4⟩ := h1 x hx ((jn_mem_nmR hx hx).2 (Subset.refl _))
    exact Subset.trans (key _ (hg.isOrd_app hx) x hx rfl (Subset.refl _) q hq h3)
      ((jn_mem_nmR (odd_mem hq) hy).1 h4)

/-! ### The norm of the ranks -/

section Ranks

variable (hΓ : IsSdPtCl Γ) (hE : E ∈ Γ)
include hΓ hE

theorem inP_jn_mem_rd {a b d : V → V} (hd : InR Γ d) (ha : InR Γ a) (hb : InR Γ b) :
    InP Γ fun v => jn (a v) (b v) ∈ rd E (d v) := by
  refine InP.congr (P := fun v => tg (d v) = ∅ ↔ cf (odd (d v)) (jn (a v) (b v)) ∈ E) (by
    have h0 := empty_mem_omega (V := V)
    prove_inp) fun v hv => ?_
  rw [mem_rd, and_iff_right (jn_mem (ha.mem hv) (hb.mem hv))]

theorem inP_isPwo (hdc : DCon (Rl V)) {d : V → V} (hd : InR Γ d) : InP Γ fun v => IsPwo (rd E (d v)) := by
  have h1 : ∀ {a b d : V → V}, InR Γ d → InR Γ a → InR Γ b → InP Γ fun v => jn (a v) (b v) ∈ rd E (d v) :=
    fun hd ha hb => inP_jn_mem_rd hΓ hE hd ha hb
  refine (hΓ.comp (P := fun c => IsPwo (rd E c)) ?_ hd)
  refine InP.congr ?_ fun v _ => isPwo_iff hdc (rd_subset E v)
  prove_inp

theorem inP_mem_Uc {d a e' p : V → V} (hd : InR Γ d) (ha : InR Γ a) (he : InR Γ e') (hp : InR Γ p) :
    InP Γ fun v => p v ∈ Uc (fbR (rd E (d v)) (a v)) (abR (rd E (d v)) (a v)) (e' v) := by
  have h1 : ∀ {a b d : V → V}, InR Γ d → InR Γ a → InR Γ b → InP Γ fun v => jn (a v) (b v) ∈ rd E (d v) :=
    fun hd ha hb => inP_jn_mem_rd hΓ hE hd ha hb
  have h2 := hΓ.mem_Uc (A := fun w => fbR (rd E (evn w)) (odd w)) (C := fun w => abR (rd E (evn w)) (odd w))
    (InP.congr (P := fun w => jn (odd w) (odd (evn w)) ∈ rd E (evn (evn w)) ∧
        jn (odd (evn w)) (odd w) ∈ rd E (evn (evn w))) (by prove_inp) fun w hw => by
      rw [fbR, mem_sep, and_iff_right (odd_mem hw)])
    (InP.congr (P := fun w => jn (odd w) (odd (evn w)) ∉ rd E (evn (evn w))) (by prove_inp) fun w hw => by
      rw [abR, mem_sep, and_iff_right (odd_mem hw)])
    (fun _ _ _ hb => ((mem_sep).1 hb).1) (a := fun v => jn (d v) (a v)) (by prove_inp) he hp
  refine h2.congr fun v hv => ?_
  rw [evn_jn (hd.mem hv) (ha.mem hv), odd_jn (hd.mem hv) (ha.mem hv)]

theorem inP_cmpR {c d a b : V → V} (hc : InR Γ c) (hd : InR Γ d) (ha : InR Γ a) (hb : InR Γ b) :
    InP Γ fun v => ∃ e, e ∈ Rl V ∧ CmpR (rd E (c v)) (a v) (rd E (d v)) (b v) e := by
  have h1 : ∀ {a b d : V → V}, InR Γ d → InR Γ a → InR Γ b → InP Γ fun v => jn (a v) (b v) ∈ rd E (d v) :=
    fun hd ha hb => inP_jn_mem_rd hΓ hE hd ha hb
  have h2 : ∀ {d a e' p : V → V}, InR Γ d → InR Γ a → InR Γ e' → InR Γ p →
      InP Γ fun v => p v ∈ Uc (fbR (rd E (d v)) (a v)) (abR (rd E (d v)) (a v)) (e' v) :=
    fun hd ha he hp => inP_mem_Uc hΓ hE hd ha he hp
  have h3 : ∀ {t : V → V}, InR Γ t → InR Γ fun w => t (evn w) := fun ht => hΓ.inT_comp ht (by prove_inp)
  unfold CmpR
  prove_inp

end Ranks

/-- **A larger pointclass has longer prewellorders.** If `Λ` and `Γ` are pointclasses that are closed under
complements, and some set in `Γ` is not in `Λ`, then the supremum of the lengths of the prewellorders in `Λ`
is less than the one for `Γ`. -/
theorem AD.supNm_mem_supNm (h : AD V) (hdc : DCon (Rl V)) (hΛ : IsSdPtCl Λ) (hΓ : IsSdPtCl Γ) (hE : E ∈ Γ)
    (hn : E ∉ Λ) : supNm Λ ∈ supNm Γ := by
  have hX : ∀ {w}, w ∈ sep (Rl V) (fun w => IsPwo (rd E (evn w))) ↔ w ∈ Rl V ∧ IsPwo (rd E (evn w)) :=
    mem_sep
  generalize sep (Rl V) (fun w => IsPwo (rd E (evn w))) = X at hX
  have hα : ∀ {ξ}, ξ ∈ repl X (fun w => rkR (rd E (evn w)) (odd w)) ↔
      ∃ w, w ∈ X ∧ ξ = rkR (rd E (evn w)) (odd w) := mem_repl
  generalize repl X (fun w => rkR (rd E (evn w)) (odd w)) = α at hα
  -- the ranks in the prewellorder with the code `c`
  have h1 : ∀ {c x g β}, c ∈ Rl V → x ∈ Rl V → IsNm (Rl V) g β → nmR g = rd E c →
      jn c x ∈ X ∧ rkR (rd E (evn (jn c x))) (odd (jn c x)) = app g x := fun {c x g β} hc hx hg h2 => by
    rw [hX, evn_jn hc hx, odd_jn hc hx]
    exact ⟨⟨jn_mem hc hx, g, β, hg, h2⟩, rkR_eq hg h2 hx⟩
  have h2 : ∀ {c g β}, c ∈ Rl V → IsNm (Rl V) g β → nmR g = rd E c → β ⊆ α := fun hc hg h3 ξ hξ => by
    obtain ⟨x, hx, rfl⟩ := hg.2.2 ξ hξ
    obtain ⟨h4, h5⟩ := h1 hc hx hg h3
    exact hα.2 ⟨_, h4, h5.symm⟩
  have h3 : ∀ {w}, w ∈ X → ∃ g β, IsNm (Rl V) g β ∧ nmR g = rd E (evn w) ∧
      rkR (rd E (evn w)) (odd w) = app g (odd w) := fun hw => by
    obtain ⟨hw, g, β, hg, h4⟩ := hX.1 hw
    exact ⟨g, β, hg, h4, rkR_eq hg h4 (odd_mem hw)⟩
  have hαO : IsOrd α := by
    refine ⟨fun ξ hξ η hη => ?_, fun ξ hξ => ?_⟩ <;> obtain ⟨w, hw, rfl⟩ := hα.1 hξ <;>
      obtain ⟨g, β, hg, h4, h5⟩ := h3 hw <;> have hw' := (hX.1 hw).1
    · rw [h5] at hη
      exact h2 (evn_mem hw') hg h4 _ (hg.1.trans hη (hg.2.1.app_mem (odd_mem hw')))
    · rw [h5]; exact (hg.isOrd_app (odd_mem hw')).1
  -- they cover the lengths of the prewellorders in the smaller class
  have h4 : supNm Λ ⊆ α := fun ξ hξ => by
    obtain ⟨β, ⟨g, hg, h5⟩, h6⟩ := mem_supNm.1 hξ
    obtain ⟨c, hc, -, h7⟩ := (h.wLe_of_notMem hΛ (hΓ.sub E hE) hn h5).exists_rd
    exact h2 hc hg h7 ξ h6
  have hnm : IsNm X (lam X fun w => rkR (rd E (evn w)) (odd w)) α :=
    ⟨hαO, (isFn_lam _).isFunc fun w hw => by rw [app_lam hw]; exact hα.2 ⟨w, hw, rfl⟩, fun ξ hξ => by
      obtain ⟨w, hw, rfl⟩ := hα.1 hξ; exact ⟨w, hw, app_lam hw⟩⟩
  have h5 : HasNm Γ α := by
    refine .of_isNm hΓ (fun w hw => (hX.1 hw).1) hnm
      (fun h0 => notMem_empty _ (h0 ▸ h4 _ (omega_mem_supNm hΛ.toIsPtCl))) (InP.sep_mem hΓ.toIsPtCl ?_)
    have h6 : ∀ {d : V → V}, InR Γ d → InP Γ fun v => IsPwo (rd E (d v)) := fun hd =>
      inP_isPwo hΓ hE hdc hd
    have h7 := inP_cmpR hΓ hE (c := fun w => evn (evn w)) (a := fun w => odd (evn w))
      (d := fun w => evn (odd w)) (b := fun w => odd (odd w)) (by prove_inp) (by prove_inp) (by prove_inp)
      (by prove_inp)
    refine InP.congr (hΓ.and (h6 (d := fun w => evn (evn w)) (by prove_inp))
      (hΓ.and (h6 (d := fun w => evn (odd w)) (by prove_inp)) h7)) fun w hw => ?_
    have hx := evn_mem hw
    have hy := odd_mem hw
    rw [hX, hX, and_iff_right hx, and_iff_right hy]
    refine and_congr_right fun h8 => and_congr_right fun h9 => ?_
    have h8' := hX.2 ⟨hx, h8⟩
    have h9' := hX.2 ⟨hy, h9⟩
    obtain ⟨g, β, hg, h10, h11⟩ := h3 h8'
    obtain ⟨g', β', hg', h12, h13⟩ := h3 h9'
    rw [app_lam h8', app_lam h9', h11, h13, AD.app_subset_app_iff h hg hg' (odd_mem hx) (odd_mem hy), h10,
      h12]
  exact ((isOrd_supNm Λ).subset_iff hαO).1 h4 |>.elim
    (fun h6 => (isOrd_supNm Γ).trans h6 (h5.mem_supNm hΓ.toIsPtCl)) fun h6 =>
      h6 ▸ h5.mem_supNm hΓ.toIsPtCl

end DerivedModel
