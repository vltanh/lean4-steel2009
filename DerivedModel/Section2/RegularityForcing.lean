module

public import DerivedModel.Section2.MeasureLemmas

/-!
# Trees that decide membership outside a small set

Let `ℙ` be a poset of nonempty sets of reals with the inclusion order, such that the generic filter
determines a real (`IsRealForcing`), and let `T` and `U` be trees whose projections are complementary in
the extensions `V[G]`. The generic real belongs to `p[T]` or to `p[U]`, so that densely many conditions
decide which of the trees has a branch over it, and also the initial segments of such a branch.

Let `I` be a `σ`-ideal of sets of reals such that every dense set of conditions has a countable subset
that covers all reals outside a set in `I` (`IsSmallIdeal`). Then almost every real, in the sense of `I`,
is in a condition that decides the tree and in conditions that decide the initial segments of a
branch. The decided values are a branch over the real. So the trees decide membership in `p[T]` as the
forcing relation does: outside a set of `I`, the set `p[T]` is a countable union of conditions
(`exists_countable_decision`).

This is the argument by which Solovay and Feng, Magidor and Woodin prove that universally Baire sets
are regular. It applies to the basic open sets and the meager sets, and to the closed sets of positive
measure and the null sets. The countable families of conditions take the place of a countable
elementary submodel: a real is generic enough if it avoids the corresponding countably many sets in
`I`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V]

/-- The conditions of `ℙ` are nonempty sets of reals with the inclusion order, and each condition
contains, for every `n`, a condition whose elements have the same first `n` digits. -/
structure IsRealForcing (ℙ : ForcingNotion V) : Prop where
  sub : ∀ U, U ∈ ℙ.P → U ⊆ Rl V
  ne : ∀ U, U ∈ ℙ.P → ∃ x, x ∈ U
  le_iff : ∀ W U, Le ℙ.P ℙ.R W U ↔ W ∈ ℙ.P ∧ U ∈ ℙ.P ∧ W ⊆ U
  const : ∀ U n, U ∈ ℙ.P → n ∈ (omega : V) →
    ∃ W, W ∈ ℙ.P ∧ W ⊆ U ∧ ∃ s, ∀ z, z ∈ W → rst z n = s

/-- The class `I` is a `σ`-ideal of sets of reals. Two conditions with an intersection outside `I` have
a common extension, and every set `D` of conditions that is dense below `U` has a countable subset that
covers `U` up to a set in `I`. Here `U` is a condition or the set of all reals. -/
structure IsSmallIdeal (ℙ : ForcingNotion V) (I : V → Prop) : Prop where
  dp : DP fun c : Fin 1 → V => I (c 0)
  mono : ∀ A B, A ⊆ B → I B → I A
  union : ∀ J : V, J ≼ᶜ omega → (∀ A, A ∈ J → I A) → I (sUnion J)
  compat : ∀ U W, U ∈ ℙ.P → W ∈ ℙ.P → ¬ I (U ∩ W) → ∃ Z, Z ∈ ℙ.P ∧ Z ⊆ U ∩ W
  exhaust : ∀ D U : V, D ⊆ ℙ.P → (U ∈ ℙ.P ∨ U = Rl V) →
    (∀ W, W ∈ ℙ.P → W ⊆ U → ∃ Z, Z ∈ D ∧ Z ⊆ W) →
      ∃ M, M ⊆ D ∧ M ≼ᶜ omega ∧ I (U \ sUnion M)

/-- The conditions on which the digit `k` has the constant value `m`, as a set of pairs. -/
noncomputable def rfN (P : V) : V := sep (prod (prod omega omega) P) fun z =>
  ∀ x, x ∈ psnd z → app x (pfst (pfst z)) = psnd (pfst z)

theorem mem_rfN {P k m U : V} : opair (opair k m) U ∈ rfN P ↔
    ((k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ U ∈ P) ∧ ∀ x, x ∈ U → app x k = m := by
  rw [rfN, mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

end Defs

/-! ### Inclusion -/

section Inclusion

variable [IsZF V]

/-- The poset of the sets in `P`, ordered by inclusion. -/
noncomputable def subF (P : V) (hP : ∃ p, p ∈ P) : ForcingNotion V where
  P := P
  R := sep (prod P P) fun z => pfst z ⊆ psnd z
  isPoset := by
    have h : ∀ {W U}, Le P (sep (prod P P) fun z => pfst z ⊆ psnd z) W U ↔
        W ∈ P ∧ U ∈ P ∧ W ⊆ U := fun {W U} => by
      unfold Le
      rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]; tauto
    exact ⟨hP, fun p hp => h.2 ⟨hp, hp, Subset.refl p⟩, fun p q r h1 h2 =>
      h.2 ⟨(h.1 h1).1, (h.1 h2).2.1, fun z hz => (h.1 h2).2.2 z ((h.1 h1).2.2 z hz)⟩⟩

theorem subF_le {P : V} {hP : ∃ p, p ∈ P} (W U : V) :
    Le (subF P hP).P (subF P hP).R W U ↔ W ∈ P ∧ U ∈ P ∧ W ⊆ U := by
  unfold Le subF
  rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]; tauto

end Inclusion

/-! ### The generic real -/

section GenericReal

variable [IsZF V] {ℙ : ForcingNotion V} (hℙ : IsRealForcing ℙ) (G : Generic ℙ)

/-- The generic real. -/
noncomputable def rfR (G : Generic ℙ) : G.Ext := G.sel (rfN ℙ.P)

theorem opair_mem_rfR {k m : V} : opair (G.chkEmb k) (G.chkEmb m) ∈ rfR G ↔
    ∃ U, U ∈ G ∧ opair (opair k m) U ∈ rfN ℙ.P := by
  rw [rfR, ← G.chkEmb.map_opair, G.mem_sel]
  constructor
  · rintro ⟨x, p, h1, h2, h3⟩
    obtain rfl := G.chkEmb.eq_iff.1 (h3 : G.chkEmb _ = G.chkEmb x)
    exact ⟨p, h2, h1⟩
  · rintro ⟨U, h1, h2⟩
    exact ⟨_, U, h2, h1, rfl⟩

include hℙ

theorem IsRealForcing.isFunc_rfR : IsFunc (rfR G) omega omega := by
  let i := G.chkEmb
  refine ⟨fun z hz => ?_, fun k hk => ?_⟩
  · obtain ⟨x, U, h1, -, rfl⟩ := G.mem_sel.1 hz
    obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h1).1).1
    change i (opair k m) ∈ _
    rw [i.map_opair]
    exact opair_mem_prod.2 ⟨i.mem_omega_iff.2 hk, i.mem_omega_iff.2 hm⟩
  · obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
    rw [i.mem_omega_iff] at hk
    obtain ⟨U, hU, m, h1⟩ :=
        G.meets' (D := fun U => ∃ m, opair (opair k m) U ∈ rfN ℙ.P) (by unfold rfN; prove_def)
          fun Q hQ => by
      obtain ⟨W, hW, hWQ, s, hs⟩ := hℙ.const Q _ hQ (succ_mem_omega hk)
      obtain ⟨x, hx⟩ := hℙ.ne W hW
      have h2 : ∀ z, z ∈ W → app z k = app s k := fun z hz => by
        rw [← hs z hz, (mem_Rl.1 (hℙ.sub W hW z hz)).app_rst (mem_omega_subset (succ_mem_omega hk))
          (mem_succ.2 (.inr rfl))]
      exact ⟨W, (hℙ.le_iff _ _).2 ⟨hW, hQ, hWQ⟩, app s k, mem_rfN.2 ⟨⟨⟨hk, by
        rw [← h2 x hx]; exact (mem_Rl.1 (hℙ.sub W hW x hx)).app_mem hk⟩, hW⟩, h2⟩⟩
    refine ⟨i m, (opair_mem_rfR G).2 ⟨U, hU, h1⟩, fun b hb => ?_⟩
    obtain ⟨z, U', h2, hU', h3⟩ := G.mem_sel.1 hb
    obtain ⟨k', m', -, -, rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h2).1).1
    change _ = i (opair k' m') at h3
    rw [i.map_opair, opair_inj, i.eq_iff] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨W, hW, h4, h5⟩ := G.dir hU hU'
    obtain ⟨x, hx⟩ := hℙ.ne W (G.mem_P hW)
    rw [← (mem_rfN.1 h1).2 x (((hℙ.le_iff _ _).1 h4).2.2 x hx),
      (mem_rfN.1 h2).2 x (((hℙ.le_iff _ _).1 h5).2.2 x hx)]

/-- If the elements of a condition in the generic filter have the same first `n` digits, then these are
the first `n` digits of the generic real. -/
theorem IsRealForcing.rst_rfR {U n s : V} (hU : U ∈ G) (hn : n ∈ (omega : V))
    (h : ∀ x, x ∈ U → rst x n = s) : rst (rfR G) (G.chkEmb n) = G.chkEmb s := by
  let i := G.chkEmb
  have hr := hℙ.isFunc_rfR G
  have hn' := mem_omega_subset (i.mem_omega_iff.2 hn)
  obtain ⟨x₀, hx₀⟩ := hℙ.ne U (G.mem_P hU)
  have hs : IsFunc s n omega := h x₀ hx₀ ▸
    (mem_Rl.1 (hℙ.sub U (G.mem_P hU) x₀ hx₀)).rst (mem_omega_subset hn)
  have hs' : IsFunc (i s) (i n) omega := by rw [← i.map_omega]; exact i.isFunc_iff.2 hs
  refine (hr.rst hn').ext hs' fun k hk => ?_
  obtain ⟨k, hk', rfl⟩ := i.mem_map.1 hk
  have hkω := mem_omega_subset hn k hk'
  rw [hr.app_rst hn' hk]
  have h1 := hr.opair_app_mem (i.mem_omega_iff.2 hkω)
  obtain ⟨m, -, hm⟩ := i.exists_omega (hr.app_mem (i.mem_omega_iff.2 hkω))
  rw [hm, opair_mem_rfR] at h1
  obtain ⟨W, hW, h2⟩ := h1
  obtain ⟨W', hW', h3, h4⟩ := G.dir hU hW
  obtain ⟨x, hx⟩ := hℙ.ne W' (G.mem_P hW')
  have hxU := ((hℙ.le_iff _ _).1 h3).2.2 x hx
  rw [hm, ← i.map_app, ← h x hxU, (mem_Rl.1 (hℙ.sub U (G.mem_P hU) x hxU)).app_rst
    (mem_omega_subset hn) hk', (mem_rfN.1 h2).2 x (((hℙ.le_iff _ _).1 h4).2.2 x hx)]

omit hℙ in
/-- A definable form of "the condition forces that `σ` is a branch of `T` over the generic real". -/
theorem exists_forces_rfR (ℙ : ForcingNotion V) (T Y : V) : ∃ F : V → V → Prop,
    (DP fun c : Fin 2 → V => F (c 0) (c 1)) ∧
    (∀ U σ, F U σ → ∀ H : Generic ℙ, U ∈ H →
      IsBranch (H.chkEmb T) (H.chkEmb Y) (rfR H) (H.val σ)) ∧
    (∀ (H : Generic ℙ) (σ : V), IsBranch (H.chkEmb T) (H.chkEmb Y) (rfR H) (H.val σ) →
      ∃ U, U ∈ H ∧ F U σ) ∧ ∀ U W σ, F U σ → Le ℙ.P ℙ.R W U → F W σ := by
  obtain ⟨χ, hχ⟩ : UP.{u} fun _ (c : Fin 4 → _) => IsBranch (c 0) (c 1) (c 2) (c 3) := by prove_up
  let v : V → Fin 4 → V := fun σ => ![chk T, chk Y, selN (rfN ℙ.P), σ]
  have hv : ∀ (H : Generic ℙ) (σ : V),
      IsBranch (H.chkEmb T) (H.chkEmb Y) (rfR H) (H.val σ) ↔
        ∃ U, U ∈ H ∧ Forces ℙ.P ℙ.R χ U (v σ) := fun H σ => by
    have h1 := H.realize_iff χ (v σ)
    rw [show (fun j => H.val (v σ j)) = ![H.chkEmb T, H.chkEmb Y, rfR H, H.val σ] from by
      funext j; fin_cases j <;> rfl] at h1
    exact (hχ ⟨H.Ext⟩ ![H.chkEmb T, H.chkEmb Y, rfR H, H.val σ]).trans h1
  refine ⟨fun U σ => Forces ℙ.P ℙ.R χ U (v σ),
    ?_, fun U σ h H hH => (hv H σ).2 ⟨U, hH, h⟩, fun H σ h => (hv H σ).1 h,
    fun U W σ h hW => h.mono ℙ.isPoset hW⟩
  refine (DP.forces χ (v := ![fun _ => chk T, fun _ => chk Y, fun _ => selN (rfN ℙ.P), fun c => c 1])
    (.const _) (.const _) (.var 0) ?_).congr fun c =>
      iff_of_eq (congrArg (Forces ℙ.P ℙ.R χ (c 0)) ?_)
  · intro i; fin_cases i
    · exact .const _
    · exact .const _
    · exact .const _
    · exact .var 1
  · ext i; fin_cases i <;> rfl

end GenericReal

/-! ### Decided branches -/

section Decided

variable [IsZFC V] [Countable V] {ℙ : ForcingNotion V} (hℙ : IsRealForcing ℙ)
include hℙ

/-- Let `U` force that `σ` is a branch of `T` over the generic real. If conditions `W ⊆ U` that decide
the restrictions `σ ↾ n` agree with `x` below `n`, and any two of them are compatible, then the decided
values form a branch over `x`. -/
theorem IsRealForcing.mem_proj_of_decided {T Y σ x U : V}
    (hB : ∀ H : Generic ℙ, U ∈ H → IsBranch (H.chkEmb T) (H.chkEmb Y) (rfR H) (H.val σ))
    (hx : x ∈ Rl V) {D : V → V → V → Prop} (hDd : DP fun c : Fin 3 → V => D (c 0) (c 1) (c 2))
    (hD : ∀ W n t, D W n t →
      ∀ H : Generic ℙ, W ∈ H → rst (H.val σ) (H.chkEmb n) = H.chkEmb t) {C : V}
    (hC : ∀ W W', W ∈ C → W' ∈ C → ∃ Z, Z ∈ ℙ.P ∧ Z ⊆ W ∩ W')
    (h : ∀ n, n ∈ (omega : V) → ∃ W, W ∈ C ∧ W ⊆ U ∧ W ∈ ℙ.P ∧ (∀ z, z ∈ W → rst z n = rst x n) ∧
      ∃ t, D W n t) (hU : U ∈ ℙ.P) : x ∈ proj T Y := by
  have hDd' : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => D (f c) (g c) (h c) :=
    fun hf hg hh => hDd.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨t, -, ht⟩ := exists_fn (R := fun n t => ∃ W, W ∈ C ∧ W ⊆ U ∧ W ∈ ℙ.P ∧
    (∀ z, z ∈ W → rst z n = rst x n) ∧ D W n t) omega fun n hn => by
      obtain ⟨W, h1, h2, h3, h4, t, h5⟩ := h n hn; exact ⟨t, W, h1, h2, h3, h4, h5⟩
  have hfx := mem_Rl.1 hx
  -- two stages are decided in a common generic extension
  have key : ∀ m n, m ∈ (omega : V) → n ∈ (omega : V) → ∃ H : Generic ℙ, U ∈ H ∧
      rst (H.val σ) (H.chkEmb m) = H.chkEmb (app t m) ∧
        rst (H.val σ) (H.chkEmb n) = H.chkEmb (app t n) ∧
          rst (rfR H) (H.chkEmb n) = H.chkEmb (rst x n) := fun m n hm hn => by
    obtain ⟨W, hWC, hWU, hW, -, h1⟩ := ht m hm
    obtain ⟨W', hWC', -, hW', h2, h3⟩ := ht n hn
    obtain ⟨Z, hZ, hZW⟩ := hC W W' hWC hWC'
    obtain ⟨H, hH⟩ := exists_generic ℙ hZ
    have hHW := H.up hH ((hℙ.le_iff _ _).2 ⟨hZ, hW, fun z hz => (mem_inter.1 (hZW z hz)).1⟩)
    have hHW' := H.up hH ((hℙ.le_iff _ _).2 ⟨hZ, hW', fun z hz => (mem_inter.1 (hZW z hz)).2⟩)
    exact ⟨H, H.up hHW ((hℙ.le_iff _ _).2 ⟨hW, hU, hWU⟩), hD _ _ _ h1 H hHW,
      hD _ _ _ h3 H hHW', hℙ.rst_rfR H hHW' hn h2⟩
  have hsub : ∀ {n}, n ∈ (omega : V) → ∀ H : Generic ℙ, H.chkEmb n ⊆ omega := fun hn H =>
    mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn)
  have hval : ∀ n, n ∈ (omega : V) → IsFunc (app t n) n Y := fun n hn => by
    obtain ⟨H, hUH, -, h1, -⟩ := key n n hn hn
    have h2 := (hB H hUH).1.rst (hsub hn H)
    rw [h1] at h2
    exact H.chkEmb.isFunc_iff.1 h2
  have happ : ∀ n k, n ∈ (omega : V) → k ∈ n → app (app t n) k = app (app t (succ k)) k :=
      fun n k hn hk => by
    have hk' := succ_mem_omega (mem_omega_subset hn k hk)
    obtain ⟨H, hUH, h1, h2, -⟩ := key n (succ k) hn hk'
    refine H.chkEmb.eq_iff.1 ?_
    rw [H.chkEmb.map_app (app t n), H.chkEmb.map_app (app t (succ k)), ← h1, ← h2,
      (hB H hUH).1.app_rst (hsub hn H) (H.chkEmb.mem_iff.2 hk),
      (hB H hUH).1.app_rst (hsub hk' H) (H.chkEmb.mem_iff.2 (by simp))]
  let y : V := lam omega fun k => app (app t (succ k)) k
  have hy : ∀ k, k ∈ (omega : V) → app y k = app (app t (succ k)) k := fun k hk => app_lam hk
  have hyf : IsFunc y omega Y := (isFn_lam _).isFunc fun k hk => by
    rw [show app (lam omega fun k => app (app t (succ k)) k) k = _ from hy k hk]
    exact (hval _ (succ_mem_omega hk)).app_mem (by simp)
  refine mem_proj.2 ⟨hfx, y, hyf, fun n hn => ?_⟩
  have h1 : rst y n = app t n := (hyf.rst (mem_omega_subset hn)).ext (hval n hn) fun k hk => by
    rw [hyf.app_rst (mem_omega_subset hn) hk, hy k (mem_omega_subset hn k hk), happ n k hn hk]
  obtain ⟨H, hUH, -, h2, h3⟩ := key n n hn hn
  have h4 := (hB H hUH).2 _ (H.chkEmb.mem_omega_iff.2 hn)
  rw [h2, h3, ← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h4
  rwa [h1]

/-- **Trees decide membership outside a small set.** Let the projections of the trees `T₀` and `T₁` be
complementary in the extensions by the poset `ℙ` of sets of reals. For a `σ`-ideal `I` as in
`IsSmallIdeal` there are countably many conditions whose union agrees with `p[T₀]` outside a set in
`I`. -/
theorem IsRealForcing.exists_countable_decision {I : V → Prop} (hI : IsSmallIdeal ℙ I)
    {T₀ Y₀ T₁ Y₁ : V} (h₀ : IsTreeOn T₀ Y₀) (h₁ : IsTreeOn T₁ Y₁)
    (h : ∀ G : Generic ℙ, proj (G.chkEmb T₀) (G.chkEmb Y₀) =
      Rl G.Ext \ proj (G.chkEmb T₁) (G.chkEmb Y₁)) :
    ∃ M N, M ⊆ ℙ.P ∧ M ≼ᶜ omega ∧ I N ∧
      ∀ x, x ∈ Rl V → x ∉ N → (x ∈ proj T₀ Y₀ ↔ x ∈ sUnion M) := by
  obtain ⟨F₀, hF₀, hF₀a, hF₀b, hF₀c⟩ := exists_forces_rfR ℙ T₀ Y₀
  obtain ⟨F₁, hF₁, hF₁a, hF₁b, hF₁c⟩ := exists_forces_rfR ℙ T₁ Y₁
  obtain ⟨D, hD, hDa, hDb, hDc⟩ := OpenForcing.exists_forcesRst ℙ
  have hF₀' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₀ (f c) (g c) :=
    fun hf hg => DP.comp₂ hF₀ hf hg
  have hF₁' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₁ (f c) (g c) :=
    fun hf hg => DP.comp₂ hF₁ hf hg
  have hD' : ∀ {n : ℕ} {f g h k : (Fin n → V) → V},
      DT f → DT g → DT h → DT k → DP fun c => D (f c) (g c) (h c) (k c) :=
    fun hf hg hh hk => hD.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  have hI' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => I (f c) :=
    fun hf => hI.dp.subst (t := ![_]) fun i => by fin_cases i; exact hf
  have hIU : ∀ (J : V) (F : V → V) (_ : DT fun c : Fin 1 → V => F (c 0)), J ≼ᶜ omega →
      (∀ j, j ∈ J → I (F j)) → I (bigU J F) := fun J F hF hJ h1 =>
    hI.union (repl J F) ((repl_leC J hF).trans hJ) fun A hA => by
      obtain ⟨j, hj, rfl⟩ := (mem_repl hF).1 hA; exact h1 j hj
  -- the projections are disjoint in `V`
  have hdis : ∀ x, x ∈ proj T₀ Y₀ → x ∉ proj T₁ Y₁ := fun x hx hx' => by
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    obtain ⟨G, -⟩ := exists_generic ℙ hp
    have h1 : G.chkEmb x ∈ proj (G.chkEmb T₀) (G.chkEmb Y₀) := (G.chkEmb.mem_proj_iff h₀).2 hx
    rw [h G] at h1
    exact (mem_sdiff.1 h1).2 ((G.chkEmb.mem_proj_iff h₁).2 hx')
  -- the conditions that decide the tree
  let S : V := sep ℙ.P fun U => ∃ σ, F₀ U σ ∨ F₁ U σ
  have hS : ∀ U, U ∈ S ↔ U ∈ ℙ.P ∧ ∃ σ, F₀ U σ ∨ F₁ U σ := fun U => mem_sep
  obtain ⟨M, hMS, hMω, hMI⟩ := hI.exhaust S (Rl V) (fun U hU => ((hS U).1 hU).1) (.inr rfl)
    fun W hW _ => by
      obtain ⟨H, hH⟩ := exists_generic ℙ hW
      obtain ⟨σ, U, hU, h2⟩ : ∃ σ U, U ∈ H ∧ (F₀ U σ ∨ F₁ U σ) := by
        by_cases h1 : rfR H ∈ proj (H.chkEmb T₁) (H.chkEmb Y₁)
        · obtain ⟨-, y, hy⟩ := mem_proj.1 h1
          obtain ⟨σ, rfl⟩ := H.val_surjective y
          obtain ⟨U, hU, h2⟩ := hF₁b H σ hy
          exact ⟨σ, U, hU, .inr h2⟩
        · have h2 : rfR H ∈ proj (H.chkEmb T₀) (H.chkEmb Y₀) :=
            h H ▸ mem_sdiff.2 ⟨mem_Rl.2 (hℙ.isFunc_rfR H), h1⟩
          obtain ⟨-, y, hy⟩ := mem_proj.1 h2
          obtain ⟨σ, rfl⟩ := H.val_surjective y
          obtain ⟨U, hU, h2⟩ := hF₀b H σ hy
          exact ⟨σ, U, hU, .inl h2⟩
      obtain ⟨Z, -, h3, h4⟩ := H.dir hH hU
      exact ⟨Z, (hS _).2 ⟨h3.1, σ, h2.imp (hF₀c _ _ _ · h4) (hF₁c _ _ _ · h4)⟩,
        ((hℙ.le_iff _ _).1 h3).2.2⟩
  have hMP : ∀ U, U ∈ M → U ∈ ℙ.P := fun U hU => ((hS U).1 (hMS U hU)).1
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun U σ => F₀ U σ ∨ F₁ U σ) M fun U hU =>
    ((hS U).1 (hMS U hU)).2
  -- the conditions below `U` that decide the restriction to `n`
  let E : V → V := fun p => sep ℙ.P fun W => W ⊆ pfst p ∧ (∃ s, ∀ z, z ∈ W → rst z (psnd p) = s) ∧
    ∃ t, D W (app g (pfst p)) (psnd p) t
  have hE : ∀ U n W, W ∈ E (opair U n) ↔ W ∈ ℙ.P ∧ W ⊆ U ∧ (∃ s, ∀ z, z ∈ W → rst z n = s) ∧
      ∃ t, D W (app g U) n t := fun U n W => by
    simp only [E]; rw [mem_sep]; simp only [pfst_opair, psnd_opair]
  have hEd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => E (f c) := fun h1 => by
    simp only [E]; prove_def
  have hEx : ∀ p, p ∈ prod M omega → ∃ K, K ⊆ E p ∧ K ≼ᶜ omega ∧ I (pfst p \ sUnion K) :=
      fun p hp => by
    obtain ⟨U, n, hU, hn, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair]
    refine hI.exhaust _ U (fun W hW => ((hE _ _ _).1 hW).1) (.inl (hMP U hU)) fun W hW hWU => ?_
    obtain ⟨W₁, hW₁, hWW, s, hs⟩ := hℙ.const W n hW hn
    obtain ⟨H, hH⟩ := exists_generic ℙ hW₁
    have hUH : U ∈ H := H.up hH ((hℙ.le_iff _ _).2 ⟨hW₁, hMP U hU, fun z hz => hWU z (hWW z hz)⟩)
    have hn' := H.chkEmb.mem_omega_iff.2 hn
    obtain ⟨Y, h1⟩ : ∃ Y, IsFunc (H.val (app g U)) omega (H.chkEmb Y) :=
      (hg U hU).elim (fun h => ⟨_, (hF₀a _ _ h H hUH).1⟩) fun h => ⟨_, (hF₁a _ _ h H hUH).1⟩
    obtain ⟨t, -, ht⟩ := H.chkEmb.exists_fin_func hn (h1.rst (mem_omega_subset hn'))
    obtain ⟨W₂, hW₂, h2⟩ := hDb H _ _ _ ht
    obtain ⟨Z, -, h3, h4⟩ := H.dir hH hW₂
    have h5 : Z ⊆ W₁ := ((hℙ.le_iff _ _).1 h3).2.2
    exact ⟨Z, (hE _ _ _).2 ⟨h3.1, fun z hz => hWU z (hWW z (h5 z hz)),
      ⟨s, fun z hz => hs z (h5 z hz)⟩, t, hDc _ _ _ _ _ h2 h4⟩, fun z hz => hWW z (h5 z hz)⟩
  obtain ⟨K, -, hK⟩ := exists_fn (R := fun p K => K ⊆ E p ∧ K ≼ᶜ omega ∧ I (pfst p \ sUnion K))
    (prod M omega) hEx
  have hMω' : prod M omega ≼ᶜ omega := (prod_leC hMω (LeC.refl _)).trans omega_prod_leC
  -- all these conditions, and the pairs with a small intersection
  let C : V := bigU (prod M omega) (app K)
  have hC : ∀ W, W ∈ C ↔ ∃ p, p ∈ prod M omega ∧ W ∈ app K p := fun W => mem_bigU
  have hCω : C ≼ᶜ omega := (bigU_leC (l := omega) (by prove_def) fun p hp => (hK p hp).2.1).trans
    ((prod_leC hMω' (LeC.refl _)).trans omega_prod_leC)
  let J : V := sep (prod C C) fun q => I (pfst q ∩ psnd q)
  have hJ : ∀ W W', opair W W' ∈ J ↔ (W ∈ C ∧ W' ∈ C) ∧ I (W ∩ W') := fun W W' => by
    rw [show opair W W' ∈ J ↔ _ from mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have hJω : J ≼ᶜ omega := (leC_of_subset fun q hq => ((mem_sep).1 hq).1).trans
    ((prod_leC hCω hCω).trans omega_prod_leC)
  let N₁ : V := bigU (prod M omega) fun p => pfst p \ sUnion (app K p)
  let N₂ : V := bigU J fun q => pfst q ∩ psnd q
  have hN₁ : I N₁ := hIU _ _ (by prove_def) hMω' fun p hp => (hK p hp).2.2
  have hN₂ : I N₂ := hIU _ _ (by prove_def) hJω fun q hq => ((mem_sep).1 hq).2
  have hun : ∀ A B, I A → I B → I (A ∪ B) := fun A B hA hB => by
    have h1 : sUnion (upair A B) = A ∪ B := SetModel.ext fun z => by
      rw [mem_sUnion, mem_union]
      constructor
      · rintro ⟨w, hw, hz⟩
        rcases mem_upair.1 hw with rfl | rfl
        · exact .inl hz
        · exact .inr hz
      · rintro (hz | hz)
        · exact ⟨A, mem_upair.2 (.inl rfl), hz⟩
        · exact ⟨B, mem_upair.2 (.inr rfl), hz⟩
    rw [← h1]
    exact hI.union _ (upair_leC_omega A B) fun w hw => by
      rcases mem_upair.1 hw with rfl | rfl <;> assumption
  refine ⟨sep M fun U => F₀ U (app g U), (Rl V \ sUnion M) ∪ (N₁ ∪ N₂),
    fun U hU => hMP U ((mem_sep).1 hU).1, (leC_of_subset fun U hU => ((mem_sep).1 hU).1).trans hMω,
      hun _ _ hMI (hun _ _ hN₁ hN₂), fun x hx hxN => ?_⟩
  rw [mem_union, mem_union, not_or, not_or, mem_sdiff, not_and, not_not] at hxN
  obtain ⟨hxM, hxN₁, hxN₂⟩ := hxN
  -- the decided values form a branch
  have h3 : ∀ U {T Y : V}, U ∈ M → x ∈ U → (∀ H : Generic ℙ, U ∈ H →
      IsBranch (H.chkEmb T) (H.chkEmb Y) (rfR H) (H.val (app g U))) → x ∈ proj T Y :=
      fun U T Y hU hxU hB => by
    refine hℙ.mem_proj_of_decided hB hx (D := fun W n t => D W (app g U) n t) (by prove_def)
      (fun W n t h1 H hH => hDa _ _ _ _ h1 H hH) (C := sep C fun W => x ∈ W) (fun W W' hW hW' => ?_)
        (fun n hn => ?_) (hMP U hU)
    · obtain ⟨hW, hxW⟩ := (mem_sep).1 hW
      obtain ⟨hW', hxW'⟩ := (mem_sep).1 hW'
      have hCP : ∀ W, W ∈ C → W ∈ ℙ.P := fun W hW => by
        obtain ⟨p, hp, h1⟩ := (hC W).1 hW
        obtain ⟨U', n, -, -, rfl⟩ := mem_prod.1 hp
        exact ((hE _ _ _).1 ((hK _ hp).1 W h1)).1
      refine hI.compat W W' (hCP W hW) (hCP W' hW') fun h1 => hxN₂ ((mem_bigU).2
        ⟨opair W W', (hJ W W').2 ⟨⟨hW, hW'⟩, h1⟩, ?_⟩)
      rw [pfst_opair, psnd_opair]; exact mem_inter.2 ⟨hxW, hxW'⟩
    · have hp : opair U n ∈ prod M omega := opair_mem_prod.2 ⟨hU, hn⟩
      obtain ⟨W, hW, hxW⟩ : ∃ W, W ∈ app K (opair U n) ∧ x ∈ W := by
        by_contra h1
        refine hxN₁ ((mem_bigU).2 ⟨_, hp, ?_⟩)
        rw [pfst_opair]
        exact mem_sdiff.2 ⟨hxU, fun h2 => h1 (mem_sUnion.1 h2)⟩
      obtain ⟨h1, h2, ⟨s, hs⟩, h4⟩ := (hE _ _ _).1 ((hK _ hp).1 W hW)
      exact ⟨W, (mem_sep).2 ⟨(hC W).2 ⟨_, hp, hW⟩, hxW⟩, h2, h1,
        fun z hz => (hs z hz).trans (hs x hxW).symm, h4⟩
  constructor
  · intro hxT
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 (hxM hx)
    refine mem_sUnion.2 ⟨U, (mem_sep).2 ⟨hU, (hg U hU).resolve_right fun h4 => ?_⟩, hxU⟩
    exact hdis x hxT (h3 U hU hxU (hF₁a _ _ h4))
  · intro hxM'
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 hxM'
    obtain ⟨hU, h4⟩ := (mem_sep).1 hU
    exact h3 U hU hxU (hF₀a _ _ h4)

end Decided

end DerivedModel
