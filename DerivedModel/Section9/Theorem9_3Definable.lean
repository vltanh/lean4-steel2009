module

public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section6.Absorption
public import DerivedModel.Section8.Lemma8_3Wadge
public import DerivedModel.Section9.Lemma9_4

/-!
# Suslin and co-Suslin sets that generate the universe

The abstract form of Corollary 9.5 of J. R. Steel, *The derived model theorem*. Let `W` be a model
of `AD` and dependent choice for the reals, let `Γ` be the set of the Suslin and co-Suslin sets of
reals of `W`, and suppose that `W = L(ℝ, Γ)`.

* `inL_induction`: a definable class that is closed under uniformly definable functions contains
  `L(X)` if it contains the ordinals and the transitive closure of `{X}`.
* `exists_wr_initial`: `Γ` is the set `P_η(ℝ)` of the sets of reals of Wadge rank below `η`, for an
  ordinal `η`. So `Γ` is ordinal definable (`isOD_of_wr_initial`).
* `exists_scs_isODR`: every set is ordinal definable from a set in `Γ` and a real.
* `exists_pre_of_not_scs`, `inL_of_not_scs`: if a set `B` of reals is not in `Γ`, then every set in
  `Γ` is a continuous preimage of `B`, and `W = L(B, ℝ)`.
* `scs_iff_sigma21`: every set of reals is in `Γ` if and only if for every `A ∈ Γ` all `Σ²₁(A)` sets
  are in `Γ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Induction

variable {V : Type u} [L.Structure V] [IsZF V] {X : V}

/-- A definable class that contains the ordinals and the transitive closure of `{X}`, and is closed
under uniformly definable functions, contains `L(X)`. -/
theorem inL_induction {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0))
    (hcl : ∀ {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A}, UT f → ∀ c : Fin k → V, (∀ i, P (c i)) →
      P (f ⟨V⟩ c)) (hord : ∀ α, IsOrd α → P α) (hX : ∀ z, z ∈ tc (upair X X) → P z) {z : V} (h : InL X z) :
    P z := by
  have hX' : P X := hX X (subset_tc _ _ (by simp))
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  have hω : ∀ c, c ∈ Vs (omega : V) → P c := fun c hc => by
    obtain ⟨n, hn, rfl⟩ := exists_hfe hc
    exact hcl (f := fun _ c => hfe (c 0)) (by prove_up) ![n] fun i => by
      fin_cases i; exact hord _ (isOrd_of_mem_omega hn)
  have hseq : ∀ {M s : V}, (∀ x, x ∈ M → P x) → s ∈ FinSeq M → P s := fun {M s} hM hs =>
    FinSeq_induction (Q := P) (hord _ isOrd_empty) (fun s x hx ih =>
      hcl (f := fun _ c => snoc (c 0) (c 1)) (by prove_up) ![s, x] fun i => by
        fin_cases i; exacts [ih, hM x hx]) hs
  obtain ⟨α, hα, hz⟩ := h
  refine IsOrd.induction (P := fun α => ∀ z, z ∈ Lv X α → P z) (fun α hα ih z hz => ?_) hα (by prove_def) z hz
  rcases mem_Lv.1 hz with hz | ⟨β, hβ, hz⟩
  · exact hX z hz
  · obtain ⟨hzM, c, hc, s, hs, h1⟩ := mem_PDef.1 hz
    have h2 : z = sep (Lv X β) fun x => snoc s x ∈ Sat (Lv X β) c := SetModel.ext fun x => by
      rw [mem_sep]
      exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩
    rw [h2]
    refine hcl (f := fun _ d => sep (Lv (d 0) (d 1)) fun x => snoc (d 2) x ∈ Sat (Lv (d 0) (d 1)) (d 3))
      (by prove_up) ![X, β, s, c] fun i => ?_
    fin_cases i
    exacts [hX', hord _ (hα.mem hβ), hseq (ih β hβ) hs, hω _ hc]

end Induction

section Generated

variable {W : Type u} [L.Structure W] [IsZF W] {Γ A B q z : W}

/-- Ordinal definability from a set and a real is transitive. -/
theorem IsODR.trans' (hA : IsODR B A) (h : IsODR A z) : IsODR B z := by
  obtain ⟨r, hr, h1⟩ := h
  obtain ⟨s, hs, h2⟩ := IsODR.exists_real (c := ![A, r]) (A := B) fun i => by
    fin_cases i; exacts [hA, .real hr]
  exact ⟨s, hs, ((h2 0).opair (h2 1)).trans h1⟩

/-- A set of reals is ordinal definable from a real and any set of reals above it in the Wadge
order. -/
theorem isODR_of_wLe (h : WLe A B) : IsODR B A := by
  obtain ⟨c, hc, -, rfl⟩ := h.exists_rd
  exact .op₂ (F := fun _ x y => rd x y) (by prove_up) (.of_isOD (.self B)) (.real hc)

/-- Suslin and co-Suslin sets are closed under Wadge reducibility. -/
theorem _root_.SetModel.SCS.of_wLe' (hB : SCS B) (h : WLe A B) : SCS A := by
  obtain ⟨f, hf, rfl | rfl⟩ := h
  exacts [hB.pre hf, hB.compl.pre hf]

/-- The empty set is Suslin. -/
theorem isSuslin_empty : IsSuslin (∅ : W) := by
  refine ⟨∅, ∅, isOrd_empty, ⟨fun z hz => (notMem_empty z hz).elim, fun s t n h => (notMem_empty _ h).elim⟩,
    (eq_empty_iff.2 fun x hx => ?_).symm⟩
  obtain ⟨-, f, hf, -⟩ := mem_proj.1 hx
  exact notMem_empty _ (hf.app_mem empty_mem_omega)

/-- The set of all reals is Suslin. -/
theorem isSuslin_Rl : IsSuslin (Rl W) := by
  let T : W := sep (prod (FinSeq omega) (FinSeq (succ ∅))) fun z => ∃ n, n ∈ (omega : W) ∧
    ∃ s, ∃ t, IsFunc s n omega ∧ IsFunc t n (succ ∅) ∧ z = opair s t
  have hT : ∀ z, z ∈ T ↔ ∃ n, n ∈ (omega : W) ∧ ∃ s, ∃ t, IsFunc s n omega ∧ IsFunc t n (succ ∅) ∧
      z = opair s t := fun z => by
    rw [mem_sep]
    refine and_iff_right_of_imp ?_
    rintro ⟨n, hn, s, t, hs, ht, rfl⟩
    exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩⟩
  refine ⟨T, succ ∅, isOrd_empty.succ, ⟨fun z hz => (hT z).1 hz, fun s t n h hn => ?_⟩,
    SetModel.ext fun x => ⟨fun hx => ?_, fun hx => mem_Rl.2 (mem_proj.1 hx).1⟩⟩
  · obtain ⟨m, hm, s', t', hs, ht, h1⟩ := (hT _).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h2 | h2
    · have h3 := (isOrd_of_mem_omega hm).1 _ h2
      exact (hT _).2 ⟨n, hn, _, _, hs.rst h3, ht.rst h3, rfl⟩
    · have h3 : ∀ {f y : W}, IsFunc f m y → rst f n = f := fun hf => SetModel.ext fun p =>
        ⟨fun hp => rst_subset _ hp, fun hp => by
          rw [← hf.rst_self] at hp
          obtain ⟨h5, x, hx, h6⟩ := mem_rst_iff.1 hp
          exact mem_rst_iff.2 ⟨h5, x, h2 _ hx, h6⟩⟩
      rw [h3 hs, h3 ht]; exact h
  · have h1 : IsFunc (lam (omega : W) fun _ => ∅) omega (succ ∅) :=
      (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; simp
    refine mem_proj.2 ⟨mem_Rl.1 hx, _, h1, fun n hn => (hT _).2 ⟨n, hn, _, _, ?_, ?_, rfl⟩⟩
    exacts [(mem_Rl.1 hx).rst (isOrd_omega.1 _ hn), h1.rst (isOrd_omega.1 _ hn)]

/-- The set `P_η(ℝ)` of the sets of reals of Wadge rank below an ordinal `η` is ordinal definable. -/
theorem isOD_of_wr_initial {η : W} (hη : IsOrd η) (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl W ∧ wr A ∈ η) :
    IsOD (∅ : W) Γ :=
  IsOD.of_UP (k := 1) (c := ![η]) (Φ := fun M c Γ => ∀ A, A ∈ Γ ↔ A ⊆ Rl M ∧ wr A ∈ c 0) (by prove_up)
    (fun i => by fin_cases i; exact .ord hη) fun _ =>
      ⟨fun h => SetModel.ext fun A => (h A).trans (hΓ A).symm, fun h => h ▸ hΓ⟩

variable (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl W ∧ SCS A)
include hΓ

/-- **`Γ = P_η(ℝ)` for some ordinal `η`**: the Suslin and co-Suslin sets are the sets of reals of
Wadge rank below `η`, because they are closed under Wadge reducibility. -/
theorem exists_wr_initial (hw : IsWadgeWo W) : ∃ η : W, IsOrd η ∧ ∀ A, A ∈ Γ ↔ A ⊆ Rl W ∧ wr A ∈ η := by
  have hη : ∀ ζ : W, ζ ∈ repl Γ wr ↔ ∃ A, A ∈ Γ ∧ ζ = wr A := fun ζ => mem_repl
  refine ⟨repl Γ wr, ⟨fun ζ hζ ξ hξ => ?_, fun ζ hζ => ?_⟩, fun A => ⟨fun hA =>
    ⟨((hΓ A).1 hA).1, (hη _).2 ⟨A, hA, rfl⟩⟩, fun ⟨hA, h1⟩ => ?_⟩⟩
  · obtain ⟨A, hA, rfl⟩ := (hη ζ).1 hζ
    obtain ⟨hAR, hA'⟩ := (hΓ A).1 hA
    obtain ⟨B, hB, rfl⟩ := hw.exists_wr_eq hAR hξ
    exact (hη _).2 ⟨B, (hΓ B).2 ⟨hB, hA'.of_wLe'
      ((hw.1 B A hB hAR).resolve_right ((hw.wr_mem_iff hB hAR).1 hξ))⟩, rfl⟩
  · obtain ⟨A, -, rfl⟩ := (hη ζ).1 hζ
    exact (isOrd_wr A).1
  · obtain ⟨B, hB, h2⟩ := (hη _).1 h1
    obtain ⟨hBR, hB'⟩ := (hΓ B).1 hB
    exact (hΓ A).2 ⟨hA, hB'.of_wLe' ((hw.wr_eq_iff hA hBR).1 h2).1⟩

/-- **Every set is ordinal definable from a Suslin and co-Suslin set and a real**, if `W = L(ℝ, Γ)`
for the set `Γ` of the Suslin and co-Suslin sets. A set in `L(ℝ, Γ)` is definable from `Γ`,
ordinals, reals and finitely many elements of `Γ`. The set `Γ = P_η(ℝ)` is ordinal definable, and
finitely many elements of `Γ` are all Wadge reducible to one of them. -/
theorem exists_scs_isODR (h : AD W) (hdc : DCon (Rl W)) (hL : ∀ z : W, InL (opair (Rl W) Γ) z) (z : W) :
    ∃ A, A ⊆ Rl W ∧ SCS A ∧ IsODR A z := by
  have hw : ∀ A B : W, A ⊆ Rl W → B ⊆ Rl W → WLe A B ∨ WLe B A := fun _ _ => h.wLe_total
  have h0 : ∃ A : W, A ⊆ Rl W ∧ SCS A := by
    refine ⟨Rl W, Subset.refl _, isSuslin_Rl, ?_⟩
    rw [show Rl W \ Rl W = ∅ from eq_empty_iff.2 fun x hx => (mem_sdiff.1 hx).2 (mem_sdiff.1 hx).1]
    exact isSuslin_empty
  obtain ⟨A₀, hA₀, hA₀'⟩ := h0
  -- finitely many sets in `Γ` are reducible to one of them
  have hfin : ∀ {k : ℕ} (c : Fin k → W), (∀ i, ∃ A, A ⊆ Rl W ∧ SCS A ∧ IsODR A (c i)) →
      ∃ A, A ⊆ Rl W ∧ SCS A ∧ ∀ i, IsODR A (c i) := fun {k} => by
    induction k with
    | zero => exact fun c _ => ⟨A₀, hA₀, hA₀', fun i => i.elim0⟩
    | succ k ih =>
      intro c hc
      obtain ⟨A, hA, hA', h1⟩ := ih (Fin.init c) fun i => hc i.castSucc
      obtain ⟨B, hB, hB', h2⟩ := hc (Fin.last k)
      rcases hw A B hA hB with h3 | h3
      · exact ⟨B, hB, hB', Fin.lastCases h2 fun i => IsODR.trans' (isODR_of_wLe h3) (h1 i)⟩
      · exact ⟨A, hA, hA', Fin.lastCases (IsODR.trans' (isODR_of_wLe h3) h2) h1⟩
  have hod : ∀ {z : W}, IsOD ∅ z → ∃ A, A ⊆ Rl W ∧ SCS A ∧ IsODR A z := fun h =>
    ⟨A₀, hA₀, hA₀', .of_isOD h.of_empty⟩
  have hRl : IsOD (∅ : W) (Rl W) := IsOD.of_UT (f := fun A (_ : Fin 0 → A) => Rl A) (by prove_up)
    (c := Fin.elim0) fun i => i.elim0
  have hΓo : IsOD (∅ : W) Γ := by
    obtain ⟨η, hη, h1⟩ := exists_wr_initial hΓ (h.isWadgeWo hdc)
    exact isOD_of_wr_initial hη h1
  refine inL_induction (P := fun z => ∃ A, A ⊆ Rl W ∧ SCS A ∧ IsODR A z) (by prove_def) (fun hf c hc => ?_)
    (fun α hα => hod (.ord hα)) (fun z hz => ?_) (hL z)
  · obtain ⟨A, hA, hA', h1⟩ := hfin c hc
    exact ⟨A, hA, hA', IsODR.of_UT hf h1⟩
  · -- the transitive closure of the pair
    let T : W := upair (opair (Rl W) Γ) (opair (Rl W) Γ) ∪
      (opair (Rl W) Γ ∪ (upair (Rl W) Γ ∪ (Γ ∪ (Rl W ∪ Vs omega))))
    have hT : ∀ z, z ∈ T ↔ z = opair (Rl W) Γ ∨ (z = upair (Rl W) (Rl W) ∨ z = upair (Rl W) Γ) ∨
        (z = Rl W ∨ z = Γ) ∨ z ∈ Γ ∨ z ∈ Rl W ∨ z ∈ Vs (omega : W) := fun z => by
      simp only [T, mem_union, mem_upair, or_self, opair]
    have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_)
      (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
    · rcases (hT z).1 h1 with rfl | (rfl | rfl) | (rfl | rfl) | h | h | h
      · exact hod (hRl.opair hΓo)
      · exact hod (hRl.upair hRl)
      · exact hod (hRl.upair hΓo)
      · exact hod hRl
      · exact hod hΓo
      · exact ⟨z, ((hΓ z).1 h).1, ((hΓ z).1 h).2, .of_isOD (.self z)⟩
      · exact ⟨A₀, hA₀, hA₀', .real h⟩
      · exact hod (.of_mem_Vs_omega h)
    · rw [hT] at hy ⊢
      rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy | hy
      · unfold opair at hw; rw [mem_upair] at hw; tauto
      · rw [mem_upair, or_self] at hw; tauto
      · rw [mem_upair] at hw; tauto
      · exact .inr (.inr (.inr (.inr (.inl hw))))
      · exact .inr (.inr (.inr (.inl hw)))
      · exact .inr (.inr (.inr (.inr (.inl (((hΓ y).1 hy).1 w hw)))))
      · exact .inr (.inr (.inr (.inr (.inr (Rl_subset_Vs_omega hy w hw)))))
      · exact .inr (.inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))))

/-- **Wadge's lemma for a set of reals that is not in `Γ`.** Let `B` be a set of reals that is not
Suslin and co-Suslin. Every Suslin and co-Suslin set `A` is a continuous preimage of `B`. Otherwise
`B` is a continuous preimage of the complement of `A`, and so it is Suslin and co-Suslin. -/
theorem exists_pre_of_not_scs (h : AD W) (hB : B ⊆ Rl W) (hB' : B ∉ Γ) (hA : A ∈ Γ) :
    ∃ f, IsCts f ∧ A = SetModel.pre (Rl W) f B := by
  obtain ⟨hA, hA'⟩ := (hΓ A).1 hA
  exact (h.wadge hA hB).resolve_right fun ⟨f, hf, h1⟩ => hB' ((hΓ B).2 ⟨hB, h1 ▸ hA'.compl.pre hf⟩)

/-- **The universe is `L(B, ℝ)`** if `B` is a set of reals that is not in `Γ`
(`text:homstar-initial`). The set `Γ = P_η(ℝ)` is an initial segment of the Wadge order below `B`, so it
belongs to `L(B, ℝ)`. -/
theorem inL_of_not_scs (h : AD W) (hdc : DCon (Rl W)) (hL : ∀ z : W, InL (opair (Rl W) Γ) z)
    (hB : B ⊆ Rl W) (hB' : B ∉ Γ) (z : W) : InL (opair B (Rl W)) z := by
  have hw := h.isWadgeWo hdc
  obtain ⟨η, hηo, hη⟩ := exists_wr_initial hΓ hw
  -- the sets in `Γ` have rank below the rank of `B`
  have hbel : ∀ A, A ∈ Γ → wr A ∈ wr B := fun A hA =>
    (hw.wr_mem_iff ((hη A).1 hA).1 hB).2 fun h1 => hB' ((hΓ B).2 ⟨hB, ((hΓ A).1 hA).2.of_wLe' h1⟩)
  obtain ⟨c, P, γ, h1, hγ, -⟩ := exists_wkOn_inL h hdc hB
  have h2 := h1.map
  rw [hγ] at h2
  let N := classSub (InL (opair B (Rl W)))
  let e : EndEmb N W := InL.emb (opair B (Rl W))
  obtain ⟨η', hη'⟩ : ∃ η' : N, e η' = η := InL.exists_ord _ hηo
  obtain ⟨Γ', hΓ'⟩ := InL.exists_sep (X := opair B (Rl W)) (P := fun x : N => app c x ∈ η') (by prove_def) P
  have h3 : e Γ' = Γ := by
    refine e.eq_of fun A => ⟨fun hA => ?_, ?_⟩
    · obtain ⟨hAR, h5⟩ := (hη A).1 hA
      have h4 : A ∈ e P := (h2.mem_iff hw hAR).2 (hbel A hA)
      obtain ⟨A', rfl⟩ := e.exists_eq' _ _ h4
      refine ⟨A', (hΓ' A').2 ⟨e.mem_iff.1 h4, ?_⟩, rfl⟩
      rwa [← e.mem_iff, e.map_app, hη', show app (e c) (e A') = wr (e A') from h2.app_eq hw h4]
    · rintro ⟨A', hA', rfl⟩
      obtain ⟨h4, h5⟩ := (hΓ' A').1 hA'
      have h4 : e A' ∈ e P := e.mem_iff.2 h4
      rw [← e.mem_iff, e.map_app, hη', show app (e c) (e A') = wr (e A') from h2.app_eq hw h4] at h5
      exact (hη _).2 ⟨h2.1.2.1 _ h4, h5⟩
  refine InL.trans (InL.opair_mem (inL_right _ _) ?_) (hL z)
  rw [← h3]; exact Γ'.property

omit hΓ in
/-- Ordinal definability in the universe is ordinal definability in `L(B, ℝ)`, if this is the
universe. -/
theorem odIn_of_isOD (hL : ∀ z : W, InL (opair B (Rl W)) z) (h : IsOD q z) : ODIn B q z := by
  let N := classSub (InL (opair B (Rl W)))
  let e : N ≃[L] W := equivOfMem (Equiv.ofBijective (InL.emb (opair B (Rl W)))
    ⟨(InL.emb _).inj, fun x => ⟨⟨x, hL x⟩, rfl⟩⟩) fun _ _ => (InL.emb _).mem_iff
  refine ⟨⟨q, hL q⟩, ⟨z, hL z⟩, rfl, rfl, ?_⟩
  exact (UP.iff_equiv (P := fun _ c => IsOD (c 0) (c 1)) (by prove_up) e ![⟨q, hL q⟩, ⟨z, hL z⟩]).1 h

/-- **The abstract form of Corollary 9.5.** Every set of reals is Suslin and co-Suslin if and only
if for every Suslin and co-Suslin set `A` all `Σ²₁(A)` sets are Suslin and co-Suslin. If a set `B`
is not in `Γ`, then `B` is ordinal definable from a set `A ∈ Γ` and a real, because `Γ = P_η(ℝ)`
for an ordinal `η` (`exists_wr_initial`). The relation `R` of Lemma 9.4 for `A` is Suslin, so it has
a uniformization. It is ordinal definable from `B` and a real, and then from `A` and a real, in the
universe `L(B, ℝ)`. This contradicts Lemma 9.4 (c). -/
theorem scs_iff_sigma21 (h : AD W) (hdc : DCon (Rl W)) (hL : ∀ z : W, InL (opair (Rl W) Γ) z) :
    (∀ A : W, A ⊆ Rl W → A ∈ Γ) ↔ ∀ A U : W, A ∈ Γ → IsSigma21 A U → U ∈ Γ := by
  refine ⟨fun h1 A U _ ⟨φ, hφ⟩ => h1 U fun x hx => ((hφ x).1 hx).1, fun h1 B hB => ?_⟩
  by_contra hB'
  have hLB := inL_of_not_scs hΓ h hdc hL hB hB'
  obtain ⟨A, hA, hA', h2⟩ := exists_scs_isODR hΓ h hdc hL B
  obtain ⟨hPi, htot, hun⟩ := lemma9_4 h hdc hA
  let R : W := sep (Rl W) fun z => NotOD A (evn z) (odd z)
  have hR : R ⊆ Rl W := fun _ hz => ((mem_sep).1 hz).1
  have h3 : SCS R := by
    have h4 := ((hΓ _).1 (h1 A _ ((hΓ A).2 ⟨hA, hA'⟩) hPi)).2.compl
    rwa [sdiff_sdiff_of_subset hR] at h4
  obtain ⟨F, hF, h4⟩ := h3.1.exists_unif
  have hm : ∀ {x y}, x ∈ Rl W → y ∈ Rl W → (jn x y ∈ R ↔ NotOD A x y) := fun hx hy => by
    rw [mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]
  have h5 : ∀ x, x ∈ Rl W → ∃! z, z ∈ Rl W ∧ jn x z ∈ F := fun x hx => by
    obtain ⟨y, hy⟩ := htot x hx
    exact h4 x hx ⟨y, hy.1, (hm hx hy.1).2 hy⟩
  obtain ⟨f, hf, h6⟩ := exists_fn_of_unique (R := fun x z => z ∈ Rl W ∧ jn x z ∈ F) (Rl W)
    (fun x hx => (h5 x hx).exists) fun x hx y z hy hz => (h5 x hx).unique hy hz
  obtain ⟨x₀, hx₀, h7⟩ := IsODR.trans' h2 (isODR_of_inL hB (hLB f))
  exact hun ⟨f, B, x₀, hf.isFunc fun x hx => (h6 x hx).1, hB, hx₀, odIn_of_isOD hLB h7,
    fun x hx => (hm hx (h6 x hx).1).1 (hF _ (h6 x hx).2)⟩

end Generated

end DerivedModel
