module

public import DerivedModel.Section2.MeasureLemmas

/-!
# Weak homogeneity systems from trees of measures

Definition 2.8 of J. R. Steel, *The derived model theorem*, asks that a weak homogeneity system be
injective and that each projection of a measure `μ_s` be some `μ_{s ↾ i}`. This file constructs such
systems. The data are measures `ρ(s, t)` for `s ∈ Y^{<ω}` and `t ∈ ω^{<ω}`, where the length of `s`
is the code `cod t` of `t`: a point `x ∈ Y^ω` is accepted if some `y ∈ ω^ω` gives a countably
complete tower `⟨ρ(x ↾ cod (y ↾ n), y ↾ n) : n < ω⟩`. The codes enumerate `ω^{<ω}` in such a way that
proper initial segments come first and entries are smaller than the code.

The measure of the system at `s` is the image of `ρ(s, t)` under the map that adds to each coordinate
`u(j)` of a sequence `u` the initial segment of `s` of length `cod (t ↾ (j + 1))`. The last of these
initial segments is `s`, so the system is injective.

* `imgM I J f U`: the image of an ultrafilter `U` on `I` under a function `f : I → J`, with
  `mem_imgM`, `imgM_ae`, `isUltOn_imgM`, `IsMeas.imgM`, `IsMeas₁.imgM`.
* `IsWSch κ Y Z ρ D`: the conditions on the measures `ρ(s, t)`, for the pairs `(s, t) ∈ D`.
* `brT ρ x y`: the tower along `x` and `y`. `IsWSch.isTower_brT`.
* `IsWSch.isWHomK`: the set of the accepted points is `κ`-weakly homogeneous.
* `isWHomK_of_towers`: for a function `μ` from `Y^{<ω}` to the `κ`-additive measures, not necessarily
  injective, the set of the `x` for which some `⟨μ_{x ↾ i_k}⟩` is a countably complete tower with
  `(x ↾ k, x ↾ i_k) ∈ E` for all `k` is `κ`-weakly homogeneous.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-! ### Images of measures -/

section Images

variable {V : Type u} [L.Structure V] {I J U f κ A : V}

section ZF

variable [IsZF V]

/-- The image of the ultrafilter `U` on `I` under the function `f` from `I` to `J`. -/
noncomputable def imgM (I J f U : V) : V :=
  sep (power J) fun A => sep I (fun u => app f u ∈ A) ∈ U

@[defn] protected theorem DT.imgM {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => imgM (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold DerivedModel.imgM; prove_def

theorem mem_imgM : A ∈ imgM I J f U ↔ A ⊆ J ∧ sep I (fun u => app f u ∈ A) ∈ U := by
  rw [imgM, mem_sep, mem_power]

theorem isUltOn_imgM (hU : IsUltOn I U) (hf : IsFunc f I J) : IsUltOn J (imgM I J f U) :=
  hU.image hf

/-- A property holds almost everywhere for the image if and only if it holds at `f(u)` for almost
all `u`. -/
theorem imgM_ae (hf : IsFunc f I J) {P : V → Prop}
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep J P ∈ imgM I J f U ↔ sep I (fun u => P (app f u)) ∈ U := by
  have hP' : DP fun c : Fin 1 → V => P (app f (c 0)) := DP.comp₁ hP (by prove_def)
  have h1 : sep J P ⊆ J := fun z hz => ((mem_sep hP).1 hz).1
  rw [mem_imgM, and_iff_right h1]
  refine ae_congr (fun u hu => ?_) (by prove_def) hP'
  rw [mem_sep hP]; exact and_iff_right (hf.app_mem hu)

theorem IsMeas₁.imgM (hU : IsMeas₁ I U) (hf : IsFunc f I J) : IsMeas₁ J (imgM I J f U) :=
  ⟨isUltOn_imgM hU.ult hf, fun F hF h1 => (imgM_ae hf (P := fun u => ∀ A, A ∈ F → u ∈ A)).2 <|
    hU.ae_ball h1 (P := fun A u => app f u ∈ A) fun A hA => (mem_imgM.1 (hF A hA)).2⟩

end ZF

variable [IsZFC V]

/-- Fewer than `κ` properties that hold almost everywhere hold almost everywhere together. Here `κ`
is any set. -/
theorem IsMeas.ae_ball' (h : IsMeas κ I U) (hJ : SizeLt J κ) {P : V → V → Prop}
    (h1 : ∀ j, j ∈ J → sep I (P j) ∈ U)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    sep I (fun i => ∀ j, j ∈ J → P j i) ∈ U := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  have hd : DT fun c : Fin 1 → V => sep I (P (c 0)) := by prove_def
  refine ae_mono h.ult (h.add (repl J fun j => sep I (P j)) (fun A hA => ?_)
    (.mono (repl_leC J hd) hJ)) fun i hi h2 j hj => ?_
  · obtain ⟨j, hj, rfl⟩ := (mem_repl hd).1 hA; exact h1 j hj
  · exact ((mem_sep (hP' (.const j) (.var 0))).1 (h2 _ (mem_repl_of_mem hj hd))).2

theorem IsMeas.imgM (hU : IsMeas κ I U) (hf : IsFunc f I J) : IsMeas κ J (imgM I J f U) :=
  ⟨isUltOn_imgM hU.ult hf, fun F hF h1 => (imgM_ae hf (P := fun u => ∀ A, A ∈ F → u ∈ A)).2 <|
    hU.ae_ball' h1 (P := fun A u => app f u ∈ A) fun A hA => (mem_imgM.1 (hF A hA)).2⟩

end Images

/-! ### Trees of measures -/

section Scheme

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V]

/-- The measures `ρ(s, t)`, for the pairs `(s, t) ∈ D` such that the length of `s` is the code of
`t`: `ρ(s, t)` has dimension `dom t` and projects to the measures for the initial segments of
`t`. -/
structure IsWSch (κ Y Z ρ D : V) : Prop where
  meas : ∀ s t, s ∈ FinSeq Y → t ∈ FinSeq (omega : V) → dom s = cod t → opair s t ∈ D →
    IsMeas κ (FinSeq Z) (app ρ (opair s t)) ∧ IsMeas₁ (FinSeq Z) (app ρ (opair s t)) ∧
      IsDim Z (app ρ (opair s t)) (dom t)
  coh : ∀ s t k, s ∈ FinSeq Y → t ∈ FinSeq (omega : V) → dom s = cod t → opair s t ∈ D → k ∈ dom t →
    opair (rst s (cod (rst t k))) (rst t k) ∈ D ∧
      Projects Z (app ρ (opair s t)) (app ρ (opair (rst s (cod (rst t k))) (rst t k)))

/-- The sequence of the measures `ρ(x ↾ cod (y ↾ n), y ↾ n)`. -/
noncomputable def brT (ρ x y : V) : V :=
  lam omega fun n => app ρ (opair (rst x (cod (rst y n))) (rst y n))

/-- The support of the padded measures. -/
noncomputable def padZ (Y Z : V) : V := prod (succ Z) (FinSeq Y)

/-- The sequence `u` with the initial segments of `s` as second coordinates. -/
noncomputable def pad (s t u : V) : V :=
  lam (dom u) fun j => opair (app u j) (rst s (cod (rst t (succ j))))

/-- The sequence of the first coordinates. -/
noncomputable def unpad (w : V) : V := lam (dom w) fun j => pfst (app w j)

/-- The finite sequence of numbers with the code `i`. -/
noncomputable def ofCod (i : V) : V := sUnion (sep (FinSeq omega) fun t => cod t = i)

/-- The pair of `s` and the sequence with the code `dom s` belongs to `D`. -/
def IsNd (D s : V) : Prop := ofCod (dom s) ∈ FinSeq (omega : V) ∧ cod (ofCod (dom s)) = dom s ∧
  opair s (ofCod (dom s)) ∈ D

/-- The sequence of length `1` that is used at the `s` with no measure. -/
noncomputable def dumS (Z s : V) : V := snoc ∅ (opair Z s)

open Classical in
/-- The measure at `s` of the padded system. -/
noncomputable def padM (Y Z ρ D s : V) : V :=
  if IsNd D s then imgM (FinSeq Z) (FinSeq (padZ Y Z))
    (lam (FinSeq Z) fun u => pad s (ofCod (dom s)) u) (app ρ (opair s (ofCod (dom s))))
  else if s = ∅ then prin (FinSeq (padZ Y Z)) ∅
  else prin (FinSeq (padZ Y Z)) (dumS Z s)

/-- The padded system. -/
noncomputable def padS (Y Z ρ D : V) : V := lam (FinSeq Y) fun s => padM Y Z ρ D s

variable {n : ℕ}

@[defn] protected theorem DT.cod {f : (Fin n → V) → V} (h : DT f) : DT fun c => cod (f c) := by
  unfold SetModel.cod; prove_def

@[defn] protected theorem DT.brT {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => brT (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.brT; prove_def

@[defn] protected theorem DT.padZ {f₁ f₂ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => padZ (f₁ c) (f₂ c) := by unfold DerivedModel.padZ; prove_def

@[defn] protected theorem DT.pad {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) : DT fun c => pad (f₁ c) (f₂ c) (f₃ c) := by unfold DerivedModel.pad; prove_def

@[defn] protected theorem DT.unpad {f : (Fin n → V) → V} (h : DT f) :
    DT fun c => unpad (f c) := by unfold DerivedModel.unpad; prove_def

@[defn] protected theorem DT.ofCod {f : (Fin n → V) → V} (h : DT f) :
    DT fun c => ofCod (f c) := by unfold DerivedModel.ofCod; prove_def

@[defn] protected theorem DP.isNd {f₁ f₂ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) :
    DP fun c => IsNd (f₁ c) (f₂ c) := by unfold DerivedModel.IsNd; prove_def

@[defn] protected theorem DT.dumS {f₁ f₂ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => dumS (f₁ c) (f₂ c) := by unfold DerivedModel.dumS; prove_def

open Classical in
@[defn] protected theorem DT.padM {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => padM (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold DerivedModel.padM; prove_def

end Defs

section Lemmas

variable [IsZF V] {κ Y Z ρ D s t u w x y k n i : V}

theorem cod_empty : cod (∅ : V) = ∅ := by rw [cod, dom_empty, encn_empty]

theorem dom_eq_empty_iff (hs : s ∈ FinSeq Y) : dom s = ∅ ↔ s = ∅ :=
  ⟨fun h => mem_pw_zero.1 (mem_pw.2 ⟨hs, h⟩), fun h => by rw [h, dom_empty]⟩

theorem ofCod_cod (ht : t ∈ FinSeq (omega : V)) : ofCod (cod t) = t := by
  have h1 : ∀ t', t' ∈ sep (FinSeq omega) (fun t' => cod t' = cod t) ↔ t' = t := fun t' => by
    rw [mem_sep]; exact ⟨fun h => cod_inj h.1 ht h.2, by rintro rfl; exact ⟨ht, rfl⟩⟩
  exact SetModel.ext fun z => by
    rw [ofCod, mem_sUnion]
    exact ⟨fun ⟨y, hy, hz⟩ => (h1 y).1 hy ▸ hz, fun hz => ⟨t, (h1 t).2 rfl, hz⟩⟩

/-- `cod (t ↾ k) ⊆ cod (t ↾ m)` for `k ≤ m ≤ dom t`. -/
theorem cod_rst_mono (ht : t ∈ FinSeq (omega : V)) {m : V} (hm : m ∈ (omega : V))
    (hmt : m ⊆ dom t) (hk : k ∈ (omega : V)) (hkm : k ⊆ m) : cod (rst t k) ⊆ cod (rst t m) := by
  have h1 := rst_mem_FinSeq_of_mem_omega ht hm
  rcases ((isOrd_of_mem_omega hk).subset_iff (isOrd_of_mem_omega hm)).1 hkm with h | rfl
  · have h2 := cod_rst_lt h1 (k := k) (by rwa [dom_rst ht hmt])
    rw [rst_rst hkm] at h2
    exact subset_of_mem_omega (cod_mem h1) h2
  · exact Subset.refl _

theorem cod_rst_subset (ht : t ∈ FinSeq (omega : V)) (hk : k ∈ dom t) : cod (rst t k) ⊆ cod t :=
  subset_of_mem_omega (cod_mem ht) (cod_rst_lt ht hk)

theorem isFn_pad (s t u : V) : IsFn (pad s t u) (dom u) := isFn_lam _

theorem dom_pad : dom (pad s t u) = dom u := (isFn_pad s t u).dom_eq

theorem app_pad (hk : k ∈ dom u) :
    app (pad s t u) k = opair (app u k) (rst s (cod (rst t (succ k)))) := app_lam hk

theorem dom_unpad : dom (unpad w) = dom w := (isFn_lam _).dom_eq

theorem app_unpad (hk : k ∈ dom w) : app (unpad w) k = pfst (app w k) := app_lam hk

theorem rst_mem_FinSeq' (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq (omega : V)) :
    rst s (cod t) ∈ FinSeq Y := rst_mem_FinSeq_of_mem_omega hs (cod_mem ht)

theorem pad_mem (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq (omega : V)) (hu : u ∈ FinSeq Z) :
    pad s t u ∈ FinSeq (padZ Y Z) :=
  mem_FinSeq.2 ⟨dom u, dom_mem_omega hu, (isFn_pad s t u).isFunc fun j hj => by
    rw [app_pad hj]
    exact opair_mem_prod.2 ⟨mem_succ.2 (.inl ((isFunc_of_mem_FinSeq hu).app_mem hj)),
      rst_mem_FinSeq' hs (rst_mem_FinSeq_of_mem_omega ht
        (succ_mem_omega (mem_omega_of_mem (dom_mem_omega hu) hj)))⟩⟩

theorem isFunc_pad (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq (omega : V)) :
    IsFunc (lam (FinSeq Z) fun u => pad s t u) (FinSeq Z) (FinSeq (padZ Y Z)) :=
  (isFn_lam _).isFunc fun u hu => by rw [app_lam hu]; exact pad_mem hs ht hu

theorem unpad_pad (hu : u ∈ FinSeq Z) : unpad (pad s t u) = u := by
  refine IsFn.ext (x := dom u) ?_ (isFunc_of_mem_FinSeq hu).isFn fun k hk => ?_
  · have h : IsFn (unpad (pad s t u)) (dom (pad s t u)) := isFn_lam _
    rwa [dom_pad] at h
  · rw [app_unpad (by rwa [dom_pad]), app_pad hk, pfst_opair]

/-- The padded sequences cohere. -/
theorem rst_pad (ht : t ∈ FinSeq (omega : V)) (hu : u ∈ pw Z (dom t)) (hk : k ∈ dom t) :
    rst (pad s t u) k = pad (rst s (cod (rst t k))) (rst t k) (rst u k) := by
  obtain ⟨huF, hud⟩ := mem_pw.1 hu
  have hd := dom_mem_omega ht
  have hkω := mem_omega_of_mem hd hk
  have hkd := subset_of_mem_omega hd hk
  have hd1 : dom (rst u k) = k := dom_rst huF (hud ▸ hkd)
  have h1 : IsFn (rst (pad s t u) k) k := by
    have h := (isFn_pad s t u).rst (a := k) (hud ▸ hkd)
    exact h.isFn
  have h2 := isFn_pad (rst s (cod (rst t k))) (rst t k) (rst u k)
  rw [hd1] at h2
  refine h1.ext h2 fun j hj => ?_
  have hj' : j ∈ dom u := hud ▸ hkd j hj
  have hjω := mem_omega_of_mem hkω hj
  have hjk : succ j ⊆ k := fun z hz => by
    rcases mem_succ.1 hz with h | rfl
    · exact subset_of_mem_omega hkω hj z h
    · exact hj
  rw [(isFn_pad s t u).app_rst (hud ▸ hkd) hj, app_pad hj', app_pad (hd1.symm ▸ hj),
    (isFunc_of_mem_FinSeq huF).app_rst (hud ▸ hkd) hj, rst_rst hjk,
    rst_rst (cod_rst_mono ht hkω hkd (succ_mem_omega hjω) hjk)]

theorem dumS_mem (hs : s ∈ FinSeq Y) : dumS Z s ∈ FinSeq (padZ Y Z) :=
  snoc_mem_FinSeq (empty_mem_FinSeq _) (opair_mem_prod.2 ⟨mem_succ.2 (.inr rfl), hs⟩)

theorem isFunc_dumS (hs : s ∈ FinSeq Y) : IsFunc (dumS Z s) (succ ∅) (padZ Y Z) :=
  isFunc_snoc ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
    (opair_mem_prod.2 ⟨mem_succ.2 (.inr rfl), hs⟩)

theorem app_dumS (hs : s ∈ FinSeq Y) : app (dumS Z s) ∅ = opair Z s :=
  app_snoc_last (M := padZ Y Z) (k := ∅)
    ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
    (opair_mem_prod.2 ⟨mem_succ.2 (.inr rfl), hs⟩)

/-- A pair in `D` whose first component has the code of the second one as its length. -/
theorem isNd_iff : IsNd D s ↔
    ∃ t, t ∈ FinSeq (omega : V) ∧ dom s = cod t ∧ opair s t ∈ D := by
  constructor
  · exact fun h => ⟨_, h.1, h.2.1.symm, h.2.2⟩
  · rintro ⟨t, ht, h1, h2⟩
    unfold IsNd
    rw [h1, ofCod_cod ht]; exact ⟨ht, rfl, h2⟩

theorem app_brT (hn : n ∈ (omega : V)) :
    app (brT ρ x y) n = app ρ (opair (rst x (cod (rst y n))) (rst y n)) := app_lam hn

end Lemmas

namespace IsWSch

section ZF

variable [IsZF V] {κ Y Z ρ D s t u w x y k n i : V} (h : IsWSch κ Y Z ρ D)

include h

/-- The sequence `⟨ρ(x ↾ cod (y ↾ n), y ↾ n)⟩` is a tower. -/
theorem isTower_brT (hx : IsFunc x omega Y) (hy : IsFunc y omega omega)
    (hD : ∀ n, n ∈ (omega : V) → opair (rst x (cod (rst y n))) (rst y n) ∈ D) :
    IsTower Z omega (brT ρ x y) := by
  have hc : ∀ {n}, n ∈ (omega : V) → cod (rst y n) ∈ (omega : V) := fun hn =>
    cod_mem (hy.rst_mem_FinSeq hn)
  refine isTower_of_succ fun n hn => ?_
  have hs := succ_mem_omega hn
  have h1 := h.meas _ _ (hx.rst_mem_FinSeq (hc hn)) (hy.rst_mem_FinSeq hn)
    (dom_rst_branch hx (hc hn)) (hD n hn)
  have h2 := h.coh _ _ n (hx.rst_mem_FinSeq (hc hs)) (hy.rst_mem_FinSeq hs)
    (dom_rst_branch hx (hc hs)) (hD _ hs) (by rw [dom_rst_branch hy hs]; simp)
  have h3 : cod (rst y n) ⊆ cod (rst y (succ n)) := by
    have := cod_rst_subset (hy.rst_mem_FinSeq hs) (k := n) (by rw [dom_rst_branch hy hs]; simp)
    rwa [rst_rst (subset_succ n)] at this
  rw [rst_rst (subset_succ n), rst_rst h3] at h2
  rw [dom_rst_branch hy hn] at h1
  rw [app_brT hn, app_brT hs]
  exact ⟨h1.2.1, h1.2.2, h2.2⟩

omit h in
/-- The measure of the system at a pair of `D`. -/
theorem padM_eq (ht : t ∈ FinSeq (omega : V)) (hd : dom s = cod t) (hD : opair s t ∈ D) :
    padM Y Z ρ D s = imgM (FinSeq Z) (FinSeq (padZ Y Z)) (lam (FinSeq Z) fun u => pad s t u)
      (app ρ (opair s t)) := by
  have h1 : IsNd D s := by unfold IsNd; rw [hd, ofCod_cod ht]; exact ⟨ht, rfl, hD⟩
  rw [padM, ite_eq_left h1, hd, ofCod_cod ht]

omit h in
/-- A property holds almost everywhere for the padded measure if and only if it holds almost
everywhere for the padded sequences. -/
theorem padM_ae (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq (omega : V)) (hd : dom s = cod t)
    (hD : opair s t ∈ D) {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sep (FinSeq (padZ Y Z)) P ∈ padM Y Z ρ D s ↔
      sep (FinSeq Z) (fun u => P (pad s t u)) ∈ app ρ (opair s t) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    DP.comp₁ hP hf
  rw [padM_eq ht hd hD, imgM_ae (isFunc_pad hs ht) hP]
  exact ae_congr (fun u hu => by rw [app_lam hu]) (hP' (by prove_def)) (hP' (by prove_def))

theorem isMeas₁_padM (hs : s ∈ FinSeq Y) : IsMeas₁ (FinSeq (padZ Y Z)) (padM Y Z ρ D s) := by
  by_cases h1 : IsNd D s
  · obtain ⟨t, ht, hd, hD⟩ := isNd_iff.1 h1
    rw [padM_eq ht hd hD]
    exact (h.meas s t hs ht hd hD).2.1.imgM (isFunc_pad hs ht)
  · rw [padM, ite_eq_right h1]
    split
    · exact isMeas₁_prin (empty_mem_FinSeq _)
    · exact isMeas₁_prin (dumS_mem hs)

/-- The dimension of the measure at a pair `(s, t)` of `D` is the length of `t`. -/
theorem isDim_padM (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq (omega : V)) (hd : dom s = cod t)
    (hD : opair s t ∈ D) : IsDim (padZ Y Z) (padM Y Z ρ D s) (dom t) := by
  refine ⟨dom_mem_omega ht, (padM_ae hs ht hd hD (P := fun u => dom u = dom t)).2 ?_⟩
  exact ae_of_mem (h.meas s t hs ht hd hD).2.1.ult (h.meas s t hs ht hd hD).2.2.2
    fun u hu => by rw [dom_pad]; exact (mem_pw.1 hu).2

theorem padM_empty : padM Y Z ρ D ∅ = prin (FinSeq (padZ Y Z)) ∅ := by
  have h0 := empty_mem_FinSeq Y
  by_cases h1 : IsNd D ∅
  · obtain ⟨t, ht, hd, hD⟩ := isNd_iff.1 h1
    have h2 : t = ∅ := cod_inj ht (empty_mem_FinSeq _) (by rw [← hd, dom_empty, cod_empty])
    have h3 := h.isDim_padM h0 ht hd hD
    rw [h2, dom_empty] at h3
    exact (isDim_zero_iff (h.isMeas₁_padM h0).ult).1 h3
  · rw [padM, ite_eq_right h1, ite_eq_left rfl]

omit h in
theorem padM_dum (h0 : s ≠ ∅) (h1 : ¬ IsNd D s) :
    padM Y Z ρ D s = prin (FinSeq (padZ Y Z)) (dumS Z s) := by
  rw [padM, ite_eq_right h1, ite_eq_right h0]

omit h in
theorem isDim_padM_dum (hs : s ∈ FinSeq Y) (h0 : s ≠ ∅) (h1 : ¬ IsNd D s) :
    IsDim (padZ Y Z) (padM Y Z ρ D s) (succ ∅) := by
  rw [padM_dum h0 h1]
  have h2 := isDim_prin (dumS_mem (Z := Z) hs)
  rwa [(isFunc_dumS hs).dom_eq] at h2

/-- The last coordinate determines `s`. -/
theorem padM_last (hs : s ∈ FinSeq Y) (h0 : s ≠ ∅) :
    sep (FinSeq (padZ Y Z)) (fun w => ∃ j, dom w = succ j ∧ psnd (app w j) = s) ∈
      padM Y Z ρ D s := by
  by_cases h1 : IsNd D s
  · obtain ⟨t, ht, hd, hD⟩ := isNd_iff.1 h1
    have h2 := h.meas s t hs ht hd hD
    have h3 : dom t ≠ ∅ := fun h3 => h0 <| (dom_eq_empty_iff hs).1 <| by
      rw [hd, (dom_eq_empty_iff ht).1 h3, cod_empty]
    obtain ⟨j, hj, h4⟩ := (omega_cases (dom_mem_omega ht)).resolve_left h3
    refine (padM_ae hs ht hd hD
      (P := fun w => ∃ j, dom w = succ j ∧ psnd (app w j) = s)).2 ?_
    refine ae_of_mem h2.2.1.ult h2.2.2.2 fun u hu => ⟨j, ?_, ?_⟩
    · rw [dom_pad, (mem_pw.1 hu).2, h4]
    · rw [app_pad (by rw [(mem_pw.1 hu).2, h4]; simp), psnd_opair, ← h4, rst_dom_self ht, ← hd,
        rst_dom_self hs]
  · rw [padM_dum h0 h1, mem_prin]
    refine ⟨fun _ hz => ((mem_sep).1 hz).1, (mem_sep).2 ⟨dumS_mem hs, ∅,
      (isFunc_dumS hs).dom_eq, ?_⟩⟩
    rw [app_dumS hs, psnd_opair]

/-- The padded system is injective. -/
theorem padM_inj (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq Y)
    (he : padM Y Z ρ D s = padM Y Z ρ D t) : s = t := by
  have key : ∀ {s}, s ∈ FinSeq Y → s ≠ ∅ → padM Y Z ρ D s ≠ padM Y Z ρ D ∅ := by
    intro s hs h0 he
    have h1 := h.padM_last hs h0
    rw [he, h.padM_empty, mem_prin] at h1
    obtain ⟨-, j, h2, -⟩ := (mem_sep).1 h1.2
    rw [dom_empty] at h2; exact succ_ne_empty j h2.symm
  by_cases hs0 : s = ∅
  · by_cases ht0 : t = ∅
    · rw [hs0, ht0]
    · subst hs0; exact (key ht ht0 he.symm).elim
  · by_cases ht0 : t = ∅
    · subst ht0; exact (key hs hs0 he).elim
    · have h1 := h.padM_last hs hs0
      rw [he] at h1
      obtain ⟨w, -, ⟨j, h2, h3⟩, k, h4, h5⟩ :=
        ae_exists (h.isMeas₁_padM ht).ult (ae_and (h.isMeas₁_padM ht).ult h1 (h.padM_last ht ht0))
      obtain rfl := succ_inj (h2.symm.trans h4)
      exact h3.symm.trans h5

/-- The measure at `(s, t)` projects to the measures at the initial segments of `t`. -/
theorem projects_padM (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq (omega : V)) (hd : dom s = cod t)
    (hD : opair s t ∈ D) (hk : k ∈ dom t) :
    IsDim (padZ Y Z) (padM Y Z ρ D (rst s (cod (rst t k)))) k ∧
      Projects (padZ Y Z) (padM Y Z ρ D s) (padM Y Z ρ D (rst s (cod (rst t k)))) := by
  have hkω := mem_omega_of_mem (dom_mem_omega ht) hk
  have hkd := subset_of_mem_omega (dom_mem_omega ht) hk
  have ht' := rst_mem_FinSeq_of_mem_omega ht hkω
  have hs' := rst_mem_FinSeq' hs ht'
  have hd' : dom (rst s (cod (rst t k))) = cod (rst t k) :=
    dom_rst hs (hd ▸ cod_rst_subset ht hk)
  obtain ⟨hD', hp⟩ := h.coh s t k hs ht hd hD hk
  have h1 := h.meas s t hs ht hd hD
  have h2 := h.meas _ _ hs' ht' hd' hD'
  have h3 := h.isDim_padM hs' ht' hd' hD'
  have h4 := h2.2.2
  rw [dom_rst ht hkd] at h3 h4
  refine ⟨h3, projects_of (h.isMeas₁_padM hs).ult (h.isMeas₁_padM hs').ult
    (h.isDim_padM hs ht hd hD) h3 hkd fun A hA => ?_⟩
  refine (padM_ae hs ht hd hD (P := fun w => rst w k ∈ A)).2 ?_
  have h5 := (padM_ae hs' ht' hd' hD' (P := fun w => w ∈ A)).1
    ((mem_iff_ae ((h.isMeas₁_padM hs').ult.sub _ hA)).1 hA)
  have h6 := (hp.ae_iff h1.2.1.ult h2.2.1.ult h4).1 h5
  refine ae_mono h1.2.1.ult (ae_and h1.2.1.ult h6 ((mem_iff_ae pw_subset).1 h1.2.2.2))
    fun u _ hu => ?_
  rw [rst_pad ht hu.2 hk]; exact hu.1

end ZF

section ZFC

variable [IsZFC V] {κ Y Z ρ D s t u w x y k n i : V} (h : IsWSch κ Y Z ρ D)

include h

theorem isMeas_padM (hs : s ∈ FinSeq Y) : IsMeas κ (FinSeq (padZ Y Z)) (padM Y Z ρ D s) := by
  by_cases h1 : IsNd D s
  · obtain ⟨t, ht, hd, hD⟩ := isNd_iff.1 h1
    rw [padM_eq ht hd hD]
    exact (h.meas s t hs ht hd hD).1.imgM (isFunc_pad hs ht)
  · rw [padM, ite_eq_right h1]
    split
    · exact isMeas_prin (empty_mem_FinSeq _) κ
    · exact isMeas_prin (dumS_mem hs) κ

omit h in
theorem app_padS (hs : s ∈ FinSeq Y) : app (padS Y Z ρ D) s = padM Y Z ρ D s := app_lam hs

/-- The padded system is a weak homogeneity system. -/
theorem isWHomog_padS : IsWHomog κ Y (padZ Y Z) (padS Y Z ρ D) where
  inj := by
    refine ⟨(isFn_lam _).isFunc fun s hs => ?_, fun s t hs ht he => ?_⟩
    · rw [app_lam hs]; exact mem_meas₁.2 (h.isMeas₁_padM hs)
    · rw [app_padS hs, app_padS ht] at he; exact h.padM_inj hs ht he
  compl s hs := by rw [app_padS hs]; exact mem_meas.2 (h.isMeas_padM hs)
  dim s hs := by
    rw [app_padS hs]
    by_cases h1 : IsNd D s
    · obtain ⟨t, ht, hd, hD⟩ := isNd_iff.1 h1
      exact ⟨dom t, hd ▸ dom_subset_cod ht, h.isDim_padM hs ht hd hD⟩
    · by_cases h0 : s = ∅
      · subst h0
        refine ⟨∅, fun _ hz => (notMem_empty _ hz).elim, ?_⟩
        exact (isDim_zero_iff (h.isMeas₁_padM hs).ult).2 h.padM_empty
      · refine ⟨_, fun z hz => ?_, isDim_padM_dum hs h0 h1⟩
        rcases mem_succ.1 hz with hz | rfl
        · exact (notMem_empty _ hz).elim
        · exact ((isOrd_empty).mem_or_subset (isOrd_of_mem_omega (dom_mem_omega hs))).resolve_right
            fun h2 => h0 ((dom_eq_empty_iff hs).1 (eq_empty_iff.2 fun z hz =>
              notMem_empty z (h2 z hz)))
  proj s ν hs hν hp := by
    have hU := (h.isMeas₁_padM hs).ult
    have hν' := (mem_meas₁.1 hν).ult
    rw [app_padS hs] at hp
    obtain ⟨m, n, hmn, hn, hm, -⟩ := id hp
    have hself : m = n → ∃ i, i ∈ (omega : V) ∧ app (padS Y Z ρ D) (rst s i) = ν := by
      rintro rfl
      refine ⟨dom s, dom_mem_omega hs, ?_⟩
      rw [rst_dom_self hs, app_padS hs]; exact (hp.eq_of_dim_eq hU hν' hn hm).symm
    have hzero : m = ∅ → ∃ i, i ∈ (omega : V) ∧ app (padS Y Z ρ D) (rst s i) = ν := by
      rintro rfl
      refine ⟨∅, empty_mem_omega, ?_⟩
      rw [rst_empty, app_padS (empty_mem_FinSeq _), h.padM_empty]
      exact ((isDim_zero_iff hν').1 hm).symm
    rcases ((isOrd_of_mem_omega hm.1).subset_iff (isOrd_of_mem_omega hn.1)).1 hmn with h2 | h2
    · by_cases h1 : IsNd D s
      · obtain ⟨t, ht, hd, hD⟩ := isNd_iff.1 h1
        obtain rfl := hn.unique hU (h.isDim_padM hs ht hd hD)
        have h3 := rst_mem_FinSeq_of_mem_omega ht hm.1
        have h4 := h.projects_padM hs ht hd hD h2
        refine ⟨cod (rst t m), cod_mem h3, ?_⟩
        rw [app_padS (rst_mem_FinSeq' hs h3)]
        exact h4.2.unique hU (h.isMeas₁_padM (rst_mem_FinSeq' hs h3)).ult hν' hp h4.1 hm
      · refine hzero ?_
        by_cases h0 : s = ∅
        · subst h0
          obtain rfl := hn.unique hU ((isDim_zero_iff hU).2 h.padM_empty)
          exact (notMem_empty _ h2).elim
        · obtain rfl := hn.unique hU (isDim_padM_dum hs h0 h1)
          exact (mem_succ.1 h2).resolve_left (notMem_empty m)
    · exact hself h2

/-- **The set of the points that are accepted by a tree of measures is weakly homogeneous.** The
point `x` is accepted if some `y ∈ ω^ω` has `(x ↾ cod (y ↾ n), y ↾ n) ∈ D` for all `n` and gives a
countably complete tower `⟨ρ(x ↾ cod (y ↾ n), y ↾ n)⟩`. -/
theorem whomS_padS : whomS Y (padZ Y Z) (padS Y Z ρ D) = sep (funcs omega Y) fun x =>
    ∃ y, y ∈ Rl V ∧ (∀ n, n ∈ (omega : V) → opair (rst x (cod (rst y n))) (rst y n) ∈ D) ∧
      CtblComplete (brT ρ x y) := by
  refine SetModel.ext fun x => ?_
  rw [mem_whomS, mem_sep, mem_funcs]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨i, hi, hT, hC⟩
    have hsF : ∀ {n}, n ∈ (omega : V) → rst x (app i n) ∈ FinSeq Y := fun hn =>
      hx.rst_mem_FinSeq (hi.app_mem hn)
    have hsd : ∀ {n}, n ∈ (omega : V) → dom (rst x (app i n)) = app i n := fun hn =>
      dom_rst_branch hx (hi.app_mem hn)
    have hT' : ∀ {n}, n ∈ (omega : V) →
        app (subTwr (padS Y Z ρ D) x i) n = padM Y Z ρ D (rst x (app i n)) := fun hn => by
      rw [app_subTwr hn, app_padS (hsF hn)]
    have hdim : ∀ {n}, n ∈ (omega : V) →
        IsDim (padZ Y Z) (padM Y Z ρ D (rst x (app i n))) n := fun hn => hT' hn ▸ hT.isDim hn
    -- the measure of dimension `n + 1` or more comes from a pair in `D`
    have hstep : ∀ {n t}, n ∈ (omega : V) → t ∈ FinSeq (omega : V) → app i (succ n) = cod t →
        opair (rst x (app i (succ n))) t ∈ D → dom t = succ n ∧ app i n = cod (rst t n) ∧
          opair (rst x (app i n)) (rst t n) ∈ D := by
      intro n t hn ht hc hD
      have hs := succ_mem_omega hn
      have h1 := h.isDim_padM (hsF hs) ht ((hsd hs).trans hc) hD
      have h2 : dom t = succ n := h1.unique (h.isMeas₁_padM (hsF hs)).ult (hdim hs)
      have hnt : n ∈ dom t := by rw [h2]; simp
      have h3 := h.projects_padM (hsF hs) ht ((hsd hs).trans hc) hD hnt
      have h4 := rst_mem_FinSeq_of_mem_omega ht hn
      have h5 := rst_mem_FinSeq' (hsF hs) h4
      have h6 := hT.projects hs (subset_succ n) hn
      rw [hT' hs, hT' hn] at h6
      have h7 := h.padM_inj (hsF hn) h5 (h6.unique (h.isMeas₁_padM (hsF hs)).ult
        (h.isMeas₁_padM (hsF hn)).ult (h.isMeas₁_padM h5).ult h3.2 (hdim hn) h3.1)
      have h8 := (h.coh _ _ _ (hsF hs) ht ((hsd hs).trans hc) hD hnt).1
      rw [← h7] at h8
      refine ⟨h2, ?_, h8⟩
      have h9 := congrArg dom h7
      rwa [hsd hn, dom_rst (hsF hs) (by rw [hsd hs, hc]; exact cod_rst_subset ht hnt)] at h9
    have hnd2 : ∀ {n}, n ∈ (omega : V) → IsNd D (rst x (app i (succ (succ n)))) := fun {n} hn => by
      have hs := succ_mem_omega (succ_mem_omega hn)
      by_contra h1
      have h0 : rst x (app i (succ (succ n))) ≠ ∅ := fun h0 => by
        have h2 := (h.isMeas₁_padM (hsF hs)).ult
        have h3 := hdim hs
        rw [h0] at h2 h3
        exact succ_ne_empty _ (h3.unique h2 ((isDim_zero_iff h2).2 h.padM_empty))
      exact succ_ne_empty n (succ_inj ((hdim hs).unique (h.isMeas₁_padM (hsF hs)).ult
        (isDim_padM_dum (hsF hs) h0 h1)))
    -- the sequences of numbers with the codes `i(n)`
    have hnd : ∀ {n}, n ∈ (omega : V) → ∃ t, t ∈ FinSeq (omega : V) ∧ app i n = cod t ∧
        opair (rst x (app i n)) t ∈ D := fun {n} hn => by
      obtain ⟨t, ht, h1, h2⟩ := isNd_iff.1 (hnd2 hn)
      rw [hsd (succ_mem_omega (succ_mem_omega hn))] at h1
      obtain ⟨-, h3, h4⟩ := hstep (succ_mem_omega hn) ht h1 h2
      obtain ⟨-, h5, h6⟩ := hstep hn (rst_mem_FinSeq_of_mem_omega ht (succ_mem_omega hn)) h3 h4
      exact ⟨_, rst_mem_FinSeq_of_mem_omega (rst_mem_FinSeq_of_mem_omega ht (succ_mem_omega hn)) hn,
        h5, h6⟩
    have hc : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => ofCod (app i n)) n =
        ofCod (app i n) := fun hn => app_lam hn
    have ho : ∀ {n}, n ∈ (omega : V) → ofCod (app i n) ∈ FinSeq (omega : V) ∧
        app i n = cod (ofCod (app i n)) ∧ opair (rst x (app i n)) (ofCod (app i n)) ∈ D :=
      fun {n} hn => by
        obtain ⟨t, ht, h1, h2⟩ := hnd hn
        have h3 : ofCod (app i n) = t := by rw [h1, ofCod_cod ht]
        rw [h3]; exact ⟨ht, h1, h2⟩
    have ho' : ∀ {n}, n ∈ (omega : V) → ofCod (app i n) = rst (ofCod (app i (succ n))) n :=
      fun hn => by
        obtain ⟨h1, h2, h3⟩ := ho (succ_mem_omega hn)
        obtain ⟨-, h4, -⟩ := hstep hn h1 h2 h3
        rw [h4, ofCod_cod (rst_mem_FinSeq_of_mem_omega h1 hn)]
    obtain ⟨y, hy, hy'⟩ := exists_branch_of_chain (c := lam omega fun n => ofCod (app i n))
      (Z := omega) fun n hn => by
        have hs := succ_mem_omega hn
        obtain ⟨h1, h2, h3⟩ := ho hs
        have h4 : n ⊆ dom (ofCod (app i (succ n))) := by
          rw [(hstep hn h1 h2 h3).1]; exact subset_succ n
        rw [hc hn, hc hs, ho' hn]
        exact ⟨mem_pw.2 ⟨rst_mem_FinSeq_of_mem_omega h1 hn, dom_rst h1 h4⟩, rfl⟩
    have hy2 : ∀ {n}, n ∈ (omega : V) → cod (rst y n) = app i n ∧
        opair (rst x (app i n)) (rst y n) ∈ D := fun hn => by
      rw [hy' _ hn, hc hn]; exact ⟨(ho hn).2.1.symm, (ho hn).2.2⟩
    have hyD : ∀ n, n ∈ (omega : V) → opair (rst x (cod (rst y n))) (rst y n) ∈ D := fun n hn => by
      rw [(hy2 hn).1]; exact (hy2 hn).2
    refine ⟨y, mem_Rl.2 hy, hyD, (h.isTower_brT hx hy hyD).ctblComplete_iff.2 fun A hA => ?_⟩
    obtain ⟨f, hf, hfA⟩ := hT.ctblComplete_iff.1 hC
      (lam omega fun n => sep (FinSeq (padZ Y Z)) fun w => unpad w ∈ app A n) fun n hn => by
        have h1 := hA n hn
        rw [app_brT hn] at h1
        have h2 := (h.meas _ _ (hx.rst_mem_FinSeq (cod_mem (hy.rst_mem_FinSeq hn)))
          (hy.rst_mem_FinSeq hn) (dom_rst_branch hx (cod_mem (hy.rst_mem_FinSeq hn)))
          (hyD n hn)).2.1.ult
        rw [app_lam hn, hT' hn, ← (hy2 hn).1]
        refine (padM_ae (hx.rst_mem_FinSeq (cod_mem (hy.rst_mem_FinSeq hn)))
          (hy.rst_mem_FinSeq hn) (dom_rst_branch hx (cod_mem (hy.rst_mem_FinSeq hn)))
          (hyD n hn) (P := fun w => unpad w ∈ app A n)).2 ?_
        exact ae_of_mem h2 h1 fun u hu => by rwa [unpad_pad (h2.sub _ h1 u hu)]
    have h3 : ∀ n, n ∈ (omega : V) → rst (lam omega fun j => pfst (app f j)) n ∈ app A n :=
      fun n hn => by
        have h1 := hfA n hn
        rw [app_lam hn] at h1
        have h2 := ((mem_sep).1 h1).2
        have h4 : unpad (rst f n) = rst (lam omega fun j => pfst (app f j)) n := by
          have h5 : IsFn (unpad (rst f n)) (dom (rst f n)) := isFn_lam _
          rw [dom_rst_branch hf hn] at h5
          have h6 := (isFn_lam omega (F := fun j => pfst (app f j))).rst (mem_omega_subset hn)
          refine h5.ext h6.isFn fun j hj => ?_
          rw [app_unpad (by rwa [dom_rst_branch hf hn]), hf.app_rst (mem_omega_subset hn) hj,
            (isFn_lam omega (F := fun j => pfst (app f j))).app_rst (mem_omega_subset hn) hj,
            app_lam (mem_omega_of_mem hn hj)]
        rwa [h4] at h2
    refine ⟨_, isFunc_of_rst (isFn_lam _) fun n hn => ?_, h3⟩
    have h1 := hA n hn
    rw [app_brT hn] at h1
    exact (h.meas _ _ (hx.rst_mem_FinSeq (cod_mem (hy.rst_mem_FinSeq hn)))
      (hy.rst_mem_FinSeq hn) (dom_rst_branch hx (cod_mem (hy.rst_mem_FinSeq hn)))
      (hyD n hn)).2.1.ult.sub _ h1 _ (h3 n hn)
  · rintro ⟨y, hy, hD, hC⟩
    rw [mem_Rl] at hy
    have hcm : ∀ {n}, n ∈ (omega : V) → cod (rst y n) ∈ (omega : V) := fun hn =>
      cod_mem (hy.rst_mem_FinSeq hn)
    have hsF : ∀ {n}, n ∈ (omega : V) → rst x (cod (rst y n)) ∈ FinSeq Y := fun hn =>
      hx.rst_mem_FinSeq (hcm hn)
    have hsd : ∀ {n}, n ∈ (omega : V) → dom (rst x (cod (rst y n))) = cod (rst y n) := fun hn =>
      dom_rst_branch hx (hcm hn)
    have hi : ∀ {n}, n ∈ (omega : V) → app (lam omega fun n => cod (rst y n)) n = cod (rst y n) :=
      fun hn => app_lam hn
    have hT' : ∀ {n}, n ∈ (omega : V) → app (subTwr (padS Y Z ρ D) x
        (lam omega fun n => cod (rst y n))) n = padM Y Z ρ D (rst x (cod (rst y n))) := fun hn => by
      rw [app_subTwr hn, hi hn, app_padS (hsF hn)]
    have hT : IsTower (padZ Y Z) omega (subTwr (padS Y Z ρ D) x
        (lam omega fun n => cod (rst y n))) := by
      refine isTower_of_succ fun n hn => ?_
      have hs := succ_mem_omega hn
      have h1 := h.isDim_padM (hsF hn) (hy.rst_mem_FinSeq hn) (hsd hn) (hD n hn)
      have h2 := (h.projects_padM (hsF hs) (hy.rst_mem_FinSeq hs) (hsd hs) (hD _ hs) (k := n)
        (by rw [dom_rst_branch hy hs]; simp)).2
      have h3 : cod (rst y n) ⊆ cod (rst y (succ n)) := by
        have := cod_rst_subset (hy.rst_mem_FinSeq hs) (k := n) (by rw [dom_rst_branch hy hs]; simp)
        rwa [rst_rst (subset_succ n)] at this
      rw [rst_rst (subset_succ n), rst_rst h3] at h2
      rw [dom_rst_branch hy hn] at h1
      rw [hT' hn, hT' hs]
      exact ⟨h.isMeas₁_padM (hsF hn), h1, h2⟩
    refine ⟨_, (isFn_lam _).isFunc fun n hn => by rw [hi hn]; exact hcm hn, hT,
      hT.ctblComplete_iff.2 fun A hA => ?_⟩
    obtain ⟨f, hf, hfA⟩ := (h.isTower_brT hx hy hD).ctblComplete_iff.1 hC
      (lam omega fun n => sep (FinSeq Z) fun u => pad (rst x (cod (rst y n))) (rst y n) u ∈ app A n)
      fun n hn => by
        have h1 := hA n hn
        rw [hT' hn] at h1
        rw [app_lam hn, app_brT hn]
        exact (padM_ae (hsF hn) (hy.rst_mem_FinSeq hn) (hsd hn) (hD n hn)
          (P := fun w => w ∈ app A n)).1
            ((mem_iff_ae ((h.isMeas₁_padM (hsF hn)).ult.sub _ h1)).1 h1)
    refine ⟨lam omega fun j => opair (app f j) (rst x (cod (rst y (succ j)))),
      (isFn_lam _).isFunc fun j hj => ?_, fun n hn => ?_⟩
    · rw [app_lam hj]
      exact opair_mem_prod.2 ⟨mem_succ.2 (.inl (hf.app_mem hj)), hsF (succ_mem_omega hj)⟩
    · have h1 := hfA n hn
      rw [app_lam hn] at h1
      have h2 := ((mem_sep).1 h1).2
      have h4 : pad (rst x (cod (rst y n))) (rst y n) (rst f n) =
          rst (lam omega fun j => opair (app f j) (rst x (cod (rst y (succ j))))) n := by
        have h5 := isFn_pad (rst x (cod (rst y n))) (rst y n) (rst f n)
        rw [dom_rst_branch hf hn] at h5
        have h6 := isFn_lam omega (F := fun j => opair (app f j) (rst x (cod (rst y (succ j)))))
        refine h5.ext (h6.rst (mem_omega_subset hn)).isFn fun j hj => ?_
        have hjω := mem_omega_of_mem hn hj
        have hjn : succ j ⊆ n := fun z hz => by
          rcases mem_succ.1 hz with h | rfl
          · exact subset_of_mem_omega hn hj z h
          · exact hj
        have h7 : cod (rst y (succ j)) ⊆ cod (rst y n) := by
          have h8 := cod_rst_mono (hy.rst_mem_FinSeq hn) hn
            (by rw [dom_rst_branch hy hn]; exact Subset.refl n) (succ_mem_omega hjω) hjn
          rwa [rst_rst (Subset.refl n), rst_rst hjn] at h8
        rw [app_pad (by rwa [dom_rst_branch hf hn]), hf.app_rst (mem_omega_subset hn) hj,
          h6.app_rst (mem_omega_subset hn) hj, app_lam hjω, rst_rst hjn, rst_rst h7]
      rwa [h4] at h2

theorem isWHomK : IsWHomK κ Y (sep (funcs omega Y) fun x =>
    ∃ y, y ∈ Rl V ∧ (∀ n, n ∈ (omega : V) → opair (rst x (cod (rst y n))) (rst y n) ∈ D) ∧
      CtblComplete (brT ρ x y)) :=
  ⟨_, _, h.isWHomog_padS, h.whomS_padS.symm⟩

end ZFC

end IsWSch

/-! ### Functions that are not injective -/

section Towers

/-- The pairs `(s, t)` for which the entries of `t` give a tower: `t` consists of the codes of the
pairs `(i₀, i_{j+1})`, where `μ_{s ↾ i₀}` has dimension `0` and the measures `μ_{s ↾ i_{j+1}}` have the
dimensions `j + 1` and project to each other. The set `E` gives one more condition for each
coordinate. -/
noncomputable def towD [IsZF V] (Y Z μ E : V) : V :=
  sep (prod (FinSeq Y) (FinSeq omega)) fun p => ∀ j, j ∈ dom (psnd p) →
    (IsDim Z (app μ (rst (pfst p) (prl (app (psnd p) ∅)))) ∅ ∧
      opair ∅ (rst (pfst p) (prl (app (psnd p) ∅))) ∈ E) ∧
    IsDim Z (app μ (rst (pfst p) (prr (app (psnd p) j)))) (succ j) ∧
    (∀ i, i ∈ j → Projects Z (app μ (rst (pfst p) (prr (app (psnd p) j))))
      (app μ (rst (pfst p) (prr (app (psnd p) i))))) ∧
    opair (rst (pfst p) (succ j)) (rst (pfst p) (prr (app (psnd p) j))) ∈ E

open Classical in
/-- The measure at the last entry of `t`. -/
noncomputable def towR [IsZF V] (Y Z μ : V) : V :=
  lam (prod (FinSeq Y) (FinSeq omega)) fun p => if psnd p = ∅ then prin (FinSeq Z) ∅
    else app μ (rst (pfst p) (prr (app (psnd p) (sUnion (dom (psnd p))))))

variable [IsZFC V] {κ Y Z μ E s t x y i j k n : V}

theorem opair_mem_towD : opair s t ∈ towD Y Z μ E ↔ (s ∈ FinSeq Y ∧ t ∈ FinSeq (omega : V)) ∧
    ∀ j, j ∈ dom t → (IsDim Z (app μ (rst s (prl (app t ∅)))) ∅ ∧
      opair ∅ (rst s (prl (app t ∅))) ∈ E) ∧ IsDim Z (app μ (rst s (prr (app t j)))) (succ j) ∧
    (∀ i, i ∈ j → Projects Z (app μ (rst s (prr (app t j)))) (app μ (rst s (prr (app t i))))) ∧
    opair (rst s (succ j)) (rst s (prr (app t j))) ∈ E := by
  rw [towD, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

open Classical in
theorem app_towR_empty (hs : s ∈ FinSeq Y) :
    app (towR Y Z μ) (opair s ∅) = prin (FinSeq Z) ∅ := by
  rw [towR, app_lam (opair_mem_prod.2 ⟨hs, empty_mem_FinSeq _⟩), psnd_opair, ite_eq_left rfl]

open Classical in
theorem app_towR (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq (omega : V)) (hd : dom t = succ k)
    (hk : k ∈ (omega : V)) :
    app (towR Y Z μ) (opair s t) = app μ (rst s (prr (app t k))) := by
  have h0 : t ≠ ∅ := fun h => succ_ne_empty k (by rw [← hd, h, dom_empty])
  rw [towR, app_lam (opair_mem_prod.2 ⟨hs, ht⟩), psnd_opair, pfst_opair, ite_eq_right h0, hd,
    sUnion_succ (isOrd_of_mem_omega hk).1]

/-- The entries of a finite sequence of numbers are smaller than the code. -/
theorem app_mem_cod (ht : t ∈ FinSeq (omega : V)) (hk : k ∈ dom t) : app t k ∈ cod t := by
  have hkω := mem_omega_of_mem (dom_mem_omega ht) hk
  have hkd := subset_of_mem_omega (dom_mem_omega ht) hk
  have hsk : succ k ⊆ dom t := fun z hz => by
    rcases mem_succ.1 hz with h | rfl
    · exact hkd z h
    · exact hk
  have h1 : app t k ∈ encn t (succ k) := by
    rw [encn_succ t hkω]
    exact (mem_pr (encn_mem_of_finSeq ht hkω hkd) ((isFunc_of_mem_FinSeq ht).app_mem hk)).2
  have h2 := cod_rst_mono ht (dom_mem_omega ht) (Subset.refl _) (succ_mem_omega hkω) hsk
  rw [rst_dom_self ht, cod_rst ht (mem_succ_of_subset (succ_mem_omega hkω) (dom_mem_omega ht) hsk)]
    at h2
  exact h2 _ h1

theorem prl_app_subset (ht : t ∈ FinSeq (omega : V)) (hk : k ∈ dom t) :
    prl (app t k) ⊆ cod t := Subset.trans (prl_subset _)
  (subset_of_mem_omega (cod_mem ht) (app_mem_cod ht hk))

theorem prr_app_subset (ht : t ∈ FinSeq (omega : V)) (hk : k ∈ dom t) :
    prr (app t k) ⊆ cod t := Subset.trans (prr_subset _)
  (subset_of_mem_omega (cod_mem ht) (app_mem_cod ht hk))

/-- The measures at the last entries are a tree of measures. -/
theorem isWSch_tow (hμ : ∀ s, s ∈ FinSeq Y → IsMeas κ (FinSeq Z) (app μ s) ∧
    IsMeas₁ (FinSeq Z) (app μ s)) : IsWSch κ Y Z (towR Y Z μ) (towD Y Z μ E) where
  meas s t hs ht hd hD := by
    rcases omega_cases (dom_mem_omega ht) with h0 | ⟨k, hk, h0⟩
    · obtain rfl := (dom_eq_empty_iff ht).1 h0
      rw [app_towR_empty hs, dom_empty]
      have h1 := empty_mem_FinSeq Z
      exact ⟨isMeas_prin h1 κ, isMeas₁_prin h1, (isDim_zero_iff (isUltOn_prin h1)).2 rfl⟩
    · have h1 := ((opair_mem_towD.1 hD).2 k (by rw [h0]; simp)).2.1
      have h2 := hμ _ (rst_mem_FinSeq_of_mem_omega hs (prr_mem_omega (app t k)))
      rw [app_towR hs ht h0 hk, h0]
      exact ⟨h2.1, h2.2, h1⟩
  coh s t k hs ht hd hD hk := by
    have hkω := mem_omega_of_mem (dom_mem_omega ht) hk
    have hkd := subset_of_mem_omega (dom_mem_omega ht) hk
    have ht' := rst_mem_FinSeq_of_mem_omega ht hkω
    have hs' := rst_mem_FinSeq' hs ht'
    have hdt := dom_rst ht hkd
    have h1 := (opair_mem_towD.1 hD).2
    have ha : ∀ {j}, j ∈ k → app (rst t k) j = app t j := fun hj =>
      (isFunc_of_mem_FinSeq ht).app_rst hkd hj
    have hr : ∀ {j}, j ∈ k → rst (rst s (cod (rst t k))) (prr (app (rst t k) j)) =
        rst s (prr (app t j)) := fun {j} hj => by
      rw [rst_rst (prr_app_subset ht' (by rwa [hdt])), ha hj]
    constructor
    · refine opair_mem_towD.2 ⟨⟨hs', ht'⟩, fun j hj => ?_⟩
      rw [hdt] at hj
      have hjω := mem_omega_of_mem hkω hj
      have h0 : ∅ ∈ k := by
        rcases ((isOrd_empty).mem_or_subset (isOrd_of_mem_omega hkω)) with h | h
        · exact h
        · exact (notMem_empty _ (h j hj)).elim
      obtain ⟨h2, h3, h4, h5⟩ := h1 j (hkd j hj)
      have hjk : succ j ⊆ cod (rst t k) := fun z hz => by
        have h6 := dom_subset_cod ht'
        rw [hdt] at h6
        rcases mem_succ.1 hz with h | rfl
        · exact h6 z (subset_of_mem_omega hkω hj z h)
        · exact h6 z hj
      rw [hr hj, rst_rst (prl_app_subset ht' (by rwa [hdt])), ha h0, rst_rst hjk]
      exact ⟨h2, h3, fun i hi => by rw [hr ((isOrd_of_mem_omega hkω).trans hi hj)]; exact h4 i hi,
        h5⟩
    · obtain ⟨m, hm, h0⟩ := (omega_cases (dom_mem_omega ht)).resolve_left fun h =>
        notMem_empty k (h ▸ hk)
      have hm' : m ∈ dom t := by rw [h0]; simp
      have h2 := h1 m hm'
      have hU := (hμ _ (rst_mem_FinSeq_of_mem_omega hs (prr_mem_omega (app t m)))).2.ult
      rw [app_towR hs ht h0 hm]
      rcases omega_cases hkω with rfl | ⟨j, hj, rfl⟩
      · rw [rst_empty] at hs' ⊢
        rw [app_towR_empty hs']
        have h5 := projects_mprj hU h2.2.1 empty_mem_omega fun _ hz => (notMem_empty _ hz).elim
        rwa [(isDim_zero_iff (isUltOn_mprj hU empty_mem_omega)).1 (isDim_mprj hU h2.2.1
          empty_mem_omega fun _ hz => (notMem_empty _ hz).elim)] at h5
      · have hj1 : j ∈ succ j := by simp
        rw [app_towR hs' ht' hdt hj, hr hj1]
        rw [h0] at hk
        have h3 : j ∈ m := by
          rcases mem_succ.1 hk with h3 | h3
          · exact (isOrd_of_mem_omega hm).trans hj1 h3
          · rw [← h3]; exact hj1
        exact h2.2.2.1 j h3

/-- **Functions that are not injective.** For a function `μ` from `Y^{<ω}` to the `κ`-additive
measures, the set of the `x ∈ Y^ω` such that some `⟨μ_{x ↾ i_k} : k < ω⟩` is a countably complete tower
with `(x ↾ k, x ↾ i_k) ∈ E` for all `k` is `κ`-weakly homogeneous. -/
theorem isWHomK_of_towers (E : V) (hμ : ∀ s, s ∈ FinSeq Y → IsMeas κ (FinSeq Z) (app μ s) ∧
    IsMeas₁ (FinSeq Z) (app μ s)) :
    IsWHomK κ Y (sep (funcs omega Y) fun x => ∃ i, i ∈ Rl V ∧ IsTower Z omega (subTwr μ x i) ∧
      CtblComplete (subTwr μ x i) ∧
        ∀ k, k ∈ (omega : V) → opair (rst x k) (rst x (app i k)) ∈ E) := by
  have h := isWSch_tow (E := E) hμ
  have key : (sep (funcs omega Y) fun x => ∃ y, y ∈ Rl V ∧ (∀ n, n ∈ (omega : V) →
      opair (rst x (cod (rst y n))) (rst y n) ∈ towD Y Z μ E) ∧
        CtblComplete (brT (towR Y Z μ) x y)) =
      sep (funcs omega Y) fun x => ∃ i, i ∈ Rl V ∧ IsTower Z omega (subTwr μ x i) ∧
        CtblComplete (subTwr μ x i) ∧
          ∀ k, k ∈ (omega : V) → opair (rst x k) (rst x (app i k)) ∈ E := by
    refine SetModel.ext fun x => ?_
    rw [mem_sep, mem_sep, mem_funcs]
    refine and_congr_right fun hx => ?_
    -- the tower along `x` and `y`
    have hbr : ∀ {y n}, IsFunc y omega (omega : V) → n ∈ (omega : V) →
        app (brT (towR Y Z μ) x y) (succ n) = app μ (rst x (prr (app y n))) := fun {y n} hy hn => by
      have hs := succ_mem_omega hn
      have h1 := hy.rst_mem_FinSeq hs
      have h2 : app (rst y (succ n)) n = app y n :=
        hy.app_rst (mem_omega_subset hs) (mem_succ.2 (.inr rfl))
      have h3 := prr_app_subset h1 (k := n) (by rw [dom_rst_branch hy hs]; simp)
      rw [app_brT hs, app_towR (hx.rst_mem_FinSeq (cod_mem h1)) h1 (dom_rst_branch hy hs) hn,
        rst_rst h3, h2]
    have hbr0 : ∀ {y}, app (brT (towR Y Z μ) x y) ∅ = prin (FinSeq Z) ∅ := fun {y} => by
      rw [app_brT empty_mem_omega, rst_empty, cod_empty, rst_empty,
        app_towR_empty (empty_mem_FinSeq Y)]
    constructor
    · rintro ⟨y, hy, hD, hC⟩
      rw [mem_Rl] at hy
      have hT := h.isTower_brT hx hy hD
      have h0 := (opair_mem_towD.1 (hD _ (succ_mem_omega empty_mem_omega))).2 ∅
        (by rw [dom_rst_branch hy (succ_mem_omega empty_mem_omega)]; simp)
      have h1 : ∀ {n}, n ∈ (omega : V) → opair (rst x (succ n)) (rst x (prr (app y n))) ∈ E := by
        intro n hn
        have hs := succ_mem_omega hn
        have h2 := hy.rst_mem_FinSeq hs
        have h3 : n ∈ dom (rst y (succ n)) := by rw [dom_rst_branch hy hs]; simp
        have h4 := ((opair_mem_towD.1 (hD _ hs)).2 n h3).2.2.2
        have h5 := dom_subset_cod h2
        rw [dom_rst_branch hy hs] at h5
        rwa [rst_rst h5, rst_rst (prr_app_subset h2 h3),
          hy.app_rst (mem_omega_subset hs) (mem_succ.2 (.inr rfl))] at h4
      have hs1 := succ_mem_omega (empty_mem_omega (V := V))
      have h2 := (h0.1)
      rw [rst_rst (prl_app_subset (hy.rst_mem_FinSeq hs1) (by rw [dom_rst_branch hy hs1]; simp)),
        hy.app_rst (mem_omega_subset hs1) (mem_succ.2 (.inr rfl))] at h2
      obtain ⟨i, hi, hi0, hi1⟩ := exists_rec_omega (prl (app y ∅))
        (T := fun n _ => prr (app y n)) (by prove_def)
      have hi' : IsFunc i omega (omega : V) := hi.isFunc fun n hn => by
        rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
        · rw [hi0]; exact prl_mem_omega _
        · rw [hi1 k hk]; exact prr_mem_omega _
      have he : ∀ n, n ∈ (omega : V) → app (brT (towR Y Z μ) x y) n = app (subTwr μ x i) n := by
        intro n hn
        rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
        · rw [hbr0, app_subTwr hn, hi0]
          exact ((isDim_zero_iff (hμ _ (hx.rst_mem_FinSeq (prl_mem_omega _))).2.ult).1 h2.1).symm
        · rw [hbr hy hk, app_subTwr hn, hi1 k hk]
      refine ⟨i, mem_Rl.2 hi', hT.congr he, hC.congr he, fun k hk => ?_⟩
      rcases omega_cases hk with rfl | ⟨k, hk', rfl⟩
      · rw [rst_empty, hi0]; exact h2.2
      · rw [hi1 k hk']; exact h1 hk'
    · rintro ⟨i, hi, hT, hC, hE⟩
      rw [mem_Rl] at hi
      have hiω : ∀ {n}, n ∈ (omega : V) → app i n ∈ (omega : V) := fun hn => hi.app_mem hn
      have hy : IsFunc (lam omega fun n => pr (app i ∅) (app i (succ n))) omega (omega : V) :=
        (isFn_lam _).isFunc fun n hn => by
          rw [app_lam hn]; exact pr_mem (hiω empty_mem_omega) (hiω (succ_mem_omega hn))
      have hyl : ∀ {n}, n ∈ (omega : V) →
          prl (app (lam omega fun n => pr (app i ∅) (app i (succ n))) n) = app i ∅ := fun hn => by
        rw [app_lam hn, prl_pr (hiω empty_mem_omega) (hiω (succ_mem_omega hn))]
      have hyr : ∀ {n}, n ∈ (omega : V) →
          prr (app (lam omega fun n => pr (app i ∅) (app i (succ n))) n) = app i (succ n) :=
        fun hn => by rw [app_lam hn, prr_pr (hiω empty_mem_omega) (hiω (succ_mem_omega hn))]
      have he : ∀ n, n ∈ (omega : V) → app (subTwr μ x i) n = app (brT (towR Y Z μ) x
          (lam omega fun n => pr (app i ∅) (app i (succ n)))) n := by
        intro n hn
        rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
        · rw [hbr0, hT.zero hn]
        · rw [hbr hy hk, hyr hk, app_subTwr hn]
      refine ⟨_, mem_Rl.2 hy, fun n hn => ?_, hC.congr he⟩
      have h1 := hy.rst_mem_FinSeq hn
      refine opair_mem_towD.2 ⟨⟨hx.rst_mem_FinSeq (cod_mem h1), h1⟩, fun j hj => ?_⟩
      have hdn := dom_rst_branch hy hn
      have hjn : j ∈ n := by rwa [hdn] at hj
      have hjω := mem_omega_of_mem hn hjn
      have h0n : ∅ ∈ n := (isOrd_empty.mem_or_subset (isOrd_of_mem_omega hn)).resolve_right
        fun h => notMem_empty _ (h j hjn)
      have hr : ∀ {j}, j ∈ n → rst (rst x (cod (rst (lam omega fun n =>
          pr (app i ∅) (app i (succ n))) n))) (prr (app (rst (lam omega fun n =>
            pr (app i ∅) (app i (succ n))) n) j)) = rst x (app i (succ j)) := fun {j} hj => by
        rw [rst_rst (prr_app_subset h1 (by rwa [hdn])), hy.app_rst (mem_omega_subset hn) hj,
          hyr (mem_omega_of_mem hn hj)]
      have h2 := dom_subset_cod h1
      rw [hdn] at h2
      have h3 : succ j ⊆ n := fun z hz => by
        rcases mem_succ.1 hz with h | rfl
        · exact subset_of_mem_omega hn hjn z h
        · exact hjn
      rw [hr hjn, rst_rst (prl_app_subset h1 (by rwa [hdn])), hy.app_rst (mem_omega_subset hn) h0n,
        hyl empty_mem_omega, rst_rst (Subset.trans h3 h2)]
      have hs := succ_mem_omega hjω
      have h4 := hT.isDim empty_mem_omega
      have h5 := hE ∅ empty_mem_omega
      have h6 := hT.isDim hs
      rw [app_subTwr empty_mem_omega] at h4
      rw [rst_empty] at h5
      rw [app_subTwr hs] at h6
      refine ⟨⟨h4, h5⟩, h6, fun m hm => ?_, hE _ hs⟩
      have hmω := mem_omega_of_mem hjω hm
      have h7 := hT.projects hs (m := succ m) (fun z hz => mem_succ.2 <| .inl <| by
        rcases mem_succ.1 hz with h | rfl
        · exact subset_of_mem_omega hjω hm z h
        · exact hm) (succ_mem_omega hmω)
      rwa [app_subTwr hs, app_subTwr (succ_mem_omega hmω),
        ← hr ((isOrd_of_mem_omega hn).trans hm hjn)] at h7
  rw [← key]
  exact h.isWHomK

end Towers

end Scheme

end DerivedModel
