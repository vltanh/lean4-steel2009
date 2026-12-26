module

public import DerivedModel.Basic.SharpLocal

/-!
# Sharps: values of terms at finitely many indiscernibles

A term is a pair of a real and an increasing finite sequence of indices below an ordinal `α`. It gets a
value when its indices are moved to indices of a sequence of indiscernibles, whose length can be smaller
than `α`.

* `Sharp.Dt S α`: the terms with reals in `S` and indices below `α`.
* `Sharp.ev X i g a`: the value of the term `a` for the sequence `i` and the function `g` that moves the
  indices.
* `Sharp.IsEnv₀ c B α β s i g`: the sequence `i` of the length `β` gives indiscernibles for the parameter
  `(c, s)`, and `g` is an increasing function from a finite subset of `α` to `β`. `Sharp.Fits s g a` says that the term
  `a` has a value there. `Sharp.IsEnv C B α β s i g` is the case of the parameter `(C ∩ s, s)`.
* `Sharp.ev_iff`: the values of finitely many terms in two such environments have the same `Δ₁` properties.
* `Sharp.exists_pickFormula`: a formula that chooses, for a given real, a witness that is ordinal definable
  from the real in a level of `L(c, s)`.

The arguments are those for the sharp of a real in A. Kanamori, *The Higher Infinite*, Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V] {c s B α β i g v w n m r t a d x X W C : V}

/-! ### Enumerations of finite sets of ordinals -/

/-- The order type of a finite set of ordinals is a natural number. -/
theorem col_self_mem_omega (hα : IsOrd α) (hd : d ∈ fins α) : col d d ∈ (omega : V) := by
  have hO : ∀ ξ, ξ ∈ d → IsOrd ξ := fun ξ h => hα.mem (fins_subset hd ξ h)
  have hE : IsExt d := isExt_of_isOrd hO
  have hm : IsOrd (col d d) := isOrd_otp hO
  let F : V → V := fun k => sUnion (sep d fun ξ => col d ξ = k)
  have h1 : ∀ ξ, ξ ∈ d → F (col d ξ) = ξ := fun ξ hξ => SetModel.ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨η, hη, hz⟩
      obtain ⟨h2, h3⟩ := (mem_sep).1 hη
      rwa [← hE.col_inj h2 hξ h3]
    · exact fun hz => ⟨ξ, (mem_sep).2 ⟨hξ, rfl⟩, hz⟩
  have h2 : ∀ k, k ∈ col d d → ∃ ξ, ξ ∈ d ∧ k = col d ξ := fun k hk => by
    obtain ⟨ξ, hξ, -, h⟩ := mem_col.1 hk; exact ⟨ξ, hξ, h⟩
  have h3 : col d d ≼ᶜ d := leC_of (F := F) (fun k hk => by
    obtain ⟨ξ, hξ, rfl⟩ := h2 k hk; rwa [h1 ξ hξ]) (fun k l hk hl h => by
    obtain ⟨ξ, hξ, rfl⟩ := h2 k hk
    obtain ⟨η, hη, rfl⟩ := h2 l hl
    rw [h1 ξ hξ, h1 η hη] at h; rw [h]) (by prove_def)
  rcases hm.mem_or_subset isOrd_omega with h | h
  · exact h
  · exact (not_omega_leC_of_mem_fins hd ((leC_of_subset h).trans h3)).elim

/-- A finite set of ordinals is listed by an increasing sequence. -/
theorem exists_enum (hα : IsOrd α) (hd : d ∈ fins α) :
    ∃ m, m ∈ (omega : V) ∧ ∃ w, IncS w m α ∧ ∀ ξ, ξ ∈ d ↔ ∃ k, k ∈ m ∧ app w k = ξ := by
  have hdα := fins_subset hd
  have hO : ∀ ξ, ξ ∈ d → IsOrd ξ := fun ξ h => hα.mem (hdα ξ h)
  have hE : IsExt d := isExt_of_isOrd hO
  let F : V → V := fun k => sUnion (sep d fun ξ => col d ξ = k)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have h1 : ∀ ξ, ξ ∈ d → F (col d ξ) = ξ := fun ξ hξ => SetModel.ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨η, hη, hz⟩
      obtain ⟨h2, h3⟩ := (mem_sep).1 hη
      rwa [← hE.col_inj h2 hξ h3]
    · exact fun hz => ⟨ξ, (mem_sep).2 ⟨hξ, rfl⟩, hz⟩
  have h2 : ∀ k, k ∈ col d d → ∃ ξ, ξ ∈ d ∧ k = col d ξ := fun k hk => by
    obtain ⟨ξ, hξ, -, h⟩ := mem_col.1 hk; exact ⟨ξ, hξ, h⟩
  have hmω := col_self_mem_omega hα hd
  have hm : IsOrd (col d d) := isOrd_otp hO
  refine ⟨_, hmω, lam (col d d) F, ⟨(isFn_lam _ hF).isFunc fun k hk => ?_, fun b hb a ha => ?_⟩,
    fun ξ => ⟨fun hξ => ⟨col d ξ, mem_col.2 ⟨ξ, hξ, hξ, rfl⟩, ?_⟩, ?_⟩⟩
  · obtain ⟨ξ, hξ, rfl⟩ := h2 k hk
    rw [app_lam hk hF, h1 ξ hξ]; exact hdα ξ hξ
  · have ha' := hm.trans ha hb
    rw [app_lam hb hF, app_lam ha' hF]
    obtain ⟨ξ, hξ, rfl⟩ := h2 _ ha'
    obtain ⟨η, hη, rfl⟩ := h2 _ hb
    rw [h1 ξ hξ, h1 η hη]
    exact (hE.col_mem_iff hξ).1 ha
  · rw [app_lam (mem_col.2 ⟨ξ, hξ, hξ, rfl⟩) hF, h1 ξ hξ]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨ξ, hξ, rfl⟩ := h2 k hk
    rw [app_lam hk hF, h1 ξ hξ]; exact hξ

theorem IncS.inj (h : IncS w m α) (hm : IsOrd m) {a b : V} (ha : a ∈ m) (hb : b ∈ m)
    (he : app w a = app w b) : a = b := by
  rcases (hm.mem ha).trichotomy (hm.mem hb) with h1 | h1 | h1
  · exact (mem_irrefl _ (he ▸ h.mono h1 hb)).elim
  · exact h1
  · exact (mem_irrefl _ (he ▸ h.mono h1 ha)).elim

/-! ### Terms -/

/-- The terms with a real in `S` and finitely many indices below `α`: the pairs of a real and an
increasing sequence of a positive length. -/
noncomputable def Dt (S α : V) : V :=
  sep (prod S (FinSeq α)) fun a => ∃ n, n ∈ (omega : V) ∧ IncS (psnd a) (succ n) α

/-- The value of the term `a` at the sequence `i` of indiscernibles, when `g` moves the indices of `a` to
the domain of `i`. -/
noncomputable def ev (X i g a : V) : V :=
  Fv X (cmp i (cmp g (psnd a))) (sUnion (dom (psnd a))) (pfst a)

/-- The value of a term that is coded by one real `x`: the even half of `x` is the real of the term, and
the odd half gives the length and the places in `W` of the indices. -/
noncomputable def Zv (X x W : V) : V :=
  Fv X (cmp W (hfe (tg (odd (odd x))))) (tg (evn (odd x))) (evn x)

@[defn] protected theorem _root_.SetModel.DP.sharpIncS {k : ℕ} {f₁ f₂ f₃ : (Fin k → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => IncS (f₁ c) (f₂ c) (f₃ c) := by
  unfold IncS; prove_def

theorem mem_Dt {S : V} : a ∈ Dt S α ↔
    ∃ t u n, t ∈ S ∧ n ∈ (omega : V) ∧ IncS u (succ n) α ∧ a = opair t u := by
  rw [Dt, mem_sep, mem_prod]
  constructor
  · rintro ⟨⟨t, u, ht, -, rfl⟩, n, hn, h⟩
    exact ⟨t, u, n, ht, hn, by simpa using h, rfl⟩
  · rintro ⟨t, u, n, ht, hn, h, rfl⟩
    exact ⟨⟨t, u, ht, mem_FinSeq.2 ⟨_, succ_mem_omega hn, h.1⟩, rfl⟩, n, hn, by simpa using h⟩

theorem sUnion_succ_of_isTrans (hn : IsTrans n) : sUnion (succ n) = n := SetModel.ext fun z => by
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases mem_succ.1 hy with hy | rfl
    · exact hn y hy z hz
    · exact hz
  · exact fun hz => ⟨n, mem_succ.2 (.inr rfl), hz⟩

theorem dom_cmp (j s : V) : dom (cmp j s) = dom s := (isFn_lam _).dom_eq

theorem ev_opair {u : V} (hn : n ∈ (omega : V)) (hu : IncS u (succ n) α) :
    ev X i g (opair t u) = Fv X (cmp i (cmp g u)) n t := by
  rw [ev, psnd_opair, pfst_opair, hu.1.dom_eq, sUnion_succ_of_isTrans (isOrd_of_mem_omega hn).1]

/-- The real `x` codes the term `a`, for the enumeration `w` of a finite set that contains the indices of
`a`. -/
structure Rep (w m x a : V) : Prop where
  real : x ∈ Rl V
  len : tg (evn (odd x)) ∈ (omega : V)
  inc : IncS (hfe (tg (odd (odd x)))) (succ (tg (evn (odd x)))) m
  fst : pfst a = evn x
  snd : psnd a = cmp w (hfe (tg (odd (odd x))))

theorem Rep.zv_eq (h : Rep w m x a) (hW : ∀ k, k ∈ m → app W k = app i (app g (app w k))) :
    Zv X x W = ev X i g a := by
  have h1 : cmp W (hfe (tg (odd (odd x)))) = cmp i (cmp g (psnd a)) := by
    rw [h.snd, SetModel.cmp, SetModel.cmp, dom_cmp, dom_cmp]
    refine lam_congr fun k hk => ?_
    have hk' := hk
    rw [h.inc.1.dom_eq] at hk
    rw [hW _ (h.inc.app_mem hk), SetModel.cmp, dom_cmp, app_lam hk', SetModel.cmp, app_lam hk']
  rw [Zv, ev, h1, h.fst]
  congr 1
  rw [h.snd, dom_cmp, h.inc.1.dom_eq, sUnion_succ_of_isTrans (isOrd_of_mem_omega h.len).1]

/-- A term with indices in the range of `w` has a code. -/
theorem exists_rep {S : V} (hS : S ⊆ Rl V) (hw : IncS w m α) (hm : m ∈ (omega : V))
    (ha : a ∈ Dt S α) (hr : ∀ k, k ∈ dom (psnd a) → ∃ j, j ∈ m ∧ app w j = app (psnd a) k) :
    ∃ x n q, n ∈ (omega : V) ∧ q ∈ (omega : V) ∧ x = jn (pfst a) (jn (cstR n) (cstR q)) ∧ Rep w m x a := by
  obtain ⟨t, u, n, ht, hn, hu, rfl⟩ := mem_Dt.1 ha
  rw [psnd_opair, hu.1.dom_eq] at hr
  rw [pfst_opair]
  have hmO := isOrd_of_mem_omega hm
  let F : V → V := fun k => sUnion (sep m fun j => app w j = app u k)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have h1 : ∀ k, k ∈ succ n → F k ∈ m ∧ app w (F k) = app u k := fun k hk => by
    obtain ⟨j, hj, h⟩ := hr k hk
    have h2 : F k = j := SetModel.ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨l, hl, hz⟩
        obtain ⟨h2, h3⟩ := (mem_sep).1 hl
        rwa [← hw.inj hmO h2 hj (h3.trans h.symm)]
      · exact fun hz => ⟨j, (mem_sep).2 ⟨hj, h⟩, hz⟩
    rw [h2]; exact ⟨hj, h⟩
  have hp : IncS (lam (succ n) F) (succ n) m := by
    refine ⟨(isFn_lam _ hF).isFunc fun k hk => by rw [app_lam hk hF]; exact (h1 k hk).1, fun b hb a ha => ?_⟩
    have ha' := (isOrd_of_mem_omega (succ_mem_omega hn)).trans ha hb
    rw [app_lam hb hF, app_lam ha' hF, ← hw.lt_iff hmO (h1 a ha').1 (h1 b hb).1, (h1 a ha').2,
      (h1 b hb).2]
    exact hu.mono ha hb
  have hpV : lam (succ n) F ∈ Vs (omega : V) := FinSeq_subset_Vs_omega (mem_FinSeq.2
    ⟨_, succ_mem_omega hn, hp.1.isFn.isFunc fun k hk =>
      ord_mem_Vs isLim_omega (isOrd_omega.trans (hp.app_mem hk) hm)⟩)
  obtain ⟨q, hq, h2⟩ := exists_hfe hpV
  have ht' := hS t ht
  have hx1 := jn_mem (cstR_mem hn) (cstR_mem hq)
  have e1 : evn (jn t (jn (cstR n) (cstR q))) = t := evn_jn ht' hx1
  have e2 : tg (evn (odd (jn t (jn (cstR n) (cstR q))))) = n := by
    rw [odd_jn ht' hx1, evn_jn (cstR_mem hn) (cstR_mem hq), tg, app_cstR empty_mem_omega]
  have e3 : tg (odd (odd (jn t (jn (cstR n) (cstR q))))) = q := by
    rw [odd_jn ht' hx1, odd_jn (cstR_mem hn) (cstR_mem hq), tg, app_cstR empty_mem_omega]
  refine ⟨_, n, q, hn, hq, rfl, jn_mem ht' hx1, by rwa [e2], by rwa [e2, e3, h2], by
    rw [e1, pfst_opair], ?_⟩
  rw [e3, h2, psnd_opair, SetModel.cmp, hp.1.dom_eq]
  refine hu.1.isFn.ext (isFn_lam _) fun k hk => ?_
  rw [app_lam hk, app_lam hk hF, (h1 k hk).2]

/-! ### Codes of finitely many reals -/

/-- The code of the reals `x 0, …, x (k - 1)`. -/
noncomputable def en : ∀ {k : ℕ}, (Fin k → V) → V
  | 0, _ => cstR ∅
  | _ + 1, x => jn (x 0) (en fun j => x j.succ)

/-- The real with the number `j` in the list that `r` codes. -/
noncomputable def dc : ℕ → V → V
  | 0, r => evn r
  | j + 1, r => dc j (odd r)

theorem en_mem {T : V} (h0 : cstR ∅ ∈ T) (hj : ∀ x y, x ∈ T → y ∈ T → jn x y ∈ T) :
    ∀ {k : ℕ} {x : Fin k → V}, (∀ j, x j ∈ T) → en x ∈ T
  | 0, _, _ => h0
  | _ + 1, _, h => hj _ _ (h 0) (en_mem h0 hj fun j => h j.succ)

theorem dc_en : ∀ {k : ℕ} {x : Fin k → V}, (∀ j, x j ∈ Rl V) → ∀ j : Fin k, dc j (en x) = x j
  | 0, _, _, j => j.elim0
  | k + 1, x, h, j => by
    have h1 : en (fun j => x j.succ) ∈ Rl V :=
      en_mem (cstR_mem empty_mem_omega) (fun _ _ => jn_mem) fun j => h j.succ
    refine Fin.cases ?_ (fun j => ?_) j
    · exact evn_jn (h 0) h1
    · change dc j (odd (en x)) = _
      rw [en, odd_jn (h 0) h1, dc_en fun j => h j.succ]

theorem S1T.dc {k : ℕ} : ∀ (j : ℕ) {f : ∀ A : ZModel.{u}, (Fin k → A) → A}, S1T f →
    S1T fun A c => dc j (f A c)
  | 0, _, h => .evn h
  | j + 1, _, h => S1T.dc j (.odd h)

theorem S1T.zv {k : ℕ} {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin k → A) → A} (h₁ : S1T f₁) (h₂ : S1T f₂)
    (h₃ : S1T f₃) : S1T fun A c => Zv (f₁ A c) (f₂ A c) (f₃ A c) :=
  S1T.fv h₁ (S1T.cmp h₃ (S1T.hfe (S1T.tg (.odd (.odd h₂))))) (S1T.tg (.evn (.odd h₂))) (.evn h₂)

/-! ### Extensions of increasing sequences -/

theorem _root_.SetModel.IsLim.succ_mem {ξ : V} (h : IsLim β) (hξ : ξ ∈ β) : succ ξ ∈ β := h.2.2 ξ hξ

/-- An increasing finite sequence in a limit ordinal is bounded. -/
theorem IncS.exists_bound (h : IncS w m β) (hm : m ∈ (omega : V)) (hβ : IsLim β) :
    ∃ l, l ∈ β ∧ ∀ k, k ∈ m → app w k ∈ l := by
  rcases omega_cases hm with rfl | ⟨j, hj, rfl⟩
  · obtain ⟨l, hl⟩ := hβ.2.1
    exact ⟨l, hl, fun k hk => (notMem_empty k hk).elim⟩
  · have hl : j ∈ succ j := mem_succ.2 (.inr rfl)
    refine ⟨_, hβ.succ_mem (h.app_mem hl), fun k hk => mem_succ.2 ?_⟩
    rcases mem_succ.1 hk with hk | rfl
    · exact .inl (h.mono hk hl)
    · exact .inr rfl

theorem IncS.snoc {l : V} (h : IncS w m β) (hm : IsTrans m) (hl : l ∈ β)
    (hb : ∀ k, k ∈ m → app w k ∈ l) : IncS (snoc w l) (succ m) β := by
  refine ⟨isFunc_snoc h.1 hl, fun b hb' a ha => ?_⟩
  rcases mem_succ.1 hb' with hb' | rfl
  · rw [app_snoc_of_mem h.1 hl hb', app_snoc_of_mem h.1 hl (hm b hb' a ha)]; exact h.mono ha hb'
  · rw [app_snoc_last h.1 hl, app_snoc_of_mem h.1 hl ha]; exact hb a ha

/-! ### Values are in the level -/

theorem fv_mem {M : V} {δ : V} (hM : M = Lv X (app v n)) (h : IsZFs M) (ht : δ = app v n) :
    Fv X v n t ∈ Lv X δ := by
  subst hM ht
  by_cases h1 : ∃ z, z ∈ sep (Lv X (app v n)) fun z => ∀ y, y ∈ Lv X (app v n) →
    (snoc (snoc (snoc (snoc ∅ X) (odd t)) (rst v n)) y ∈ Sat (Lv X (app v n)) (hfe (tg t)) ↔ y = z)
  · obtain ⟨z, hz⟩ := h1
    have hz' := (mem_sep).1 hz
    rw [Fv, show sUnion _ = z from SetModel.ext fun x => ?_]
    · exact hz'.1
    · rw [mem_sUnion]
      constructor
      · rintro ⟨y, hy, hx⟩
        have hy' := (mem_sep).1 hy
        rwa [← (hz'.2 y hy'.1).1 ((hy'.2 y hy'.1).2 rfl)]
      · exact fun hx => ⟨z, hz, hx⟩
  · rw [Fv, show sUnion _ = ∅ from eq_empty_iff.2 fun x hx => ?_]
    · exact empty_mem h
    · obtain ⟨y, hy, -⟩ := mem_sUnion.1 hx
      exact h1 ⟨y, hy⟩

/-! ### Choice of definable witnesses -/

/-- Let `R` be a `Δ₁` relation between `k` sets and one more set. There is a formula `ψ` that chooses in
every level `M = L_δ(c, s)` that is a model of ZF, for a given real `y ∈ s`, one witness for `R`: the first
one that is ordinal definable in `M` from `c` and `y`. Every witness gives a real `y` with this property. -/
theorem exists_pickFormula {k : ℕ} {R : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hR : D1 R) :
    ∃ ψ : L.BoundedFormula Empty (k + 3), ∀ (A : ZModel.{u}) {c s δ : A}, IsOrd δ →
      IsZFs (Lv (opair c s) δ) → c ⊆ s → (∀ x, x ∈ Lv (opair c s) δ → (x ∈ Rl A ↔ x ∈ s)) →
        ∀ zz : Fin k → A, (∀ j, zz j ∈ Lv (opair c s) δ) →
          (∀ y, y ∈ s → ∀ z, z ∈ Lv (opair c s) δ →
            RIn (Lv (opair c s) δ) ψ (Fin.append zz ![opair c s, y, z]) → R A (Fin.snoc zz z)) ∧
          (∀ y, y ∈ s → ∀ z, z ∈ Lv (opair c s) δ → ∀ z', z' ∈ Lv (opair c s) δ →
            RIn (Lv (opair c s) δ) ψ (Fin.append zz ![opair c s, y, z]) →
              RIn (Lv (opair c s) δ) ψ (Fin.append zz ![opair c s, y, z']) → z = z') ∧
          ∀ x, x ∈ Lv (opair c s) δ → R A (Fin.snoc zz x) → ∃ y, y ∈ s ∧ ∃ z, z ∈ Lv (opair c s) δ ∧
            RIn (Lv (opair c s) δ) ψ (Fin.append zz ![opair c s, y, z]) := by
  let 𝒜 : ∀ A : ZModel.{u}, (Fin (k + 3) → A) → A → Prop := fun A d z =>
    R A (Fin.snoc (α := fun _ => A) (fun j => d (Fin.castAdd 3 j)) z)
  let P : ∀ A : ZModel.{u}, (Fin (k + 3) → A) → A := fun A d =>
    opair (pfst (d (Fin.natAdd k 0))) (d (Fin.natAdd k 1))
  have h𝒜 : UP fun A (d : Fin (k + 3 + 1) → A) => 𝒜 A (Fin.init d) (d (Fin.last (k + 3))) := by
    refine (hR.pos.up.subst (t := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (k + 3 + 1) → A) → A)
      (fun j _ d => d (Fin.castAdd 3 j).castSucc) fun _ d => d (Fin.last (k + 3))) ?_).congr fun A d => ?_
    · exact Fin.lastCases (by simpa using UT.var _) fun j => by simpa using UT.var _
    · refine iff_of_eq (congrArg _ (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Fin.init]
  have hP : UT P := .opair (.pfst (.var _)) (.var _)
  have hΨ : UP fun A (d : Fin (k + 3) → A) =>
      (∃ z, IsOD (P A d) z ∧ 𝒜 A d z) ∧ d (Fin.natAdd k 2) = pick (P A d) (𝒜 A d) :=
    .and (.ex (.and (.isOD hP.comp_init (.var _)) h𝒜)) (.eq (.var _) (.pick hP h𝒜))
  obtain ⟨ψ, hψ⟩ := hΨ
  refine ⟨ψ, fun A c s δ hδ hM hc hs zz hzz => ?_⟩
  have := hM.isZF
  have hXM : opair c s ∈ Lv (opair c s) δ := self_mem_Lv _ _
  have hyM : ∀ {y}, y ∈ s → y ∈ Lv (opair c s) δ := fun hy => mem_Lv_of_mem_right hy rfl
  have hcM : c ∈ Lv (opair c s) δ := by
    have h1 : upair c c ∈ Lv (opair c s) δ := hM.1 _ hXM _ (by rw [opair]; simp)
    exact hM.1 _ h1 _ (by simp)
  let W : ZModel.{u} := ⟨setSub (Lv (opair c s) δ)⟩
  let e : EndEmb W A := setEmb hM.1
  let z₀ : Fin k → W := fun j => ⟨zz j, hzz j⟩
  let c₀ : W := ⟨c, hcM⟩
  let X₀ : W := ⟨opair c s, hXM⟩
  have hsnoc : ∀ z : W, (fun j => e ((Fin.snoc (α := fun _ => W) z₀ z : Fin (k + 1) → W) j)) =
      Fin.snoc (α := fun _ => A) zz (e z) := fun z => by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [z₀, e]
  have hR' : ∀ z : W, R W (Fin.snoc (α := fun _ => W) z₀ z) ↔ R A (Fin.snoc (α := fun _ => A) zz (e z)) :=
    fun z => by rw [← hsnoc]; exact (hR.endEmb_iff e _).symm
  -- the meaning of the formula in the level
  have key : ∀ y z : W, RIn (Lv (opair c s) δ) ψ (Fin.append zz ![opair c s, (y : A), (z : A)]) ↔
      (∃ z', IsOD (opair c₀ y) z' ∧ R W (Fin.snoc (α := fun _ => W) z₀ z')) ∧
        z = pick (opair c₀ y) fun z' => R W (Fin.snoc (α := fun _ => W) z₀ z') := fun y z => by
    have h1 := (rIn_iff ψ (Fin.append z₀ ![X₀, y, z])).trans (hψ W _).symm
    have h2 : (fun j => ((Fin.append z₀ ![X₀, y, z] j : W) : A)) =
        Fin.append zz ![opair c s, (y : A), (z : A)] := by
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [z₀]
      · rw [Fin.append_right, Fin.append_right]; fin_cases j <;> rfl
    have h3 : P W (Fin.append z₀ ![X₀, y, z]) = opair c₀ y := by
      have h4 : pfst X₀ = c₀ := by
        refine e.inj ?_
        have h5 : X₀ = opair c₀ ⟨s, hM.1 _ (hM.1 _ hXM _ (by rw [opair]; simp) : upair c s ∈ _) _
            (by simp)⟩ := by
          refine e.inj ?_
          rw [e.map_opair]; rfl
        rw [h5, pfst_opair]
      simp only [P, Fin.append_right]
      change opair (pfst X₀) y = _
      rw [h4]
    have h4 : 𝒜 W (Fin.append z₀ ![X₀, y, z]) = fun z' => R W (Fin.snoc (α := fun _ => W) z₀ z') := by
      funext z'
      simp only [𝒜, Fin.append_left]
    beta_reduce at h1
    rw [h2, h3, h4, Fin.append_right] at h1
    exact h1
  have hdp : DP fun d : Fin 1 → W => R W (Fin.snoc (α := fun _ => W) z₀ (d 0)) := by
    refine ((hR.pos.up.dp W).subst (t := Fin.snoc (α := fun _ => (Fin 1 → W) → W)
      (fun j _ => z₀ j) fun d => d 0) ?_).congr fun d => ?_
    · exact Fin.lastCases (by simpa using DT.var 0) fun j => by simpa using DT.const (z₀ j)
    · refine iff_of_eq (congrArg _ (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  have hRl : ∀ w : W, w ∈ Rl W ↔ (w : A) ∈ s := fun w =>
    (e.mem_Rl_iff (x := w)).symm.trans (hs _ w.property)
  refine ⟨fun y hy z hz h => ?_, fun y hy z hz z' hz' h h' => ?_, fun x hx h => ?_⟩
  · obtain ⟨h1, h2⟩ := (key ⟨y, hyM hy⟩ ⟨z, hz⟩).1 h
    have h3 := (pick_spec h1 hdp).1
    rw [← h2] at h3
    exact (hR' _).1 h3
  · have h1 := ((key ⟨y, hyM hy⟩ ⟨z, hz⟩).1 h).2
    have h2 := ((key ⟨y, hyM hy⟩ ⟨z', hz'⟩).1 h').2
    exact congrArg (fun z : W => (z : A)) (h1.trans h2.symm)
  · have hX : X₀ = opair c₀ (Rl W) := by
      refine e.inj ?_
      have h1 : e (Rl W) = s := SetModel.ext fun u => by
        rw [e.mem_map]
        exact ⟨fun ⟨w, hw, h⟩ => h ▸ (hRl w).1 hw, fun hu => ⟨⟨u, hyM hu⟩, (hRl _).2 hu, rfl⟩⟩
      rw [e.map_opair, h1]; rfl
    have h1 : InL X₀ (⟨x, hx⟩ : W) := hM.inL hδ hXM (⟨x, hx⟩ : setSub (Lv (opair c s) δ))
    rw [hX] at h1
    obtain ⟨y, hy, h2⟩ := isODR_of_inL (fun w hw => (hRl w).2 (hc _ ((e.mem_iff (x := w) (y := c₀)).2 hw))) h1
    have h3 : ∃ z', IsOD (opair c₀ y) z' ∧ R W (Fin.snoc (α := fun _ => W) z₀ z') :=
      ⟨_, h2, (hR' _).2 h⟩
    exact ⟨y, (hRl y).1 hy, _, (pick (opair c₀ y) fun z' => R W (Fin.snoc (α := fun _ => W) z₀ z')).property,
      (key y (pick (opair c₀ y) fun z' => R W (Fin.snoc (α := fun _ => W) z₀ z'))).2 ⟨h3, rfl⟩⟩

/-! ### Environments -/

/-- A sequence `i` of indiscernibles of the length `β` for the parameter `(c, s)`, together with an
increasing function `g` from a finite subset of `α` to `β`. The function moves the indices below `α` to
indices below `β`. -/
structure IsEnv₀ (c B α β s i g : V) : Prop where
  loc : IsLoc c s B β i
  fin : dom g ∈ fins α
  func : IsFunc g (dom g) β
  mono : ∀ η, η ∈ dom g → ∀ ξ, ξ ∈ dom g → ξ ∈ η → app g ξ ∈ app g η

/-- An environment for the parameter `(C ∩ s, s)`, for a fixed set `C` of reals. -/
abbrev IsEnv (C B α β s i g : V) : Prop := IsEnv₀ (C ∩ s) B α β s i g

/-- The real of the term `a` is in `s` and its indices are in the domain of `g`. -/
def Fits (s g a : V) : Prop := pfst a ∈ s ∧ ∀ k, k ∈ dom (psnd a) → app (psnd a) k ∈ dom g

theorem IsEnv₀.incS_cmp (h : IsEnv₀ c B α β s i g) (hw : IncS w m α) (hm : IsOrd m)
    (hd : ∀ k, k ∈ m → app w k ∈ dom g) : IncS (cmp g w) m β := by
  refine ⟨hw.isFn_cmp.isFunc fun k hk => ?_, fun b hb a ha => ?_⟩
  · rw [hw.app_cmp hk]; exact h.func.app_mem (hd k hk)
  · rw [hw.app_cmp hb, hw.app_cmp (hm.trans ha hb)]
    exact h.mono _ (hd b hb) _ (hd a (hm.trans ha hb)) (hw.mono ha hb)

theorem app_rst_of {f k : V} (hf : IsFn f n) (hm : m ⊆ n) (hk : k ∈ m) : app (rst f m) k = app f k :=
  IsFunc.app_rst hf hm hk

/-- **Types of values.** For every `Δ₁` relation `P` between `k` sets there is a formula whose number `K`
decides whether `P` holds for the values of `k` terms at a sequence of indiscernibles. The answer depends
only on the reals and on the places of the indices in the enumeration `w`. -/
theorem exists_ev_typ {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hP : D1 P) : ∃ K : ℕ,
    ∀ (A : ZModel.{u}) {c B α β s i g m w : A} {x a : Fin k → A}, IsEnv₀ c B α β s i g →
      m ∈ (omega : A) → IncS w m α → (∀ k, k ∈ m → app w k ∈ dom g) → (∀ j, x j ∈ s) →
        (∀ j, Rep w m (x j) (a j)) →
          (mk m (mk (num K) (en x)) ∈ B ↔ P A fun j => ev (opair c s) i g (a j)) := by
  obtain ⟨K, hK⟩ := exists_typ (P := fun A c => P A fun j : Fin k => Zv (c 0) (dc j (c 1)) (c 2))
    (hP.comp (θ := fun j _ c => Zv (c 0) (dc j (c 1)) (c 2)) fun j =>
      S1T.zv (.var _) (S1T.dc _ (.var _)) (.var _))
  refine ⟨K, fun A c B α β s i g m w x a h hm hw hd hx hr => ?_⟩
  have hu := h.incS_cmp hw (isOrd_of_mem_omega hm) hd
  obtain ⟨l, hl, hb⟩ := hu.exists_bound hm h.loc.lim
  have hv := hu.snoc (isOrd_of_mem_omega hm).1 hl hb
  have he : en x ∈ s := en_mem (h.loc.cst_mem empty_mem_omega) (fun _ _ => h.loc.jn_mem) hx
  rw [hK A h.loc hm hv he]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  change Zv (opair c s) (dc j (en x)) (rst (cmp i (snoc (cmp g w) l)) m) = _
  rw [dc_en fun j => h.loc.sub _ (hx j)]
  refine (hr j).zv_eq fun k hk => ?_
  have hk' : k ∈ succ m := mem_succ.2 (.inl hk)
  rw [app_rst_of hv.isFn_cmp (fun z hz => mem_succ.2 (.inl hz)) hk, hv.app_cmp hk',
    app_snoc_of_mem hu.1 hl hk, hw.app_cmp hk]

/-- **Values do not depend on the environment.** The values of terms in two environments have the same
`Δ₁` properties. -/
theorem ev_iff {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hP : D1 P)
    {S c' β' s' i' g' : V} {a : Fin k → V} (hα : IsOrd α) (hS : S ⊆ Rl V) (ha : ∀ j, a j ∈ Dt S α)
    (h : IsEnv₀ c B α β s i g) (h' : IsEnv₀ c' B α β' s' i' g') (hf : ∀ j, Fits s g (a j))
    (hf' : ∀ j, Fits s' g' (a j)) :
    P ⟨V⟩ (fun j => ev (opair c s) i g (a j)) ↔
      P ⟨V⟩ fun j => ev (opair c' s') i' g' (a j) := by
  obtain ⟨K, hK⟩ := exists_ev_typ hP
  obtain ⟨m, hm, w, hw, hd⟩ := exists_enum hα (fins_of_subset (t := dom g ∩ dom g') h.fin
    fun z hz => (mem_inter.1 hz).1)
  have h1 : ∀ j, ∃ x n q, n ∈ (omega : V) ∧ q ∈ (omega : V) ∧
      x = jn (pfst (a j)) (jn (cstR n) (cstR q)) ∧ Rep w m x (a j) := fun j =>
    exists_rep hS hw hm (ha j) fun k hk => (hd _).1 (mem_inter.2 ⟨(hf j).2 k hk, (hf' j).2 k hk⟩)
  choose x n q hn hq hx hr using h1
  have hd' : ∀ k, k ∈ m → app w k ∈ dom g ∧ app w k ∈ dom g' := fun k hk =>
    mem_inter.1 ((hd _).2 ⟨k, hk, rfl⟩)
  have h2 : ∀ {c β s i g : V}, IsEnv₀ c B α β s i g → (∀ j, Fits s g (a j)) → ∀ j, x j ∈ s :=
    fun h hf j => by
      rw [hx j]
      exact h.loc.jn_mem (hf j).1 (h.loc.jn_mem (h.loc.cst_mem (hn j)) (h.loc.cst_mem (hq j)))
  exact (hK ⟨V⟩ h hm hw (fun k hk => (hd' k hk).1) (h2 h hf) hr).symm.trans
    (hK ⟨V⟩ h' hm hw (fun k hk => (hd' k hk).2) (h2 h' hf') hr)

end Sharp

end DerivedModel
