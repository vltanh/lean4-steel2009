module

public import DerivedModel.Section2.Measures
public import DerivedModel.Section3.Defs
public import DerivedModel.Section5.HomogeneitySmall

/-!
# Complete ultrafilters and the generic embedding

Let `J` be generic for a stationary tower with conditions `ℙ.P ∈ V_κ`, let `j : V → M ⊆ V[J]` be the
generic embedding, where `M` is the range of the collapse `π`, and let `μ` be an ultrafilter on `I`
that is complete for families indexed by elements of `V_κ`.

* `isLim_of_isCard`, `IsPlus.omega_mem`, `IsPlus.isLim`, `IsPlus.towerQ_mem`: the cardinal `δ⁺` is a
  limit ordinal above `ω`, and the conditions of the countable tower at `δ` form an element of
  `V_{δ⁺}`.
* `mem_j_iff_subset`, `mem_j_iff_ae`: a set `A ⊆ j(I)` of `M` is in `j(μ)` if and only if `j(B) ⊆ A`
  for some `B ∈ μ`, or `j(u) ∈ A` for almost all `u`. `sep_mem_j_iff`: the same for a property.
* `exists_eq_app_j`: each function `f : I → M` of `V[J]` is `u ↦ h(j(u))` almost everywhere, for some
  `h ∈ M`. `exists_app_j`: conversely, `u ↦ h(j(u))` belongs to `V[J]`.
* `sep_mem_ustar_iff`: a property holds `μ*`-almost everywhere if and only if it holds at almost all
  `u ∈ I`.
* `eqU_ustar_iff`, `memU_ustar_iff`: the functions `f` modulo `μ*` compare as the functions `h` modulo
  `j(μ)`.
* `isUltOn_j`, `j_app`, `isFunc_j`, `j_mem_iff`: elementarity of `j`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Infinite cardinals -/

theorem isLim_of_isCard {κ : V} (hκ : IsCard κ) (hω : omega ∈ κ) : IsLim κ := by
  refine ⟨hκ.1, ⟨omega, hω⟩, fun α hα => ?_⟩
  by_contra h
  have hαo := hκ.1.mem hα
  have h1 : κ = succ α := by
    rcases hαo.succ.trichotomy hκ.1 with h2 | h2 | h2
    · exact (h h2).elim
    · exact h2.symm
    · rcases mem_succ.1 h2 with h3 | h3
      · exact (mem_irrefl _ (hκ.1.trans h3 hα)).elim
      · exact (mem_irrefl _ (h3 ▸ hα)).elim
  have hωα : omega ⊆ α := by
    rw [h1] at hω
    rcases mem_succ.1 hω with h2 | h2
    · exact hαo.1 _ h2
    · exact h2 ▸ Subset.refl _
  refine hκ.2 α hα ?_
  rw [h1]
  exact (succ_leC_square (hωα _ empty_mem_omega) (hωα _ (succ_mem_omega empty_mem_omega))).trans
    (square_leC_ord hαo hωα)

theorem IsPlus.omega_mem {δ δ' : V} (h : IsPlus δ δ') (hl : IsLim δ) : omega ∈ δ' := by
  rcases isOrd_omega.trichotomy h.1.1 with h1 | h1 | h1
  · exact h1
  · exact (mem_irrefl _ (omega_subset_of_isLim hl _ (h1 ▸ h.2.1))).elim
  · exact (mem_irrefl _ (h.1.1.trans (omega_subset_of_isLim hl _ h1) h.2.1)).elim

theorem IsPlus.isLim {δ δ' : V} (h : IsPlus δ δ') (hl : IsLim δ) : IsLim δ' :=
  isLim_of_isCard h.1 (h.omega_mem hl)

/-- The conditions of the countable tower at `δ` form an element of `V_{δ⁺}`. -/
theorem IsPlus.towerQ_mem {δ δ' : V} (h : IsPlus δ δ') (hl : IsLim δ) :
    (towerQ δ hl).P ∈ Vs δ' :=
  isTrans_mem_Vs (h.isLim hl) (fun _ ha => (mem_condQ.1 ha).1) (Vs_mem_Vs (h.isLim hl) h.2.1)

/-! ### The image of an ultrafilter -/

section Tower

variable {δ : V} {ℙ : ForcingNotion V} {hℙ : SetModel.IsTower δ ℙ} {J : Generic ℙ}
  {π : (J.uf hℙ).Ult → J.Ext} {κ I μ : V}

/-- Lemma 5.5(1) (`lem:5.5-1`) for a stationary tower whose conditions form an element of `V_κ`: a
set `A ⊆ j(I)` of `M` is in `j(μ)` if and only if `j(B) ⊆ A` for some `B ∈ μ`. The set `A` is
represented by a function `f` on a condition `q` with `f(x) ∈ μ` for `x ∈ q`, and `B` is the
intersection of the sets `f(x)`. -/
theorem mem_j_iff_subset (hP : ℙ.P ∈ Vs κ) (hκ : IsOrd κ) (hμ : IsCM κ I μ) {d : (J.uf hℙ).Ult}
    (hd : d ⊆ (J.uf hℙ).j I) : d ∈ (J.uf hℙ).j μ ↔ ∃ B, B ∈ μ ∧ (J.uf hℙ).j B ⊆ d := by
  let K := J.uf hℙ
  constructor
  · intro h1
    obtain ⟨f, rfl⟩ := K.cls_surjective d
    obtain ⟨q, hq, hqf, hqU, h2⟩ := TowerUF.cls_mem.1 h1
    have h3 : ∀ x, x ∈ q → f.ev x ∈ μ := fun x hx => by
      have := h2 x hx; rwa [K.cst_ev μ hqU hx] at this
    have hev : DT fun c : Fin 1 → V => f.ev (c 0) := f.ev_def (.var 0)
    let Z : V := sep I fun y => ∀ x, x ∈ q → y ∈ app (lam q f.ev) x
    have hZ : Z ∈ μ := hμ.inter q (lam q f.ev) (isTrans_Vs hκ _ hP _ (J.mem_P hq)) fun x hx => by
      rw [app_lam hx hev]; exact h3 x hx
    refine ⟨Z, hZ, ?_⟩
    obtain ⟨q', hq', hq'q, hq'Z⟩ := K.dir _ _ hq (K.cst Z).dm_mem
    refine (up_cls_iff (P := fun _ c => ∀ y, y ∈ c 0 → y ∈ c 1) (by prove_up) K ![K.cst Z, f]).2
      ⟨q', hq', fun j => ?_, fun x hx => ?_⟩
    · fin_cases j
      · exact hq'Z
      · exact hq'q.trans hqf
    · intro y hy
      change y ∈ (K.cst Z).ev x at hy
      change y ∈ f.ev x
      rw [K.cst_ev Z hq'Z hx] at hy
      have h4 := ((mem_sep).1 hy).2 _ (hq'q.2 x hx)
      rwa [app_lam (hq'q.2 x hx) hev, f.ev_inter hqf] at h4
  · rintro ⟨B, hB, h1⟩
    exact (up_j_iff (P := fun _ c => ∀ A D, A ∈ c 1 → A ⊆ D → D ⊆ c 0 → D ∈ c 1) (by prove_up) K
      ![I, μ]).2 (fun A D => hμ.up A D) (K.j B) d
        ((up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) K ![B, μ]).2 hB) h1 hd

/-- A set `A ⊆ j(I)` of `M` is in `j(μ)` if and only if `j(u) ∈ A` for `μ`-almost all `u`. -/
theorem mem_j_iff_ae (hP : ℙ.P ∈ Vs κ) (hκ : IsOrd κ) (hμ : IsCM κ I μ) (hμ' : IsUltOn I μ)
    {d : (J.uf hℙ).Ult} (hd : d ⊆ (J.uf hℙ).j I) :
    d ∈ (J.uf hℙ).j μ ↔ ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → (J.uf hℙ).j u ∈ d := by
  let K := J.uf hℙ
  have hj : ∀ {x y : V}, K.j x ∈ K.j y ↔ x ∈ y := fun {x y} =>
    up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) K ![x, y]
  rw [mem_j_iff_subset hP hκ hμ hd]
  constructor
  · rintro ⟨B, hB, h1⟩
    exact ⟨B, hB, fun u hu => h1 _ (hj.2 hu)⟩
  · rintro ⟨B, hB, h1⟩
    by_contra hcon
    have h2 : d ∉ K.j μ := fun h => hcon ((mem_j_iff_subset hP hκ hμ hd).1 h)
    have h3 : K.j I \ d ∈ K.j μ := by
      refine ((up_j_iff (P := fun _ c => ∀ A, A ⊆ c 0 → A ∈ c 1 ∨ c 0 \ A ∈ c 1) (by prove_up) K
        ![I, μ]).2 (fun A hA => hμ'.dich A hA) d hd).resolve_left h2
    obtain ⟨B', hB', h4⟩ :=
      (mem_j_iff_subset hP hκ hμ fun z hz => (mem_sdiff.1 hz).1).1 h3
    obtain ⟨u, hu⟩ : ∃ u, u ∈ B ∩ B' := by
      by_contra hno
      exact hμ'.ne (eq_empty_iff.2 (fun z hz => hno ⟨z, hz⟩) ▸ hμ'.inter _ _ hB hB')
    obtain ⟨hu1, hu2⟩ := mem_inter.1 hu
    exact (mem_sdiff.1 (h4 _ (hj.2 hu2))).2 (h1 u hu1)

/-- A property holds `j(μ)`-almost everywhere in `M` if and only if it holds of `j(u)` for `μ`-almost
all `u`. -/
theorem sep_mem_j_iff (hP : ℙ.P ∈ Vs κ) (hκ : IsOrd κ) (hμ : IsCM κ I μ) (hμ' : IsUltOn I μ)
    {P : (J.uf hℙ).Ult → Prop}
    (hPd : DP fun c : Fin 1 → (J.uf hℙ).Ult => P (c 0) := by prove_def) :
    sep ((J.uf hℙ).j I) P ∈ (J.uf hℙ).j μ ↔
      ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → P ((J.uf hℙ).j u) := by
  rw [mem_j_iff_ae hP hκ hμ hμ' fun z hz => ((mem_sep).1 hz).1]
  refine exists_congr fun B => and_congr_right fun hB => forall_congr' fun u =>
    imp_congr_right fun hu => ?_
  rw [mem_sep]
  exact and_iff_right ((up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (J.uf hℙ) ![u, I]).2
    (hμ.sub B hB u hu))

/-- The claim in the proof of Lemma 5.5 (`lem:5.5-claim`): a function `f : I → M` of `V[J]` agrees
on a set `B ∈ μ` with `u ↦ h(j(u))` for a function `h ∈ M`. The value `f(u)` is represented by a
function `f_u`. The sequence `⟨f_u⟩` and the domains of the functions are first replaced, on a set
`B ∈ μ`, by a sequence of `V` and by one condition `a ∈ J`. Then `h` is represented by the function
`X ↦ ⟨f_u(X) : u ∈ I⟩` on `a`. -/
theorem exists_eq_app_j (hπ : J.IsCollapse hℙ π) (hP : ℙ.P ∈ Vs κ) (hκ : IsLim κ)
    (hμ : IsCM κ I μ) (hμ' : IsUltOn I μ) {f : J.Ext}
    (hM : ∀ u, u ∈ I → ∃ d, π d = app f (J.chkEmb u)) :
    ∃ h B, B ∈ μ ∧ IsFn h ((J.uf hℙ).j I) ∧
      ∀ u, u ∈ B → app f (J.chkEmb u) = π (app h ((J.uf hℙ).j u)) := by
  let i := J.chkEmb
  let e := hπ.emb
  let K := J.uf hℙ
  -- the values have representatives in one set
  obtain ⟨β, hβ, hfβ⟩ : ∃ β, IsOrd β ∧ ∀ x, x ∈ i I → app f x ∈ Vs β :=
    ⟨succ (rk (repl (i I) (app f))), (isOrd_rk _).succ, fun x hx =>
      (mem_Vs (isOrd_rk _).succ).2 (mem_succ.2 (.inl (rk_mem (mem_repl_of_mem hx))))⟩
  obtain ⟨d, rfl⟩ := hπ.exists_eq_of_isOrd β hβ
  obtain ⟨f₀, hf₀⟩ := K.cls_surjective (Vs d)
  obtain ⟨l, -, hlim, hf₀l, -⟩ : ∃ l g : V, IsLim l ∧ f₀.val ∈ Vs l ∧ IsAlg (Vs l) g f₀.val :=
    exists_isAlg_mem f₀.val
  let S : V := fnS ℙ.P (Vs l)
  obtain ⟨c, hc⟩ := hπ.amenable S
  obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun x φ => φ ∈ i S ∧ dom φ ∈ J.gen ∧ opair φ (app f x) ∈ c)
      (i I) fun x hx => by
    obtain ⟨u, hu, rfl⟩ := i.mem_map.1 hx
    obtain ⟨a, ha⟩ := hM u hu
    obtain ⟨f₁, rfl⟩ := K.cls_surjective a
    have h1 : K.cls f₁ ∈ K.cls f₀ := by
      have h2 := (mem_Vs hβ).1 (hfβ _ hx)
      rw [show app f (i u) = _ from ha.symm, ← hπ.emb_apply, ← e.map_rk, e.mem_iff] at h2
      rw [hf₀]; exact (mem_Vs (e.isOrd_iff.1 hβ)).2 h2
    obtain ⟨f₂, h2, h3⟩ :=
      Generic.exists_fnS_of_mem (isTrans_Vs hlim.1) ⟨∅, ord_mem_Vs hlim (empty_mem_lim hlim)⟩
        (Generic.mem_fnS_of f₀ hlim hf₀l) h1
    exact ⟨i f₂.val, i.mem_iff.2 h2, Generic.dom_mem_gen.2 f₂.dm_mem,
      (hc f₂ h2 _).2 (by rw [show app f (i u) = _ from ha.symm, h3])⟩
  -- the sequence of the representatives belongs to `V`
  obtain ⟨Z, F₀, hZ, hF₀⟩ := J.exists_mem_agree_on hκ hP hμ (f := F) fun u hu => by
    obtain ⟨φ, -, h1⟩ := i.mem_map.1 (hF' (i u) (i.mem_iff.2 hu)).1
    exact ⟨φ, h1⟩
  have hZI := hμ.sub Z hZ
  have hF₀' : ∀ u, u ∈ Z → app F₀ u ∈ S ∧ dom (app F₀ u) ∈ J ∧
      ∀ φ : K.Fnc, φ.val = app F₀ u → app f (i u) = π (K.cls φ) := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := hF' (i u) (i.mem_iff.2 (hZI u hu))
    rw [hF₀ u hu] at h1 h2 h3
    exact ⟨i.mem_iff.1 h1, Generic.dom_mem_gen.1 h2, fun φ hφ =>
      (hc φ (hφ ▸ i.mem_iff.1 h1) _).1 (hφ ▸ h3)⟩
  -- one condition is the domain of almost all of them
  obtain ⟨a, haP, hB⟩ := hμ.union ℙ.P (lam ℙ.P fun a => sep Z fun u => dom (app F₀ u) = a) hP
    (fun a ha u hu => by rw [app_lam ha] at hu; exact hZI u ((mem_sep).1 hu).1)
    (hμ.up _ _ hZ (fun u hu => (mem_sep).2 ⟨hZI u hu, _, J.mem_P (hF₀' u hu).2.1, by
      rw [app_lam (J.mem_P (hF₀' u hu).2.1)]; exact (mem_sep).2 ⟨hu, rfl⟩⟩)
      fun u hu => ((mem_sep).1 hu).1)
  rw [app_lam haP] at hB
  let B : V := sep Z fun u => dom (app F₀ u) = a
  have hBu : ∀ u, u ∈ B → u ∈ Z ∧ dom (app F₀ u) = a := fun u hu => (mem_sep).1 hu
  have haJ : a ∈ J := by
    obtain ⟨u, hu⟩ : ∃ u, u ∈ B := by
      by_contra hno
      exact hμ'.ne (eq_empty_iff.2 (fun z hz => hno ⟨z, hz⟩) ▸ hB)
    exact (hBu u hu).2 ▸ (hF₀' u (hBu u hu).1).2.1
  let G : V → V := fun x => lam I fun u => app (app F₀ u) x
  let m : K.Fnc := ⟨lam a G, a, haJ, isFn_lam a⟩
  have hmd : m.dm = a := (isFn_lam a).dom_eq
  have hmv : ∀ {c x : V}, Pr c a → x ∈ c → m.ev x = G (x ∩ sUnion a) := fun {c x} hc hx => by
    change app (lam a G) (x ∩ sUnion m.dm) = _
    rw [hmd]; exact app_lam (hc.2 x hx)
  have hm1 : IsFn (K.cls m) (K.j I) :=
    (up_cls_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) K ![m, K.cst I]).2 (by
      obtain ⟨q, hq, h1, h2⟩ := K.dir _ _ haJ (K.cst I).dm_mem
      refine ⟨q, hq, fun j => ?_, fun x hx => ?_⟩
      · fin_cases j
        · change Pr q m.dm; rw [hmd]; exact h1
        · exact h2
      · change IsFn (m.ev x) ((K.cst I).ev x)
        rw [hmv h1 hx, K.cst_ev I h2 hx]; exact isFn_lam _)
  refine ⟨K.cls m, B, hB, hm1, fun u hu => ?_⟩
  obtain ⟨huZ, hda⟩ := hBu u hu
  obtain ⟨hφS, hφJ, hφ⟩ := hF₀' u huZ
  let φ : K.Fnc := J.toFnc hℙ hφS hφJ
  rw [show app f (i u) = _ from hφ φ rfl]
  refine congrArg π ?_
  refine ((up_cls_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) K
      ![m, K.cst u, φ]).2 ?_).symm
  obtain ⟨q, hq, hqa, hqf⟩ := K.exists_common ![m, K.cst u, φ] a haJ
  refine ⟨q, hq, hqf, fun x hx => ?_⟩
  change app (m.ev x) ((K.cst u).ev x) = φ.ev x
  rw [K.cst_ev u (hqf 1) hx, hmv hqa hx, show app (G (x ∩ sUnion a)) u = _ from app_lam (hZI u huZ)]
  change _ = app (app F₀ u) (x ∩ sUnion (dom (app F₀ u)))
  rw [hda]

/-- The function `u ↦ h(j(u))` on `I` belongs to `V[J]`, for `h ∈ M`. -/
theorem exists_app_j (hπ : J.IsCollapse hℙ π) (I : V) (h : (J.uf hℙ).Ult) : ∃ f : J.Ext,
    IsFn f (J.chkEmb I) ∧ ∀ u, u ∈ I → app f (J.chkEmb u) = π (app h ((J.uf hℙ).j u)) := by
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap I
  refine ⟨lam (J.chkEmb I) fun x => app (π h) (app c x), isFn_lam _, fun u hu => ?_⟩
  rw [show app (lam (J.chkEmb I) fun x => app (π h) (app c x)) (J.chkEmb u) = _ from
    app_lam (J.chkEmb.mem_iff.2 hu), hc u hu]
  exact (hπ.emb.map_app _ _).symm

/-- A property of `V[J]` holds `μ*`-almost everywhere if and only if it holds at `μ`-almost all
`u`. -/
theorem sep_mem_ustar_iff (G : Generic ℙ) (hμ : IsUltOn I μ) {P : G.Ext → Prop}
    (hPd : DP fun c : Fin 1 → G.Ext => P (c 0) := by prove_def) :
    sep (G.chkEmb I) P ∈ ustar (G.chkEmb I) (G.chkEmb μ) ↔
      ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → P (G.chkEmb u) := by
  rw [mem_ustar_chk]
  refine (and_iff_right fun z hz => ((mem_sep).1 hz).1).trans (exists_congr fun B =>
    and_congr_right fun hB => ?_)
  constructor
  · intro h u hu
    exact ((mem_sep).1 (h _ (G.chkEmb.mem_iff.2 hu))).2
  · intro h x hx
    obtain ⟨u, hu, rfl⟩ := G.chkEmb.mem_map.1 hx
    exact (mem_sep).2 ⟨G.chkEmb.mem_iff.2 (hμ.sub B hB u hu), h u hu⟩

/-- The functions `f` and `g` of `V[J]` are equal `μ*`-almost everywhere if and only if the functions
`h` and `h'` of `M` with `f(u) = h(j(u))` and `g(u) = h'(j(u))` for almost all `u` are equal
`j(μ)`-almost everywhere. -/
theorem eqU_ustar_iff (hπ : J.IsCollapse hℙ π) (hP : ℙ.P ∈ Vs κ) (hκ : IsOrd κ) (hμ : IsCM κ I μ)
    (hμ' : IsUltOn I μ) {f g : J.Ext} {h h' : (J.uf hℙ).Ult}
    (hf : ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (J.chkEmb u) = π (app h ((J.uf hℙ).j u)))
    (hg : ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app g (J.chkEmb u) = π (app h' ((J.uf hℙ).j u))) :
    EqU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f g ↔
      EqU ((J.uf hℙ).j I) ((J.uf hℙ).j μ) h h' := by
  obtain ⟨B₁, hB₁, h1⟩ := hf
  obtain ⟨B₂, hB₂, h2⟩ := hg
  rw [EqU, EqU, sep_mem_ustar_iff J hμ', sep_mem_j_iff hP hκ hμ hμ']
  have h3 := hμ'.inter _ _ hB₁ hB₂
  constructor
  · rintro ⟨B, hB, h4⟩
    refine ⟨_, hμ'.inter _ _ hB h3, fun u hu => ?_⟩
    obtain ⟨u0, hu'⟩ := mem_inter.1 hu
    obtain ⟨u1, u2⟩ := mem_inter.1 hu'
    exact hπ.emb.inj ((h1 u u1).symm.trans ((h4 u u0).trans (h2 u u2)))
  · rintro ⟨B, hB, h4⟩
    refine ⟨_, hμ'.inter _ _ hB h3, fun u hu => ?_⟩
    obtain ⟨u0, hu'⟩ := mem_inter.1 hu
    obtain ⟨u1, u2⟩ := mem_inter.1 hu'
    rw [h1 u u1, h2 u u2, h4 u u0]

/-- The version of `eqU_ustar_iff` for membership. -/
theorem memU_ustar_iff (hπ : J.IsCollapse hℙ π) (hP : ℙ.P ∈ Vs κ) (hκ : IsOrd κ) (hμ : IsCM κ I μ)
    (hμ' : IsUltOn I μ) {f g : J.Ext} {h h' : (J.uf hℙ).Ult}
    (hf : ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app f (J.chkEmb u) = π (app h ((J.uf hℙ).j u)))
    (hg : ∃ B, B ∈ μ ∧ ∀ u, u ∈ B → app g (J.chkEmb u) = π (app h' ((J.uf hℙ).j u))) :
    MemU (J.chkEmb I) (ustar (J.chkEmb I) (J.chkEmb μ)) f g ↔
      MemU ((J.uf hℙ).j I) ((J.uf hℙ).j μ) h h' := by
  obtain ⟨B₁, hB₁, h1⟩ := hf
  obtain ⟨B₂, hB₂, h2⟩ := hg
  rw [MemU, MemU, sep_mem_ustar_iff J hμ', sep_mem_j_iff hP hκ hμ hμ']
  have h3 := hμ'.inter _ _ hB₁ hB₂
  constructor
  · rintro ⟨B, hB, h4⟩
    refine ⟨_, hμ'.inter _ _ hB h3, fun u hu => ?_⟩
    obtain ⟨u0, hu'⟩ := mem_inter.1 hu
    obtain ⟨u1, u2⟩ := mem_inter.1 hu'
    have := h4 u u0
    rwa [h1 u u1, h2 u u2, hπ.mem_iff] at this
  · rintro ⟨B, hB, h4⟩
    refine ⟨_, hμ'.inter _ _ hB h3, fun u hu => ?_⟩
    obtain ⟨u0, hu'⟩ := mem_inter.1 hu
    obtain ⟨u1, u2⟩ := mem_inter.1 hu'
    rw [h1 u u1, h2 u u2, hπ.mem_iff]
    exact h4 u u0

/-- The image of an ultrafilter is an ultrafilter of the generic ultrapower. -/
theorem isUltOn_j (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) (hμ : IsUltOn I μ) :
    IsUltOn ((J.uf hℙ).j I) ((J.uf hℙ).j μ) :=
  (up_j_iff (P := fun _ c => IsUltOn (c 0) (c 1)) (by simp only [isUltOn_iff]; prove_up) (J.uf hℙ)
    ![I, μ]).2 hμ

/-- The generic embedding commutes with the application of functions. -/
theorem j_app (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) (p u : V) :
    (J.uf hℙ).j (app p u) = app ((J.uf hℙ).j p) ((J.uf hℙ).j u) :=
  (up_j_iff (P := fun _ c => c 2 = app (c 0) (c 1)) (by prove_up) (J.uf hℙ) ![p, u, app p u]).2 rfl

theorem isFunc_j (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) {p X Y : V} (h : IsFunc p X Y) :
    IsFunc ((J.uf hℙ).j p) ((J.uf hℙ).j X) ((J.uf hℙ).j Y) :=
  (up_j_iff (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) (J.uf hℙ) ![p, X, Y]).2 h

theorem j_mem_iff (J : Generic ℙ) (hℙ : SetModel.IsTower δ ℙ) {x y : V} :
    (J.uf hℙ).j x ∈ (J.uf hℙ).j y ↔ x ∈ y :=
  up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (J.uf hℙ) ![x, y]

end Tower

end DerivedModel
