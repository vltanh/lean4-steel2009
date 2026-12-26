module

public import DerivedModel.Section7.Lemma7_4Compare
public import DerivedModel.Section7.ReflectionHomogeneity
public import DerivedModel.Section8.Remark8_4SLimitDefs
public import DerivedModel.Section8.Theorem8_1Level

/-!
# `HomSym l G` for different generic filters

Let `κ < l` be limits of Woodin cardinals. The set `HomSym l G` for a generic filter `G` on
`Col(ω, <κ)` consists of the sets `p[T] ∩ ℝ*_κ` for the trees `T` of the models `V[G ↾ α]`, `α < κ`,
that are `l`-absolutely complemented there. The properties of this set in `L(HomSym l G)` do not
depend on `G`, and they are the same for `V` and for a small extension of `V`.

* `exists_swG_stage`: `V[swG G]` and `V[G]` are isomorphic over `V`, and the isomorphism maps the
  sets of `V[swG G ↾ β]` to the sets of `V[G ↾ β]`, for all `β`.
* `map_homSym_of_stage`: such an isomorphism maps `ℝ*` to `ℝ*` and `HomSym l` to `HomSym l`.
* `Decided.eq_HomSym`: the relation `G.val η = HomSym l G` is decided by conditions.
* `homSym_generic_iff`, `relP_homSym_iff`: homogeneity.
* `SymPair.homSym`: two filters with the same sets in their models have the same `HomSym l`.
* `relP_homSym_ext`: the truth in `L(HomSym l G)` is the same for `V` and for a small extension
  `V[g]`.

The proofs are those for `Hom*` in Section 7 (`exists_swG_equiv`, `Decided.eq_Homstar`,
`SymPair.homstar`), with separate bounds for the stages and for the complements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {κ l α s : V}

/-! ### Homogeneity of the collapse -/

omit [Countable V] in
/-- **The isomorphism of the extensions by `swG G` and by `G`**, and the models `V[G ↾ β]`. -/
theorem exists_swG_stage (hκ : IsOrd κ) (G : Generic (levyCol κ)) (hs : IsInvol s) :
    ∃ E : (swG G α hs).Ext ≃[L] G.Ext, (∀ x, E ((swG G α hs).chkEmb x) = G.chkEmb x) ∧
      ∀ β, IsOrd β → β ⊆ κ → ∀ y, InExt G.chkEmb (gRestr G β) (E y) ↔
        InExt (swG G α hs).chkEmb (gRestr (swG G α hs) β) y := by
  let H : Generic (levyCol κ) := swG G α hs
  let f : V := lam (colP κ) (swC α s)
  have happ : ∀ (M : Generic (levyCol κ)) {p}, p ∈ colP κ →
      app (M.chkEmb f) (M.chkEmb p) = M.chkEmb (swC α s p) := fun M p hp => by
    rw [← M.chkEmb.map_app, app_lam hp]
  have hsw : ∀ {p}, p ∈ colP κ → swC α s (swC α s p) = p := fun hp => swC_swC hs (colP_subset' hp)
  have hHG : ∀ {p}, p ∈ G → swC α s p ∈ H := fun {p} hp =>
    ⟨swC_mem_colP hs (G.mem_P hp), by rw [hsw (G.mem_P hp)]; exact hp⟩
  have hx : IsImg G.chkEmb H (repl G.gen (app (G.chkEmb f))) := fun u => by
    rw [mem_repl]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨_, hHG hp, happ G (G.mem_P hp)⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, G.mem_gen.2 ⟨_, hq.2, rfl⟩, by
        change _ = app _ (G.chkEmb (swC α s q))
        rw [happ G (swC_mem_colP hs hq.1), hsw hq.1]⟩
  let e : EndEmb H.Ext G.Ext := IsImg.emb hx
  have hchk : ∀ x, e (H.chkEmb x) = G.chkEmb x := fun x => IsImg.emb_chk hx x
  have hmem : ∀ {β}, β ⊆ κ → ∀ u, u ∈ e (gRestr H β) ↔ ∃ q, q ∈ H ∧ q ∈ colP β ∧ u = G.chkEmb q := by
    intro β _ u
    rw [e.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, h1, h2, rfl⟩ := (mem_gRestr H).1 hw
      exact ⟨q, h1, h2, hchk q⟩
    · rintro ⟨q, h1, h2, rfl⟩
      exact ⟨_, (mem_gRestr H).2 ⟨q, h1, h2, rfl⟩, (hchk q).symm⟩
  -- the images of the restrictions
  have h1 : ∀ {β}, β ⊆ κ → e (gRestr H β) = repl (gRestr G β) (app (G.chkEmb f)) := fun {β} hβ => by
    refine SetModel.ext fun u => (hmem hβ u).trans (Iff.trans ?_ (mem_repl).symm)
    constructor
    · rintro ⟨q, hq, h2, rfl⟩
      exact ⟨_, (mem_gRestr G).2 ⟨_, hq.2, swC_mem_colP hs h2, rfl⟩, by
        rw [happ G (swC_mem_colP hs hq.1), hsw hq.1]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, h2, rfl⟩ := (mem_gRestr G).1 hw
      exact ⟨_, hHG hp, swC_mem_colP hs h2, happ G (G.mem_P hp)⟩
  have h2 : ∀ {β}, β ⊆ κ → e (repl (gRestr H β) (app (H.chkEmb f))) = gRestr G β := fun {β} hβ => by
    rw [e.map_repl (F' := app (G.chkEmb f)) (fun w _ => by rw [e.map_app, hchk])]
    refine SetModel.ext fun u => (mem_repl).trans (Iff.trans ?_ (mem_gRestr G).symm)
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, hq, h2, rfl⟩ := (hmem hβ w).1 hw
      exact ⟨_, hq.2, swC_mem_colP hs h2, happ G hq.1⟩
    · rintro ⟨p, hp, h2, rfl⟩
      exact ⟨_, (hmem hβ _).2 ⟨_, hHG hp, swC_mem_colP hs h2, rfl⟩, by
        rw [happ G (swC_mem_colP hs (G.mem_P hp)), hsw (G.mem_P hp)]⟩
  -- the extensions by the restrictions
  have h3 : ∀ {β}, IsOrd β → β ⊆ κ → ∀ u : G.Ext, InExt G.chkEmb (gRestr G β) u ↔
      ∃ y, InExt H.chkEmb (gRestr H β) y ∧ e y = u := fun {β} hβ hβl u => by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨ev (repl (gRestr H β) (app (H.chkEmb f))) (H.chkEmb a),
        inExt_trans hβ hβl (inExt_repl_gRestr hβ hβl H f) ⟨a, rfl⟩, by rw [e.map_ev, h2 hβl, hchk]⟩
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      rw [e.map_ev, hchk]
      exact inExt_trans hβ hβl (h1 hβl ▸ inExt_repl_gRestr hβ hβl G f) ⟨a, rfl⟩
  have hsurj : ∀ u : G.Ext, ∃ y, e y = u := fun u => by
    obtain ⟨a, rfl⟩ := G.val_surjective u
    obtain ⟨y, -, hy⟩ := (h3 hκ (Subset.refl _) (G.val a)).1 ⟨a, by rw [gRestr_self, G.ev_gen]⟩
    exact ⟨y, hy⟩
  have h3' : ∀ {β}, IsOrd β → β ⊆ κ → ∀ y : H.Ext,
      InExt G.chkEmb (gRestr G β) (e y) ↔ InExt H.chkEmb (gRestr H β) y := fun hβ hβl y =>
    (h3 hβ hβl _).trans ⟨fun ⟨y', h, h'⟩ => e.inj h' ▸ h, fun h => ⟨y, h, rfl⟩⟩
  exact ⟨equivOfMem (Equiv.ofBijective e ⟨e.inj, hsurj⟩) fun _ _ => e.mem_iff, hchk, fun β hβ hβl y => h3' hβ hβl y⟩

/-- An isomorphism over `V` of the extensions by two filters on `Col(ω, <κ)` that respects the
models `V[G ↾ β]` maps `ℝ*` to `ℝ*` and `HomSym l` to `HomSym l`. -/
theorem map_homSym_of_stage (hκ : IsOrd κ) {H G : Generic (levyCol κ)} (E : H.Ext ≃[L] G.Ext)
    (hchk : ∀ x, E (H.chkEmb x) = G.chkEmb x) (hst : ∀ β, IsOrd β → β ⊆ κ → ∀ y,
      InExt G.chkEmb (gRestr G β) (E y) ↔ InExt H.chkEmb (gRestr H β) y) (l : V) :
    E (Rstar H) = Rstar G ∧ E (HomSym l H) = HomSym l G := by
  let e : EndEmb H.Ext G.Ext := equivEmb E
  have hR : e (Rstar H) = Rstar G := by
    refine SetModel.ext fun u => ?_
    obtain ⟨y, rfl⟩ := E.surjective u
    change e y ∈ _ ↔ e y ∈ _
    rw [e.mem_iff, mem_Rstar hκ, mem_Rstar hκ, e.mem_Rl_iff]
    exact and_congr_right fun _ => exists_congr fun β => and_congr_right fun hβ =>
      (hst β (hκ.mem hβ) (hκ.1 _ hβ) y).symm
  refine ⟨hR, SetModel.ext fun u => ?_⟩
  obtain ⟨y, rfl⟩ := E.surjective u
  change e y ∈ e _ ↔ e y ∈ _
  rw [e.mem_iff, mem_homSym hκ, mem_homSym hκ]
  refine exists_congr fun β => and_congr_right fun hβ => ?_
  have hβO := hκ.mem hβ
  have hβl := hκ.1 _ hβ
  -- the two extensions by the restrictions are isomorphic
  have key : ∀ (K : Generic (levyCol β)) (h : IsRestr H K) (K₁ : Generic (levyCol β))
      (h' : IsRestr G K₁), ∃ i : K.Ext ≃[L] K₁.Ext, (∀ x, h'.emb (i x) = e (h.emb x)) ∧
        (∀ x, i (K.chkEmb x) = K₁.chkEmb x) := fun K h K₁ h' => by
    obtain ⟨i, hi⟩ := exists_equiv_of_range (e.comp h.emb) h'.emb fun u => by
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := (IsImg.inExt_iff h').1 ((hst β hβO hβl _).2 ((IsImg.inExt_iff h).2 ⟨a, rfl⟩))
        exact ⟨b, hb.symm⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨y, hy⟩ := E.surjective (h'.emb b)
        obtain ⟨a, rfl⟩ := (IsImg.inExt_iff h).1 ((hst β hβO hβl y).1 (hy ▸ (IsImg.inExt_iff h').2 ⟨b, rfl⟩))
        exact ⟨a, hy⟩
    refine ⟨i, hi, fun x => h'.emb.inj ?_⟩
    rw [hi, EndEmb.comp_apply]
    exact (congrArg e (IsImg.emb_chk h x)).trans ((hchk x).trans (IsImg.emb_chk h' x).symm)
  have hproj : ∀ T Y : H.Ext, e (proj T Y) = proj (e T) (e Y) := fun T Y =>
    (UP.iff_equiv (P := fun _ (c : Fin 3 → _) => c 0 = proj (c 1) (c 2)) (by prove_up) E ![proj T Y, T, Y]).2 rfl
  have hom : ∀ (K K₁ : Generic (levyCol β)) (i : K.Ext ≃[L] K₁.Ext), i (omega : K.Ext) = omega :=
    fun _ _ i => (equivEmb i).map_omega
  constructor
  · rintro ⟨K, h, Y, T, h4, h5⟩
    obtain ⟨K₁, h'⟩ := exists_isRestr G hβO hβl
    obtain ⟨i, hi, hi'⟩ := key K h K₁ h'
    refine ⟨K₁, h', i Y, i T, ?_, ?_⟩
    · have := (IsAbsCompl.equiv i).2 h4
      rwa [hi', hom K K₁ i] at this
    · rw [hi, hi, ← hproj, ← hR, ← e.map_inter, ← h5]
  · rintro ⟨K₁, h', Y, T, h4, h5⟩
    obtain ⟨K, h⟩ := exists_isRestr H hβO hβl
    obtain ⟨i, hi, hi'⟩ := key K h K₁ h'
    obtain ⟨Y, rfl⟩ := i.surjective Y
    obtain ⟨T, rfl⟩ := i.surjective T
    refine ⟨K, h, Y, T, (IsAbsCompl.equiv i).1 ?_, e.inj ?_⟩
    · rwa [hi', hom K K₁ i]
    · rw [h5, hi, hi, ← hproj, ← hR, ← e.map_inter]

/-- The relation `G.val η = HomSym l G` is decided by conditions. -/
theorem Decided.eq_HomSym {n : ℕ} (hκ : IsOrd κ) (l : V) {f : (Fin n → V) → V} (hf : DT f) :
    Decided (levyCol κ) fun G c => G.val (f c) = HomSym l G := by
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  have h1 : UP.{u} fun M (c : Fin 2 → M) => c 0 ∈ c 1 := by prove_up
  have h3 : UP.{u} fun M (c : Fin 6 → M) => c 0 =
      proj (ev (c 1 ∩ c 2) (c 3)) (ev (c 1 ∩ c 2) (c 4)) ∩ c 5 := by prove_up
  have hQ : Decided (levyCol κ) fun G (c : Fin n → V) => ∀ σ, G.val σ ∈ G.val (f c) ↔
      ∃ α, α ∈ κ ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧ ∃ t y ρ,
        Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧ G.val ρ = Rstar G ∧ G.val σ =
          proj (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk t)))
            (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk y))) ∩ G.val ρ := by
    refine .all (.iff ?_ (.ex (.and (.dp ?_) (.ex (.and (.mem ?_) (.and (.dp ?_)
      (.ex (.ex (.ex (.and (.dp ?_) (.and (.eq_Rstar hκ ?_) ?_)))))))))))
    · exact .up h1 (t := ![_, _]) fun i => by fin_cases i; exacts [.var _, hf.comp_init]
    · prove_def
    · exact .var _
    · prove_def
    · refine DP.forces χ (by prove_def) (by prove_def) (by prove_def) fun i => ?_
      fin_cases i <;> prove_def
    · exact .var _
    · refine .up h3 (t := ![_, _, _, _, _, _]) fun i => ?_
      fin_cases i
      · exact .var (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
      · exact .const _
      · exact .chk (.colP (.var (Fin.last _).castSucc.castSucc.castSucc.castSucc))
      · exact .chk (.var (Fin.last _).castSucc.castSucc)
      · exact .chk (.var (Fin.last _).castSucc)
      · exact .var _
  refine hQ.congr fun G c => ?_
  have key : ∀ A : G.Ext, A ∈ HomSym l G ↔ ∃ α, α ∈ κ ∧ ∃ p, p ∈ G ∧ p ∈ colP α ∧ ∃ t y ρ,
        Forces (colP α) (colR α) χ p ![chk l, chk omega, y, t] ∧ G.val ρ = Rstar G ∧ A =
          proj (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk t)))
            (ev (G.val (genN (colP κ)) ∩ G.val (chk (colP α))) (G.val (chk y))) ∩ G.val ρ := fun A => by
    rw [mem_homSym hκ, isHomSym_iff hκ hχ]
    refine exists_congr fun α => and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun t => exists_congr fun y => ?_
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨ρ, hρ⟩ := G.val_surjective (Rstar G)
      exact ⟨ρ, h1, hρ, by rw [hρ]; exact h2⟩
    · rintro ⟨ρ, h1, hρ, h2⟩
      exact ⟨h1, by rw [hρ] at h2; exact h2⟩
  constructor
  · intro h σ
    rw [h, key]
  · intro h
    refine SetModel.ext fun x => ?_
    obtain ⟨σ, rfl⟩ := G.val_surjective x
    rw [h, key]

/-- **Homogeneity.** The truth in `V[G]` about `ℝ*`, `HomSym l G` and elements of `V` does not
depend on the generic filter `G`. -/
theorem homSym_generic_iff (hκ : IsOrd κ) {Q : ∀ A : ZModel.{u}, (Fin 4 → A) → Prop} (hQ : UP.{u} Q) (l w a : V)
    (H H' : Generic (levyCol κ)) : Q ⟨H.Ext⟩ ![H.chkEmb w, H.chkEmb a, Rstar H, HomSym l H] ↔
      Q ⟨H'.Ext⟩ ![H'.chkEmb w, H'.chkEmb a, Rstar H', HomSym l H'] := by
  have h1 : Decided (levyCol κ) fun G (_ : Fin 0 → V) => ∃ ρ η, G.val ρ = Rstar G ∧ G.val η = HomSym l G ∧
      Q ⟨G.Ext⟩ ![G.val (chk w), G.val (chk a), G.val ρ, G.val η] := by
    refine .ex (.ex (.and (.eq_Rstar hκ (.var (Fin.last _).castSucc)) (.and (.eq_HomSym hκ l (.var _)) ?_)))
    refine (Decided.up (ℙ := levyCol κ) (n := 2) hQ (t := ![fun _ => chk w, fun _ => chk a, fun c => c 0, fun c => c 1])
      fun i => ?_).congr fun G c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
    fin_cases i
    exacts [.const _, .const _, .var 0, .var 1]
  obtain ⟨S, -, h2⟩ := h1
  have h3 : ∀ G : Generic (levyCol κ), Q ⟨G.Ext⟩ ![G.chkEmb w, G.chkEmb a, Rstar G, HomSym l G] ↔
      ∃ p, p ∈ G ∧ S ![] p := fun G => by
    refine Iff.trans ?_ (h2 G ![])
    constructor
    · intro h
      obtain ⟨ρ, hρ⟩ := G.val_surjective (Rstar G)
      obtain ⟨η, hη⟩ := G.val_surjective (HomSym l G)
      exact ⟨ρ, η, hρ, hη, by rw [hρ, hη]; exact h⟩
    · rintro ⟨ρ, η, hρ, hη, h⟩
      rw [hρ, hη] at h; exact h
  have key : ∀ G G' : Generic (levyCol κ), Q ⟨G.Ext⟩ ![G.chkEmb w, G.chkEmb a, Rstar G, HomSym l G] →
      Q ⟨G'.Ext⟩ ![G'.chkEmb w, G'.chkEmb a, Rstar G', HomSym l G'] := fun G G' h => by
    obtain ⟨p, hp, h4⟩ := (h3 G).1 h
    -- a swap moves `p` into the filter `G'`
    have h5 : p ∩ colS ∅ ∈ G' := by
      obtain ⟨q, hq⟩ := G'.exists_mem
      rw [eq_empty_of_mem_colP (inter_colS_mem (G.mem_P hp) ∅)]
      exact G'.up hq (le_colR.2 ⟨G'.mem_P hq, empty_mem_colP _, fun _ h => (notMem_empty _ h).elim⟩)
    obtain ⟨s, hs, h6⟩ := exists_swap_mem isOrd_empty G' (G.mem_P hp) h5
    obtain ⟨E, hE, hst⟩ := exists_swG_stage (α := ∅) hκ G' hs
    obtain ⟨hR, hH⟩ := map_homSym_of_stage hκ E hE hst l
    refine (iff_of_eq ?_).1 ((UP.iff_equiv hQ E _).2 ((h3 (swG G' ∅ hs)).2 ⟨p, h6, h4⟩))
    congr 1; ext i
    fin_cases i
    exacts [hE _, hE _, hR, hH]
  exact ⟨key H H', key H' H⟩

/-- **Homogeneity for `L(HomSym l G)`.** The truth in `L(HomSym l G)` about `HomSym l G`, a set
`p[T] ∩ ℝ*` with a tree of `V` and an element of `V` does not depend on the generic filter `G`. -/
theorem relP_homSym_iff (hκ : IsLim κ) (l T Y r : V) {Φ : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hΦ : UP Φ)
    (H H' : Generic (levyCol κ)) :
    relP (InL (HomSym l H)) Φ ![HomSym l H, proj (H.chkEmb T) (H.chkEmb Y) ∩ Rstar H, H.chkEmb r] ↔
      relP (InL (HomSym l H')) Φ ![HomSym l H', proj (H'.chkEmb T) (H'.chkEmb Y) ∩ Rstar H', H'.chkEmb r] := by
  have hQ : UP.{u} fun _ (c : Fin 4 → _) => relP (InL (c 3)) Φ ![c 3, proj (pfst (c 0)) (psnd (c 0)) ∩ c 2, c 1] := by
    refine UP.relP_InL hΦ (.var 3) fun i => ?_
    fin_cases i
    · exact .var 3
    · change UT fun _ (c : Fin 4 → _) => proj (pfst (c 0)) (psnd (c 0)) ∩ c 2
      prove_up
    · exact .var 1
  have h1 := homSym_generic_iff hκ.1 hQ l (opair T Y) r H H'
  have h2 : ∀ G : Generic (levyCol κ), proj (pfst (G.chkEmb (opair T Y))) (psnd (G.chkEmb (opair T Y))) =
      proj (G.chkEmb T) (G.chkEmb Y) := fun G => by rw [G.chkEmb.map_opair, pfst_opair, psnd_opair]
  change relP (InL (HomSym l H)) Φ ![_, proj (pfst (H.chkEmb (opair T Y))) (psnd (H.chkEmb (opair T Y))) ∩ _, _] ↔
    relP (InL (HomSym l H')) Φ ![_, proj (pfst (H'.chkEmb (opair T Y))) (psnd (H'.chkEmb (opair T Y))) ∩ _, _] at h1
  rwa [h2, h2] at h1

/-! ### Small extensions -/

/-- A set of size less than `κ` has size less than every ordinal above `κ`. -/
theorem sizeLt_of_mem_bound {V : Type u} [L.Structure V] [IsZF V] {κ l x : V} (hl : IsOrd l) (hκ : κ ∈ l)
    (h : SizeLt x κ) : SizeLt x l := let ⟨α, hα, h1⟩ := h; ⟨α, hl.trans hα hκ, h1⟩

section Pair

variable {ℙ : ForcingNotion V}

/-- The image of the set `p[T] ∩ ℝ*` of `HomSym l H` in an outer model. -/
theorem map_homSym {V U : Type u} [L.Structure V] [Countable V] [IsZFC V] [L.Structure U] [IsZF U] {κ β l : V}
    {H : Generic (levyCol κ)} (e : EndEmb H.Ext U) {K : Generic (levyCol β)} (hK : IsRestr H K) {Y T : K.Ext}
    (hT : IsAbsCompl (K.chkEmb l) omega Y T) : e (proj (hK.emb T) (hK.emb Y) ∩ Rstar H) =
      projM (e (hK.emb T)) omega (e (hK.emb Y)) ∩ e (Rstar H) := by
  obtain ⟨_, _, h1⟩ := hT
  have h2 := hK.emb.isTr h1.left
  rw [hK.emb.map_omega] at h2
  rw [← projM_omega]
  exact map_projM_inter e h2 _

/-- **The filters have the same `HomSym l`.** A tree of `V[H ↾ α]` belongs to some `V[g][J ↾ β]`,
and it remains `l`-absolutely complemented there, because both models are small extensions of `V[g]`
for `α` large enough. -/
theorem SymPair.homSym {U : Type u} [L.Structure U] [IsZF U] {g : Generic ℙ} {H : Generic (levyCol κ)}
    {J : Generic (levyCol (g.chkEmb κ))} {e₁ : EndEmb H.Ext U} {e₂ : EndEmb J.Ext U} (h : SymPair e₁ e₂)
    (hκ : IsLimWoodin κ) (hl : IsLimWoodin l) (hκl : κ ∈ l) (hℙ : SizeLt ℙ.P κ) :
    e₁ (HomSym l H) = e₂ (HomSym (g.chkEmb l) J) := by
  have hκO := hκ.1.1
  have hκg := hκ.ext hℙ g
  have hlO := hl.1.1
  have hlg := hl.ext (sizeLt_of_mem_bound hlO hκl hℙ) g
  have h0 : ∅ ∈ κ := empty_mem_lim hκ.1
  have hκl' : g.chkEmb κ ∈ g.chkEmb l := g.chkEmb.mem_iff.2 hκl
  have hsm : ∀ {α}, α ∈ κ → SizeLt (levyCol α).P l := fun hα => sizeLt_of_mem_bound hlO hκl (sizeLt_levyCol hκ hα)
  have hup : ∀ {x : g.Ext}, SizeLt x (g.chkEmb κ) → SizeLt x (g.chkEmb l) := sizeLt_of_mem_bound hlg.1.1 hκl'
  have hR := h.rstar hκO
  obtain ⟨J₀, hJ₀⟩ := exists_isRestr J (g.chkEmb.isOrd_iff.2 (hκO.mem h0)) (g.chkEmb.subset_iff.2 (hκO.1 _ h0))
  -- the filter `g` belongs to the models `V[H ↾ η]` for `η` large enough
  obtain ⟨δ₀, hδ₀, -, hg⟩ := h.exists_stage_left hκO h0 h0
    ((IsImg.inExt_iff hJ₀).2 ⟨J₀.chkEmb g.gen, (hJ₀.emb_chk _).symm⟩)
  refine SetModel.ext fun u => ?_
  rw [e₁.mem_map, e₂.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨α, hα, K₀, hK₀, Y, T, hT, rfl⟩ := (mem_homSym hκO l H).1 hA
    obtain ⟨β, hβ, hαβ, hδβ, K, hK⟩ := exists_later H hκO hα hδ₀
    have hT' : IsAbsCompl (K.chkEmb l) omega (hK₀.step hK hαβ Y) (hK₀.step hK hαβ T) :=
      hT.push hl (hsm hα) (hsm hβ) _
    rw [← hK₀.emb_step hK hαβ, ← hK₀.emb_step hK hαβ Y]
    generalize hK₀.step hK hαβ T = T at hT'
    generalize hK₀.step hK hαβ Y = Y at hT'
    obtain ⟨t, ht⟩ := hg β hβ hδβ K hK
    obtain ⟨𝕋, h𝕋, J', E, -, h2⟩ := h.exists_quotient hκ hβ hK ht
    have h1 : E (J'.chkEmb (g.chkEmb l)) = K.chkEmb l := hK.emb.inj (e₁.inj (by rw [h2, hK.emb_chk, h.chk]))
    obtain ⟨T, rfl⟩ := E.surjective T
    obtain ⟨Y, rfl⟩ := E.surjective Y
    have hT₁ : IsAbsCompl (J'.chkEmb (g.chkEmb l)) omega Y T := by
      rw [← IsAbsCompl.equiv E, h1]
      rwa [show E omega = omega from (equivEmb E).map_omega]
    -- the filter `J'` belongs to some `V[g][J ↾ γ]`
    obtain ⟨γ, hγ, J₁, hJ₁, y, hy⟩ := h.exists_stage_right hκO hβ hK (E J'.gen)
    let f : EndEmb J'.Ext U := e₁.comp (hK.emb.comp (equivEmb E))
    have hf : ∀ x, f (J'.chkEmb x) = e₂ (J.chkEmb x) := h2
    have h3 : IsImg (e₂.comp J.chkEmb) J₁ (e₂ (gRestr J (g.chkEmb γ))) := isImg_comp hJ₁ e₂
    have h4 : ∀ w, IsImg.emb h3 w = e₂ (hJ₁.emb w) := emb_isImg_comp hJ₁ e₂
    have h5 : IsImg (e₂.comp J.chkEmb) J' (f J'.gen) := fun u => by
      rw [f.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨p, hp, rfl⟩ := J'.mem_gen.1 hw
        exact ⟨p, hp, hf p⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, J'.chk_mem_gen.2 hp, (hf p).symm⟩
    have h6 : ∀ w, IsImg.emb h5 w = f w := fun w => by
      obtain ⟨a, rfl⟩ := J'.val_surjective w
      rw [IsImg.emb_val, ← J'.ev_gen, f.map_ev, hf]; rfl
    have h7 : IsImg J₁.chkEmb J' y := IsImg.pull h3 (by rw [h4, hy]; exact h5)
    have h8 : ∀ w, e₂ (hJ₁.emb (IsImg.emb h7 w)) = f w := fun w =>
      ((h4 _).symm.trans (emb_emb_isImg h5 h3 h7 ((h4 _).trans hy) w)).trans (h6 w)
    have h9 := hT₁.push hlg (hup h𝕋) (hup (sizeLt_levyCol hκg (g.chkEmb.mem_iff.2 hγ))) h7
    refine ⟨_, (mem_homSym hκg.1.1 _ J).2 ⟨_, g.chkEmb.mem_iff.2 hγ, J₁, hJ₁, _, _, h9, rfl⟩, ?_⟩
    rw [map_homSym e₂ hJ₁ h9, h8, h8, map_homSym e₁ hK hT', hR]; rfl
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨γ, hγ, J₁, hJ₁, Y, T, hT, rfl⟩ := (mem_homSym hκg.1.1 _ J).1 hA
    obtain ⟨γ, hγ', rfl⟩ := g.chkEmb.mem_map.1 hγ
    obtain ⟨β, hβ, hδβ, hx⟩ := h.exists_stage_left hκO hγ' hδ₀ (x := gRestr J (g.chkEmb γ))
      ((IsImg.inExt_iff hJ₁).2 ⟨J₁.gen, hJ₁.emb_gen.symm⟩)
    obtain ⟨K, hK⟩ := exists_isRestr H (hκO.mem hβ) (hκO.1 _ hβ)
    obtain ⟨t, ht⟩ := hg β hβ hδβ K hK
    obtain ⟨x, hx⟩ := hx β hβ (Subset.refl _) K hK
    obtain ⟨𝕋, h𝕋, J', E, -, h2⟩ := h.exists_quotient hκ hβ hK ht
    have h1 : E (J'.chkEmb (g.chkEmb l)) = K.chkEmb l := hK.emb.inj (e₁.inj (by rw [h2, hK.emb_chk, h.chk]))
    obtain ⟨x, rfl⟩ := E.surjective x
    let f : EndEmb J'.Ext U := e₁.comp (hK.emb.comp (equivEmb E))
    have hf : ∀ x, f (J'.chkEmb x) = e₂ (J.chkEmb x) := h2
    have h3 : IsImg (e₂.comp J.chkEmb) J₁ (e₂ (gRestr J (g.chkEmb γ))) := isImg_comp hJ₁ e₂
    have h4 : ∀ w, IsImg.emb h3 w = e₂ (hJ₁.emb w) := emb_isImg_comp hJ₁ e₂
    have h5 : IsImg (e₂.comp J.chkEmb) J' (f J'.gen) := fun u => by
      rw [f.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨p, hp, rfl⟩ := J'.mem_gen.1 hw
        exact ⟨p, hp, hf p⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, J'.chk_mem_gen.2 hp, (hf p).symm⟩
    have h6 : ∀ w, IsImg.emb h5 w = f w := fun w => by
      obtain ⟨a, rfl⟩ := J'.val_surjective w
      rw [IsImg.emb_val, ← J'.ev_gen, f.map_ev, hf]; rfl
    have hxf : f x = e₂ (gRestr J (g.chkEmb γ)) := hx
    have h7 : IsImg J'.chkEmb J₁ x := IsImg.pull h5 (by rw [h6, hxf]; exact h3)
    have h8 : ∀ w, f (IsImg.emb h7 w) = e₂ (hJ₁.emb w) := fun w =>
      ((h6 _).symm.trans (emb_emb_isImg h3 h5 h7 ((h6 _).trans hxf) w)).trans (h4 w)
    have h9 := hT.push hlg (hup (sizeLt_levyCol hκg hγ)) (hup h𝕋) h7
    have h10 := (IsAbsCompl.equiv E).2 h9
    rw [h1, show E omega = omega from (equivEmb E).map_omega] at h10
    refine ⟨_, (mem_homSym hκO l H).2 ⟨β, hβ, K, hK, _, _, h10, rfl⟩, ?_⟩
    rw [map_homSym e₁ hK h10, map_homSym e₂ hJ₁ hT, hR, ← h8, ← h8]; rfl

/-- **Generic absoluteness of `L(HomSym l G)`.** The truth in `L(HomSym l G)` about `HomSym l G`, a
set `p[T] ∩ ℝ*` with a tree of `V` and an element of `V` is the same for the generic filters on
`Col(ω, <κ)` over `V` and over a small extension `V[g]`. -/
theorem relP_homSym_ext {g : Generic ℙ} (hκ : IsLimWoodin κ) (hl : IsLimWoodin l) (hκl : κ ∈ l) (hℙ : SizeLt ℙ.P κ)
    {Y T : V} (hT : IsAbsCompl l omega Y T) (r : V) {Φ : ∀ A : ZModel.{u}, (Fin 3 → A) → Prop} (hΦ : UP Φ)
    (H : Generic (levyCol κ)) (J : Generic (levyCol (g.chkEmb κ))) :
    relP (InL (HomSym l H)) Φ ![HomSym l H, proj (H.chkEmb T) (H.chkEmb Y) ∩ Rstar H, H.chkEmb r] ↔
      relP (InL (HomSym (g.chkEmb l) J)) Φ ![HomSym (g.chkEmb l) J,
        proj (J.chkEmb (g.chkEmb T)) (J.chkEmb (g.chkEmb Y)) ∩ Rstar J, J.chkEmb (g.chkEmb r)] := by
  obtain ⟨ℍ, K, H₀, e, h⟩ := exists_symPair hκ hℙ g J
  refine (relP_homSym_iff hκ.1 l T Y r hΦ H H₀).trans ?_
  -- the outer model has the ordinals of both extensions
  have hO₂ : ∀ β : K.Ext, IsOrd β → ∃ β', K.chkEmb β' = β := fun β hβ => K.exists_eq_chk_of_isOrd hβ
  have hO₁ : ∀ β : K.Ext, IsOrd β → ∃ β', e β' = β := fun β hβ => by
    obtain ⟨b, rfl⟩ := K.exists_eq_chk_of_isOrd hβ
    obtain ⟨b, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hβ)
    obtain ⟨b, rfl⟩ := g.exists_eq_chk_of_isOrd (J.chkEmb.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hβ))
    exact ⟨_, h.chk b⟩
  obtain ⟨Z, S, h1⟩ := hT
  have h2 : ∀ {M : Type u} [L.Structure M] [IsZFC M] (i : EndEmb V M) (e' : EndEmb M K.Ext) (R : M),
      e' (proj (i T) (i Y) ∩ R) = projM (e' (i T)) omega (e' (i Y)) ∩ e' R := fun i e' R => by
    have h3 := i.isTr h1.left
    rw [i.map_omega] at h3
    rw [← projM_omega]
    exact map_projM_inter e' h3 _
  rw [← relP_inL_iff e hO₁ hΦ, ← relP_inL_iff K.chkEmb hO₂ hΦ, h.homSym hκ hl hκl hℙ]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i
  · exact h.homSym hκ hl hκl hℙ
  · change e (proj (H₀.chkEmb T) (H₀.chkEmb Y) ∩ Rstar H₀) =
      K.chkEmb (proj ((J.chkEmb.comp g.chkEmb) T) ((J.chkEmb.comp g.chkEmb) Y) ∩ Rstar J)
    rw [h2 H₀.chkEmb e, h2 (J.chkEmb.comp g.chkEmb) K.chkEmb, h.rstar hκ.1.1, h.chk, h.chk]; rfl
  · exact h.chk r

end Pair

end DerivedModel
