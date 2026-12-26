module

public import DerivedModel.Section7.ReflectionDecided
public import DerivedModel.Section7.ReflectionSwaps

/-!
# Truth in `V[G]` about `ℝ*`, `Hom*` and elements of `V[G ↾ α]`

Let `G` be a generic filter on `Col(ω, <l)` and `α < l`. The Levy collapse is homogeneous, so a statement
that is true in `V[G]` about `ℝ*`, `Hom*` and elements of `V[G ↾ α]` is decided by the conditions in
`G ↾ α`.

* `exists_decided_gRestr`: the statement is true if and only if a definable relation of `V` holds between
  the names of the elements and a condition in `G ↾ α`.
* `exists_sep_stage`: hence such statements define subsets of the sets of `V[G ↾ α]` that belong to
  `V[G ↾ α]`.
* `generic_iff`: for elements of `V`, the truth does not depend on `G`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V}

/-- **Homogeneity.** A statement about `ℝ*`, `Hom*` and two elements of `V[G ↾ α]` that is true in `V[G]`
is decided by a condition in `G ↾ α`. -/
theorem exists_decided_gRestr (hl : IsOrd l) (hα : α ∈ l) {Q : ∀ A : ZModel.{u}, (Fin 4 → A) → Prop}
    (hQ : UP.{u} Q) : ∃ S : V → V → V → Prop, (DP fun c : Fin 3 → V => S (c 0) (c 1) (c 2)) ∧
      ∀ (G : Generic (levyCol l)) (w a : V), Q ⟨G.Ext⟩ ![ev (gRestr G α) (G.chkEmb w),
        ev (gRestr G α) (G.chkEmb a), Rstar G, Homstar G] ↔ ∃ q, q ∈ G ∧ q ∈ colP α ∧ S w a q := by
  have hαO := hl.mem hα
  have hαl := hl.1 _ hα
  -- the statement is decided by the conditions in `G`
  have hQ' : UP.{u} fun A (c : Fin 6 → A) =>
      Q A ![ev (c 0 ∩ c 1) (c 2), ev (c 0 ∩ c 1) (c 3), c 4, c 5] := by
    refine hQ.subst fun i => ?_
    fin_cases i <;> prove_up
  have h1 : Decided (levyCol l) fun G (c : Fin 2 → V) => ∃ ρ η, G.val ρ = Rstar G ∧
      G.val η = Homstar G ∧ Q ⟨G.Ext⟩ ![ev (G.val (genN (colP l)) ∩ G.val (chk (colP α)))
        (G.val (chk (c 0))), ev (G.val (genN (colP l)) ∩ G.val (chk (colP α))) (G.val (chk (c 1))),
        G.val ρ, G.val η] := by
    refine .ex (.ex (.and (.eq_Rstar hl ?_) (.and (.eq_Homstar hl ?_) ?_)))
    · exact .var (Fin.last _).castSucc
    · exact .var _
    · refine .up hQ' (t := ![_, _, _, _, _, _]) fun i => ?_
      fin_cases i
      · exact .const _
      · exact .const _
      · exact .chk (.var 0)
      · exact .chk (.var 1)
      · exact .var (Fin.last _).castSucc
      · exact .var _
  obtain ⟨S₀, hS₀, h2⟩ := h1
  have h3 : ∀ (G : Generic (levyCol l)) (w a : V), Q ⟨G.Ext⟩ ![ev (gRestr G α) (G.chkEmb w),
      ev (gRestr G α) (G.chkEmb a), Rstar G, Homstar G] ↔ ∃ p, p ∈ G ∧ S₀ ![w, a] p := fun G w a => by
    refine Iff.trans ?_ (h2 G ![w, a])
    constructor
    · intro h
      obtain ⟨ρ, hρ⟩ := G.val_surjective (Rstar G)
      obtain ⟨η, hη⟩ := G.val_surjective (Homstar G)
      exact ⟨ρ, η, hρ, hη, by rw [hρ, hη]; exact h⟩
    · rintro ⟨ρ, η, hρ, hη, h⟩
      rw [hρ, hη] at h; exact h
  have hS₁ : DP fun c : Fin 3 → V => S₀ ![c 0, c 1] (c 2) :=
    hS₀.congr fun c => iff_of_eq (congrArg₂ S₀ (funext fun i => by fin_cases i <;> rfl) rfl)
  refine ⟨fun w a q => ∃ p, p ∈ colP l ∧ p ∩ colS α = q ∧ S₀ ![w, a] p, ?_, fun G w a => ?_⟩
  · have hS₂ : ∀ {m : ℕ} {f g h : (Fin m → V) → V}, DT f → DT g → DT h →
        DP fun c => S₀ ![f c, g c] (h c) := fun hf hg hh => DP.comp₃ (P := fun a b c => S₀ ![a, b] c) hS₁ hf hg hh
    prove_def
  · rw [h3]
    constructor
    · rintro ⟨p, hp, h4⟩
      have hpP : p ∈ colP l := G.mem_P hp
      have h5 := inter_colS_mem hpP α
      exact ⟨_, G.up hp (le_colR.2 ⟨hpP, colP_mono hαl _ h5, fun z hz => (mem_inter.1 hz).1⟩), h5, p,
        hpP, rfl, h4⟩
    · rintro ⟨q, hq, -, p, hp, rfl, h4⟩
      obtain ⟨s, hs, h5⟩ := exists_swap_mem hαO G hp hq
      obtain ⟨E, hE, hEα, hR, hH⟩ := exists_swG_equiv hl hαl G hs
      have h6 := (h3 (swG G α hs) w a).2 ⟨p, h5, h4⟩
      have h7 := (UP.iff_equiv hQ E _).2 h6
      refine (h3 G w a).1 ((iff_of_eq ?_).1 h7)
      congr 1; ext i
      have hev : ∀ x y, E (ev x y) = ev (E x) (E y) := (equivEmb E).map_ev
      fin_cases i
      · exact (hev _ _).trans (by rw [hEα, hE]; rfl)
      · exact (hev _ _).trans (by rw [hEα, hE]; rfl)
      · exact hR
      · exact hH

/-- **Subsets of sets of `V[G ↾ α]`.** A statement about `ℝ*`, `Hom*` and an element of `V[G ↾ α]` that is
interpreted in `V[G]` defines a subset of each set of `V[G ↾ α]` that belongs to `V[G ↾ α]`. -/
theorem exists_sep_stage (hl : IsOrd l) (hα : α ∈ l) {G : Generic (levyCol l)}
    {K : Generic (levyCol α)} (h : IsRestr G K) {Q : ∀ A : ZModel.{u}, (Fin 4 → A) → Prop}
    (hQ : UP.{u} Q) (b a : K.Ext) : ∃ d : K.Ext, ∀ w, w ∈ d ↔ w ∈ b ∧
      Q ⟨G.Ext⟩ ![h.emb w, h.emb a, Rstar G, Homstar G] := by
  obtain ⟨S, hS, h1⟩ := exists_decided_gRestr hl hα hQ
  obtain ⟨a, rfl⟩ := K.val_surjective a
  refine exists_set_of_forced K b (S := fun w q => S w a q) ?_ fun σ _ => ?_
  · exact DP.comp₃ hS (.var 0) (.const a) (.var 1)
  · rw [h.emb_val, h.emb_val, h1]
    exact exists_congr fun q => by rw [h.mem_iff, and_assoc]

/-- **The truth about elements of `V` does not depend on the generic filter.** -/
theorem generic_iff (hl : IsLim l) (G H : Generic (levyCol l))
    {Q : ∀ A : ZModel.{u}, (Fin 4 → A) → Prop} (hQ : UP.{u} Q) (w a : V) :
    Q ⟨G.Ext⟩ ![G.chkEmb w, G.chkEmb a, Rstar G, Homstar G] ↔
      Q ⟨H.Ext⟩ ![H.chkEmb w, H.chkEmb a, Rstar H, Homstar H] := by
  have h0 : ∅ ∈ l := empty_mem_lim hl
  obtain ⟨S, -, h1⟩ := exists_decided_gRestr hl.1 h0 hQ
  have h2 : ∀ G : Generic (levyCol l), Q ⟨G.Ext⟩ ![G.chkEmb w, G.chkEmb a, Rstar G, Homstar G] ↔
      S (chk w) (chk a) ∅ := fun G => by
    have h3 := h1 G (chk w) (chk a)
    rw [G.chkEmb.map_chk, G.chkEmb.map_chk, ev_chk, ev_chk] at h3
    refine h3.trans ⟨?_, fun h => ?_⟩
    · rintro ⟨q, -, h4, h5⟩; rwa [eq_empty_of_mem_colP h4] at h5
    · obtain ⟨p, hp⟩ := G.exists_mem
      exact ⟨∅, G.up hp (le_colR.2 ⟨G.mem_P hp, empty_mem_colP _, fun _ h => (notMem_empty _ h).elim⟩),
        empty_mem_colP _, h⟩
  exact (h2 G).trans (h2 H).symm

end DerivedModel
