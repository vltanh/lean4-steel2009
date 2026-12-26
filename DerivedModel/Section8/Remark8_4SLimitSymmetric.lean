module

public import DerivedModel.Section7.Lemma7_4Compare
public import DerivedModel.Section7.ReflectionHomogeneity
public import DerivedModel.Section8.Theorem8_1Level

/-!
# `HomSym l G` for different generic filters

Let `κ < l` be limits of Woodin cardinals. The set `HomSym l G` for a generic filter `G` on
`Col(ω, <κ)` consists of the sets `p[T] ∩ ℝ*_κ` for the trees `T` of the models `V[G ↾ α]`, `α < κ`,
that are `l`-absolutely complemented there. The properties of this set in `L(HomSym l G)` do not
depend on `G`, and they are the same for `V` and for a small extension of `V`.

* `homSym_generic_iff`, `relP_homSym_iff`: homogeneity.
* `relP_homSym_ext`: the truth in `L(HomSym l G)` is the same for `V` and for a small extension
  `V[g]`, because two filters with the same sets in their models have the same `HomSym l`
  (`SymPair.homSym`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {κ l : V}

/-! ### Homogeneity of the collapse -/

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
    obtain ⟨E, hE, -, hst⟩ := exists_swG_stage (α := ∅) hκ G' hs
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

section Pair

variable {ℙ : ForcingNotion V}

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
  rw [← relP_inL_iff e hO₁ hΦ, ← relP_inL_iff K.chkEmb hO₂ hΦ, h.homSym hκ hl (hl.1.1.1 _ hκl) hℙ]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i
  · exact h.homSym hκ hl (hl.1.1.1 _ hκl) hℙ
  · change e (proj (H₀.chkEmb T) (H₀.chkEmb Y) ∩ Rstar H₀) =
      K.chkEmb (proj ((J.chkEmb.comp g.chkEmb) T) ((J.chkEmb.comp g.chkEmb) Y) ∩ Rstar J)
    rw [h2 H₀.chkEmb e, h2 (J.chkEmb.comp g.chkEmb) K.chkEmb, h.rstar hκ.1.1, h.chk, h.chk]; rfl
  · exact h.chk r

end Pair

end DerivedModel
