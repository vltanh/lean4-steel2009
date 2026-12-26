module

public import DerivedModel.Section7.ReflectionDefinability
public import DerivedModel.Section7.Lemma7_6Homstar
public import DerivedModel.Section6.Absorption
public import SetModel.Suslin.GoodTreeDefs

/-!
# The first uncountable ordinal of a derived model

The first uncountable ordinal of the derived model at a limit `l` of Woodin cardinals is `l`
(`isOmega1_derivedM`). An ordinal below `l` is countable in some `N[G ↾ β]`, `β < l`, and there a
real codes it. This real is in `ℝ*`. Conversely, a real of `ℝ*` belongs to some `N[G ↾ β]`, and
there `l` is a limit of Woodin cardinals, so the ordinal that the real codes is below `l`.

* `EndEmb.isOmega1`: models with the same reals and the same ordinals have the same first
  uncountable ordinal.
* `IsOmega1.eq_of_equiv`: an isomorphism between an inner model that has all reals and a derived
  model sends the first uncountable ordinal to `l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

section Transfer

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

theorem _root_.SetModel.IsOmega1.eq {κ κ' : W} (h : IsOmega1 κ) (h' : IsOmega1 κ') : κ = κ' :=
  SetModel.ext fun α => (h.2 α).trans (h'.2 α).symm

/-- Models with the same reals and the same ordinals have the same first uncountable ordinal. -/
theorem _root_.SetModel.EndEmb.isOmega1 (e : EndEmb W U) (hR : e (Rl W) = Rl U)
    (hO : ∀ α : U, IsOrd α → ∃ β, e β = α) {κ : W} (h : IsOmega1 κ) : IsOmega1 (e κ) := by
  refine ⟨e.isOrd_iff.2 h.1, fun α => ⟨fun hα => ?_, fun hα => ?_⟩⟩
  · obtain ⟨β, hβ, rfl⟩ := e.mem_map.1 hα
    obtain ⟨h1, h2⟩ := (h.2 β).1 hβ
    exact ⟨e.isOrd_iff.2 h1, (e.leC_omega_iff_of_isOrd hR h1).2 h2⟩
  · obtain ⟨β, rfl⟩ := hO α hα.1
    have h1 := e.isOrd_iff.1 hα.1
    exact e.mem_iff.2 ((h.2 β).2 ⟨h1, (e.leC_omega_iff_of_isOrd hR h1).1 hα.2⟩)

end Transfer

section Derived

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {l : V}

omit [Countable V] in
/-- The limit `l` of Woodin cardinals is uncountable in the extensions by `Col(ω, <β)`, `β < l`. -/
theorem not_leC_omega_stage (hl : IsLimWoodin l) {β : V} (hβ : β ∈ l) (K : Generic (levyCol β)) :
    ¬ K.chkEmb l ≼ᶜ omega := by
  have hl' := hl.ext (sizeLt_levyCol hl hβ) K
  obtain ⟨δ, h1, h2, h3⟩ := hl'.2 _ hl'.omega_mem
  exact fun h => h3.isCard.2 _ h2 ((leC_of_subset (hl'.1.1.1 _ h1)).trans h)

/-- The first uncountable ordinal of the derived model at `l` is `l`. -/
theorem isOmega1_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    IsOmega1 (⟨G.chkEmb l, InL.ord _ (G.chkEmb.isOrd_iff.2 hl.1.1)⟩ : DerivedM G) := by
  have hlO := hl.1.1
  let e : EndEmb (DerivedM G) G.Ext := InL.emb (opair (Rstar G) (Homstar G))
  have he : ∀ x : DerivedM G, e x = (x : G.Ext) := fun _ => rfl
  refine ⟨e.isOrd_iff.1 (G.chkEmb.isOrd_iff.2 hlO), fun α => ⟨fun hα => ?_, fun ⟨hα, h1⟩ => ?_⟩⟩
  · -- an ordinal below `l`
    obtain ⟨a, ha, h1⟩ := G.chkEmb.mem_map.1 (show e α ∈ G.chkEmb l from e.mem_iff.2 hα)
    have haO := hlO.mem ha
    have hαO : IsOrd α := e.isOrd_iff.1 (h1 ▸ G.chkEmb.isOrd_iff.2 haO)
    obtain ⟨β, hβ, h2⟩ := exists_isHC_levy hl (ord_mem_Vs hl.1 ha)
    have hβ' := hl.1.2.2 _ hβ
    obtain ⟨K, h⟩ := exists_isRestr G (hlO.mem hβ') (hlO.1 _ hβ')
    have h3 := (h2 _ (hlO.mem hβ') (mem_succ.2 (.inr rfl)) K).leC
    obtain ⟨x, hx, h4⟩ := (leC_omega_iff_exists_ordCode (K.chkEmb.isOrd_iff.2 haO)).1 h3
    have h5 := (h.emb_mem_Rstar hlO hβ').2 hx
    have h6 := h.emb.ordCode h4
    rw [h.emb_chk, ← h1] at h6
    let x' : DerivedM G := ⟨h.emb x, (inL_left _ _).mem h5⟩
    exact ⟨hαO, (leC_omega_iff_exists_ordCode hαO).2 ⟨x', (mem_Rl_derivedM_iff hl.1 G x').2 h5,
      e.ordCode_iff.1 h6⟩⟩
  · -- a countable ordinal of the derived model
    obtain ⟨x, hx, h2⟩ := (leC_omega_iff_exists_ordCode hα).1 h1
    obtain ⟨β, hβ, -, K, h, y, hy, hxy⟩ := exists_common_stage G hlO (empty_mem_lim hl.1) ![(x : G.Ext)]
      fun i => by fin_cases i; exact (mem_Rl_derivedM_iff hl.1 G x).1 hx
    have hxy : e x = h.emb (y 0) := hxy 0
    have h3 := e.ordCode h2
    rw [hxy] at h3
    obtain ⟨α', h4, h5⟩ := h.emb.exists_eq_of_ordCode h3
    have h6 : IsOrd α' := h.emb.isOrd_iff.1 (h4 ▸ e.isOrd_iff.2 hα)
    have h7 : α' ≼ᶜ omega := (leC_omega_iff_exists_ordCode h6).2 ⟨_, hy 0, h5⟩
    obtain ⟨a, rfl⟩ := K.exists_eq_chk_of_isOrd h6
    have haO := K.chkEmb.isOrd_iff.1 h6
    refine e.mem_iff.1 (show e α ∈ G.chkEmb l from ?_)
    rw [h4, h.emb_chk, G.chkEmb.mem_iff]
    refine (haO.mem_or_subset hlO).resolve_right fun h8 => ?_
    exact not_leC_omega_stage hl hβ K ((K.chkEmb.leC (leC_of_subset h8)).trans h7)

/-- Let `A` be a model with an inner model `L(X)` that has all reals of `A`. An isomorphism of
`L(X)` with the derived model at `l` sends the first uncountable ordinal of `A` to `l`. -/
theorem _root_.SetModel.IsOmega1.eq_of_equiv {A : Type u} [L.Structure A] [IsZF A] {X κ : A}
    (hκ : IsOmega1 κ) (hX : InL X (Rl A)) (hl : IsLimWoodin l) (G : Generic (levyCol l))
    (F : classSub (InL X) ≃[L] DerivedM G) (x : classSub (InL X)) (hx : (x : A) = κ) :
    ((F x : DerivedM G) : G.Ext) = G.chkEmb l := by
  let e := InL.emb X
  have hR : e (Rl _) = Rl A := SetModel.ext fun z => by
    rw [e.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact e.mem_Rl_iff.2 hz
    · exact fun hz => ⟨⟨z, hX.mem hz⟩, e.mem_Rl_iff.1 hz, rfl⟩
  have h1 : IsOmega1 x := by
    have hx' : e x = κ := hx
    refine ⟨e.isOrd_iff.1 (hx' ▸ hκ.1), fun α => ?_⟩
    rw [← e.mem_iff, hx', hκ.2, e.isOrd_iff]
    exact and_congr_right fun h => e.leC_omega_iff_of_isOrd hR h
  have h2 : equivEmb F (Rl _) = Rl (DerivedM G) := SetModel.ext fun z => by
    rw [(equivEmb F).mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (equivEmb F).mem_Rl_iff.2 hz
    · obtain ⟨z, rfl⟩ := F.surjective z
      exact fun hz => ⟨z, (equivEmb F).mem_Rl_iff.1 hz, rfl⟩
  have h3 : IsOmega1 (F x) := (equivEmb F).isOmega1 h2 (fun α _ => F.surjective α) h1
  exact congrArg Subtype.val (h3.eq (isOmega1_derivedM hl G))

end Derived

end DerivedModel
