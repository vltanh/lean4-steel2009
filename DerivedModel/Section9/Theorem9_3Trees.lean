module

public import DerivedModel.Basic.Homogeneous
public import DerivedModel.Section4.Strong
public import DerivedModel.Section4.StrongIter
public import DerivedModel.Section4.StrongPairs
public import DerivedModel.Section4.WoodinSums
public import DerivedModel.Section5.Theorem5_3
public import DerivedModel.Section7.Theorem7_1Converse
public import DerivedModel.Section9.Defs
public import DerivedModel.Section9.Theorem9_3Collapse
public import SetModel.Reflection.WoodinModelTrees

/-!
# Complements for trees of `Σ²₁` sets, from strong cardinals

The parts of the proof of Theorem 9.3 of J. R. Steel, *The derived model theorem*, that concern a
ground model `V` and its small extensions. Let `l` be a limit of Woodin cardinals, and let `T` be a
tree that projects to a `Σ²₁(A)` set of the derived model in the extension by `Col(ω, <l)`
(`CollapseEq`). The file `Theorem9_3Stages` uses these parts for a tree of `V[G ↾ α]`.

* `IsAbsCompl.of_forall_mem`: the amalgamation of the `η`-absolute complements `S_η` of `T`, `η <
  l`.
* `exists_homK_eq_homLt_colOm`: one `γ < l` such that every condition of `Col(ω, η)` forces
  `Hom_γ = Hom_{<l}`.
* `exists_isImg_colOm_of_isWoodin`: a small extension is contained in an extension by `Col(ω, η)`.
* `AbsCompl.of_endEmb`: absolute complements of an inner model that agrees with the universe up to
  `δ`.
* `StrongAt.exists_witness`: for a real of `V[K]` in `p[J(T)]` there is a witness in `Hom_{<l}` of
  `V[K]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Amalgamation

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l X Y T : V}

/-- **Amalgamation of the complements of one tree.** Let `l` be a limit ordinal, and let `T` have an
`η`-absolute complement `S_η` for each `η < l`. Then the sum of the trees `S_η` is an `l`-absolute
complement of `T`. -/
theorem IsAbsCompl.of_forall_mem (hl : IsLim l) (h : ∀ η, η ∈ l → IsAbsCompl η X Y T) : IsAbsCompl l X Y T := by
  have h2 : succ (succ ∅) ∈ l := hl.2.2 _ (hl.2.2 _ (empty_mem_lim hl))
  have h1 : ∀ κ : V, SizeLt (upair ∅ ∅) (κ ∪ succ (succ ∅)) := fun κ =>
    ⟨succ ∅, mem_union.2 (.inr (mem_succ.2 (.inr rfl))), leC_of_subset fun z hz => by
      rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)⟩
  obtain ⟨q, -, hq⟩ := exists_fn (R := fun κ q => AbsCompl (κ ∪ succ (succ ∅)) X Y (pfst q) T (psnd q)) l
    fun κ hκ => by
      obtain ⟨Z, S, h3⟩ := h _ (hl.1.union_mem hκ h2)
      exact ⟨opair Z S, by simpa using h3⟩
  let W : V := bigU l fun κ => pfst (app q κ)
  let Q : V := lam l fun κ => psnd (app q κ)
  have h3 : ∀ κ, κ ∈ l → AbsCompl (κ ∪ succ (succ ∅)) X Y W T (app Q κ) := fun κ hκ => by
    rw [show app Q κ = psnd (app q κ) from app_lam (F := fun κ => psnd (app q κ)) hκ]
    exact (hq κ hκ).enlarge (Subset.refl _) fun z hz => (mem_bigU).2 ⟨κ, hκ, hz⟩
  have hT := (h3 _ h2).left
  have hS : IsTr X (prod l W) (sumT X W l Q) := isTr_sumT fun κ hκ => (h3 κ hκ).right
  have h4 : ∀ x, x ∈ projM T X Y → x ∉ projM (sumT X W l Q) X (prod l W) := fun x hx hx' => by
    obtain ⟨κ, hκ, hx'⟩ := mem_projM_sumT (fun κ hκ => (h3 κ hκ).right) hx'
    rw [(h3 κ hκ).ground (h1 κ)] at hx
    exact (mem_sdiff.1 hx).2 hx'
  refine ⟨_, _, hT, hS, fun ℙ hℙ G => SetModel.ext fun x => ⟨fun hx => mem_sdiff.2
    ⟨projM_subset _ hx, projM_disjoint_ext hT hS h4 G x hx⟩, fun hx => ?_⟩⟩
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  obtain ⟨α, hα, hℙα⟩ := hℙ
  have hκ := hl.2.2 α hα
  rw [(h3 _ hκ).generic ℙ ⟨α, mem_union.2 (.inl (mem_succ.2 (.inr rfl))), hℙα⟩ G]
  exact mem_sdiff.2 ⟨hx, fun h7 => hx' (mem_projM_map_sumT G.chkEmb (h3 _ hκ).right hκ h7)⟩

end Amalgamation

section Collapse

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l η : V}

omit [Countable V] in
theorem IsLimWoodin.sizeLt_of_mem_Vs {l X : V} (hl : IsLimWoodin l) (hX : X ∈ Vs l) : SizeLt X l := by
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hX
  obtain ⟨α, hα, h2⟩ := IsBeth.sizeLt_Vs (IsLimWoodin.isBeth hl) hξ
  exact ⟨α, hα, (leC_of_subset h1).trans h2⟩

/-- **The choice of `γ` in the proof of Theorem 9.3.** Let `l` be a limit of Woodin cardinals and
let `η < l`. There is a `γ < l` such that every condition of `Col(ω, η)` forces `Hom_γ = Hom_{<l}`.
One extension has such a `γ` by Theorem 3.7, and `Col(ω, η)` is homogeneous. -/
theorem exists_homK_eq_homLt_colOm (hl : IsLimWoodin l) (hη : η ∈ l) : ∃ γ, γ ∈ l ∧ ∀ H : Generic (colOm η),
    HomK (H.chkEmb γ) omega = HomLt (H.chkEmb l) omega := by
  obtain ⟨H₀, -⟩ := exists_generic (colOm η) (colOm η).isPoset.1.choose_spec
  have hP : (colOm η).P ∈ Vs l := omP_mem_Vs hl.1 hl.omega_mem hη
  obtain ⟨γ, hγ, h0⟩ := theorem3_7 (hl.ext (hl.sizeLt_of_mem_Vs hP) H₀)
  obtain ⟨γ, hγl, rfl⟩ := H₀.chkEmb.mem_map.1 hγ
  refine ⟨γ, hγl, fun H => ?_⟩
  by_contra h1
  have hU : UP.{u} fun _ (c : Fin 2 → _) => HomK (c 0) omega = HomLt (c 1) omega := by prove_up
  obtain ⟨p, hp, h2⟩ := hU.not.exists_forced H ![chk γ, chk l] h1
  obtain ⟨H', e, hp', he⟩ := isHomogP_colOm η H₀ p (H.mem_P hp)
  refine h2 H' hp' ((UP.iff_equiv hU e ![H'.chkEmb γ, H'.chkEmb l]).1 ?_)
  change HomK (e (H'.chkEmb γ)) omega = HomLt (e (H'.chkEmb l)) omega
  rw [he, he]; exact h0

/-- **Small extensions are absorbed by a collapse.** Let `η` be a Woodin cardinal. Every generic
filter on a poset in `V_η` belongs to an extension by `Col(ω, η)`. -/
theorem exists_isImg_colOm_of_isWoodin (hη : IsWoodin η) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs η) (G : Generic ℙ) :
    ∃ (H : Generic (colOm η)) (s : H.Ext), IsImg H.chkEmb G s := by
  have hlim : IsLim η := hη.1.1.1
  refine exists_isImg_of_dense (fun p hp => ?_) G
  obtain ⟨H, -⟩ := exists_generic (colOm η) (colOm η).isPoset.1.choose_spec
  have hc : ∀ x, x ∈ Vs η → H.chkEmb x ≼ᶜ omega := fun x hx => by
    obtain ⟨α, hα, h5⟩ := sizeLt_of_mem_Vs hlim hη.1.Vs_leC hx
    exact (H.chkEmb.leC (h5.trans (leC_of_subset (hlim.1.1 _ hα)))).trans (countable_of_colOm H)
  obtain ⟨s, hps, hs⟩ := exists_genIn (P := H.chkEmb ℙ.P) (R := H.chkEmb ℙ.R)
    (𝒟 := H.chkEmb (power ℙ.P)) (q := H.chkEmb p) (H.chkEmb.isPoset_iff.2 ℙ.isPoset)
    (hc _ hP) (hc _ (power_mem_Vs hlim hP)) (H.chkEmb.mem_iff.2 hp)
  obtain ⟨G', hG'⟩ := H.chkEmb.genIn_iff.1 hs
  exact ⟨H, G', s, (IsImg.mem_iff (e := H.chkEmb) hG').1 hps, hG'⟩

end Collapse

section Transfer

/-- **Absolute complements in a larger model.** Let `A` be an inner model of `B` that contains the
sets of `V_δ` of `B`, for a limit ordinal `δ`. Trees of `A` that are `l`-absolute complements in
`A`, where `δ ⊆ l`, are `δ`-absolute complements in `B`: a filter that is generic over `B` is
generic over `A`, and the reals of its extension of `B` have names in `V_δ`. -/
theorem AbsCompl.of_endEmb {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B] [Countable B]
    (e : EndEmb A B) {δ : B} (hδ : IsLim δ) (hω : omega ∈ δ) (hcov : ∀ x, x ∈ Vs δ → ∃ a, e a = x) {l : A}
    (hl : δ ⊆ e l) {Y Z T U : A} (h : AbsCompl l omega Y Z T U) : AbsCompl δ omega (e Y) (e Z) (e T) (e U) := by
  have hT := e.isTr h.left
  have hU := e.isTr h.right
  rw [e.map_omega] at hT hU
  refine ⟨hT, hU, fun ℙ ⟨α, hα, hℙ⟩ G => ?_⟩
  obtain ⟨ℚ, H, E, h1, h2, h3⟩ := exists_small_copy hℙ G
  have hαV := ord_mem_Vs hδ hα
  have hQ : ℚ.P ∈ Vs δ := isTrans_mem_Vs hδ h1 hαV
  obtain ⟨ℚ, rfl⟩ := Generic.exists_mapF e ℚ (hcov _ hQ)
    (hcov _ (isTrans_mem_Vs hδ h2 (prod_mem_Vs hδ hαV hαV)))
  obtain ⟨F, -, hF⟩ := H.exists_pullExt e
  have hs : SizeLt ℚ.P l := by
    obtain ⟨α, hα', rfl⟩ := e.mem_map.1 (hl _ hα)
    exact ⟨α, hα', leC_of_subset (e.subset_iff.1 h1)⟩
  have h4 := h.generic ℚ hs (H.pull e)
  let i := equivEmb E
  have h5 : ∀ a, i (F ((H.pull e).chkEmb a)) = G.chkEmb (e a) := fun a => by rw [hF]; exact h3 _
  refine SetModel.ext fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, i y = x := E.surjective x
  by_cases hy : IsFunc y omega omega
  · obtain ⟨z, rfl⟩ := H.exists_eq_pullExt e hF hδ hcov hQ
      (prod_mem_Vs hδ (ord_mem_Vs hδ hω) (ord_mem_Vs hδ hω))
      (by rw [H.chkEmb.map_prod, H.chkEmb.map_omega]; exact hy.1)
    have h6 : ∀ {T Y : A}, IsTr omega Y T → (i (F z) ∈ projM (G.chkEmb (e T)) omega (G.chkEmb (e Y)) ↔
        z ∈ projM ((H.pull e).chkEmb T) omega ((H.pull e).chkEmb Y)) := fun {T Y} hT => by
      have hT' : IsTreeOn ((H.pull e).chkEmb T) ((H.pull e).chkEmb Y) := (H.pull e).chkEmb.isTreeOn hT
      rw [projM_omega, projM_omega, ← h5, ← h5, i.mem_proj_iff (F.isTreeOn hT'), F.mem_proj_iff hT']
    rw [(H.pull e).chkEmb.map_omega] at h4
    rw [G.chkEmb.map_omega, h6 h.left, mem_sdiff, h6 h.right, h4, mem_sdiff, mem_funcs, mem_funcs,
      i.isReal_iff, F.isReal_iff]
  · have hx : ¬ IsFunc (i y) omega omega := fun h => hy (i.isReal_iff.1 h)
    rw [G.chkEmb.map_omega]
    exact iff_of_false (fun h => hx (mem_projM.1 h).1) fun h => hx (mem_funcs.1 (mem_sdiff.1 h).1)

/-- Elementary embeddings preserve absolute complements. -/
theorem IsAbsCompl.map {V W : Type u} [L.Structure V] [Countable V] [IsZF V] [L.Structure W] [Countable W]
    [IsZF W] (J : V ↪ₑ[L] W) {l Y S : V} (h : IsAbsCompl l omega Y S) : IsAbsCompl (J l) omega (J Y) (J S) := by
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  have hω : J omega = omega :=
    (UP.map_iff (P := fun _ (c : Fin 1 → _) => c 0 = omega) (by prove_up) J ![omega]).2 rfl
  have h1 := (J.map_boundedFormula χ Empty.elim ![l, omega, Y, S]).2 ((hχ V _).1 h)
  rw [← hω]
  refine (hχ W ![J l, J omega, J Y, J S]).2 ?_
  convert h1 using 1
  funext i; fin_cases i <;> rfl

end Transfer

section Main

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V]

/-- **The witness in `V[K]`**, from the proof of Theorem 9.3. Let `J : V → W` witness that `κ` is
`δ`-strong, `κ < δ < l`, and let the trees `T` and `S` satisfy the statement about the collapse up
to `l`, where `S` is `l`-absolutely complemented. Let `V[K]` be an extension by a forcing notion in
`V_δ` in which `Hom_{γ₀} = Hom_{<l}`, and let `δ₀ < δ₁ < δ` be Woodin cardinals above `γ₀`, where
`δ₀` is greater than the size of the forcing notion. For a real `x` of `V[K]` in `p[J(T)]` there is
a `B ∈ Hom_{<l}` of `V[K]` with `(HC, ∈, p[S], B) ⊨ φ[x]`.

As `J` is elementary, `W` satisfies the statement about the collapse up to `J(l)` for `J(T)` and
`J(S)`, and so does `W[K]`. By Lemma 7.4 in `W[K]` there is a `B ∈ Hom_{<J(l)}` with
`(HC, ∈, p[J(S)], B) ⊨ φ[x]` in `W[K]`. The models `W[K]` and `V[K]` agree up to `δ`, so `B` is
`δ`-universally Baire in `V[K]`. By the two Woodin cardinals `B` is in `Hom_{γ₀} = Hom_{<l}` of
`V[K]`. In `V[K]` the trees `J(S)` and `S` have the same projection.

Departure from the paper: the paper takes the collapse up to `λ` over `M[g][h]`, which presupposes
`j(λ) = λ`. Here the collapse over `W[K]` is the one up to `J(l)`. The set `B` is then in
`Hom_{<J(l)}` of `W[K]`, and `δ < J(l)` is enough. -/
theorem StrongAt.exists_witness {W : Type u} [L.Structure W] [IsZFC W] {i : EndEmb W V} {J : V ↪ₑ[L] W}
    {φ : (LP 2).BoundedFormula Empty 1} {l κ δ Y S γ T : V} (hs : StrongAt κ δ i J) (hl : IsLimWoodin l)
    (hδ : IsWoodin δ) (hκδ : κ ∈ δ) (hδl : δ ∈ l) (hS : IsAbsCompl l omega Y S) (hT : IsTreeOn T γ)
    (h : CollapseEq φ l Y S γ T) {ℙ : ForcingNotion V} (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) (K : Generic ℙ)
    {γ₀ δ₀ δ₁ : V} (hγ₀ : HomK (K.chkEmb γ₀) omega = HomLt (K.chkEmb l) omega) (hδ₀ : IsWoodin δ₀)
    (hγδ : γ₀ ∈ δ₀) (hPδ : SizeLt ℙ.P δ₀) (hδ₁ : IsWoodin δ₁) (hδδ : δ₀ ∈ δ₁) (hδδ' : δ₁ ∈ δ) {x : K.Ext}
    (hx : x ∈ proj (K.chkEmb (i (J T))) (K.chkEmb (i (J γ)))) :
    ∃ B, B ∈ HomLt (K.chkEmb l) omega ∧ HCSatR ![proj (K.chkEmb S) (K.chkEmb Y), B] φ ![x] := by
  have : Countable W := Function.Injective.countable (f := i) fun a b h => i.eq_iff.1 h
  have hlim : IsLim δ := hδ.1.1.1
  have hlO : IsOrd l := hl.1.1
  have hω : omega ∈ δ := hδ.1.2.1
  have hsub : Vs δ ⊆ Vs l := Vs_mono hlim.1 hlO (hlO.1 _ hδl)
  have hPl := hl.sizeLt_of_mem_Vs (hsub _ hP)
  obtain ⟨Z, U, hSU⟩ := id hS
  obtain ⟨ℙ, rfl⟩ := Generic.exists_mapF i ℙ (hs.sub _ hP) (hs.sub _ hR)
  obtain ⟨E, hE1, hE⟩ := K.exists_pullExt i
  -- the models `W[K]` and `V[K]` agree up to `δ`
  have hcov : ∀ x, x ∈ Vs (K.chkEmb δ) → ∃ a, E a = x := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := K.exists_name_of_isReg hδ.1.1 hP hx
    obtain ⟨w, rfl⟩ := hs.sub c hc
    exact ⟨_, hE1 w⟩
  have hlimK : IsLim (K.chkEmb δ) := K.chkEmb.isLim_iff.2 hlim
  have hωK : omega ∈ K.chkEmb δ := by rw [← K.chkEmb.map_omega]; exact K.chkEmb.mem_iff.2 hω
  have hRl : ∀ r, r ∈ Rl K.Ext → ∃ a, E a = r := fun r hr => hcov r
    (isTrans_mem_Vs hlimK (mem_Rl.1 hr).1 (prod_mem_Vs hlimK (ord_mem_Vs hlimK hωK) (ord_mem_Vs hlimK hωK)))
  obtain ⟨x, rfl⟩ := hRl x (mem_Rl.2 (mem_proj.1 hx).1)
  have hxR : x ∈ Rl (K.pull i).Ext := E.mem_Rl_iff.1 (mem_Rl.2 (mem_proj.1 hx).1)
  have hTJ : IsTreeOn (J T) (J γ) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![T, γ]).2 hT
  have hSJ : IsTreeOn (J S) (J Y) :=
    (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) J ![S, Y]).2 hSU.left
  rw [← hE, ← hE, E.mem_proj_iff ((K.pull i).chkEmb.isTreeOn hTJ)] at hx
  -- the statement about the collapse over `W[K]`, and Lemma 7.4 in this model
  have hlJ : IsLimWoodin (J l) := (UP.map_iff (P := fun _ c => IsLimWoodin (c 0)) (by prove_up) J ![l]).2 hl
  have hPJ : SizeLt ℙ.P (J l) := hlJ.sizeLt_of_mem_Vs (Vs_mono hs.isOrd_J hlJ.1.1
    (hlJ.1.1.1 _ ((emb_mem_iff J).2 (hlO.trans hκδ hδl))) _ (hs.mem_VsJ hP))
  have hSK := (hS.map J).ext hlJ hPJ (K.pull i)
  rw [(K.pull i).chkEmb.map_omega] at hSK
  obtain ⟨B, hB, hφ⟩ := (((h.map J hlO).ext hlJ hSJ hTJ hPJ (K.pull i)).mem_proj_iff (hlJ.ext hPJ (K.pull i)) hSK
    ((K.pull i).chkEmb.isTreeOn hTJ) hxR).1 hx
  rw [homLt_eq_uBk (hlJ.ext hPJ (K.pull i))] at hB
  obtain ⟨YB, TB, ⟨ZB, UB, hBt⟩, rfl⟩ := mem_UBk.1 hB
  -- `B` is in `Hom_{<l}` of `V[K]`
  have h1 : AbsCompl (K.chkEmb δ) omega (E YB) (E ZB) (E TB) (E UB) := by
    refine hBt.of_endEmb E hlimK hωK hcov ?_
    rw [hE, K.chkEmb.subset_iff]
    refine (i.isOrd_iff.2 hlJ.1.1).1 _ ?_
    exact (i.isOrd_iff.2 hlJ.1.1).trans hs.l_mem (i.mem_iff.2 ((emb_mem_iff J).2 (hlO.trans hκδ hδl)))
  have hPδ₁ : SizeLt (i.mapF ℙ).P δ₁ := let ⟨α, hα, h2⟩ := hPδ; ⟨α, hδ₁.1.1.1.1.trans hα hδδ, h2⟩
  have hδ₁K := hδ₁.chkEmb hPδ₁ K
  obtain ⟨δ', hδ', hδ'δ⟩ := Leftmost.exists_isPlus hδ₁K.1
  have hPδ' : SizeLt (i.mapF ℙ).P δ := let ⟨α, hα, h2⟩ := hPδ₁; ⟨α, hlim.1.trans hα hδδ', h2⟩
  have h2 : projM (E TB) omega (E YB) ∈ HomLt (K.chkEmb l) omega :=
    mem_homLt_of_isUBk hγ₀ (hδ₀.chkEmb hPδ K) (K.chkEmb.mem_iff.2 hγδ) hδ₁K (K.chkEmb.mem_iff.2 hδδ) hδ'
      ⟨_, _, ⟨_, _, h1.mono (hlimK.1.1 _ (hδ'δ _ (hδ.chkEmb hPδ' K).1 (K.chkEmb.mem_iff.2 hδδ')))⟩, rfl⟩
  -- the satisfaction in `V[K]`
  refine ⟨_, h2, ?_⟩
  refine (hcSatR_iff_of_emb E hRl (fun y => ?_) (fun y => ?_) φ hxR).1 hφ
  · have h3 := hSU.generic (i.mapF ℙ) hPl K
    rw [K.chkEmb.map_omega] at h3
    rw [← hs.mem_proj_J_iff hlim hω K hP hR (hSU.mono (hlO.1 _ (hlO.trans hκδ hδl))) h3, ← hE, ← hE,
      E.mem_proj_iff ((K.pull i).chkEmb.isTreeOn hSJ)]
  · exact E.mem_proj_iff hBt.left

end Main

end DerivedModel
