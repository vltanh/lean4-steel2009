module

public import DerivedModel.Section7.Lemma7_4Collapse
public import DerivedModel.Section7.Lemma7_6Homstar

/-!
# Symmetric collapses over a model and over a small extension

The proof of Lemma 7.4 of J. R. Steel, *The derived model theorem*, uses that the derived models of
`V` and of a small extension `V[g]` are the same: "of course, `ℝ*_H = ℝ*_K` for some
`Col(ω, <λ)`-generic `K` over `N[g]`".

* `SymPair g e₁ e₂`: the filters `H` over `V` and `J` over `V[g]` have the same sets in their models
  `V[H ↾ α]` and `V[g][J ↾ α]`, `α < l`, inside an outer model.
* `SymPair.rstar`, `SymPair.homSym`, `SymPair.homstar`: then `ℝ*`, `HomSym l` for a bound `l` on the forcing notions, and
  `Hom*` are the same for `H` and `J`.
* `exists_symPair`: for every `J` there is such an `H`.
* `IsRestr.exists_symPair`: for `V[g] = V[G ↾ α]` and `H = G` there is such a `J`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Pair

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {ℙ : ForcingNotion V}

/-- The filters `H` over `V` and `J` over `V[g]` have the same sets in their models `V[H ↾ α]` and
`V[g][J ↾ α]`, `α < l`, inside the outer model `U`. -/
structure SymPair {U : Type u} [L.Structure U] [IsZF U] {g : Generic ℙ} {H : Generic (levyCol l)}
    {J : Generic (levyCol (g.chkEmb l))} (e₁ : EndEmb H.Ext U) (e₂ : EndEmb J.Ext U) : Prop where
  chk : ∀ x, e₁ (H.chkEmb x) = e₂ (J.chkEmb (g.chkEmb x))
  stage : ∀ y : U, (∃ α, α ∈ l ∧ ∃ x, InExt H.chkEmb (gRestr H α) x ∧ y = e₁ x) ↔
    ∃ α, α ∈ l ∧ ∃ x, InExt J.chkEmb (gRestr J (g.chkEmb α)) x ∧ y = e₂ x

namespace SymPair

variable {U : Type u} [L.Structure U] [IsZF U] {g : Generic ℙ} {H : Generic (levyCol l)}
  {J : Generic (levyCol (g.chkEmb l))} {e₁ : EndEmb H.Ext U} {e₂ : EndEmb J.Ext U} (h : SymPair e₁ e₂)

include h

omit [Countable V] in
/-- The filters have the same `ℝ*`. -/
theorem rstar (hl : IsOrd l) : e₁ (Rstar H) = e₂ (Rstar J) := by
  refine SetModel.ext fun u => ?_
  rw [e₁.mem_map, e₂.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, α, hα, h2⟩ := (mem_Rstar hl H).1 hx
    obtain ⟨β, hβ, y, h3, h4⟩ := (h.stage _).1 ⟨α, hα, x, h2, rfl⟩
    exact ⟨y, (mem_Rstar (g.chkEmb.isOrd_iff.2 hl) J).2 ⟨e₂.mem_Rl_iff.1 (h4 ▸ e₁.mem_Rl_iff.2 h1), _,
      g.chkEmb.mem_iff.2 hβ, h3⟩, h4⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, α, hα, h2⟩ := (mem_Rstar (g.chkEmb.isOrd_iff.2 hl) J).1 hx
    obtain ⟨α, hα', rfl⟩ := g.chkEmb.mem_map.1 hα
    obtain ⟨β, hβ, y, h3, h4⟩ := (h.stage _).2 ⟨α, hα', x, h2, rfl⟩
    exact ⟨y, (mem_Rstar hl H).2 ⟨e₁.mem_Rl_iff.1 (h4 ▸ e₂.mem_Rl_iff.2 h1), _, hβ, h3⟩, h4⟩

/-- Every `V[H ↾ α]` that contains `g` is a small extension of `V[g]`. -/
theorem exists_quotient (hl : IsLimWoodin l) {β : V} (hβ : β ∈ l) {K : Generic (levyCol β)} (hK : IsRestr H K)
    {t : K.Ext} (ht : e₁ (hK.emb t) = e₂ (J.chkEmb g.gen)) :
    ∃ 𝕋 : ForcingNotion g.Ext, SizeLt 𝕋.P (g.chkEmb l) ∧ ∃ (J' : Generic 𝕋) (E : J'.Ext ≃[L] K.Ext),
      E (J'.chkEmb (g.chkEmb l)) = K.chkEmb l ∧ ∀ x, e₁ (hK.emb (E (J'.chkEmb x))) = e₂ (J.chkEmb x) := by
  have h1 : IsImg K.chkEmb g t := fun u => by
    rw [← hK.emb.mem_iff, ← e₁.mem_iff, ht, e₂.mem_map]
    constructor
    · rintro ⟨w, hw, h2⟩
      obtain ⟨w, hw', rfl⟩ := J.chkEmb.mem_map.1 hw
      obtain ⟨p, hp, rfl⟩ := g.mem_gen.1 hw'
      change _ = e₂ (J.chkEmb (g.chkEmb p)) at h2
      rw [← h.chk, ← hK.emb_chk, e₁.eq_iff, hK.emb.eq_iff] at h2
      exact ⟨p, hp, h2⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, J.chkEmb.mem_iff.2 (g.chk_mem_gen.2 hp), ?_⟩
      rw [hK.emb_chk, h.chk]; rfl
  obtain ⟨𝕋, h𝕋, J', E, h2, h3⟩ := exists_quotient_equiv h1
  obtain ⟨γ, hγ, h4⟩ := sizeLt_colP hl hβ
  refine ⟨𝕋, .of_subset h𝕋 ⟨_, g.chkEmb.mem_iff.2 hγ, g.chkEmb.leC h4⟩, J', E, h3 l, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := g.val_surjective x
  rw [h2, IsImg.emb_val, hK.emb.map_ev, e₁.map_ev, ht, hK.emb_chk, h.chk, ← e₂.map_ev, ← J.chkEmb.map_ev, g.ev_gen]

omit [Countable V] in
/-- A set of a model `V[g][J ↾ α]` belongs to all models `V[H ↾ γ]` with `γ` large enough. -/
theorem exists_stage_left (hl : IsOrd l) {β γ : V} (hβ : β ∈ l) (hγ : γ ∈ l) {x : J.Ext}
    (hx : InExt J.chkEmb (gRestr J (g.chkEmb β)) x) : ∃ δ, δ ∈ l ∧ γ ⊆ δ ∧ ∀ η, η ∈ l → δ ⊆ η →
      ∀ (K : Generic (levyCol η)) (hK : IsRestr H K), ∃ y : K.Ext, e₁ (hK.emb y) = e₂ x := by
  obtain ⟨δ, hδ, y, h1, h2⟩ := (h.stage _).2 ⟨β, hβ, x, hx, rfl⟩
  obtain ⟨K₀, hK₀⟩ := exists_isRestr H (hl.mem hδ) (hl.1 _ hδ)
  obtain ⟨y, rfl⟩ := (IsImg.inExt_iff hK₀).1 h1
  refine ⟨γ ∪ δ, hl.union_mem hγ hδ, fun z hz => mem_union.2 (.inl hz), fun η hη hδη K hK => ?_⟩
  exact ⟨hK₀.step hK (fun z hz => hδη z (mem_union.2 (.inr hz))) y, by rw [hK₀.emb_step, h2]; rfl⟩

omit [Countable V] in
/-- A set of a model `V[H ↾ α]` belongs to some model `V[g][J ↾ β]`. -/
theorem exists_stage_right (hl : IsOrd l) {α : V} (hα : α ∈ l) {K : Generic (levyCol α)} (hK : IsRestr H K) (x : K.Ext) :
    ∃ β, β ∈ l ∧ ∃ (J₁ : Generic (levyCol (g.chkEmb β))) (hJ₁ : IsRestr J J₁) (y : J₁.Ext),
      e₂ (hJ₁.emb y) = e₁ (hK.emb x) := by
  obtain ⟨β, hβ, y, h1, h2⟩ := (h.stage _).1 ⟨α, hα, _, (IsImg.inExt_iff hK).2 ⟨x, rfl⟩, rfl⟩
  obtain ⟨J₁, hJ₁⟩ := exists_isRestr J (g.chkEmb.isOrd_iff.2 (hl.mem hβ)) (g.chkEmb.subset_iff.2 (hl.1 _ hβ))
  obtain ⟨y, rfl⟩ := (IsImg.inExt_iff hJ₁).1 h1
  exact ⟨β, hβ, J₁, hJ₁, y, h2.symm⟩

end SymPair

/-- A set of size less than `κ` has size less than every ordinal `l ⊇ κ`. -/
theorem _root_.SetModel.SizeLt.of_bound {V : Type u} [L.Structure V] [IsZF V] {κ l x : V} (h : SizeLt x κ) (hκ : κ ⊆ l) :
    SizeLt x l := let ⟨α, hα, h1⟩ := h; ⟨α, hκ _ hα, h1⟩

/-- An embedding of `M[k]` that extends an embedding `e` of `M` is given by the image of the filter `k`. -/
theorem exists_isImg_of_chk {M U : Type u} [L.Structure M] [IsZF M] [L.Structure U] [IsZF U] {ℚ : ForcingNotion M}
    {k : Generic ℚ} (e : EndEmb M U) (f : EndEmb k.Ext U) (hf : ∀ x, f (k.chkEmb x) = e x) :
    ∃ h : IsImg e k (f k.gen), ∀ w, IsImg.emb h w = f w := by
  have h : IsImg e k (f k.gen) := fun u => by
    rw [f.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := k.mem_gen.1 hw
      exact ⟨p, hp, hf p⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, k.chk_mem_gen.2 hp, (hf p).symm⟩
  refine ⟨h, fun w => ?_⟩
  obtain ⟨a, rfl⟩ := k.val_surjective w
  rw [IsImg.emb_val, ← k.ev_gen, f.map_ev, hf]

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
theorem SymPair.homSym {κ : V} {U : Type u} [L.Structure U] [IsZF U] {g : Generic ℙ} {H : Generic (levyCol κ)}
    {J : Generic (levyCol (g.chkEmb κ))} {e₁ : EndEmb H.Ext U} {e₂ : EndEmb J.Ext U} (h : SymPair e₁ e₂)
    (hκ : IsLimWoodin κ) (hl : IsLimWoodin l) (hκl : κ ⊆ l) (hℙ : SizeLt ℙ.P κ) :
    e₁ (HomSym l H) = e₂ (HomSym (g.chkEmb l) J) := by
  have hκO := hκ.1.1
  have hκg := hκ.ext hℙ g
  have hlg := hl.ext (hℙ.of_bound hκl) g
  have h0 : ∅ ∈ κ := empty_mem_lim hκ.1
  have hκl' : g.chkEmb κ ⊆ g.chkEmb l := g.chkEmb.subset_iff.2 hκl
  have hsm : ∀ {α}, α ∈ κ → SizeLt (levyCol α).P l := fun hα => (sizeLt_levyCol hκ hα).of_bound hκl
  have hup : ∀ {x : g.Ext}, SizeLt x (g.chkEmb κ) → SizeLt x (g.chkEmb l) := fun h => h.of_bound hκl'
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
    obtain ⟨h5, h6⟩ := exists_isImg_of_chk (e₂.comp J.chkEmb) f hf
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
    obtain ⟨h5, h6⟩ := exists_isImg_of_chk (e₂.comp J.chkEmb) f hf
    have hxf : f x = e₂ (gRestr J (g.chkEmb γ)) := hx
    have h7 : IsImg J'.chkEmb J₁ x := IsImg.pull h5 (by rw [h6, hxf]; exact h3)
    have h8 : ∀ w, f (IsImg.emb h7 w) = e₂ (hJ₁.emb w) := fun w =>
      ((h6 _).symm.trans (emb_emb_isImg h3 h5 h7 ((h6 _).trans hxf) w)).trans (h4 w)
    have h9 := hT.push hlg (hup (sizeLt_levyCol hκg hγ)) (hup h𝕋) h7
    have h10 := (IsAbsCompl.equiv E).2 h9
    rw [h1, show E omega = omega from (equivEmb E).map_omega] at h10
    refine ⟨_, (mem_homSym hκO l H).2 ⟨β, hβ, K, hK, _, _, h10, rfl⟩, ?_⟩
    rw [map_homSym e₁ hK h10, map_homSym e₂ hJ₁ hT, hR, ← h8, ← h8]; rfl

/-- **The filters have the same `Hom*`.** -/
theorem SymPair.homstar {U : Type u} [L.Structure U] [IsZF U] {g : Generic ℙ} {H : Generic (levyCol l)}
    {J : Generic (levyCol (g.chkEmb l))} {e₁ : EndEmb H.Ext U} {e₂ : EndEmb J.Ext U} (h : SymPair e₁ e₂)
    (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) : e₁ (Homstar H) = e₂ (Homstar J) :=
  h.homSym hl hl (Subset.refl _) hℙ

end Pair

/-! ### Existence -/

section Exists

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V}

/-- For every filter `J` on `Col(ω, <l)` over a small extension `V[g]` there is a filter `H` over
`V` with the same `ℝ*` and `Hom*`. -/
theorem exists_symPair (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l) (g : Generic ℙ)
    (J : Generic (levyCol (g.chkEmb l))) : ∃ (ℍ : ForcingNotion J.Ext) (K : Generic ℍ) (H : Generic (levyCol l))
      (e : EndEmb H.Ext K.Ext), SymPair e K.chkEmb := by
  obtain ⟨ℍ, K, H, S, hS, h⟩ := lemma7_4_case1_claim_collapse hl hℙ g J
  have hE : ∀ α x, InExt H.chkEmb (gRestr H α) x ↔ InExt (K.chkEmb.comp (J.chkEmb.comp g.chkEmb))
      (S ∩ K.chkEmb (J.chkEmb (g.chkEmb (colP α)))) (IsImg.emb hS x) := fun α x => by
    refine exists_congr fun a => ?_
    have h1 : IsImg.emb hS (gRestr H α) = S ∩ K.chkEmb (J.chkEmb (g.chkEmb (colP α))) := by
      rw [gRestr, (IsImg.emb hS).map_inter, IsImg.emb_gen hS, IsImg.emb_chk hS]; rfl
    rw [← (IsImg.emb hS).eq_iff, (IsImg.emb hS).map_ev, h1, IsImg.emb_chk hS]
  refine ⟨ℍ, K, H, IsImg.emb hS, fun x => IsImg.emb_chk hS x, fun y => Iff.trans ⟨?_, ?_⟩ (h y)⟩
  · rintro ⟨α, hα, x, hx, rfl⟩
    exact ⟨α, hα, (hE α x).1 hx⟩
  · rintro ⟨α, hα, a, rfl⟩
    have h1 : IsImg.emb hS (ev (gRestr H α) (H.chkEmb a)) =
        ev (S ∩ K.chkEmb (J.chkEmb (g.chkEmb (colP α)))) (K.chkEmb.comp (J.chkEmb.comp g.chkEmb) a) := by
      rw [(IsImg.emb hS).map_ev, gRestr, (IsImg.emb hS).map_inter, IsImg.emb_gen hS, IsImg.emb_chk hS,
        IsImg.emb_chk hS]; rfl
    exact ⟨α, hα, _, ⟨a, rfl⟩, h1.symm⟩

/-- A generic filter for a poset `𝕋` is a generic filter for the same poset with the relation
restricted to `𝕋`. -/
theorem exists_trim {W : Type u} [L.Structure W] [IsZF W] {𝕋 : ForcingNotion W} (J : Generic 𝕋) :
    ∃ (𝕋' : ForcingNotion W) (J' : Generic 𝕋'), 𝕋'.P = 𝕋.P ∧ 𝕋'.R ⊆ prod 𝕋.P 𝕋.P ∧ ∀ p, p ∈ J' ↔ p ∈ J := by
  let R : W := 𝕋.R ∩ prod 𝕋.P 𝕋.P
  have hle : ∀ p q, Le 𝕋.P R p q ↔ Le 𝕋.P 𝕋.R p q := fun p q => by
    refine and_congr_right fun hp => and_congr_right fun hq => ?_
    rw [mem_inter, opair_mem_prod]; exact and_iff_left ⟨hp, hq⟩
  refine ⟨⟨𝕋.P, R, 𝕋.isPoset.1, fun p hp => (hle _ _).2 (𝕋.isPoset.2.1 p hp), fun p q r h1 h2 =>
    (hle _ _).2 (𝕋.isPoset.2.2 p q r ((hle _ _).1 h1) ((hle _ _).1 h2))⟩,
    ⟨J.carrier, J.mem_P, fun h1 h2 => J.up h1 ((hle _ _).1 h2), fun h1 h2 => ?_, fun D hd => ?_⟩, rfl,
      fun x hx => (mem_inter.1 hx).2, fun _ => Iff.rfl⟩
  · obtain ⟨r, hr, h3, h4⟩ := J.dir h1 h2
    exact ⟨r, hr, (hle _ _).2 h3, (hle _ _).2 h4⟩
  · refine J.meets D fun p hp => ?_
    obtain ⟨d, h1, h2⟩ := hd p hp
    exact ⟨d, h1, (hle _ _).1 h2⟩

/-- **The collapse over `V[G ↾ α]`.** For the filter `G` on `Col(ω, <l)` over `V` there is a filter
`J` on `Col(ω, <l)` over `V[G ↾ α]` with the same `ℝ*` and `Hom*`, and with the same embedding of
`V[G ↾ α]` in the outer model.

Departure from the paper: the paper refers to Lemma 7.5, which is about a countable transitive set.
Here `V[G ↾ α]` is an extension of the universe, and the construction of that lemma is used for
external generic filters (`IsChain.exists_collapse`), as in `lemma7_4_case1_claim_collapse`. -/
theorem IsRestr.exists_symPair (hl : IsLimWoodin l) (hα : α ∈ l) {G : Generic (levyCol l)} {K : Generic (levyCol α)}
    (h : IsRestr G K) : ∃ (ℍ : ForcingNotion G.Ext) (M : Generic ℍ) (J : Generic (levyCol (K.chkEmb l)))
      (e : EndEmb J.Ext M.Ext), SymPair (g := K) M.chkEmb e ∧ ∀ x, e (J.chkEmb x) = M.chkEmb (h.emb x) := by
  have hlO := hl.1.1
  have hlK := hl.ext (sizeLt_levyCol hl hα) K
  have hs : ∀ β, β ∈ K.chkEmb l → SizeLt (Vs β) (K.chkEmb l) := fun β hβ => IsBeth.sizeLt_Vs hlK.isBeth hβ
  -- an extension in which the dense sets and `l` are countable
  obtain ⟨κ, hκ, hcκ, -⟩ := exists_card (h.emb (power (colP (K.chkEmb l)) ∪ K.chkEmb l))
  obtain ⟨M, -⟩ := exists_generic (levyCol (succ κ)) (empty_mem_colP (succ κ))
  let i : EndEmb K.Ext M.Ext := M.chkEmb.comp h.emb
  have hi : ∀ x, i (K.chkEmb x) = M.chkEmb (G.chkEmb x) := fun x => congrArg M.chkEmb (h.emb_chk x)
  have hct : ∀ {a : K.Ext}, a ⊆ power (colP (K.chkEmb l)) ∪ K.chkEmb l → i a ≼ᶜ omega := fun {a} ha => by
    have h1 : M.chkEmb κ ≼ᶜ omega := by
      refine leC_of_surj_ord isOrd_omega (F := fun j => app (sUnion M.gen) (opair (M.chkEmb κ) j))
        fun b hb => ?_
      obtain ⟨v, hv, rfl⟩ := M.chkEmb.mem_map.1 hb
      obtain ⟨j, p, hj, hp, h2⟩ := exists_levy_value hκ.1.succ M (mem_succ.2 (.inr rfl)) hv
      exact ⟨M.chkEmb j, M.chkEmb.mem_omega_iff.2 hj,
        app_sUnion_levy (fun u => by rw [M.mem_gen]; rfl) hp h2⟩
    exact ((leC_of_subset (i.subset_iff.2 ha)).trans (M.chkEmb.leC hcκ)).trans h1
  -- a cofinal sequence of type `ω` that starts above `α`
  have hilim : IsLim (i (K.chkEmb l)) := i.isLim_iff.2 hlK.1
  obtain ⟨d, hd, hd'⟩ : ∃ d : M.Ext, (∀ n, n ∈ (omega : M.Ext) → app d n ∈ i (K.chkEmb l)) ∧
      ∀ b, b ∈ i (K.chkEmb l) → ∃ n, n ∈ (omega : M.Ext) ∧ app d n = b := by
    obtain ⟨d, h1, h2⟩ := exists_isEnumOf (hct fun z hz => mem_union.2 (.inr hz)) hilim.2.1
    exact ⟨d, fun n hn => h1.app_mem hn, h2⟩
  obtain ⟨a, -, ha0, haS⟩ := exists_rec_omega (i (K.chkEmb α)) (T := fun n x => succ (x ∪ app d n)) (by prove_def)
  have hal : ∀ n, n ∈ (omega : M.Ext) → app a n ∈ i (K.chkEmb l) ∧ i (K.chkEmb α) ⊆ app a n := fun n hn => by
    refine omega_induction (P := fun n => app a n ∈ i (K.chkEmb l) ∧ i (K.chkEmb α) ⊆ app a n) (by prove_def)
      ⟨?_, ?_⟩ (fun n hn ih => ⟨?_, ?_⟩) hn
    · rw [ha0]; exact i.mem_iff.2 (K.chkEmb.mem_iff.2 hα)
    · rw [ha0]; exact Subset.refl _
    · rw [haS n hn]; exact hilim.2.2 _ (hilim.1.union_mem ih.1 (hd n hn))
    · rw [haS n hn]; exact fun z hz => mem_succ.2 (.inl (mem_union.2 (.inl (ih.2 z hz))))
  have hal' : ∀ n, n ∈ (omega : M.Ext) → ∃ β, β ∈ l ∧ α ⊆ β ∧ app a n = M.chkEmb (G.chkEmb β) := fun n hn => by
    obtain ⟨h1, h2⟩ := hal n hn
    obtain ⟨β', hβ', h3⟩ := i.mem_map.1 h1
    obtain ⟨β, hβ, rfl⟩ := K.chkEmb.mem_map.1 hβ'
    rw [h3] at h2
    exact ⟨β, hβ, K.chkEmb.subset_iff.1 (i.subset_iff.1 h2), h3.trans (hi β)⟩
  have hcof : ∀ γ, γ ∈ l → ∃ n, n ∈ (omega : M.Ext) ∧ ∃ β, β ∈ l ∧ α ⊆ β ∧ γ ∈ β ∧ app a n = M.chkEmb (G.chkEmb β) :=
    fun γ hγ => by
      obtain ⟨n, hn, h1⟩ := hd' _ (i.mem_iff.2 (K.chkEmb.mem_iff.2 hγ))
      obtain ⟨β, hβ, hαβ, h2⟩ := hal' _ (succ_mem_omega hn)
      refine ⟨_, succ_mem_omega hn, β, hβ, hαβ, ?_, h2⟩
      rw [← G.chkEmb.mem_iff, ← M.chkEmb.mem_iff, ← h2, haS n hn, h1, hi]
      have h3 := hilim.1.mem (hal n hn).1
      have h4 : IsOrd (M.chkEmb (G.chkEmb γ)) := M.chkEmb.isOrd_iff.2 (G.chkEmb.isOrd_iff.2 (hlO.mem hγ))
      exact (h4.mem_succ_iff (h3.union h4)).2 fun z hz => mem_union.2 (.inr hz)
  let Γ : V → M.Ext := fun β => M.chkEmb (gRestr G β)
  let C : M.Ext := lam omega fun n => M.chkEmb G.gen ∩ colP (app a n)
  have hC : ∀ n β, n ∈ (omega : M.Ext) → app a n = M.chkEmb (G.chkEmb β) → app C n = Γ β := fun n β hn h1 => by
    rw [app_lam hn, h1, ← M.chkEmb.map_colP, ← G.chkEmb.map_colP, ← M.chkEmb.map_inter]; rfl
  -- the filters `G ↾ β` are generic over `V[G ↾ α]`
  have hgen : ∀ β, β ∈ l → α ⊆ β → ∃ 𝕋 : ForcingNotion K.Ext, 𝕋.P ∈ Vs (K.chkEmb l) ∧ 𝕋.R ∈ Vs (K.chkEmb l) ∧
      ∃ J' : Generic 𝕋, IsImg i J' (Γ β) := fun β hβ hαβ => by
    obtain ⟨K', h'⟩ := exists_isRestr G (hlO.mem hβ) (hlO.1 _ hβ)
    obtain ⟨𝕋, h𝕋, J₀, hJ₀⟩ := K'.exists_quotient K (h.isImg h' hαβ)
    obtain ⟨𝕋', J', hP, hR, hJ'⟩ := exists_trim J₀
    have h1 : 𝕋.P ∈ Vs (K.chkEmb l) := by
      refine isTrans_mem_Vs hlK.1 h𝕋 ?_
      change K.chkEmb (colP β) ∈ _
      rw [K.chkEmb.map_colP]
      exact colP_mem_Vs hlK.1 hlK.omega_mem (K.chkEmb.mem_iff.2 hβ)
    refine ⟨𝕋', hP ▸ h1, isTrans_mem_Vs hlK.1 hR (prod_mem_Vs hlK.1 h1 h1), J', fun u => ?_⟩
    constructor
    · intro hu
      obtain ⟨w, hw, rfl⟩ := M.chkEmb.mem_map.1 hu
      obtain ⟨p, hp, rfl⟩ := (h' w).1 hw
      exact ⟨K.chkEmb p, (hJ' _).2 ((hJ₀ _).2 ⟨p, hp, rfl⟩), (hi p).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hJ₀ q).1 ((hJ' q).1 hq)
      rw [hi]
      exact M.chkEmb.mem_iff.2 ((h' _).2 ⟨p, hp, rfl⟩)
  -- the elements of `V[G ↾ β]`
  have hext : ∀ β, β ∈ l → α ⊆ β → ∀ y, InExt i (Γ β) y ↔ ∃ x, InExt G.chkEmb (gRestr G β) x ∧ y = M.chkEmb x :=
    fun β hβ hαβ y => by
      obtain ⟨K', h'⟩ := exists_isRestr G (hlO.mem hβ) (hlO.1 _ hβ)
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨ev (gRestr G β) (h.emb t), (IsImg.inExt_iff h').2 ⟨ev K'.gen (h.step h' hαβ t), ?_⟩, ?_⟩
        · refine Eq.trans ?_ (h'.emb.map_ev _ _).symm
          rw [h'.emb_gen, h.emb_step]
        · rw [M.chkEmb.map_ev]; rfl
      · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
        exact ⟨K.chkEmb t, by rw [hi, M.chkEmb.map_ev]⟩
  have hmono : ∀ {β γ}, β ⊆ γ → Γ β = Γ γ ∩ i (K.chkEmb (colP β)) := fun {β γ} hβγ => by
    rw [hi]
    change M.chkEmb _ = M.chkEmb _ ∩ _
    rw [← M.chkEmb.map_inter]
    refine congrArg M.chkEmb (SetModel.ext fun u => ?_)
    rw [gRestr, gRestr, mem_inter, mem_inter, mem_inter]
    exact ⟨fun h => ⟨⟨h.1, G.chkEmb.subset_iff.2 (colP_mono hβγ) _ h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hchain : IsChain i (K.chkEmb l) C := by
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun η hη => ?_⟩
    · obtain ⟨β, hβ, hαβ, h1⟩ := hal' n hn
      obtain ⟨𝕋, hP, hR, J', hJ'⟩ := hgen β hβ hαβ
      exact ⟨𝕋, hP, hR, J', by rw [hC n β hn h1]; exact hJ'⟩
    · obtain ⟨β, hβ, hαβ, h1⟩ := hal' n hn
      obtain ⟨γ, hγ, hαγ, h2⟩ := hal' _ (succ_mem_omega hn)
      obtain ⟨𝕋, -, -, J', hJ'⟩ := hgen γ hγ hαγ
      have hβγ : β ⊆ γ := by
        refine G.chkEmb.subset_iff.1 (M.chkEmb.subset_iff.1 fun z hz => ?_)
        rw [← h2, haS n hn, h1]
        exact mem_succ.2 (.inl (mem_union.2 (.inl hz)))
      obtain ⟨b, hb⟩ := IsImg.inExt_inter hJ' (K.chkEmb (colP β))
      exact ⟨b, by rw [hC n β hn h1, hC _ γ (succ_mem_omega hn) h2, ← hb, hmono hβγ]⟩
    · obtain ⟨b, f, hb, hf⟩ := exists_enum_ord hlK.1 hs (Vs_mem_Vs hlK.1 hη)
      obtain ⟨b, hb', rfl⟩ := K.chkEmb.mem_map.1 hb
      obtain ⟨n, hn, β, hβ, hαβ, hbβ, h1⟩ := hcof b hb'
      obtain ⟨K', h'⟩ := exists_isRestr G (hlO.mem hβ) (hlO.1 _ hβ)
      let Y : K'.Ext := lam omega fun j => app (h.step h' hαβ f) (app (sUnion K'.gen) (opair (K'.chkEmb b) j))
      obtain ⟨t, ht⟩ := (hext β hβ hαβ (M.chkEmb (h'.emb Y))).2 ⟨_, (IsImg.inExt_iff h').2 ⟨Y, rfl⟩, rfl⟩
      refine ⟨n, hn, t, fun x hx => ?_⟩
      obtain ⟨x', hx', rfl⟩ := i.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := hf x' hx'
      obtain ⟨v, hv', rfl⟩ := K.chkEmb.mem_map.1 hv
      obtain ⟨j, p, hj, hp, h2⟩ := exists_levy_value (hlO.mem hβ) K' hbβ hv'
      have h3 := app_sUnion_levy (e := K'.chkEmb) (s := K'.gen) (fun u => by rw [K'.mem_gen]; rfl) hp h2
      have hj' := K'.chkEmb.mem_omega_iff.2 hj
      refine ⟨M.chkEmb (h'.emb (K'.chkEmb j)), M.chkEmb.mem_omega_iff.2 (h'.emb.mem_omega_iff.2 hj'), ?_⟩
      rw [hC n β hn h1, ← ht, ← M.chkEmb.map_app, ← h'.emb.map_app, app_lam hj', h3, h'.emb.map_app, h.emb_step,
        h'.emb_chk, i.map_app, hi, M.chkEmb.map_app]; rfl
  obtain ⟨J, S, hS, -, hJS⟩ := hchain.exists_collapse hlK.1 hlK.omega_mem hs
    (hct fun z hz => mem_union.2 (.inl hz)) (empty_mem_colP _)
  have hS : IsImg i J S := hS
  have hE : ∀ β x, InExt J.chkEmb (gRestr J (K.chkEmb β)) x ↔ InExt i (S ∩ i (colP (K.chkEmb β))) (IsImg.emb hS x) :=
    fun β x => by
      refine exists_congr fun a => ?_
      have h1 : IsImg.emb hS (gRestr J (K.chkEmb β)) = S ∩ i (colP (K.chkEmb β)) := by
        rw [gRestr, (IsImg.emb hS).map_inter, IsImg.emb_gen hS, IsImg.emb_chk hS]
      rw [← (IsImg.emb hS).eq_iff, (IsImg.emb hS).map_ev, h1, IsImg.emb_chk hS]
  refine ⟨_, M, J, IsImg.emb hS, ⟨fun x => by rw [IsImg.emb_chk hS, hi], fun y => Iff.trans ?_ (Iff.trans (hJS y) ?_)⟩,
    fun x => IsImg.emb_chk hS x⟩
  · constructor
    · rintro ⟨β, hβ, x, hx, rfl⟩
      obtain ⟨n, hn, γ, hγ, hαγ, hβγ, h1⟩ := hcof β hβ
      refine ⟨n, hn, ?_⟩
      rw [hC n γ hn h1]
      refine (hext γ hγ hαγ _).2 ⟨x, ?_, rfl⟩
      obtain ⟨K₁, h₁⟩ := exists_isRestr G (hlO.mem hβ) (hlO.1 _ hβ)
      obtain ⟨K₂, h₂⟩ := exists_isRestr G (hlO.mem hγ) (hlO.1 _ hγ)
      obtain ⟨x, rfl⟩ := (IsImg.inExt_iff h₁).1 hx
      exact (IsImg.inExt_iff h₂).2 ⟨h₁.step h₂ ((hlO.mem hγ).1 _ hβγ) x, (h₁.emb_step h₂ _ x).symm⟩
    · rintro ⟨n, hn, t, rfl⟩
      obtain ⟨β, hβ, hαβ, h1⟩ := hal' n hn
      rw [hC n β hn h1]
      exact ⟨β, hβ, (hext β hβ hαβ _).1 ⟨t, rfl⟩⟩
  · constructor
    · rintro ⟨β', hβ', t, rfl⟩
      obtain ⟨β, hβ, rfl⟩ := K.chkEmb.mem_map.1 hβ'
      have h1 : IsImg.emb hS (ev (gRestr J (K.chkEmb β)) (J.chkEmb t)) = ev (S ∩ i (colP (K.chkEmb β))) (i t) := by
        rw [(IsImg.emb hS).map_ev, gRestr, (IsImg.emb hS).map_inter, IsImg.emb_gen hS, IsImg.emb_chk hS,
          IsImg.emb_chk hS]
      exact ⟨β, hβ, _, ⟨t, rfl⟩, h1.symm⟩
    · rintro ⟨β, hβ, x, hx, rfl⟩
      exact ⟨_, K.chkEmb.mem_iff.2 hβ, (hE β x).1 hx⟩

end Exists

end DerivedModel
