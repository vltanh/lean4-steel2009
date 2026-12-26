module

public import DerivedModel.Section3.ClosureTrees
public import DerivedModel.Section7.Defs
public import SetModel.HODWoodin.BoundedWoodin

/-!
# Small forcing preserves Woodin cardinals

The proof that a limit `λ` of Woodin cardinals remains one in a `<λ`-generic extension, for Section
3 of J. R. Steel, *The derived model theorem*.

* `HasStrongEmb.isWoodinB`: an inaccessible cardinal with the strong embeddings `HasStrongEmb` of
  the library is a Woodin cardinal.
* `exists_small_copy`: an extension by a poset that injects into the ordinal `α` is an extension by
  a poset whose conditions are ordinals below `α`.
* `Generic.isWoodin_chk`, `IsLimWoodin.ext`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ l α : V}

/-- An inaccessible cardinal with the strong embeddings of a Woodin cardinal is a Woodin cardinal:
the extenders of the embeddings have ultrapowers that are bounded in `V_δ`. -/
theorem _root_.SetModel.HasStrongEmb.isWoodinB (hδ : HasStrongEmb δ) : IsWoodinB δ := by
  have hl : IsLim δ := hδ.1.1.1
  refine ⟨hδ.1, fun A hA => ?_⟩
  obtain ⟨κ, hκ, -, h1⟩ := hδ.2 A ∅ (empty_mem_lim hl)
  refine ⟨κ, hκ, fun l hlδ => ?_⟩
  obtain ⟨μ₀, N₀, j₀, h₀⟩ := h1 ∅ (empty_mem_lim hl)
  have hlO := hl.1.mem hlδ
  have hκl := h₀.lim
  obtain ⟨Λ, hΛδ, hΛ, h2, -⟩ := hδ.1.exists_succCard (κ := κ ∪ l) (hl.1.union_mem hκ hlδ)
    fun x hx => mem_union.2 (.inl (h₀.omega_sub x hx))
  have hΛO := hΛ.isOrd
  have h3 : κ ∈ Λ := (hκl.1.subset_iff (hκl.1.union hlO)).1 (fun x hx => mem_union.2 (.inl hx))
    |>.elim (fun h => hΛO.trans h h2) fun h => h ▸ h2
  have h4 : l ∈ Λ := (hlO.subset_iff (hκl.1.union hlO)).1 (fun x hx => mem_union.2 (.inr hx))
    |>.elim (fun h => hΛO.trans h h2) fun h => h ▸ h2
  obtain ⟨μ, N, j, h⟩ := h1 Λ hΛδ
  have hω := h₀.omega_mem
  refine isWoodinB_witness (E := extOf j κ Λ) hδ.1 hκl hω (h₀.isReg.2 _ hω) hΛ.1.1 h3 hΛδ
    (hΛ.1.2 _ hΛ.2.1) (h.isExtender hΛ.1.1 (hΛ.1.omCl_Vs hΛ.2.1)
      (power_mem_Vs hl (Vs_mem_Vs hl hΛδ))) (fun a ha => ?_) h4
  have h5 := congrArg (a ∈ ·) h.agree
  simp only [mem_inter, ha, and_true, eq_iff_iff] at h5
  rw [mem_app_extOf (mem_power.2 fun z hz => (mem_inter.1 hz).2) ha, h5]

/-- An extension by a poset that injects into the ordinal `α` is an extension by a poset whose
conditions are ordinals below `α`. -/
theorem exists_small_copy {ℙ : ForcingNotion V} (h : ℙ.P ≼ᶜ α) (G : Generic ℙ) :
    ∃ (ℙ' : ForcingNotion V) (G' : Generic ℙ') (e : G'.Ext ≃[L] G.Ext), ℙ'.P ⊆ α ∧
      ℙ'.R ⊆ prod α α ∧ ∀ x, e (G'.chkEmb x) = G.chkEmb x := by
  obtain ⟨f, hf, hfi⟩ := h
  let P' : V := repl ℙ.P (app f)
  let R' : V := sep (prod α α) fun z => ∃ p q, Le ℙ.P ℙ.R p q ∧ z = opair (app f p) (app f q)
  have hP' : ∀ x, x ∈ P' ↔ ∃ p, p ∈ ℙ.P ∧ x = app f p := fun x => mem_repl
  have hR'' : R' ⊆ prod α α := fun z hz => ((mem_sep (by unfold Le; prove_def)).1 hz).1
  have hR' : ∀ x y, opair x y ∈ R' ↔ ∃ p q, Le ℙ.P ℙ.R p q ∧ x = app f p ∧ y = app f q :=
      fun x y => by
    have h0 : opair x y ∈ R' ↔ opair x y ∈ prod α α ∧
        ∃ p q, Le ℙ.P ℙ.R p q ∧ opair x y = opair (app f p) (app f q) :=
      mem_sep (by unfold Le; prove_def)
    rw [h0]
    simp only [opair_inj]
    refine and_iff_right_of_imp ?_
    rintro ⟨p, q, h, rfl, rfl⟩
    exact opair_mem_prod.2 ⟨hf.app_mem h.1, hf.app_mem h.2.1⟩
  have hLe : ∀ x y, Le P' R' x y ↔ ∃ p q, Le ℙ.P ℙ.R p q ∧ x = app f p ∧ y = app f q :=
      fun x y => by
    refine ⟨fun h => (hR' x y).1 h.2.2, fun h => ?_⟩
    obtain ⟨p, q, h1, rfl, rfl⟩ := id h
    exact ⟨(hP' _).2 ⟨p, h1.1, rfl⟩, (hP' _).2 ⟨q, h1.2.1, rfl⟩, (hR' _ _).2 h⟩
  let ℙ' : ForcingNotion V := ⟨P', R', by
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    refine ⟨⟨_, (hP' _).2 ⟨p, hp, rfl⟩⟩, fun x hx => ?_, fun x y z h1 h2 => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (hP' _).1 hx
      exact (hLe _ _).2 ⟨p, p, ℙ.isPoset.2.1 p hp, rfl, rfl⟩
    · obtain ⟨p, q, h3, rfl, rfl⟩ := (hLe _ _).1 h1
      obtain ⟨q', r, h4, h5, rfl⟩ := (hLe _ _).1 h2
      obtain rfl := hfi _ _ h3.2.1 h4.1 h5
      exact (hLe _ _).2 ⟨p, r, ℙ.isPoset.2.2 _ _ _ h3 h4, rfl, rfl⟩⟩
  let G' : Generic ℙ' :=
    { carrier := {x | ∃ p, p ∈ G ∧ x = app f p}
      mem_P := fun ⟨p, hp, h⟩ => (hP' _).2 ⟨p, G.mem_P hp, h⟩
      up := by
        rintro _ y ⟨p, hp, rfl⟩ h
        obtain ⟨p', q, h1, h2, rfl⟩ := (hLe _ _).1 h
        obtain rfl := hfi _ _ (G.mem_P hp) h1.1 h2
        exact ⟨q, G.up hp h1, rfl⟩
      dir := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        obtain ⟨r, hr, h1, h2⟩ := G.dir hp hq
        exact ⟨_, ⟨r, hr, rfl⟩, (hLe _ _).2 ⟨r, p, h1, rfl, rfl⟩, (hLe _ _).2 ⟨r, q, h2, rfl, rfl⟩⟩
      meets := fun D hD => by
        obtain ⟨d, hd, hdG⟩ := G.meets (sep ℙ.P fun p => app f p ∈ D) fun p hp => by
          obtain ⟨x, hx, h1⟩ := hD _ ((hP' _).2 ⟨p, hp, rfl⟩)
          obtain ⟨d, q, h2, rfl, h3⟩ := (hLe _ _).1 h1
          obtain rfl := hfi _ _ hp h2.2.1 h3
          exact ⟨d, (mem_sep).2 ⟨h2.1, hx⟩, h2⟩
        exact ⟨_, ((mem_sep).1 hd).2, d, hdG, rfl⟩ }
  let g₀ : G.Ext := sep (G.chkEmb α) fun x => ∃ p, p ∈ G.gen ∧ x = app (G.chkEmb f) p
  have hg₀ : ∀ x, x ∈ g₀ ↔ x ∈ G.chkEmb α ∧ ∃ p, p ∈ G.gen ∧ x = app (G.chkEmb f) p :=
    fun x => mem_sep
  have hG' : IsGenExt G'.carrier G.Ext G.chkEmb := by
    refine ⟨fun x y => G.chkEmb.mem_iff, G.isGenExt.trans, g₀, fun w => ?_,
      fun N hN hV hg hZ w => ?_⟩
    · rw [hg₀]
      constructor
      · rintro ⟨-, p', hp', rfl⟩
        obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hp'
        exact ⟨_, ⟨p, hp, rfl⟩, (G.chkEmb.map_app _ _).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨G.chkEmb.mem_iff.2 (hf.app_mem (G.mem_P hp)), _, G.mem_gen.2 ⟨p, hp, rfl⟩,
          G.chkEmb.map_app _ _⟩
    · refine G.mem_of_isZF hN hV ?_ w
      let g : classSub N := ⟨_, hg⟩
      let P₁ : classSub N := ⟨_, hV ℙ.P⟩
      let f₁ : classSub N := ⟨_, hV f⟩
      have h1 : (classEmb hN (sep P₁ fun p => app f₁ p ∈ g) : G.Ext) = G.gen := by
        rw [(classEmb hN).map_sep (P' := fun p => app (G.chkEmb f) p ∈ (g : G.Ext)) fun p _ => by
          rw [← (classEmb hN).mem_iff, (classEmb hN).map_app]; rfl]
        refine SetModel.ext fun p' => ?_
        rw [mem_sep]
        constructor
        · rintro ⟨h2, h3⟩
          obtain ⟨p, hp, rfl⟩ := G.chkEmb.mem_map.1 h2
          obtain ⟨-, q', hq', h4⟩ := (hg₀ _).1 h3
          obtain ⟨q, hq, rfl⟩ := G.mem_gen.1 hq'
          have h5 : G.chkEmb (app f p) = G.chkEmb (app f q) :=
            (G.chkEmb.map_app _ _).trans (h4.trans (G.chkEmb.map_app _ _).symm)
          rwa [hfi _ _ hp (G.mem_P hq) (G.chkEmb.eq_iff.1 h5)]
        · intro h2
          obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 h2
          refine ⟨G.chkEmb.mem_iff.2 (G.mem_P hp), (hg₀ _).2 ⟨?_, _, h2, rfl⟩⟩
          have h5 := G.chkEmb.mem_iff.2 (hf.app_mem (G.mem_P hp))
          rwa [G.chkEmb.map_app] at h5
      rw [← h1]
      exact (sep P₁ fun p => app f₁ p ∈ g : classSub N).property
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv hG'
  refine ⟨ℙ', G', e, fun x hx => ?_, hR'', he⟩
  obtain ⟨p, hp, rfl⟩ := (hP' _).1 hx
  exact hf.app_mem hp

/-- A Woodin cardinal remains one in every extension by a smaller poset. -/
theorem _root_.SetModel.IsWoodin.chkEmb (hδ : IsWoodin δ) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P δ)
    (G : Generic ℙ) : IsWoodin (G.chkEmb δ) := by
  have hl : IsLim δ := hδ.1.1.1
  obtain ⟨α, hα, h1⟩ := hℙ
  obtain ⟨ℙ', G', e, h2, h3, he⟩ := exists_small_copy h1 G
  have h4 : α ∈ Vs δ := ord_mem_Vs hl hα
  have h5 := (G'.hasStrongEmb_chk hδ.hasStrongEmb (isTrans_mem_Vs hl h2 h4)
    (isTrans_mem_Vs hl h3 (prod_mem_Vs hl h4 h4))).isWoodinB.isWoodin
  have h6 := (UP.isWoodin.map_iff e.toElementaryEmbedding ![G'.chkEmb δ]).2 h5
  change IsWoodin (e (G'.chkEmb δ)) at h6
  rwa [he] at h6

/-- A limit of Woodin cardinals remains one in every extension by a smaller poset. -/
theorem IsLimWoodin.ext (hl : IsLimWoodin l) {ℙ : ForcingNotion V} (hℙ : SizeLt ℙ.P l)
    (G : Generic ℙ) : IsLimWoodin (G.chkEmb l) := by
  refine ⟨G.chkEmb.isLim_iff.2 hl.1, fun α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
  obtain ⟨β, hβ, h1⟩ := hℙ
  have hO := hl.1.1
  obtain ⟨δ, h2, h3, h4⟩ := hl.2 _ (hO.union_mem hα hβ)
  have hδ := h4.1.1.1.1
  have hsub : ∀ {γ}, γ ∈ l → γ ⊆ α ∪ β → γ ∈ δ := fun hγ h =>
    (((hO.mem hγ).subset_iff (hO.mem (hO.union_mem hα hβ))).1 h).elim (fun h => hδ.trans h h3)
      fun h => h ▸ h3
  exact ⟨_, G.chkEmb.mem_iff.2 h2, G.chkEmb.mem_iff.2 (hsub hα fun x hx => mem_union.2 (.inl hx)),
    h4.chkEmb ⟨β, hsub hβ fun x hx => mem_union.2 (.inr hx), h1⟩ G⟩

end DerivedModel
