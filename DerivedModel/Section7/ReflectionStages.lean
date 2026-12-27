module

public import DerivedModel.Section6.Continuation
public import DerivedModel.Section7.Homstar

/-!
# The models `V[G ↾ α]`

Let `l` be a limit of Woodin cardinals and `G` a generic filter on `Col(ω, <l)`. The models
`V[G ↾ α]`, `α < l`, form an increasing chain, and each of them is a generic extension of the
earlier ones by a small poset.

* `sizeLt_colP`, `sizeLt_levyCol`: `Col(ω, <α)` has size less than `l`, for `α < l`.
* `IsRestr.step`: the embedding of `V[G ↾ α]` in `V[G ↾ β]`, for `α ⊆ β`. It commutes with the
  embeddings in `V[G]` (`IsRestr.emb_step`).
* `IsRestr.exists_small`: `V[G ↾ β]` is an extension of `V[G ↾ α]` by a poset of size less than `l`.
* `exists_stage`, `exists_common_isRestr`: finitely many elements of `ℝ*` belong to one of the
  models.
* `IsAbsCompl.step`, `AbsCompl.step`: absolute complements remain absolute complements in the later
  models. `AbsCompl.star_eq`: their projections to `ℝ*` are complements in `ℝ*`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {l α β : V}

theorem sizeLt_colP (hl : IsLimWoodin l) (hα : α ∈ l) : SizeLt (colP α) l := by
  obtain ⟨δ, hδl, hαδ, hδ⟩ := hl.2 α hα
  obtain ⟨β, hβ, h⟩ := hδ.1.sizeLt_colP hαδ
  exact ⟨β, hl.1.1.trans hβ hδl, h⟩

theorem sizeLt_levyCol (hl : IsLimWoodin l) (hα : α ∈ l) : SizeLt (levyCol α).P l := sizeLt_colP hl hα

variable [Countable V] {G : Generic (levyCol l)} {K : Generic (levyCol α)} {K' : Generic (levyCol β)}

omit [Countable V] in
/-- The filter `G ↾ α` is the restriction of `G ↾ β`, for `α ⊆ β`. -/
theorem IsRestr.isImg (h : IsRestr G K) (h' : IsRestr G K') (hαβ : α ⊆ β) :
    IsImg K'.chkEmb K (K'.gen ∩ K'.chkEmb (colP α)) := fun u => by
  rw [mem_inter, K'.mem_gen]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h1⟩
    exact ⟨p, h.mem_iff.2 ⟨(h'.mem_iff.1 hp).1, K'.chkEmb.mem_iff.1 h1⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := h.mem_iff.1 hp
    exact ⟨⟨p, h'.mem_iff.2 ⟨h1, colP_mono hαβ _ h2⟩, rfl⟩, K'.chkEmb.mem_iff.2 h2⟩

/-- The embedding of `V[G ↾ α]` in `V[G ↾ β]`, for `α ⊆ β`. -/
noncomputable def IsRestr.step (h : IsRestr G K) (h' : IsRestr G K') (hαβ : α ⊆ β) :
    EndEmb K.Ext K'.Ext := IsImg.emb (h.isImg h' hαβ)

omit [Countable V] in
theorem IsRestr.emb_chk (h : IsRestr G K) (x : V) : h.emb (K.chkEmb x) = G.chkEmb x := IsImg.emb_chk h x

omit [Countable V] in
theorem IsRestr.emb_gen (h : IsRestr G K) : h.emb K.gen = gRestr G α := IsImg.emb_gen h

omit [Countable V] in
theorem IsRestr.step_chk (h : IsRestr G K) (h' : IsRestr G K') (hαβ : α ⊆ β) (x : V) :
    h.step h' hαβ (K.chkEmb x) = K'.chkEmb x := IsImg.emb_chk (h.isImg h' hαβ) x

omit [Countable V] in
theorem IsRestr.emb_step (h : IsRestr G K) (h' : IsRestr G K') (hαβ : α ⊆ β) (x : K.Ext) :
    h'.emb (h.step h' hαβ x) = h.emb x := by
  obtain ⟨a, rfl⟩ := K.val_surjective x
  have h1 : h'.emb (K'.gen ∩ K'.chkEmb (colP α)) = gRestr G α := by
    refine SetModel.ext fun u => ?_
    rw [h'.emb.map_inter, h'.emb_gen, h'.emb_chk, gRestr, gRestr, mem_inter, mem_inter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, G.chkEmb.subset_iff.2 (colP_mono hαβ) _ h.2⟩, h.2⟩⟩
  rw [IsRestr.step, IsImg.emb_val, h'.emb.map_ev, h1, h'.emb_chk, h.emb_val]

/-- **The quotient.** The model `V[G ↾ β]` is an extension of `V[G ↾ α]` by a poset of size less
than `l`. -/
theorem IsRestr.exists_small (hl : IsLimWoodin l) (hβ : β ∈ l) (h : IsRestr G K) (h' : IsRestr G K')
    (hαβ : α ⊆ β) : ∃ 𝕋 : ForcingNotion K.Ext, SizeLt 𝕋.P (K.chkEmb l) ∧
      ∃ (J : Generic 𝕋) (e : J.Ext ≃[L] K'.Ext), ∀ x, e (J.chkEmb x) = h.step h' hαβ x := by
  obtain ⟨𝕋, h𝕋, J, e, h1, -⟩ := exists_quotient_equiv (h.isImg h' hαβ)
  obtain ⟨γ, hγ, h2⟩ := sizeLt_colP hl hβ
  exact ⟨𝕋, .of_subset h𝕋 ⟨_, K.chkEmb.mem_iff.2 hγ, K.chkEmb.leC h2⟩, J, e, h1⟩

/-- Absolute complements are preserved by isomorphisms. -/
theorem AbsCompl.equiv {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] [Countable W]
    [Countable U] (e : W ≃[L] U) {κ X Y Z T S : W} (h : AbsCompl κ X Y Z T S) :
    AbsCompl (e κ) (e X) (e Y) (e Z) (e T) (e S) := by
  obtain ⟨χ, hχ⟩ := exists_formula_absCompl.{u}
  refine (hχ U ![e κ, e X, e Y, e Z, e T, e S]).2 ?_
  have h1 := (realize_equiv e χ ![κ, X, Y, Z, T, S]).2 ((hχ W ![κ, X, Y, Z, T, S]).1 h)
  convert h1 using 1
  ext i; fin_cases i <;> rfl

/-- **Absolute complements in the later models.** -/
theorem AbsCompl.step (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) (h : IsRestr G K)
    (h' : IsRestr G K') (hαβ : α ⊆ β) {Y Z T U : K.Ext} (hT : AbsCompl (K.chkEmb l) omega Y Z T U) :
    AbsCompl (K'.chkEmb l) omega (h.step h' hαβ Y) (h.step h' hαβ Z) (h.step h' hαβ T)
      (h.step h' hαβ U) := by
  obtain ⟨𝕋, h𝕋, J, e, he⟩ := h.exists_small hl hβ h' hαβ
  have h1 := hT.ext (hl.ext (sizeLt_levyCol hl hα) K) h𝕋 J
  have h2 := h1.equiv e
  simp only [he] at h2
  rwa [h.step_chk h', (h.step h' hαβ).map_omega] at h2

theorem IsAbsCompl.step (hl : IsLimWoodin l) (hα : α ∈ l) (hβ : β ∈ l) (h : IsRestr G K)
    (h' : IsRestr G K') (hαβ : α ⊆ β) {Y T : K.Ext} (hT : IsAbsCompl (K.chkEmb l) omega Y T) :
    IsAbsCompl (K'.chkEmb l) omega (h.step h' hαβ Y) (h.step h' hαβ T) :=
  let ⟨_, _, h1⟩ := hT; ⟨_, _, h1.step hl hα hβ h h' hαβ⟩

omit [Countable V] in
/-- Every element of `ℝ*` belongs to one of the models. -/
theorem exists_stage (hl : IsOrd l) {x : G.Ext} (hx : x ∈ Rstar G) : ∃ α, α ∈ l ∧
    ∃ (K : Generic (levyCol α)) (h : IsRestr G K) (y : K.Ext), y ∈ Rl K.Ext ∧ x = h.emb y := by
  obtain ⟨h1, α, hα, h2⟩ := (mem_Rstar hl G).1 hx
  obtain ⟨K, h⟩ := exists_isRestr G (hl.mem hα) (hl.1 _ hα)
  obtain ⟨y, rfl⟩ := (IsImg.inExt_iff h).1 h2
  exact ⟨α, hα, K, h, y, h.emb.mem_Rl_iff.1 h1, rfl⟩

omit [Countable V] in
/-- An element of `V[G ↾ α]` belongs to the later models. -/
theorem exists_later (G : Generic (levyCol l)) (hl : IsOrd l) (hα : α ∈ l) (hβ : β ∈ l) :
    ∃ γ, γ ∈ l ∧ α ⊆ γ ∧ β ⊆ γ ∧ ∃ K' : Generic (levyCol γ), IsRestr G K' := by
  have hγ := hl.union_mem hα hβ
  obtain ⟨K', h'⟩ := exists_isRestr G (hl.mem hγ) (hl.1 _ hγ)
  exact ⟨_, hγ, fun x hx => mem_union.2 (.inl hx), fun x hx => mem_union.2 (.inr hx), K', h'⟩

omit [Countable V] in
/-- The reals of `V[G ↾ α]` belong to `ℝ*`. -/
theorem IsRestr.emb_mem_Rstar (hl : IsOrd l) (hα : α ∈ l) (h : IsRestr G K) {x : K.Ext} :
    h.emb x ∈ Rstar G ↔ x ∈ Rl K.Ext := by
  rw [mem_Rstar hl, h.emb.mem_Rl_iff]
  exact and_iff_left ⟨α, hα, (IsImg.inExt_iff h).2 ⟨x, rfl⟩⟩

omit [Countable V] in
/-- Finitely many elements of `ℝ*` belong to one of the models, with an index above a given one. -/
theorem exists_common_isRestr (G : Generic (levyCol l)) (hl : IsOrd l) (hα : α ∈ l) :
    ∀ {n : ℕ} (x : Fin n → G.Ext), (∀ i, x i ∈ Rstar G) → ∃ γ, γ ∈ l ∧ α ⊆ γ ∧
      ∃ (K : Generic (levyCol γ)) (h : IsRestr G K) (y : Fin n → K.Ext), (∀ i, y i ∈ Rl K.Ext) ∧
        ∀ i, x i = h.emb (y i)
  | 0, _, _ => by
      obtain ⟨K, h⟩ := exists_isRestr G (hl.mem hα) (hl.1 _ hα)
      exact ⟨α, hα, Subset.refl _, K, h, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, x, hx => by
      obtain ⟨γ, hγ, hαγ, K, h, y, hy, h1⟩ := exists_common_isRestr G hl hα (fun i => x i.castSucc)
        fun i => hx _
      obtain ⟨β, hβ, K₁, h₁, w, hw, h2⟩ := exists_stage hl (hx (Fin.last n))
      obtain ⟨δ, hδ, hγδ, hβδ, K', h'⟩ := exists_later G hl hγ hβ
      refine ⟨δ, hδ, fun z hz => hγδ z (hαγ z hz), K', h',
        Fin.snoc (fun i => h.step h' hγδ (y i)) (h₁.step h' hβδ w), fun i => ?_, fun i => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using (h₁.step h' hβδ).mem_Rl_iff.2 hw
        · simpa using (h.step h' hγδ).mem_Rl_iff.2 (hy i)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa [h₁.emb_step h' hβδ] using h2
        · simpa [h.emb_step h' hγδ] using h1 i

/-- **Absolute complements are complements in `ℝ*`.** For `l`-absolute complements `T` and `U` of
`V[G ↾ α]`, the sets `p[T] ∩ ℝ*` and `p[U] ∩ ℝ*` are complements in `ℝ*`. -/
theorem AbsCompl.star_eq (hl : IsLimWoodin l) (hα : α ∈ l) (h : IsRestr G K) {Y Z T U : K.Ext}
    (hT : AbsCompl (K.chkEmb l) omega Y Z T U) :
    proj (h.emb T) (h.emb Y) ∩ Rstar G = Rstar G \ (proj (h.emb U) (h.emb Z) ∩ Rstar G) := by
  refine SetModel.ext fun x => ?_
  rw [mem_inter, mem_sdiff, mem_inter, and_comm]
  refine and_congr_right fun hx => ?_
  obtain ⟨β, hβ, K₁, h₁, y, hy, rfl⟩ := exists_stage hl.1.1 hx
  obtain ⟨γ, hγ, hαγ, hβγ, K', h'⟩ := exists_later G hl.1.1 hα hβ
  have hz := (h₁.step h' hβγ).mem_Rl_iff.2 hy
  rw [← h₁.emb_step h' hβγ] at hx ⊢
  have h1 := hT.step hl hα hγ h h' hαγ
  have h2 : proj (h.step h' hαγ T) (h.step h' hαγ Y) =
      Rl K'.Ext \ proj (h.step h' hαγ U) (h.step h' hαγ Z) :=
    h1.ground ⟨_, (hl.ext (sizeLt_levyCol hl hγ) K').omega_mem, leC_of_subset fun x hx => by
      rw [mem_upair, or_self] at hx; exact hx ▸ empty_mem_omega⟩
  have h3 : ∀ {A S : K'.Ext}, IsTr omega A S → (h'.emb (h₁.step h' hβγ y) ∈ proj (h'.emb S) (h'.emb A) ↔
      h₁.step h' hβγ y ∈ proj S A) := fun hS => by
    have := h'.emb.mem_projM_iff (x := h₁.step h' hβγ y) hS
    rwa [h'.emb.map_omega] at this
  rw [← h.emb_step h' hαγ T, ← h.emb_step h' hαγ Y, ← h.emb_step h' hαγ U, ← h.emb_step h' hαγ Z,
    h3 h1.left, h3 h1.right, h2, mem_sdiff]
  exact ⟨fun h3 h4 => h3.2 h4.1, fun h3 => ⟨hz, fun h4 => h3 ⟨h4, hx⟩⟩⟩

end DerivedModel
