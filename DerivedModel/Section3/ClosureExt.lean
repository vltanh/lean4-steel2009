module

public import DerivedModel.Section3.ClosureHom
public import DerivedModel.Section3.ClosureExists
public import DerivedModel.Section3.ClosureClopen

/-!
# The sets of `Hom_{<λ}` in small generic extensions

The induction in the proof of Theorem 3.6 of J. R. Steel, *The derived model theorem*. Let `λ` be a limit
of Woodin cardinals and `G` a `<λ`-generic filter.

* `IsExtn l G A B`: `A` belongs to `Hom_{<λ}` and `B` is `A^{V[G]}`. There is exactly one such `B` for
  `A ∈ Hom_{<λ}` (`IsExtn.unique`, `exists_isExtn`), and `B ∩ V = A` (`IsExtn.mem_iff`).
* `IsExtn.of_trees`: a criterion for `B = A^{V[G]}` in terms of trees of `V`.
* `IsExtn.sdiff`, `IsExtn.inter`, `IsExtn.cps`, `IsClp.isExtn`, `IsExtn.exR`, `IsExtn.allR`: the
  operation `A ↦ A^{V[G]}` commutes with the Boolean operations, with preimages under `x ↦ x ∘ a`, with
  clopen conditions, and with the real quantifiers.
* `isExtn_real`: hence it commutes with real formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

theorem mem_projM_map {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) {T X Z x : W} (h : x ∈ projM T X Z) : e x ∈ projM (e T) (e X) (e Z) := by
  obtain ⟨hx, y, hy, h1⟩ := mem_projM.1 h
  refine mem_projM.2 ⟨by rw [← e.map_omega]; exact e.isFunc_iff.2 hx, e y, by
    rw [← e.map_omega]; exact e.isFunc_iff.2 hy, fun n hn => ?_⟩
  obtain ⟨m, hm, rfl⟩ := e.exists_omega hn
  rw [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff]
  exact h1 m hm

variable {V : Type u} [L.Structure V] [IsZFC V] {l κ A A' Z T U : V}

theorem IsHomogFor.mono {κ κ' Y Z T μ : V} (h : IsHomogFor κ Y Z T μ) (hκ : κ' ⊆ κ) :
    IsHomogFor κ' Y Z T μ := ⟨h.tree, h.sys.mono hκ, h.proj_eq, h.large⟩

/-- A homogeneous tree is absolutely complemented. -/
theorem IsHomogFor.isAbsCompl {Y μ : V} (hκ : IsCard κ) (h : IsHomogFor κ Y Z T μ) :
    IsAbsCompl κ Y Z T := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_hartogs Z
  have hO : IsOrd (θ ∪ omega) := hθ.1.union isOrd_omega
  exact ⟨_, _, h.absCompl hκ hO (fun h1 => mem_irrefl θ ((hθ' θ).2 ⟨hθ.1, (leC_of_subset
    fun x hx => mem_union.2 (.inl hx)).trans h1⟩)) fun x hx => mem_union.2 (.inr hx)⟩

/-- A set in `Hom_{<l}` is the projection of a `κ'`-homogeneous tree for cardinals `κ' < l` above every
`κ < l`. -/
theorem HomLt.exists_tree (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) (hκ : κ ∈ l) :
    ∃ κ' Z T μ, κ' ∈ l ∧ κ ∈ κ' ∧ IsCard κ' ∧ IsHomogFor κ' omega Z T μ ∧ A = projM T omega Z := by
  obtain ⟨δ, δ', h1, h2, h3, h4⟩ := hl.exists_isPlus hκ
  obtain ⟨Z, T, ⟨μ, h5⟩, h6⟩ := (isHomK_iff_exists_tree h3.1
    ⟨omega, h3.subset _ h2.1.2.1, .refl _⟩).1 ((mem_HomLt.1 hA).2 _ h4)
  exact ⟨δ', Z, T, μ, h4, h3.subset _ h1, h3.1, h5, h6⟩

variable {ℙ : ForcingNotion V} {G : Generic ℙ} {B B' x : G.Ext}

/-- The set `A` belongs to `Hom_{<l}`, and `B` is the set `A^{V[G]}`. -/
def IsExtn (l : V) {ℙ : ForcingNotion V} (G : Generic ℙ) (A : V) (B : G.Ext) : Prop :=
  A ∈ HomLt l omega ∧ ∃ κ, κ ∈ l ∧ SizeLt ℙ.P κ ∧ Continues κ G A B

theorem exists_sizeLt (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) : ∃ κ, κ ∈ l ∧ SizeLt ℙ.P κ :=
  let ⟨α, hα, h⟩ := hℙ; ⟨succ α, hl.1.2.2 _ hα, α, mem_succ.2 (.inr rfl), h⟩

theorem IsExtn.of_continues (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (hA : A ∈ HomLt l omega)
    (h : Continues l G A B) : IsExtn l G A B := by
  obtain ⟨κ, hκ, h1⟩ := exists_sizeLt hl hℙ
  obtain ⟨Y, T, ⟨Z, U, h2⟩, h3⟩ := h
  exact ⟨hA, κ, hκ, h1, Y, T, ⟨Z, U, h2.mono (hl.isOrd.1 _ hκ)⟩, h3⟩

theorem IsExtn.subset (h : IsExtn l G A B) : B ⊆ Rl G.Ext := by
  obtain ⟨-, κ, -, -, Y, T, -, -, rfl⟩ := h
  exact projM_subset

/-- Every absolutely complemented tree that projects to `A` projects to `A^{V[G]}`. -/
theorem IsExtn.eq_projM (h : IsExtn l G A B) (hl : IsLimWoodin l) (hκ : κ ∈ l) (hℙ : SizeLt ℙ.P κ)
    (hT : IsAbsCompl κ omega Z T) (hA : A = projM T omega Z) :
    B = projM (G.chkEmb T) omega (G.chkEmb Z) := by
  obtain ⟨-, κ', hκ', hℙ', Y, S, ⟨Z₁, U₁, h1⟩, h2, rfl⟩ := h
  obtain ⟨Z₂, U₂, h3⟩ := hT
  have h4 : ∃ κ₀, SizeLt ℙ.P κ₀ ∧ κ₀ ⊆ κ ∧ κ₀ ⊆ κ' := by
    rcases (hl.isOrd.mem hκ).mem_or_subset (hl.isOrd.mem hκ') with h | h
    · exact ⟨κ, hℙ, fun _ h => h, (hl.isOrd.mem hκ').1 _ h⟩
    · exact ⟨κ', hℙ', h, fun _ h => h⟩
  obtain ⟨κ₀, h5, h6, h7⟩ := h4
  have h8 := projM_eq_ext (h1.mono h7) (h3.mono h6) (h2.symm.trans hA) h5 G
  rwa [G.chkEmb.map_omega] at h8

theorem IsExtn.unique (h : IsExtn l G A B) (h' : IsExtn l G A B') (hl : IsLimWoodin l) : B = B' := by
  obtain ⟨-, κ, hκ, hℙ, Y, T, h1, h2, rfl⟩ := h
  exact (h'.eq_projM hl hκ hℙ h1 h2).symm

theorem exists_isExtn (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (G : Generic ℙ)
    (hA : A ∈ HomLt l omega) : ∃ B, IsExtn l G A B := by
  obtain ⟨κ, hκ, h1⟩ := exists_sizeLt hl hℙ
  obtain ⟨κ', Z, T, μ, h2, h3, h4, h5, h6⟩ := HomLt.exists_tree hl hA hκ
  exact ⟨_, hA, κ', h2, let ⟨α, h7, h8⟩ := h1; ⟨α, h4.1.1 _ h3 _ h7, h8⟩, Z, T, h5.isAbsCompl h4, h6,
    rfl⟩

/-- The points of `A^{V[G]}` are on trees of `V` that project into `A`. -/
theorem IsExtn.exists_tree (h : IsExtn l G A B) (hx : x ∈ B) : ∃ Z T, IsTr omega Z T ∧
    (∀ y, y ∈ projM T omega Z → y ∈ A) ∧ x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) := by
  obtain ⟨-, κ, hκ, hℙ, Y, T, ⟨Z, U, h1⟩, rfl, rfl⟩ := h
  exact ⟨Y, T, h1.left, fun _ h => h, hx⟩

/-- The points outside `A^{V[G]}` are on trees of `V` that project into the complement of `A`. -/
theorem IsExtn.exists_tree_compl (h : IsExtn l G A B) (hx : x ∈ Rl G.Ext) (hx' : x ∉ B) :
    ∃ Z T, IsTr omega Z T ∧ (∀ y, y ∈ projM T omega Z → y ∉ A) ∧
      x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) := by
  obtain ⟨-, κ, hκ, hℙ, Y, T, ⟨Z, U, h1⟩, rfl, rfl⟩ := h
  refine ⟨Z, U, h1.right, fun y hy hy' => ?_, ?_⟩
  · rw [h1.ground (sizeLt_one hℙ)] at hy'
    exact (mem_sdiff.1 hy').2 hy
  · have h2 := h1.symm.generic ℙ hℙ G
    rw [G.chkEmb.map_omega] at h2
    rw [h2]
    exact mem_sdiff.2 ⟨hx, hx'⟩

/-- **A criterion for `B = A^{V[G]}`**: the points of `B` are on trees of `V` that project into `A`, and the
other points are on trees of `V` that project into the complement of `A`. -/
theorem IsExtn.of_trees (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l) (hA : A ∈ HomLt l omega)
    (hB : B ⊆ Rl G.Ext)
    (h1 : ∀ x, x ∈ B → ∃ Z T, IsTr omega Z T ∧ (∀ y, y ∈ projM T omega Z → y ∈ A) ∧
      x ∈ projM (G.chkEmb T) omega (G.chkEmb Z))
    (h2 : ∀ x, x ∈ Rl G.Ext → x ∉ B → ∃ Z T, IsTr omega Z T ∧
      (∀ y, y ∈ projM T omega Z → y ∉ A) ∧ x ∈ projM (G.chkEmb T) omega (G.chkEmb Z)) :
    IsExtn l G A B := by
  have key : ∀ {Z T Z' T' : V}, IsTr omega Z T → IsTr omega Z' T' →
      (∀ y, y ∈ projM T omega Z → y ∉ projM T' omega Z') → ∀ x : G.Ext,
        x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) → x ∉ projM (G.chkEmb T') omega (G.chkEmb Z') :=
      fun hT hT' h => by
    have h3 := projM_disjoint_ext hT hT' h G
    rwa [G.chkEmb.map_omega] at h3
  obtain ⟨C, hC⟩ := exists_isExtn hl hℙ G hA
  have h3 : B = C := SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rwa [h3]
  · by_contra h4
    obtain ⟨Z, T, h5, h6, h7⟩ := h1 x hx
    obtain ⟨Z', T', h8, h9, h10⟩ := hC.exists_tree_compl (hB x hx) h4
    exact key h5 h8 (fun y hy hy' => h9 y hy' (h6 y hy)) x h7 h10
  · by_contra h4
    obtain ⟨Z, T, h5, h6, h7⟩ := hC.exists_tree hx
    obtain ⟨Z', T', h8, h9, h10⟩ := h2 x (hC.subset x hx) h4
    exact key h5 h8 (fun y hy hy' => h9 y hy' (h6 y hy)) x h7 h10

/-- `A^{V[G]} ∩ V = A`. -/
theorem IsExtn.mem_iff (h : IsExtn l G A B) {x : V} (hx : x ∈ Rl V) : G.chkEmb x ∈ B ↔ x ∈ A := by
  obtain ⟨-, κ, hκ, hℙ, Y, T, ⟨Z, U, h1⟩, rfl, rfl⟩ := h
  have h2 : ∀ {Z T : V}, x ∈ projM T omega Z →
      G.chkEmb x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) := fun h => by
    have := mem_projM_map G.chkEmb h
    rwa [G.chkEmb.map_omega] at this
  refine ⟨fun h3 => ?_, h2⟩
  by_contra h4
  have h5 : x ∈ projM U omega Z := by
    rw [h1.symm.ground (sizeLt_one hℙ)]; exact mem_sdiff.2 ⟨hx, h4⟩
  have h6 := h1.generic ℙ hℙ G
  rw [G.chkEmb.map_omega] at h6
  rw [h6] at h3
  exact (mem_sdiff.1 h3).2 (h2 h5)

/-! ### The operations of real formulas -/

section Operations

variable (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l)
include hl hℙ

theorem IsExtn.sdiff (h : IsExtn l G A B) : IsExtn l G (Rl V \ A) (Rl G.Ext \ B) :=
  .of_trees hl hℙ (HomLt.sdiff hl h.1) (fun _ h => (mem_sdiff.1 h).1)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      obtain ⟨Z, T, h3, h4, h5⟩ := h.exists_tree_compl h1 h2
      exact ⟨Z, T, h3, fun y hy => mem_sdiff.2 ⟨projM_subset y hy, h4 y hy⟩, h5⟩)
    fun x hx hx' => by
      obtain ⟨Z, T, h3, h4, h5⟩ := h.exists_tree (x := x) (by_contra fun h1 => hx' (mem_sdiff.2 ⟨hx, h1⟩))
      exact ⟨Z, T, h3, fun y hy h6 => (mem_sdiff.1 h6).2 (h4 y hy), h5⟩

omit hl hℙ in
/-- Two trees that contain the points `x ∘ a₁` and `x ∘ a₂` give one tree that contains `x`. -/
theorem exists_comb {a₁ a₂ Z₁ T₁ Z₂ T₂ : V} (ha₁ : IsFunc a₁ omega omega) (ha₂ : IsFunc a₂ omega omega)
    (hx : x ∈ Rl G.Ext) (h₁ : cps x (G.chkEmb a₁) ∈ projM (G.chkEmb T₁) omega (G.chkEmb Z₁))
    (h₂ : cps x (G.chkEmb a₂) ∈ projM (G.chkEmb T₂) omega (G.chkEmb Z₂)) :
    ∃ Z T, IsTr omega Z T ∧ (∀ y, y ∈ projM T omega Z → y ∈ Rl V ∧
      DerivedModel.cps y a₁ ∈ projM T₁ omega Z₁ ∧ DerivedModel.cps y a₂ ∈ projM T₂ omega Z₂) ∧
      x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) := by
  refine ⟨prod Z₁ Z₂, comb a₁ Z₁ T₁ a₂ Z₂ T₂, isTr_comb, fun y hy => ?_, ?_⟩
  · rw [mem_projM_comb ha₁ ha₂] at hy
    exact ⟨mem_Rl.2 hy.1, hy.2⟩
  · have h : ∀ {a : V}, IsFunc a omega omega → IsFunc (G.chkEmb a) omega omega :=
      fun h => G.chkEmb.isReal_iff.2 h
    rw [map_comb, G.chkEmb.map_prod, mem_projM_comb (h ha₁) (h ha₂)]
    exact ⟨mem_Rl.1 hx, h₁, h₂⟩

omit hl hℙ in
/-- The identity function on `ω`. -/
theorem isFunc_idω {W : Type u} [L.Structure W] [IsZF W] :
    IsFunc (lam (omega : W) fun k => k) omega omega :=
  (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hk

omit hl hℙ in
theorem cps_idω {W : Type u} [L.Structure W] [IsZF W] {x : W} (hx : x ∈ Rl W) :
    DerivedModel.cps x (lam omega fun k => k) = x :=
  (isFunc_cps (mem_Rl.1 hx) isFunc_idω).ext (mem_Rl.1 hx) fun k hk => by
    rw [app_cps hk, app_lam hk]

omit hl hℙ in
theorem chkEmb_idω : G.chkEmb (lam omega fun k => k) = lam omega fun k => k := by
  rw [G.chkEmb.map_lam (F' := fun k => k) fun _ _ => rfl, G.chkEmb.map_omega]

theorem IsExtn.inter (h : IsExtn l G A B) (h' : IsExtn l G A' B') :
    IsExtn l G (A ∩ A') (B ∩ B') :=
  .of_trees hl hℙ (HomLt.inter h.1 h'.1) (fun x hx => h.subset x (mem_inter.1 hx).1)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_inter.1 hx
      have hxR := h.subset x h1
      obtain ⟨Z₁, T₁, h3, h4, h5⟩ := h.exists_tree h1
      obtain ⟨Z₂, T₂, h6, h7, h8⟩ := h'.exists_tree h2
      have h0 : DerivedModel.cps x (G.chkEmb (lam omega fun k => k)) = x := by
        rw [chkEmb_idω, cps_idω hxR]
      obtain ⟨Z, T, h9, h10, h11⟩ := exists_comb (Z₁ := Z₁) (T₁ := T₁) (Z₂ := Z₂) (T₂ := T₂)
        isFunc_idω isFunc_idω hxR (h0.symm ▸ h5) (h0.symm ▸ h8)
      refine ⟨Z, T, h9, fun y hy => ?_, h11⟩
      obtain ⟨h12, h13, h14⟩ := h10 y hy
      rw [cps_idω h12] at h13 h14
      exact mem_inter.2 ⟨h4 y h13, h7 y h14⟩)
    fun x hx hx' => by
      by_cases h1 : x ∈ B
      · obtain ⟨Z, T, h3, h4, h5⟩ := h'.exists_tree_compl hx fun h2 => hx' (mem_inter.2 ⟨h1, h2⟩)
        exact ⟨Z, T, h3, fun y hy hy' => h4 y hy (mem_inter.1 hy').2, h5⟩
      · obtain ⟨Z, T, h3, h4, h5⟩ := h.exists_tree_compl hx h1
        exact ⟨Z, T, h3, fun y hy hy' => h4 y hy (mem_inter.1 hy').1, h5⟩

omit hl hℙ in
theorem isCts_cps {a : V} (ha : IsFunc a omega omega) :
    IsCts (lam (Rl V) fun x => DerivedModel.cps x a) :=
  isCts_of_digits (fun x hx => mem_Rl.2 (isFunc_cps (mem_Rl.1 hx) ha)) fun x hx k hk =>
    ⟨succ (app a k), succ_mem_omega (ha.app_mem hk), fun y hy h => by
      rw [app_cps hk, app_cps hk]; exact app_eq_of_rst hx hy (ha.app_mem hk) h⟩

/-- Preimages under `x ↦ x ∘ a`. -/
theorem IsExtn.cps (h : IsExtn l G A B) {a : V} (ha : IsFunc a omega omega) :
    IsExtn l G (sep (Rl V) fun x => cps x a ∈ A)
      (sep (Rl G.Ext) fun x => DerivedModel.cps x (G.chkEmb a) ∈ B) := by
  have h0 : (sep (Rl V) fun x => DerivedModel.cps x a ∈ A) ∈ HomLt l omega := by
    have h1 := HomLt.pre h.1 (isCts_cps ha)
    rwa [show pre (Rl V) (lam (Rl V) fun x => DerivedModel.cps x a) A =
      sep (Rl V) fun x => DerivedModel.cps x a ∈ A from SetModel.ext fun x => by
        rw [mem_pre, mem_sep]; exact and_congr_right fun hx => by rw [app_lam hx] ] at h1
  have ha' : IsFunc (G.chkEmb a) omega omega := G.chkEmb.isReal_iff.2 ha
  refine .of_trees hl hℙ h0 (fun x hx => ((mem_sep).1 hx).1) (fun x hx => ?_) fun x hx hx' => ?_
  · obtain ⟨h1, h2⟩ := (mem_sep).1 hx
    obtain ⟨Z₁, T₁, h3, h4, h5⟩ := h.exists_tree h2
    obtain ⟨Z, T, h6, h7, h8⟩ := exists_comb ha ha h1 h5 h5
    exact ⟨Z, T, h6, fun y hy => (mem_sep).2 ⟨(h7 y hy).1, h4 _ (h7 y hy).2.1⟩, h8⟩
  · have h1 : DerivedModel.cps x (G.chkEmb a) ∉ B := fun h1 => hx' ((mem_sep).2 ⟨hx, h1⟩)
    obtain ⟨Z₁, T₁, h3, h4, h5⟩ := h.exists_tree_compl
      (mem_Rl.2 (isFunc_cps (mem_Rl.1 hx) ha')) h1
    obtain ⟨Z, T, h6, h7, h8⟩ := exists_comb ha ha hx h5 h5
    exact ⟨Z, T, h6, fun y hy hy' => h4 _ (h7 y hy).2.1 ((mem_sep).1 hy').2, h8⟩

/-- Clopen sets that are given by the same condition. -/
theorem IsClp.isExtn (hA : IsClp A) (hB : IsClp B)
    (h : ∀ z, z ∈ Rl V → (G.chkEmb z ∈ B ↔ z ∈ A)) : IsExtn l G A B := by
  have key : ∀ {A : V} {B : G.Ext}, IsClp A → IsClp B →
      (∀ z, z ∈ Rl V → (G.chkEmb z ∈ B ↔ z ∈ A)) → ∀ x, x ∈ B → ∃ Z T, IsTr omega Z T ∧
        (∀ y, y ∈ projM T omega Z → y ∈ A) ∧ x ∈ projM (G.chkEmb T) omega (G.chkEmb Z) :=
      fun {A B} hA hB h x hx => by
    refine ⟨omega, clT (segs A), isTr_clT, fun y hy => ?_, ?_⟩
    · rwa [projM_clT, clS_segs hA] at hy
    · rwa [map_clT, G.chkEmb.map_omega, projM_clT, hB.clS_map G.chkEmb hA.1 h]
  have hc : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W}, IsClp A → IsClp (Rl W \ A) :=
      fun {W} _ _ {A} hA => ⟨fun _ h => (mem_sdiff.1 h).1, fun x hx => by
    obtain ⟨k, hk, h1⟩ := hA.2 x hx
    exact ⟨k, hk, fun y hy h2 => by
      rw [mem_sdiff, mem_sdiff, h1 y hy h2, and_iff_right hx, and_iff_right hy]⟩⟩
  refine .of_trees hl hℙ (hA.mem_HomLt hl) hB.1 (key hA hB h) fun x hx hx' => ?_
  obtain ⟨Z, T, h1, h2, h3⟩ := key (hc hA) (hc hB) (fun z hz => by
    rw [mem_sdiff, mem_sdiff, h z hz, and_iff_right hz, and_iff_right (G.chkEmb.mem_Rl_iff.2 hz)])
    x (mem_sdiff.2 ⟨hx, hx'⟩)
  exact ⟨Z, T, h1, fun y hy => (mem_sdiff.1 (h2 y hy)).2, h3⟩

/-- **The real quantifier.** For a homogeneous tree `T` that projects to `A`, the tree `exT Z T` is weakly
homogeneous, so by the theorem of Martin and Solovay it has an absolute complement. -/
theorem IsExtn.exR (h : IsExtn l G A B) : IsExtn l G (exR A) (exR B) := by
  obtain ⟨κ, hκ, h1⟩ := exists_sizeLt hl hℙ
  obtain ⟨κ', Z, T, μ, h2, h3, h4, h5, h6⟩ := HomLt.exists_tree hl h.1 hκ
  have h7 : SizeLt ℙ.P κ' := let ⟨α, h7, h8⟩ := h1; ⟨α, h4.1.1 _ h3 _ h7, h8⟩
  refine ⟨HomLt.exR hl h.1, κ', h2, h7, _, exT Z T, (isWHTree_exT h4.1 h5).isAbsCompl h4, ?_, ?_⟩
  · rw [projM_exT, h6]
  · rw [map_exT, G.chkEmb.map_prod, G.chkEmb.map_omega, projM_exT,
      ← h.eq_projM hl h2 h7 (h5.isAbsCompl h4) h6]

theorem IsExtn.allR (h : IsExtn l G A B) : IsExtn l G (allR A) (allR B) := by
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
      Rl W \ DerivedModel.exR (Rl W \ A) = DerivedModel.allR A := fun {W} _ _ {A} =>
    SetModel.ext fun x => by
      rw [mem_sdiff, DerivedModel.exR, DerivedModel.allR, mem_sep, mem_sep]
      refine and_congr_right fun hx => ⟨fun h1 y hy => ?_, fun h1 h2 => ?_⟩
      · by_contra h2
        exact h1 ⟨hx, y, hy, mem_sdiff.2 ⟨jn_mem hx hy, h2⟩⟩
      · obtain ⟨-, y, hy, h3⟩ := h2
        exact (mem_sdiff.1 h3).2 (h1 y hy)
  have h1 := ((h.sdiff hl hℙ).exR hl hℙ).sdiff hl hℙ
  rwa [key, key] at h1

end Operations

/-! ### Real formulas -/

section Real

/-- The set of the codes of the finite sequences at which the real formula `φ` holds for `A`. -/
noncomputable def rfS {W : Type u} [L.Structure W] [IsZF W] {n : ℕ} (φ : RF n) (A : W) : W :=
  sep (Rl W) fun z => φ.Real A (vals n z)

theorem DP.realVals {W : Type u} [L.Structure W] [IsZF W] {n : ℕ} (φ : RF n) (A : W) :
    DP fun c : Fin 1 → W => φ.Real A (vals n (c 0)) :=
  DP.real φ (t := fun i c => vals n (c 0) i) (.const A) fun _ => DT.vals (.var 0)

theorem mem_rfS {W : Type u} [L.Structure W] [IsZF W] {n : ℕ} {φ : RF n} {A z : W} :
    z ∈ rfS φ A ↔ z ∈ Rl W ∧ φ.Real A (vals n z) := mem_sep (DP.realVals φ A)

variable (hl : IsLimWoodin l) (hℙ : SizeLt ℙ.P l)
include hl hℙ

/-- A property of reals that is given by the same locally constant condition in both models. -/
theorem LCP.isExtn {P : V → Prop} {Q : G.Ext → Prop} (hP : LCP P) (hQ : LCP Q)
    (h : ∀ z, z ∈ Rl V → (Q (G.chkEmb z) ↔ P z))
    (hP' : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ' : DP fun c : Fin 1 → G.Ext => Q (c 0) := by prove_def) :
    IsExtn l G (sep (Rl V) P) (sep (Rl G.Ext) Q) :=
  (hP.isClp hP').isExtn hl hℙ (hQ.isClp hQ') fun z hz => by
    rw [mem_sep hP', mem_sep hQ', and_iff_right hz, and_iff_right (G.chkEmb.mem_Rl_iff.2 hz), h z hz]

/-- A quantifier over the reals in front of a locally constant condition on the code `w` of the
parameters `evn w` and the bound variable `odd w`. -/
theorem LCP.isExtn_all {P : V → V → Prop} {Q : G.Ext → G.Ext → Prop}
    (hP : LCP fun w => P (evn w) (odd w)) (hQ : LCP fun w => Q (evn w) (odd w))
    (h : ∀ z y, z ∈ Rl V → y ∈ Rl V → (Q (G.chkEmb z) (G.chkEmb y) ↔ P z y))
    (hP' : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def)
    (hQ' : DP fun c : Fin 2 → G.Ext => Q (c 0) (c 1) := by prove_def) :
    IsExtn l G (sep (Rl V) fun z => ∀ y, y ∈ Rl V → P z y)
      (sep (Rl G.Ext) fun z => ∀ y, y ∈ Rl G.Ext → Q z y) := by
  have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {P : W → W → Prop},
      (DP fun c : Fin 2 → W => P (c 0) (c 1)) →
      DerivedModel.allR (sep (Rl W) fun w => P (evn w) (odd w)) =
        sep (Rl W) fun z => ∀ y, y ∈ Rl W → P z y := fun {W} _ _ {P} hP => SetModel.ext fun x => by
    have hd : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DP fun c => P (f c) (g c) :=
      fun hf hg => DP.comp₂ hP hf hg
    rw [DerivedModel.allR, mem_sep, mem_sep]
    refine and_congr_right fun hx => forall_congr' fun y => imp_congr_right fun hy => ?_
    rw [mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]
  have h1 := (LCP.isExtn hl hℙ hP hQ (fun z hz => by
    rw [← G.chkEmb.map_evn, ← G.chkEmb.map_odd]; exact h _ _ (evn_mem hz) (odd_mem hz))
    (DP.comp₂ hP' (by prove_def) (by prove_def)) (DP.comp₂ hQ' (by prove_def) (by prove_def))).allR hl hℙ
  rwa [key hP', key hQ'] at h1

/-- **The operation `A ↦ A^{V[G]}` commutes with real formulas.** -/
theorem isExtn_real (h : IsExtn l G A B) : ∀ {n : ℕ} (φ : RF n), IsExtn l G (rfS φ A) (rfS φ B)
  | n, .falsum => LCP.isExtn hl hℙ (P := fun _ => False) (Q := fun _ => False) (.const _) (.const _)
      (fun _ _ => Iff.rfl) (.const _) (.const _)
  | n, .mem i => by
    have h1 := h.cps hl hℙ (isFunc_vd (V := V) i)
    rw [map_vd] at h1
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
        (sep (Rl W) fun x => cps x (vd n i) ∈ A) = rfS (.mem i) A := fun {W} _ _ {A} =>
      SetModel.ext fun x => by
        rw [mem_rfS, mem_sep]
        exact and_congr_right fun hx => by rw [cps_vd i hx]; rfl
    rwa [key, key] at h1
  | n, .jn i j k => by
    have hN : ∀ {W : Type u} [L.Structure W] [IsZF W], LCN fun w : W => app (odd w) ∅ :=
      LCR.id.odd.app (.const empty_mem_omega)
    have hv : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n), LCR fun w : W => vals n (evn w) i :=
      fun i => LCR.id.evn.vals i
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n (evn w) i) (dbl (app (odd w) ∅)) = app (vals n (evn w) j) (app (odd w) ∅) ∧
          app (vals n (evn w) i) (succ (dbl (app (odd w) ∅))) =
            app (vals n (evn w) k) (app (odd w) ∅) :=
      (((hv i).app hN.dbl).eq ((hv j).app hN)).and (((hv i).app hN.dbl.succ).eq ((hv k).app hN))
    have h1 := LCP.isExtn_all (G := G) hl hℙ (P := fun z y =>
        app (vals n z i) (dbl (app y ∅)) = app (vals n z j) (app y ∅) ∧
          app (vals n z i) (succ (dbl (app y ∅))) = app (vals n z k) (app y ∅))
      (Q := fun z y => app (vals n z i) (dbl (app y ∅)) = app (vals n z j) (app y ∅) ∧
          app (vals n z i) (succ (dbl (app y ∅))) = app (vals n z k) (app y ∅)) hP hP
      fun z y _ _ => by
        simp only [← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_dbl,
          ← G.chkEmb.map_succ, G.chkEmb.eq_iff]
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W}, (sep (Rl W) fun z => ∀ y, y ∈ Rl W →
        app (vals n z i) (dbl (app y ∅)) = app (vals n z j) (app y ∅) ∧
          app (vals n z i) (succ (dbl (app y ∅))) = app (vals n z k) (app y ∅)) =
        rfS (.jn i j k) A := fun {W} _ _ {A} => SetModel.ext fun z => by
      rw [mem_rfS, mem_sep]
      refine and_congr_right fun hz => ⟨fun h => ?_, fun h y hy => ?_⟩
      · have h2 : ∀ m, m ∈ (omega : W) → _ := fun m hm => h _ (cstR_mem hm)
        simp only [app_cstR empty_mem_omega] at h2
        refine ⟨(mem_Rl.1 (evn_mem (vals_mem hz i))).ext (mem_Rl.1 (vals_mem hz j)) fun m hm => ?_,
          (mem_Rl.1 (odd_mem (vals_mem hz i))).ext (mem_Rl.1 (vals_mem hz k)) fun m hm => ?_⟩
        · rw [evn, app_lam hm]; exact (h2 m hm).1
        · rw [odd, app_lam hm]; exact (h2 m hm).2
      · have hm := (mem_Rl.1 hy).app_mem empty_mem_omega
        obtain ⟨h2, h3⟩ : evn (vals n z i) = vals n z j ∧ odd (vals n z i) = vals n z k := h
        rw [← h2, ← h3, evn, odd, app_lam hm, app_lam hm]
        exact ⟨rfl, rfl⟩
    rwa [key, key] at h1
  | n, .sec i j k => by
    have hN : ∀ {W : Type u} [L.Structure W] [IsZF W], LCN fun w : W => app (odd w) ∅ :=
      LCR.id.odd.app (.const empty_mem_omega)
    have hv : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n), LCR fun w : W => vals n (evn w) i :=
      fun i => LCR.id.evn.vals i
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n (evn w) i) (app (odd w) ∅) =
          app (sc (vals n (evn w) j) (app (vals n (evn w) k) ∅)) (app (odd w) ∅) :=
      ((hv i).app hN).eq (((hv j).sc ((hv k).app (.const empty_mem_omega))).app hN)
    have h1 := LCP.isExtn_all (G := G) hl hℙ (P := fun z y =>
        app (vals n z i) (app y ∅) = app (sc (vals n z j) (app (vals n z k) ∅)) (app y ∅))
      (Q := fun z y => app (vals n z i) (app y ∅) = app (sc (vals n z j) (app (vals n z k) ∅)) (app y ∅))
      hP hP fun z y _ _ => by
        simp only [sc, ← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_row,
          G.chkEmb.eq_iff]
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W}, (sep (Rl W) fun z => ∀ y, y ∈ Rl W →
        app (vals n z i) (app y ∅) = app (sc (vals n z j) (app (vals n z k) ∅)) (app y ∅)) =
        rfS (.sec i j k) A := fun {W} _ _ {A} => SetModel.ext fun z => by
      rw [mem_rfS, mem_sep]
      refine and_congr_right fun hz => ⟨fun h => ?_, fun h y hy => ?_⟩
      · have h2 := (mem_Rl.1 (vals_mem hz k)).app_mem empty_mem_omega
        refine (mem_Rl.1 (vals_mem hz i)).ext (mem_Rl.1 (sc_mem (vals_mem hz j) h2)) fun m hm => ?_
        have h3 := h _ (cstR_mem hm)
        rwa [app_cstR empty_mem_omega] at h3
      · have h2 : vals n z i = sc (vals n z j) (app (vals n z k) ∅) := h
        rw [h2]
    rwa [key, key] at h1
  | n, .val i j k => by
    have h0 : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n), LCN fun w : W => app (vals n w i) ∅ :=
      fun i => (LCR.id.vals i).app (.const empty_mem_omega)
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n w i) (app (vals n w j) ∅) = app (vals n w k) ∅ :=
      ((LCR.id.vals i).app (h0 j)).eq (h0 k)
    exact LCP.isExtn (G := G) hl hℙ
      (P := fun w => app (vals n w i) (app (vals n w j) ∅) = app (vals n w k) ∅)
      (Q := fun w => app (vals n w i) (app (vals n w j) ∅) = app (vals n w k) ∅) hP hP (fun z _ => by
      simp only [← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, G.chkEmb.eq_iff])
      (DP.realVals (.val i j k) A) (DP.realVals (.val i j k) B)
  | n, .suc i j => by
    have h0 : ∀ {W : Type u} [L.Structure W] [IsZF W] (i : Fin n), LCN fun w : W => app (vals n w i) ∅ :=
      fun i => (LCR.id.vals i).app (.const empty_mem_omega)
    have hP : ∀ {W : Type u} [L.Structure W] [IsZF W], LCP fun w : W =>
        app (vals n w j) ∅ = succ (app (vals n w i) ∅) := (h0 j).eq (h0 i).succ
    exact LCP.isExtn (G := G) hl hℙ (P := fun w => app (vals n w j) ∅ = succ (app (vals n w i) ∅))
      (Q := fun w => app (vals n w j) ∅ = succ (app (vals n w i) ∅)) hP hP (fun z _ => by
      simp only [← map_vals, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, ← G.chkEmb.map_succ,
        G.chkEmb.eq_iff])
      (DP.realVals (.suc i j) A) (DP.realVals (.suc i j) B)
  | n, .imp φ ψ => by
    have h1 := ((isExtn_real h φ).inter hl hℙ ((isExtn_real h ψ).sdiff hl hℙ)).sdiff hl hℙ
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
        Rl W \ (rfS φ A ∩ (Rl W \ rfS ψ A)) = rfS (.imp φ ψ) A := fun {W} _ _ {A} =>
      SetModel.ext fun x => by
        rw [mem_sdiff, mem_inter, mem_sdiff, mem_rfS, mem_rfS, mem_rfS]
        change _ ↔ x ∈ Rl W ∧ (φ.Real A (vals n x) → ψ.Real A (vals n x))
        tauto
    rwa [key, key] at h1
  | n, .all φ => by
    have h1 := (isExtn_real h φ).allR hl hℙ
    have key : ∀ {W : Type u} [L.Structure W] [IsZF W] {A : W},
        allR (rfS φ A) = rfS (.all φ) A := fun {W} _ _ {A} => SetModel.ext fun x => by
      rw [mem_rfS, allR, mem_sep]
      refine and_congr_right fun hx => forall_congr' fun y => imp_congr_right fun hy => ?_
      rw [mem_rfS, and_iff_right (jn_mem hx hy), vals_jn hx hy]
    rwa [key, key] at h1

end Real

end DerivedModel
