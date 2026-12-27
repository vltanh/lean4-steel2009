module

public import DerivedModel.Section7.Lemma7_4Production
public import DerivedModel.Section7.Lemma7_6Homstar

/-!
# The collapse of an ultrapower that embeds in a generic ultrapower

Let `K` be a generic filter on a countable stationary tower and let `G ⊆ K` be an ultrafilter that
consists of the conditions of `K` in a set `P`. The filter `G` need not be generic, and the collapse
of `Ult(V, G)` is not given by the theorems about generic ultrapowers. But `Ult(V, G)` embeds
elementarily in `Ult(V, K)`, so it is well-founded in `V[K]`, and `V[K]` contains its Mostowski
collapse.

* `IsColSet σ X`: the set `X` consists of values of the embedding `σ`, and is closed under the
  elements that are values.
* `exists_collapse_range`: if an embedding `σ : W → U` has such sets, then `W` is isomorphic to a
  transitive class of `U`.
* `exists_limit_collapse`: the collapse `ρ` of `Ult(V, G)` in `V[K]`. It contains the ordinals of
  `V[K]`, and it is the identity on the reals.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, statement (16.1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Range

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

/-- The set `X` consists of values of `σ`. If it contains `σ(w)`, then it contains `σ(z)` for all
`z ∈ w`. -/
structure IsColSet (σ : W → U) (X : U) : Prop where
  exists_eq : ∀ y, y ∈ X → ∃ w, y = σ w
  mem : ∀ w z, σ w ∈ X → z ∈ w → σ z ∈ X

variable {σ : W → U} (hσ : ∀ x y, σ x ∈ σ y ↔ x ∈ y)

include hσ

omit [IsZF U] in
theorem IsColSet.isExt {X : U} (h : IsColSet σ X) : IsExt X := fun x y hx hy hxy => by
  obtain ⟨a, rfl⟩ := h.exists_eq x hx
  obtain ⟨b, rfl⟩ := h.exists_eq y hy
  refine congrArg σ (SetModel.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
  · exact (hσ _ _).1 ((hxy _ (h.mem _ _ hx hc)).1 ((hσ _ _).2 hc))
  · exact (hσ _ _).1 ((hxy _ (h.mem _ _ hy hc)).2 ((hσ _ _).2 hc))

omit [IsZF W] in
/-- The value of the collapse does not depend on the set. -/
theorem IsColSet.col_eq {X X' : U} (h : IsColSet σ X) (h' : IsColSet σ X') {w : W} (hw : σ w ∈ X) (hw' : σ w ∈ X') :
    col X (σ w) = col X' (σ w) := by
  have key : ∀ {X X' : U}, IsColSet σ X → IsColSet σ X' → ∀ y, y ∈ X ∩ X' → ∀ z, z ∈ y → z ∈ X → z ∈ X ∩ X' :=
    fun {X X'} h h' y hy z hz hzX => by
      obtain ⟨a, rfl⟩ := h.exists_eq _ (mem_inter.1 hy).1
      obtain ⟨c, rfl⟩ := h.exists_eq _ hzX
      exact mem_inter.2 ⟨hzX, h'.mem _ _ (mem_inter.1 hy).2 ((hσ _ _).1 hz)⟩
  refine col_congr (T := X ∩ X') (fun y hy _ => key h h' y hy) (fun z hz => ?_) (fun y hy _ z hz hzX => ?_)
    (mem_inter.2 ⟨hw, hw'⟩) hw
  · exact iff_of_true (mem_inter.1 hz).1 (mem_inter.1 hz).2
  · have h1 := key h' h y (mem_inter.2 ⟨(mem_inter.1 hy).2, (mem_inter.1 hy).1⟩) z hz hzX
    exact mem_inter.2 ⟨(mem_inter.1 h1).2, (mem_inter.1 h1).1⟩

/-- **The collapse of the range of an embedding.** If every value of the embedding `σ : W → U`
belongs to a set of values that is closed under the elements that are values, then the Mostowski
collapses of these sets form an isomorphism of `W` and a transitive class of `U`. -/
theorem exists_collapse_range (hX : ∀ w, ∃ X, IsColSet σ X ∧ σ w ∈ X) :
    ∃ ρ : EndEmb W U, ∀ w X, IsColSet σ X → σ w ∈ X → ρ w = col X (σ w) := by
  choose X hX hw using hX
  let ρ : W → U := fun w => col (X w) (σ w)
  have hρ : ∀ {w Y}, IsColSet σ Y → σ w ∈ Y → ρ w = col Y (σ w) := fun hY h =>
    (hX _).col_eq hσ hY (hw _) h
  have hp : ∀ a c, σ a ∈ X (upair a c) ∧ σ c ∈ X (upair a c) := fun a c =>
    ⟨(hX _).mem _ _ (hw _) (mem_upair.2 (.inl rfl)), (hX _).mem _ _ (hw _) (mem_upair.2 (.inr rfl))⟩
  have hinj : Function.Injective ρ := fun a c h => by
    obtain ⟨h1, h2⟩ := hp a c
    rw [hρ (hX _) h1, hρ (hX _) h2] at h
    have h3 := ((hX (upair a c)).isExt hσ).col_inj h1 h2 h
    exact SetModel.ext fun z => by rw [← hσ, ← hσ z c, h3]
  refine ⟨⟨ρ, fun a c => ?_, hinj, fun a u hu => ?_⟩, fun w Y hY h => hρ hY h⟩
  · obtain ⟨h1, h2⟩ := hp a c
    rw [hρ (hX _) h1, hρ (hX _) h2, ((hX _).isExt hσ).col_mem_iff h1, hσ]
  · obtain ⟨y, -, hy, rfl⟩ := mem_col.1 hu
    obtain ⟨c, rfl⟩ := (hX a).exists_eq y hy
    exact ⟨c, (hρ (hX _) hy).symm⟩

end Range

section Limit

variable {V : Type u} [L.Structure V] [IsZFC V] {δ P : V} {hδ : IsLim δ} {K : Generic (towerQ δ hδ)}
  {π : (K.uf (.countable hδ)).Ult → K.Ext} (hπ : K.IsCollapse (.countable hδ) π) {G : TowerUF V}
  (hG : G.J ⊆ (K.uf (.countable hδ)).J) (hP : ∀ a, a ∈ G.J ↔ a ∈ P ∧ a ∈ K)

include hπ hP

/-- For a transitive set `N` of `V`, the images in the collapse of `Ult(V, K)` of the elements of
`j_G(N)` form a set of `V[K]`. -/
theorem exists_colSet {N : V} (hN : IsTrans N) : ∃ X : K.Ext,
    (∀ y, y ∈ X ↔ ∃ d, d ∈ G.j N ∧ y = π (TowerUF.incl hG d)) ∧ IsColSet (fun d => π (TowerUF.incl hG d)) X := by
  obtain ⟨g, hg⟩ := hπ.amenable (fnS P N)
  let X : K.Ext := sep (ran g) fun y => ∃ f, f ∈ K.chkEmb (fnS P N) ∧ dom f ∈ K.gen ∧ opair f y ∈ g
  have hX : ∀ y, y ∈ X ↔ ∃ d, d ∈ G.j N ∧ y = π (TowerUF.incl hG d) := fun y => by
    rw [mem_sep]
    constructor
    · rintro ⟨-, f', hf', h1, h2⟩
      obtain ⟨f, hf, rfl⟩ := K.chkEmb.mem_map.1 hf'
      obtain ⟨h3, h4, h5⟩ := mem_fnS.1 hf
      let F : G.Fnc := ⟨f, dom f, (hP _).2 ⟨h3, Generic.dom_mem_gen.1 h1⟩, h4⟩
      exact ⟨G.cls F, UltClasses.cls_mem_j_of h5, (hg (F.lift hG) hf y).1 h2⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨f, rfl, hf⟩ := TowerUF.exists_cls_eq _ hd
      have h1 := (hP _).1 f.dm_mem
      have h2 : f.val ∈ fnS P N := mem_fnS.2 ⟨h1.1, f.isFn, hf⟩
      have h3 := (hg (f.lift hG) h2 _).2 rfl
      exact ⟨mem_ran.2 ⟨_, h3⟩, _, K.chkEmb.mem_iff.2 h2, Generic.dom_mem_gen.2 h1.2, h3⟩
  have hj : IsTrans (G.j N) := (up_j_iff (P := fun _ c => IsTrans (c 0)) (by prove_up) G ![N]).2 hN
  have hinj : ∀ {d d'}, π (TowerUF.incl hG d) = π (TowerUF.incl hG d') → d = d' := fun h =>
    (TowerUF.incl_inj hG).1 (hπ.emb.inj h)
  refine ⟨X, hX, fun y hy => ?_, fun w z hw hz => ?_⟩
  · obtain ⟨d, -, h⟩ := (hX y).1 hy
    exact ⟨d, h⟩
  · obtain ⟨d, hd, h⟩ := (hX _).1 hw
    obtain rfl := hinj h
    exact (hX _).2 ⟨z, hj _ hd _ hz, rfl⟩

/-- **The collapse of the limit ultrapower.** Let `G` be an ultrafilter that consists of the
conditions in `P` of the generic filter `K` on the countable tower. Then `V[K]` contains the
Mostowski collapse `ρ` of `Ult(V, G)`. Every ordinal of `V[K]` belongs to its range, and `ρ` agrees
on the reals with the map `Ult(V, G) → Ult(V, K) → V[K]`. -/
theorem exists_limit_collapse : ∃ ρ : EndEmb G.Ult K.Ext, (∀ α : K.Ext, IsOrd α → ∃ d, ρ d = α) ∧
    ∀ d, d ∈ Rl G.Ult → ρ d = π (TowerUF.incl hG d) := by
  have hσ : ∀ x y, π (TowerUF.incl hG x) ∈ π (TowerUF.incl hG y) ↔ x ∈ y := fun x y =>
    (hπ.mem_iff _ _).trans (TowerUF.incl_mem_iff hG)
  obtain ⟨ρ, hρ⟩ := exists_collapse_range hσ fun d => by
    obtain ⟨f, rfl⟩ := G.cls_surjective d
    obtain ⟨m, _, hm, h1, -⟩ := exists_isAlg_mem f.val
    obtain ⟨X, hX, hX'⟩ := exists_colSet hπ hG hP (isTrans_Vs hm.1)
    exact ⟨X, hX', (hX _).2 ⟨_, UltClasses.cls_mem_j_of fun x hx => app_mem_Vs hm h1, rfl⟩⟩
  refine ⟨ρ, fun α' hα' => ?_, fun d hd => ?_⟩
  · obtain ⟨α, rfl⟩ := K.exists_eq_chk_of_isOrd hα'
    have hα := K.chkEmb.isOrd_iff.1 hα'
    obtain ⟨m, _, hm, h0, -⟩ := exists_isAlg_mem α
    obtain ⟨X, hX, hX'⟩ := exists_colSet hπ hG hP (isTrans_Vs hm.1)
    obtain ⟨c, -, hc⟩ := hπ.exists_jmap (succ α)
    have h1 : ∀ β, β ∈ succ α → π (TowerUF.incl hG (G.j β)) ∈ X := fun β hβ =>
      (hX _).2 ⟨_, (up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) G ![β, _]).2
        ((mem_succ.1 hβ).elim (fun h => isTrans_Vs hm.1 _ h0 _ h) fun h => h ▸ h0), rfl⟩
    have h2 : ∀ β, β ∈ succ α → ρ (G.j β) = col X (app c (K.chkEmb β)) := fun β hβ => by
      rw [hρ _ _ hX' (h1 β hβ), hc β hβ, TowerUF.incl_j]
    have h3 : ∀ β, β ∈ succ α → IsOrd (ρ (G.j β)) := fun β hβ => ρ.isOrd_iff.2
      ((up_j_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) G ![β]).2 (hα.succ.mem hβ))
    have h4 : ∀ x, x ∈ K.chkEmb (succ α) → x ⊆ col X (app c x) := fun x => by
      refine mem_induction (P := fun x => x ∈ K.chkEmb (succ α) → x ⊆ col X (app c x))
        (by prove_def) (fun x ih hx z hz => ?_) x
      obtain ⟨β, hβ, rfl⟩ := K.chkEmb.mem_map.1 hx
      obtain ⟨γ, hγ, rfl⟩ := K.chkEmb.mem_map.1 hz
      have hγ' := hα.succ.trans hγ hβ
      have h5 := ih _ hz (K.chkEmb.mem_iff.2 hγ')
      rw [← h2 γ hγ'] at h5
      rw [← h2 β hβ]
      refine (K.chkEmb.isOrd_iff.2 (hα.succ.mem hγ')).mem_of_subset_of_mem (h3 β hβ) h5 (ρ.mem_iff.2 ?_)
      exact (up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) G ![γ, β]).2 hγ
    have h5 := h4 _ (K.chkEmb.mem_iff.2 (mem_succ.2 (.inr rfl)))
    rw [← h2 α (mem_succ.2 (.inr rfl))] at h5
    rcases (hα'.subset_iff (h3 α (mem_succ.2 (.inr rfl)))).1 h5 with h | h
    · obtain ⟨d, -, hd⟩ := ρ.mem_map.1 h
      exact ⟨d, hd.symm⟩
    · exact ⟨_, h.symm⟩
  · have hd' : d ∈ G.j (Rl V) := by rwa [TowerUF.j_Rl']
    obtain ⟨m, _, hm, h1, -⟩ := exists_isAlg_mem (upair (Rl V) (Vs (omega : V)))
    have hN : IsTrans (Vs m) := isTrans_Vs hm.1
    have h2 : Rl V ∈ Vs m := hN _ h1 _ (mem_upair.2 (.inl rfl))
    have h3 : Vs (omega : V) ∈ Vs m := hN _ h1 _ (mem_upair.2 (.inr rfl))
    obtain ⟨X, hX, hX'⟩ := exists_colSet hπ hG hP hN
    have h4 : π (TowerUF.incl hG d) ∈ X := (hX _).2 ⟨d,
      (up_j_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) G ![Rl V, Vs m]).2 (hN _ h2) _ hd', rfl⟩
    have h5 : (Vs omega : K.Ext) ⊆ X := fun y hy => by
      rw [← K.chkEmb.map_Vs_omega] at hy
      obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 hy
      refine (hX _).2 ⟨G.j x, (up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) G ![x, Vs m]).2 (hN _ h3 _ hx), ?_⟩
      rw [TowerUF.incl_j]
      exact (hπ.j_Vs_omega hx).symm
    rw [hρ _ _ hX' h4]
    refine col_eq_self (isTrans_Vs isOrd_omega) h5 (Rl_subset_Vs_omega (hπ.emb.mem_Rl_iff.2 ?_))
    exact (TowerUF.up_incl_iff (P := fun _ c => c 0 ∈ Rl _) (by prove_up) hG ![d]).2 hd

end Limit

end DerivedModel
