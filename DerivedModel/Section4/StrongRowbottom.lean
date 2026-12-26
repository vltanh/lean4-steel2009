module

public import SetModel

/-!
# Homogeneous sets for normal measures

* `IsNrm κ U`: `U` is a normal ultrafilter on the inaccessible cardinal `κ`, given as a
  `κ`-complete ultrafilter on `V_κ` that contains `κ` and is closed under diagonal intersections.
* `IsUp r C g`: `g : r → C` is a strictly increasing function on the set `r` of ordinals.
* `IsNrm.exists_homog`: Rowbottom's theorem for the increasing functions on a finite set of
  ordinals.
* `IsNrm.exists_enum`: a set of measure one contains the values of a strictly increasing function
  on `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V] {n : ℕ}

/-- A normal ultrafilter on the inaccessible cardinal `κ`, as an ultrafilter on `V_κ`. -/
structure IsNrm (κ U : V) : Prop where
  inacc : IsInacc κ
  cm : IsCM κ (Vs κ) U
  self : κ ∈ U
  gt : ∀ γ, γ ∈ κ → sep κ (fun β => γ ∈ β) ∈ U
  diag : ∀ F, (∀ α, α ∈ κ → app F α ∈ U) → sep κ (fun β => ∀ α, α ∈ β → β ∈ app F α) ∈ U

/-- The function `g : r → C` is strictly increasing. -/
def IsUp (r C g : V) : Prop := IsFunc g r C ∧ ∀ a b, a ∈ r → b ∈ r → a ∈ b → app g a ∈ app g b

@[defn] protected theorem _root_.SetModel.DP.isUp {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => IsUp (f₁ c) (f₂ c) (f₃ c) := by
  unfold IsUp; prove_def

end Defs

/-- A set without one of its elements injects into the predecessor. -/
theorem leC_of_leC_succ [IsZF V] {r n a : V} (h : r ≼ᶜ succ n) (ha : a ∈ r) :
    sep r (fun x => x ≠ a) ≼ᶜ n := by
  classical
  obtain ⟨f, hf, hi⟩ := h
  refine leC_of (F := fun i => if app f i = n then app f a else app f i) (fun i hin => ?_)
    fun i j hin hjn h => ?_
  · obtain ⟨h1, h2⟩ := (mem_sep).1 hin
    split_ifs with h
    · exact (mem_succ.1 (hf.app_mem ha)).resolve_right fun h' => h2 (hi _ _ h1 ha (h.trans h'.symm))
    · exact (mem_succ.1 (hf.app_mem h1)).resolve_right h
  · obtain ⟨h3, h4⟩ := (mem_sep).1 hin
    obtain ⟨h5, h6⟩ := (mem_sep).1 hjn
    split_ifs at h with h1 h2 h2
    · exact hi _ _ h3 h5 (h1.trans h2.symm)
    · exact (h6 (hi _ _ h5 ha h.symm)).elim
    · exact (h4 (hi _ _ h3 ha h)).elim
    · exact hi _ _ h3 h5 h

namespace IsNrm

variable [IsZFC V] {κ U C r S : V}

theorem ult (h : IsNrm κ U) : IsUltOn (Vs κ) U := h.cm.isUltOn h.inacc.isLim h.inacc.2.1

theorem isOrd (h : IsNrm κ U) : IsOrd κ := h.inacc.isLim.1

/-- **Rowbottom's theorem.** For a normal ultrafilter `U` on `κ`, a finite set `r` of ordinals and a
set `S` there is a set `C ∈ U` such that `S` contains all the strictly increasing functions from `r`
to `C` or none of them. -/
theorem exists_homog (h : IsNrm κ U) {n : V} (hn : n ∈ (omega : V)) :
    ∀ r : V, (∀ a, a ∈ r → IsOrd a) → r ≼ᶜ n → ∀ S : V, ∃ C, C ∈ U ∧ C ⊆ κ ∧
      ((∀ g, IsUp r C g → g ∈ S) ∨ ∀ g, IsUp r C g → g ∉ S) := by
  have hU := h.ult
  -- the case of the empty set
  have h0 : ∀ r : V, (∀ a, a ∉ r) → ∀ S : V, ∃ C, C ∈ U ∧ C ⊆ κ ∧
      ((∀ g, IsUp r C g → g ∈ S) ∨ ∀ g, IsUp r C g → g ∉ S) := fun r hr S => by
    refine ⟨κ, h.self, Subset.refl _, ?_⟩
    by_cases h1 : ∃ g, IsUp r κ g ∧ g ∈ S
    · obtain ⟨g, hg, hgS⟩ := h1
      refine .inl fun g' hg' => ?_
      rwa [hg'.1.ext hg.1 fun a ha => (hr a ha).elim]
    · exact .inr fun g hg hgS => h1 ⟨g, hg, hgS⟩
  refine omega_induction (P := fun n => ∀ r : V, (∀ a, a ∈ r → IsOrd a) → r ≼ᶜ n → ∀ S : V, ∃ C, C ∈ U ∧
    C ⊆ κ ∧ ((∀ g, IsUp r C g → g ∈ S) ∨ ∀ g, IsUp r C g → g ∉ S)) (by prove_def)
    (fun r _ ⟨f, hf, _⟩ => h0 r fun a ha => notMem_empty _ (hf.app_mem ha))
    (fun n hn ih r hr hrn S => ?_) hn
  by_cases hne : ∀ a, a ∉ r
  · exact h0 r hne S
  push Not at hne
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨a, -, ha, hmin⟩ := (hr a₀ ha₀).exists_least (P := fun a => a ∈ r) ha₀
  let r' : V := sep r fun x => x ≠ a
  have hr'r : r' ⊆ r := fun x hx => ((mem_sep).1 hx).1
  have har : ∀ b, b ∈ r' → a ∈ b := fun b hb => by
    obtain ⟨h1, h2⟩ := (mem_sep).1 hb
    rcases IsOrd.trichotomy (hr a ha) (hr b h1) with h3 | h3 | h3
    · exact h3
    · exact (h2 h3.symm).elim
    · exact (hmin b h3 h1).elim
  let Sα : V → V := fun α => sep (funcs r' κ) fun g' => ∀ g, g ∈ funcs r κ → app g a = α →
    rst g r' = g' → g ∈ S
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun α C => C ∈ U ∧ C ⊆ κ ∧
    ((∀ g, IsUp r' C g → g ∈ sep (funcs r' κ) fun g' => ∀ g, g ∈ funcs r κ → app g a = α →
      rst g r' = g' → g ∈ S) ∨ ∀ g, IsUp r' C g → g ∉ sep (funcs r' κ) fun g' =>
        ∀ g, g ∈ funcs r κ → app g a = α → rst g r' = g' → g ∈ S)) κ
    fun α _ => ih r' (fun b hb => hr b (hr'r b hb)) (leC_of_leC_succ hrn ha) (Sα α)
  have hD := h.diag F fun α hα => (hF α hα).1
  let A : V := sep κ fun α => ∀ g, IsUp r' (app F α) g → ∀ g', g' ∈ funcs r κ → app g' a = α →
    rst g' r' = g → g' ∈ S
  -- the initial value and the rest of an increasing function
  have key : ∀ {C g}, C ⊆ sep κ (fun β => ∀ α, α ∈ β → β ∈ app F α) → IsUp r C g →
      app g a ∈ C ∧ app g a ∈ κ ∧ g ∈ funcs r κ ∧ IsUp r' (app F (app g a)) (rst g r') :=
    fun {C g} hC hg => by
      have h1 := hg.1.app_mem ha
      refine ⟨h1, ((mem_sep).1 (hC _ h1)).1, mem_funcs.2 (hg.1.isFn.isFunc fun b hb =>
        ((mem_sep).1 (hC _ (hg.1.app_mem hb))).1), ⟨?_, fun b b' hb hb' hbb => ?_⟩⟩
      · refine (hg.1.rst hr'r).isFn.isFunc fun b hb => ?_
        rw [hg.1.app_rst hr'r hb]
        exact ((mem_sep).1 (hC _ (hg.1.app_mem (hr'r b hb)))).2 _ (hg.2 a b ha (hr'r b hb) (har b hb))
      · rw [hg.1.app_rst hr'r hb, hg.1.app_rst hr'r hb']
        exact hg.2 b b' (hr'r b hb) (hr'r b' hb') hbb
  by_cases hA : A ∈ U
  · refine ⟨_, hU.inter _ _ hD hA, fun x hx => ((mem_sep).1 (mem_inter.1 hx).1).1, .inl fun g hg => ?_⟩
    obtain ⟨h1, -, h3, h4⟩ := key (fun x hx => (mem_inter.1 hx).1) hg
    exact ((mem_sep).1 (mem_inter.1 h1).2).2 _ h4 g h3 rfl rfl
  · have hA' := (hU.dich A fun x hx =>
      ord_mem_Vs h.inacc.isLim ((mem_sep).1 hx).1).resolve_left hA
    refine ⟨_, hU.inter _ _ hD hA', fun x hx => ((mem_sep).1 (mem_inter.1 hx).1).1,
      .inr fun g hg hgS => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := key (fun x hx => (mem_inter.1 hx).1) hg
    refine (mem_sdiff.1 (mem_inter.1 h1).2).2 ((mem_sep).2 ⟨h2, fun g₁ hg₁ g₂ hg₂ h5 h6 => ?_⟩)
    rcases (hF _ h2).2.2 with h7 | h7
    · exact ((mem_sep).1 (h7 _ hg₁)).2 g₂ hg₂ h5 h6
    · refine (h7 _ h4 ((mem_sep).2 ⟨mem_funcs.2 (h4.1.isFn.isFunc fun b hb =>
        (hF _ h2).2.1 _ (h4.1.app_mem hb)), fun g₃ hg₃ h8 h9 => ?_⟩)).elim
      rwa [(mem_funcs.1 hg₃).ext (mem_funcs.1 h3) fun b hb => ?_]
      by_cases hba : b = a
      · rw [hba, h8]
      · have hb' : b ∈ r' := (mem_sep).2 ⟨hb, hba⟩
        rw [← (mem_funcs.1 hg₃).app_rst hr'r hb', h9, (mem_funcs.1 h3).app_rst hr'r hb']

/-- A set of measure one contains the values of a strictly increasing function on `κ`. -/
theorem exists_enum (h : IsNrm κ U) (hC : C ∈ U) (hCκ : C ⊆ κ) : ∃ c, IsUp κ C c := by
  let H : V → V → V := fun x g => lst fun β => β ∈ C ∧ ∀ ξ, ξ ∈ x → app g ξ ∈ β
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by simp only [H]; prove_def
  have hr : DT fun c : Fin 1 → V => recV H (c 0) := by simp only [H]; prove_def
  have hr' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => recV H (f c) := fun hf =>
    hr.subst (t := fun _ => _) fun _ => hf
  have key : ∀ α, IsOrd α → α ∈ κ → recV H α ∈ C ∧ ∀ ξ, ξ ∈ α → recV H ξ ∈ recV H α := fun α hα =>
    hα.induction (P := fun α => α ∈ κ → recV H α ∈ C ∧ ∀ ξ, ξ ∈ α → recV H ξ ∈ recV H α)
      (fun α hα ih hακ => by
        have h1 : ∀ ξ, ξ ∈ α → recV H ξ ∈ C := fun ξ hξ => (ih ξ hξ (h.isOrd.trans hξ hακ)).1
        have h2 : IsFunc (lam α (recV H)) α κ := (isFn_lam _).isFunc fun ξ hξ => by
          rw [app_lam hξ]; exact hCκ _ (h1 ξ hξ)
        obtain ⟨β, hβ, h3⟩ := h.inacc.1.2 α hακ _ h2
        obtain ⟨γ, hγ⟩ := h.cm.exists_mem (ord_mem_Vs h.inacc.isLim (empty_mem_lim h.inacc.isLim))
          (h.ult.inter _ _ hC (h.gt β hβ))
        obtain ⟨hγC, hγ⟩ := mem_inter.1 hγ
        obtain ⟨hγκ, hγ⟩ := (mem_sep).1 hγ
        have h4 := (lst_spec (P := fun β => β ∈ C ∧ ∀ ξ, ξ ∈ α → app (lam α (recV H)) ξ ∈ β)
          (h.isOrd.mem hγκ) ⟨hγC, fun ξ hξ => (h.isOrd.mem hγκ).trans (h3 ξ hξ) hγ⟩
          (by prove_def)).2.1
        rw [recV_eq α hH]
        refine ⟨h4.1, fun ξ hξ => ?_⟩
        have h5 := h4.2 ξ hξ
        rwa [app_lam hξ] at h5) (by prove_def)
  refine ⟨lam κ (recV H), (isFn_lam _).isFunc fun α hα => ?_, fun a b ha hb hab => ?_⟩
  · rw [app_lam hα]; exact (key α (h.isOrd.mem hα) hα).1
  · rw [app_lam ha, app_lam hb]; exact (key b (h.isOrd.mem hb) hb).2 a hab

end IsNrm

end DerivedModel
