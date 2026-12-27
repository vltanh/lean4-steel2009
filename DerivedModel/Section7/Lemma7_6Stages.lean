module

public import DerivedModel.Section5.Corollary5_6
public import DerivedModel.Section7.Lemma7_6Ultrafilter

/-!
# The ultrapowers at the Woodin cardinals below `l`

Let `G` be an ultrafilter on the tower `ℚ_{<l}` whose restriction to `ℚ_{<δ}` is generic for certain
Woodin cardinals `δ < l`. This module relates `Ult(V, G)` and the ultrapowers `Ult(V, G ∩ ℚ_{<δ})`,
as in the proof of Lemma 7.6 of J. R. Steel, *The derived model theorem*.

* `TowerUF.incl`: the natural embedding `σ : Ult(V, J₁) → Ult(V, J₂)` for `J₁ ⊆ J₂`, with
  `σ([f]) = [f]`. It is elementary (`TowerUF.up_incl_iff`) and commutes with the embeddings of `V`
  (`TowerUF.incl_j`).
* `TowerStage G δ`: a Woodin cardinal `δ` with a generic filter `J = G ∩ ℚ_{<δ}` and the collapse
  `π` of `Ult(V, J)`. `TowerStage.incl` is the embedding `σ`, `TowerStage.incl₂` the embedding
  `i_{γ,δ}`.
* `TowerStage.E`: the embedding of `V[J]` in an outer model that contains `G`.
  `TowerStage.step`: the embedding of `V[G ∩ ℚ_{<γ}]` in `V[G ∩ ℚ_{<δ}]`.
* `TowerStage.realOf`: a real `d` of `Ult(V, J)` and its image `σ(d)` are the same real.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel.TowerUF

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {J₁ J₂ J₃ : TowerUF V}

/-- A function of the ultrapower by a smaller family. -/
def Fnc.lift (h : J₁.J ⊆ J₂.J) (f : J₁.Fnc) : J₂.Fnc :=
  ⟨f.val, let ⟨a, ha, h1⟩ := f.property; ⟨a, h ha, h1⟩⟩

theorem Fnc.lift_ev (h : J₁.J ⊆ J₂.J) (f : J₁.Fnc) (x : V) : (f.lift h).ev x = f.ev x := rfl

theorem AE.lift {n : ℕ} {P : (Fin n → V) → Prop} {f : Fin n → J₁.Fnc} (h : J₁.J ⊆ J₂.J)
    (h1 : J₁.AE P f) : J₂.AE P fun i => (f i).lift h :=
  let ⟨c, hc, h2, h3⟩ := h1; ⟨c, h hc, h2, h3⟩

theorem aE_lift_iff {n : ℕ} {P : (Fin n → V) → Prop} (hP : DP P) {f : Fin n → J₁.Fnc}
    (h : J₁.J ⊆ J₂.J) : J₂.AE P (fun i => (f i).lift h) ↔ J₁.AE P f := by
  refine ⟨fun h1 => (aE_or_not hP f).resolve_right fun h2 => ?_, fun h1 => h1.lift h⟩
  exact (aE_not_iff hP _).1 (h2.lift h) h1

/-- The natural embedding `σ` between the ultrapowers by `J₁ ⊆ J₂`: `σ([f]) = [f]`. -/
def incl (h : J₁.J ⊆ J₂.J) : J₁.Ult → J₂.Ult :=
  Quotient.lift (fun f => J₂.cls (f.lift h)) fun _ _ ⟨c, hc, h1, h2, h3⟩ =>
    cls_eq.2 ⟨c, h hc, h1, h2, h3⟩

theorem incl_cls (h : J₁.J ⊆ J₂.J) (f : J₁.Fnc) : incl h (J₁.cls f) = J₂.cls (f.lift h) := rfl

/-- The embedding `σ` is elementary. -/
theorem up_incl_iff {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP.{u} P)
    (h : J₁.J ⊆ J₂.J) (v : Fin n → J₁.Ult) :
    P ⟨J₂.Ult⟩ (fun i => incl h (v i)) ↔ P ⟨J₁.Ult⟩ v := by
  choose f hf using fun i => J₁.cls_surjective (v i)
  obtain rfl : (fun i => J₁.cls (f i)) = v := funext hf
  have hd : DP (P ⟨V⟩) := by
    obtain ⟨φ, hφ⟩ := hP
    exact (DP.of_formula φ).congr fun c => hφ ⟨V⟩ c
  exact (up_cls_iff hP J₂ fun i => (f i).lift h).trans ((aE_lift_iff hd h).trans (up_cls_iff hP J₁ f).symm)

theorem incl_mem_iff (h : J₁.J ⊆ J₂.J) {x y : J₁.Ult} : incl h x ∈ incl h y ↔ x ∈ y :=
  up_incl_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) h ![x, y]

theorem incl_inj (h : J₁.J ⊆ J₂.J) {x y : J₁.Ult} : incl h x = incl h y ↔ x = y :=
  up_incl_iff (P := fun _ c => c 0 = c 1) (by prove_up) h ![x, y]

/-- The embedding `σ` commutes with the embeddings of `V`. -/
theorem incl_j (h : J₁.J ⊆ J₂.J) (x : V) : incl h (J₁.j x) = J₂.j x := by
  refine cls_eq.2 ?_
  obtain ⟨c, hc, h1, h2⟩ := J₂.dir _ _ ((J₁.cst x).lift h).dm_mem (J₂.cst x).dm_mem
  exact ⟨c, hc, h1, h2, fun z hz => by
    rw [J₂.cst_ev x h2 hz, Fnc.lift_ev]; exact J₁.cst_ev x h1 hz⟩

theorem incl_incl (h : J₁.J ⊆ J₂.J) (h' : J₂.J ⊆ J₃.J) (x : J₁.Ult) :
    incl h' (incl h x) = incl (h.trans h') x := by
  obtain ⟨f, rfl⟩ := J₁.cls_surjective x
  rfl

end SetModel.TowerUF

namespace DerivedModel

universe u

section Images

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZF V] [IsZF U] {i : EndEmb V U}
  {ℙ ℚ : ForcingNotion V} {k : Generic ℙ} {k' : Generic ℚ} {x y : U}

/-- The embeddings of `V[k] ⊆ V[k']` in an outer model agree. -/
theorem emb_emb_isImg (h : IsImg i k x) (h' : IsImg i k' y) {s : k'.Ext} (hs : IsImg k'.chkEmb k s)
    (he : IsImg.emb h' s = x) (w : k.Ext) : IsImg.emb h' (IsImg.emb hs w) = IsImg.emb h w := by
  obtain ⟨a, rfl⟩ := k.val_surjective w
  rw [IsImg.emb_val, (IsImg.emb h').map_ev, he, IsImg.emb_chk, IsImg.emb_val]

end Images

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A Woodin cardinal `δ` such that `J = G ∩ ℚ_{<δ}` is generic, with the collapse `π` of the
generic ultrapower `Ult(V, J)`. -/
structure TowerStage (G : TowerUF V) (δ : V) where
  lim : IsLim δ
  woodin : IsWoodin δ
  J : Generic (towerQ δ lim)
  mem_J : ∀ a, a ∈ J ↔ a ∈ G.J ∧ a ∈ condQ δ
  π : (J.uf (.countable lim)).Ult → J.Ext
  col : J.IsCollapse (.countable lim) π

variable {G : TowerUF V} {l γ δ : V}

theorem exists_towerStage (hδ : IsWoodin δ) (hl : IsLim δ) {J : Generic (towerQ δ hl)}
    (hJ : ∀ a, a ∈ J ↔ a ∈ G.J ∧ a ∈ condQ δ) : Nonempty (TowerStage G δ) :=
  let ⟨π, hπ⟩ := Generic.exists_isCollapse hl hδ.hasStrongEmb J
  ⟨⟨hl, hδ, J, hJ, π, hπ⟩⟩

theorem condQ_mono (hγ : IsOrd γ) (hδ : IsOrd δ) (h : γ ⊆ δ) : condQ γ ⊆ condQ δ := fun _ ha =>
  mem_condQ.2 ⟨Vs_mono hγ hδ h _ (mem_condQ.1 ha).1, (mem_condQ.1 ha).2⟩

namespace TowerStage

variable (s : TowerStage G γ) (t : TowerStage G δ)

/-- The ultrafilter `G ∩ ℚ_{<δ}`. -/
noncomputable abbrev uf : TowerUF V := s.J.uf (.countable s.lim)

/-- The ultrapower `Ult(V, G ∩ ℚ_{<δ})`. -/
abbrev M : Type u := s.uf.Ult

theorem uf_sub : s.uf.J ⊆ G.J := fun a ha => ((s.mem_J a).1 ha).1

/-- The embedding `σ : Ult(V, G ∩ ℚ_{<δ}) → Ult(V, G)`. -/
noncomputable def incl : s.M → G.Ult := TowerUF.incl s.uf_sub

variable {s t} in
theorem uf_sub₂ (h : γ ⊆ δ) : s.uf.J ⊆ t.uf.J := fun a ha =>
  (t.mem_J a).2 ⟨((s.mem_J a).1 ha).1, condQ_mono s.lim.1 t.lim.1 h _ ((s.mem_J a).1 ha).2⟩

/-- The embedding `i_{γ,δ} : Ult(V, G ∩ ℚ_{<γ}) → Ult(V, G ∩ ℚ_{<δ})`. -/
noncomputable def incl₂ (h : γ ⊆ δ) : s.M → t.M := TowerUF.incl (uf_sub₂ h)

theorem incl_incl₂ (h : γ ⊆ δ) (x : s.M) : t.incl (s.incl₂ t h x) = s.incl x :=
  TowerUF.incl_incl _ _ x

theorem incl_j (x : V) : s.incl (s.uf.j x) = G.j x := TowerUF.incl_j _ x

theorem incl₂_j (h : γ ⊆ δ) (x : V) : s.incl₂ t h (s.uf.j x) = t.uf.j x := TowerUF.incl_j _ x

theorem incl_mem_iff {x y : s.M} : s.incl x ∈ s.incl y ↔ x ∈ y := TowerUF.incl_mem_iff _

theorem incl_inj {x y : s.M} : s.incl x = s.incl y ↔ x = y := TowerUF.incl_inj _

/-- An element of `Ult(V, G)` belongs to the range of `σ` if one of its functions has a domain in
`ℚ_{<δ}`. -/
theorem exists_incl {f : G.Fnc} (h : dom f.val ∈ condQ δ) : ∃ d : t.M, G.cls f = t.incl d :=
  ⟨t.uf.cls ⟨f.val, dom f.val, (t.mem_J _).2 ⟨f.dm_mem, h⟩, f.isFn⟩, rfl⟩

variable {s t} in
/-- The filter `G ∩ ℚ_{<γ}` belongs to `V[G ∩ ℚ_{<δ}]`. -/
theorem isImg₂ (h : γ ⊆ δ) : IsImg t.J.chkEmb s.J (t.J.gen ∩ t.J.chkEmb (condQ γ)) := fun u => by
  rw [mem_inter, t.J.mem_gen]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h1⟩
    exact ⟨p, (s.mem_J p).2 ⟨((t.mem_J p).1 hp).1, t.J.chkEmb.mem_iff.1 h1⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, uf_sub₂ h hp, rfl⟩, t.J.chkEmb.mem_iff.2 ((s.mem_J p).1 hp).2⟩

/-- The embedding of `V[G ∩ ℚ_{<γ}]` in `V[G ∩ ℚ_{<δ}]`. -/
noncomputable def step (h : γ ⊆ δ) : EndEmb s.J.Ext t.J.Ext := IsImg.emb (isImg₂ (s := s) (t := t) h)

theorem step_chk (h : γ ⊆ δ) (x : V) : s.step t h (s.J.chkEmb x) = t.J.chkEmb x := IsImg.emb_chk _ x

/-! ### The outer model -/

variable {U : Type u} [L.Structure U] [IsZF U] {i : EndEmb V U} {g : U}

variable {s} in
/-- The filter `G ∩ ℚ_{<δ}` belongs to every outer model that contains `G`. -/
theorem isImg (hl : IsOrd l) (hγ : γ ∈ l) (hg : ∀ a, a ∈ G.J ↔ a ∈ condQ l ∧ i a ∈ g) :
    IsImg i s.J (g ∩ i (condQ γ)) := fun u => by
  rw [mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 h2
    exact ⟨a, (s.mem_J a).2 ⟨(hg a).2 ⟨condQ_mono s.lim.1 hl (hl.1 _ hγ) _ ha, h1⟩, ha⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := (s.mem_J a).1 ha
    exact ⟨((hg a).1 h1).2, i.mem_iff.2 h2⟩

/-- The embedding of `V[G ∩ ℚ_{<δ}]` in the outer model. -/
noncomputable def E (hl : IsOrd l) (hγ : γ ∈ l) (hg : ∀ a, a ∈ G.J ↔ a ∈ condQ l ∧ i a ∈ g) :
    EndEmb s.J.Ext U := IsImg.emb (s.isImg hl hγ hg)

variable (hl : IsOrd l) (hγ : γ ∈ l) (hδ : δ ∈ l) (hg : ∀ a, a ∈ G.J ↔ a ∈ condQ l ∧ i a ∈ g)

theorem E_chk (x : V) : s.E hl hγ hg (s.J.chkEmb x) = i x := IsImg.emb_chk _ x

theorem E_step (h : γ ⊆ δ) (x : s.J.Ext) : t.E hl hδ hg (s.step t h x) = s.E hl hγ hg x := by
  refine emb_emb_isImg _ _ _ ?_ x
  refine SetModel.ext fun u => ?_
  rw [(IsImg.emb _).map_inter, IsImg.emb_gen, IsImg.emb_chk, mem_inter, mem_inter, mem_inter]
  exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, i.subset_iff.2 (condQ_mono s.lim.1 t.lim.1 h) _ h1.2⟩, h1.2⟩⟩

/-! ### The reals -/

theorem hasStrongEmb {G : TowerUF V} (s : TowerStage G γ) : HasStrongEmb γ := s.woodin.hasStrongEmb

theorem π_j_omega {n : V} (hn : n ∈ (omega : V)) : s.π (s.uf.j n) = s.J.chkEmb n := s.col.j_omega hn

theorem incl_mem_Rl {d : s.M} : s.incl d ∈ Rl G.Ult ↔ d ∈ Rl s.M :=
  TowerUF.up_incl_iff (P := fun _ c => c 0 ∈ Rl _) (by prove_up) s.uf_sub ![d]

/-- The reals of `V[J]` are the reals of `Ult(V, J)`. -/
theorem exists_real_eq {x : s.J.Ext} (hx : x ∈ Rl s.J.Ext) : ∃ d, d ∈ Rl s.M ∧ x = s.π d := by
  have hx' := mem_Rl.1 hx
  obtain ⟨d, rfl⟩ := s.col.exists_eq_of_isFn s.lim s.hasStrongEmb hx'.isFn fun n hn => by
    obtain ⟨m, hm, h1⟩ := s.J.chkEmb.exists_omega (hx'.app_mem hn)
    exact ⟨s.uf.j m, (s.π_j_omega hm).trans h1.symm⟩
  exact ⟨d, s.col.emb.mem_Rl_iff.1 hx, rfl⟩

/-- **The reals.** A real `d` of `Ult(V, J)` is mapped by `σ` to the real of `Ult(V, G)` that is
equal to the image of `d` in the outer model. -/
theorem realOf {d : s.M} (hd : d ∈ Rl s.M) : RealOf G i (s.incl d) (s.E hl hγ hg (s.π d)) := by
  refine ⟨s.incl_mem_Rl.2 hd, (s.E hl hγ hg).mem_Rl_iff.2 (s.col.emb.mem_Rl_iff.2 hd), fun n m hn hm => ?_⟩
  rw [← s.E_chk hl hγ hg, ← s.E_chk hl hγ hg, ← (s.E hl hγ hg).map_app, (s.E hl hγ hg).eq_iff,
    ← s.π_j_omega hn, ← s.π_j_omega hm, ← s.incl_j, ← s.incl_j]
  have h1 : app (s.π d) (s.π (s.uf.j n)) = s.π (app d (s.uf.j n)) := (s.col.emb.map_app _ _).symm
  rw [h1]
  refine (s.col.emb.eq_iff (x := app d (s.uf.j n)) (y := s.uf.j m)).trans ?_
  exact (TowerUF.up_incl_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) s.uf_sub
    ![d, s.uf.j n, s.uf.j m]).symm

end TowerStage

end Defs

/-- A real of `Ult(V, G)` is equal to at most one real of the outer model. -/
theorem RealOf.unique {V U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZF U] {G : TowerUF V}
    {i : EndEmb V U} {d : G.Ult} {x y : U} (hx : RealOf G i d x) (hy : RealOf G i d y) : x = y :=
  real_ext i hx.2.1 hy.2.1 fun n m hn hm => by
    rw [(mem_Rl.1 hx.2.1).opair_mem_iff (i.mem_omega_iff.2 hn),
      (mem_Rl.1 hy.2.1).opair_mem_iff (i.mem_omega_iff.2 hn), eq_comm, hx.2.2 n m hn hm, eq_comm (a := i m),
      hy.2.2 n m hn hm]

end DerivedModel
