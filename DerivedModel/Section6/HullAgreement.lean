module

public import DerivedModel.Section6.RstarForcing
public import DerivedModel.Section6.HullSpan

/-!
# Two elementary submodels with the same subsets of `V_l`

Let `M ⊆ M₁` be elementary submodels of the universe `W` with the same subsets of `V_l`, where `l`
is a limit ordinal in `M`. The collapses of `M` and `M₁` agree on these sets (`col_eq_col`), and a
filter on `Col(ω, <l)` that is generic over the collapse of `M` is generic over the collapse of `M₁`
and gives the same reals `ℝ*` (`exists_generic_of_agree`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W]

theorem colP_subset_Vs [IsZF W] {l : W} (hl : IsLim l) (hω : omega ∈ l) : colP l ⊆ Vs l := fun p hp =>
  fins_subset_Vs hl p (fins_mono (fun z hz => by
    obtain ⟨β, n, v, ⟨hβ, hn, hv⟩, rfl⟩ := mem_colS.1 hz
    have h1 : ∀ {α}, α ∈ l → α ∈ Vs l := fun h => ord_mem_Vs hl h
    exact opair_mem_Vs hl (opair_mem_Vs hl (h1 hβ) (h1 (hl.1.trans hn hω))) (h1 hv)) p (mem_colP.1 hp).1)

/-- The collapses of two sets with the same elements in `V_l` agree on the subsets of `V_l`. -/
theorem col_eq_col [IsZF W] {m m₁ l x : W} (hl : IsOrd l) (h : ∀ z, z ∈ Vs l → (z ∈ m ↔ z ∈ m₁))
    (hx : x ⊆ Vs l) : col m x = col m₁ x := by
  refine mem_induction (P := fun x => x ⊆ Vs l → col m x = col m₁ x) (by prove_def)
    (fun x ih hx => SetModel.ext fun z => ?_) x hx
  rw [mem_col, mem_col]
  have h1 : ∀ y, y ∈ x → col m y = col m₁ y := fun y hy =>
    ih y hy fun z hz => (isTrans_Vs hl) y (hx y hy) z hz
  constructor
  · rintro ⟨y, hy, hym, rfl⟩
    exact ⟨y, hy, (h y (hx y hy)).1 hym, h1 y hy⟩
  · rintro ⟨y, hy, hym, rfl⟩
    exact ⟨y, hy, (h y (hx y hy)).2 hym, (h1 y hy).symm⟩

section Agree

variable [IsZFC W] {M M₁ : L.ElementarySubstructure W} {m m₁ l : W} (hm : ∀ x, x ∈ m ↔ x ∈ M)
  (hm₁ : ∀ x, x ∈ m₁ ↔ x ∈ M₁) (hsub : ∀ x, x ∈ M → x ∈ M₁) (hlM : l ∈ M) (hl : IsLim l)
  (hω : omega ∈ l)
  (hag : ∀ x, x ∈ M₁ → x ⊆ Vs l → x ∈ M)

theorem mem_colP_sub {M : L.ElementarySubstructure W} (hlM : l ∈ M) {p : M} :
    p ∈ colP (⟨l, hlM⟩ : M) ↔ (p : W) ∈ colP l :=
  (UP.map_iff (P := fun _ c => c 0 ∈ colP (c 1)) (by prove_up) (Sub.inc M) ![p, ⟨l, hlM⟩]).symm

theorem le_colR_sub {M : L.ElementarySubstructure W} (hlM : l ∈ M) {p q : M} :
    Le (colP (⟨l, hlM⟩ : M)) (colR ⟨l, hlM⟩) p q ↔ Le (colP l) (colR l) (p : W) q :=
  (UP.map_iff (P := fun _ c => Le (colP (c 2)) (colR (c 2)) (c 0) (c 1)) (by prove_up) (Sub.inc M)
    ![p, q, ⟨l, hlM⟩]).symm

include hm hm₁ hsub hl hω hag

theorem exists_generic_of_agree (H : Generic (levyCol (⟨l, hlM⟩ : M))) {S : W}
    (hS : IsImg (Sub.colEmb m hm) H S) :
    ∃ (H₁ : Generic (levyCol (⟨l, hsub l hlM⟩ : M₁))) (hS₁ : IsImg (Sub.colEmb m₁ hm₁) H₁ S),
      ∀ x, x ∈ hS₁.emb (Rstar H₁) ↔ x ∈ Rl W ∧
        ∃ β, β ∈ (⟨l, hlM⟩ : M) ∧ InExt (Sub.colEmb m hm) (S ∩ Sub.colEmb m hm (colP β)) x := by
  have hP : ∀ {p}, p ∈ colP l → p ⊆ Vs l := fun hp =>
    isTrans_Vs hl.1 _ (colP_subset_Vs hl hω _ hp)
  have h1 : ∀ {p : M₁}, p ∈ colP (⟨l, hsub l hlM⟩ : M₁) → (p : W) ∈ M := fun hp =>
    hag _ (Subtype.property _) (hP ((mem_colP_sub _).1 hp))
  have hmm : ∀ z, z ∈ Vs l → (z ∈ m ↔ z ∈ m₁) := fun z hz => by
    rw [hm, hm₁]; exact ⟨hsub z, fun h => hag z h (isTrans_Vs hl.1 _ hz)⟩
  let H₁ : Generic (levyCol (⟨l, hsub l hlM⟩ : M₁)) :=
    { carrier := {p | ∃ p' : M, (p' : W) = p ∧ p' ∈ H}
      mem_P := by
        rintro p ⟨p', h2, h3⟩
        exact (mem_colP_sub _).2 (h2 ▸ (mem_colP_sub hlM).1 (H.mem_P h3))
      up := by
        rintro p q ⟨p', h2, h3⟩ hpq
        have h4 := h1 hpq.2.1
        refine ⟨⟨q, h4⟩, rfl, H.up h3 ((le_colR_sub hlM).2 ?_)⟩
        have h5 := (le_colR_sub (hsub l hlM)).1 hpq
        rwa [← h2] at h5
      dir := by
        rintro p q ⟨p', h2, h3⟩ ⟨q', h4, h5⟩
        obtain ⟨r, hr, h6, h7⟩ := H.dir h3 h5
        refine ⟨⟨r, hsub _ r.property⟩, ⟨r, rfl, hr⟩, (le_colR_sub (hsub l hlM)).2 ?_,
          (le_colR_sub (hsub l hlM)).2 ?_⟩
        · rw [← h2]; exact (le_colR_sub hlM).1 h6
        · rw [← h4]; exact (le_colR_sub hlM).1 h7
      meets := fun D hD => by
        have hcM : colP l ∈ M := UT.mem_sub (f := fun _ c => colP (c 0)) (by prove_up) M ![l]
          (by intro i; fin_cases i; exact hlM)
        have h2 : (D : W) ∩ colP l ∈ M := hag _ (Sub.inter_mem D.property (hsub _ hcM))
          fun z hz => colP_subset_Vs hl hω z (mem_inter.1 hz).2
        have h3 : ∀ p, p ∈ colP l → p ∈ M₁ → ∃ d, d ∈ M₁ ∧ d ∈ (D : W) ∩ colP l ∧
            Le (colP l) (colR l) d p := fun p hp hpM => by
          obtain ⟨d, hd, h4⟩ := hD ⟨p, hpM⟩ ((mem_colP_sub _).2 hp)
          have h5 := (le_colR_sub (hsub l hlM)).1 h4
          exact ⟨d, d.property, mem_inter.2 ⟨Sub.coe_mem.2 hd, h5.1⟩, h5⟩
        obtain ⟨d, hd, hdH⟩ := H.meets ⟨_, h2⟩ fun p hp => by
          have hp' := (mem_colP_sub hlM).1 hp
          obtain ⟨d, hdM, hd, h4⟩ := h3 p hp' (hsub _ p.property)
          have h5 : d ∈ M := hag d hdM (hP (mem_inter.1 hd).2)
          exact ⟨⟨d, h5⟩, Sub.coe_mem.1 hd, (le_colR_sub hlM).2 h4⟩
        exact ⟨⟨d, hsub _ d.property⟩, Sub.coe_mem.1 (mem_inter.1 (Sub.coe_mem.2 hd)).1, d, rfl, hdH⟩ }
  have hS₁ : IsImg (Sub.colEmb m₁ hm₁) H₁ S := fun u => by
    rw [hS u]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨q, hsub _ q.property⟩, ⟨q, rfl, hq⟩, ?_⟩
      rw [Sub.colEmb_apply, Sub.colEmb_apply]
      exact col_eq_col hl.1 hmm (hP ((mem_colP_sub hlM).1 (H.mem_P hq)))
    · rintro ⟨q, ⟨q', h2, hq⟩, rfl⟩
      refine ⟨q', hq, ?_⟩
      rw [Sub.colEmb_apply, Sub.colEmb_apply, ← h2]
      exact (col_eq_col hl.1 hmm (hP ((mem_colP_sub hlM).1 (H.mem_P hq)))).symm
  refine ⟨H₁, hS₁, fun x => ?_⟩
  have hl' : IsOrd (⟨l, hlM⟩ : M) :=
    (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc M) ![⟨l, hlM⟩]).1 hl.1
  have hl₁ : IsOrd (⟨l, hsub l hlM⟩ : M₁) :=
    (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc M₁) ![⟨l, hsub l hlM⟩]).1 hl.1
  rw [← symR_gen hl₁, hS₁.emb.map_symR, hS₁.emb_chk, hS₁.emb_chk, hS₁.emb_gen]
  refine Iff.trans (iff_of_eq (congrArg (x ∈ ·) ?_)) (hS.mem_symR hl')
  have h5 : ((symD (⟨l, hsub l hlM⟩ : M₁) : M₁) : W) = symD l :=
    UT.map_eq (f := fun _ c => symD (c 0)) (by prove_up) (Sub.inc M₁) ![⟨l, hsub l hlM⟩]
  have h6 : ((symD (⟨l, hlM⟩ : M) : M) : W) = symD l :=
    UT.map_eq (f := fun _ c => symD (c 0)) (by prove_up) (Sub.inc M) ![⟨l, hlM⟩]
  rw [Sub.colEmb_apply, Sub.colEmb_apply, Sub.colEmb_apply, Sub.colEmb_apply, h5, h6]
  have h7 : ∀ t, t ∈ symD l → t ⊆ Vs l := fun t ht z hz => by
    obtain ⟨a, p, ha, hp, rfl⟩ := mem_prod.1 (mem_power.1 ht z hz)
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_prod.1 ha
    have h8 : ∀ {i}, i ∈ (omega : W) → i ∈ Vs l := fun hi => ord_mem_Vs hl (hl.1.trans hi hω)
    exact opair_mem_Vs hl (opair_mem_Vs hl (h8 hi) (h8 hj)) (colP_subset_Vs hl hω p hp)
  have h8 : col m₁ l = col m l := (col_eq_col hl.1 hmm fun z hz => ord_mem_Vs hl hz).symm
  have h9 : col m₁ (symD l) = col m (symD l) := SetModel.ext fun z => by
    rw [mem_col, mem_col]
    constructor
    · rintro ⟨y, hy, hym, rfl⟩
      exact ⟨y, hy, (hm _).2 (hag y ((hm₁ _).1 hym) (h7 y hy)), (col_eq_col hl.1 hmm (h7 y hy)).symm⟩
    · rintro ⟨y, hy, hym, rfl⟩
      exact ⟨y, hy, (hm₁ _).2 (hsub _ ((hm _).1 hym)), col_eq_col hl.1 hmm (h7 y hy)⟩
  rw [h8, h9]

end Agree

end DerivedModel
