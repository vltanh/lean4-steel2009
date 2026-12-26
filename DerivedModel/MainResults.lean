module

public import DerivedModel.MainResultsTransfer
public import DerivedModel.Section5.Theorem5_3
public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section9.Theorem9_3
public import SetModel.Forcing.GenericExtension

/-!
# The main results

The main results of J. R. Steel, *The derived model theorem*, for an arbitrary generic extension
`W = V[J]`, given by its defining property `IsGenExt`. The sections of the library prove them for the
constructed extensions.

* `IsInterm J i α k e`: the model `U`, with the embedding `k` of `V`, is the extension `V[J ↾ α]`, where
  `J ↾ α = J ∩ Col(ω, <α)`, and `e` is its inclusion in `W = V[J]`.
* `IsRStar l J i r`: the set `r` of `W` is `ℝ*`, the set of the reals that belong to `V[J ↾ α]` for
  some `α < l`.
* `AbsComplE κ X Y Z T U`: the trees `T` on `X × Y` and `U` on `X × Z` are `κ`-absolute complements.
* `IsHomStar l J i r h`: the set `h` of `W` is `Hom*`, the set of the sets `p[T] ∩ ℝ*`, for the trees `T`
  of some `V[J ↾ α]`, `α < l`, that are `l`-absolutely complemented there.
* `DM r h` is the model `L(r, h)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The model `U`, with the embedding `k` of `V`, is the generic extension of `V` by the filter
`J ∩ Col(ω, <α)`, and `e` embeds it over `V` as a transitive class in the extension `W` of `V`. -/
structure IsInterm {W : Type u} [L.Structure W] (J : Set V) (i : V → W) (α : V) {U : Type u}
    [L.Structure U] (k : V → U) (e : U → W) : Prop where
  ext : IsGenExt {p | p ∈ J ∧ p ∈ colP α} U k
  mem_iff : ∀ x y, e x ∈ e y ↔ x ∈ y
  trans : ∀ x w, w ∈ e x → ∃ y, w = e y
  over : ∀ x, e (k x) = i x

/-- The set `r` of `W = V[J]` is `ℝ*`: its elements are the reals that belong to `V[J ↾ α]` for some
`α < l`. -/
def IsRStar {W : Type u} [L.Structure W] [IsZFC W] (l : V) (J : Set V) (i : V → W) (r : W) : Prop :=
  ∀ x, x ∈ r ↔ x ∈ Rl W ∧ ∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (k : V → U)
    (e : U → W), IsInterm J i α k e ∧ ∃ y, x = e y

/-- The trees `T` on `X × Y` and `U` on `X × Z` are `κ`-absolute complements: `p[T] = X^ω \ p[U]`
holds in every generic extension of `V` by a poset of size less than `κ`. The definition is meant for
countable `V`, for which there are generic filters for every poset. -/
def AbsComplE (κ X Y Z T U : V) : Prop := IsTr X Y T ∧ IsTr X Z U ∧
  ∀ P R, IsPoset P R → SizeLt P κ → ∀ G, IsGen P R G →
    ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i →
      projM (i T) (i X) (i Y) = funcs omega (i X) \ projM (i U) (i X) (i Z)

/-- The set `h` of `W = V[J]` is `Hom*`: its elements are the sets `p[T] ∩ ℝ*`, where `T` is a tree on
some `ω × Y` that belongs to `V[J ↾ α]` for some `α < l` and is `l`-absolutely complemented there. -/
def IsHomStar {W : Type u} [L.Structure W] [IsZFC W] (l : V) (J : Set V) (i : V → W) (r h : W) :
    Prop :=
  ∀ A, A ∈ h ↔ ∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (k : V → U) (e : U → W),
    IsInterm J i α k e ∧ ∃ Y T Z S, AbsComplE (k l) omega Y Z T S ∧
      A = projM (e T) omega (e Y) ∩ r

/-- The derived model `L(ℝ*, Hom*)`. -/
def DM {W : Type u} [L.Structure W] [IsZF W] (r h : W) : L.Substructure W :=
  classSub (InL (opair r h))

end Defs

/-! ### The relational definitions in the constructed extension -/

section Transfer

variable {V : Type u} [L.Structure V]

/-- In a model of ZFC, the absolute complements for all extensions are those for the constructed ones. -/
theorem absComplE_iff [IsZFC V] {κ X Y Z T U : V} : AbsComplE κ X Y Z T U ↔ AbsCompl κ X Y Z T U := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ℙ hs G => h3 ℙ.P ℙ.R ℙ.isPoset hs G.carrier G.isGen G.Ext G.chkEmb G.isGenExt⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun P R hP hs G hG W _ _ i hi => ?_⟩
    let ℙ : ForcingNotion V := ⟨P, R, hP⟩
    have hG' : IsGen ℙ.P ℙ.R G := hG
    obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG'.generic) hi
    have h4 := (UP.complProj.map_iff e.toElementaryEmbedding
      ![hG'.generic.chkEmb X, hG'.generic.chkEmb Y, hG'.generic.chkEmb Z, hG'.generic.chkEmb T,
        hG'.generic.chkEmb U]).2 (h3 ℙ hs hG'.generic)
    have h5 : ComplProj (e (hG'.generic.chkEmb X)) (e (hG'.generic.chkEmb Y)) (e (hG'.generic.chkEmb Z))
      (e (hG'.generic.chkEmb T)) (e (hG'.generic.chkEmb U)) := h4
    rwa [he, he, he, he, he] at h5

/-- The notion of an absolutely complemented tree is invariant under isomorphisms of countable models. -/
theorem isAbsCompl_equiv {M N : Type u} [L.Structure M] [L.Structure N] [IsZF M] [IsZF N] [Countable M]
    (e : M ≃[L] N) {κ X Y T : M} : IsAbsCompl (e κ) (e X) (e Y) (e T) ↔ IsAbsCompl κ X Y T := by
  have : Countable N := e.symm.injective.countable
  obtain ⟨χ, hχ⟩ := exists_formula_isAbsCompl.{u}
  have h1 := hχ N ![e κ, e X, e Y, e T]
  have h2 := hχ M ![κ, X, Y, T]
  refine h1.trans (Iff.trans ?_ h2.symm)
  rw [← realize_equiv e]
  exact iff_of_eq (congrArg _ (funext fun k => by fin_cases k <;> rfl))

variable [Countable V] [IsZFC V] {l : V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
  {G : Generic (levyCol l)}

omit [Countable V] [IsZFC W] in
/-- The extension `V[G ↾ α]` that is constructed from names is an intermediate model. -/
theorem isInterm_emb (e : G.Ext ≃[L] W) (he : ∀ x, e (G.chkEmb x) = i x) {α : V}
    {K : Generic (levyCol α)} (hK : IsRestr G K) :
    IsInterm G.carrier i α K.chkEmb fun x => e (hK.emb x) where
  ext := hK.carrier_eq ▸ K.isGenExt
  mem_iff _ _ := (mem_equiv e).trans hK.emb.mem_iff
  trans x w hw := by
    obtain ⟨y, -, h⟩ := ((isoEmb e).comp hK.emb).mem_map.1 (show w ∈ ((isoEmb e).comp hK.emb) x from hw)
    exact ⟨y, h⟩
  over x := (congrArg e (IsImg.emb_chk hK x)).trans (he x)

omit [Countable V] in
/-- Every intermediate model is isomorphic to the constructed extension `V[G ↾ α]`, and the isomorphism
respects the inclusions in `W`. -/
theorem IsInterm.exists_equiv (e : G.Ext ≃[L] W) (he : ∀ x, e (G.chkEmb x) = i x) {α : V}
    {K : Generic (levyCol α)} (hK : IsRestr G K) {U : Type u} [L.Structure U] [IsZFC U] {k : V → U}
    {e' : U → W} (h : IsInterm G.carrier i α k e') :
    ∃ f : K.Ext ≃[L] U, (∀ x, f (K.chkEmb x) = k x) ∧ ∀ x, e' (f x) = e (hK.emb x) := by
  have hE : IsGenExt K.carrier U k := hK.carrier_eq ▸ h.ext
  obtain ⟨f, hf⟩ := IsGenExt.exists_equiv hE
  let E : EndEmb U W := ⟨e', h.mem_iff, fun x y hxy => SetModel.ext fun z => by
    rw [← h.mem_iff, ← h.mem_iff z y, hxy], h.trans⟩
  refine ⟨f, hf, fun x => endEmb_ext K (E.comp (isoEmb f)) ((isoEmb e).comp hK.emb) (fun x => ?_) x⟩
  exact ((congrArg e' (hf x)).trans (h.over x)).trans
    ((congrArg e (IsImg.emb_chk hK x)).trans (he x)).symm

omit [Countable V] in
/-- In `W = V[G]`, the image of the constructed set `ℝ*` is `ℝ*`. -/
theorem isRStar_iff (hl : IsOrd l) (e : G.Ext ≃[L] W) (he : ∀ x, e (G.chkEmb x) = i x) {r : W} :
    IsRStar l G.carrier i r ↔ r = e (Rstar G) := by
  have key : ∀ x : G.Ext, (e x ∈ Rl W ∧ ∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U)
      (k : V → U) (e' : U → W), IsInterm G.carrier i α k e' ∧ ∃ y, e x = e' y) ↔ x ∈ Rstar G := by
    intro x
    rw [mem_Rstar hl]
    refine and_congr ?_ (exists_congr fun α => and_congr_right fun hα => ?_)
    · exact UP.map_iff (P := fun M c => c 0 ∈ Rl M) (by prove_up) e.toElementaryEmbedding ![x]
    · obtain ⟨K, hK⟩ := exists_isRestr G (hl.mem hα) (hl.1 _ hα)
      rw [IsImg.inExt_iff hK]
      constructor
      · rintro ⟨U, _, _, k, e', h, y, hy⟩
        obtain ⟨f, -, hf⟩ := h.exists_equiv e he hK
        obtain ⟨y, rfl⟩ := f.surjective y
        exact ⟨y, e.injective (hy.trans (hf y))⟩
      · rintro ⟨a, rfl⟩
        exact ⟨K.Ext, inferInstance, inferInstance, K.chkEmb, _, isInterm_emb e he hK, a, rfl⟩
  constructor
  · refine fun h => SetModel.ext fun x => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [h, mem_equiv e]; exact key x
  · rintro rfl x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [mem_equiv e]; exact (key x).symm

/-- In `W = V[G]`, the image of the constructed set `Hom*` is `Hom*`. -/
theorem isHomStar_iff (hl : IsOrd l) (e : G.Ext ≃[L] W) (he : ∀ x, e (G.chkEmb x) = i x) {h : W} :
    IsHomStar l G.carrier i (e (Rstar G)) h ↔ h = e (Homstar G) := by
  have hpr : ∀ (A T Y R : G.Ext), e A = projM (e T) omega (e Y) ∩ e R ↔ A = proj T Y ∩ R :=
    fun A T Y R => by
      rw [← projM_omega]
      exact UP.map_iff (P := fun _ c => c 0 = projM (c 1) omega (c 2) ∩ c 3) (by prove_up)
        e.toElementaryEmbedding ![A, T, Y, R]
  have key : ∀ A : G.Ext, (∃ α, α ∈ l ∧ ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (k : V → U)
      (e' : U → W), IsInterm G.carrier i α k e' ∧ ∃ Y T Z S, AbsComplE (k l) omega Y Z T S ∧
        e A = projM (e' T) omega (e' Y) ∩ e (Rstar G)) ↔ A ∈ Homstar G := by
    intro A
    rw [mem_Homstar hl]
    refine exists_congr fun α => and_congr_right fun hα => ?_
    constructor
    · rintro ⟨U, _, _, k, e', h, Y, T, Z, S, h1, h2⟩
      obtain ⟨K, hK⟩ := exists_isRestr G (hl.mem hα) (hl.1 _ hα)
      obtain ⟨f, hf, hf'⟩ := h.exists_equiv e he hK
      obtain ⟨Y, rfl⟩ := f.surjective Y
      obtain ⟨T, rfl⟩ := f.surjective T
      refine ⟨K, hK, Y, T, (isAbsCompl_equiv f).1 ?_, ?_⟩
      · rw [hf, show f omega = omega from (isoEmb f).map_omega]
        exact ⟨Z, S, absComplE_iff.1 h1⟩
      · rw [hf', hf'] at h2; exact (hpr _ _ _ _).1 h2
    · rintro ⟨K, hK, Y, T, ⟨Z, S, h1⟩, h2⟩
      exact ⟨K.Ext, inferInstance, inferInstance, K.chkEmb, _, isInterm_emb e he hK, Y, T, Z, S,
        absComplE_iff.2 h1, (hpr _ _ _ _).2 h2⟩
  constructor
  · refine fun h => SetModel.ext fun x => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [h, mem_equiv e]; exact key x
  · rintro rfl x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [mem_equiv e]; exact (key x).symm

/-- The derived model of `W = V[G]` is isomorphic to the constructed one, by the restriction of the
isomorphism between the extensions. -/
theorem exists_derivedM_equiv (hl : IsOrd l) (e : G.Ext ≃[L] W) (he : ∀ x, e (G.chkEmb x) = i x)
    {r h : W} (hr : IsRStar l G.carrier i r) (hh : IsHomStar l G.carrier i r h) :
    h = e (Homstar G) ∧ ∃ t : DerivedM G ≃[L] DM r h, ∀ x, (t x : W) = e x := by
  obtain rfl := (isRStar_iff hl e he).1 hr
  obtain rfl := (isHomStar_iff hl e he).1 hh
  exact ⟨rfl, exists_inL_equiv e ((isoEmb e).map_opair _ _)⟩

end Transfer

/-! ### The main results -/

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V} {J : Set V} {W : Type u}
  [L.Structure W] [IsZFC W] {i : V → W}

/-- The sets `ℝ*` and `Hom*` exist in `V[J]` and are unique. -/
theorem main_exists_star (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i) :
    ∃ r h, IsRStar l J i r ∧ IsHomStar l J i r h ∧ (∀ r', IsRStar l J i r' → r' = r) ∧
      ∀ h', IsHomStar l J i r h' → h' = h := by
  have hl' : IsOrd l := hl.1.1
  have hJ' : IsGen (levyCol l).P (levyCol l).R J := hJ
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hJ'.generic) hW
  exact ⟨e (Rstar hJ'.generic), e (Homstar hJ'.generic), (isRStar_iff hl' e he).2 rfl,
    (isHomStar_iff hl' e he).2 rfl, fun _ h => (isRStar_iff hl' e he).1 h,
    fun _ h => (isHomStar_iff hl' e he).1 h⟩

/-- **Theorem 7.1** (Woodin, the derived model theorem) for an arbitrary generic extension. Let `l` be
a limit of Woodin cardinals. A derived model `L(ℝ*, Hom*)` at `l` satisfies `AD⁺`, and `Hom*` is the set
of its sets of reals that are Suslin and co-Suslin in it. -/
theorem main_theorem7_1 (hl : IsLimWoodin l) (hJ : IsGen (colP l) (colR l) J) (hW : IsGenExt J W i)
    {r h : W} (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) : ∃ _ : IsZF (DM r h),
      ADPlus (DM r h) ∧ ∀ A : W, A ∈ h ↔ ∃ B : DM r h, (B : W) = A ∧ B ⊆ Rl (DM r h) ∧ SCS B := by
  have hJ' : IsGen (levyCol l).P (levyCol l).R J := hJ
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hJ'.generic) hW
  obtain ⟨rfl, t, ht⟩ := exists_derivedM_equiv (G := hJ'.generic) hl.1.1 e he hr hh
  have hZ : IsZF (DM r (e (Homstar hJ'.generic))) := IsZF.of_equiv t
  obtain ⟨h1, h2⟩ := theorem7_1 hl hJ'.generic
  refine ⟨hZ, (UP.adPlus.map_iff t.toElementaryEmbedding Fin.elim0).2 h1, fun A => ?_⟩
  have h3 : ∀ B : DerivedM hJ'.generic, (t B ⊆ Rl (DM r (e (Homstar hJ'.generic))) ∧ SCS (t B)) ↔
      B ⊆ Rl (DerivedM hJ'.generic) ∧ SCS B := fun B =>
    UP.scsReals.map_iff t.toElementaryEmbedding ![B]
  obtain ⟨A, rfl⟩ := e.surjective A
  rw [mem_equiv e, h2]
  constructor
  · rintro ⟨B, rfl, hB⟩; exact ⟨t B, ht B, (h3 B).2 hB⟩
  · rintro ⟨B, hBA, hB⟩
    obtain ⟨B, rfl⟩ := t.surjective B
    exact ⟨B, e.injective ((ht B).symm.trans hBA), (h3 B).1 hB⟩

/-- **Theorem 9.3** (Woodin) for an arbitrary generic extension. Let `l` be a limit of Woodin cardinals
and of cardinals that are `<l`-strong. In a derived model at `l` every set of reals is in `Hom*`, and
the derived model satisfies `AD_ℝ`. -/
theorem main_theorem9_3 (hl : IsLimWoodin l)
    (hs : ∀ α, α ∈ l → ∃ κ, α ∈ κ ∧ IsLtStrong l κ) (hJ : IsGen (colP l) (colR l) J)
    (hW : IsGenExt J W i) {r h : W} (hr : IsRStar l J i r) (hh : IsHomStar l J i r h) :
    ∃ _ : IsZF (DM r h), (∀ A : DM r h, A ⊆ Rl (DM r h) ↔ (A : W) ∈ h) ∧ ADR (DM r h) := by
  have hJ' : IsGen (levyCol l).P (levyCol l).R J := hJ
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hJ'.generic) hW
  obtain ⟨rfl, t, ht⟩ := exists_derivedM_equiv (G := hJ'.generic) hl.1.1 e he hr hh
  have hZ : IsZF (DM r (e (Homstar hJ'.generic))) := IsZF.of_equiv t
  obtain ⟨h1, h2⟩ := theorem9_3 hl hs hJ'.generic
  refine ⟨hZ, fun A => ?_, (UP.adr.map_iff t.toElementaryEmbedding Fin.elim0).2 h2⟩
  obtain ⟨A, rfl⟩ := t.surjective A
  have h3 : t A ⊆ Rl (DM r (e (Homstar hJ'.generic))) ↔ A ⊆ Rl (DerivedM hJ'.generic) :=
    UP.map_iff (P := fun M c => c 0 ⊆ Rl M) (by prove_up) t.toElementaryEmbedding ![A]
  rw [h3, ht, mem_equiv e]
  refine ⟨h1 A, fun hA => ?_⟩
  exact subset_Rl_of_coe fun x hx =>
    ((mem_Rstar hl.1.1 _).1 (mem_power.1 (cut_subset _ _ _ hA) x hx)).1

end DerivedModel
