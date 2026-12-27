module

public import DerivedModel.Section7.Defs

/-!
# The reals of the symmetric collapse

The restriction of a generic filter on `Col(ω, <l)` to `Col(ω, <α)`, `α ⊆ l`, is generic
(`exists_isRestr`), and `ℝ*` is a set of `V[G]` (`mem_Rstar`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l α : V}

omit [Countable V] in
theorem mem_gRestr (G : Generic (levyCol l)) {y : G.Ext} :
    y ∈ gRestr G α ↔ ∃ p, p ∈ G ∧ p ∈ colP α ∧ y = G.chkEmb p := by
  rw [gRestr, mem_inter, Generic.mem_gen]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    exact ⟨p, hp, G.chkEmb.mem_iff.1 h, rfl⟩
  · rintro ⟨p, hp, h, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, G.chkEmb.mem_iff.2 h⟩

omit [Countable V] in
/-- **Restriction.** For a generic filter `G` on `Col(ω, <l)` and `α ⊆ l`, the filter `G ↾ α` on
`Col(ω, <α)` is generic. -/
theorem exists_isRestr (G : Generic (levyCol l)) (hα : IsOrd α) (hl : α ⊆ l) :
    ∃ K : Generic (levyCol α), IsRestr G K := by
  refine ⟨⟨{p | p ∈ G ∧ p ∈ colP α}, fun h => h.2, fun {p q} hp h => ?_, fun {p q} hp hq => ?_,
    fun D hD => ?_⟩, fun u => ?_⟩
  · obtain ⟨-, hq, h1⟩ := le_colR.1 h
    exact ⟨G.up hp.1 (le_colR.2 ⟨G.mem_P hp.1, colP_mono hl _ hq, h1⟩), hq⟩
  · obtain ⟨r, hr, h1, h2⟩ := G.dir hp.1 hq.1
    obtain ⟨hr', -, h1⟩ := le_colR.1 h1
    obtain ⟨-, -, h2⟩ := le_colR.1 h2
    have hc := inter_colS_mem hr' α
    have hsub : ∀ {p}, p ∈ colP α → p ⊆ r → p ⊆ r ∩ colS α := fun hp h z hz =>
      mem_inter.2 ⟨h _ hz, colP_subset hp hz⟩
    exact ⟨r ∩ colS α, ⟨G.up hr (le_colR.2 ⟨hr', colP_mono hl _ hc,
      fun z hz => (mem_inter.1 hz).1⟩), hc⟩, le_colR.2 ⟨hc, hp.2, hsub hp.2 h1⟩,
      le_colR.2 ⟨hc, hq.2, hsub hq.2 h2⟩⟩
  · obtain ⟨p, hp', hp⟩ :=
      G.meets (sep (colP l) fun p => ∃ d, d ∈ D ∧ d ∈ colP α ∧ d ⊆ p) fun p hp => by
        obtain ⟨d, hd, h1⟩ := hD _ (inter_colS_mem hp α)
        obtain ⟨hd', -, h1⟩ := le_colR.1 h1
        have hu := union_mem_colP hα hl hd' (Subset.refl _) hp h1
        exact ⟨d ∪ p, (mem_sep).2 ⟨hu, d, hd, hd', fun z hz => mem_union.2 (.inl hz)⟩,
          le_colR.2 ⟨hu, hp, fun z hz => mem_union.2 (.inr hz)⟩⟩
    obtain ⟨-, d, hd, hdα, hdp⟩ := (mem_sep).1 hp'
    exact ⟨d, hd, G.up hp (le_colR.2 ⟨G.mem_P hp, colP_mono hl _ hdα, hdp⟩), hdα⟩
  · exact (mem_gRestr G).trans ⟨fun ⟨p, h1, h2, h3⟩ => ⟨p, ⟨h1, h2⟩, h3⟩,
      fun ⟨p, ⟨h1, h2⟩, h3⟩ => ⟨p, h1, h2, h3⟩⟩

omit [Countable V] in
/-- **The set `ℝ*`** belongs to `V[G]`: each real of `V[G ↾ α]` has a name in a set of `V`. -/
theorem exists_Rstar (hl : IsOrd l) (G : Generic (levyCol l)) :
    ∃ b : G.Ext, ∀ x, x ∈ b ↔ x ∈ Rl G.Ext ∧ ∃ α, α ∈ l ∧ InExt G.chkEmb (gRestr G α) x := by
  refine ⟨sep (Rl G.Ext) fun x => ∃ α, α ∈ G.chkEmb l ∧
    ∃ t, t ∈ app (G.chkEmb (lam l fun α => power (prod (prod omega omega) (colP α)))) α ∧
      x = ev (G.gen ∩ app (G.chkEmb (lam l colP)) α) (selN t), fun x => ?_⟩
  rw [mem_sep]
  refine and_congr_right fun hx => ?_
  have hP : ∀ {α}, α ∈ l → G.gen ∩ app (G.chkEmb (lam l colP)) (G.chkEmb α) = gRestr G α :=
    fun hα => by rw [← G.chkEmb.map_app, app_lam hα, gRestr]
  have hQ : ∀ {α}, α ∈ l → app (G.chkEmb (lam l fun α => power (prod (prod omega omega) (colP α))))
      (G.chkEmb α) = G.chkEmb (power (prod (prod omega omega) (colP α))) :=
    fun hα => by rw [← G.chkEmb.map_app, app_lam hα]
  constructor
  · rintro ⟨a, ha, t, ht, rfl⟩
    obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 ha
    rw [hQ hα] at ht
    obtain ⟨t, -, rfl⟩ := G.chkEmb.mem_map.1 ht
    rw [hP hα]
    exact ⟨α, hα, inExt_selN _ t⟩
  · rintro ⟨α, hα, h⟩
    obtain ⟨K, hK⟩ := exists_isRestr G (hl.mem hα) (hl.1 _ hα)
    obtain ⟨t, ht, rfl⟩ := IsImg.exists_selN hK (A := prod omega omega) h (by
      rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact (mem_Rl.1 hx).1)
    exact ⟨_, G.chkEmb.mem_iff.2 hα, _, by rw [hQ hα]; exact G.chkEmb.mem_iff.2 ht, by rw [hP hα]⟩

omit [Countable V] in
theorem mem_Rstar (hl : IsOrd l) (G : Generic (levyCol l)) {x : G.Ext} : x ∈ Rstar G ↔ x ∈ Rl G.Ext ∧
    ∃ α, α ∈ l ∧ InExt G.chkEmb (gRestr G α) x := mem_extSep (exists_Rstar hl G)

end DerivedModel
