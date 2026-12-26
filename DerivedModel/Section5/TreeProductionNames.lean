module

public import DerivedModel.Section6.Absorption
public import SetModel.StationaryTower.HullPair

/-!
# Names of reals along a descending sequence of conditions

* `exists_isImg_of_seq`: let `e : V → U` be an end embedding, `ℙ` a poset of `V` and `s ∈ U` a
  descending sequence of conditions that meets the dense sets of `V` and decides the name `τ` to be
  the real `y`. Then `s` generates a `V`-generic filter that belongs to `U`, and `y` is the value of
  `τ` for this filter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace DerivedModel

universe u

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZF V] [IsZF U]

/-- A descending sequence of conditions in `U` that meets the dense sets of `V` generates a
`V`-generic filter in `U`. -/
theorem exists_isImg_of_seq (e : EndEmb V U) {ℙ : ForcingNotion V} {τ : V} {s y : U}
    (hτ : Coh ℙ.P ℙ.R τ)
    (hd : ∀ n, n ∈ (omega : U) → Le (e ℙ.P) (e ℙ.R) (app s (succ n)) (app s n))
    (hm : ∀ D, Dns ℙ.P ℙ.R D → ∃ n, n ∈ (omega : U) ∧ ∃ d, d ∈ D ∧
      Le (e ℙ.P) (e ℙ.R) (app s n) (e d))
    (hdc : ∀ n, n ∈ (omega : U) → ∃ m, m ∈ (omega : U) ∧
      Dec (e ℙ.P) (e ℙ.R) (e τ) n (app y n) (app s m)) (hy : IsFunc y omega omega) :
    ∃ (G : Generic ℙ) (g : U), IsImg e G g ∧ (∀ p, e p = app s ∅ → p ∈ G) ∧
      (∀ p, p ∈ G ↔ ∃ n, n ∈ (omega : U) ∧ Le (e ℙ.P) (e ℙ.R) (app s n) (e p)) ∧
        rdn (e τ) g = y := by
  have hP : IsPoset (e ℙ.P) (e ℙ.R) := e.isPoset_iff.2 ℙ.isPoset
  have hτ' : Coh (e ℙ.P) (e ℙ.R) (e τ) := by
    refine ⟨by rw [← e.map_omega, ← e.map_prod, ← e.map_prod]; exact e.subset_iff.2 hτ.1, ?_⟩
    intro r q q' k m m' h1 h2 h3 h4
    obtain ⟨z, hz, h5⟩ := e.mem_map.1 h3
    obtain ⟨z', hz', h6⟩ := e.mem_map.1 h4
    obtain ⟨p, w, hp, hw, rfl⟩ := mem_prod.1 (hτ.1 z hz)
    obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 hw
    obtain ⟨p', w', hp', hw', rfl⟩ := mem_prod.1 (hτ.1 z' hz')
    obtain ⟨a', b', -, -, rfl⟩ := mem_prod.1 hw'
    simp only [e.map_opair, opair_inj] at h5 h6
    obtain ⟨rfl, rfl, rfl⟩ := h5
    obtain ⟨rfl, h6, rfl⟩ := h6
    obtain rfl := e.eq_iff.1 h6
    obtain ⟨r, hr, rfl⟩ := e.mem_map.1 h1.1
    exact congrArg e (hτ.2 r p p' _ b b' (e.le_iff.1 h1) (e.le_iff.1 h2) hz hz')
  have hdesc := fun {n m} => le_of_desc (n := n) (m := m) hP hd
  have hdir : ∀ {n m}, n ∈ (omega : U) → m ∈ (omega : U) → ∃ k, k ∈ (omega : U) ∧
      Le (e ℙ.P) (e ℙ.R) (app s k) (app s n) ∧ Le (e ℙ.P) (e ℙ.R) (app s k) (app s m) :=
        fun {n m} hn hm => by
    rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h | h
    · exact ⟨m, hm, hdesc hn hm ((isOrd_of_mem_omega hm).1 n h), hdesc hm hm (Subset.refl _)⟩
    · exact ⟨n, hn, hdesc hn hn (Subset.refl _), hdesc hm hn h⟩
  let G : Generic ℙ := {
    carrier := {p | ∃ n, n ∈ (omega : U) ∧ Le (e ℙ.P) (e ℙ.R) (app s n) (e p)}
    mem_P := fun {p} ⟨n, _, h⟩ => e.mem_iff.1 h.2.1
    up := fun {p q} ⟨n, hn, h⟩ hpq => ⟨n, hn, hP.trans h (e.le_iff.2 hpq)⟩
    dir := fun {p q} ⟨n, hn, h⟩ ⟨m, hm, h'⟩ => by
      obtain ⟨k, hk, h1, h2⟩ := hdir hn hm
      obtain ⟨r, hr, h3⟩ := e.mem_map.1 h1.1
      refine ⟨r, ⟨k, hk, h3 ▸ hP.refl h1.1⟩, e.le_iff.1 ?_, e.le_iff.1 ?_⟩
      · rw [← h3]; exact hP.trans h1 h
      · rw [← h3]; exact hP.trans h2 h'
    meets := fun D hD => by
      obtain ⟨n, hn, d, h1, h2⟩ := hm (D ∩ ℙ.P) ⟨fun z hz => (mem_inter.1 hz).2, fun p hp => by
        obtain ⟨d, hd, h⟩ := hD p hp; exact ⟨d, mem_inter.2 ⟨hd, h.1⟩, h⟩⟩
      exact ⟨d, (mem_inter.1 h1).1, n, hn, h2⟩ }
  have hG : ∀ p, p ∈ G ↔ ∃ n, n ∈ (omega : U) ∧ Le (e ℙ.P) (e ℙ.R) (app s n) (e p) :=
    fun p => Iff.rfl
  let g : U := sep (e ℙ.P) fun q => ∃ n, n ∈ (omega : U) ∧ Le (e ℙ.P) (e ℙ.R) (app s n) q
  have hg : ∀ q, q ∈ g ↔ ∃ n, n ∈ (omega : U) ∧ Le (e ℙ.P) (e ℙ.R) (app s n) q := fun q => by
    rw [mem_sep]; exact and_iff_right_of_imp fun ⟨_, _, h⟩ => h.2.1
  refine ⟨G, g, fun u => ?_, fun p hp => ⟨∅, empty_mem_omega, ?_⟩, hG, ext fun z => ?_⟩
  · rw [hg]
    constructor
    · rintro ⟨n, hn, h⟩
      obtain ⟨p, hp, rfl⟩ := e.mem_map.1 h.2.1
      exact ⟨p, ⟨n, hn, h⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact hp
  · rw [hp]; exact hP.refl (hd _ empty_mem_omega).2.1
  · rw [rdn, mem_sep, hy.mem_iff]
    constructor
    · rintro ⟨h1, q, hq, h2⟩
      obtain ⟨k, m, hk, -, rfl⟩ := mem_prod.1 h1
      obtain ⟨n, hn, h3⟩ := (hg q).1 hq
      obtain ⟨l, hl, q', h4, h5⟩ := hdc k hk
      obtain ⟨r, hr, h6, h7⟩ := hdir hn hl
      exact ⟨k, hk, by rw [hτ'.2 _ _ _ _ _ _ (hP.trans h6 h3) (hP.trans h7 h4) h2 h5]⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨l, hl, q', h4, h5⟩ := hdc k hk
      exact ⟨opair_mem_prod.2 ⟨hk, hy.app_mem hk⟩, q', (hg q').2 ⟨l, hl, h4⟩, h5⟩

end DerivedModel
