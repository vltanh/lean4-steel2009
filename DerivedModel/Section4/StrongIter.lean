module

public import DerivedModel.Section4.StrongPull

/-!
# Iterations of small forcing notions

* `Generic.exists_iso`: a forcing notion can be moved along an injection of its set of conditions,
  and the generic extensions are isomorphic over the ground model.
* `Generic.exists_iteration_small`: let `l` be a limit ordinal, `ℚ` a forcing notion in `V_l`, `G` a
  `V`-generic filter on `ℚ`, and `𝕊` a forcing notion of size less than `l` in `V[G]`. There is a
  forcing notion `ℙ ∈ V_l` of `V` such that each extension `V[G][H]` by a `V[G]`-generic filter `H`
  on `𝕊` is isomorphic to an extension `V[K]` by a `V`-generic filter `K` on `ℙ`, over `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace SetModel

universe u

namespace Generic

variable {V : Type u} [L.Structure V]

theorem exists_iso [IsZF V] (𝕊 : ForcingNotion V) {f Y : V} (hf : IsInj f 𝕊.P Y) :
    ∃ 𝕊' : ForcingNotion V, 𝕊'.P ⊆ Y ∧ 𝕊'.R ⊆ prod Y Y ∧ ∀ H : Generic 𝕊,
      ∃ (H' : Generic 𝕊') (E : EndEmb H.Ext H'.Ext), (∀ x, E (H.chkEmb x) = H'.chkEmb x) ∧
        Function.Surjective E := by
  have hinj : ∀ {p q}, p ∈ 𝕊.P → q ∈ 𝕊.P → app f p = app f q → p = q :=
    fun hp hq h => hf.2 _ _ hp hq h
  let P' : V := repl 𝕊.P (app f)
  let R' : V := sep (prod P' P') fun z => ∃ p q, p ∈ 𝕊.P ∧ q ∈ 𝕊.P ∧ z = opair (app f p) (app f q) ∧
    opair p q ∈ 𝕊.R
  have hP' : ∀ {x}, x ∈ P' ↔ ∃ p, p ∈ 𝕊.P ∧ x = app f p := fun {x} => (mem_repl)
  have hle : ∀ {p q}, p ∈ 𝕊.P → q ∈ 𝕊.P → (Le P' R' (app f p) (app f q) ↔ Le 𝕊.P 𝕊.R p q) :=
    fun {p q} hp hq => by
    constructor
    · rintro ⟨-, -, h⟩
      obtain ⟨-, p', q', hp', hq', h1, h2⟩ := (mem_sep).1 h
      obtain ⟨h3, h4⟩ := opair_inj.1 h1
      obtain rfl := hinj hp hp' h3
      obtain rfl := hinj hq hq' h4
      exact ⟨hp, hq, h2⟩
    · rintro ⟨-, -, h⟩
      have h1 := hP'.2 ⟨p, hp, rfl⟩
      have h2 := hP'.2 ⟨q, hq, rfl⟩
      exact ⟨h1, h2, (mem_sep).2 ⟨opair_mem_prod.2 ⟨h1, h2⟩, p, q, hp, hq, rfl, h⟩⟩
  have hT := 𝕊.isPoset
  have hPO : IsPoset P' R' := by
    refine ⟨?_, fun x hx => ?_, fun x y z h1 h2 => ?_⟩
    · obtain ⟨p, hp⟩ := hT.1
      exact ⟨_, hP'.2 ⟨p, hp, rfl⟩⟩
    · obtain ⟨p, hp, rfl⟩ := hP'.1 hx
      exact (hle hp hp).2 (hT.refl hp)
    · obtain ⟨p, hp, rfl⟩ := hP'.1 h1.1
      obtain ⟨q, hq, rfl⟩ := hP'.1 h1.2.1
      obtain ⟨r, hr, rfl⟩ := hP'.1 h2.2.1
      exact (hle hp hr).2 (hT.trans ((hle hp hq).1 h1) ((hle hq hr).1 h2))
  have hP'Y : P' ⊆ Y := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hP'.1 hx; exact hf.1.app_mem hp
  let 𝕊' : ForcingNotion V := ⟨P', R', hPO⟩
  refine ⟨𝕊', hP'Y, fun z hz => ?_, fun H => ?_⟩
  · obtain ⟨h1, -⟩ := (mem_sep).1 (show z ∈ R' from hz)
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 h1
    exact opair_mem_prod.2 ⟨hP'Y a ha, hP'Y b hb⟩
  let H' : Generic 𝕊' := {
    carrier := {x | ∃ p, p ∈ H ∧ x = app f p}
    mem_P := by rintro x ⟨p, hp, rfl⟩; exact hP'.2 ⟨p, H.mem_P hp, rfl⟩
    up := by
      rintro x y ⟨p, hp, rfl⟩ h
      obtain ⟨q, hq, rfl⟩ := hP'.1 (show y ∈ P' from h.2.1)
      exact ⟨q, H.up hp ((hle (H.mem_P hp) hq).1 h), rfl⟩
    dir := by
      rintro x y ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      obtain ⟨r, hr, h1, h2⟩ := H.dir hp hq
      exact ⟨_, ⟨r, hr, rfl⟩, (hle h1.1 h1.2.1).2 h1, (hle h2.1 h2.2.1).2 h2⟩
    meets := fun D hD => by
      obtain ⟨p, hp, h⟩ := H.meets (sep 𝕊.P fun p => app f p ∈ D) fun p hp => by
        obtain ⟨d, hd, h⟩ := hD (app f p) (hP'.2 ⟨p, hp, rfl⟩)
        obtain ⟨q, hq, rfl⟩ := hP'.1 (show d ∈ P' from h.1)
        exact ⟨q, (mem_sep).2 ⟨hq, hd⟩, (hle hq hp).1 h⟩
      exact ⟨_, ((mem_sep).1 hp).2, p, h, rfl⟩ }
  have hH' : ∀ {p}, p ∈ 𝕊.P → (app f p ∈ H' ↔ p ∈ H) := fun {p} hp =>
    ⟨fun ⟨q, hq, h⟩ => hinj hp (H.mem_P hq) h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  let i := H'.chkEmb
  let g : H'.Ext := sep (i 𝕊.P) fun p => app (i f) p ∈ H'.gen
  have hg : ∀ p, i p ∈ g ↔ p ∈ H := fun p => by
    simp only [g]
    rw [mem_sep, i.mem_iff, ← i.map_app]
    constructor
    · rintro ⟨hp, h⟩; exact (hH' hp).1 (H'.chk_mem_gen.1 h)
    · intro h; exact ⟨H.mem_P h, H'.chk_mem_gen.2 ((hH' (H.mem_P h)).2 h)⟩
  have hE : ∀ x, Generic.evEmb i hg (H.chkEmb x) = i x := fun x => Generic.evEmb_chk i hg x
  refine ⟨H', Generic.evEmb i hg, hE, surjective_of _ (fun x => ⟨_, hE x⟩) ?_⟩
  refine ⟨repl H.gen (app (H.chkEmb f)), EndEmb.eq_of _ fun u => ?_⟩
  rw [H'.mem_gen]
  constructor
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨app (H.chkEmb f) (H.chkEmb p), (mem_repl).2 ⟨_, H.chk_mem_gen.2 hp, rfl⟩, ?_⟩
    rw [← H.chkEmb.map_app, hE]; rfl
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hy
    obtain ⟨p, hp, rfl⟩ := H.mem_gen.1 hp
    refine ⟨app f p, ⟨p, H.chk_mem_gen.1 hp, rfl⟩, ?_⟩
    change Generic.evEmb i hg (app (H.chkEmb f) (H.chkEmb p)) = _
    rw [← H.chkEmb.map_app, hE]; rfl

open Iteration in
theorem exists_iteration_small [IsZFC V] [Countable V] {ℚ : ForcingNotion V} (G : Generic ℚ) {l : V}
    (hl : IsLim l) (hQ : ℚ.P ∈ Vs l) {𝕊 : ForcingNotion G.Ext} (hS : SizeLt 𝕊.P (G.chkEmb l)) :
    ∃ ℙ : ForcingNotion V, ℙ.P ∈ Vs l ∧ ℙ.R ∈ Vs l ∧ ∀ H : Generic 𝕊,
      ∃ (K : Generic ℙ) (E : EndEmb H.Ext K.Ext), (∀ x, E (H.chkEmb (G.chkEmb x)) = K.chkEmb x) ∧
        Function.Surjective E := by
  obtain ⟨β, hβ, f, hf⟩ := hS
  obtain ⟨β, hβl, rfl⟩ := G.chkEmb.mem_map.1 hβ
  obtain ⟨𝕊', h1, h2, h3⟩ := exists_iso 𝕊 hf
  obtain ⟨a, ha, haS⟩ := G.exists_sel_eq h1
  rw [← G.chkEmb.map_prod] at h2
  obtain ⟨r, hr, hrS⟩ := G.exists_sel_eq h2
  have hU : UP.{u} fun _ (c : Fin 2 → _) => IsPoset (c 0) (c 1) := by prove_up
  obtain ⟨q₀, hq₀, h0⟩ :=
    hU.exists_forced G ![selN a, selN r] (by
      change IsPoset (G.sel a) (G.sel r); rw [haS, hrS]; exact 𝕊'.isPoset)
  let N : V := repl β chk
  have hN : ∀ c s, NE ℚ.P (selN a) c s → c ∈ N := fun c s h => by
    obtain ⟨-, h⟩ := NE_nm.1 h
    obtain ⟨z, hz, h⟩ := (mem_repl).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    obtain ⟨x, p, hx, -, rfl⟩ := mem_prod.1 (ha z ((mem_sep).1 hz).1)
    exact (mem_repl).2 ⟨x, hx, by rw [pfst_opair]⟩
  have hNl : N ∈ Vs l := by
    have h4 : prod (succ ∅) β ∈ Vs l :=
      prod_mem_Vs hl (ord_mem_Vs hl (hl.2.2 _ (empty_mem_lim hl))) (ord_mem_Vs hl hβl)
    refine isTrans_mem_Vs hl (fun z hz => ?_) h4
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
    exact opair_mem_prod.2 ⟨mem_succ.2 (.inr rfl), hx⟩
  let ℙ := itF (A := selN a) (R := selN r) (G.mem_P hq₀) hN h0
  have hP : ℙ.P ∈ Vs l :=
    isTrans_mem_Vs hl (show itP ℚ q₀ N (selN a) ⊆ prod ℚ.P N from fun z hz => ((mem_sep).1 hz).1)
      (prod_mem_Vs hl hQ hNl)
  refine ⟨ℙ, hP, isTrans_mem_Vs hl
      (show itR ℚ q₀ N (selN a) (selN r) ⊆ prod ℙ.P ℙ.P from fun z hz => ((mem_sep).1 hz).1)
      (prod_mem_Vs hl hP hP),
    fun H => ?_⟩
  obtain ⟨H', E₁, h5, h6⟩ := h3 H
  let K : Generic ℙ := itG G hq₀ haS.symm hrS.symm H'
  obtain ⟨E₂, h7⟩ := exists_emb K rfl
  refine ⟨K, E₂.comp E₁, fun x => by rw [EndEmb.comp_apply, h5, h7], ?_⟩
  have h8 : Function.Surjective E₂ := by
    refine surjective_of _ (fun x => ⟨_, h7 x⟩) ?_
    let i : EndEmb V H'.Ext := H'.chkEmb.comp G.chkEmb
    have hi : ∀ x, E₂ (i x) = K.chkEmb x := h7
    refine ⟨sep (i ℙ.P) fun z => pfst z ∈ H'.chkEmb G.gen ∧ ev (H'.chkEmb G.gen) (psnd z) ∈ H'.gen,
      EndEmb.eq_of _ fun u => ?_⟩
    have hz : ∀ q s, (pfst (i (opair q s)) ∈ H'.chkEmb G.gen ∧
        ev (H'.chkEmb G.gen) (psnd (i (opair q s))) ∈ H'.gen) ↔ q ∈ G ∧ G.val s ∈ H' := fun q s => by
      rw [i.map_opair, pfst_opair, psnd_opair]
      change H'.chkEmb (G.chkEmb q) ∈ H'.chkEmb G.gen ∧
        ev (H'.chkEmb G.gen) (H'.chkEmb (G.chkEmb s)) ∈ H'.gen ↔ _
      rw [H'.chkEmb.mem_iff, ← EndEmb.map_ev, G.ev_gen]
      exact and_congr G.chk_mem_gen H'.chk_mem_gen
    rw [K.mem_gen]
    constructor
    · rintro ⟨z, h, rfl⟩
      obtain ⟨q, s, rfl⟩ := exists_of_mem_itP (K.mem_P h)
      have h9 := mem_itG.1 h
      exact ⟨i (opair q s), (mem_sep).2 ⟨i.mem_iff.2 h9.1, (hz q s).2 h9.2⟩, (hi _).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy, h9⟩ := (mem_sep).1 hy
      obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hy
      obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hz'
      exact ⟨_, mem_itG.2 ⟨hz', (hz q s).1 h9⟩, hi _⟩
  intro w
  obtain ⟨y, rfl⟩ := h8 w
  obtain ⟨x, rfl⟩ := h6 y
  exact ⟨x, rfl⟩

end Generic

end SetModel
