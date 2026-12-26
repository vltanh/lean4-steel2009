module

public import DerivedModel.Section4.StrongAt
public import DerivedModel.Section4.StrongPull

/-!
# Strong cardinals in small generic extensions

Let `J : V → W` witness that `κ` is `l`-strong, with `l` regular, and let `G` be `V`-generic for a
forcing notion `ℚ ∈ V_κ`. Then the map `G.val a ↦ val (J a)` is an elementary embedding of `V[G]` in
`W[G]`, and it witnesses that `κ` is `l`-strong in `V[G]` (`StrongAt.exists_lift`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace StrongAt

variable {V : Type u} [L.Structure V] [IsZFC V] {κ l : V} {W : Type u} [L.Structure W] [IsZFC W]
  {i : EndEmb W V} {J : V ↪ₑ[L] W}

/-- **Strong cardinals in small generic extensions.** -/
theorem exists_lift (h : StrongAt κ l i J) (hl : IsReg l) (hκl : κ ∈ l) {ℚ : ForcingNotion V}
    (hP : ℚ.P ∈ Vs κ) (hR : ℚ.R ∈ Vs κ) (G : Generic ℚ) : ∃ (W' : Type u) (_ : L.Structure W')
      (_ : IsZFC W') (i' : EndEmb W' G.Ext) (J' : G.Ext ↪ₑ[L] W'),
      StrongAt (G.chkEmb κ) (G.chkEmb l) i' J' := by
  have hPl : ℚ.P ∈ Vs l := Vs_mono h.isOrd h.isOrd_l (h.isOrd_l.1 _ hκl) _ hP
  have hJP : i (J ℚ.P) = ℚ.P := h.app_eq_self hP
  have hJR : i (J ℚ.R) = ℚ.R := h.app_eq_self hR
  obtain ⟨ℚ, rfl⟩ := Generic.exists_mapF i ℚ ⟨_, hJP⟩ ⟨_, hJR⟩
  replace hJP : J (i ℚ.P) = ℚ.P := i.eq_iff.1 hJP
  replace hJR : J (i ℚ.R) = ℚ.R := i.eq_iff.1 hJR
  have hJp : ∀ p, p ∈ ℚ.P → J (i p) = p := fun p hp => i.eq_iff.1 (h.app_eq_self
    (isTrans_Vs h.isOrd _ hP _ (i.mem_iff.2 hp)))
  obtain ⟨E, hE1, hE2⟩ := G.exists_pullExt i
  -- the forcing relation is preserved
  have key : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (a : Fin n → V),
      φ.Realize Empty.elim (fun k => (G.pull i).val (J (a k))) ↔
        φ.Realize Empty.elim fun k => G.val (a k) := fun {n} φ a => by
    rw [Generic.realize_iff, Generic.realize_iff]
    have h1 : ∀ p, p ∈ ℚ.P → (Forces ℚ.P ℚ.R φ p (fun k => J (a k)) ↔
        Forces (i ℚ.P) (i ℚ.R) φ (i p) a) := fun p hp => by
      have h2 : UP.{u} fun _ (c : Fin (3 + n) → _) => Forces (c (Fin.castAdd n 0))
          (c (Fin.castAdd n 1)) φ (c (Fin.castAdd n 2)) fun k : Fin n => c (Fin.natAdd 3 k) :=
        UP.forces φ (.var _) (.var _) (.var _) fun k => .var _
      have h3 := h2.map_iff J (Fin.append ![i ℚ.P, i ℚ.R, i p] a)
      simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h3
      rwa [hJP, hJR, hJp p hp] at h3
    constructor
    · rintro ⟨p, hp, h2⟩
      exact ⟨i p, hp, (h1 p ((G.pull i).mem_P hp)).1 h2⟩
    · rintro ⟨p, hp, h2⟩
      obtain ⟨p, hp', rfl⟩ := i.mem_map.1 (G.mem_P hp)
      exact ⟨p, hp, (h1 p hp').2 h2⟩
  choose nam hnam using G.val_surjective
  let J' : G.Ext ↪ₑ[L] (G.pull i).Ext := elemOf (fun x => (G.pull i).val (J (nam x))) fun n φ x => by
    rw [key φ fun k => nam (x k)]
    simp only [hnam]
  have hJ' : ∀ a, J' (G.val a) = (G.pull i).val (J a) := fun a => by
    obtain ⟨φ, hφ⟩ := (show UP.{u} fun _ (c : Fin 2 → _) => c 0 = c 1 by prove_up)
    have h1 := (key φ ![nam (G.val a), a]).2 ((hφ ⟨G.Ext⟩ _).1 (hnam _))
    exact (hφ ⟨(G.pull i).Ext⟩ _).2 h1
  have hchk : ∀ x, E (J' (G.chkEmb x)) = G.chkEmb (i (J x)) := fun x => by
    rw [show G.chkEmb x = G.val (chk x) from rfl, hJ',
      show J (chk x) = chk (J x) from UT.map_eq (f := fun _ c => chk (c 0)) (by prove_up) J ![x] ]
    exact hE2 (J x)
  refine ⟨(G.pull i).Ext, inferInstance, inferInstance, E, J', G.chkEmb.isOrd_iff.2 h.isOrd,
    fun α hα => ?_, ?_, ?_, fun x hx => ?_, fun X => ?_⟩
  · obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    rw [hchk, h.crit α hα']
  · rw [hchk, G.chkEmb.mem_iff]; exact h.moved
  · rw [hchk, G.chkEmb.mem_iff]; exact h.l_mem
  · obtain ⟨c, hc, rfl⟩ := G.exists_name_of_isReg hl hPl hx
    obtain ⟨w, rfl⟩ := h.sub c hc
    exact ⟨_, hE1 w⟩
  · -- the restriction of the embedding to a set of values of names
    obtain ⟨A, rfl⟩ := G.val_surjective X
    obtain ⟨T, hAT, hT⟩ := exists_nclosed (i ℚ.P) A
    obtain ⟨j, hj⟩ := h.amen T
    obtain ⟨f, -, hf⟩ := exists_fn (R := fun x y => ∃ c, c ∈ G.chkEmb T ∧ x = ev G.gen c ∧
      y = ev G.gen (app (G.chkEmb j) c)) (G.val A) fun x hx => by
        obtain ⟨c, s, hc, -, rfl⟩ := G.mem_val.1 hx
        exact ⟨_, G.chkEmb c, G.chkEmb.mem_iff.2 (hT A hAT c s hc), (G.ev_gen c).symm, rfl⟩
    refine ⟨f, fun x hx => ?_⟩
    obtain ⟨c, hc, rfl, h2⟩ := hf x hx
    obtain ⟨c, hc', rfl⟩ := G.chkEmb.mem_map.1 hc
    rw [h2, ← G.chkEmb.map_app, hj c hc', G.ev_gen, G.ev_gen, hJ', hE1]

end StrongAt

end DerivedModel
