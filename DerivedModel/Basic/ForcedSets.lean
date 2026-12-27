module

public import SetModel

/-!
# Subsets of a generic extension given by forced properties

* `exists_set_of_forced`: let `b` be a set of the generic extension `V[G]` and `Q` a property of its
  elements. If there is a definable relation `S` of `V` between names and conditions such that `Q`
  holds at the value of `σ` if and only if `S σ q` for some `q ∈ G`, then `{x ∈ b : Q x}` is a set
  of `V[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- A subset of a set of `V[G]` is a set of `V[G]` if membership of the value of a name is decided
by a definable relation between names and conditions. -/
theorem exists_set_of_forced {ℙ : ForcingNotion V} (G : Generic ℙ) (b : G.Ext) {Q : G.Ext → Prop}
    {S : V → V → Prop} (hS : DP fun c : Fin 2 → V => S (c 0) (c 1))
    (h : ∀ σ, G.val σ ∈ b → (Q (G.val σ) ↔ ∃ q, q ∈ G ∧ S σ q)) :
    ∃ d : G.Ext, ∀ x, x ∈ d ↔ x ∈ b ∧ Q x := by
  obtain ⟨β, rfl⟩ := G.val_surjective b
  have hS' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => S (f c) (g c) :=
    fun hf hg => DP.comp₂ hS hf hg
  obtain ⟨T, hβ, hT⟩ := exists_nclosed ℙ.P β
  refine ⟨G.val (nm (sep (prod T ℙ.P) fun z => S (pfst z) (psnd z))) ∩ G.val β, fun x => ?_⟩
  rw [mem_inter, and_comm]
  refine and_congr_right fun hx => ?_
  rw [G.mem_val_nm]
  constructor
  · rintro ⟨σ, p, hp, h1, rfl⟩
    rw [mem_sep, pfst_opair, psnd_opair] at h1
    exact (h σ hx).2 ⟨p, hp, h1.2⟩
  · intro hQ
    obtain ⟨σ, p, h1, hp, rfl⟩ := G.mem_val.1 hx
    obtain ⟨q, hq, h2⟩ := (h σ hx).1 hQ
    refine ⟨σ, q, hq, ?_, rfl⟩
    rw [mem_sep, pfst_opair, psnd_opair]
    exact ⟨opair_mem_prod.2 ⟨hT β hβ σ p h1, G.mem_P hq⟩, h2⟩

end DerivedModel
