import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Mu

namespace PC2D1.FND04.Mu

namespace Interface
def Var := @PC2D1.FND04.Mu.Var
def Formula := @PC2D1.FND04.Mu.Formula
def Formula_fv := @PC2D1.FND04.Mu.Formula.fv
def Formula_Closed := @PC2D1.FND04.Mu.Formula.Closed
def Formula_fresh := @PC2D1.FND04.Mu.Formula.fresh
def Formula_substMany := @PC2D1.FND04.Mu.Formula.substMany
def Formula_subst := @PC2D1.FND04.Mu.Formula.subst
def Env := @PC2D1.FND04.Mu.Env
def update := @PC2D1.FND04.Mu.update
def box := @PC2D1.FND04.Mu.box
def dia := @PC2D1.FND04.Mu.dia
end Interface

namespace Formula

theorem fresh_not_mem (A : Formula) (σ : Var → Formula) {z : Var} (hz : z ∈ A.fv) :
    A.fresh σ ∉ (σ z).fv := by
  intro h
  have h₁ : A.fresh σ ≤ (σ z).fv.sup id := Finset.le_sup (f := id) h
  have h₂ := Finset.le_sup (f := fun t => (σ t).fv.sup id) hz
  exact Nat.not_succ_le_self _ (h₁.trans h₂)

private theorem binder_fv (A : Formula) (x w : Var) (σ : Var → Formula)
    (ih : ∀ τ : Var → Formula, w ∈ (A.substMany τ).fv ↔ ∃ z ∈ A.fv, w ∈ (τ z).fv) :
    w ∈ (A.substMany fun z => if z = x then var (A.fresh σ) else σ z).fv.erase
      (A.fresh σ) ↔ ∃ z ∈ A.fv.erase x, w ∈ (σ z).fv := by
  rw [Finset.mem_erase, ih]
  constructor
  · rintro ⟨hne, z, hz, hw⟩
    by_cases e : z = x
    · simp [e, fv, hne] at hw
    · exact ⟨z, Finset.mem_erase.mpr ⟨e, hz⟩, by simpa [e] using hw⟩
  · rintro ⟨z, hz, hw⟩
    obtain ⟨e, hz'⟩ := Finset.mem_erase.mp hz
    exact ⟨fun eq => A.fresh_not_mem σ hz' (eq ▸ hw), z, hz', by simpa [e] using hw⟩

/-- Every free occurrence contributed by a relevant replacement survives
the surrounding binders, and there are no other free names. -/
theorem mem_fv_substMany (A : Formula) (w : Var) (σ : Var → Formula) :
    w ∈ (A.substMany σ).fv ↔ ∃ z ∈ A.fv, w ∈ (σ z).fv := by
  induction A generalizing σ with
  | mu x A ih | nu x A ih =>
    simp only [substMany, fv]
    exact binder_fv A x w σ ih
  | conj A B ha hb | disj A B ha hb =>
    simp only [substMany, fv, Finset.mem_union, ha, hb, or_and_right, exists_or]
  | box A h | dia A h => simpa only [substMany, fv] using h σ
  | _ => simp [substMany, fv]

end Formula
end PC2D1.FND04.Mu
