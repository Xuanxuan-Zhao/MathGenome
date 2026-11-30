import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.Permutability

universe s u

namespace UniversalAlgebra

/-- A nonempty algebra with pairwise permuting congruences has a modular congruence lattice. -/
theorem Algebra.CongruencePermutable.congruenceModular
    {S : Signature.{s}} {A : Type u} [Nonempty A] {M : Algebra S A}
    (h : M.CongruencePermutable) : M.CongruenceModular := by
  intro α β γ hγα
  apply le_antisymm
  · apply Congruence.le_iff.mpr
    intro a b hab
    obtain ⟨habα, habJoin⟩ := (Congruence.inf_rel_iff α (β ⊔ γ) a b).mp hab
    have comp_eq := (Congruence.permutes_iff_comp_eq_sup γ β).mp (h γ β)
    have habComp : Relation.Comp γ β a b := by
      rw [comp_eq, sup_comm γ β]
      exact habJoin
    obtain ⟨c, hacγ, hcbβ⟩ := habComp
    have hacα := Congruence.le_iff.mp hγα hacγ
    have hcbα := α.toSetoid.trans' (α.toSetoid.symm' hacα) habα
    have hcb := (Congruence.inf_rel_iff α β c b).mpr ⟨hcbα, hcbβ⟩
    have left_le : α ⊓ β ≤ (α ⊓ β) ⊔ γ := le_sup_left
    have right_le : γ ≤ (α ⊓ β) ⊔ γ := le_sup_right
    exact ((α ⊓ β) ⊔ γ).toSetoid.trans'
      (Congruence.le_iff.mp right_le hacγ) (Congruence.le_iff.mp left_le hcb)
  · exact sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf hγα le_sup_right)

end UniversalAlgebra
