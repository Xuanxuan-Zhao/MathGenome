import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.GroupRingExamples
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.MalcevSufficiency
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PermutabilityModularity
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GroupModuleSignatures

universe s u

namespace UniversalAlgebra

/-- The ternary group term `(x * y⁻¹) * z`. -/
def groupMalcevTerm : Term groupSignature.{s} (Fin 3) :=
  .app ⟨.mul⟩ ![.app ⟨.mul⟩ ![.var 0, .app ⟨.inv⟩ ![.var 1]], .var 2]

/-- The ternary ring term `(x + -y) + z` in either ring signature. -/
def ringMalcevTerm (withOne : Bool) : Term (ringSignature withOne) (Fin 3) :=
  .app .add ![.app .add ![.var 0, .app .neg ![.var 1]], .var 2]

/-- The group term satisfies the Mal'cev identities, so group congruences
permute and their lattice is modular. -/
theorem group_congruences (G : Type u) [Group G] :
    let M := groupAlgebra.{s, u} G
    (∀ x y z, groupMalcevTerm.eval M ![x, y, z] = x * y⁻¹ * z) ∧
      groupMalcevTerm.IsMalcev M ∧ M.CongruencePermutable ∧ M.CongruenceModular := by
  dsimp only
  have eval (x y z : G) :
      groupMalcevTerm.eval (groupAlgebra.{s, u} G) ![x, y, z] = x * y⁻¹ * z := rfl
  have malcev : groupMalcevTerm.IsMalcev (groupAlgebra.{s, u} G) := by
    constructor
    · intro x y
      rw [eval, mul_inv_cancel, one_mul]
    · intro x y
      rw [eval, mul_assoc, inv_mul_cancel, mul_one]
  have permutable := malcev.congruencePermutable
  exact ⟨eval, malcev, permutable, permutable.congruenceModular⟩

private theorem malcev_of_eval_sub_add {S : Signature.{s}} {A : Type u} [AddGroup A]
    {M : Algebra S A} {p : Term S (Fin 3)}
    (eval : ∀ x y z, p.eval M ![x, y, z] = x - y + z) : p.IsMalcev M := by
  constructor
  · intro x y
    rw [eval, sub_self, zero_add]
  · intro x y
    rw [eval, sub_add_cancel]

/-- The ring term satisfies the Mal'cev identities in the signature with unit. -/
theorem ring_congruences (R : Type u) [Ring R] :
    let M := ringAlgebra R
    (∀ x y z, (ringMalcevTerm true).eval M ![x, y, z] = x - y + z) ∧
      (ringMalcevTerm true).IsMalcev M ∧ M.CongruencePermutable ∧ M.CongruenceModular := by
  dsimp only
  have eval (x y z : R) : (ringMalcevTerm true).eval (ringAlgebra R) ![x, y, z] =
      x - y + z := by
    change (x + -y) + z = x - y + z
    rw [sub_eq_add_neg]
  have malcev := malcev_of_eval_sub_add eval
  have permutable := malcev.congruencePermutable
  exact ⟨eval, malcev, permutable, permutable.congruenceModular⟩

/-- The same term gives permutability and modularity in the ring signature without unit. -/
theorem nonUnitalRing_congruences (R : Type u) [NonUnitalRing R] :
    let M := nonUnitalRingAlgebra R
    (∀ x y z, (ringMalcevTerm false).eval M ![x, y, z] = x - y + z) ∧
      (ringMalcevTerm false).IsMalcev M ∧ M.CongruencePermutable ∧ M.CongruenceModular := by
  dsimp only
  have eval (x y z : R) :
      (ringMalcevTerm false).eval (nonUnitalRingAlgebra R) ![x, y, z] = x - y + z := by
    change (x + -y) + z = x - y + z
    rw [sub_eq_add_neg]
  have malcev := malcev_of_eval_sub_add eval
  have permutable := malcev.congruencePermutable
  exact ⟨eval, malcev, permutable, permutable.congruenceModular⟩

end UniversalAlgebra
