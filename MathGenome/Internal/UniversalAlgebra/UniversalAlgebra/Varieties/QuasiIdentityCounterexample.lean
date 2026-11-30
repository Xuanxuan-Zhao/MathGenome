import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GroupModuleSignatures
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.QuasiIdentitySemantics
import Mathlib.Data.ZMod.Basic

universe s

namespace UniversalAlgebra

/-- The group quasi-identity `x * x ≈ 1 ⇒ x ≈ 1` in a single-variable context. -/
def groupSquareQuasiIdentity : QuasiIdentity groupSignature.{s} :=
  let x : Term groupSignature.{s} (Fin 1) := .var 0
  let square : Term groupSignature.{s} (Fin 1) := .app ⟨.mul⟩ (fun _ => x)
  let unit : Term groupSignature.{s} (Fin 1) := .app ⟨.one⟩ Fin.elim0
  QuasiIdentity.ofEquations 1 1 (fun _ => (square, unit)) (x, unit)

/-- In the infinite cyclic group, an element whose square is the unit is the unit. -/
theorem int_satisfies_groupSquareQuasiIdentity :
    (groupAlgebra.{s, 0} (Multiplicative ℤ)).SatisfiesQuasiIdentity
      groupSquareQuasiIdentity := by
  intro v premises
  have square_eq := premises (0 : Fin 1)
  change (v (0 : Fin 1)).toAdd + (v (0 : Fin 1)).toAdd = 0 at square_eq
  change (v (0 : Fin 1)).toAdd = 0
  omega

/-- The nonidentity element of the cyclic group of order two has square equal to the unit. -/
theorem zmodTwo_not_satisfies_groupSquareQuasiIdentity :
    ¬ (groupAlgebra.{s, 0} (Multiplicative (ZMod 2))).SatisfiesQuasiIdentity
      groupSquareQuasiIdentity := by
  intro satisfies
  let v : Fin 1 → Multiplicative (ZMod 2) := fun _ => Multiplicative.ofAdd 1
  have unit_eq := satisfies v (by
    intro i
    change (1 : ZMod 2) + 1 = 0
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact ZMod.natCast_self 2)
  change (1 : ZMod 2) = 0 at unit_eq
  exact one_ne_zero unit_eq

/-- Reduction modulo two is a surjective homomorphism of the group algebras. -/
theorem int_to_zmodTwo_surjective_hom :
    ∃ h : Hom (groupAlgebra.{s, 0} (Multiplicative ℤ))
        (groupAlgebra.{s, 0} (Multiplicative (ZMod 2))),
      Function.Surjective h.toFun ∧
        ∀ z : ℤ, h.toFun (Multiplicative.ofAdd z) = Multiplicative.ofAdd (z : ZMod 2) := by
  let h : Hom (groupAlgebra.{s, 0} (Multiplicative ℤ))
      (groupAlgebra.{s, 0} (Multiplicative (ZMod 2))) :=
    { toFun := fun z => Multiplicative.ofAdd (z.toAdd : ZMod 2)
      map_op' := by
        rintro ⟨op⟩ a
        apply Multiplicative.toAdd.injective
        cases op with
        | mul => exact Int.cast_add _ _
        | inv => exact Int.cast_neg _
        | one => exact Int.cast_zero }
  refine ⟨h, ?_, fun _ => rfl⟩
  intro b
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective b.toAdd
  exact ⟨Multiplicative.ofAdd z, congrArg Multiplicative.ofAdd hz⟩

end UniversalAlgebra
