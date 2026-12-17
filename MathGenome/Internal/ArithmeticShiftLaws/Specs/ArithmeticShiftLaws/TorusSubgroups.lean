import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterLattice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.Quotient

open Module
open ComplexShiftLimits.LatticeSpec ComplexShiftLimits.NoiseSpec

namespace ArithmeticShiftLaws.TorusSubgroupsSpec

/-- The integer characters trivial on the subgroup. -/
def annihilator {s : ℕ} (K : Subgroup (Torus s)) : Submodule ℤ (ExponentVector s) :=
  AddSubgroup.toIntSubmodule
    { carrier := {v | ∀ z ∈ K, torusCharacter v z = 1}
      zero_mem' := by simp [torusCharacter]
      add_mem' := by
        intro a b ha hb z hz
        change torusCharacter (a + b) z = 1
        rw [show torusCharacter (a + b) z = torusCharacter a z * torusCharacter b z by
          simp only [torusCharacter, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]]
        rw [ha z hz, hb z hz, mul_one]
      neg_mem' := by
        intro a ha z hz
        change torusCharacter (-a) z = 1
        rw [show torusCharacter (-a) z = (torusCharacter a z)⁻¹ by
          simp only [torusCharacter, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]]
        rw [ha z hz, inv_one] }

def charactersSeparateStatement : Prop :=
  ∀ {s : ℕ} (K : Subgroup (Torus s)), IsClosed (K : Set (Torus s)) →
    ∀ x y : Torus s,
      x * y⁻¹ ∈ K ↔ ∀ v ∈ annihilator K, torusCharacter v x = torusCharacter v y

/-- Lift the principal arguments, solve the real linear system, and exponentiate. -/
noncomputable def angleSection {s m : ℕ} (S : (Fin m → ℝ) →ₗ[ℝ] (Fin s → ℝ)) :
    Torus m → Torus s :=
  fun y j => Circle.exp (S (fun i => Complex.arg (y i : ℂ)) j)

def principalAngleSectionStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)
    (S : (Fin m → ℝ) →ₗ[ℝ] (Fin s → ℝ)),
    (CharacterLatticeSpec.realBasisMatrix b).mulVecLin.comp S = LinearMap.id →
      Measurable (angleSection S) ∧ Function.RightInverse (angleSection S) (torusProjection b)

/-- Every ordered basis of the annihilator induces the topological quotient. -/
def basisProjectionStatement : Prop :=
  ∀ {s m : ℕ} (K : Subgroup (Torus s)), IsClosed (K : Set (Torus s)) →
    ∀ b : Basis (Fin m) ℤ (annihilator K),
      Continuous (torusProjection b) ∧ Function.Surjective (torusProjection b) ∧
      (torusProjection b).ker = K ∧
      (∃ e : Torus s ⧸ K ≃ₜ* Torus m,
        ∀ z : Torus s, e (QuotientGroup.mk z) = torusProjection b z) ∧
      ∃ S : (Fin m → ℝ) →ₗ[ℝ] (Fin s → ℝ),
        (CharacterLatticeSpec.realBasisMatrix b).mulVecLin.comp S = LinearMap.id ∧
        Measurable (angleSection S) ∧ Function.RightInverse (angleSection S) (torusProjection b)

def quotientTorusStatement : Prop :=
  ∀ {s : ℕ} (K : Subgroup (Torus s)), IsClosed (K : Set (Torus s)) →
    ∃ (m : ℕ) (b : Basis (Fin m) ℤ (annihilator K)) (e : Torus s ⧸ K ≃ₜ* Torus m)
      (σ : Torus m → Torus s),
      (∀ z : Torus s, e (QuotientGroup.mk z) = torusProjection b z) ∧
      Measurable σ ∧ Function.RightInverse σ (torusProjection b)

end ArithmeticShiftLaws.TorusSubgroupsSpec
