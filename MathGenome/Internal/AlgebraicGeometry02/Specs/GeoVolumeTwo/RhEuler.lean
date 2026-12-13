import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhLength
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section
namespace GeoVolumeTwo.RH
attribute [local instance] scalars

def lineAction (M : ModD) (t : LineD) : Module.End ℂ M where
  toFun x := t • x
  map_add' := smul_add t
  map_smul' a x := by
    change t • (algebraMap ℂ LineD a • x) = algebraMap ℂ LineD a • t • x
    rw [← mul_smul, ← Algebra.commutes, mul_smul]

abbrev weightSpace (M : ModD) (μ : ℂ) := (lineAction M E).maxGenEigenspace μ

def EulerFinite (M : ModD) : Prop :=
  ∀ x : M, ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ x ∈ U ∧
    ∀ y ∈ U, E • y ∈ U
end GeoVolumeTwo.RH

namespace Specs.GeoVolumeTwo.RhEuler
open _root_.GeoVolumeTwo.RH
attribute [local instance] scalars

def criterion : Prop :=
  ∀ (M : ModD) (C : TorusConnection), Holonomic M → Restriction M C →
    (RegularHolonomic M ↔ RegularSingular C.toGenericConnection)

def localFinite : Prop := ∀ M : ModD, RegularHolonomic M → EulerFinite M

def weights : Prop :=
  ∀ M : ModD, RegularHolonomic M →
    (∀ μ, FiniteDimensional ℂ (weightSpace M μ)) ∧
    ∃ s : Finset ℂ, ∀ μ, weightSpace M μ ≠ ⊥ → ∃ α ∈ s, ∃ k : ℤ, μ = α + k

def adjacent : Prop :=
  ∀ (M : ModD), RegularHolonomic M → ∀ μ : ℂ, μ ≠ -1 →
    Set.BijOn (lineAction M z) (weightSpace M μ) (weightSpace M (μ+1))
end Specs.GeoVolumeTwo.RhEuler
