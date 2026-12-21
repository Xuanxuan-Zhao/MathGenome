import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.IntegralDatum
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.DiscreteSubset

/-! The full lattice in the real torus Lie algebra in Result D02.08. -/

namespace GeoEleven.D02.DatumFullLatticeSpecs

open IntegralRootDatum

universe u v

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

/-- The canonical real vector space topology on the realification. -/
abbrev realificationTopology (Λ : Type u) [AddCommGroup Λ] [Module ℤ Λ] :
    TopologicalSpace (Realification Λ) :=
  moduleTopology ℝ (Realification Λ)

/-- The integral points embed as a closed discrete subset of the realification. -/
def closedDiscreteType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ],
    letI := realificationTopology Λ
    Function.Injective (toReal (Λ := Λ)) ∧
      IsClosed (Set.range (toReal (Λ := Λ))) ∧ IsDiscrete (Set.range (toReal (Λ := Λ)))

/-- The closed parallelepiped of the real extension of an integral basis is compact
and its lattice translates cover the realification. -/
def parallelepipedType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] {ι : Type v} [Fintype ι]
    (b : Module.Basis ι ℤ Λ),
    letI := realificationTopology Λ
    let P := parallelepiped (b.baseChange ℝ)
    IsCompact P ∧ ∀ x : Realification Λ, ∃ l : Λ, x - toReal l ∈ P

/-- Scalar extension identifies the integral dual with the real linear functionals
whose restriction to the lattice is integer-valued. -/
def integralDualType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ],
    Set.BijOn (realRoot (Λ := Λ)) Set.univ
      {f | ∀ l : Λ, ∃ n : ℤ, f (toReal l) = (n : ℝ)}

end GeoEleven.D02.DatumFullLatticeSpecs
