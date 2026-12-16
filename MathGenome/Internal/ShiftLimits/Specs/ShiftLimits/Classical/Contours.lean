import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPrimitive
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApHomotopy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApContour
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApComplexLimits
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApParameterIntegrals
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDiskBounds
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueTheorem
import Mathlib.Analysis.Meromorphic.NormalForm

/-! Scalar complex integration and convergence (Appendix A). The definitions of
subdivision integrals, canonical residues and contours are shared with OrdinaryV89. -/

namespace Specs.ShiftLimits.Classical.Contours


def triangleIntegralZero : Prop := OrdinaryV89.ApPrimitiveSpec.triangleIntegralZero
def primitiveOnBall : Prop := OrdinaryV89.ApPrimitiveSpec.primitiveOnBall
def existsSubdivision : Prop := OrdinaryV89.ApHomotopySpec.existsSubdivision
def integral_eq_of_subdivision : Prop := OrdinaryV89.ApHomotopySpec.integral_eq_of_subdivision
def integral_add : Prop := OrdinaryV89.ApHomotopySpec.integral_add
def integral_reverse : Prop := OrdinaryV89.ApHomotopySpec.integral_reverse
def integral_affine : Prop := OrdinaryV89.ApHomotopySpec.integral_affine
def integral_eq_intervalIntegral : Prop := OrdinaryV89.ApHomotopySpec.integral_eq_intervalIntegral
def pathIntegral_trans : Prop := OrdinaryV89.ApHomotopySpec.pathIntegral_trans
def pathIntegral_symm : Prop := OrdinaryV89.ApHomotopySpec.pathIntegral_symm
def pathIntegral_eq_curveIntegral : Prop := OrdinaryV89.ApHomotopySpec.pathIntegral_eq_curveIntegral
def closed_homotopy : Prop := OrdinaryV89.ApHomotopySpec.closed_homotopy
def cauchyIntegralFormula : Prop := OrdinaryV89.ApContourSpec.cauchyIntegralFormula
def taylorSeriesAndEstimate : Prop := OrdinaryV89.ApContourSpec.taylorSeriesAndEstimate
def zeroOrder : Prop := OrdinaryV89.ApContourSpec.zeroOrder
def identityPrinciple : Prop := OrdinaryV89.ApContourSpec.identityPrinciple
def holomorphicLogOnDisk : Prop := OrdinaryV89.ApContourSpec.holomorphicLogOnDisk
def holomorphicLimit : Prop := Specs.OrdinaryV89.ApComplexLimits.holomorphicLimit
def circleIntegralCommutes.{u} : Prop := OrdinaryV89.ApParameterIntegralsSpec.circleIntegralCommutes.{u}
def holomorphicIntegral.{u} : Prop := OrdinaryV89.ApParameterIntegralsSpec.holomorphicIntegral.{u}
def iteratedDerivIntegral.{u} : Prop := OrdinaryV89.ApParameterIntegralsSpec.iteratedDerivIntegral.{u}
def maximumModulus : Prop := OrdinaryV89.ApDiskBoundsSpec.maximumModulus
def constantOfLocalMaximum : Prop := OrdinaryV89.ApDiskBoundsSpec.constantOfLocalMaximum
def halfPlaneDiskBound : Prop := OrdinaryV89.ApDiskBoundsSpec.halfPlaneDiskBound
def polynomialHasRoot : Prop := OrdinaryV89.ApDiskBoundsSpec.polynomialHasRoot
def normalizedRootFactorization : Prop := OrdinaryV89.ApDiskBoundsSpec.normalizedRootFactorization
def laurentExpansion : Prop := OrdinaryV89.ApResidueTheoremSpec.laurentExpansion
def residue_eq_of_clearing : Prop := OrdinaryV89.ApResidueTheoremSpec.residue_eq_of_clearing
def laurentAtMeromorphicPoint : Prop := OrdinaryV89.ApResidueTheoremSpec.laurentAtMeromorphicPoint
def diskResidueFormula : Prop := OrdinaryV89.ApResidueTheoremSpec.diskResidueFormula
def rectangleResidueFormula : Prop := OrdinaryV89.ApResidueTheoremSpec.rectangleResidueFormula
def mappedRectangleResidueFormula : Prop := OrdinaryV89.ApResidueTheoremSpec.mappedRectangleResidueFormula
def truncatedContourLimit : Prop := OrdinaryV89.ApResidueTheoremSpec.truncatedContourLimit
def truncatedDiskLimit : Prop := OrdinaryV89.ApResidueTheoremSpec.truncatedDiskLimit
def truncatedRectangleLimit : Prop := OrdinaryV89.ApResidueTheoremSpec.truncatedRectangleLimit
def truncatedMappedRectangleLimit : Prop := OrdinaryV89.ApResidueTheoremSpec.truncatedMappedRectangleLimit

open Complex Filter Metric Set
open scoped Topology
open OrdinaryV89.ApResidueTheoremSpec (closedRectangle openRectangle rectangleMap
  mappedRectangleIntegral rectangleIntegral residue)

/-- The meromorphic order is negative precisely at a pole. -/
def polesIn (f : ℂ → ℂ) (K : Set ℂ) : Set ℂ :=
  {z ∈ K | meromorphicOrderAt f z < 0}

/-- No boundary poles means every pole on the closed disk belongs to the open disk.
The finite enumeration of the poles follows from meromorphicity near the closure. -/
def diskResidueAtPoles : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {c : ℂ} {r : ℝ},
    IsOpen U → MeromorphicOn f U → 0 < r → closedBall c r ⊆ U →
    polesIn f (closedBall c r) ⊆ ball c r →
    ∃ P : Finset ℂ, (↑P : Set ℂ) = polesIn f (closedBall c r) ∧
      (∮ z in C(c, r), f z) = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P, residue f a

/-- A nonzero complex affine multiplier allows arbitrary orientation of the rectangle's axes,
with positive traversal of its boundary. -/
def mappedRectangleResidueAtPoles : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {u v b d : ℂ},
    IsOpen U → MeromorphicOn f U → d ≠ 0 → u.re < v.re → u.im < v.im →
    rectangleMap b d '' closedRectangle u v ⊆ U →
    polesIn f (rectangleMap b d '' closedRectangle u v) ⊆
      rectangleMap b d '' openRectangle u v →
    ∃ P : Finset ℂ, (↑P : Set ℂ) = polesIn f (rectangleMap b d '' closedRectangle u v) ∧
      mappedRectangleIntegral u v b d f = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P, residue f a

def rectangleResidueAtPoles : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {u v : ℂ},
    IsOpen U → MeromorphicOn f U → u.re < v.re → u.im < v.im → closedRectangle u v ⊆ U →
    polesIn f (closedRectangle u v) ⊆ openRectangle u v →
    ∃ P : Finset ℂ, (↑P : Set ℂ) = polesIn f (closedRectangle u v) ∧
      rectangleIntegral u v f = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P, residue f a

/-- The logarithm on a disk, with no choice of a logarithm required as an input. -/
def hasHolomorphicLogOnDisk : Prop :=
  ∀ {f : ℂ → ℂ} {a : ℂ} {r : ℝ}, 0 < r →
    DifferentiableOn ℂ f (ball a r) → (∀ z ∈ ball a r, f z ≠ 0) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧ EqOn (exp ∘ g) f (ball a r)

/-- When the extra boundary pieces tend to zero, convergence of either the
truncated integrals or their scaled residue sums gives convergence of the other. -/
def truncatedContourConvergence.{u} : Prop :=
  ∀ {ι : Type u} {l : Filter ι} {f : ℂ → ℂ} {P : ι → Finset ℂ}
    {J B : ι → ℂ} {s : ℂ},
    (∀ᶠ n in l, J n + B n = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P n, residue f a) →
    Tendsto B l (𝓝 0) →
    (Tendsto J l (𝓝 ((2 * (Real.pi : ℂ) * I) * s)) ↔
      Tendsto (fun n ↦ ∑ a ∈ P n, residue f a) l (𝓝 s))

end Specs.ShiftLimits.Classical.Contours
