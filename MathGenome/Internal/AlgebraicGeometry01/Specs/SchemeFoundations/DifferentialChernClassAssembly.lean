import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClassConstruction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveLineDifferentialCohomology

open AlgebraicGeometry CategoryTheory
open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.DifferentialChernClassConstruction (CoverIndependence)
open Specs.SchemeFoundations.ProjectiveLineDifferentialCohomology
  (QuotientLaurentFormsStatement)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

universe u

namespace Specs.SchemeFoundations.DifferentialChernClassAssembly

/-- The standard Čech comparison followed by Laurent residue identifies the
first differential cohomology of the projective line with the ground field.
The value of the class of the dual of the twisting line is `-1` in this
identification, using the ordered charts and the coordinate `X₁ / X₀`. -/
def ProjectiveLineNormalization (c : ChernFamily.{u}) : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ (hs : IsSeparated (lineStructure k))
      (hf : LocallyOfFiniteType (lineStructure k))
      (hq : QuasiCompact (lineStructure k))
      (C : StandardCharts (base k) 1)
      (M : LineBundle (projectiveLine k))
      (A : ProjectiveLineCalculation k C)
      (e : DifferentialComparison (lineStructure k) (lineOpens C)),
      M.val = negativeTwist k C ∧
      IsDifferentialComparison (lineStructure k) (lineOpens C) e ∧
      A.cechResidue ((e 1).hom (@c k _ (projectiveLine k) (lineStructure k)
        hs hf hq (picClass M))) = -1

/-- Over every field, the logarithmic transition formula defines an additive
class on Picard groups, independent of finite affine trivializations and
compatible with restriction to closed subschemes. The two standard charts
give the Laurent residue calculation and normalize the class of the dual
twisting line. -/
def DifferentialChernClassStatement : Prop :=
  CoverIndependence.{u} ∧ LaurentResidueStatement.{u} ∧ QuotientLaurentFormsStatement.{u} ∧
    ∃ c : ChernFamily.{u}, IsChernFamily c ∧ ClosedCompatibility c ∧
      ProjectiveLineNormalization c

end Specs.SchemeFoundations.DifferentialChernClassAssembly
