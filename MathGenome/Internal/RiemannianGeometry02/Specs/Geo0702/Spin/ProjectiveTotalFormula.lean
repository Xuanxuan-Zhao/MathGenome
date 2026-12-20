import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveFormula
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveGridOperator

open CategoryTheory HomologicalComplex
open P202Specs.CupProduct (H NaturalCohomologyRing)
open P202Specs.SmallChainHomology (OpenCover)
open Specs.Geo0702.Spin.ProjectiveGridOperator
open Specs.Geo0702.Spin.ProjectiveFormula (formula)
open Geo0702.TotalComparison.Spec (totalMap)

namespace Specs.Geo0702.Spin.ProjectiveTotalFormula

universe u z

/-- A total quasi-isomorphism for the modeled cup-power grid map induces
the finite cup-power formula in ordinary singular cohomology. -/
def formulaOfTotalQuasiIso_type : Prop :=
  ∀ {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
    (f : X ⟶ Y) (U : OpenCover Y α)
    {K L : CoverGrid.{max u z}} (eY : Coordinates U K)
    (eX : Coordinates (inverseImageCover f U) L)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1)
    {r : ℕ} (g : shiftSum K r ⟶ L),
    ProjectiveGridModel eY eX μ x g → QuasiIso (totalMap g) →
    ∀ k : ℕ, Function.Bijective (formula f μ x r k)

end Specs.Geo0702.Spin.ProjectiveTotalFormula
