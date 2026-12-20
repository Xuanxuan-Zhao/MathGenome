import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveFormula
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveGridOperator

noncomputable section

open CategoryTheory Bundle TopologicalSpace
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open Specs.Geo0702.Spin.ProjectiveFormula (projection)
open Specs.Geo0702.Spin.ProjectiveGridOperator
open P202Specs.CupProduct (NaturalCohomologyRing)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)

namespace Specs.Geo0702.Spin.ProjectiveColumnComparison

universe u v z

/-- Every column of the modeled projective cup-power map induces an
isomorphism on cohomology, for every choice of its cycle representatives. -/
def projectiveColumnsQuasiIso_type : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m ι E) {κ : Type (max u v)}
    (T : B.TautologicalPresentation κ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions))),
    FramePrincipalFormula (liftTransitions (dual T.transitions)) D →
    ∀ {α : Type z} [LinearOrder α] (U : OpenCover (TopCat.of Y) α), GoodCover U →
    ∀ (μ : NaturalCohomologyRing.{0,u} F₂)
      {K L : CoverGrid.{max u z}} (eY : Coordinates U K)
      (eX : Coordinates (inverseImageCover (projection B) U) L)
      (g : shiftSum K (m+1) ⟶ L),
      ProjectiveGridModel eY eX μ (w1 D) g →
      ∀ p, QuasiIso (g.f p)

end Specs.Geo0702.Spin.ProjectiveColumnComparison
