import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Support

noncomputable section

open MeasureTheory

namespace Geo05.MTorusSpaceSpec

open MTorusSpec

/-- The additive structure transported from the common torus. -/
instance flatAddCommGroup (F : PlaneNorm) : AddCommGroup (Flat F) :=
  (torusEquiv F).toEquiv.symm.addCommGroup

/-- The topology identified with the quotient topology by the metric interface. -/
abbrev flatTopology (F : PlaneNorm) : TopologicalSpace (Flat F) :=
  TopologicalSpace.induced Flat.toTorus (inferInstance : TopologicalSpace T)

def Geometry : Prop :=
  ∀ F : PlaneNorm, ∃ m : MetricSpace (Flat F),
    m.toDist.dist = flatDist F ∧
    m.toUniformSpace.toTopologicalSpace = flatTopology F ∧
    @borel (Flat F) m.toUniformSpace.toTopologicalSpace = (inferInstance : MeasurableSpace (Flat F)) ∧
    @CompactSpace (Flat F) m.toUniformSpace.toTopologicalSpace ∧
    Nonempty (Flat F) ∧ @SegmentSpec.Geodesic (Flat F) m

def TopologicalIdentification : Prop :=
  ∀ F : PlaneNorm,
    letI : TopologicalSpace (Flat F) := flatTopology F
    ∃ e : T ≃ₜ Flat F,
      e.toEquiv = (torusEquiv F).toEquiv

def HaarProbability : Prop :=
  ∀ F : PlaneNorm, IsProbabilityMeasure (flatMeasure F)

def AdditiveHaar : Prop :=
  ∀ F : PlaneNorm,
    letI : TopologicalSpace (Flat F) := flatTopology F
    (flatMeasure F).IsAddHaarMeasure

def FullSupport : Prop :=
  ∀ F : PlaneNorm,
    letI : TopologicalSpace (Flat F) := flatTopology F
    (flatMeasure F).support = Set.univ

def MeasureIdentification : Prop :=
  ∀ F : PlaneNorm,
    MeasurePreserving (torusEquiv F) haar (flatMeasure F) ∧
    MeasurePreserving (torusEquiv F).symm (flatMeasure F) haar

def AeIdentification : Prop :=
  ∀ (F : PlaneNorm) (p : Flat F → Prop),
    (∀ᵐ x ∂flatMeasure F, p x) ↔ ∀ᵐ t ∂haar, p (torusEquiv F t)

def L2Identification : Prop :=
  ∀ F : PlaneNorm, ∃ e : Lp ℝ 2 haar ≃ₗᵢ[ℝ] Lp ℝ 2 (flatMeasure F),
    (∀ f : Lp ℝ 2 haar, (e f : Flat F → ℝ) =ᵐ[flatMeasure F] f ∘ (torusEquiv F).symm) ∧
    (∀ g : Lp ℝ 2 (flatMeasure F), (e.symm g : T → ℝ) =ᵐ[haar] g ∘ torusEquiv F)

end Geo05.MTorusSpaceSpec
