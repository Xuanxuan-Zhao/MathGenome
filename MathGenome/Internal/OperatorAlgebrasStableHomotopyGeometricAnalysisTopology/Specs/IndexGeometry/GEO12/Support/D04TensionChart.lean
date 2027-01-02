import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Deturck
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapEnergy

noncomputable section
open scoped Manifold ContDiff Matrix
namespace IndexGeometry.GEO12.D04TensionChart
open Geometry MapEnergy Deturck
variable {M : Manifold}

def P (u : M → M) (a c : M) (i : Ix M) (y : M) : Model M :=
  components c (u y) (differential u y (coordField a i y))

def gamma (k : RiemannianMetric M) (b y : M) (i j : Ix M) : Model M :=
  components b y (nabla k (coordField b i) (coordField b j) y)

def partialP (u : M → M) (a c x : M) (i j : Ix M) : Model M :=
  mfderiv M.model 𝓘(ℝ, Model M) (P u a c j) x (coordField a i x)

/-- The matrix inverse here is the defining expression of OrdinaryJet.inv. -/
def Statement : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g h : RiemannianMetric M) (u : M → M)
    (U : Set M), IsOpen U → ContMDiffOn M.model M.model ∞ u U →
    ∀ a c x : M, x ∈ U → x ∈ (Sobolev.chart a).source → u x ∈ (Sobolev.chart c).source →
    components c (u x) (tension g h u x) =
      ∑ i, ∑ j, (Matrix.of (fun r s => component g a r s x))⁻¹ i j •
        (partialP u a c x i j +
         (∑ r, ∑ s, (P u a c i x r * P u a c j x s) • gamma h c (u x) r s) -
         ∑ l, gamma g a x i j l • P u a c l x)
end IndexGeometry.GEO12.D04TensionChart
