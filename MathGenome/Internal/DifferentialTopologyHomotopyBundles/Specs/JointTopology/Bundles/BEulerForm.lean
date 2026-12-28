import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernLine
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPfaffian
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerClassComparison

noncomputable section
namespace JointTopology.Bundles.EulerForm
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData P202.ConnectionData
open Geo0702.BundleData (IsMetricCompatible)
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
universe u v

/-- Positive ordered fibre simplices normalize the integral Thom class.
The Euler class is its restriction along the zero section. -/
def comparisonType : Prop :=
  Specs.Geo0702.Euler.EulerClassComparison.eulerClassComparisonType.{u,v}

/-- Formula in any oriented orthonormal frame. The connection coefficient
of the unit complex vector is i A₁₀, so its curvature is i dA₁₀. -/
def planeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (A : SquareForms S 2 1), isSkewValue A →
    let α := exteriorDerivativeValue S 1 (A 1 0)
    curvatureMatrixValue A 0 1 = -α ∧
    eulerFormValue (m := 1) (curvatureMatrixValue A) = (2 * Real.pi)⁻¹ • (-α)

/-- Real matrix of multiplication by i a in the basis (1,i). -/
def realMatrix (a : ℝ) : Pfaffian.Mat 2 :=
  let z := Complex.I * a
  !![z.re, (z * Complex.I).re; z.im, (z * Complex.I).im]

open Frames SmoothManifolds.TangentData Specs.Geo0702.Core.Principal InvariantData
def lineType : Prop :=
  (∀ a : ℝ, realMatrix a 0 1 = -a ∧
    Pfaffian.pf 1 ((2 * Real.pi)⁻¹ • realMatrix a) = -a / (2 * Real.pi)) ∧
  (∀ (C : ChernLine.Model) (Q : homogeneous C.H 1), ChernLine.Normalized C Q ↔
    ∃ b : SmoothGerm C.L 1, b.val = Filter.Germ.ofFun ChernLine.coord ∧
      ∀ x : PrincipalLieAlgebra C.L,
        Q.val x = Pfaffian.pf 1 ((2 * Real.pi)⁻¹ • realMatrix (x.val b))) ∧
  ChernLine.resultType

def reversalType : Prop :=
  ∀ {n m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o o' : BundleOrientation B),
    (∀ p, o'.fiber p = -o.fiber p) →
    ∀ (C : Connection B) (hC : IsMetricCompatible C g.form)
      (ω : smoothFormValue S (2*m)), IsEulerForm hm g o C hC ω →
        IsEulerForm hm g o' C hC (-ω)
end JointTopology.Bundles.EulerForm
