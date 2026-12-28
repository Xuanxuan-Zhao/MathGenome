import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGauge

noncomputable section
namespace JointTopology.Bundles.FlatObstructions
open Frames FrameEquivalence SmoothFrames Specs.Geo0702.Core.Principal
open P202Specs.CupProduct P202Specs.CohomologyPairs Geo0702.Cohomology.Spec
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
universe u v

/-- A flat connection on a smooth isometric frame bundle for the given lift. -/
def HasFlat {K : Type} [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V : VBundle K X} (A : Lift S V) : Prop :=
  ∃ (r : ℕ) (C : MatrixModel (isometryGroup K r).subtype)
    (m : V.Metric) (P : Type) (_ : TopologicalSpace P)
    (B : Principal C S P)
    (J : Link (isometryGroup K r).subtype B.toPrincipalBundle V (some m)),
    Evaluates (B := B) A J ∧ ∃ ω, GaugeData.IsFlat B ω

def chernType : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle ℂ X} (A : Lift S V), HasFlat A →
    ∀ (μ : NaturalCohomologyRing.{0,0} ℤ)
      (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
      (j : ℕ), 0 < j →
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X)
        ((2*j : ℕ) : ℤ) (Characteristic.chern μ V j) = 0

def pontryaginType : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle ℝ X} (A : Lift S V), HasFlat A →
    ∀ (T : Characteristic.Complexification V) (μ : NaturalCohomologyRing.{0,0} ℤ)
      (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
      (j : ℕ), 0 < j →
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X)
        ((4*j : ℕ) : ℤ) (Characteristic.pontryaginValue μ T j) = 0

def lineType : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle ℂ X} (A : Lift S V), V.rank = 1 →
    ∀ (μ : NaturalCohomologyRing.{0,0} ℤ)
      (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom),
    HasFlat A ↔ absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F
      (TopCat.of X) 2 (Characteristic.chern μ V 1) = 0

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.ConnectionData
open Geo0702.BundleData (IsMetricCompatible)
open Geo0702.FrameData (BundleOrientation)
open Geo0702.ThomData.Spec (ofSmoothBundle bundlePair HasFiberValues eulerClass)
open Specs.Geo0702.Euler.Pfaffian

/-- Flatness is tested by the second structure equation in positive orthonormal frames. -/
def evenType : Prop :=
  ∀ {n m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (_ : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : P202.ConnectionData.Connection B) (_ : IsMetricCompatible C g.form),
    (∀ (U : Set M) (hU : IsOpen U) (e : LocalFrame B U hU),
      isPositiveOrthonormalValue g o e →
      curvatureMatrixValue (connectionMatrixValue C e) = 0) →
    ∀ (t : Relative ℤ (bundlePair (ofSmoothBundle B)) (2*m : ℕ)),
      HasFiberValues ℤ (ofSmoothBundle B)
        (fun p b => b.orientation = o.fiber p) t →
      ∀ F : CoefficientMaps.{0,u} (Int.castAddHom ℝ),
        absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M)
          (2*m : ℕ) (eulerClass ℤ (ofSmoothBundle B) t) = 0

def eulerType : Prop := evenType.{u,v} ∧ NormalizedForms.oddType.{u}
end JointTopology.Bundles.FlatObstructions
