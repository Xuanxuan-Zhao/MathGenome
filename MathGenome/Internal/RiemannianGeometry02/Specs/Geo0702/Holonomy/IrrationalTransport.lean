import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.FreeProperQuotient
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.IrrationalTransport

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.ProductData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.ConnectionData
open _root_.Geo0702
open _root_.Geo0702.BundleData (IsMetricCompatible)
open Specs.Geo0702.Core.TransportData
open Specs.Geo0702.Holonomy.LoopSets
open scoped Matrix

noncomputable section

abbrev plane := SmoothManifolds.FreeProperQuotient.euclideanManifold 2

/-- The single global chart of the trivial bundle has identity transition. -/
def trivialCocycle : SmoothCocycle plane 4 Unit where
  baseSet := fun _ => univ
  isOpen_baseSet := fun _ => isOpen_univ
  covers p := ⟨(), mem_univ p⟩
  g := fun _ _ _ => ContinuousLinearEquiv.refl ℝ _
  self := fun _ _ _ => rfl
  comp := fun _ _ _ _ _ _ _ => by ext v i; rfl
  smooth := fun _ _ p _ => ⟨continuousAt_const, fun c _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, _, contDiffOn_const, Filter.Eventually.of_forall (fun _ => rfl)⟩⟩

def trivialCoordinates : ProductCoordinates 2 .euclidean 4 .euclidean .euclidean :=
  Classical.choice (SmoothManifolds.exists_productCoordinates (Or.inl rfl))

scoped instance trivialTopology :
    TopologicalSpace (Bundle.TotalSpace (Euclidean 4) (fun _ : Euclidean 2 => Euclidean 4)) :=
  (trivialCocycle.gluedBundle trivialCoordinates).topology

abbrev bundle : SmoothVectorBundle plane 4 Unit (fun _ : Euclidean 2 => Euclidean 4) :=
  (trivialCocycle.gluedBundle trivialCoordinates).bundle

def generatorValue (rate : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -rate; 0, 0, rate, 0]

abbrev GeneratorType := type_of% generatorValue

def rotationValue (rate t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos t, -Real.sin t, 0, 0;
     Real.sin t, Real.cos t, 0, 0;
     0, 0, Real.cos (rate * t), -Real.sin (rate * t);
     0, 0, Real.sin (rate * t), Real.cos (rate * t)]

abbrev RotationType := type_of% rotationValue

/-- The line integral on the actual clamped path. Values at the finitely many
junctions do not affect the interval integral. -/
def areaValue {a b : ℝ} (γ : PiecewiseSmoothPath plane a b) : ℝ :=
  let c := IccExtend γ.ordered γ.toFun
  ∫ t in a..b, c t 0 * deriv (fun s => c s 1) t

abbrev AreaType := type_of% (@areaValue)

def sideParameter (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The four affine sides through p, p+(1,0), p+(1,h), p+(0,h), p.
The sign of h selects the orientation. -/
def rectangleTrace (p : Euclidean 2) (h t : ℝ) : Euclidean 2 :=
  p + ![sideParameter t - sideParameter (t - 2),
        h * (sideParameter (t - 1) - sideParameter (t - 3))]

def IsStandardFrame (b : LocalFrame bundle univ isOpen_univ) : Prop :=
  ∀ p x, (b.basis p).equivFun x = x

def HasPrescribedForm (rate : ℝ) (C : Connection bundle)
    (b : LocalFrame bundle univ isOpen_univ) : Prop :=
  ∀ p v, connectionMatrix C b p v =
    (p.val 0 * scalarDerivative plane (fun q => q 1) p.val v) • generatorValue rate

def IsStandardMetric (g : SmoothFiberMetric bundle) : Prop :=
  ∀ p x y, g.form p x y = x ⬝ᵥ y

/-- Existence of the connection with matrix A x dy in the standard frame
and compatibility with the standard metric. -/
def ConnectionType : Prop :=
  ∀ rate : ℝ, ∃ (b : LocalFrame bundle univ isOpen_univ)
      (C : Connection bundle) (g : SmoothFiberMetric bundle),
    IsStandardFrame b ∧ HasPrescribedForm rate C b ∧ IsStandardMetric g ∧
      IsMetricCompatible C g.form

def RectangleType : Prop :=
  ∀ (p : Euclidean 2) (h : ℝ), ∃ γ : BasedLoop plane 0 4 p,
    (∀ t, γ.val t = rectangleTrace p h t.val) ∧
    γ.NullHomotopic ∧ areaValue γ.val = h

def ExponentialType : Prop :=
  ∀ rate t : ℝ, NormedSpace.exp (t • generatorValue rate) = rotationValue rate t

def TransportType : Prop :=
  ∀ (rate : ℝ) (b : LocalFrame bundle univ isOpen_univ) (C : Connection bundle),
    IsStandardFrame b → HasPrescribedForm rate C b →
    ∀ {a z : ℝ} {p : Euclidean 2} (γ : BasedLoop plane a z p) (x : Euclidean 4),
      basedTransportValue (B := bundle) C γ x = (rotationValue rate (-areaValue γ.val)).mulVec x

/-- Matrix of a linear map in the standard basis of the fixed fibre. -/
def matrixOf (L : Euclidean 4 ≃ₗ[ℝ] Euclidean 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => L (Pi.single j 1) i

def HolonomyType : Prop :=
  ∀ (rate : ℝ) (b : LocalFrame bundle univ isOpen_univ)
    (C : Connection bundle) (g : SmoothFiberMetric bundle)
    (hC : IsMetricCompatible C g.form),
    IsStandardFrame b → HasPrescribedForm rate C b → IsStandardMetric g →
    ∀ p : Euclidean 2,
      let asMatrix := fun L : fiberOrthogonalGroupValue (g.form p) => matrixOf L.val
      asMatrix '' fullHolonomyValue (B := bundle) C g hC p = range (rotationValue rate) ∧
      asMatrix '' restrictedHolonomyValue (B := bundle) C g hC p = range (rotationValue rate)

/-- The rotation matrices form the image of a continuous one-parameter subgroup. -/
def OneParameterType : Prop :=
  ∀ rate : ℝ, rotationValue rate 0 = 1 ∧
    (∀ s t, rotationValue rate (s + t) = rotationValue rate s * rotationValue rate t) ∧
    IsConnected (range (rotationValue rate))

def NonclosedType : Prop :=
  ∀ rate : ℝ, Irrational rate → ¬ IsClosed (range (rotationValue rate))

end

end Specs.Geo0702.Holonomy.IrrationalTransport
