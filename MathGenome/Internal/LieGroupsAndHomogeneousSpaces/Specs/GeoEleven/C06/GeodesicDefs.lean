import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineDefs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

open scoped ContDiff Manifold
open Set

namespace Specs.GeoEleven.GeodesicDefs

open Specs.GeoEleven.AffineDefs

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- A local tangent frame given by globally smooth representatives of its members. -/
abbrev IsSmoothTangentFrameOnValue (b : Fin (Module.finrank ℝ E) → SmoothVectorFieldValue (M := M) I)
    (U : Set M) : Prop :=
  IsLocalFrameOn I E ∞ (fun i x ↦ b i x) U

/-- The covariant derivative in moving-frame coordinates is v' + Ω(w)v.
In direction w, the connection term is the sum of the derivatives of the frame
members weighted by the coefficients of the field. Each direction is expanded
at the point in the same frame. -/
def frameDerivativeValue (conn : AffineConnectionValue (M := M) I)
    {b : Fin (Module.finrank ℝ E) → SmoothVectorFieldValue (M := M) I} {U : Set M}
    (hb : IsSmoothTangentFrameOnValue b U) {x : M}
    (w v : TangentSpace I x) (dv : Fin (Module.finrank ℝ E) → ℝ) : TangentSpace I x :=
  ∑ i, (dv i • b i x + hb.coeff i x v •
    ∑ j, hb.coeff j x w • conn.cov (b j) (b i) x)

/-- Intrinsic velocity obtained by evaluating the manifold differential on the
unit time vector. -/
def HasCurveVelocityWithinAtValue (γ : ℝ → M) (s : Set ℝ) (t : ℝ)
    (v : TangentSpace I (γ t)) : Prop :=
  ∃ A : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (γ t),
    HasMFDerivWithinAt 𝓘(ℝ) I γ s t A ∧ A ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1) = v

/-- The graph of the along-curve derivative. The derivative of each scalar
coefficient is taken on the parameter set, including at a one-sided endpoint. -/
def HasCovariantDerivativeWithinAtValue (conn : AffineConnectionValue (M := M) I)
    (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)) (s : Set ℝ) (t : ℝ)
    (D : TangentSpace I (γ t)) : Prop :=
  ∃ w : TangentSpace I (γ t), HasCurveVelocityWithinAtValue γ s t w ∧
    ∃ (U : Set M) (b : Fin (Module.finrank ℝ E) → SmoothVectorFieldValue (M := M) I)
      (hb : IsSmoothTangentFrameOnValue b U),
      IsOpen U ∧ γ t ∈ U ∧
      ∃ dv : Fin (Module.finrank ℝ E) → ℝ,
        (∀ i, HasDerivWithinAt (fun r ↦ hb.coeff i (γ r) (V r)) (dv i) s t) ∧
        D = frameDerivativeValue conn hb w (V t) dv

abbrev HasCovariantDerivativeAtValue (conn : AffineConnectionValue (M := M) I)
    (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)) (t : ℝ)
    (D : TangentSpace I (γ t)) : Prop :=
  HasCovariantDerivativeWithinAtValue conn γ V univ t D

/-- Parallel fields have zero covariant derivative along the curve. -/
def ParallelAlongOnValue (conn : AffineConnectionValue (M := M) I)
    (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasCovariantDerivativeWithinAtValue conn γ V s t 0

/-- A geodesic and its velocity. The velocity field must be the actual
derivative of the position curve and must be parallel. -/
def IsGeodesicOnValue (conn : AffineConnectionValue (M := M) I)
    (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, HasCurveVelocityWithinAtValue γ s t (V t)) ∧
    ParallelAlongOnValue conn γ V s

/-- The initial point and velocity, compared in the tangent bundle. -/
def HasGeodesicInitialDataValue (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t))
    (p : M) (v : TangentSpace I p) : Prop :=
  (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨p, v⟩

/-- The graph of the exponential at p. The time interval is open and
order-connected and contains both the initial time and time one. -/
def GeodesicExponentialAtValue (conn : AffineConnectionValue (M := M) I)
    (p : M) (v : TangentSpace I p) (q : M) : Prop :=
  ∃ (s : Set ℝ) (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)),
    IsOpen s ∧ OrdConnected s ∧ 0 ∈ s ∧ 1 ∈ s ∧
    IsGeodesicOnValue conn γ V s ∧ HasGeodesicInitialDataValue γ V p v ∧ γ 1 = q

/-- Initial velocities for which the geodesic reaches time one. -/
def geodesicExpDomainValue (conn : AffineConnectionValue (M := M) I) (p : M) :
    Set (TangentSpace I p) :=
  {v | ∃ q, GeodesicExponentialAtValue conn p v q}

/-- The time-one endpoint on the natural domain of the exponential. -/
def geodesicExpValue (conn : AffineConnectionValue (M := M) I) (p : M)
    (v : geodesicExpDomainValue conn p) : M :=
  Classical.choose v.property

def geodesicExp_endpointType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (conn : AffineConnectionValue (M := M) I) (p : M) (v : geodesicExpDomainValue conn p),
    GeodesicExponentialAtValue conn p v (geodesicExpValue conn p v)

/-- Completeness of the geodesic equation for every initial point and tangent vector. -/
def GeodesicallyCompleteValue (conn : AffineConnectionValue (M := M) I) : Prop :=
  ∀ (p : M) (v : TangentSpace I p),
    ∃ (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)),
      IsGeodesicOnValue conn γ V univ ∧ HasGeodesicInitialDataValue γ V p v

/-- Local frames used in the construction exist about every point. -/
def exists_smoothTangentFrameType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E] (x : M),
    ∃ (U : Set M) (b : Fin (Module.finrank ℝ E) → SmoothVectorFieldValue (M := M) I),
      IsOpen U ∧ x ∈ U ∧ IsSmoothTangentFrameOnValue b U

set_option linter.checkUnivs false
def IsSmoothTangentFrameOnType := type_of% @IsSmoothTangentFrameOnValue
def frameDerivativeType := type_of% @frameDerivativeValue
def HasCurveVelocityWithinAtType := type_of% @HasCurveVelocityWithinAtValue
def HasCovariantDerivativeWithinAtType := type_of% @HasCovariantDerivativeWithinAtValue
def HasCovariantDerivativeAtType := type_of% @HasCovariantDerivativeAtValue
def ParallelAlongOnType := type_of% @ParallelAlongOnValue
def IsGeodesicOnType := type_of% @IsGeodesicOnValue
def HasGeodesicInitialDataType := type_of% @HasGeodesicInitialDataValue
def GeodesicExponentialAtType := type_of% @GeodesicExponentialAtValue
def geodesicExpDomainType := type_of% @geodesicExpDomainValue
def geodesicExpType := type_of% @geodesicExpValue
def GeodesicallyCompleteType := type_of% @GeodesicallyCompleteValue

end

end Specs.GeoEleven.GeodesicDefs
