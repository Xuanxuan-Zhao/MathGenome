import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FlowExist
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open Set D13Unified

namespace Specs.YeChenII.Flow

open FlowExist

abbrev flowDomain (X : Field) : Set (ℝ × ℂ) :=
  {q | q.2 ∈ X.domain ∧ q.1 ∈ (timeInterval X q.2).carrier}

abbrev stateDerivative (X : Field) (t : ℝ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (flow X t) x

def VariationalEquation : Prop :=
  ∀ (X : Field), C1 X →
    IsOpen (flowDomain X) ∧
    (∀ q ∈ flowDomain X, HasFDerivAt (flow X q.1) (stateDerivative X q.1 q.2) q.2) ∧
    ContinuousOn (fun q : ℝ × ℂ => stateDerivative X q.1 q.2) (flowDomain X) ∧
    ∀ x ∈ X.domain,
      stateDerivative X 0 x = ContinuousLinearMap.id ℝ ℂ ∧
      (∀ t ∈ (timeInterval X x).carrier,
        HasDerivAt (fun r => stateDerivative X r x)
          ((fderiv ℝ (velocity X) (flow X t x)).comp (stateDerivative X t x)) t) ∧
      ∀ A : ℝ → ℂ →L[ℝ] ℂ,
        ContinuousOn A (timeInterval X x).carrier →
        A 0 = ContinuousLinearMap.id ℝ ℂ →
        (∀ t ∈ (timeInterval X x).carrier, HasDerivAt A
          ((fderiv ℝ (velocity X) (flow X t x)).comp (A t)) t) →
        EqOn A (fun t => stateDerivative X t x) (timeInterval X x).carrier

def HolomorphicTimeMaps : Prop :=
  ∀ (X : Field), DifferentiableOn ℂ (velocity X) X.domain →
    ∀ t : ℝ, DifferentiableOn ℂ (flow X t) {x | (t, x) ∈ flowDomain X}

/-- On an open chart overlap, transporting the vector field commutes with
the flow for every time on an interval spent inside the overlap. -/
def ChartCompatibility : Prop :=
  ∀ (X Y : Field), C1 X → C1 Y →
    ∀ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U → U ⊆ X.domain →
      MapsTo g U Y.domain → DifferentiableOn ℂ g U →
      (∀ z ∈ U, deriv g z * velocity X z = velocity Y (g z)) →
      ∀ x ∈ X.domain, ∀ J : OpenTimeInterval, 0 ∈ J.carrier →
        J.carrier ⊆ (timeInterval X x).carrier →
        MapsTo (fun t => flow X t x) J.carrier U →
        J.carrier ⊆ (timeInterval Y (g x)).carrier ∧
          EqOn (fun t => g (flow X t x)) (fun t => flow Y t (g x)) J.carrier

/-- The real and imaginary coordinates on ℂ are the two time parameters. -/
abbrev flowBox (X : Field) (σ : ℝ → ℂ) (z : ℂ) : ℂ :=
  flow X z.re (σ z.im)

abbrev boxDomain (X : Field) (V : Set ℝ) (σ : ℝ → ℂ) : Set ℂ :=
  {z | z.im ∈ V ∧ (z.re, σ z.im) ∈ flowDomain X}

def TimeCoordinate : Prop :=
  ∀ (X : Field), DifferentiableOn ℂ (velocity X) X.domain →
    ∀ (V : Set ℝ) (σ : ℝ → ℂ), IsOpen V → MapsTo σ V X.domain →
      (∀ v ∈ V, HasDerivAt σ (Complex.I * velocity X (σ v)) v) →
      IsOpen (boxDomain X V σ) ∧
      ∀ z ∈ boxDomain X V σ,
        let F := flowBox X σ
        HasDerivAt (fun t : ℝ => flow X t (σ z.im)) (velocity X (F z)) z.re ∧
        HasDerivAt (fun v : ℝ => flow X z.re (σ v))
          (Complex.I * velocity X (F z)) z.im ∧
        HasDerivAt F (velocity X (F z)) z ∧
        (fderiv ℝ F z).det = ‖velocity X (F z)‖ ^ 2 ∧
        (velocity X (F z) ≠ 0 →
          ∀ w : ℂ, (fderiv ℝ F z) w / velocity X (F z) = w)

end Specs.YeChenII.Flow
