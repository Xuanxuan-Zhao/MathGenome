import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Density

open Set Filter MeasureTheory
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.MarkSpec

open DiskSpec CoefficientSpec FieldsSpec DynSpec RatdefsSpec DegreeDefsSpec

/-- The mean oscillation in a standard conformal coordinate about the specified
Lebesgue value. At infinity the value is supplied separately because the
reciprocal-coordinate representative has an arbitrary value at zero. -/
def coefficientLebesgueValue (c : SphereCoordinate) (μ : SphereCoefficient univ)
    (p : S) (a : ℂ) : Prop :=
  p ∈ (sphereCoordinate c).source ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < δ →
      (∫ w in disk (sphereCoordinate c p) r,
          ‖sphereCoefficientIn c μ w - a‖ ∂planeArea) / (Real.pi * r ^ 2) < ε

def coefficientLebesgueValue_type :=
  SphereCoordinate → SphereCoefficient univ → S → ℂ → Prop

def existsJuliaLebesgueMark_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ),
    NormalizedJuliaField hd f μ → μ ≠ 0 →
    ∃ p : S, p ∈ juliaSet f ∧ ‖μ p‖ = 1 ∧
      coefficientLebesgueValue .finite μ p (μ p) ∧
      ∀ n : ℕ, ratIterate f n p ∉ criticalSet univ f.val ∧
        ¬ IsPeriodic f (ratIterate f n p)

/-- For a fixed choice of coordinate and phase, the rescaled pullbacks have a
single Lebesgue limit. The filter can be the common free ultrafilter of a
history, or the ordinary sequence filter. -/
def lebesgueMark_blowup_type : Prop :=
  ∀ (l : Filter ℕ) (c : SphereCoordinate) (u : UnitPhase)
    (μ : SphereCoefficient univ) (p : S) (a : ℂ),
    CoefficientNormalized μ → coefficientLebesgueValue c μ p a → ‖a‖ = 1 →
    ∀ (x : ℕ → S) (t : ℕ → ℝ),
      (∀ᶠ i in l, x i ∈ (sphereCoordinate c).source) →
      Tendsto t l (𝓝 0) →
      LimitSpec.ScaleIsBigO l (fun i => sphericalDist (x i) p) t →
      CoefficientTendstoLocallyL1 l (fun _ => univ)
        (fun i => planeSphereBeltramiPull (A c u (x i) (t i)) μ) univ
        (fun _ => beltramiPullValue (u : ℂ) a)

end YeChenII.MarkSpec
