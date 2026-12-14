import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyFoundation

namespace LocalUniformity.Eisenstein.ZContinuationGreenSpec

open MeasureTheory Topology Hyperbolic ZQuotientSpec ZEnergySpec
open KubSpec (Group)
open scoped ContDiff InnerProductSpace
noncomputable section

/-- Evaluate the normalized metric gradient in the quotient's orthonormal frame. -/
def quotientGradient {H : Subgroup Group} (d : VolumeFrame H)
    (u : OrbitSpace H → ℂ) (x : OrbitSpace H) : Gradient :=
  smoothGradient d u x.out

/-- Evaluate the positive hyperbolic Laplacian of the scalar lift. -/
def quotientLaplacian {H : Subgroup Group}
    (u : OrbitSpace H → ℂ) (x : OrbitSpace H) : ℂ :=
  laplacian (liftScalar u) x.out.val

def coordinateStatement : Prop :=
  ∀ {H : Subgroup Group}, QuotientCharts H →
    ∀ (d : VolumeFrame H) (u : OrbitSpace H → ℂ),
      ContDiffOn ℝ ∞ (liftScalar u) upper → ∀ p : Upper,
      quotientGradient d u (project H p) = smoothGradient d u p ∧
      quotientLaplacian u (project H p) = laplacian (liftScalar u) p.val

def compactStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer}, Geometry H m →
    ∀ (d : VolumeFrame H) (u v : OrbitSpace H → ℂ),
      ContDiffOn ℝ ∞ (liftScalar u) upper → SmoothTest v →
      (∫ x in tsupport v, quotientLaplacian u x * star (v x) ∂d.measure) =
        ∫ x in tsupport v, ⟪quotientGradient d v x, quotientGradient d u x⟫_ℂ ∂d.measure

def energyStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer}, Geometry H m →
    ∀ (d : VolumeFrame H) (u : OrbitSpace H → ℂ),
      ContDiffOn ℝ ∞ (liftScalar u) upper →
      ∀ (a : EnergySpace d) (b : ScalarL2 d),
        (∀ᵐ x ∂d.measure, scalarMap d a x = u x) →
        (∀ᵐ x ∂d.measure, gradientMap d a x = quotientGradient d u x) →
        (∀ᵐ x ∂d.measure, b x = quotientLaplacian u x) →
        ∀ v : EnergySpace d,
          energyPair a v - l2Pair (scalarMap d a) (scalarMap d v) =
            l2Pair b (scalarMap d v)

def weakEquationStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer}, Geometry H m →
    ∀ (d : VolumeFrame H) (u : OrbitSpace H → ℂ),
      ContDiffOn ℝ ∞ (liftScalar u) upper →
      ∀ (a : EnergySpace d) (s : ℂ) (B : ScalarL2 d),
        (∀ᵐ x ∂d.measure, scalarMap d a x = u x) →
        (∀ᵐ x ∂d.measure, gradientMap d a x = quotientGradient d u x) →
        (∀ᵐ x ∂d.measure, quotientLaplacian u x = s * (2 - s) * u x + B x) →
        ∀ v : EnergySpace d,
          energyPair a v - (1 + s * (2 - s)) * l2Pair (scalarMap d a) (scalarMap d v) =
            l2Pair B (scalarMap d v)

end
end LocalUniformity.Eisenstein.ZContinuationGreenSpec
