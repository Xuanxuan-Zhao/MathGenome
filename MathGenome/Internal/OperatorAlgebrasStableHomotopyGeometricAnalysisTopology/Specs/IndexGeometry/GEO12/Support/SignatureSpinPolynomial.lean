import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureRadial

noncomputable section
namespace IndexGeometry.GEO12.SignatureSpinPolynomial
open Geometry Forms Characteristic SignatureRadial SupertraceDensity Getzler Polynomial
open scoped Matrix
variable {n : ℕ}

def indexSeries (m : ℕ) (x : Spin.Rotation n) : Polynomial ℂ :=
  let B := C ((2 : ℂ)⁻¹) • formalMatrix (x.map Complex.ofReal)
  let ch := ∑ j ∈ Finset.range (m+1),
    C ((Nat.factorial j : ℂ)⁻¹) • (formalMatrix (dual x))^j
  sqrtUnit m (reciprocal m (sinhRatio m B)).det * ∑ i, ch i i

def spinPolynomial : Prop :=
  ∀ (m : ℕ) (x : Spin.Rotation (2*m)), xᵀ = -x →
    (indexSeries m x).coeff m = lPoly m (x.map Complex.ofReal)

end IndexGeometry.GEO12.SignatureSpinPolynomial
