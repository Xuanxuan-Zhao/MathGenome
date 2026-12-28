import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.ResidueCoordinate
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.InfinityResidue
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.ResidueComputation

namespace Specs.FourVolumeAnalysis.AN04.C02_02
open scoped Topology ENNReal
open _root_.D12Complex _root_.D12Complex.Residue _root_.D12Complex.Laurent

def residue_eq_circleIntegral_type : Prop :=
  _root_.Specs.D12Complex.Ch08.Residue.residue_eq_circleIntegral_type

def residue_eq_laurentCoefficient_type : Prop :=
  _root_.Specs.D12Complex.Ch08.Residue.residue_eq_laurentCoefficient_type

def exists_laurent_with_residue_type : Prop :=
  _root_.Specs.D12Complex.Ch08.Residue.exists_laurent_with_residue_type

def differentialResidue_differential_type : Prop :=
  _root_.Specs.D12Complex.Ch08.Residue.differentialResidue_differential_type

def residue_coordinate_invariant_type : Prop :=
  _root_.Specs.D12Complex.Ch08.ResidueCoordinate.residue_coordinate_invariant_type

def pullbackCoefficient_eq_deriv_type : Prop :=
  _root_.Specs.D12Complex.Ch08.InfinityResidue.pullbackCoefficient_eq_deriv_type

def residueAtInfinity_eq_neg_laurentCoefficient_type : Prop :=
  _root_.Specs.D12Complex.Ch08.InfinityResidue.residueAtInfinity_eq_neg_laurentCoefficient_type

def exists_exterior_laurent_with_residue_type : Prop :=
  _root_.Specs.D12Complex.Ch08.InfinityResidue.exists_exterior_laurent_with_residue_type

def residue_biholomorphic_type : Prop :=
  ∀ (f φ ψ : ℂ → ℂ) (a b : ℂ) (R : ℝ≥0∞) (U V : Set ℂ),
    0 < R → HolomorphicOn (annulus a 0 R) f →
    BiholomorphicPair U V φ ψ → b ∈ U → φ b = a →
    residue (fun w => f (φ w) * deriv φ w) b = residue f a

def residueAtInfinity_reciprocal_type : Prop :=
  ∀ f : ℂ → ℂ, InfinityResidue.residueAtInfinity f =
    residue (fun w => -(w ^ (-2 : ℤ)) * f (1 / w)) 0

def residue_pole_formula_type : Prop :=
  ∀ (f h : ℂ → ℂ) (a : ℂ) (m : ℕ) (U : Set ℂ),
    1 ≤ m → a ∈ U → HolomorphicOn U h →
    (∀ᶠ z in 𝓝[≠] a, f z = (z - a) ^ (-(m : ℤ)) * h z) →
    residue f a = iteratedDeriv (m - 1) h a / ((m - 1).factorial : ℂ)

end Specs.FourVolumeAnalysis.AN04.C02_02
