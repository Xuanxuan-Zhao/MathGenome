import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DiagonalPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_09

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.Semigroups ExpandedFA.Semigroups.Stone
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open Filter Topology
namespace FourVolumeAnalysis.AN09.SemigroupGapSpec
open PVMSpec

def q (n : ℕ+) : ℂ :=
  ↑(2 * Real.pi * (n.val : ℝ) + Real.pi - 1 / (n.val : ℝ))

def e (n : ℕ+) : SeqHilbert := lp.single 2 n (1 : ℂ)

def gap : Prop :=
  ∃ (Q : Operator ℂ SeqHilbert SeqHilbert) (U : UnitaryGroup SeqHilbert),
    let A := C0SemigroupSpec.generatorValue U.positive
    let T := U.positive.operators 1
    SymmetricSpec.selfAdjoint Q ∧
    (∀ x : SeqHilbert, x ∈ Q.domain ↔ Summable (fun n => ‖q n‖ ^ 2 * ‖x n‖ ^ 2)) ∧
    (∀ (x : Q.domain) (n : ℕ+), Q x n = q n * x.val n) ∧
    (∃ h : SymmetricSpec.normal Q,
      pvmSupportValue (NormalSpectralSpec.measureValue Q h) = Set.range q) ∧
    operatorSpectrum Q = Set.range q ∧
    StoneSpec.formula Q U ∧ A = Complex.I • Q ∧
    operatorSpectrum A = Set.range (fun n => Complex.I * q n) ∧
    (∀ n, ‖e n‖ = 1) ∧
    Tendsto (fun n => ‖T (e n) + e n‖) atTop (𝓝 0) ∧
    (-1 : ℂ) ∈ spectrum ℂ T ∧ (-1 : ℂ) ∉ Complex.exp '' operatorSpectrum A

end FourVolumeAnalysis.AN09.SemigroupGapSpec
