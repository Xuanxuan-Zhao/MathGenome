import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DiagonalPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_02

open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded OperatorDomainsSpec
namespace FourVolumeAnalysis.AN09.PVMSpec

/-- Strict order of partial linear maps compares their graphs. -/
def strictDomains : Prop :=
  ∃ E : ProjectionValuedMeasure ℕ+ SeqHilbert,
    (∀ (B : Set ℕ+) (x : SeqHilbert) (n : ℕ+), E B x n = B.indicator (⇑x) n) ∧
    let f := fun n : ℕ+ => ((n : ℕ) : ℂ)
    let g := fun n => 1 / f n
    let T := pvmIntegralValue E
    let S := T f + T (-f)
    let R := productValue (T g) (T f)
    let I : Operator ℂ SeqHilbert SeqHilbert := identityValue
    (∀ x : SeqHilbert, x ∈ (T f).domain ↔
      Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ 2 * ‖x n‖ ^ 2)) ∧
    (∀ (x : (T f).domain) n, T f x n = f n * x.val n) ∧
    (T (-f)).domain = (T f).domain ∧
    (T g).domain = ⊤ ∧
    (∃ x : SeqHilbert, (∀ n, x n = g n) ∧ x ∉ (T f).domain ∧
      x ∉ S.domain ∧ x ∉ R.domain) ∧
    S.domain = (T f).domain ∧ S < 0 ∧ S.IsClosable ∧ S.closure = 0 ∧
    productValue (T f) (T g) = I ∧
    R.domain = (T f).domain ∧ R < I ∧ R.IsClosable ∧ R.closure = I

end FourVolumeAnalysis.AN09.PVMSpec
