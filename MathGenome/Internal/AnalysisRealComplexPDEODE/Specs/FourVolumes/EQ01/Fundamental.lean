import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.PointSupport
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset

/-! EQ01, Chapter 4. The polynomial variables stand for coordinate derivatives,
without Fourier factors. The tensor pairing below also allows real scalars. -/
noncomputable section
namespace FourVolumes.EQ01.Fundamental.Spec
open FourVolumes.EQ01.Spatial.Spec
open P102.U4 (relativeSupport)
open JointAnalysis.AN07 (splitCoords productOpen)

abbrev WholeDistType := ℕ → (𝕜 : Type) → [RCLike 𝕜] → Type
abbrev WholeDist : WholeDistType := fun n 𝕜 _ => Distribution 𝕜 (⊤ : Domain n)

abbrev OperatorType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] →
  MvPolynomial (Fin n) 𝕜 → WholeDist n 𝕜 → WholeDist n 𝕜
/-- Multiplicities give the sorted coordinate word used by P201.
Each derivative transposes with (-1)^|α|, without conjugation. -/
def Operator : OperatorType := fun P E =>
  ∑ α ∈ P.support, P.coeff α • P201.distributionDerivative (Finsupp.toMultiset α) E

abbrev deltaZeroType := (n : ℕ) → (𝕜 : Type) → [RCLike 𝕜] → WholeDist n 𝕜
def deltaZero : deltaZeroType := fun n 𝕜 _ =>
  P102.U4.pointMass 𝕜 (⊤ : Domain n) 0

abbrev IsFundamentalSolutionType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] →
  MvPolynomial (Fin n) 𝕜 → WholeDist n 𝕜 → Prop
def IsFundamentalSolution : IsFundamentalSolutionType := fun {n} {𝕜} _ P E =>
  Operator P E = deltaZero n 𝕜

abbrev ProperAdditionType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] →
  WholeDist n 𝕜 → WholeDist n 𝕜 → Prop
def ProperAddition : ProperAdditionType := fun {n} {_} _ E F =>
  ∀ K : Set (Space n), IsCompact K →
    IsCompact ((relativeSupport E ×ˢ relativeSupport F) ∩
      (fun p : Space n × Space n => p.1 + p.2) ⁻¹' K)

abbrev IsProperConvolutionType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] →
  WholeDist n 𝕜 → WholeDist n 𝕜 → WholeDist n 𝕜 → Prop
/-- The inner test is the y-slice. Push.Graph tests against every compact
smooth representative agreeing locally with φ(x+y) near the tensor support. -/
def IsProperConvolution : IsProperConvolutionType := fun {n} {𝕜} _ E F u =>
  let U : Domain n := ⊤
  let W := productOpen U U
  ProperAddition E F ∧
  ∃ T : Distribution 𝕜 W,
    (∀ Φ : Test 𝕜 W, ∃ ψ : Test 𝕜 U, T Φ = E ψ ∧
      ∀ x : Space n, ∃ φ : Test 𝕜 U,
        (∀ y, φ y = Φ ((splitCoords n n).symm (x,y))) ∧ ψ x = F φ) ∧
    JointAnalysis.AN11.Push.Graph
      (fun z => (splitCoords n n z).1 + (splitCoords n n z).2) T u

end FourVolumes.EQ01.Fundamental.Spec
