import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_04

noncomputable section
open TopologicalSpace
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.Adjoint
open AmplitudeReduction CompactSymbolTransform
variable {n : ℕ} {U : Opens (E n)}

def Density (U : Opens (E n)) (d : E n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ d (U : Set _) ∧ ∀ x ∈ U, 0 < d x

/-- The distribution d(x)⁻¹ conj(K(y,x)) d(y), tested after swapping variables. -/
def StarKernel (d : E n → ℝ) (K H : Kernel U) : Prop :=
  ∀ φ : KernelTest U, ∃ ψ : KernelTest U,
    (∀ z ∈ kernelDomain U, ψ z = (d z.1 : ℂ) / d z.2 * conj (φ z.swap)) ∧
    H φ = conj (K ψ)

def TransposeKernel (K T : Kernel U) : Prop :=
  ∀ φ : KernelTest U, ∃ ψ : KernelTest U, (∀ z, ψ z = φ z.swap) ∧ T φ = K ψ

/-- Conjugate the input and output of the operator. -/
def Conjugated (H T : Kernel U) : Prop :=
  ∀ φ : KernelTest U, ∃ ψ : KernelTest U, (∀ z, ψ z = conj (φ z)) ∧ T φ = conj (H ψ)

def rightStar (d : E n → ℝ) (a : Sym n) : Amplitude n :=
  fun w => (d w.2.1 : ℂ) / d w.1 * conj (a (w.2.1,w.2.2))

/-- The y derivatives in term act on the input variable of the right symbol.
For unit density this gives exactly ∂ξ^α D_x^α conj(a) / α!. -/
def Expansion (U : Opens (E n)) (m : ℝ) (p : Amplitude n) (b : Sym n) : Prop :=
  ∀ N : ℕ, 0 < N → IsSymbol U (m - N) (b - ∑ α ∈ indices n N, term α p)

def StarResult (m : ℝ) (d : E n → ℝ) (K : Kernel U) (a : Sym n)
    (H : Kernel U) (b : Sym n) : Prop :=
  StarKernel d K H ∧ ProperlySupported H ∧ HasLeftSymbol m H b ∧
    Expansion U m (rightStar d a) b ∧
    (fun z => conj (a z)) ∈ LeadingSymbol U m b

def TransposeResult (m : ℝ) (K : Kernel U) (a : Sym n) (T : Kernel U) (c : Sym n) : Prop :=
  TransposeKernel K T ∧ ProperlySupported T ∧ HasLeftSymbol m T c ∧
    ∀ p, PrincipalHomogeneous U m a p →
      PrincipalHomogeneous U m c (fun z => p (z.1,-z.2))

namespace Expected

def euclidean : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U} {a : Sym n},
    ProperlySupported K → HasLeftSymbol m K a →
    ∃ H b T c, StarResult m (fun _ => 1) K a H b ∧
      TransposeResult m K a T c ∧ Conjugated H T

def weighted : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U} {a : Sym n} {d : E n → ℝ},
    Density U d → ProperlySupported K → HasLeftSymbol m K a →
    ∃ H b, StarResult m d K a H b

def matrix : Prop :=
  ∀ {n p q : ℕ} {U : Opens (E n)} {m : ℝ} {K : MatrixKernel U p q}
    {a : E n × E n → Matrix (Fin p) (Fin q) ℂ} {d : E n → ℝ},
    Density U d → EntrywiseKernel ProperlySupported K → HasMatrixLeftSymbol m K a →
    ∃ (H : MatrixKernel U q p) (b : E n × E n → Matrix (Fin q) (Fin p) ℂ),
      ∀ i j, StarResult m d (K j i) (fun z => a z j i) (H i j) (fun z => b z i j)

end Expected
end JointExpansions.AN19.Adjoint
