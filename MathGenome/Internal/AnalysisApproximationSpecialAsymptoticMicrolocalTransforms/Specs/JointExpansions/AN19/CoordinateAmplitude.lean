import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_04
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open MeasureTheory TopologicalSpace Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Coordinate
open CompactSymbolTransform AmplitudeReduction
variable {n : ℕ}

abbrev Base (n : ℕ) := E n × E n
abbrev EndR (n : ℕ) := E n →L[ℝ] E n

def meanDF (F : E n → E n) (z : Base n) : EndR n :=
  ∫ r : ℝ in (0 : ℝ)..1, fderiv ℝ F (z.2 + r • (z.1 - z.2))

def dualInv (A : EndR n) : EndR n := (ContinuousLinearMap.adjoint A).inverse

def Patch (V : Opens (E n)) (F : E n → E n) : Prop :=
  Convex ℝ (V : Set (E n)) ∧ ContDiffOn ℝ ∞ F V ∧
  ∀ z ∈ (kernelDomain V : Set _), (meanDF F z).det ≠ 0

def jac (half : Bool) (F : E n → E n) (z : Base n) : ℝ :=
  if half then Real.sqrt |(fderiv ℝ F z.1).det * (fderiv ℝ F z.2).det|
  else |(fderiv ℝ F z.2).det|

/-- b includes the input density and frame factors before changing frequency. -/
def transport (F : E n → E n) (b : Base n → E n → ℂ) : Amplitude n :=
  fun (t,s,ζ) => b (t,s) (dualInv (meanDF F (t,s)) ζ) / (|(meanDF F (t,s)).det| : ℝ)

def regulator (F : E n → E n) (χ : E n → ℂ) (ε : ℝ) (ζ : E n) (z : Base n) :=
  χ (ε • dualInv (meanDF F z) ζ)

def original (F : E n → E n) (b : Base n → E n → ℂ) (χ : E n → ℂ)
    (ε : ℝ) (z : Base n) :=
  inverseFourier (fun ξ => b z ξ * χ (ε • ξ)) (F z.1 - F z.2)

def changed (F : E n → E n) (p : Amplitude n) (χ : E n → ℂ)
    (ε : ℝ) (z : Base n) :=
  inverseFourier (fun ζ => p (z.1,z.2,ζ) * regulator F χ ε ζ z) (z.1 - z.2)

def ControlledLimit (V : Opens (E n)) (F : E n → E n) (b : Base n → E n → ℂ) : Prop :=
  ∃ K : Kernel V, IsAmplitudeKernel (transport F b) K ∧
    ∀ χ, FrequencyCutoff χ → ∀ φ : KernelTest V,
      Tendsto (fun ε => kernelPairing (original F b χ ε) φ) (𝓝[>] 0) (𝓝 (K φ)) ∧
      ∃ B : E n → ℝ, Integrable B ∧ ∀ ε : ℝ, 0 < ε → ∀ ζ,
        ‖∫ z : Base n, Complex.exp (Complex.I * (dot (z.1 - z.2) ζ : ℂ)) *
          transport F b (z.1,z.2,ζ) * regulator F χ ε ζ z * φ z‖ ≤ B ζ

def scalar (half : Bool) (F : E n → E n) (a : Sym n) (z : Base n) (ξ : E n) :=
  a (F z.1,ξ) * (jac half F z : ℂ)

abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℂ

def framed {p q : ℕ} (half : Bool) (F : E n → E n) (a : Base n → Mat p q)
    (T : E n → Mat p p) (S : E n → Mat q q) (i : Fin p) (j : Fin q)
    (z : Base n) (ξ : E n) :=
  ((T z.1)⁻¹ * a (F z.1,ξ) * S z.2) i j * (jac half F z : ℂ)

def Preserved (V : Opens (E n)) (F : E n → E n) (m : ℝ)
    (b : Base n → E n → ℂ) (cl : Prop) : Prop :=
  IsAmplitude V m (transport F b) ∧
  (cl → ClassicalAmplitude V m (transport F b)) ∧ ControlledLimit V F b

namespace Expected

def patches : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {F : E n → E n}, IsOpen U → ContDiffOn ℝ ∞ F U →
    ∀ t ∈ U, (fderiv ℝ F t).det ≠ 0 →
    ∃ V : Opens (E n), t ∈ V ∧ (V : Set _) ⊆ U ∧ Patch V F

def geometry : Prop :=
  ∀ {n : ℕ} {V : Opens (E n)} {F : E n → E n}, Patch V F →
    ∀ z ∈ (kernelDomain V : Set _), F z.1 - F z.2 = meanDF F z (z.1 - z.2) ∧
    meanDF F (z.1,z.1) = fderiv ℝ F z.1

def substitution : Prop :=
  ∀ {n : ℕ} {V : Opens (E n)} {F : E n → E n}, Patch V F →
    ∀ b χ ε, ∀ z ∈ (kernelDomain V : Set _),
      original F b χ ε z = changed F (transport F b) χ ε z

def cutoffBounds : Prop :=
  ∀ {n : ℕ} {V : Opens (E n)} {F : E n → E n}, Patch V F →
    ∀ χ, FrequencyCutoff χ → ∀ K ⊆ (kernelDomain V : Set _), IsCompact K →
    ∀ d : ℕ, ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ ζ, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ d (regulator F χ ε ζ) z‖ ≤ C

def scalarLaw : Prop :=
  ∀ {n : ℕ} {V : Opens (E n)} {U : Set (E n)} {F : E n → E n} {m : ℝ} {a : Sym n},
    Patch V F → Set.MapsTo F V U → IsSymbol U m a → ∀ half,
    Preserved V F m (scalar half F a) (ClassicalSymbol U m a) ∧
    ∀ t ∈ V, ∀ ζ, transport F (scalar half F a) (t,t,ζ) =
      a (F t, dualInv (fderiv ℝ F t) ζ)

def frameLaw : Prop :=
  ∀ {n p q : ℕ} {V : Opens (E n)} {U : Set (E n)} {F : E n → E n} {m : ℝ}
    {a : Base n → Mat p q} {T : E n → Mat p p} {S : E n → Mat q q},
    Patch V F → Set.MapsTo F V U → EntrywiseSym (IsSymbol U m) a →
    (∀ i j, ContDiffOn ℝ ∞ (fun t => T t i j) V) →
    (∀ i j, ContDiffOn ℝ ∞ (fun t => S t i j) V) →
    (∀ t ∈ V, (T t).det ≠ 0 ∧ (S t).det ≠ 0) → ∀ half i j,
    Preserved V F m (framed half F a T S i j) (EntrywiseSym (ClassicalSymbol U m) a) ∧
    ∀ t ∈ V, ∀ ζ, transport F (framed half F a T S i j) (t,t,ζ) =
      ((T t)⁻¹ * a (F t,dualInv (fderiv ℝ F t) ζ) * S t) i j

end Expected
end JointExpansions.AN19.Coordinate
