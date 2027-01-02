import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VerticalSymbol
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace IndexGeometry.GEO12.SignBlock
open Equivariant ExpandedFA.Fredholm Complex
open scoped ContDiff Real

abbrev H := lp (fun _ : ℤ => ℂ) 2
abbrev Op := H →L[ℂ] H
abbrev G := ℤˣ
def mode (n : ℤ) : H := lp.single 2 n 1
def generator := mode 0 + (2⁻¹ : ℂ) • (mode 1 + mode (-1))

/-- The positive-ray coefficient, also the reflection multiplier on the target. -/
def twist (θ : ℝ) : ℂ := -exp (-(θ : ℂ) * I)
def principal (θ ξ : ℝ) : ℂ := if 0 < ξ then twist θ else 1

def extension : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 1) ℝ V) (v η : V),
    Vertical.bott e v η (EuclideanSpace.single ∅ 1) =
      EuclideanSpace.single {0} ((e.repr v 0 : ℂ) + I * (e.repr η 0 : ℂ))) ∧
  ContDiff ℝ ∞ twist ∧ twist π = 1 ∧ twist (-π) = 1 ∧
  ∀ x : ℝ, let θ := 2 * Real.arctan x
    Real.tan (θ / 2) = x ∧ (x : ℂ) - I ≠ 0 ∧
    twist θ * (-(x : ℂ) - I)⁻¹ = -((x : ℂ) - I)⁻¹ ∧
    ∀ η : ℝ, η = 1 ∨ η = -1 →
      principal θ η = ((x : ℂ) + I * (η : ℂ)) / ((x : ℂ) - I)

/-- Exact toroidal quantization in Fourier coordinates. The smooth real-frequency
extension is homogeneous of degree zero outside the unit ball on each ray.
Q has full symbol twist θ * p ξ + 1 - p ξ. -/
def Quantizes (P Q : Op) : Prop :=
  ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ ξ ≤ 0, p ξ = 0) ∧ (∀ ξ ≥ 1, p ξ = 1) ∧
    (∀ θ ξ : ℝ, 1 ≤ |ξ| → twist θ * p ξ + 1 - p ξ = principal θ ξ) ∧
    ∀ (u : H) (n : ℤ), P u n = (p n : ℂ) * u n ∧
      Q u n = -P u (n+1) + u n - P u n

local instance periodPos : Fact (0 < 2 * π) := ⟨by positivity⟩

def computation : Prop :=
  (∀ (n : ℤ), (fourierBasis (T := 2 * π)).repr (fourierLp 2 n) = mode n) ∧
  ∃ (P Q A : Op) (R T : Action G H), Quantizes P Q ∧
    (∀ u : H, ∀ n : ℤ, R (-1) u n = u (-n) ∧ T (-1) u n = -u (-n-1)) ∧
    (∀ u, A u = (2⁻¹ : ℂ) • (Q u + T (-1) (Q (R (-1) u)))) ∧
    (∀ u : H, u 0 = 0 → A u = Q u) ∧
    Function.Surjective A ∧ A.ker = Submodule.span ℂ {generator} ∧
    generator ≠ 0 ∧ (∀ g, R g generator = generator) ∧
    ∃ (h : IsFredholm A) (e : Intertwines R T A),
      ∀ g z, index R T A h e g z = if z = 1 then 1 else 0

/-- Global disk map in angle coordinates, with the odd frame absorbed. -/
def disk (θ η : ℝ) := (1 + twist θ) / 2 + (η : ℂ) * ((twist θ - 1) / 2)

def relativeExtension : Prop :=
  extension ∧ ContDiff ℝ ∞ (fun p : ℝ × ℝ => disk p.1 p.2) ∧
  (∀ θ η, disk (θ + 2*π) η = disk θ η ∧
    twist θ * disk (-θ) (-η) = disk θ η ∧
    (η = 1 ∨ η = -1 → disk θ η = principal θ η ∧ disk θ η ≠ 0)) ∧
  (∀ η, disk π η = 1 ∧ disk (-π) η = 1) ∧
  ∀ x η : ℝ, disk (2 * Real.arctan x) η =
    ((x : ℂ) + I * (η : ℂ)) / ((x : ℂ) - I) ∧
    (disk (2 * Real.arctan x) η = 0 ↔ x = 0 ∧ η = 0)

open Filter MeasureTheory Topology

/-- In difference coordinates t = θ - φ the positive modes have z = s - it,
the negative ones z = s + it. Haar normalization puts the same 1/(2π)
outside both kernels. The holomorphic remainder extends through s=t=0.
The last limit tests the Abel boundary value on arbitrary absolutely
summable Fourier data, including products of two L² coefficient lists. -/
def rayComparison : Prop :=
  ∃ K D : ℂ → ℂ,
    (∀ z, exp z ≠ 1 → AnalyticAt ℂ K z) ∧
    (∀ z, z = 0 ∨ exp z ≠ 1 → AnalyticAt ℂ D z) ∧
    (∀ z : ℂ, 0 < z.re →
      HasSum (fun n : ℕ => exp (-z) ^ (n+1)) (K z) ∧
      K z = (∫ ξ : ℝ in Set.Ioi 0, exp (-z * ξ)) + D z) ∧
    ∀ a : ℕ → ℂ, Summable a →
      Tendsto (fun s : ℝ => ∑' n : ℕ, exp (-(s : ℂ)) ^ (n+1) * a n)
        (𝓝[>] 0) (𝓝 (∑' n, a n))

/-- Fourier matrix of a two-ray kernel. Positive ray coefficient is
a + b*twist, negative ray coefficient c, smooth constant-input term
d + e*twist. The same coefficients multiply the two local half-line
integrals and the smooth remainders in rayComparison. -/
def Rays (B : Op) (a b c d e : ℂ) : Prop :=
  (∀ n : ℤ, 0 < n → B (mode n) = a • mode n - b • mode (n-1)) ∧
  (∀ n : ℤ, n < 0 → B (mode n) = c • mode n) ∧
  B (mode 0) = d • mode 0 - e • mode (-1)


def wave (θ : ℝ) (n : ℤ) := fourier n (θ : AddCircle (2*π))
def synth (u : H) (θ : ℝ) := ∑' n, u n * wave θ n

/-- The regularized kernel, split according to the two input rays.
For σ = ±1 the local phase is i(θ-φ)σξ and the damping is exp(-sξ).
The remainder is analytic across the diagonal, and wherever the
difference is not a period. The input zero mode is kept separately. -/
def Chart (B : Op) (plus minus zero : ℝ → ℂ) : Prop :=
  (∀ θ, synth (B (mode 0)) θ = zero θ) ∧
  ∃ D : ℂ → ℂ, (∀ z, z = 0 ∨ exp z ≠ 1 → AnalyticAt ℂ D z) ∧
    ∀ (θ φ s : ℝ), 0 < s → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      let z := (s : ℂ) - I * (σ : ℂ) * ((θ : ℂ) - φ)
      HasSum (fun k : ℕ =>
        let n := σ * ((k : ℤ) + 1)
        exp (-(s : ℂ)) ^ (k+1) * synth (B (mode n)) θ * wave φ (-n))
        ((if σ = 1 then plus θ else minus θ) *
          ((∫ ξ : ℝ in Set.Ioi 0, exp (-z * ξ)) + D z))
def compactIndex : Prop :=
  relativeExtension ∧ rayComparison ∧
  (∀ θ n, twist θ * fourier n (θ : AddCircle (2*π)) =
    -fourier (n-1) (θ : AddCircle (2*π))) ∧
  (∀ (θ : AddCircle (2*π)) n, fourier n (-θ) = fourier (-n) θ) ∧
  (∃ ι : G ≃* (ℝ ≃ₗᵢ[ℝ] ℝ), ∀ x, ι (-1) x = -x) ∧
  (∀ n : ℤ, (fourierBasis (T := 2*π)).repr (fourierLp 2 n) = mode n) ∧
  ∃ (P Q A : Op) (R T : Action G H), Quantizes P Q ∧
    Rays P 1 0 0 0 0 ∧ Rays Q 0 1 1 1 0 ∧ Rays A 0 1 1 (1/2) (1/2) ∧
    Chart P (fun _ => 1) (fun _ => 0) (fun _ => 0) ∧
    Chart Q twist (fun _ => 1) (fun _ => 1) ∧
    Chart A twist (fun _ => 1) (fun θ => (1 + twist θ)/2) ∧
    (∀ u : H, ∀ n : ℤ, R (-1) u n = u (-n) ∧ T (-1) u n = -u (-n-1)) ∧
    (∀ u, A u = (2⁻¹ : ℂ) • (Q u + T (-1) (Q (R (-1) u)))) ∧
    Function.Surjective A ∧ A.ker = Submodule.span ℂ {generator} ∧
    generator ≠ 0 ∧ (∀ g, R g generator = generator) ∧
    ∃ (h : IsFredholm A) (e : Intertwines R T A),
      ∀ g z, index R T A h e g z = if z = 1 then 1 else 0
end IndexGeometry.GEO12.SignBlock
