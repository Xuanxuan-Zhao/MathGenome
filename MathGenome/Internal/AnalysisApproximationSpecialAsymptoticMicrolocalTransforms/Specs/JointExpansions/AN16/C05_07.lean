import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_02

noncomputable section
open MeasureTheory JointExpansions.AN19
open P102.Specs.U3.TemperedFourier (Induces)
open scoped ComplexConjugate
namespace JointExpansions.AN16.C05_07
open FiberPolar HomogeneousMultiplier
variable {n : ℕ}

def foot (v : Direction n) (x : E n) := (perp v).orthogonalProjectionOnto x

def adj (g : (v : Direction n) → perp v → ℂ) (x : E n) :=
  ∫ v, g v (foot v x) ∂surfaceMeasure n

def coeff (n : ℕ) : ℂ := 2 * (Real.pi : ℂ) * (area (n-1)).toReal
def symbol (ξ : E n) := coeff n * (↑‖ξ‖ : ℂ)⁻¹

def Expected.adjoint : Prop :=
  ∀ {n : ℕ}, 2 ≤ n →
    (∀ (v : Direction n) x, (foot v x).val = x - dot x v.val • v.val) ∧
    ∀ (f : SchwartzMap (E n) ℂ) (g : (v : Direction n) → perp v → ℂ),
    uniformSchwartzLine g →
    (∀ x, Integrable (fun v => g v (foot v x)) (surfaceMeasure n)) ∧
    (∀ v, Integrable (fun y => X f v y * conj (g v y)) (subspaceVolume (perp v))) ∧
    Integrable (fun v => ∫ y, X f v y * conj (g v y) ∂subspaceVolume (perp v))
      (surfaceMeasure n) ∧
    Integrable (fun x => f x * conj (adj g x)) (euclideanVolume n) ∧
    lineIntegral (fun v y => X f v y * conj (g v y)) =
      ∫ x, f x * conj (adj g x) ∂euclideanVolume n

def Expected.normal : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ f : SchwartzMap (E n) ℂ,
    coeff n ≠ 0 ∧ Integrable ((@symbol n) * fourier f) ∧
    (∀ W : Plane 1 n, adj (X f) = (area n).toReal • PlaneSlices.backproject W (Td f)) ∧
    (fun ξ => (‖ξ‖ : ℂ) / coeff n * ((@symbol n) * fourier f) ξ) =ᵐ[volume] fourier f ∧
    ∃ U F : Tempered n, Induces U (adj (X f)) ∧
      Induces (fourierDual U) ((@symbol n) * fourier f) ∧ Induces F f ∧
      OffsetFilter.Expected.absD 1 ((coeff n)⁻¹ • U) F

def Expected.planar : Prop :=
  area 1 = 2 ∧ coeff 2 = 4 * (Real.pi : ℂ) ∧
  @symbol 2 = mult (1 - ((2 : ℕ) : ℝ)) (fun _ : E 2 => 2 * (2 * (Real.pi : ℂ)) ^ (2 - 1 : ℕ))

def Expected.comparison : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → (∀ χ : E (k+1) → ℂ, Cut χ →
    PrincipalHomogeneous Set.univ (-1) (liftSym (χ * symbol)) (liftSym symbol)) ∧
    ∀ w : LineAdjoint.Weight (k+1), ∃ χ p, LineEquator.TimeCut χ ∧
      (∀ u : TestSpace (n := k+1) ⊤, Op (LineEquator.localSymbol w χ) u =
        LineAdjoint.normal w u) ∧
      PrincipalHomogeneous Set.univ (-1) (LineEquator.localSymbol w χ) p ∧
      ∀ x, (∀ θ, w.eval x θ = 1) → ∀ ξ, ξ ≠ 0 → p (x,ξ) = symbol ξ

def Expected.result : Prop := Expected.adjoint ∧ D04_01.Expected.slice ∧
  Expected.normal ∧ Expected.planar ∧ Expected.comparison
end JointExpansions.AN16.C05_07
