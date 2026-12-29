import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import Mathlib.Analysis.InnerProductSpace.NormDet

noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ENNReal
namespace JointExpansions.AN16.Expected.PolarVolume

def polar : Prop := ∀ (k : ℕ) [NeZero k],
  MeasurePreserving (homeomorphUnitSphereProd (E k))
    ((euclideanVolume k).comap Subtype.val)
    ((surfaceMeasure k).prod (Measure.volumeIoiPow (k - 1)))

def sphere : Prop := ∀ (k : ℕ) [NeZero k],
  IsFiniteMeasure (surfaceMeasure k) ∧ (surfaceMeasure k).IsOpenPosMeasure ∧
  0 < surfaceMeasure k univ

def invariant : Prop := ∀ (k : ℕ) [NeZero k] (A : E k ≃ₗᵢ[ℝ] E k),
  MeasurePreserving (fun w : Direction k => (⟨A w.val, by
    simp⟩ : Direction k))
    (surfaceMeasure k) (surfaceMeasure k)

def zeroSphere : Prop :=
  surfaceMeasure 1 = Measure.count ∧ surfaceMeasure 1 univ = 2

/-- The density is the square root of the Gram determinant of the chart derivative. -/
def chart : Prop := ∀ (n : ℕ) (u : Set (E n)) (p : E n → E (n+1)),
  IsOpen u → DifferentiableOn ℝ p u → InjOn p u → (∀ x ∈ u, ‖p x‖ = 1) →
  ∀ s ⊆ u, MeasurableSet s →
    surfaceMeasure (n+1) (Subtype.val ⁻¹' (p '' s)) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ p x).toLinearMap.normDet ∂euclideanVolume n

def signedPolar : Prop := ∀ (k : ℕ) [NeZero k] (g : Direction k → ℝ → ℝ≥0∞),
  Measurable (Function.uncurry g) →
  (∫⁻ w, ∫⁻ r : ℝ, ENNReal.ofReal (|r| ^ (k-1)) * g w r ∂offsetVolume ∂surfaceMeasure k) =
    ∫⁻ x : ({0}ᶜ : Set (E k)),
      (g (homeomorphUnitSphereProd (E k) x).1 ‖x.val‖ +
       g ⟨-(homeomorphUnitSphereProd (E k) x).1.val, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp (homeomorphUnitSphereProd (E k) x).1.property⟩ (-‖x.val‖))
      ∂(euclideanVolume k).comap Subtype.val
end JointExpansions.AN16.Expected.PolarVolume
