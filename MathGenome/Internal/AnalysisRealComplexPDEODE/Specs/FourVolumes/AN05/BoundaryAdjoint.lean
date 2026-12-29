import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Maximal
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RealStokes
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05.BoundaryAdjoint

/-- Norm of the real differential for the Euclidean metric. -/
def gradientLength {n : ℕ} (r : Cn n → ℝ) (z : Cn n) : ℝ :=
  ‖(fderiv ℝ r z).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).toContinuousLinearMap‖

def Expected.existsOutwardAtlas : Prop :=
  ∀ {n : ℕ} {G : Set (Cn n)} {r : Cn n → ℝ}, 0 < n →
    SmoothBoundedDomain G → IsDefiningFunction ∞ G r → ∃ A, IsOutwardAtlas G A

def Expected.integrationByParts : Prop :=
  ∀ {n : ℕ} {G : Set (Cn n)} {r φ : Cn n → ℝ} {A : BoundaryAtlas n},
    SmoothBoundedDomain G → IsDefiningFunction ∞ G r → IsOutwardAtlas G A →
    UpToClosure 2 G φ → ∀ (j : Fin n) (a b : Cn n → ℂ),
    C1UpToClosure G a → C1UpToClosure G b →
    (∫ z in G, partialZBar j a z * conj (b z) * Real.exp (-φ z) ∂lebesgueVolume n) =
      -(∫ z in G, a z * conj (weightedD φ j b z) * Real.exp (-φ z) ∂lebesgueVolume n) +
      surfaceIntegral A (fun z => a z * conj (b z) *
        partialZBar j (fun x => (r x : ℂ)) z * Real.exp (-φ z) / gradientLength r z)

/-- Here q is the degree of the lower form. -/
def Expected.smoothAdjoint : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (r φ : Cn n → ℝ),
    q + 1 ≤ n → SmoothBoundedDomain (n := n) Ω → IsDefiningFunction ∞ Ω r →
    UpToClosure 2 Ω φ → ∀ v : Cn n → AntiFiber n (q+1),
    (∀ I, UpToClosure ∞ Ω (fun z => v z I)) →
    ∃ hv : MemLp v 2 (weightedMeasure Ω φ),
    ∃ hd : MemLp (formalAdjoint φ v) 2 (weightedMeasure Ω φ),
    (hv.toLp v ∈ (hilbertDelBarAdjoint Ω φ q).domain ↔ adjointBoundary Ω r v) ∧
    ∀ h : hv.toLp v ∈ (hilbertDelBarAdjoint Ω φ q).domain,
      hilbertDelBarAdjoint Ω φ q ⟨hv.toLp v, h⟩ = hd.toLp (formalAdjoint φ v)

end FourVolumes.AN05.BoundaryAdjoint
