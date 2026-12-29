import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PeriodicFourier
import Mathlib.Algebra.GCDMonoid.Finset

noncomputable section
open MeasureTheory AN06.Fourier
namespace JointExpansions.AN16.Geodesic

abbrev period : ℝ := 2 * Real.pi
scoped instance periodPos : Fact (0 < period) := ⟨by unfold period; positivity⟩
abbrev Param := AddCircle period
abbrev X (n : ℕ) := Torus period n
abbrev H (n : ℕ) := AN19.Periodic.Space period n

variable {n : ℕ}

def Primitive (v : Frequency n) : Prop :=
  Finset.univ.gcd (fun i => (v i).natAbs) = 1

def orbit (v : Frequency n) : Param →+ X n where
  toFun t i := v i • t
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]

def Expected.geometry : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ v : Frequency n, Primitive v →
    (∀ t : ℝ, orbit v (t : Param) = 0 ↔ ∃ z : ℤ, t = z * period) ∧
    IsCompact ((orbit v).range : Set (X n)) ∧
    IsProbabilityMeasure (AddCircle.haarAddCircle.map (orbit v).rangeRestrict) ∧
    Measure.IsAddLeftInvariant (AddCircle.haarAddCircle.map (orbit v).rangeRestrict)

def Expected.average : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ v : Frequency n, Primitive v →
    ∃ P : H n →L[ℂ] H n, (∀ f, ‖P f‖ ≤ ‖f‖) ∧
      (∀ (f : H n) (g : X n → ℂ), g =ᵐ[haar period n] f →
        ∀ᵐ x ∂haar period n,
          IntervalIntegrable (fun t : ℝ => g (x + orbit v (t : Param))) volume 0 period ∧
          P f x = period⁻¹ • ∫ t in (0 : ℝ)..period, g (x + orbit v (t : Param))) ∧
      ∀ (f : H n) (k : Frequency n), coefficient period n (P f) k =
        if ∑ i, k i * v i = 0 then coefficient period n f k else 0

end JointExpansions.AN16.Geodesic
