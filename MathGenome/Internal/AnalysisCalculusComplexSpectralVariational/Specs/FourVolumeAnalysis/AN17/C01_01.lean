import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex

open Filter VariationalNotes.Existence.Specs
open scoped Topology
universe u

namespace FourVolumeAnalysis.AN17.Specs

/-- AN17-C01-01. Only values on K matter, and a minimizing sequence
may have infinite terms before it enters a finite sublevel. -/
def weakDirectMethod : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsReflexive X → ∀ (J : X → WithTop ℝ) (K : Set X),
    WeakSequentiallyClosed K → ProperOn J K →
    (∃ b : ℝ, ∀ x ∈ K, (b : WithTop ℝ) ≤ J x) → CoerciveOn J K →
    WeakSequentialLowerSemicontinuousOn J K →
    ∃ m : ℝ, (⨅ x ∈ K, toEReal (J x)) = (m : EReal) ∧
      (∃ x ∈ K, J x = (m : WithTop ℝ)) ∧
      (∀ a : ℕ → X, (∀ n, a n ∈ K) →
        Tendsto (fun n => toEReal (J (a n))) atTop (𝓝 (⨅ x ∈ K, toEReal (J x))) →
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ x ∈ K,
          Tendsto (fun n => toWeakSpace ℝ X (a (k n))) atTop (𝓝 (toWeakSpace ℝ X x)) ∧
          J x = (m : WithTop ℝ)) ∧
      (Convex ℝ K →
        (∀ x ∈ K, ∀ y ∈ K, ∀ r s : ℝ, J x = (r : WithTop ℝ) →
          J y = (s : WithTop ℝ) → x ≠ y →
          ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
            J (a • x + b • y) < ((a * r + b * s : ℝ) : WithTop ℝ)) →
        ∃! x, x ∈ K ∧ J x = (m : WithTop ℝ))

end FourVolumeAnalysis.AN17.Specs
