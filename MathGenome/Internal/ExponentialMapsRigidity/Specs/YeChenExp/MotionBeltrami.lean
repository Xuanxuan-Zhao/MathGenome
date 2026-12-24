import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionQC
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

noncomputable section

open MeasureTheory Metric Set

namespace Specs.YeChenExp.MotionBeltrami

open Base Exp Julia MotionExtension WeakData
open Specs.YeChenExp.Field (InvariantCoefficient InvariantLineFieldOn)

/-- The Beltrami coefficient represented by the weak Cartesian derivatives.
Total division sets the value to zero wherever the denominator vanishes. -/
def beltramiCoefficient (dx dy : ℂ → ℂ) (z : ℂ) : ℂ :=
  wirtingerBar (dx z) (dy z) / wirtinger (dx z) (dy z)

abbrev beltramiCoefficient_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

def conformal_exponential_conjugacy_type : Prop :=
  ∀ (c d : Parameter) (H : ℂ ≃ₜ ℂ),
    D12Complex.HolomorphicOn univ H →
    (∀ z, H (f c z) = f d (H z)) →
    c = d ∧ ∀ z, H z = z

/-- A quasiconformal slice conjugating distinct parameters gives a nonzero
invariant Beltrami coefficient and its associated Julia line field. -/
def motion_beltrami_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (c d : Parameter) (h H : ℂ → ℂ → ℂ),
    (c : ℂ) ∈ ball a r → (d : ℂ) ∈ ball a r → c ≠ d →
    IsMotionExtension (ball a r) c h H → J c = univ →
    ∃ (k : ℝ) (dx dy : ℂ → ℂ),
      k < 1 ∧ HasWeakGradientOn univ (H d) dx dy ∧
      let β := beltramiCoefficient dx dy
      IsMeasurableBeltrami β ∧ BeltramiBound β k ∧
      (∀ᵐ z ∂planeArea, wirtingerBar (dx z) (dy z) = β z * wirtinger (dx z) (dy z)) ∧
      ¬ β =ᵐ[planeArea] 0 ∧ InvariantCoefficient (f c) β ∧
      InvariantLineFieldOn (f c) (J c) (fun z => β z / (‖β z‖ : ℂ))

end Specs.YeChenExp.MotionBeltrami
