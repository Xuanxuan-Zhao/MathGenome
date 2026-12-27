import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TorusProduct

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.Distributions ExpandedFA.PartIV.Periodic
namespace JointAnalysis.AN07

structure PeriodBox (d : ℕ) where
  base : Domain d
  side : Domain d
  pos : ∀ i, 0 < side i

namespace PeriodBox
variable {d a b : ℕ}

def region (Q : PeriodBox d) : Opens (Space d) :=
  ⟨{x | ∀ i, Q.base i < x i ∧ x i < Q.base i + Q.side i}, by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (continuous_apply i |>.comp (coordinates d).continuous)⟩

def point (Q : PeriodBox d) (t : Domain d) : Space d :=
  (coordinates d).symm (fun i => Q.base i + Q.side i * t i)

def unitCoord (Q : PeriodBox d) (x : Space d) : Domain d :=
  fun i => (x i - Q.base i) / Q.side i

def prod (Q : PeriodBox a) (R : PeriodBox b) : PeriodBox (a+b) where
  base := Fin.append Q.base R.base
  side := Fin.append Q.side R.side
  pos := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using Q.pos j
    · intro j
      simpa using R.pos j

def continuation : Prop :=
  ∃ P : ∀ {d : ℕ} (Q : PeriodBox d), TestSpace ℂ Q.region →ₗ[ℂ] Smooth ℂ d,
    (∀ (d : ℕ) (Q : PeriodBox d) (f : TestSpace ℂ Q.region) (x : Space d),
      x ∈ Q.region → lift (P Q f) (Q.unitCoord x) = f x) ∧
    (∀ (d : ℕ) (Q : PeriodBox d) (m : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Q.region) (f : FixedSupport d ℂ K),
      smoothPartialSeminorm ℂ d m (P Q (stageInclusion ℂ h f)) ≤
        C * coordinateSupSeminorm ℂ K m f) ∧
    (∀ (a b : ℕ) (Q : PeriodBox a) (R : PeriodBox b),
      (Q.prod R).region = productOpen Q.region R.region ∧
      ∀ (f : TestSpace ℂ Q.region) (g : TestSpace ℂ R.region)
        (h : TestSpace ℂ (Q.prod R).region),
        (∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) →
        P (Q.prod R) h = TorusProductSpec.tensor (P Q f) (P R g))

end PeriodBox
end JointAnalysis.AN07
