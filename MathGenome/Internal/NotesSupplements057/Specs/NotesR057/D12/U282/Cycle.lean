import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.IndentedHalfDisk
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.IndentedContourCalculus

open Set Metric MeasureTheory
open D12Complex D12Complex.IndentedHalfDisk.Definitions
open Specs.D12Complex.Ch08.IndentedContourCalculus

namespace Specs.NotesR057.D12.U282

/-- R057-D12-282. A single oriented contour works for all continuous integrands. -/
def indentedCycle_type : Prop :=
  ∀ (A : Finset ℂ) (r : ℝ), 0 < r → (∀ a ∈ A, ‖a‖ < r) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : realSingularities A → ℝ,
      (∀ x, 0 < ε x ∧ ε x < η) →
      ∃ Γ : IntegralCycle,
        Γ.trace = boundaryTrace A r ε ∧
        Γ.trace ⊆ closedBall 0 r ∧ Disjoint Γ.trace (A : Set ℂ) ∧
        (∀ a ∈ A, Γ.index a = if 0 < a.im then 1 else 0) ∧
        (∀ w ∉ closedBall (0 : ℂ) r, Γ.index w = 0) ∧
        (∀ f : ℂ → ℂ, ContinuousOn f Γ.trace →
          IntegrableOn (fun x : ℝ => f (x : ℂ)) (deletedDiameter (realSingularities A) r ε) ∧
          IntervalIntegrable (arcIntegrand f 0 r) volume 0 Real.pi ∧
          (∀ x : realSingularities A, IntervalIntegrable (arcIntegrand f (x.val : ℂ) (ε x)) volume 0 Real.pi) ∧
          Γ.integral f = boundaryIntegral A f r ε) ∧
        Geometry (realSingularities A) r ε ∧
        (∀ x : realSingularities A,
          closedBall (x.val : ℂ) (ε x) ∩ (A : Set ℂ) = {(x.val : ℂ)}) ∧
        ∃ (n : ℕ) (e : Fin n ≃ ↥(realSingularities A)) (start stop : Fin (n+1) → ℝ)
          (γ δ : PiecewiseC1Path),
          Diameter.Gaps (-r) r ε e start stop ∧ Diameter.Traversal ε e start stop γ ∧
          γ.path.source = (-r : ℂ) ∧ γ.path.target = (r : ℂ) ∧
          ClosingTraversal γ δ ∧
          EqOn δ (fun t => circleMap 0 r (Real.pi * (t-1))) (Icc 1 2) ∧
          δ.IsClosed ∧ Γ.chain = Finsupp.single δ 1

end Specs.NotesR057.D12.U282
