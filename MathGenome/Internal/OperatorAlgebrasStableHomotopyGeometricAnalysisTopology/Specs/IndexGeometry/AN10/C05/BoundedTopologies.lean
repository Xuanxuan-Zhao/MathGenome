import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies

noncomputable section
namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec Filter ExpandedFA.OperatorTopology.Boundaries
universe u v

def fixedContinuity : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  @Continuous _ _ (wot H) (wot H) (adjoint H) ∧
  @Continuous _ _ (ultraweak H) (ultraweak H) (adjoint H) ∧
  ∀ A : Operator H, ∀ t ∈ [wot H, sot H, strongStar H, ultraweak H,
    ultrastrong H, ultrastrongStar H],
    @Continuous _ _ t t (fun T => A * T) ∧ @Continuous _ _ t t (fun T => T * A)

/-- Convergence along arbitrary filters, including the neighborhood filters
of the relative topologies and their products. -/
def boundedConvergence : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (l : Filter I) (f : I → Operator H) (T : Operator H) (C : ℝ),
    (∀ᶠ i in l, ‖f i‖ ≤ C) →
    let conv := fun (t : TopologicalSpace (Operator H)) (g : I → Operator H) S =>
      Tendsto g l (@nhds _ t S)
    (conv (wot H) f T ↔ conv (ultraweak H) f T) ∧
    (conv (sot H) f T ↔ conv (ultrastrong H) f T) ∧
    (conv (strongStar H) f T ↔ conv (ultrastrongStar H) f T) ∧
    ∀ (g : I → Operator H) (S : Operator H) (D : ℝ), (∀ᶠ i in l, ‖g i‖ ≤ D) →
      (conv (sot H) f T → conv (sot H) g S → conv (sot H) (fun i => f i * g i) (T * S)) ∧
      (conv (strongStar H) f T → conv (strongStar H) g S →
        conv (strongStar H) (fun i => f i * g i) (T * S))

def shiftExample : Prop :=
  let U := unilateralShift ℂ
  (∀ n : ℕ, ‖U ^ n‖ ≤ 1 ∧ ∀ x, ‖(U ^ n) x‖ = ‖x‖) ∧
  Tendsto (fun n : ℕ => U ^ n) atTop (@nhds _ (wot (Vectors ℂ)) 0) ∧
  (¬ Tendsto (fun n : ℕ => U ^ n) atTop (@nhds _ (sot (Vectors ℂ)) 0)) ∧
  Tendsto (fun n : ℕ => star (U ^ n)) atTop (@nhds _ (sot (Vectors ℂ)) 0)
end IndexGeometry.AN10.C05.Spec
