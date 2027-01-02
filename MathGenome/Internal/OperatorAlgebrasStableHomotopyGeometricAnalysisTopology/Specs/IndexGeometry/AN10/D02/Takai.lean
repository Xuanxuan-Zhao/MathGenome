import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TakaiSpan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TakaiKernels

noncomputable section
namespace IndexGeometry.AN10.D02.Takai.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec Haar.Spec Specs.FourierAN06.LCA
universe u v z d
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
set_option maxHeartbeats 2000000

/-- The isometric star homomorphism S is onto the concrete spatial product.
The unitary implementing the action is W x on the coefficient space and
right translation by x on the scalar coordinate. Covariance of p gives
Ad (W x) π(a) = π(α x a). -/
def takai : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
  {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (α : System A G)
  (μ : Measure G) (hμ : LeftHaar μ)
  {B : Type z} [NonUnitalCStarAlgebra B]
  (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
  ∃ (β : System B (PontryaginDual G)) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
    (m : Measure (PontryaginDual G)) (hm : LeftHaar m),
    isCompatibleDualHaarValue μ m ∧
    (∀ χ (f : CompactlySupportedContinuousMap G A),
      ∃ g : CompactlySupportedContinuousMap G A,
        (∀ t, g t = (χ t : ℂ) • f t) ∧ β.val χ (j f) = j g) ∧
    ∀ {D : Type d} [NonUnitalCStarAlgebra D]
    (k : CompactlySupportedContinuousMap (PontryaginDual G) B →ₗ[ℂ] D), IsFull β m hm k →
    ∃ (γ : System D (PontryaginDual (PontryaginDual G)))
      (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (p : CovariantPair α H)
      (S : Star.Spec.Representation D (Lp H 2 μ)),
      (∀ χ (f : CompactlySupportedContinuousMap (PontryaginDual G) B),
        ∃ g : CompactlySupportedContinuousMap (PontryaginDual G) B,
          (∀ t, g t = (χ t : ℂ) • f t) ∧ γ.val χ (k f) = k g) ∧
      Function.Injective p.val.1 ∧ Isometry S ∧
      Set.range S = Kernels.spatial μ p.val.1 ∧
      ∀ x : G, ∃ U : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ,
        (∀ ξ, ⇑(U ξ) =ᵐ[μ] fun s => p.val.2.val x (ξ (s*x))) ∧
        ∀ b ξ, U (S b ξ) = S (γ.val (bidualEvalValue x) b) (U ξ)
end IndexGeometry.AN10.D02.Takai.Spec
