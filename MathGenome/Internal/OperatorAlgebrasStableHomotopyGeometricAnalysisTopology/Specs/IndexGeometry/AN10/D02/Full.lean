import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RecoverPair

noncomputable section
namespace IndexGeometry.AN10.D02.Full.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : Type z} [NonUnitalCStarAlgebra B]
local notation "D" => CompactlySupportedContinuousMap G A

def Multiplier (R : Star.Spec.Representation B H) (L : H →L[ℂ] H) : Prop :=
  ∀ b, L * R b ∈ Set.range R ∧ R b * L ∈ Set.range R ∧
    star L * R b ∈ Set.range R ∧ R b * star L ∈ Set.range R

def Realizes (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ) (j : D →ₗ[ℂ] B)
    (p : CovariantPair α H) (R : Star.Spec.Representation B H) : Prop :=
  (∀ f x, R (j f) x = integrated μ hμ p f x) ∧
  (∀ a (f : D), ∃ k : D, (∀ s, k s = a * f s) ∧ p.val.1 a * R (j f) = R (j k)) ∧
  (∀ t (f : D), ∃ k : D, (∀ s, k s = α.val t (f (t⁻¹ * s))) ∧
    (p.val.2.val t : H →L[ℂ] H) * R (j f) = R (j k)) ∧
  (∀ a, Multiplier R (p.val.1 a)) ∧
  (∀ t, Multiplier R (p.val.2.val t)) ∧
  (Function.Injective R → Function.Injective p.val.1)

def universal : Prop :=
  construction.{u,v} ∧ reduction.{u,v,w} ∧
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {B : Type z} [NonUnitalCStarAlgebra B]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
    (∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∃ E : CovariantPair α H ≃ {R : Star.Spec.Representation B H //
        Star.Spec.Nondegenerate B H R}, ∀ p, Realizes μ hμ j p (E p).val) ∧
    (∃ (H : Type z) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (R : Star.Spec.Representation B H) (p : CovariantPair α H),
      Isometry R ∧ Star.Spec.Nondegenerate B H R ∧ Realizes μ hμ j p R ∧
      Function.Injective p.val.1)

end IndexGeometry.AN10.D02.Full.Spec
