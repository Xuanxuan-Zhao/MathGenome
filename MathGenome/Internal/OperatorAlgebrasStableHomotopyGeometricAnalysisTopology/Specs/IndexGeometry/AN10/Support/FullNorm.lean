import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Regular

noncomputable section
namespace IndexGeometry.AN10.FullNorm.Spec
open MeasureTheory Covariance.Spec
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)

local notation "D" => CompactlySupportedContinuousMap G A

/-- Hilbert dimension bounded by the cardinal of finite words, expressed
by a total family. The operator field is determined by the integral. -/
structure Model where
  H : Type (max u v)
  [n : NormedAddCommGroup H]
  [i : InnerProductSpace ℂ H]
  [c : CompleteSpace H]
  total : ∃ b : List (A ⊕ G) → H, Dense (Submodule.span ℂ (Set.range b) : Set H)
  pair : CovariantPair α H
  T : D →ₗ[ℂ] (H →L[ℂ] H)
  eval : ∀ f x, T f x = integrated μ hμ pair f x

attribute [instance] Model.n Model.i Model.c

def IsFull {B : Type z} [NonUnitalCStarAlgebra B] (j : D →ₗ[ℂ] B) : Prop :=
  Function.Injective j ∧ DenseRange j ∧
  (∀ f g k : D, ⇑k = Twist.Spec.convolution α μ f g → j k = j f * j g) ∧
  (∀ f k : D, ⇑k = Twist.Spec.involution α μ f → j k = star (j f)) ∧
  (∀ f, IsLUB (Set.range fun m : Model α μ hμ => ‖m.T f‖) ‖j f‖) ∧
  (∀ f, ‖j f‖ ≤ ∫ s, ‖f s‖ ∂μ)

def construction : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ),
    ∃ (B : Type (max (u+1) (v+1))) (_ : NonUnitalCStarAlgebra B)
      (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j

def reduction : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ) (p : CovariantPair α H) (x : H),
    ∃ (m : Model α μ hμ) (y : m.H), ‖y‖ = ‖x‖ ∧
      ∀ f, ‖m.T f y‖ = ‖integrated μ hμ p f x‖

def extension : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {B : Type z} [NonUnitalCStarAlgebra B]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
    ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (p : CovariantPair α H),
    ∃! R : Star.Spec.Representation B H, Star.Spec.Nondegenerate B H R ∧
      (∀ f x, R (j f) x = integrated μ hμ p f x) ∧
      (∀ a (f : CompactlySupportedContinuousMap G A), ∃ k : CompactlySupportedContinuousMap G A, (∀ s, k s = a * f s) ∧ ∀ x, p.val.1 a (R (j f) x) = R (j k) x) ∧
      (∀ t (f : CompactlySupportedContinuousMap G A), ∃ k : CompactlySupportedContinuousMap G A, (∀ s, k s = α.val t (f (t⁻¹ * s))) ∧
        ∀ x, p.val.2.val t (R (j f) x) = R (j k) x)

end IndexGeometry.AN10.FullNorm.Spec
