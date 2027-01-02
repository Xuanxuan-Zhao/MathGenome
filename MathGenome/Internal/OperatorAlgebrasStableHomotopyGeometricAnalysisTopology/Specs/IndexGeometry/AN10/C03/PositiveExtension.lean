import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.C03.PositiveExtension.Spec
open States.Spec Filter Topology
open scoped ComplexOrder
universe u v

def Schwarz : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ), IsPositiveFunctional A f →
    (∀ a, f (star a) = star (f a)) ∧
    ∀ a b, ‖f (star a * b)‖ ^ 2 ≤ (f (star a * a)).re * (f (star b * b)).re

def NormOneValue : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (f : A →L[ℂ] ℂ), IsPositiveFunctional A f →
    (‖f‖ : ℂ) = f 1

def Limits : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ), IsPositiveFunctional A f →
    ∀ (ι : Type v) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (e : ι → A),
    Star.Spec.ApproximateUnit A ι e →
    Tendsto (fun i => f (e i * e i)) atTop (𝓝 (‖f‖ : ℂ)) ∧
    Tendsto (fun i => f (e i)) atTop (𝓝 (‖f‖ : ℂ))

def Extension : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ), IsPositiveFunctional A f →
    ∃ F : Unitization ℂ A →L[ℂ] ℂ, IsPositiveFunctional _ F ∧ ‖F‖ = ‖f‖ ∧
      ∀ x, F x = f x.snd + x.fst * (‖f‖ : ℂ)

def UniqueState : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ), IsState A f →
    ∃! F : Unitization ℂ A →L[ℂ] ℂ, IsState _ F ∧ ∀ a, F (Star.Spec.inclusion A a) = f a

def Subalgebra : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) [CompleteSpace B],
    letI : CStarAlgebra B := {}
    ∀ f : B →L[ℂ] ℂ, IsState B f →
      ∃ F : A →L[ℂ] ℂ, IsState A F ∧ ∀ b : B, F b = f b

def StateBridge : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (g : A →ₗ[ℂ] ℂ),
    (∃ s : ExpandedFA.CStar.Conventions.State A, s.val = g) ↔
    ∃ f : A →L[ℂ] ℂ, IsState A f ∧ f.toLinearMap = g

end IndexGeometry.AN10.C03.PositiveExtension.Spec
