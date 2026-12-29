import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOrthogonalSlices
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace A056.Geometry
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def steiner (u : V) (P : Set V) : Set V :=
  {z | ∃ c : ℝ, z + c • u ∈ P ∧ (ℝ ∙ u)ᗮ.reflection z + c • u ∈ P}

namespace GSteinerSymmetrySpec

def steinerType := ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X], X → Set X → Set X

def steinerValue (u : V) (P : Set V) : Set V :=
  {z | ∃ c : ℝ, z + c • u ∈ P ∧ (ℝ ∙ u)ᗮ.reflection z + c • u ∈ P}

def fibers : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    ∀ w : (ℝ ∙ u)ᗮ,
    let I := fun Q : Set V => {t : ℝ | (w : V) + t • u ∈ Q}
    (I P = ∅ ∧ I (steiner u P) = ∅) ∨
    ∃ l h : ℝ, l ≤ h ∧ I P = Set.Icc l h ∧
      I (steiner u P) = Set.Icc ((l-h)/2) ((h-l)/2)

def body : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    IsCompact (steiner u P) ∧ Convex ℝ (steiner u P) ∧ (0 : V) ∈ interior (steiner u P) ∧
    (∀ r : ℝ, closedBall 0 r ⊆ P → closedBall 0 r ⊆ steiner u P) ∧
    (ℝ ∙ u)ᗮ.reflection '' steiner u P = steiner u P

def equivariant : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    ∀ v : V, ⟪v,u⟫ = 0 →
    steiner u ((ℝ ∙ v)ᗮ.reflection '' P) = (ℝ ∙ v)ᗮ.reflection '' steiner u P

def moments : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    volume (steiner u P) = volume P ∧
    ∀ v : (ℝ ∙ u)ᗮ, (∫ z in steiner u P, ⟪(v : V),z⟫) = ∫ z in P, ⟪(v : V),z⟫

def harmonic : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ x y : (ℝ ∙ u)ᗮ,
    (x : V) + a • u ∈ diamondPolar P → (y : V) + (-b) • u ∈ diamondPolar P →
    (b/(a+b)) • (x : V) + (a/(a+b)) • (y : V) + (2*a*b/(a+b)) • u ∈
      diamondPolar (steiner u P)

end GSteinerSymmetrySpec
end A056.Geometry
