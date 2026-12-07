import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeDimensionAtPoint
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.Semicontinuity.Defs

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.SchemeDimensionAtPoint

universe u

namespace Specs.SchemeFoundations.ProperFiberDimension

/-- The dimension of a nonempty fibre of a finite type morphism is a natural number. -/
def finiteFiberDimensionType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] (s : S),
    Nonempty (f.fiber s) →
    ∃ d : ℕ, topologicalKrullDim (f.fiber s) = (d : WithBot ℕ∞)

/-- Exactly the empty fibres have dimension bottom. -/
def fiberDimensionEqBotIffType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S),
    topologicalKrullDim (f.fiber s) = ⊥ ↔ IsEmpty (f.fiber s)

/-- The strict superlevel set for the bottom threshold is the image of the source. -/
def botLtFiberDimensionLocusType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    {s : S | ⊥ < topologicalKrullDim (f.fiber s)} = Set.range f

/-- The strict superlevel set of whole-fibre dimension is the image of the corresponding
strict superlevel set of pointwise neighbourhood fibre dimension. -/
def fiberDimensionGtLocusType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] (d : ℕ),
    {s : S | (d : WithBot ℕ∞) < topologicalKrullDim (f.fiber s)} =
      f '' {x : X | (d : WithBot ℕ∞) < fiberDimensionAtValue f x}

/-- The dimension of scheme-theoretic fibres is upper semicontinuous for proper
morphisms over arbitrary bases. -/
def upperSemicontinuousFiberDimensionType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f],
    UpperSemicontinuous (fun s : S ↦ topologicalKrullDim (f.fiber s))

end Specs.SchemeFoundations.ProperFiberDimension
