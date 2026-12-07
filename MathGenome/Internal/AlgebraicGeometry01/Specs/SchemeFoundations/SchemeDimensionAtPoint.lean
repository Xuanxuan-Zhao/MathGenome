import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.KrullDimension

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.SchemeDimensionAtPoint

def dimensionAtType := (X : Scheme.{u}) → X → WithBot ℕ∞

noncomputable def dimensionAtValue : dimensionAtType.{u} :=
  fun X x => ⨅ U : {U : X.Opens // x ∈ U}, topologicalKrullDim ↥U.val

def fiberDimensionAtType := {X Y : Scheme.{u}} → (X ⟶ Y) → X → WithBot ℕ∞

noncomputable def fiberDimensionAtValue : fiberDimensionAtType.{u} :=
  fun f x => dimensionAtValue (f.fiber (f x)) (f.asFiber x)

def topologicalKrullDimEqBotIff : Prop :=
  ∀ X : Scheme.{u}, topologicalKrullDim X = ⊥ ↔ IsEmpty X

end Specs.SchemeFoundations.SchemeDimensionAtPoint
