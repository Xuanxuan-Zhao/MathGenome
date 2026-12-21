import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

open scoped Manifold ContDiff

namespace Specs.GeoEleven.CirclePeriod

abbrev UnitaryOne := Matrix.unitaryGroup (Fin 1) ℂ

def unitaryOneType : Prop :=
  ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitaryOne,
    letI := c
    LieGroup (𝓡 1) ∞ UnitaryOne ∧
    ∃ e : Diffeomorph (𝓡 1) (𝓡 1) UnitaryOne Circle ∞,
      (∀ A, (e A : ℂ) = (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ∧
      (∀ A B, e (A * B) = e A * e B)

abbrev periodMapType := ℝ →+ Additive Circle

noncomputable def periodMapValue : periodMapType where
  toFun s := Additive.ofMul (Circle.exp (2 * Real.pi * s))
  map_zero' := by simp
  map_add' s t := by simp [mul_add, Circle.exp_add]

def periodMapPropertiesType : Prop :=
  Function.Surjective periodMapValue ∧
    periodMapValue.ker = AddSubgroup.zmultiples (1 : ℝ) ∧
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => (periodMapValue s).toMul) ∧
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => (periodMapValue s).toMul)

def angleDerivativeType : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ))
    (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t

/-- The actual topological quotient carries a Lie group structure for which
the quotient projection is locally a diffeomorphism. The descended exponential
is a group isomorphism, a homeomorphism and a diffeomorphism. -/
def circleQuotientType : Prop :=
  ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle,
    letI := c
    IsManifold (𝓡 1) ∞ UnitAddCircle ∧
    LieAddGroup (𝓡 1) ∞ UnitAddCircle ∧
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun x : ℝ => (x : UnitAddCircle)) ∧
    ∃ e : Diffeomorph (𝓡 1) (𝓡 1) UnitAddCircle Circle ∞,
      (∀ x : ℝ, e (x : UnitAddCircle) = (periodMapValue x).toMul) ∧
      (∀ x y : UnitAddCircle, e (x + y) = e x * e y)

end Specs.GeoEleven.CirclePeriod
