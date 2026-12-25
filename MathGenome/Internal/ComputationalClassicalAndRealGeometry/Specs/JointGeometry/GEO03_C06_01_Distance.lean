import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! The distance-scaling clauses of GEO03-C06-01. -/

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

/-- A positive distance scale is equivalent to an orthogonal linear part
with that scale, using any chosen source origin. -/
def DistanceScalingIff : Prop :=
  ∀ {V W P Q : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ}, 0 < n → Module.finrank ℝ V = n → Module.finrank ℝ W = n →
    ∀ (f : P → Q) (s : ℝ), 0 < s → ∀ o : P,
      (∀ x y : P, dist (f x) (f y) = s * dist x y) ↔
      ∃ R : V ≃ₗᵢ[ℝ] W, ∀ x : P, f x = (s • R (x -ᵥ o)) +ᵥ f o

/-- In any orthonormal affine coordinates the formula has an orthogonal
linear factor and a translation vector. -/
def DistanceScalingIffInCoordinates : Prop :=
  ∀ {V W P Q : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ}, 0 < n → ∀ (e : OrthonormalBasis (Fin n) ℝ V)
      (e' : OrthonormalBasis (Fin n) ℝ W) (o : P) (o' : Q)
      (f : P → Q) (s : ℝ), 0 < s →
      ((∀ x y : P, dist (f x) (f y) = s * dist x y) ↔
        ∃ (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
          (b : EuclideanSpace ℝ (Fin n)),
          ∀ x : P, e'.repr (f x -ᵥ o') = s • R (e.repr (x -ᵥ o)) + b)

def BijectiveOfDistanceScaling : Prop :=
  ∀ {V W P Q : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ}, 0 < n → Module.finrank ℝ V = n → Module.finrank ℝ W = n →
    ∀ (f : P → Q) (s : ℝ), 0 < s →
      (∀ x y : P, dist (f x) (f y) = s * dist x y) → Function.Bijective f

def IsometryIffScaleEqOne : Prop :=
  ∀ {V W P Q : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ}, 0 < n → Module.finrank ℝ V = n → Module.finrank ℝ W = n →
    ∀ (f : P → Q) (s : ℝ), 0 < s →
      (∀ x y : P, dist (f x) (f y) = s * dist x y) → (Isometry f ↔ s = 1)

end JointGeometry.Specs.GEO03
