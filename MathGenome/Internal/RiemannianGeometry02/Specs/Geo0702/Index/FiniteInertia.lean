import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.FormIndex
import Mathlib.LinearAlgebra.QuadraticForm.Signature

namespace Specs.Geo0702.Index.FiniteInertia

open FormIndex (index nullity)
open Module (finrank)
open QuadraticMap (weightedSumSquares)

universe u v w

variable {V : Type u} {W : Type v}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The form on a product obtained by making the two factors orthogonal. -/
def orthogonalSum (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) :=
  B.compl₁₂ (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) +
    C.compl₁₂ (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)

/-- A real symmetric form admits diagonal coordinates, including in dimension zero. -/
def DiagonalizationType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V), B.IsSymm →
    ∃ d : Fin (finrank ℝ V) → ℝ,
      QuadraticMap.Equivalent B.toQuadraticMap (weightedSumSquares ℝ d)

/-- In any diagonal coordinates the three signs count positive index, index, and nullity. -/
def DiagonalCountsType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type w} [Fintype ι] (B : LinearMap.BilinForm ℝ V) (d : ι → ℝ),
    B.IsSymm → QuadraticMap.Equivalent B.toQuadraticMap (weightedSumSquares ℝ d) →
    index (-B) = ({i | 0 < d i}.ncard : ℕ∞) ∧
    index B = ({i | d i < 0}.ncard : ℕ∞) ∧
    nullity B = ({i | d i = 0}.ncard : Cardinal.{u})

/-- A negative-definite subspace attains the finite index. -/
def AttainmentType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V), B.IsSymm →
    ∃ U : Submodule ℝ V,
      (∀ x ∈ U, x ≠ 0 → B x x < 0) ∧ index B = (finrank ℝ U : ℕ∞)

/-- Index and nullity are invariant under a linear congruence. -/
def CongruenceType : Prop :=
  ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W)
    (e : V ≃ₗ[ℝ] W), B.IsSymm → C.IsSymm → (∀ x y, C (e x) (e y) = B x y) →
    index B = index C ∧ Cardinal.lift.{v} (nullity B) = Cardinal.lift.{u} (nullity C)

/-- Indices and nullities add under the orthogonal direct sum. -/
def OrthogonalSumType : Prop :=
  ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W), B.IsSymm → C.IsSymm →
    index (orthogonalSum B C) = index B + index C ∧
    nullity (orthogonalSum B C) = Cardinal.lift.{v} (nullity B) + Cardinal.lift.{u} (nullity C)

/-- A zero-dimensional form contributes zero to each count. -/
def ZeroDimensionType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V), B.IsSymm → finrank ℝ V = 0 →
    index B = 0 ∧ nullity B = 0

end Specs.Geo0702.Index.FiniteInertia
