import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricTensorAlgebra
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Geo0701.MetricContractions.Specs

open LinearMap (BilinForm)
open MetricTensorAlgebra.Specs
open scoped BigOperators

universe u v

/-- The metric Gram matrix is invertible in any basis. -/
def gramMatrix_isUnitType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : BilinForm ℝ V), g.Nondegenerate →
    ∀ (b : Module.Basis ι ℝ V), IsUnit (BilinForm.toMatrix b g)

/-- The inverse metric contracts the two entries of any bilinear form. -/
def metricTrace_eq_sum_inverseType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (b : Module.Basis ι ℝ V) (S : BilinForm ℝ V),
      metricTrace g hg S = ∑ i, ∑ j, ((BilinForm.toMatrix b g)⁻¹) i j * S (b i) (b j)

/-- The component formula works for every placement of the contracted slots. -/
def contract_eq_sum_inverseType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (b : Module.Basis ι ℝ V) (p : SlotPlacement) (L : CovariantFour V) (y t : V),
      contract g hg p L y t = ∑ i, ∑ j, ((BilinForm.toMatrix b g)⁻¹) i j *
        L ((Sum.elim ![y, t] ![b i, b j]) ∘ p.symm)

/-- For Ricci, the contracted slots are the first and third. -/
def ricci_eq_sum_inverseType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (b : Module.Basis ι ℝ V) (L : CovariantFour V) (y t : V),
      ricci g hg L y t = ∑ i, ∑ j, ((BilinForm.toMatrix b g)⁻¹) i j *
        L ![b i, y, b j, t]

/-- A symmetric nondegenerate real metric has a signed orthonormal basis. -/
def exists_signedOrthonormalBasisType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V), g.Nondegenerate → g.IsSymm →
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
      (ε : Fin (Module.finrank ℝ V) → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, g (b i) (b j) = if i = j then ε i else 0

/-- The metric trace in any signed orthonormal basis is the signed diagonal sum. -/
def metricTrace_eq_sum_signedType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate) (b : Module.Basis ι ℝ V) (ε : ι → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) →
    (∀ i j, g (b i) (b j) = if i = j then ε i else 0) →
    ∀ (S : BilinForm ℝ V), metricTrace g hg S = ∑ i, ε i * S (b i) (b i)

/-- In particular Ricci is the signed sum over the first and third slots. -/
def ricci_eq_sum_signedType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate) (b : Module.Basis ι ℝ V) (ε : ι → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) →
    (∀ i j, g (b i) (b j) = if i = j then ε i else 0) →
    ∀ (L : CovariantFour V) (y t : V), ricci g hg L y t = ∑ i, ε i * L ![b i, y, b i, t]

end Geo0701.MetricContractions.Specs
