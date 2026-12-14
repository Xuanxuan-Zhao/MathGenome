import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Data.List.OfFn

open scoped BigOperators Manifold ContDiff

namespace LocalUniformity

noncomputable section

universe u v

/-- An arbitrary finite-dimensional real nilpotent Lie group. Dimension zero is allowed. -/
structure NilpotentLieGroup where
  Model : Type u
  [modelNorm : NormedAddCommGroup Model]
  [modelScalar : NormedSpace ℝ Model]
  [finiteDimensional : FiniteDimensional ℝ Model]
  G : Type v
  [group : Group G]
  [topology : TopologicalSpace G]
  [hausdorff : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [charts : ChartedSpace Model G]
  [manifold : IsManifold (𝓘(ℝ, Model)) ∞ G]
  [lieGroup : LieGroup (𝓘(ℝ, Model)) ∞ G]
  [simplyConnected : SimplyConnectedSpace G]
  [nilpotent : Group.IsNilpotent G]

attribute [instance] NilpotentLieGroup.modelNorm NilpotentLieGroup.modelScalar
  NilpotentLieGroup.finiteDimensional NilpotentLieGroup.group NilpotentLieGroup.topology
  NilpotentLieGroup.hausdorff NilpotentLieGroup.secondCountable NilpotentLieGroup.charts
  NilpotentLieGroup.manifold NilpotentLieGroup.lieGroup NilpotentLieGroup.simplyConnected
  NilpotentLieGroup.nilpotent

namespace NilpotentLieGroup

variable (N : NilpotentLieGroup.{u, v})

instance : IsTopologicalGroup N.G := topologicalGroup_of_lieGroup (𝓘(ℝ, N.Model)) ∞

instance : LieGroup (𝓘(ℝ, N.Model)) (minSmoothness ℝ 3) N.G :=
  LieGroup.of_le (n := ∞) (by simp)

abbrev Algebra := GroupLieAlgebra (𝓘(ℝ, N.Model)) N.G

/-- In Mathlib the whole Lie algebra is term zero. The paper calls it term one. -/
def lowerCentral (i : ℕ) : LieIdeal ℝ N.Algebra :=
  LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra (i - 1)

/-- Each radial curve has tangent equal to the left translate of its initial vector. -/
def IsExponential (e : N.Algebra → N.G) : Prop :=
  e 0 = 1 ∧ ∀ X : N.Algebra,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, N.Model) 1 (fun t : ℝ => e (t • X)) ∧
    ∀ t : ℝ,
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, N.Model) (fun s : ℝ => e (s • X)) t) ((NormedSpace.fromTangentSpace t).symm 1) =
        mulInvariantVectorField X (e (t • X))

/-- The map selected by the defining ODE. Existence and uniqueness are obligations of
the exponential-map development. -/
def exp : N.Algebra → N.G :=
  Classical.epsilon N.IsExponential

/-- The inverse laws use global exponential bijectivity from the BCH development. -/
def log : N.G → N.Algebra := Function.invFun N.exp

def realPower (g : N.G) (t : ℝ) : N.G := N.exp (t • N.log g)

end NilpotentLieGroup

/-- Discreteness and compactness of the space of cosets gΓ. -/
def IsLattice {G : Type v} [Group G] [TopologicalSpace G] (Γ : Subgroup G) : Prop :=
  DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ)

/-- The subgroup is connected and its intersection with the ambient lattice is cocompact. -/
def IsRationalSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    (Γ H : Subgroup G) : Prop :=
  IsConnected (H : Set G) ∧ IsLattice (Γ.subgroupOf H)

/-- A filtration of degree at most `k` on a connected simply connected nilpotent Lie group. -/
structure FilteredLieGroup (N : NilpotentLieGroup.{u, v}) (k : ℕ) where
  layer : ℕ → Subgroup N.G
  layer_zero : layer 0 = ⊤
  layer_one : layer 1 = ⊤
  decreasing : Antitone layer
  trivial : ∀ i, k < i → layer i = ⊥
  commutator_le : ∀ i j, ⁅layer i, layer j⁆ ≤ layer (i + j)
  closed : ∀ i, IsClosed (layer i : Set N.G)
  connected : ∀ i, IsConnected (layer i : Set N.G)

namespace FilteredLieGroup

variable {N : NilpotentLieGroup.{u, v}} {k : ℕ} (F : FilteredLieGroup N k)

/-- Exponential coordinates of the filtration terms. The subgroup correspondence identifies
this set with the underlying set of the Lie subalgebra of the layer. -/
def lieLayer (i : ℕ) : Set N.Algebra :=
  N.exp ⁻¹' (F.layer i : Set N.G)

structure AdaptedPolynomial where
  coefficient : Fin (k + 1) → N.Algebra
  mem_layer : ∀ i : Fin (k + 1), coefficient i ∈ F.lieLayer i

def AdaptedPolynomial.eval {F : FilteredLieGroup N k} (p : F.AdaptedPolynomial) (t : ℝ) : N.G :=
  N.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • p.coefficient i)

def IsAdapted (g : ℝ → N.G) : Prop :=
  ∃ p : F.AdaptedPolynomial, p.eval = g

/-- An adapted map taking values in the subgroup Λ at every point of rℤ. -/
def OnGrid (r : ℝ) (Λ : Subgroup N.G) (g : ℝ → N.G) : Prop :=
  F.IsAdapted g ∧ ∀ n : ℤ, g (r * (n : ℝ)) ∈ Λ

end FilteredLieGroup

/-- A lattice with a rational filtration of degree at most k. -/
structure FilteredNilmanifold (N : NilpotentLieGroup.{u, v}) (k : ℕ) where
  lattice : Subgroup N.G
  isLattice : IsLattice lattice
  layer : ℕ → Subgroup N.G
  layer_zero : layer 0 = ⊤
  layer_one : layer 1 = ⊤
  decreasing : Antitone layer
  trivial : ∀ i, k < i → layer i = ⊥
  commutator_le : ∀ i j, ⁅layer i, layer j⁆ ≤ layer (i + j)
  closed : ∀ i, IsClosed (layer i : Set N.G)
  connected : ∀ i, IsConnected (layer i : Set N.G)
  rational : ∀ i, IsLattice (lattice.subgroupOf (layer i))

namespace FilteredNilmanifold

variable {N : NilpotentLieGroup.{u, v}} {k : ℕ} (M : FilteredNilmanifold N k)

abbrev Quotient := N.G ⧸ M.lattice

/-- The filtration underlying a rational nilmanifold. -/
def toFilteredLieGroup : FilteredLieGroup N k where
  layer := M.layer
  layer_zero := M.layer_zero
  layer_one := M.layer_one
  decreasing := M.decreasing
  trivial := M.trivial
  commutator_le := M.commutator_le
  closed := M.closed
  connected := M.connected

abbrev lieLayer := M.toFilteredLieGroup.lieLayer

abbrev AdaptedPolynomial := M.toFilteredLieGroup.AdaptedPolynomial

abbrev AdaptedPolynomial.eval (p : M.AdaptedPolynomial) (t : ℝ) : N.G :=
  FilteredLieGroup.AdaptedPolynomial.eval p t

abbrev IsAdapted := M.toFilteredLieGroup.IsAdapted

/-- Dilation by precomposition with multiplication by a. -/
def dilate (a : ℝ) (g : ℝ → N.G) : ℝ → N.G := fun t => g (a * t)

abbrev OnGrid := M.toFilteredLieGroup.OnGrid

end FilteredNilmanifold

/-- Ordered product from index zero to index d-1. -/
def orderedExponential {N : NilpotentLieGroup.{u, v}} {d : ℕ}
    (Y : Fin d → N.Algebra) (t : Fin d → ℝ) : N.G :=
  (List.ofFn (fun j => N.exp (t j • Y j))).prod

def basisTail {N : NilpotentLieGroup.{u, v}} {d : ℕ}
    (Y : Fin d → N.Algebra) (j : ℕ) : Submodule ℝ N.Algebra :=
  Submodule.span ℝ (Y '' {l | j ≤ (l : ℕ)})

structure AdaptedIntegralBasis {N : NilpotentLieGroup.{u, v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (d : ℕ) where
  basis : Module.Basis (Fin d) ℝ N.Algebra
  ideal_tail : ∀ (j : ℕ) (X Z : N.Algebra),
    Z ∈ basisTail (fun l => basis l) j → ⁅X, Z⁆ ∈ basisTail (fun l => basis l) j
  adapted_tail : ∀ i, ∃ j ≤ d,
    M.lieLayer i = (basisTail (fun l => basis l) j : Set N.Algebra)
  bijective : Function.Bijective (orderedExponential fun l => basis l)
  integral : Set.range (fun z : Fin d → ℤ =>
    orderedExponential (fun l => basis l) (fun l => (z l : ℝ))) = (M.lattice : Set N.G)

namespace AdaptedIntegralBasis

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
  (B : AdaptedIntegralBasis M d)

def orderedChart : N.G ≃ (Fin d → ℝ) :=
  (Equiv.ofBijective _ B.bijective).symm

def stepCost (x y : N.G) : ℝ :=
  min ‖B.orderedChart (x * y⁻¹)‖ ‖B.orderedChart (y * x⁻¹)‖

/-- The list gives the intermediate vertices. The empty list is the single-step chain. -/
def chainCost (x : N.G) (vertices : List N.G) (y : N.G) : ℝ :=
  match vertices with
  | [] => B.stepCost x y
  | z :: rest => B.stepCost x z + chainCost z rest y

def chainDistance (x y : N.G) : ℝ :=
  ⨅ vertices : List N.G, B.chainCost x vertices y

def quotientDistance (a b : M.Quotient) : ℝ :=
  sInf {r : ℝ | ∃ x y : N.G,
    (QuotientGroup.mk x : M.Quotient) = a ∧
    (QuotientGroup.mk y : M.Quotient) = b ∧ r = B.chainDistance x y}

def LipschitzObservable (F : M.Quotient → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y

/-- Supremum norm plus the least Lipschitz constant. -/
def lipschitzNorm (F : M.Quotient → ℂ) : ℝ :=
  (⨆ x, ‖F x‖) +
    sInf {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y}

end AdaptedIntegralBasis

def rationalHeight (a : ℚ) : ℕ := max a.num.natAbs a.den

def RationalEntryHeightAtMost (x M : ℝ) : Prop :=
  ∃ a : ℚ, (a : ℝ) = x ∧ (rationalHeight a : ℝ) ≤ M

namespace AdaptedIntegralBasis

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
  (B : AdaptedIntegralBasis M d)

def structureConstantsHeightAtMost (Q : ℝ) : Prop :=
  ∀ i j l : Fin d, RationalEntryHeightAtMost (B.basis.repr ⁅B.basis i, B.basis j⁆ l) Q

/-- A connected rational subgroup with a Lie-algebra basis of the indicated ambient height. -/
def subgroupHeightAtMost (H : Subgroup N.G) (Q : ℝ) : Prop :=
  IsRationalSubgroup M.lattice H ∧
    ∃ (V : Submodule ℝ N.Algebra) (e : ℕ) (Y : Module.Basis (Fin e) ℝ V),
      (V : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G) ∧
      ∀ (j : Fin e) (l : Fin d),
        RationalEntryHeightAtMost (B.basis.repr (Y j : N.Algebra) l) Q

/-- All logarithmic coefficients in the normalized variable, including the constant. -/
def smoothOn (g : ℝ → N.G) (J : ShortInterval) (Q : ℝ) : Prop :=
  M.IsAdapted g ∧ 0 < J.length ∧ ∃ X : Fin (k + 1) → N.Algebra,
    (∀ i, ‖fun l : Fin d => B.basis.repr (X i) l‖ ≤ Q) ∧
    ∀ t : ℝ, N.log (g t) =
      ∑ i : Fin (k + 1), ((t - J.v) / J.length) ^ (i : ℕ) • X i

/-- One denominator for every coordinate of every unscaled logarithmic coefficient. -/
def denominatorAtMost (g : ℝ → N.G) (Q : ℝ) : Prop :=
  M.IsAdapted g ∧ ∃ (q : ℕ), 0 < q ∧ (q : ℝ) ≤ Q ∧ ∃ X : Fin (k + 1) → N.Algebra,
    (∀ i l, ∃ z : ℤ, (q : ℝ) * B.basis.repr (X i) l = (z : ℝ)) ∧
    ∀ t : ℝ, N.log (g t) = ∑ i : Fin (k + 1), t ^ (i : ℕ) • X i

end AdaptedIntegralBasis

def FilteredNilmanifold.complexityAtMost {N : NilpotentLieGroup.{u, v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (Q : ℝ) : Prop :=
  ∃ (d : ℕ) (B : AdaptedIntegralBasis M d), B.structureConstantsHeightAtMost Q

/-- A nonzero central line parametrized by a vector for which the lattice periods are
exactly the integers. Either orientation is allowed. -/
def IsPrimitiveCentralPeriod {N : NilpotentLieGroup.{u, v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (X : N.Algebra) : Prop :=
  X ≠ 0 ∧ (∀ Y : N.Algebra, ⁅X, Y⁆ = 0) ∧
    ∀ t : ℝ, N.exp (t • X) ∈ M.lattice ↔ ∃ z : ℤ, t = (z : ℝ)

def HasCentralFrequency {N : NilpotentLieGroup.{u, v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (X : N.Algebra) (m : ℤ) (F : M.Quotient → ℂ) : Prop :=
  IsPrimitiveCentralPeriod M X ∧
    ∀ (t : ℝ) (x : M.Quotient),
      F (N.exp (t • X) • x) = additivePhase ((m : ℝ) * t) * F x

namespace GeomSpec

def nilpotentLieGroupType.{a, b} := type_of% @LocalUniformity.NilpotentLieGroup.{a, b}
def algebraType.{a, b} := type_of% @LocalUniformity.NilpotentLieGroup.Algebra.{a, b}
def lowerCentralType.{a, b} := type_of% @LocalUniformity.NilpotentLieGroup.lowerCentral.{a, b}
def isExponentialType.{a, b} := type_of% @LocalUniformity.NilpotentLieGroup.IsExponential.{a, b}
def expType.{a, b} := type_of% @LocalUniformity.NilpotentLieGroup.exp.{a, b}
def logType.{a, b} := type_of% @LocalUniformity.NilpotentLieGroup.log.{a, b}
def realPowerType.{a, b} := type_of% @LocalUniformity.NilpotentLieGroup.realPower.{a, b}
def isLatticeType.{b} := type_of% @LocalUniformity.IsLattice.{b}
def isRationalSubgroupType.{b} := type_of% @LocalUniformity.IsRationalSubgroup.{b}
def filteredLieGroupType.{a, b} := type_of% @LocalUniformity.FilteredLieGroup.{a, b}
def filteredNilmanifoldType.{a, b} := type_of% @LocalUniformity.FilteredNilmanifold.{a, b}
def toFilteredLieGroupType.{a, b} := type_of% @LocalUniformity.FilteredNilmanifold.toFilteredLieGroup.{a, b}
def quotientType.{a, b} := type_of% @LocalUniformity.FilteredNilmanifold.Quotient.{a, b}
def lieLayerType.{a, b} := type_of% @LocalUniformity.FilteredLieGroup.lieLayer.{a, b}
def adaptedPolynomialType.{a, b} := type_of% @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.{a, b}
def evalType.{a, b} := type_of% @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.eval.{a, b}
def isAdaptedType.{a, b} := type_of% @LocalUniformity.FilteredLieGroup.IsAdapted.{a, b}
def dilateType.{a, b} := type_of% @LocalUniformity.FilteredNilmanifold.dilate.{a, b}
def onGridType.{a, b} := type_of% @LocalUniformity.FilteredLieGroup.OnGrid.{a, b}
def orderedExponentialType.{a, b} := type_of% @LocalUniformity.orderedExponential.{a, b}
def basisTailType.{a, b} := type_of% @LocalUniformity.basisTail.{a, b}
def adaptedIntegralBasisType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.{a, b}
def orderedChartType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.orderedChart.{a, b}
def stepCostType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.stepCost.{a, b}
def chainCostType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.chainCost.{a, b}
def chainDistanceType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.chainDistance.{a, b}
def quotientDistanceType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.quotientDistance.{a, b}
def lipschitzObservableType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.LipschitzObservable.{a, b}
def lipschitzNormType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.lipschitzNorm.{a, b}
def rationalHeightType := type_of% @LocalUniformity.rationalHeight
def rationalEntryHeightAtMostType := type_of% @LocalUniformity.RationalEntryHeightAtMost
def structureConstantsHeightAtMostType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.structureConstantsHeightAtMost.{a, b}
def subgroupHeightAtMostType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.subgroupHeightAtMost.{a, b}
def smoothOnType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.smoothOn.{a, b}
def denominatorAtMostType.{a, b} := type_of% @LocalUniformity.AdaptedIntegralBasis.denominatorAtMost.{a, b}
def complexityAtMostType.{a, b} := type_of% @LocalUniformity.FilteredNilmanifold.complexityAtMost.{a, b}
def isPrimitiveCentralPeriodType.{a, b} := type_of% @LocalUniformity.IsPrimitiveCentralPeriod.{a, b}
def hasCentralFrequencyType.{a, b} := type_of% @LocalUniformity.HasCentralFrequency.{a, b}

/-- Bind the shared structure types through definitions so their values can be compared. -/
def nilpotentLieGroupValue.{a, b} : nilpotentLieGroupType.{a, b} :=
  @LocalUniformity.NilpotentLieGroup.{a, b}

def filteredLieGroupValue.{a, b} : filteredLieGroupType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.{a, b}

def filteredNilmanifoldValue.{a, b} : filteredNilmanifoldType.{a, b} :=
  @LocalUniformity.FilteredNilmanifold.{a, b}

def adaptedPolynomialValue.{a, b} : adaptedPolynomialType.{a, b} :=
  @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.{a, b}

def adaptedIntegralBasisValue.{a, b} : adaptedIntegralBasisType.{a, b} :=
  @LocalUniformity.AdaptedIntegralBasis.{a, b}

end GeomSpec

end

end LocalUniformity
