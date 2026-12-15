import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.NilDefsSpec

noncomputable section


/-! Fixed filtered nilmanifold tests of v89, including the real-length integral
in Section 29.1. The geometry and tests use the companion's shared definitions. -/

def nilpotentLieGroupType.{u, v} := type_of% @LocalUniformity.NilpotentLieGroup.{u, v}
def nilpotentLieGroupValue.{u, v} : nilpotentLieGroupType.{u, v} :=
  @LocalUniformity.NilpotentLieGroup.{u, v}

def isLatticeType.{v} := type_of% @LocalUniformity.IsLattice.{v}
def isLatticeValue.{v} : isLatticeType.{v} :=
  @LocalUniformity.IsLattice.{v}

def filteredLieGroupType.{u, v} := type_of% @LocalUniformity.FilteredLieGroup.{u, v}
def filteredLieGroupValue.{u, v} : filteredLieGroupType.{u, v} :=
  @LocalUniformity.FilteredLieGroup.{u, v}

def filteredNilmanifoldType.{u, v} := type_of% @LocalUniformity.FilteredNilmanifold.{u, v}
def filteredNilmanifoldValue.{u, v} : filteredNilmanifoldType.{u, v} :=
  @LocalUniformity.FilteredNilmanifold.{u, v}

def quotientType.{u, v} := type_of% @LocalUniformity.FilteredNilmanifold.Quotient.{u, v}
def quotientValue.{u, v} : quotientType.{u, v} :=
  @LocalUniformity.FilteredNilmanifold.Quotient.{u, v}

def lieLayerType.{u, v} := type_of% @LocalUniformity.FilteredNilmanifold.lieLayer.{u, v}
def lieLayerValue.{u, v} : lieLayerType.{u, v} :=
  @LocalUniformity.FilteredNilmanifold.lieLayer.{u, v}

def adaptedPolynomialType.{u, v} := type_of% @LocalUniformity.FilteredNilmanifold.AdaptedPolynomial.{u, v}
def adaptedPolynomialValue.{u, v} : adaptedPolynomialType.{u, v} :=
  @LocalUniformity.FilteredNilmanifold.AdaptedPolynomial.{u, v}

def evalType.{u, v} := type_of% @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.eval.{u, v}
def evalValue.{u, v} : evalType.{u, v} :=
  @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.eval.{u, v}

def orderedExponentialType.{u, v} := type_of% @LocalUniformity.orderedExponential.{u, v}
def orderedExponentialValue.{u, v} : orderedExponentialType.{u, v} :=
  @LocalUniformity.orderedExponential.{u, v}

def adaptedIntegralBasisType.{u, v} := type_of% @LocalUniformity.AdaptedIntegralBasis.{u, v}
def adaptedIntegralBasisValue.{u, v} : adaptedIntegralBasisType.{u, v} :=
  @LocalUniformity.AdaptedIntegralBasis.{u, v}

def chainDistanceType.{u, v} := type_of% @LocalUniformity.AdaptedIntegralBasis.chainDistance.{u, v}
def chainDistanceValue.{u, v} : chainDistanceType.{u, v} :=
  @LocalUniformity.AdaptedIntegralBasis.chainDistance.{u, v}

def quotientDistanceType.{u, v} := type_of% @LocalUniformity.AdaptedIntegralBasis.quotientDistance.{u, v}
def quotientDistanceValue.{u, v} : quotientDistanceType.{u, v} :=
  @LocalUniformity.AdaptedIntegralBasis.quotientDistance.{u, v}

def structureConstantsHeightAtMostType.{u, v} := type_of% @LocalUniformity.AdaptedIntegralBasis.structureConstantsHeightAtMost.{u, v}
def structureConstantsHeightAtMostValue.{u, v} : structureConstantsHeightAtMostType.{u, v} :=
  @LocalUniformity.AdaptedIntegralBasis.structureConstantsHeightAtMost.{u, v}

def complexityAtMostType.{u, v} := type_of% @LocalUniformity.FilteredNilmanifold.complexityAtMost.{u, v}
def complexityAtMostValue.{u, v} : complexityAtMostType.{u, v} :=
  @LocalUniformity.FilteredNilmanifold.complexityAtMost.{u, v}

def isFixedObservableType.{u, v} := type_of% @LocalUniformity.AtomSpec.IsFixedObservable.{u, v}
def isFixedObservableValue.{u, v} : isFixedObservableType.{u, v} :=
  @LocalUniformity.AtomSpec.IsFixedObservable.{u, v}

def nilsequenceType.{u, v} := type_of% @LocalUniformity.AtomSpec.nilsequence.{u, v}
def nilsequenceValue.{u, v} : nilsequenceType.{u, v} :=
  @LocalUniformity.AtomSpec.nilsequence.{u, v}

def localCorrelationType.{u, v} := type_of% @LocalUniformity.AtomSpec.localCorrelation.{u, v}
def localCorrelationValue.{u, v} : localCorrelationType.{u, v} :=
  @LocalUniformity.AtomSpec.localCorrelation.{u, v}

def localUniformityType.{u, v} := type_of% @LocalUniformity.AtomSpec.localUniformity.{u, v}
def localUniformityValue.{u, v} : localUniformityType.{u, v} :=
  @LocalUniformity.AtomSpec.localUniformity.{u, v}

/-- The pointwise formula with positive natural-number indices and real endpoints. -/
def localCorrelationNatStatement.{u, v} : Prop :=
  ∀ {N : LocalUniformity.NilpotentLieGroup.{u, v}} {k : ℕ}
    {M : LocalUniformity.FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (f : ArithmeticSequence) (x H : ℝ), 0 ≤ x →
      LocalUniformity.AtomSpec.localCorrelation F f x H =
        ⨆ g : M.AdaptedPolynomial,
          ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊,
            f n * F (QuotientGroup.mk (LocalUniformity.FilteredLieGroup.AdaptedPolynomial.eval
              g (n : ℝ)))‖

/-- For fixed length, the finite integer window determines the entire supremum. -/
def measurableLocalCorrelationStatement.{u, v} : Prop :=
  ∀ {N : LocalUniformity.NilpotentLieGroup.{u, v}} {k : ℕ}
    {M : LocalUniformity.FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (f : ArithmeticSequence) (H : ℝ),
      Measurable (fun x => LocalUniformity.AtomSpec.localCorrelation F f x H)

end

end OrdinaryV89.NilDefsSpec
