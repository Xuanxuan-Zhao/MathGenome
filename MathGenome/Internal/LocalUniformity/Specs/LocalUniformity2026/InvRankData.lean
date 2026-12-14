import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMultidegreeData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms

namespace LocalUniformity.InvRankDataSpec

noncomputable section

universe u v

open InvSizeSpec

variable {G : NilpotentLieGroup.{u, v}} {t : ℕ}

namespace Filtration

/-- The Lie layer as a real submodule. The exponential correspondence identifies
its carrier with the exponential preimage of the group layer. -/
def lieLayerSpace (F : FilteredLieGroup G t) (i : ℕ) : Submodule ℝ G.Algebra :=
  Submodule.span ℝ (F.lieLayer i)

/-- Span of the length-`l` brackets with positive input weights summing to `t`.
Left-nested brackets suffice by Jacobi. At length zero the span is zero. -/
def lastBracketSpace (F : FilteredLieGroup G t) (l : ℕ) : Submodule ℝ G.Algebra :=
  Submodule.span ℝ {Z | 0 < l ∧
    ∃ (w : Fin l → ℕ) (X : Fin l → G.Algebra),
      (∀ j, 0 < w j ∧ X j ∈ lieLayerSpace F (w j)) ∧
      (∑ j, w j) = t ∧ Z = (InvPolySpec.leftNestedBracket G l X : G.Algebra)}

def RankAtMost (F : FilteredLieGroup G t) (l : ℕ) : Prop :=
  lastBracketSpace F (l + 1) = ⊥

/-- The ambient span of two-input brackets of positive weights summing to `i`. -/
def weightBracketSpace (F : FilteredLieGroup G t) (i : ℕ) : Submodule ℝ G.Algebra :=
  Submodule.span ℝ {Z | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = i ∧
    ∃ X ∈ lieLayerSpace F a, ∃ Y ∈ lieLayerSpace F b, Z = ⁅X, Y⁆}

/-- The denominator in the coefficient quotient, viewed inside the weight-`i` layer. -/
def coefficientKernel (F : FilteredLieGroup G t) (i : ℕ) :
    Submodule ℝ (lieLayerSpace F i) :=
  (lieLayerSpace F (i + 1) ⊔ weightBracketSpace F i).comap (lieLayerSpace F i).subtype

abbrev CoefficientSpace (F : FilteredLieGroup G t) (i : ℕ) :=
  (lieLayerSpace F i) ⧸ coefficientKernel F i

def coefficientProjection (F : FilteredLieGroup G t) (i : ℕ) :
    lieLayerSpace F i →ₗ[ℝ] CoefficientSpace F i :=
  (coefficientKernel F i).mkQ

/-- The ordinary log coefficient projected to the indecomposable part of its layer. -/
def projectedCoefficient {F : FilteredLieGroup G t}
    (g : F.AdaptedPolynomial) (i : Fin (t + 1)) : CoefficientSpace F i :=
  coefficientProjection F i ⟨g.coefficient i, Submodule.subset_span (g.mem_layer i)⟩

end Filtration

def lieLayerSpace (M : FilteredNilmanifold G t) (i : ℕ) : Submodule ℝ G.Algebra :=
  Filtration.lieLayerSpace M.toFilteredLieGroup i

def lastBracketSpace (M : FilteredNilmanifold G t) (l : ℕ) : Submodule ℝ G.Algebra :=
  Filtration.lastBracketSpace M.toFilteredLieGroup l

def RankAtMost (M : FilteredNilmanifold G t) (l : ℕ) : Prop :=
  Filtration.RankAtMost M.toFilteredLieGroup l

def weightBracketSpace (M : FilteredNilmanifold G t) (i : ℕ) : Submodule ℝ G.Algebra :=
  Filtration.weightBracketSpace M.toFilteredLieGroup i

def coefficientKernel (M : FilteredNilmanifold G t) (i : ℕ) :
    Submodule ℝ (lieLayerSpace M i) :=
  Filtration.coefficientKernel M.toFilteredLieGroup i

abbrev CoefficientSpace (M : FilteredNilmanifold G t) (i : ℕ) :=
  (lieLayerSpace M i) ⧸ coefficientKernel M i

def coefficientProjection (M : FilteredNilmanifold G t) (i : ℕ) :
    lieLayerSpace M i →ₗ[ℝ] CoefficientSpace M i :=
  Filtration.coefficientProjection M.toFilteredLieGroup i

def projectedCoefficient {M : FilteredNilmanifold G t}
    (g : M.AdaptedPolynomial) (i : Fin (t + 1)) : CoefficientSpace M i :=
  Filtration.projectedCoefficient (F := M.toFilteredLieGroup) g i

/-- A one-variable test with a chosen adapted integral basis for its quantitative bounds. -/
structure Nilsequence (k : ℕ) where
  group : NilpotentLieGroup.{u, v}
  manifold : FilteredNilmanifold group k
  dimension : ℕ
  basis : AdaptedIntegralBasis manifold dimension
  trajectory : manifold.AdaptedPolynomial
  observable : manifold.Quotient → ℂ

def Nilsequence.eval {k : ℕ} (B : Nilsequence.{u, v} k) (n : ℤ) : ℂ :=
  B.observable (QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval B.manifold B.trajectory (n : ℝ)))

def Nilsequence.IsControlled {k : ℕ} (B : Nilsequence.{u, v} k) (A : ℝ) (C : ℕ) : Prop :=
  ControlledCount A C B.dimension ∧
  B.basis.structureConstantsHeightAtMost (Q A C) ∧
  InvMultidegreeDataSpec.ControlledObservable B.basis A C B.observable

def IsControlledNilsequence.{a, b} (A : ℝ) (C k : ℕ) (f : IntegerSequence) : Prop :=
  ∃ B : Nilsequence.{a, b} k, B.IsControlled A C ∧ B.eval = f

/-- The first index is the degree in the shift and the second is the degree in the base. -/
def shiftDegree (t : ℕ) : Fin 2 → ℕ := ![1, t]

structure ShiftTest (t : ℕ) where
  group : NilpotentLieGroup.{u, v}
  ambientDegree : ℕ
  manifold : FilteredNilmanifold group ambientDegree
  dimension : ℕ
  basis : AdaptedIntegralBasis manifold dimension
  filtration : InvMultidegreeDataSpec.Filtration group
    (InvMultidegreeDataSpec.tupleDegreeSet (shiftDegree t))
  test : InvMultidegreeDataSpec.ScalarTest filtration manifold
  frequency : filtration.layer (shiftDegree t) →ₗ[ℝ] ℝ

def ShiftTest.eval {t : ℕ} (φ : ShiftTest.{u, v} t) (h n : ℤ) : ℂ :=
  φ.test.eval ![(h : ℝ), (n : ℝ)]

/-- Measure the top frequency in rational coordinates on the top layer, using
the same ambient basis as the test. Zero frequency is allowed. -/
def ShiftTest.IsControlled {t : ℕ} (φ : ShiftTest.{u, v} t) (A : ℝ) (C : ℕ) : Prop :=
  φ.test.IsControlled φ.basis A C ∧
  InvPolySpec.HasVerticalFrequency φ.manifold φ.frequency φ.test.observable ∧
  ∃ (m : ℕ) (Y : Module.Basis (Fin m) ℝ (φ.filtration.layer (shiftDegree t))),
    ControlledCount A C m ∧
    (∀ j i, RationalEntryHeightAtMost (φ.basis.basis.repr (Y j : φ.group.Algebra) i)
      (Q A C)) ∧
    ∀ j, RationalEntryHeightAtMost (φ.frequency (Y j)) (Q A C)

def OneBoundedOnSegment (N : ℕ) (f : IntegerSequence) : Prop :=
  ∀ n ∈ initialSegment N, ‖f (n : ℤ)‖ ≤ 1

/-- Extend the values on the positive interval `[N]` by zero. -/
def truncateToSegment (N : ℕ) (f : IntegerSequence) : IntegerSequence :=
  fun n => if 1 ≤ n ∧ n ≤ (N : ℤ) then f n else 0

/-- Appendix R uses the translated value times the conjugate of the base value. -/
def derivative (N : ℕ) (f : IntegerSequence) (h n : ℤ) : ℂ :=
  truncateToSegment N f (n + h) * conjugate (truncateToSegment N f n)

def HasFourShiftProperty {t : ℕ} (A : ℝ) (C : ℕ) (H : Finset ℕ)
    (φ : ShiftTest.{u, v} t) : Prop :=
  ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, ∀ h₄ ∈ H, h₁ + h₂ = h₃ + h₄ →
    ∀ x : ℤ, IsControlledNilsequence.{u, v} A C (t - 1) (fun n =>
      φ.eval h₁ n * φ.eval h₂ (n + x) *
        conjugate (φ.eval h₃ n * φ.eval h₄ (n + x)))

/-- The rank invariant of Appendix R, with one bound for the density, all
models, the four-shift property, and the correlations. -/
def RankCorrelation.{a, b} (A : ℝ) (C N t l : ℕ) (f : IntegerSequence) : Prop :=
  1 ≤ t ∧ OneBoundedOnSegment N f ∧
  ∃ (H : Finset ℕ) (φ : ShiftTest.{a, b} t),
    H ⊆ initialSegment N ∧ Dense A C H.card N ∧
    φ.IsControlled A C ∧ HasFourShiftProperty A C H φ ∧
    ∀ h ∈ H, ∃ B : Nilsequence.{a, b} t,
      B.IsControlled A C ∧ RankAtMost B.manifold l ∧
      LargeMean A C (finiteAverage (initialSegment N) fun n =>
        derivative N f h n * φ.eval h n * B.eval n)

/-- The correlation after rank reduction, with a residual of degree at most
`t - 1` for each retained shift. -/
def PostReductionCorrelation.{a, b} (A : ℝ) (C N t : ℕ) (f : IntegerSequence) : Prop :=
  1 ≤ t ∧ OneBoundedOnSegment N f ∧
  ∃ (H : Finset ℕ) (φ : ShiftTest.{a, b} t),
    H ⊆ initialSegment N ∧ Dense A C H.card N ∧ φ.IsControlled A C ∧
    ∀ h ∈ H, ∃ B : Nilsequence.{a, b} (t - 1),
      B.IsControlled A C ∧
      LargeMean A C (finiteAverage (initialSegment N) fun n =>
        derivative N f h n * φ.eval h n * B.eval n)

/-- The quantitative inverse assertion of U.1 at a fixed order `j ≥ 2`.
The exponent is chosen before the threshold, length and input function. -/
def InverseAtOrder.{a, b} (j : ℕ) : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    let A := inverseParameter δ
    ∀ N : ℕ, LongEnough A C N → ∀ f : IntegerSequence,
      OneBoundedOnSegment N f →
      δ ≤ CubeSpec.intervalGowers j ⟨0, (N : ℝ)⟩ f →
      ∃ B : Nilsequence.{a, b} (j - 1),
        ControlledCount A C B.dimension ∧
        B.basis.structureConstantsHeightAtMost (Q A C) ∧
        B.basis.LipschitzObservable B.observable ∧
        B.basis.lipschitzNorm B.observable ≤ Q A C ∧
        (∀ y, ‖B.observable y‖ ≤ 1) ∧
        Real.exp (-power A C) ≤ ‖finiteAverage (initialSegment N) (fun n =>
          f n * conjugate (B.eval n))‖

namespace Filtration.Types

def lieLayerSpaceType.{a, b} := type_of% @Filtration.lieLayerSpace.{a, b}
def lieLayerSpaceValue.{a, b} : lieLayerSpaceType.{a, b} := @Filtration.lieLayerSpace.{a, b}
def lastBracketSpaceType.{a, b} := type_of% @Filtration.lastBracketSpace.{a, b}
def lastBracketSpaceValue.{a, b} : lastBracketSpaceType.{a, b} := @Filtration.lastBracketSpace.{a, b}
def RankAtMostType.{a, b} := type_of% @Filtration.RankAtMost.{a, b}
def RankAtMostValue.{a, b} : RankAtMostType.{a, b} := @Filtration.RankAtMost.{a, b}
def weightBracketSpaceType.{a, b} := type_of% @Filtration.weightBracketSpace.{a, b}
def weightBracketSpaceValue.{a, b} : weightBracketSpaceType.{a, b} := @Filtration.weightBracketSpace.{a, b}
def coefficientKernelType.{a, b} := type_of% @Filtration.coefficientKernel.{a, b}
def coefficientKernelValue.{a, b} : coefficientKernelType.{a, b} := @Filtration.coefficientKernel.{a, b}
def CoefficientSpaceType.{a, b} := type_of% @Filtration.CoefficientSpace.{a, b}
def CoefficientSpaceValue.{a, b} : CoefficientSpaceType.{a, b} := @Filtration.CoefficientSpace.{a, b}
def coefficientProjectionType.{a, b} := type_of% @Filtration.coefficientProjection.{a, b}
def coefficientProjectionValue.{a, b} : coefficientProjectionType.{a, b} := @Filtration.coefficientProjection.{a, b}
def projectedCoefficientType.{a, b} := type_of% @Filtration.projectedCoefficient.{a, b}
def projectedCoefficientValue.{a, b} : projectedCoefficientType.{a, b} := @Filtration.projectedCoefficient.{a, b}

end Filtration.Types

namespace Types

set_option linter.checkUnivs false

def lieLayerSpaceType.{a, b} := type_of% @lieLayerSpace.{a, b}
def lieLayerSpaceValue.{a, b} : lieLayerSpaceType.{a, b} := @lieLayerSpace.{a, b}
def lastBracketSpaceType.{a, b} := type_of% @lastBracketSpace.{a, b}
def lastBracketSpaceValue.{a, b} : lastBracketSpaceType.{a, b} := @lastBracketSpace.{a, b}
def RankAtMostType.{a, b} := type_of% @RankAtMost.{a, b}
def RankAtMostValue.{a, b} : RankAtMostType.{a, b} := @RankAtMost.{a, b}
def weightBracketSpaceType.{a, b} := type_of% @weightBracketSpace.{a, b}
def weightBracketSpaceValue.{a, b} : weightBracketSpaceType.{a, b} := @weightBracketSpace.{a, b}
def coefficientKernelType.{a, b} := type_of% @coefficientKernel.{a, b}
def coefficientKernelValue.{a, b} : coefficientKernelType.{a, b} := @coefficientKernel.{a, b}
def CoefficientSpaceType.{a, b} := type_of% @CoefficientSpace.{a, b}
def CoefficientSpaceValue.{a, b} : CoefficientSpaceType.{a, b} := @CoefficientSpace.{a, b}
def coefficientProjectionType.{a, b} := type_of% @coefficientProjection.{a, b}
def coefficientProjectionValue.{a, b} : coefficientProjectionType.{a, b} := @coefficientProjection.{a, b}
def projectedCoefficientType.{a, b} := type_of% @projectedCoefficient.{a, b}
def projectedCoefficientValue.{a, b} : projectedCoefficientType.{a, b} := @projectedCoefficient.{a, b}
def NilsequenceType.{a, b} := type_of% @Nilsequence.{a, b}
def NilsequenceValue.{a, b} : NilsequenceType.{a, b} := @Nilsequence.{a, b}
def Nilsequence_evalType.{a, b} := type_of% @Nilsequence.eval.{a, b}
def Nilsequence_evalValue.{a, b} : Nilsequence_evalType.{a, b} := @Nilsequence.eval.{a, b}
def Nilsequence_IsControlledType.{a, b} := type_of% @Nilsequence.IsControlled.{a, b}
def Nilsequence_IsControlledValue.{a, b} : Nilsequence_IsControlledType.{a, b} := @Nilsequence.IsControlled.{a, b}
def IsControlledNilsequenceType := type_of% @IsControlledNilsequence.{0, 0}
def IsControlledNilsequenceValue.{a, b} : IsControlledNilsequenceType := @IsControlledNilsequence.{a, b}
def shiftDegreeType := type_of% @shiftDegree
def shiftDegreeValue : shiftDegreeType := @shiftDegree
def ShiftTestType.{a, b} := type_of% @ShiftTest.{a, b}
def ShiftTestValue.{a, b} : ShiftTestType.{a, b} := @ShiftTest.{a, b}
def ShiftTest_evalType.{a, b} := type_of% @ShiftTest.eval.{a, b}
def ShiftTest_evalValue.{a, b} : ShiftTest_evalType.{a, b} := @ShiftTest.eval.{a, b}
def ShiftTest_IsControlledType.{a, b} := type_of% @ShiftTest.IsControlled.{a, b}
def ShiftTest_IsControlledValue.{a, b} : ShiftTest_IsControlledType.{a, b} := @ShiftTest.IsControlled.{a, b}
def OneBoundedOnSegmentType := type_of% @OneBoundedOnSegment
def OneBoundedOnSegmentValue : OneBoundedOnSegmentType := @OneBoundedOnSegment
def truncateToSegmentType := type_of% @truncateToSegment
def truncateToSegmentValue : truncateToSegmentType := @truncateToSegment
def derivativeType := type_of% @derivative
def derivativeValue : derivativeType := @derivative
def HasFourShiftPropertyType.{a, b} := type_of% @HasFourShiftProperty.{a, b}
def HasFourShiftPropertyValue.{a, b} : HasFourShiftPropertyType.{a, b} := @HasFourShiftProperty.{a, b}
def RankCorrelationType := type_of% @RankCorrelation.{0, 0}
def RankCorrelationValue.{a, b} : RankCorrelationType := @RankCorrelation.{a, b}
def PostReductionCorrelationType := type_of% @PostReductionCorrelation.{0, 0}
def PostReductionCorrelationValue.{a, b} : PostReductionCorrelationType := @PostReductionCorrelation.{a, b}
def InverseAtOrderType := type_of% @InverseAtOrder.{0, 0}
def InverseAtOrderValue.{a, b} : InverseAtOrderType := @InverseAtOrder.{a, b}

end Types

end

end LocalUniformity.InvRankDataSpec
