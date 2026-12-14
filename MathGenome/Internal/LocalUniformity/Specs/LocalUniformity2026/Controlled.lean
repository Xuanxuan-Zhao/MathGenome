import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant

open Filter
open scoped BigOperators

namespace LocalUniformity.ControlledSpec

noncomputable section


/-- The integer orbit from the paper, with no size bound on its coefficients. -/
def orbit.{u, v} {N : NilpotentLieGroup.{u, v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (p : M.AdaptedPolynomial) : IntegerSequence :=
  fun n => F (QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval M p (n : ℝ)))

/-- The model, basis and observable are fixed; the adapted trajectory can vary. -/
def IsFixedDataTest.{u, v} {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (a : IntegerSequence) : Prop :=
  B.LipschitzObservable F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
    ∃ p : M.AdaptedPolynomial, orbit F p = a

/-- A single test with specified bounds. The metric used for the Lipschitz bound
is the metric of the same basis that witnesses the structure-constant bound. -/
def HasTestBounds.{u, v} (k : ℕ) (D M L : ℝ) (a : IntegerSequence) : Prop :=
  ∃ (N : NilpotentLieGroup.{u, v}) (j : ℕ) (_ : j ≤ k) (X : FilteredNilmanifold N j)
    (d : ℕ) (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ),
    (d : ℝ) ≤ D ∧ B.structureConstantsHeightAtMost M ∧ B.lipschitzNorm F ≤ L ∧
      IsFixedDataTest B F a

/-- Pointwise bounds at a given temperature and a prescribed exponent. -/
def IsTestAt.{u, v} (k : ℕ) (t C : ℝ) (a : IntegerSequence) : Prop :=
  HasTestBounds.{u, v} k (t ^ C) (Real.exp (t ^ C)) (Real.exp (t ^ C)) a

/-- One degree bound and one exponent apply throughout the family at large temperature. -/
def IsControlled.{w, u, v} {ι : Type w} (l : Filter ι) (t : ι → ℝ)
    (k : ℕ) (a : ι → IntegerSequence) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, IsTestAt.{u, v} k (t i) C (a i)

/-- A product with a fixed number of controlled factors, including the empty product.
The finite list of factors shares one degree bound and one exponent. -/
def IsControlledProduct.{w, u, v} {ι : Type w} (l : Filter ι) (t : ι → ℝ)
    (k m : ℕ) (a : ι → IntegerSequence) : Prop :=
  ∃ (C : ℝ) (f : Fin m → ι → IntegerSequence), 0 < C ∧
    ∀ᶠ i in l, (∀ j, IsTestAt.{u, v} k (t i) C (f j i)) ∧
      ∀ n, a i n = ∏ j, f j i n

/-- Index translation on an integer sequence. -/
def translate (r : ℤ) (a : IntegerSequence) : IntegerSequence := fun n => a (n + r)

/-- The moving precision convention applied to tests. The scale can be the
local temperature or the later comparison parameter, without prime data. -/
def IsControlledAtAccuracy.{w, u, v} {ι : Type w} (l : Filter ι)
    (t ζ : ι → ℝ) (k : ℕ) (a : ι → IntegerSequence) : Prop :=
  IsControlled.{w, u, v} l t k a ∧ (∀ᶠ i in l, 0 < ζ i ∧ ζ i < 1) ∧
    QuantSpec.QBound l t (fun i => (ζ i)⁻¹)

/-- The joint logarithmic complexity bound in Result I. The threshold regime
enters this test class through A, with A = 2 + log(1/δ) in that result. -/
def IsInverseTestAt.{u, v} (k : ℕ) (A C : ℝ) (a : IntegerSequence) : Prop :=
  ∃ (N : NilpotentLieGroup.{u, v}) (j : ℕ) (_ : j ≤ k) (X : FilteredNilmanifold N j)
    (d : ℕ) (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ) (M : ℝ),
    0 ≤ M ∧ (d : ℝ) ≤ A ^ C ∧ B.structureConstantsHeightAtMost M ∧
      Real.log (2 + M + B.lipschitzNorm F) ≤ A ^ C ∧ IsFixedDataTest B F a

def orbitType.{u,v} := type_of% @orbit.{u,v}
def fixedDataTestType.{u,v} := type_of% @IsFixedDataTest.{u,v}
def testBoundsType := type_of% @HasTestBounds.{0,0}
def testAtType := type_of% @IsTestAt.{0,0}
def controlledType.{w} := type_of% @IsControlled.{w,0,0}
def controlledProductType.{w} := type_of% @IsControlledProduct.{w,0,0}
def translateType := type_of% @translate
def controlledAtAccuracyType.{w} := type_of% @IsControlledAtAccuracy.{w,0,0}
def inverseTestAtType := type_of% @IsInverseTestAt.{0,0}

def testOneBoundedStatement.{u,v} : Prop :=
  ∀ (k : ℕ) (D M L : ℝ) (a : IntegerSequence),
    HasTestBounds.{u,v} k D M L a → OneBoundedOnIntegers a

def exponentIncreaseStatement.{u,v} : Prop :=
  ∀ (k : ℕ) (t C C' : ℝ) (a : IntegerSequence),
    1 ≤ t → C ≤ C' → IsTestAt.{u,v} k t C a → IsTestAt.{u,v} k t C' a

def conjugateTestStatement.{u,v} : Prop :=
  ∀ (k : ℕ) (D M L : ℝ) (a : IntegerSequence),
    HasTestBounds.{u,v} k D M L a →
      HasTestBounds.{u,v} k D M L (fun n => conjugate (a n))

def contractTestStatement.{u,v} : Prop :=
  ∀ (k : ℕ) (D M L : ℝ) (a : IntegerSequence) (c : ℂ),
    ‖c‖ ≤ 1 → HasTestBounds.{u,v} k D M L a →
      HasTestBounds.{u,v} k D M L (fun n => c * a n)

def translateTestStatement.{u,v} : Prop :=
  ∀ (k : ℕ) (D M L : ℝ) (a : IntegerSequence) (r : ℤ),
    HasTestBounds.{u,v} k D M L a →
      HasTestBounds.{u,v} k D M L (translate r a)

def productOneBoundedStatement.{u,v,w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t : ι → ℝ) (k m : ℕ) (a : ι → IntegerSequence),
    IsControlledProduct.{w,u,v} l t k m a → ∀ᶠ i in l, OneBoundedOnIntegers (a i)

end
end LocalUniformity.ControlledSpec
