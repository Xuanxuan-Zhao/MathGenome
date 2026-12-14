import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeightMom
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.LocalWeightsSpec

noncomputable section

open QuantSpec WeightMomSpec

def longWeightMomentsStatement.{w} : Prop := WeightMomSpec.longWeightMomentsStatement.{w}

def independentMaximumStatement.{w} : Prop := WeightMomSpec.independentMaximumStatement.{w}

/-- The centered divisor weight in the integer coordinate of the window. -/
def centered (kind : WeightKind) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (previous : Option (Finset ℕ × (ℕ → ℝ))) : IntegerSequence :=
  fun n => (localWeight kind primes ν previous n.toNat : ℂ) - 1

/-- After any fixed-label rescaling one uses the endpoints and lengths in the
resulting coordinate. No lower bound of order (hP) is imposed here. -/
def WindowLength (Z a b L U : ℝ) (V : ℝ → ℝ) : Prop :=
  (∀ z ∈ locationRange Z a b, L ≤ V z ∧ V z ≤ U) ∧
  ((∃ v : ℝ, 0 ≤ v ∧ ∀ z ∈ locationRange Z a b, V z = v) ∨
   (∃ θ : ℝ, 0 ≤ θ ∧ ∀ z ∈ locationRange Z a b, V z = θ * z))

/-- Absolute correlation supremum for a family of integer sequences. Zero is
included so that empty families also have the natural value. -/
def testSup (T : Set IntegerSequence) (I : ShortInterval) (f : IntegerSequence) : ℝ :=
  sSup (insert 0 ((fun B : IntegerSequence =>
    ‖I.average (fun n => f n * B n)‖) '' T))

/-- Uniform quantitative mean of the normalized cube product. The parameter L
can be the actual integer length for a constant integer window. -/
def cubeBoundStatement : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    ∀ (kind : WeightKind) (s : ℕ), 0 < s →
    ∀ a b c B U : ℝ, 0 < a → a < b → 0 < c → 0 ≤ B →
    (∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧
      Z i ≤ X i * Real.log (X i) ^ B) →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    ∀ (E : Set ℝ) (L : ℝ) (V : ℝ → ℝ),
      MeasurableSet E → E ⊆ locationRange (Z i) a b →
      c * h i ≤ L → WindowLength (Z i) a b L (P i ^ U) V →
      let f := centered kind (primes i) (ν i) (oldLaw useOld old μ i)
      (∫ z in E, (CubeSpec.intervalGowers s ⟨z, V z⟩ f) ^ (2 ^ s : ℕ)
        ∂locationMeasure) ≤
        Real.exp (t i ^ C) * ((P i)⁻¹ + (if useOld then (R i)⁻¹ else 0) + L⁻¹) +
          X i ^ (-1 + ε)

def negligibleCubesStatement : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    ∀ (kind : WeightKind) (s : ℕ), 0 < s →
    ∀ a b c B U : ℝ, 0 < a → a < b → 0 < c → 0 ≤ B →
    (∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧
      Z i ≤ X i * Real.log (X i) ^ B) →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
    ∀ (E : Set ℝ) (V : ℝ → ℝ),
      MeasurableSet E → E ⊆ locationRange (Z i) a b →
      WindowLength (Z i) a b (c * h i) (P i ^ U) V →
      let f := centered kind (primes i) (ν i) (oldLaw useOld old μ i)
      (∫ z in E, (CubeSpec.intervalGowers s ⟨z, V z⟩ f) ^ (2 ^ s : ℕ)
        ∂locationMeasure) ≤ K * Real.exp (-(t i ^ A))

/-- The supremum is inside the location average. The family may vary with the
scale, under a common degree and complexity bound. -/
def testFamilyStatement (TestAt : ℕ → ℝ → ℝ → IntegerSequence → Prop) : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    ∀ (kind : WeightKind) (d : ℕ) (D : ℝ), 0 < D →
    ∀ a b c B U : ℝ, 0 < a → a < b → 0 < c → 0 ≤ B →
    (∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧
      Z i ≤ X i * Real.log (X i) ^ B) →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
    ∀ (E : Set ℝ) (V : ℝ → ℝ) (T : Set IntegerSequence),
      MeasurableSet E → E ⊆ locationRange (Z i) a b →
      WindowLength (Z i) a b (c * h i) (P i ^ U) V →
      (∀ F ∈ T, TestAt d (t i) D F) →
      let f := centered kind (primes i) (ν i) (oldLaw useOld old μ i)
      (∫ z in E, testSup T ⟨z, V z⟩ f ∂locationMeasure) ≤
        K * Real.exp (-(t i ^ A))

def controlledTestsStatement.{u,v,w} : Prop :=
  testFamilyStatement.{w} ControlledSpec.IsTestAt.{u,v}

/-- A bounded scalar times a fixed number of controlled factors. -/
def IsProductTestAt.{u,v} (m d : ℕ) (t D : ℝ) (B : IntegerSequence) : Prop :=
  ∃ (c : ℂ) (f : Fin m → IntegerSequence), ‖c‖ ≤ 1 ∧
    (∀ i, ControlledSpec.IsTestAt.{u,v} d t D (f i)) ∧
    ∀ n, B n = c * ∏ i, f i n

def controlledProductsStatement.{u,v,w} : Prop :=
  ∀ m : ℕ, testFamilyStatement.{w} (IsProductTestAt.{u,v} m)

end

end LocalUniformity.LocalWeightsSpec
