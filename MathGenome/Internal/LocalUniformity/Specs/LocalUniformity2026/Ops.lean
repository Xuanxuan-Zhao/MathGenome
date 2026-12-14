import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Down
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.AtomExchange

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.OpsSpec

open DownSpec AtomExchangeSpec QuantSpec PairingSpec WeightMomSpec

noncomputable section

/-- The prime-indexed inputs to the exchange on the full output window. -/
def upRows (α : ℕ → ℂ) (a : Representative) (z : ℝ) : GridArray :=
  fun p n => α p * a (z / (p : ℝ)) n

/-- Use the common exchange selection on its location range and extend by zero. -/
def up (E : Set ℝ) (U : ℝ → GridArray → IntegerSequence) (α : ℕ → ℂ)
    (a : Representative) : Representative := by
  classical
  exact fun z => if z ∈ E then U z (upRows α a z) else 0

/-- Coefficients and test representatives, kept as a list of terms. -/
abbrev Expression := List (ℂ × Representative)

def evaluate (a : Expression) : Representative :=
  (a.map fun (c, x) => c • x).sum

def cost (a : Expression) : ℝ :=
  (a.map fun (c, _) => ‖c‖).sum

def applyTermwise (T : Representative → Representative) (a : Expression) : Expression :=
  a.map fun (c, x) => (c, T x)

/-- Directions are listed in the order of application, with true denoting up.
Level zero can be reached by a final down step. -/
inductive FollowsLevels (J : ℕ) : ℕ → List Bool → ℕ → Prop
  | nil (j : ℕ) : FollowsLevels J j [] j
  | up {j k : ℕ} {w : List Bool} :
      1 ≤ j → j + 1 ≤ J → FollowsLevels J (j + 1) w k →
      FollowsLevels J j (true :: w) k
  | down {j k : ℕ} {w : List Bool} :
      j + 1 ≤ J → FollowsLevels J j w k → FollowsLevels J (j + 1) (false :: w) k

def applyWord (D : Representative → Representative) (U : ℕ → Representative → Representative) :
    ℕ → List Bool → Representative → Representative
  | _, [], a => a
  | j, true :: w, a => applyWord D U (j + 1) w (U j a)
  | j, false :: w, a => applyWord D U (j - 1) w (D a)

def upRowsType := type_of% @upRows
def upType := type_of% @up
def evaluateType := type_of% @evaluate
def costType := type_of% @cost
def applyTermwiseType := type_of% @applyTermwise
def applyWordType := type_of% @applyWord

/-- Exchange specialized to the level j+1 proportional window. The same output
selection and error apply to all unit inputs on the range. -/
def exchangeAtLevelStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X Y R : ι → ℝ)
    (band old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (A B : ℝ) (s j : ℕ)
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
    LocalScale l t h P X band ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    0 < A → A ≤ B → 2 ≤ s → 1 ≤ j → j ≤ s + 1 →
    (∀ᶠ i in l, 0 < Y i) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      X i * (Real.log (X i)) ^ (-C) ≤ Y i ∧ Y i ≤ X i * (Real.log (X i)) ^ C) →
    ∃ (e : ι → ℝ → ℝ) (U : ι → ℝ → GridArray → IntegerSequence),
      (∀ᶠ i in l, IsExchangeSelection F (locationRange (levelScale (Y i) (P i) (j + 1)) A B)
        (window (h i / Y i)) (band i) (ν i)
        (previousGridWeight (oldLaw useOld old μ i)) (e i) (U i)) ∧
      Negligible l t (fun i =>
        ∫ z in locationRange (levelScale (Y i) (P i) (j + 1)) A B, e i z ∂locationMeasure)

/-- A single level-indexed family with common eventual mean bounds. -/
def exchangeAtLevelsStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X Y R : ι → ℝ)
    (band old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (A B : ℝ) (s : ℕ)
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
    LocalScale l t h P X band ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    0 < A → A ≤ B → 2 ≤ s →
    (∀ᶠ i in l, 0 < Y i) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      X i * (Real.log (X i)) ^ (-C) ≤ Y i ∧ Y i ≤ X i * (Real.log (X i)) ^ C) →
    ∃ (e : ι → ℕ → ℝ → ℝ) (U : ι → ℕ → ℝ → GridArray → IntegerSequence),
      (∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → j ≤ s + 1 →
        IsExchangeSelection F (locationRange (levelScale (Y i) (P i) (j + 1)) A B)
          (window (h i / Y i)) (band i) (ν i)
          (previousGridWeight (oldLaw useOld old μ i)) (e i j) (U i j)) ∧
      ∀ q : ℝ, 0 < q → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
        ∀ j : ℕ, 1 ≤ j → j ≤ s + 1 →
          (∫ z in locationRange (levelScale (Y i) (P i) (j + 1)) A B, e i j z ∂locationMeasure) ≤
            K * Real.exp (-(t i ^ q))

def unitUpStatement : Prop :=
  ∀ {G : NilpotentLieGroup.{0,0}} {k : ℕ} {M : FilteredNilmanifold G k}
    (F : M.Quotient → ℂ) (t θ Y P A B : ℝ) (j : ℕ) (E : Set ℝ)
    (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (W : ℤ → ℝ)
    (e : ℝ → ℝ) (U : ℝ → GridArray → IntegerSequence) (a : Representative),
    0 < Y → 0 < P → 0 < A → 1 ≤ j → bandLaw t P primes ν →
    (∀ p ∈ primes, ‖α p‖ ≤ 1) → MeasurableSet E → E ⊆ Set.Ioi 0 →
    IsExchangeSelection F E (window θ) primes ν W e U →
    isUnitTest F θ Y P j A B a →
    isUnitTest F θ Y P (j + 1) A (B * (1 + bandWidth t)) (up E U α a)

def costTermwiseStatement : Prop :=
  ∀ (T : Representative → Representative) (a : Expression),
    cost (applyTermwise T a) = cost a

def evaluateSupportStatement : Prop :=
  ∀ (θ : ℝ) (S : Set ℝ) (a : Expression),
    (∀ term ∈ a, measurableRepresentative term.2 ∧ supportedOn θ term.2 S) →
    measurableRepresentative (evaluate a) ∧ supportedOn θ (evaluate a) S

/-- Any allowed word preserves the formal cost exactly and the unit class term
by term at positive output levels. Support is on the same sample coordinates
as in DownSpec, including at level zero. -/
def wordStatement : Prop :=
  ∀ {G : NilpotentLieGroup.{0,0}} {k : ℕ} {M : FilteredNilmanifold G k}
    (F : M.Quotient → ℂ) (t θ Y P A B : ℝ) (J j k' : ℕ) (w : List Bool)
    (E : ℕ → Set ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (W : ℤ → ℝ)
    (e : ℕ → ℝ → ℝ) (U : ℕ → ℝ → GridArray → IntegerSequence) (a : Expression),
    0 < Y → 0 < P → 0 < A → A ≤ B → bandLaw t P primes ν →
    (∀ p ∈ primes, ‖α p‖ ≤ 1) →
    (∀ i, 1 ≤ i → i + 1 ≤ J → MeasurableSet (E i) ∧ E i ⊆ Set.Ioi 0 ∧
      IsExchangeSelection F (E i) (window θ) primes ν W (e i) (U i)) →
    FollowsLevels J j w k' →
    (∀ term ∈ a, isUnitTest F θ Y P j A B term.2) →
    let b := applyTermwise (applyWord (down primes ν α) (fun i => up (E i) (U i) α) j w) a
    let r := (1 + bandWidth t) ^ w.length
    cost b = cost a ∧
    (∀ term ∈ b, measurableRepresentative term.2 ∧
      supportedOn θ term.2 (locationRange (levelScale Y P k') (A / r) (B * r)) ∧
      (0 < k' → isUnitTest F θ Y P k' (A / r) (B * r) term.2))

def logarithmicRangeStatement : Prop :=
  ∀ (t Y P A B y : ℝ) (j m : ℕ), 0 < Y → 0 < P → 0 < A →
    y ∈ locationRange (levelScale Y P j)
      (A / (1 + bandWidth t) ^ m) (B * (1 + bandWidth t) ^ m) →
    Real.log A - (m : ℝ) * Real.log (1 + bandWidth t) ≤ Real.log (y / levelScale Y P j) ∧
      Real.log (y / levelScale Y P j) ≤ Real.log B + (m : ℝ) * Real.log (1 + bandWidth t)

def supportGrowthStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t : ι → ℝ) (m : ι → ℕ) (C : ℝ),
    Tendsto t l atTop → 0 ≤ C → (∀ᶠ i in l, (m i : ℝ) ≤ C * wordBudget (t i)) →
    (∀ᶠ i in l, (m i : ℝ) * Real.log (1 + bandWidth (t i)) ≤
      C * wordBudget (t i) * bandWidth (t i)) ∧
    Tendsto (fun i => (m i : ℝ) * Real.log (1 + bandWidth (t i))) l (𝓝 0)

/-- Covers multiplication by a cost and summing any number of uniformly
negligible errors within the exponential bound, including weighted sums. -/
def sumErrorsStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t δ : ι → ℝ) (C : ℝ)
    (N : ι → ℕ) (c err : ι → ℕ → ℂ),
    Tendsto t l atTop → 0 ≤ C → Negligible l t δ →
    (∀ᶠ i in l, (∑ r ∈ Finset.range (N i), ‖c i r‖) ≤ Real.exp (C * wordBudget (t i)) ∧
      ∀ r < N i, ‖err i r‖ ≤ |δ i|) →
    Negligible l t (fun i => ‖∑ r ∈ Finset.range (N i), c i r * err i r‖)

end
end LocalUniformity.OpsSpec
