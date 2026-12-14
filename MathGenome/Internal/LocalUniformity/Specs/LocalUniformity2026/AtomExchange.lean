import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeightMom

open Filter MeasureTheory

namespace LocalUniformity.AtomExchangeSpec

open QuantSpec WeightMomSpec PairingSpec AtomSpec

noncomputable section


/-- Each row is in the closed convex hull of the original atoms sampled on its grid. -/
def IsAtomArray {G : NilpotentLieGroup.{0,0}} {k : ℕ} {M : FilteredNilmanifold G k}
    (F : M.Quotient → ℂ) (I : ShortInterval) (band : Finset ℕ) (x : GridArray) : Prop :=
  ∀ p ∈ band, sampleOn (I.divide p) (x p) ∈ closedAtomHull F (I.divide p)

/-- All entries on the sampled grids vanish. -/
def IsZeroArray (I : ShortInterval) (band : Finset ℕ) (x : GridArray) : Prop :=
  ∀ p ∈ band, sampleOn (I.divide p) (x p) = 0

/-- The weighted full-window pairing. -/
def windowPairing (I : ShortInterval) (W : ℤ → ℝ)
    (u C : IntegerSequence) : ℂ :=
  I.average (fun n => u n * conjugate (C n)) W

/-- One selection and one error majorant on the location range at a fixed level.
Measurability refers to the product measurable spaces of sequence representatives. -/
def IsExchangeSelection {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} (F : M.Quotient → ℂ)
    (E : Set ℝ) (I : ℝ → ShortInterval)
    (band : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (e : ℝ → ℝ)
    (U : ℝ → GridArray → IntegerSequence) : Prop :=
  (∀ z, 0 ≤ e z) ∧ Measurable e ∧ IntegrableOn e E locationMeasure ∧
  (∀ z ∈ E, ∀ x, IsAtomArray F (I z) band x →
    sampleOn (I z) (U z x) ∈ closedAtomHull F (I z) ∧
    (IsZeroArray (I z) band x → U z x = 0) ∧
    (∀ C, sampleOn (I z) C ∈ closedAtomHull F (I z) →
      ‖oneGrid (I z) band ν W x C - windowPairing (I z) W (U z x) C‖ ≤ e z) ∧
    ∀ y, IsAtomArray F (I z) band y →
      ‖twoGrid (I z) band ν W x y - conjugate (oneGrid (I z) band ν W y (U z x))‖ ≤ e z ∧
      ‖twoGrid (I z) band ν W x y - windowPairing (I z) W (U z x) (U z y)‖ ≤ 2 * e z) ∧
  ∀ x : E → GridArray, Measurable x →
    (∀ z : E, IsAtomArray F (I z) band (x z)) →
    Measurable (fun z : E => U z (x z))

/-- Proposition 6.2, with the measurable selection on moving windows of
Section 1 of the proof supplement. The choice and its error are simultaneous
for all input arrays and for every prescribed mean precision. -/
def exchangeStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (band old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ)
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    IsFixedObservable B F →
    LocalScale l t h P X band ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V →
    ∃ (e : ι → ℕ → ℝ → ℝ) (U : ι → ℕ → ℝ → GridArray → IntegerSequence),
      (∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → j ≤ J →
        IsExchangeSelection F (locationRange (Z i) a b)
          (fun z => ⟨z, V i j z⟩) (band i) (ν i)
          (previousGridWeight (oldLaw useOld old μ i)) (e i j) (U i j)) ∧
      ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
        ∀ j : ℕ, 1 ≤ j → j ≤ J →
          (∫ z in locationRange (Z i) a b, e i j z ∂locationMeasure) ≤
            K * Real.exp (-(t i ^ A))

end
end LocalUniformity.AtomExchangeSpec
