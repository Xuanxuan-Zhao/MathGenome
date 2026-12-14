import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Center
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Refinement

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.PartitionSpec

open QuantSpec WeightMomSpec PairingSpec StateSpec FiberSpec RefinementSpec

noncomputable section

/-- Original atoms as integer sequences before taking their samples. -/
def originalAtoms {G : NilpotentLieGroup.{0,0}} {k : ℕ} {X : FilteredNilmanifold G k}
    (F : X.Quotient → ℂ) : Set IntegerSequence :=
  {0} ∪ {a | ∃ (c : ℂ) (g : X.AdaptedPolynomial), ‖c‖ ≤ 1 ∧
    a = fun n => c * AtomSpec.nilsequence F g n}

/-- Translation from the physical grid coordinate to the local grid coordinate
is subtraction of this integer. -/
def gridOffset (I : ShortInterval) (p : ℕ) : ℤ := ⌊I.v / (p : ℝ)⌋ + 1

/-- Translated data for exactly the window and full band in the two pairings. -/
def GridsAt (I : ShortInterval) (P : ℝ) (band : Finset ℕ) (T : TranslatedGrids) : Prop :=
  T.labels = band ∧ T.P = P ∧ T.V = I.length ∧ T.N = I.integers.card ∧
    ∀ p : ↑T.labels, (T.r p : ℤ) + ⌊I.v⌋ = (p.val : ℤ) * gridOffset I p.val

/-- One final set, with the state of the original rows and its actual Haar average. -/
structure Piece {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {X : FilteredNilmanifold G k}
    (I : ShortInterval) (T : TranslatedGrids) (B : AdaptedIntegralBasis X d)
    (F : X.Quotient → ℂ) (a : GridArray) where
  labels : Finset ↑T.labels
  bound : ℕ
  state : Family (restrictGrids T labels) B F
    (fun p m => a p.val (m + gridOffset I p.val)) bound
  cover : Cover state
  haar : @Measure (Fibre cover) (borel _)
  haar_probability : FibreProbability (Intersection cover) state.K haar

/-- The difference from the fibre average on this piece, extended by zero on
the remaining labels, in the original integer coordinates. -/
def Piece.residual {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {X : FilteredNilmanifold G k}
    {I : ShortInterval} {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : GridArray} (D : Piece I T B F a) : GridArray :=
  fun p m => if hp : p ∈ (restrictGrids T D.labels).labels then
    a p m - averagedAtom D.state D.cover.star D.cover.plus D.cover.samples D.haar
      ⟨p, hp⟩ (m - gridOffset I p)
    else 0

/-- The finite partition and the bounds on the combined residual from the
first part of the proof of Proposition 6.2. -/
def HasPartition {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {X : FilteredNilmanifold G k}
    (I : ShortInterval) (P : ℝ) (band : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ) (a : GridArray)
    (Q δ : ℝ) : Prop :=
  ∃ (T : TranslatedGrids) (_ : GridsAt I P band T)
    (m : ℕ) (D : Fin m → Piece I T B F a),
    (m : ℝ) ≤ Q ∧
    (∀ p : ↑T.labels, ∃! i, p ∈ (D i).labels) ∧
    (∀ i, (D i).labels.Nonempty ∧ ((D i).bound : ℝ) ≤ Q ∧
      ((D i).cover.period : ℝ) ≤ Q ∧
      (((D i).cover.modulus ^ (d * (k + 1)) : ℕ) : ℝ) ≤ Q) ∧
    let residual : GridArray := fun p n => ∑ i, (D i).residual p n
    (∀ C ∈ originalAtoms F, ‖oneGrid I band ν W residual C‖ ≤ δ) ∧
    (∀ b : GridArray,
      (∀ p ∈ band, ∃ C ∈ originalAtoms F, sampleOn (I.divide p) (b p) =
        sampleOn (I.divide p) C) →
      ‖twoGrid I band ν W residual b‖ ≤ δ)

/-- For each prescribed precision the location exceptional set is uniform over
all arrays and has negligible measure. The exponent bounding the partition
and its state data is fixed before prescribing the exceptional measure. -/
def partitionStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (band old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ)
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    LocalScale l t h P X band ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    IntervalRegime l h P X Z a b J V →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
      ∀ E : ℝ, 0 < E → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
        ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
          locationMeasure bad ≤ ENNReal.ofReal (K * Real.exp (-(t i ^ E))) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
          ∀ z ∈ locationRange (Z i) a b, z ∉ bad →
            let I : ShortInterval := ⟨z, V i j z⟩
            let W := previousGridWeight (oldLaw useOld old μ i)
            ∀ x : GridArray,
              (∀ p ∈ band i, ∃ C ∈ originalAtoms F, sampleOn (I.divide p) (x p) =
                sampleOn (I.divide p) C) →
              HasPartition I (P i) (band i) (ν i) W B F x
                (Real.exp (t i ^ C)) (Real.exp (-(t i ^ A)))

end
end LocalUniformity.PartitionSpec
