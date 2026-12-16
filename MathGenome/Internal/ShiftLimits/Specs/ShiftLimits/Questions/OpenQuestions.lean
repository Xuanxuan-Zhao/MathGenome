import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.GrowingTests
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.MaskData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Probability.Distributions.Poisson.Basic

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Matrix NNReal Topology

namespace ShiftLimits.OpenQuestionsSpec

noncomputable section

/-- The dependent observation is recorded in a disjoint union of the target
groups. Conditional on the label, its values lie in just the selected summand. -/
def adaptiveEntropy {G : Type*} [CommGroup G]
    {S : Type*} [Finite S] {J : S → Type*} [∀ s, CommGroup (J s)] [∀ s, Finite (J s)]
    (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (N : ℕ+) (m : ℕ)
    (label : ℕ → S) (φ : ∀ s, (Fin m → G) →* J s) : ℝ := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  exact EntropySpec.conditionalEntropyGivenBits (ProcessSpec.uniformPrefix N : Measure ℕ)
    (fun n => (⟨label n, φ (label n) (GrowingTestsSpec.residueWord q P m n)⟩ : Sigma J)) label

/-- The mean, under a uniform start in `[1,N]`, of the smaller of the
sample-size bound and the log-cardinality of the selected image of `K^m`. -/
def adaptiveImageBound {G : Type*} [CommGroup G]
    {S : Type*} {J : S → Type*} [∀ s, CommGroup (J s)]
    (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (N : ℕ+) (m : ℕ)
    (label : ℕ → S) (φ : ∀ s, (Fin m → G) →* J s) : ℝ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ),
    min (GrowingTestsSpec.logSampleSize N)
      (Real.logb 2 (Nat.card (Set.range
        (fun v : Fin m → GrowingTestsSpec.multiplicativityDefect q P =>
          φ (label n) (fun i => (v i : G))))))) / ((N : ℕ) : ℝ)

universe u v w

/-- Section 46, adaptive observations. -/
def adaptiveObservations : Prop :=
  ∀ (G : Type u) [CommGroup G] [Finite G]
    (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (D : ℝ), 1 ≤ D →
  ∀ (N : ℕ → ℕ+) (m : ℕ → ℕ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ᶠ j in atTop, 1 ≤ m j ∧ (m j : ℝ) ≤ GrowingTestsSpec.logSampleSize (N j) ^ D) →
  ∀ (S : ℕ → Type v) [∀ j, Finite (S j)]
    (label : ∀ j, ℕ → S j)
    (J : ∀ j, S j → Type w) [∀ j s, CommGroup (J j s)] [∀ j s, Finite (J j s)]
    (φ : ∀ j s, (Fin (m j) → G) →* J j s),
    (fun j => EntropySpec.letterEntropyBits
        (ProcessSpec.uniformPrefix (N j) : Measure ℕ) (label j))
      =o[atTop] (fun j => GrowingTestsSpec.logSampleSize (N j)) →
    (fun j => adaptiveEntropy q P (N j) (m j) (label j) (φ j)
        - adaptiveImageBound q P (N j) (m j) (label j) (φ j))
      =o[atTop] (fun j => GrowingTestsSpec.logSampleSize (N j))

/-- Section 46, uniform counts. The deletion tolerance is enforced at a single
cutoff threshold for all the lengths, matrices and radii. -/
def uniformCounts : Prop := by
  classical
  exact
    ∀ D : ℝ, 1 ≤ D → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ N : ℕ+ in atTop,
      ∀ (m k a : ℕ) (A : Matrix (Fin k) (Fin m) (ZMod 2)),
        1 ≤ m → (m : ℝ) ≤ GrowingTestsSpec.logSampleSize N ^ D →
        A.rank = k → a ≤ k →
        ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 (N : ℕ) ∧
          ((N : ℕ) : ℝ) - (E.card : ℝ) ≤ η * (N : ℕ) ∧
          ∀ w : Fin k → ZMod 2,
            ((E.filter fun n => A *ᵥ GrowingTestsSpec.liouvilleBitWord m n ∈
                  GrowingTestsSpec.binaryHammingBall w a).card : ℝ) ≤
              ((N : ℕ) : ℝ) ^ ε *
                max 1 ((N : ℕ) * GrowingTestsSpec.binaryHammingBallFraction k a)

abbrev RankedMarks (l : ℕ) := Fin l → ListsSpec.LengthSequence

/-- One fixed box in time, residue, binary auxiliary reading and ranked marks. -/
structure ArrivalBox (q : ℕ+) (r l : ℕ) where
  time : Set ℝ
  residue : ZMod (q : ℕ)
  auxiliary : Fin r → ZMod 2
  marks : Set (RankedMarks l)

def ArrivalBox.region {q : ℕ+} {r l : ℕ} (box : ArrivalBox q r l) :
    Set (ℝ × ZMod (q : ℕ) × (Fin r → ZMod 2) × RankedMarks l) :=
  box.time ×ˢ ({box.residue} ×ˢ ({box.auxiliary} ×ˢ box.marks))

/-- The half-open time intervals in the boxes can include either endpoint. -/
def IsBoundedHalfOpenTimeInterval (I : Set ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ (I = Set.Ico x y ∨ I = Set.Ioc x y)

def rankedMarkLaw (l : ℕ) : Measure (RankedMarks l) :=
  Measure.infinitePi (fun _ => (ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence))

def centreLaw (k : ℕ) : ProbabilityMeasure (Fin k → ZMod 2) :=
  ⟨uniformOn Set.univ, inferInstance⟩

def arrivalScale (k a : ℕ) : ℝ :=
  (GrowingTestsSpec.binaryHammingBallFraction k a)⁻¹

/-- The unmarked arrival event uses the same centre as every marked test. -/
def isArrival {m k : ℕ} (d : ℕ+) (a : ℕ) (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (I : Set ℝ) (w : Fin k → ZMod 2) (n : ℕ) : Prop :=
  0 < n ∧ (n : ℝ) / arrivalScale k a ∈ I ∧
    A *ᵥ GrowingTestsSpec.liouvilleBitWord m ((d : ℕ) * n) ∈
      GrowingTestsSpec.binaryHammingBall w a

def arrivalCount {m k r l : ℕ} {q : ℕ+} (d : ℕ+) (a : ℕ)
    (A : Matrix (Fin k) (Fin m) (ZMod 2)) (C : Matrix (Fin r) (Fin m) (ZMod 2))
    (h : Fin l → ℤ) (box : ArrivalBox q r l) (w : Fin k → ZMod 2) : ℕ :=
  Set.ncard {n : ℕ | isArrival d a A box.time w n ∧
    (n : ZMod (q : ℕ)) = box.residue ∧
    C *ᵥ GrowingTestsSpec.liouvilleBitWord m ((d : ℕ) * n) = box.auxiliary ∧
    (∀ i, 0 < ((d : ℕ) * n : ℤ) + h i) ∧
    (fun i => ListsSpec.primeFactorLengths ((((d : ℕ) * n : ℤ) + h i).toNat)) ∈ box.marks}

def arrivalMean {q : ℕ+} {r l : ℕ} (box : ArrivalBox q r l) : ℝ≥0 :=
  Real.toNNReal ((volume box.time).toReal * (rankedMarkLaw l box.marks).toReal /
    ((q : ℕ) * (2 : ℝ) ^ r))

def unmarkedLogCount {m k : ℕ} (d : ℕ+) (a : ℕ)
    (A : Matrix (Fin k) (Fin m) (ZMod 2)) (I : Set ℝ) (w : Fin k → ZMod 2) : ℝ :=
  let T : ℝ := (Set.ncard {n : ℕ | isArrival d a A I w n} : ℕ)
  T * Real.log (1 + T)

/-- Section 46, arrivals at a shared random centre. The tail integral
formulation of uniform integrability allows the centre space to vary with `k`. -/
def randomCentreArrivals : Prop :=
  ∀ (D δ₀ : ℝ), 1 ≤ D → 0 ≤ δ₀ → δ₀ < 1 / 2 →
  ∀ (d q : ℕ+) (r l : ℕ) (h : Fin l → ℤ), Function.Injective h →
  ∀ (k m a : ℕ → ℕ)
    (A : ∀ j, Matrix (Fin (k j)) (Fin (m j)) (ZMod 2))
    (C : ∀ j, Matrix (Fin r) (Fin (m j)) (ZMod 2)),
    Tendsto k atTop atTop →
    (∀ j, (m j : ℝ) ≤ (k j : ℝ) ^ D) →
    (∀ j, (a j : ℝ) ≤ δ₀ * k j) →
    (∀ j, (Matrix.fromRows (A j) (C j)).rank = k j + r) →
    (∀ (b : ℕ) (box : Fin b → ArrivalBox q r l),
      (∀ i, IsBoundedHalfOpenTimeInterval (box i).time) →
      (∀ i, rankedMarkLaw l (frontier (box i).marks) = 0) →
      Pairwise (fun i i' => Disjoint (box i).region (box i').region) →
      ProcessSpec.WeakConverges atTop
        (fun j => (centreLaw (k j)).map
          (fun w i => arrivalCount d (a j) (A j) (C j) h (box i) w))
        ⟨Measure.infinitePi (fun i => poissonMeasure (arrivalMean (box i))), inferInstance⟩) ∧
    (∀ I : Set ℝ, Set.OrdConnected I → I ⊆ Set.Ici 0 → BddAbove I →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ j,
        (∫ w in {w | M < unmarkedLogCount d (a j) (A j) I w},
          unmarkedLogCount d (a j) (A j) I w
          ∂(centreLaw (k j) : Measure (Fin (k j) → ZMod 2))) ≤ ε)

private instance finiteMoebiusRange : Finite (Set.range (ArithmeticFunction.moebius : ℕ → ℤ)) :=
  (show (Set.range (ArithmeticFunction.moebius : ℕ → ℤ)).Finite from
    (show ({0, 1, -1} : Set ℤ).Finite by simp).subset (by
      rintro _ ⟨n, rfl⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        ArithmeticFunction.moebius_eq_or n)).to_subtype

/-- Section 46, the conjectured finite-sample entropy of Möbius words. -/
def moebiusEntropy : Prop :=
  ∀ (N : ℕ → ℕ+) (m : ℕ → ℕ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto m atTop atTop →
    (fun j => (m j : ℝ)) =O[atTop] (fun j => GrowingTestsSpec.logSampleSize (N j)) →
    (fun j => GrowingTestsSpec.finiteRangeBlockEntropy ArithmeticFunction.moebius (N j) (m j)
      - min (GrowingTestsSpec.logSampleSize (N j))
          ((6 / Real.pi ^ 2) * m j +
            Specs.ShiftLimits.Questions.MaskData.c * Real.sqrt (m j : ℝ)))
      =o[atTop] (fun j => Real.sqrt (m j : ℝ))

abbrev adaptiveObservationsType := type_of% @adaptiveObservations
abbrev uniformCountsType := type_of% @uniformCounts
abbrev randomCentreArrivalsType := type_of% @randomCentreArrivals
abbrev moebiusEntropyType := type_of% @moebiusEntropy

end

end ShiftLimits.OpenQuestionsSpec
