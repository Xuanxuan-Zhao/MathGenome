import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpWeight
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sel
import Mathlib.Topology.MetricSpace.Lipschitz

open Filter MeasureTheory
open scoped BigOperators Asymptotics NNReal

namespace LocalUniformity.SpSeparatedSpec

noncomputable section

/-- A global extension of the smooth factor with slope measured on the comparison
scale. For an atom on a divided interval, the slope comes from that interval's
length, independently of the length of any subsequent overlap. -/
def IsMaskedTest.{u, v} (D k : ℕ) (Q ell : ℝ) (A : IntegerSequence) : Prop :=
  ∃ (m : ℝ → ℂ) (v f : IntegerSequence) (K : ℝ≥0) (r : ℕ),
    (∀ x, ‖m x‖ ≤ 1) ∧ LipschitzWith K m ∧ (K : ℝ) * ell ≤ Q ∧
    SpecdefSpec.IsPeriodicMask Q v ∧ SpecdefSpec.IsTerminalNilsequence.{u, v} D k r Q f ∧
    ∀ n : ℤ, A n = m (n : ℝ) * v n * f n

def conjugateIf (c : Bool) (z : ℂ) : ℂ :=
  if c then conjugate z else z

/-- Include both individual tests and pair products with independent conjugations. -/
def IsTest.{u, v} (D k : ℕ) (Q ell : ℝ) (A : IntegerSequence) : Prop :=
  (∃ B, IsMaskedTest.{u, v} D k Q ell B ∧ ∃ c, ∀ n, A n = conjugateIf c (B n)) ∨
  (∃ B C, IsMaskedTest.{u, v} D k Q ell B ∧ IsMaskedTest.{u, v} D k Q ell C ∧
    ∃ b c, ∀ n, A n = conjugateIf b (B n) * conjugateIf c (C n))

/-- The supremum is taken after restriction to the individual integer samples.
Tests are global, so the end points of the integration window affect this
supremum only through its set of integer samples. -/
def correlation.{u, v} (D k : ℕ) (Q ell : ℝ) (W : ℕ → ℝ) (S : Finset ℤ) : ℝ :=
  ⨆ A : {A : IntegerSequence // IsTest.{u, v} D k Q ell A},
    ‖∑ n ∈ S, ((SpecdefSpec.intervalWeight W n - 1 : ℝ) : ℂ) * A.val n‖

def separatedCorrelation.{u, v} (D k : ℕ) (Q ell : ℝ) (W : ℕ → ℝ) (I : ShortInterval) : ℝ :=
  ⨆ J : {J : ShortInterval // J.points ⊆ I.points},
    correlation.{u, v} D k Q ell W J.val.integers

/-- The long location mean with the real-length normalization. All estimates
hold uniformly over the entire indicated length range. -/
def locationMeanStatement.{w, u, v} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P : ι → ℝ) (ν : ι → ℕ → ℝ)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)) (R : ι → ShortInterval),
    Tendsto X l atTop → SpecdefSpec.IsTerminalWeightData l a b B s second X P ν →
    SpWeightSpec.IsLongInterval l X R →
    ∀ (D k : ℕ) (F ellLo ellHi : ℝ), 0 < F → 0 < ellLo → ellLo ≤ ellHi →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      ∀ ell : ℝ, SpScaleSpec.L (X i) ^ ellLo ≤ ell → ell ≤ SpScaleSpec.L (X i) ^ ellHi →
      ∀ W ∈ ({SpecdefSpec.terminalWeight (X i) (P i) (ν i) s b B second,
        SpecdefSpec.intermediateWeight (X i) (P i) (ν i) s second} : Set (ℕ → ℝ)),
      let Q := SpScaleSpec.spectralEnvelope F (X i)
      (∫ x in (R i).v..((R i).v + (R i).length),
          correlation.{u, v} D k Q ell W (ShortInterval.mk x ell).integers / ell) /
        (R i).length ≤ C * Real.exp (-(SpScaleSpec.tStar (X i) ^ A))

/-- Boundedly many left endpoints in every interval of the comparison length.
Indices are counted with multiplicity. -/
def IsSeparated {m : ℕ} (R : ShortInterval) (ell H : ℝ) (M : ℕ)
    (I : Fin m → ShortInterval) : Prop :=
  (∀ j, (I j).v ∈ Set.Icc R.v (R.v + R.length) ∧
    0 ≤ (I j).length ∧ (I j).length ≤ H * ell) ∧
  ∀ x : ℝ, ((Finset.univ.filter fun j => (I j).v ∈ Set.Ioc x (x + ell))).card ≤ M

def separatedStatement.{w, u, v} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P : ι → ℝ) (ν : ι → ℕ → ℝ)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)) (R : ι → ShortInterval),
    Tendsto X l atTop → SpecdefSpec.IsTerminalWeightData l a b B s second X P ν →
    SpWeightSpec.IsLongInterval l X R →
    ∀ (D k M : ℕ) (H F ellLo ellHi : ℝ), 0 < H → 0 < F → 0 < ellLo → ellLo ≤ ellHi →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      ∀ ell : ℝ, SpScaleSpec.L (X i) ^ ellLo ≤ ell → ell ≤ SpScaleSpec.L (X i) ^ ellHi →
      ∀ (m : ℕ) (I : Fin m → ShortInterval), IsSeparated (R i) ell H M I →
      ∀ W ∈ ({SpecdefSpec.terminalWeight (X i) (P i) (ν i) s b B second,
        SpecdefSpec.intermediateWeight (X i) (P i) (ν i) s second} : Set (ℕ → ℝ)),
      (∑ j, separatedCorrelation.{u, v} D k (SpScaleSpec.spectralEnvelope F (X i)) ell W (I j)) /
        (R i).length ≤ C * Real.exp (-(SpScaleSpec.tStar (X i) ^ A))

/-- Transport an atom from its own interval to any subset of its original samples.
The allowed slope is enlarged by the ratio of the comparison and original lengths. -/
def restrictionStatement.{u, v} : Prop :=
  ∀ (D k r : ℕ) (Q ell : ℝ) (I : ShortInterval) (A : IntegerSequence),
    0 < ell → SpecdefSpec.IsTerminalAtom.{u, v} D k r Q I A →
    ∃ A', IsMaskedTest.{u, v} D k (max Q (Q * ell / I.length)) ell A' ∧
      ∀ n ∈ I.integers, A' n = A n

end

end LocalUniformity.SpSeparatedSpec
