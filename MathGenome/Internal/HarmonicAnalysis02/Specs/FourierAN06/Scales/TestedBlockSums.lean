import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms

/-! Tested sums of frequency-localized (L^p) coordinates. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

variable {d : ℕ}

/-- The called-for Fourier support is expressed by annihilation of tests with disjoint support. -/
def FourierSupported (T : Tempered.Distribution d) (K : Set (Euclidean d)) : Prop :=
  ∀ φ : Schwartz d, Disjoint (tsupport φ) K → Tempered.fourier d T φ = 0

/-- Closed frequency band at level `j`. -/
def dyadicBand (c C : ℝ) (j : ℤ) : Set (Euclidean d) :=
  {ξ | c * (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C * (2 : ℝ) ^ j}

/-- The zeroth inhomogeneous band is a ball. -/
def inhomogeneousBand (R c C : ℝ) : ℕ → Set (Euclidean d)
  | 0 => Metric.closedBall 0 R
  | j + 1 => dyadicBand c C ((j : ℤ) + 1)

/-- Transpose of a multiplier under the complex-bilinear distribution pairing. -/
def transposeBlock (b : CompactSymbol d) (v : Schwartz d) : Schwartz d :=
  schwartzFourier d
    (SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) ((schwartzFourier d).symm v))

/-- A finite supremum of ordinary Schwartz seminorms. -/
def testSeminorm (A : Finset (ℕ × ℕ)) : Seminorm ℂ (Schwartz d) :=
  A.sup (schwartzSeminormFamily ℂ (Euclidean d) ℂ)

abbrev fourierSupportedType := type_of% (@FourierSupported)
abbrev dyadicBandType := type_of% (@dyadicBand)
abbrev inhomogeneousBandType := type_of% (@inhomogeneousBand)
abbrev transposeBlockType := type_of% (@transposeBlock)

/-- There is one fixed annular auxiliary symbol, with a plateau around the closed band. -/
def existsAuxiliaryAnnularType : Prop :=
  ∀ (d : ℕ) (_hd : 1 ≤ d) (c C : ℝ), 0 < c → c ≤ C →
    ∃ (b : AnnularSymbol d) (U : Set (Euclidean d)), IsOpen U ∧
      dyadicBand c C 0 ⊆ U ∧ Set.EqOn (b : Euclidean d → ℂ) (fun _ => 1) U

def annularTransposeDecayType : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) (b : AnnularSymbol d) (q : ℝ≥0∞) (N : ℕ),
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      (∀ (v : Schwartz d) (j : ℤ), 0 ≤ j →
        ‖(transposeBlock (b.toCompactSymbol.dyadicDilate j) v).toLp q volume‖ ≤
          (D * ((1 / 2 : ℝ) ^ N) ^ j.natAbs) * testSeminorm A v) ∧
      (∀ (v : momentTests d) (j : ℤ), j ≤ 0 →
        ‖(transposeBlock (b.toCompactSymbol.dyadicDilate j) v).toLp q volume‖ ≤
          (D * ((1 / 2 : ℝ) ^ N) ^ j.natAbs) * testSeminorm A (v : Schwartz d))

def inhomogeneousTestedSumType : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)] (s R c C : ℝ),
    0 ≤ R → 0 < c → c ≤ C →
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (u : ℕ → Lp ℂ p (volume : Measure (Euclidean d))) (M : ℝ),
        0 ≤ M →
        (∀ j, FourierSupported (Tempered.regularLp (u j)) (inhomogeneousBand R c C j)) →
        (∀ j : ℕ, (2 : ℝ) ^ ((j : ℝ) * s) * ‖u j‖ ≤ M) →
        ∃ T : Tempered.Distribution d,
          (∀ v : Schwartz d,
            HasSum (fun j => Tempered.regularLp (u j) v) (T v) ∧
            Summable (fun j => ‖Tempered.regularLp (u j) v‖) ∧
            (∑' j, ‖Tempered.regularLp (u j) v‖) ≤ (D * M) * testSeminorm A v) ∧
          (∀ b : CompactSymbol d,
            ∃ h : {j | ¬ Disjoint (tsupport (b : Euclidean d → ℂ))
                (inhomogeneousBand R c C j)}.Finite,
              block b T = ∑ j ∈ h.toFinset, block b (Tempered.regularLp (u j)))

def homogeneousTestedSumType : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)] (s c C : ℝ),
    0 < c → c ≤ C →
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (u : ℤ → Lp ℂ p (volume : Measure (Euclidean d))) (M : ℝ),
        0 ≤ M →
        (∀ j, FourierSupported (Tempered.regularLp (u j)) (dyadicBand c C j)) →
        (∀ j : ℤ, (2 : ℝ) ^ ((j : ℝ) * s) * ‖u j‖ ≤ M) →
        ∃ T : MomentDual d,
          (∀ v : momentTests d,
            HasSum (fun j => Tempered.regularLp (u j) (v : Schwartz d)) (T v) ∧
            Summable (fun j => ‖Tempered.regularLp (u j) (v : Schwartz d)‖) ∧
            (∑' j, ‖Tempered.regularLp (u j) (v : Schwartz d)‖) ≤
              (D * M) * testSeminorm A (v : Schwartz d)) ∧
          (∀ b : AnnularSymbol d,
            ∃ h : {j | ¬ Disjoint (tsupport (b : Euclidean d → ℂ)) (dyadicBand c C j)}.Finite,
              ∀ v : Schwartz d, ∃ hv : transposeBlock b.toCompactSymbol v ∈ momentTests d,
                T ⟨transposeBlock b.toCompactSymbol v, hv⟩ =
                  ∑ j ∈ h.toFinset, block b.toCompactSymbol (Tempered.regularLp (u j)) v)


def fourierSupportedIffCompactTestsType : Prop :=
  ∀ {d : ℕ} (T : Tempered.Distribution d) (K : Set (Euclidean d)),
    FourierSupported T K ↔
      ∀ v : Schwartz d, HasCompactSupport (v : Euclidean d → ℂ) →
        Disjoint (tsupport v) K → Tempered.fourier d T v = 0

def isClosedSetOfFourierSupportedType : Prop :=
  ∀ {d : ℕ} (K : Set (Euclidean d)),
    IsClosed {T : Tempered.Distribution d | FourierSupported T K}

/-- The inherited distributional action is bounded by either finite inhomogeneous norm. -/
def inhomogeneousTestBoundType : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (s : ℝ)
    (r : InhomogeneousResolution d),
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (T : Tempered.Distribution d) (v : Schwartz d),
        (inhomogeneousBesovNorm r s p q T < ∞ →
          ‖T v‖ ≤ (D * (inhomogeneousBesovNorm r s p q T).toReal) * testSeminorm A v) ∧
        (p < ∞ → inhomogeneousTriebelLizorkinNorm r s p q T < ∞ →
          ‖T v‖ ≤ (D * (inhomogeneousTriebelLizorkinNorm r s p q T).toReal) * testSeminorm A v)

/-- The action on moment tests is bounded by either finite homogeneous norm of the class. -/
def homogeneousTestBoundType : Prop :=
  ∀ {d : ℕ} (_hd : 1 ≤ d) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (s : ℝ)
    (r : HomogeneousResolution d),
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (T : Tempered.Distribution d) (v : momentTests d),
        let f : PolynomialQuotient d := Submodule.Quotient.mk T
        (homogeneousBesovNorm r s p q f < ∞ →
          ‖T (v : Schwartz d)‖ ≤ (D * (homogeneousBesovNorm r s p q f).toReal) *
            testSeminorm A (v : Schwartz d)) ∧
        (p < ∞ → homogeneousTriebelLizorkinNorm r s p q f < ∞ →
          ‖T (v : Schwartz d)‖ ≤ (D * (homogeneousTriebelLizorkinNorm r s p q f).toReal) *
            testSeminorm A (v : Schwartz d))

end

end Specs.FourierAN06.Scales
