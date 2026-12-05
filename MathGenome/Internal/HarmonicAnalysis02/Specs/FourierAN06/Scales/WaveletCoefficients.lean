import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MeyerSystem
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic

/-! Wavelet tests, coefficients, and sequence-space norms for AN06-D04-12. -/

noncomputable section

universe u

open MeasureTheory Set
open scoped ENNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open _root_.FourierAN06.Meyer.Spec
  (BinaryType Translation WaveletType HomogeneousIndex InhomogeneousIndex
    EuclideanL2 TensorMultiresolution dyadicSchwartz)

variable {d : ℕ}

/-- The types present at a fixed inhomogeneous level. The all-scaling type occurs at zero. -/
abbrev InhomogeneousLevelType (d j : ℕ) :=
  {ε : BinaryType d // j = 0 ∨ ε ≠ fun _ => false}

def inhomogeneousLevelIndex (j : ℕ) (ε : InhomogeneousLevelType d j)
    (k : Translation d) : InhomogeneousIndex d :=
  if h : ε.val = fun _ => false then .inl k else .inr (j, ⟨ε.val, h⟩, k)

/-- A homogeneous detail wavelet with the normalization of the Meyer basis. -/
def homogeneousWavelet (U : BinaryType d → Schwartz d)
    (i : HomogeneousIndex d) : Schwartz d :=
  dyadicSchwartz i.1 i.2.2 (U i.2.1)

/-- The inhomogeneous basis consists of the same wavelets and the level-zero scaling tests. -/
def inhomogeneousWavelet (U : BinaryType d → Schwartz d) :
    InhomogeneousIndex d → Schwartz d
  | .inl k => dyadicSchwartz 0 k (U fun _ => false)
  | .inr (j, ε, k) => homogeneousWavelet U (j, ε, k)

variable {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
  {V : ℤ → Submodule ℂ (EuclideanL2 d)}

/-- Each homogeneous wavelet is a test in the closed moment subspace. -/
def homogeneousMomentWavelet (h : TensorMultiresolution φ ψ U V)
    (i : HomogeneousIndex d) : momentTests d :=
  ⟨homogeneousWavelet U i, h.affine_moment_cancel i.2.1 i.1 i.2.2⟩

def homogeneousMomentCoefficients (h : TensorMultiresolution φ ψ U V)
    (T : MomentDual d) (i : HomogeneousIndex d) : ℂ :=
  T (homogeneousMomentWavelet h i)

/-- The bilinear pairing with a homogeneous basis test descends to the polynomial quotient. -/
def homogeneousCoefficients (h : TensorMultiresolution φ ψ U V)
    (T : PolynomialQuotient d) (i : HomogeneousIndex d) : ℂ :=
  let L : Tempered.Distribution d →ₗ[ℂ] ℂ :=
    { toFun := fun S => homogeneousMomentCoefficients h (restrict d S) i
      map_add' := by intro S R; simp [homogeneousMomentCoefficients]
      map_smul' := by intro c S; simp [homogeneousMomentCoefficients] }
  (polynomials d).liftQ L (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, rfl⟩
    have hm := (homogeneousMomentWavelet h i).property
    simp only [momentTests, Submodule.mem_iInf] at hm
    exact hm α) T

def inhomogeneousCoefficients (U : BinaryType d → Schwartz d)
    (T : Tempered.Distribution d) (i : InhomogeneousIndex d) : ℂ :=
  T (inhomogeneousWavelet U i)

def homogeneousSlice (a : HomogeneousIndex d → ℂ) (j : ℤ) (ε : WaveletType d)
    (k : Translation d) : ℂ :=
  a (j, ε, k)

def inhomogeneousSlice (a : InhomogeneousIndex d → ℂ) (j : ℕ)
    (ε : InhomogeneousLevelType d j) (k : Translation d) : ℂ :=
  a (inhomogeneousLevelIndex j ε k)

/-- The half-open cube of side length (2^{-j}) at translation (k). -/
def waveletCube (j : ℤ) (k : Translation d) : Set (Euclidean d) :=
  Specs.AN06.Geometry.dyadicBoxValue ((Specs.AN06.Geometry.standardDyadicGridValue d).cube (-j, k))

/-- The step function at one level. Its value on a cube sums the magnitudes of all its types. -/
def coefficientStep {ε : Type*} [Fintype ε] (j : ℤ) (a : ε → Translation d → ℂ)
    (x : Euclidean d) : ℝ≥0∞ :=
  ∑' k, (waveletCube j k).indicator
    (fun _ => dyadicWeight ((d : ℝ) / 2) j * ∑ e, ‖a e k‖ₑ) x

def homogeneousCoefficientStep (a : HomogeneousIndex d → ℂ) (j : ℤ) :
    Euclidean d → ℝ≥0∞ :=
  coefficientStep j (homogeneousSlice a j)

def inhomogeneousCoefficientStep (a : InhomogeneousIndex d → ℂ) (j : ℕ) :
    Euclidean d → ℝ≥0∞ :=
  coefficientStep j (inhomogeneousSlice a j)

/-- The extended counting-measure norm for finite positive exponents. -/
def coefficientSequenceNorm {ι : Type*} (p : ℝ≥0∞) (a : ι → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' i, a i ^ p.toReal) ^ p.toReal⁻¹

def coefficientBesovExpression {ι : Type*} (level : ι → ℤ) (s : ℝ) (p q : ℝ≥0∞)
    (u : ι → Euclidean d → ℝ≥0∞) : ℝ≥0∞ :=
  coefficientSequenceNorm q (fun j => dyadicWeight s (level j) * eLpNorm (u j) p volume)

def coefficientTriebelLizorkinExpression {ι : Type*} (level : ι → ℤ) (s : ℝ)
    (p q : ℝ≥0∞) (u : ι → Euclidean d → ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun x => coefficientSequenceNorm q (fun j => dyadicWeight s (level j) * u j x)) p volume

def homogeneousBesovCoefficientNorm (s : ℝ) (p q : ℝ≥0∞)
    (a : HomogeneousIndex d → ℂ) : ℝ≥0∞ :=
  coefficientBesovExpression id s p q (homogeneousCoefficientStep a)

def inhomogeneousBesovCoefficientNorm (s : ℝ) (p q : ℝ≥0∞)
    (a : InhomogeneousIndex d → ℂ) : ℝ≥0∞ :=
  coefficientBesovExpression (fun j : ℕ => (j : ℤ)) s p q (inhomogeneousCoefficientStep a)

def homogeneousTriebelLizorkinCoefficientNorm (s : ℝ) (p q : ℝ≥0∞)
    (a : HomogeneousIndex d → ℂ) : ℝ≥0∞ :=
  coefficientTriebelLizorkinExpression id s p q (homogeneousCoefficientStep a)

def inhomogeneousTriebelLizorkinCoefficientNorm (s : ℝ) (p q : ℝ≥0∞)
    (a : InhomogeneousIndex d → ℂ) : ℝ≥0∞ :=
  coefficientTriebelLizorkinExpression (fun j : ℕ => (j : ℤ)) s p q
    (inhomogeneousCoefficientStep a)

/-- The Besov formula with a single counting-measure norm over types and translations. -/
def besovArrayExpression {ι : Type*} {ε : ι → Type*} (level : ι → ℤ) (s : ℝ)
    (p q : ℝ≥0∞) (a : (j : ι) → ε j → Translation d → ℂ) : ℝ≥0∞ :=
  coefficientSequenceNorm q fun j =>
    dyadicWeight (s + (d : ℝ) / 2 - (d : ℝ) / p.toReal) (level j) *
      coefficientSequenceNorm p (fun i : ε j × Translation d => ‖a j i.1 i.2‖ₑ)

def homogeneousBesovArrayNorm (s : ℝ) (p q : ℝ≥0∞)
    (a : HomogeneousIndex d → ℂ) : ℝ≥0∞ :=
  besovArrayExpression id s p q (homogeneousSlice a)

def inhomogeneousBesovArrayNorm (s : ℝ) (p q : ℝ≥0∞)
    (a : InhomogeneousIndex d → ℂ) : ℝ≥0∞ :=
  besovArrayExpression (fun j : ℕ => (j : ℤ)) s p q (inhomogeneousSlice a)

def inhomogeneousLevelIndexInjectiveType : Prop :=
  ∀ {d j : ℕ}, Function.Injective
    (fun i : InhomogeneousLevelType d j × Translation d => inhomogeneousLevelIndex j i.1 i.2)

def homogeneousWaveletRealType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, TensorMultiresolution φ ψ U V →
    ∀ i x, (homogeneousWavelet U i x).im = 0

def inhomogeneousWaveletRealType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, TensorMultiresolution φ ψ U V →
    ∀ i x, (inhomogeneousWavelet U i x).im = 0

def homogeneousCoefficientsMkType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (h : TensorMultiresolution φ ψ U V)
    (T : Tempered.Distribution d) (i : HomogeneousIndex d),
    homogeneousCoefficients h (Submodule.Quotient.mk T : PolynomialQuotient d) i =
      T (homogeneousWavelet U i)

def memWaveletCubeType : Prop :=
  ∀ {d : ℕ} (j : ℤ) (k : Translation d) (x : Euclidean d),
    x ∈ waveletCube j k ↔ ∀ i,
      (2 : ℝ) ^ (-j) * (k i : ℝ) ≤ x i ∧ x i < (2 : ℝ) ^ (-j) * ((k i : ℝ) + 1)

def measurableSetWaveletCubeType : Prop :=
  ∀ {d : ℕ} (j : ℤ) (k : Translation d), MeasurableSet (waveletCube j k)

def waveletCubePartitionType : Prop :=
  ∀ {d : ℕ} (j : ℤ) (x : Euclidean d), ∃! k : Translation d, x ∈ waveletCube j k

def waveletCubeVolumeType : Prop :=
  ∀ {d : ℕ} (j : ℤ) (k : Translation d),
    volume (waveletCube j k) = dyadicWeight (-(d : ℝ)) j

def coefficientStepApplyType : Prop :=
  ∀ {d : ℕ} {ε : Type u} [Fintype ε] (j : ℤ) (a : ε → Translation d → ℂ)
    {k : Translation d} {x : Euclidean d}, x ∈ waveletCube j k →
    coefficientStep j a x = dyadicWeight ((d : ℝ) / 2) j * ∑ e, ‖a e k‖ₑ

def coefficientStepMeasurableType : Prop :=
  ∀ {d : ℕ} {ε : Type u} [Fintype ε] (j : ℤ) (a : ε → Translation d → ℂ),
    Measurable (coefficientStep j a)

def coefficientSequenceNormEqCountType : Prop :=
  ∀ {ι : Type u} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : ℝ≥0∞) (a : ι → ℝ≥0∞), p ≠ 0 → p < ∞ →
    coefficientSequenceNorm p a = eLpNorm a p Measure.count

def coefficientStepLpType : Prop :=
  ∀ {d : ℕ} {ε : Type u} [Fintype ε] (j : ℤ) (a : ε → Translation d → ℂ)
    (p : ℝ≥0∞), p ≠ 0 → p < ∞ →
    eLpNorm (coefficientStep j a) p volume =
      dyadicWeight ((d : ℝ) / 2 - (d : ℝ) / p.toReal) j *
        coefficientSequenceNorm p (fun k => ∑ e, ‖a e k‖ₑ)

def homogeneousBesovArrayComparisonType : Prop :=
  ∀ {d : ℕ} (s : ℝ) (p q : ℝ≥0∞), 1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
    ∀ a : HomogeneousIndex d → ℂ,
      homogeneousBesovArrayNorm s p q a ≤ homogeneousBesovCoefficientNorm s p q a ∧
      homogeneousBesovCoefficientNorm s p q a ≤ (2 : ℝ≥0∞) ^ d * homogeneousBesovArrayNorm s p q a

def inhomogeneousBesovArrayComparisonType : Prop :=
  ∀ {d : ℕ} (s : ℝ) (p q : ℝ≥0∞), 1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
    ∀ a : InhomogeneousIndex d → ℂ,
      inhomogeneousBesovArrayNorm s p q a ≤ inhomogeneousBesovCoefficientNorm s p q a ∧
      inhomogeneousBesovCoefficientNorm s p q a ≤ (2 : ℝ≥0∞) ^ d * inhomogeneousBesovArrayNorm s p q a

abbrev inhomogeneousLevelTypeSignature := type_of% (@InhomogeneousLevelType)
abbrev inhomogeneousLevelIndexSignature := type_of% (@inhomogeneousLevelIndex)
abbrev homogeneousWaveletSignature := type_of% (@homogeneousWavelet)
abbrev inhomogeneousWaveletSignature := type_of% (@inhomogeneousWavelet)
abbrev homogeneousMomentWaveletSignature := type_of% (@homogeneousMomentWavelet)
abbrev homogeneousMomentCoefficientsSignature := type_of% (@homogeneousMomentCoefficients)
abbrev homogeneousCoefficientsSignature := type_of% (@homogeneousCoefficients)
abbrev inhomogeneousCoefficientsSignature := type_of% (@inhomogeneousCoefficients)
abbrev homogeneousSliceSignature := type_of% (@homogeneousSlice)
abbrev inhomogeneousSliceSignature := type_of% (@inhomogeneousSlice)
abbrev waveletCubeSignature := type_of% (@waveletCube)
abbrev coefficientStepSignature := type_of% (@coefficientStep)
abbrev homogeneousCoefficientStepSignature := type_of% (@homogeneousCoefficientStep)
abbrev inhomogeneousCoefficientStepSignature := type_of% (@inhomogeneousCoefficientStep)
abbrev coefficientSequenceNormSignature := type_of% (@coefficientSequenceNorm)
abbrev coefficientBesovExpressionSignature := type_of% (@coefficientBesovExpression)
abbrev coefficientTriebelLizorkinExpressionSignature := type_of% (@coefficientTriebelLizorkinExpression)
abbrev homogeneousBesovCoefficientNormSignature := type_of% (@homogeneousBesovCoefficientNorm)
abbrev inhomogeneousBesovCoefficientNormSignature := type_of% (@inhomogeneousBesovCoefficientNorm)
abbrev homogeneousTriebelLizorkinCoefficientNormSignature := type_of% (@homogeneousTriebelLizorkinCoefficientNorm)
abbrev inhomogeneousTriebelLizorkinCoefficientNormSignature := type_of% (@inhomogeneousTriebelLizorkinCoefficientNorm)
abbrev besovArrayExpressionSignature := type_of% (@besovArrayExpression)
abbrev homogeneousBesovArrayNormSignature := type_of% (@homogeneousBesovArrayNorm)
abbrev inhomogeneousBesovArrayNormSignature := type_of% (@inhomogeneousBesovArrayNorm)

end Specs.FourierAN06.Scales
