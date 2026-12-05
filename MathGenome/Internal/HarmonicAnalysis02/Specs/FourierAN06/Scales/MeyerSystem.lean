import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MeyerOnLine
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MomentTests

/-! The finite-dimensional Meyer multiresolution, AN06-D04-11. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace FourierAN06.Meyer.Spec

open _root_.Specs.AN06.Fourier

abbrev EuclideanL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclidean d))

abbrev Translation (d : ℕ) := Fin d → ℤ

abbrev BinaryType (d : ℕ) := Fin d → Bool

abbrev WaveletType (d : ℕ) := {ε : BinaryType d // ε ≠ fun _ => false}

abbrev HomogeneousIndex (d : ℕ) := ℤ × (WaveletType d × Translation d)

abbrev InhomogeneousIndex (d : ℕ) :=
  Translation d ⊕ (ℕ × (WaveletType d × Translation d))

/-- The choice of one-dimensional scaling function or wavelet in a tensor coordinate. -/
def select (φ ψ : SchwartzMap ℝ ℂ) : Bool → SchwartzMap ℝ ℂ
  | false => φ
  | true => ψ

/-- The translation vector with the indicated integer coordinates. -/
def translationVector {d : ℕ} (k : Translation d) : Euclidean d :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

def dyadicSchwartzType : Type :=
  ∀ {d : ℕ}, ℤ → Translation d → Schwartz d → Schwartz d

/-- The normalized affine action on Euclidean Schwartz functions. -/
def dyadicSchwartz : dyadicSchwartzType :=
  fun {d} j k u =>
    let a : ℝ := (2 : ℝ) ^ j
    ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearEquiv.smulOfNeZero ℝ (Euclidean d) a (by dsimp [a]; positivity)).toContinuousLinearEquiv
        (u.compSubConstCLM ℂ (translationVector k))

def dyadicSchwartzApply : Prop :=
  ∀ {d : ℕ} (j : ℤ) (k : Translation d) (u : Schwartz d) (x : Euclidean d),
    dyadicSchwartz j k u x =
      ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) •
        u (((2 : ℝ) ^ j) • x - translationVector k)

/-- The orthogonal detail subspace between two consecutive scaling spaces. -/
def tensorDetail {d : ℕ} (V : ℤ → Submodule ℂ (EuclideanL2 d)) (j : ℤ) :
    Submodule ℂ (EuclideanL2 d) :=
  V (j + 1) ⊓ (V j)ᗮ

/-- The tensor generators, scaling spaces, and both bases at a fixed dimension. -/
structure TensorMultiresolution {d : ℕ} (φ ψ : SchwartzMap ℝ ℂ)
    (U : BinaryType d → Schwartz d) (V : ℤ → Submodule ℂ (EuclideanL2 d)) : Prop where
  tensor_apply : ∀ ε x, U ε x = ∏ i : Fin d, select φ ψ (ε i) (x i)
  tensor_real : ∀ ε x, (U ε x).im = 0
  closed_levels : ∀ j, IsClosed (V j : Set (EuclideanL2 d))
  increasing : Monotone V
  dense_union : Dense (⋃ j : ℤ, (V j : Set (EuclideanL2 d)))
  zero_intersection : (⨅ j : ℤ, V j) = ⊥
  scaling_basis : ∀ j, ∃ B : HilbertBasis (Translation d) ℂ (V j),
    ∀ k, (B k : EuclideanL2 d) = (dyadicSchwartz j k (U fun _ => false)).toLp 2
  detail_basis : ∀ j, ∃ B : HilbertBasis (WaveletType d × Translation d) ℂ (tensorDetail V j),
    ∀ ε k, (B (ε, k) : EuclideanL2 d) = (dyadicSchwartz j k (U ε)).toLp 2
  homogeneous_basis : ∃ B : HilbertBasis (HomogeneousIndex d) ℂ (EuclideanL2 d),
    ∀ j ε k, B (j, ε, k) = (dyadicSchwartz j k (U ε)).toLp 2
  inhomogeneous_basis : ∃ B : HilbertBasis (InhomogeneousIndex d) ℂ (EuclideanL2 d),
    (∀ k, B (.inl k) = (dyadicSchwartz 0 k (U fun _ => false)).toLp 2) ∧
    (∀ (j : ℕ) ε k, B (.inr (j, ε, k)) = (dyadicSchwartz j k (U ε)).toLp 2)
  annular_support : ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ ∀ ε : WaveletType d,
    tsupport ((𝓕 (U ε) : Schwartz d).toFun) ⊆ {ξ | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R}
  moment_cancel : ∀ ε : WaveletType d, U ε ∈ _root_.Specs.FourierAN06.Scales.momentTests d
  affine_moment_cancel : ∀ (ε : WaveletType d) j k,
    dyadicSchwartz j k (U ε) ∈ _root_.Specs.FourierAN06.Scales.momentTests d

/-- A single pair of line generators yields the Meyer systems in all positive dimensions. -/
def existsMeyerSystem : Prop :=
  ∃ (φ ψ : SchwartzMap ℝ ℂ) (V₁ : ℤ → Submodule ℂ AN06.Wavelets.L2),
    LineMultiresolution φ ψ V₁ ∧
    ∀ (d : ℕ), 0 < d →
      ∃ (U : BinaryType d → Schwartz d) (V : ℤ → Submodule ℂ (EuclideanL2 d)),
        TensorMultiresolution φ ψ U V

end FourierAN06.Meyer.Spec
