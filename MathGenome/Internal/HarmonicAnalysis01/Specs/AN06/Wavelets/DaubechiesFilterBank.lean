import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesSpaces

/-! The complementary filter and level-zero detail of the four-coefficient system. -/

noncomputable section

open MeasureTheory Set
open _root_.AN06.Wavelets (L2)
open scoped ComplexInnerProductSpace

namespace Specs.AN06.Wavelets.Daubechies

/-- Reflection with alternating signs of the four low-pass coefficients. -/
def highPassCoefficient (k : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (3 - (k : ℕ)) * lowPassCoefficient k.rev

def highPassCoefficientType := Fin 4 → ℝ

def wavelet (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ k : Fin 4, highPassCoefficient k * φ (2 * x - (k : ℕ))

def waveletType := (ℝ → ℝ) → ℝ → ℝ

theorem wavelet_continuous {φ : ℝ → ℝ} (h : Continuous φ) : Continuous (wavelet φ) := by
  unfold wavelet
  fun_prop

theorem wavelet_support {φ : ℝ → ℝ}
    (h : Function.support φ ⊆ Icc 0 3) : Function.support (wavelet φ) ⊆ Icc 0 3 := by
  intro x hx
  by_contra hnot
  apply hx
  have hz (k : Fin 4) : φ (2 * x - (k : ℕ)) = 0 := by
    apply Function.notMem_support.mp
    intro hk
    have hm := h hk
    have hkn : (k : ℕ) ≤ 3 := by omega
    have hkr : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hkn
    exact hnot ⟨by linarith [hm.1, Nat.cast_nonneg (α := ℝ) k.val], by linarith [hm.2]⟩
  simp [wavelet, hz]

/-- The real representative defines a class in the common complex Lebesgue L². -/
def waveletL2 (φ : ℝ → ℝ) (h : IsScalingFunction φ) : L2 :=
  MemLp.toLp (fun x => (wavelet φ x : ℂ)) (by
    apply (Complex.continuous_ofReal.comp (wavelet_continuous h.1)).memLp_of_hasCompactSupport
    have hs : Function.support (fun x => (wavelet φ x : ℂ)) ⊆ Icc (0 : ℝ) 3 := by
      intro x hx
      apply wavelet_support h.2.1
      exact fun hz => hx (by simp [hz])
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc))

def waveletL2Type := ∀ φ : ℝ → ℝ, IsScalingFunction φ → L2

/-- The two rows of the filter matrix, in the standard Euclidean norm. -/
def filterRow (t : ℝ) (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  let m : ℝ → ℂ := ![m₀, m₁] i
  WithLp.toLp 2 ![m t, m (t + 1 / 2)]

def filterRowType := ℝ → Fin 2 → EuclideanSpace ℂ (Fin 2)

def highPassPolynomialType : Prop :=
  ∀ t : ℝ, m₁ t = ∑ k : Fin 4, (highPassCoefficient k : ℂ) * phase ((k : ℕ) * t)

def filterRowsBasisType : Prop :=
  ∀ t : ℝ, ∃ b : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)),
    ∀ i : Fin 2, b i = filterRow t i

def waveletPropertiesType : Prop :=
  ∀ (φ : ℝ → ℝ), IsScalingFunction φ →
    Continuous (wavelet φ) ∧ Function.support (wavelet φ) ⊆ Icc 0 3 ∧
    ∀ t : ℝ, transform (wavelet φ) (2 * t) = m₁ t * transform φ t

def waveletMomentsType : Prop :=
  ∀ (φ : ℝ → ℝ), IsScalingFunction φ →
    Integrable (wavelet φ) ∧ Integrable (fun x => x * wavelet φ x) ∧
    (∫ x, wavelet φ x) = 0 ∧ (∫ x, x * wavelet φ x) = 0

def combinedTranslateBasisType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ),
    ∃ b : HilbertBasis (Sum ℤ ℤ) ℂ (scalingSpace φ h 1),
      (∀ k : ℤ, ((b (Sum.inl k) : scalingSpace φ h 1) : L2) =
        _root_.AN06.Wavelets.Specs.dyadicTranslate 0 k (scalingL2 φ h)) ∧
      (∀ k : ℤ, ((b (Sum.inr k) : scalingSpace φ h 1) : L2) =
        _root_.AN06.Wavelets.Specs.dyadicTranslate 0 k (waveletL2 φ h))

def waveletBasisType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ),
    _root_.AN06.Wavelets.Specs.IsWavelet (scalingSpace φ h) (waveletL2 φ h)

end Specs.AN06.Wavelets.Daubechies
