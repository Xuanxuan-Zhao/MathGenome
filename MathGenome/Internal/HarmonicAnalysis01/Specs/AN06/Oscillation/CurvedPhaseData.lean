import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Shared objects for the curved graph patch in AN-06, Lemma 5.4 and Theorem 5.5. -/

open MeasureTheory Set
open scoped ENNReal

namespace Specs.AN06.Oscillation

noncomputable section

open Specs.AN06.Fourier

variable {d : ℕ}

def hessianType : Type := ∀ {d : ℕ}, Set (Euclidean d) → (Euclidean d → ℝ) →
  Euclidean d → Euclidean d →ₗ[ℝ] Euclidean d →ₗ[ℝ] ℝ

/-- The second real Fréchet derivative on the patch, in bilinear form. -/
def hessian : hessianType := fun U φ => bilinearIteratedFDerivWithinTwo ℝ φ U

def hasDefiniteHessianType : Type := ∀ {d : ℕ},
  Set (Euclidean d) → (Euclidean d → ℝ) → ℝ → Prop

/-- The sign is common to every point and direction on the patch. -/
def HasDefiniteHessian : hasDefiniteHessianType := fun U φ c =>
  0 < c ∧
    ((∀ ξ ∈ U, ∀ w, c * ‖w‖ ^ 2 ≤ hessian U φ ξ w w) ∨
      (∀ ξ ∈ U, ∀ w, c * ‖w‖ ^ 2 ≤ -hessian U φ ξ w w))

def curvedPhaseType : Type := ∀ {d : ℕ}, Set (Euclidean d) → (Euclidean d → ℝ) → Prop

def CurvedPhase : curvedPhaseType := fun {d} U φ =>
  0 < d ∧ IsOpen U ∧ Convex ℝ U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ U ∧
    ∃ c, HasDefiniteHessian U φ c

def smoothCompactAmplitudeType : Type := ∀ {d : ℕ},
  Set (Euclidean d) → (Euclidean d → ℂ) → Prop

/-- A complex smooth compactly supported amplitude on the patch, extended by zero. -/
def SmoothCompactAmplitude : smoothCompactAmplitudeType := fun U a =>
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a U ∧ HasCompactSupport a ∧ tsupport a ⊆ U

def translatedPhaseType : Type := ∀ {d : ℕ}, (Euclidean d → ℝ) →
  Euclidean d → Euclidean d → ℝ

def translatedPhase : translatedPhaseType := fun φ v ξ => φ ξ + dot v ξ

def translatedGradientType : Type := ∀ {d : ℕ}, Set (Euclidean d) →
  (Euclidean d → ℝ) → Euclidean d → Euclidean d → Euclidean d

def translatedGradient : translatedGradientType := fun U φ v ξ => gradientWithin φ U ξ + v

def oscillatoryIntegralType : Type := ∀ {d : ℕ}, Set (Euclidean d) →
  (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℝ → Euclidean d → ℂ

def oscillatoryIntegral : oscillatoryIntegralType := fun U φ a lam v =>
  ∫ ξ in U, Complex.exp ((lam * translatedPhase φ v ξ : ℝ) * Complex.I) * a ξ ∂volume

def patchL2Type : Type 1 := ∀ {d : ℕ}, Set (Euclidean d) → Type

abbrev PatchL2 : patchL2Type := fun {d} U =>
  Lp ℂ 2 ((volume : Measure (Euclidean d)).restrict U)

def spacetimeType : Type 1 := ℕ → Type

abbrev Spacetime : spacetimeType := fun d => ℝ × Euclidean d

def spacetimeVolumeType : Type := (d : ℕ) → Measure (Spacetime d)

def spacetimeVolume : spacetimeVolumeType := fun d =>
  (volume : Measure ℝ).prod (volume : Measure (Euclidean d))

def spacetimeIsometryType : Type :=
  (d : ℕ) → Euclidean (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Spacetime d)

/-- Split off the first coordinate, using the Euclidean norm on the product. -/
def spacetimeIsometry : spacetimeIsometryType := fun d =>
  let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).trans
    ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin d => ℝ)).trans
      (LinearIsometryEquiv.withLpProdCongr 2
        (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
        (LinearIsometryEquiv.refl ℝ (Euclidean d))))

def spacetimeCoordinatesType : Type :=
  (d : ℕ) → Euclidean (d + 1) ≃L[ℝ] Spacetime d

def spacetimeCoordinates : spacetimeCoordinatesType := fun d =>
  (spacetimeIsometry d).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euclidean d))

def spacetimeCoordinatesApplyType : Prop :=
  ∀ (d : ℕ) (y : Euclidean (d + 1)),
    spacetimeCoordinates d y = (y 0, WithLp.toLp 2 (fun j : Fin d => y j.succ))

def spacetimeCoordinatesMeasurePreservingType : Prop :=
  ∀ d, MeasurePreserving (spacetimeCoordinates d) volume (spacetimeVolume d)

def graphIntegrandType : Type := ∀ {d : ℕ}, (Euclidean d → ℝ) →
  (Euclidean d → ℂ) → (Euclidean d → ℂ) → Spacetime d → Euclidean d → ℂ

def graphIntegrand : graphIntegrandType := fun φ χ h p ξ =>
  Complex.exp ((2 * Real.pi * (dot p.2 ξ + p.1 * φ ξ) : ℝ) * Complex.I) * (χ ξ * h ξ)

def graphExtensionType : Type := ∀ {d : ℕ} (U : Set (Euclidean d)),
  (Euclidean d → ℝ) → (Euclidean d → ℂ) → PatchL2 U → Spacetime d → ℂ

/-- The integral evaluated on a representative of the restricted-measure L² class. -/
def graphExtension : graphExtensionType := fun U φ χ h p =>
  ∫ ξ in U, graphIntegrand φ χ h p ξ ∂volume

def graphExtensionIntegrableType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ h : Euclidean d → ℂ},
    IsOpen U → ContinuousOn φ U → SmoothCompactAmplitude U χ →
    MemLp h 2 ((volume : Measure (Euclidean d)).restrict U) →
    ∀ p, IntegrableOn (graphIntegrand φ χ h p) U volume

def graphExtensionCongrType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} (φ : Euclidean d → ℝ) (χ h k : Euclidean d → ℂ),
    h =ᵐ[(volume : Measure (Euclidean d)).restrict U] k →
    ∀ p, (∫ ξ in U, graphIntegrand φ χ h p ξ ∂volume) =
      ∫ ξ in U, graphIntegrand φ χ k p ξ ∂volume

def graphExtensionContinuousType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    IsOpen U → ContinuousOn φ U → SmoothCompactAmplitude U χ →
    ∀ h : PatchL2 U, Continuous (graphExtension U φ χ h)

def graphSymbolType : Type := ∀ {d : ℕ}, Set (Euclidean d) →
  (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℝ → Euclidean d → ℂ

/-- The spatial Fourier symbol on the patch, extended by zero. -/
def graphSymbol : graphSymbolType := fun U φ χ t =>
  U.indicator (fun ξ => Complex.exp ((2 * Real.pi * (t * φ ξ) : ℝ) * Complex.I) *
    (‖χ ξ‖ ^ 2 : ℝ))

private theorem graphSymbol_memLp {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    {χ : Euclidean d → ℂ} (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) :
    MemLp (graphSymbol U φ χ t) ∞ volume := by
  have hχcont : ContinuousOn χ U := hχ.1.continuousOn
  let m : Euclidean d → ℂ := fun ξ =>
    Complex.exp ((2 * Real.pi * (t * φ ξ) : ℝ) * Complex.I) * (‖χ ξ‖ ^ 2 : ℝ)
  have hcont : ContinuousOn m U := by dsimp [m]; fun_prop
  obtain ⟨C, hC⟩ := hχ.2.1.exists_bound_of_continuousOn
    (hχcont.mono hχ.2.2)
  have hmeas : AEMeasurable m ((volume : Measure (Euclidean d)).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  have hsym : AEMeasurable (graphSymbol U φ χ t) volume :=
    (aemeasurable_indicator_iff hU.measurableSet).2 hmeas
  refine memLp_top_of_bound hsym.aestronglyMeasurable
    (max C 0 ^ 2) (.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ U
  · rw [graphSymbol, indicator_of_mem hξ, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    gcongr
    by_cases hsupport : ξ ∈ tsupport χ
    · exact (hC ξ hsupport).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hsupport, norm_zero]
      exact le_max_right _ _
  · rw [graphSymbol, indicator_of_notMem hξ, norm_zero]
    exact sq_nonneg _

def spatialMultiplierType : Type := ∀ {d : ℕ} {U : Set (Euclidean d)}
  {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
  IsOpen U → ContinuousOn φ U → SmoothCompactAmplitude U χ →
  ℝ → L2 d →L[ℂ] L2 d

/-- Plancherel conjugation of multiplication by the bounded graph symbol. -/
def spatialMultiplier : spatialMultiplierType := fun {d U φ χ} hU hφ hχ t =>
  let symbol := (graphSymbol_memLp hU hφ hχ t).toLp (graphSymbol U φ χ t)
  let mulSymbol := (ContinuousLinearMap.mul ℂ ℂ).holderL
    (volume : Measure (Euclidean d)) ∞ 2 2 symbol
  (l2Fourier d).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    mulSymbol ∘L (l2Fourier d).toContinuousLinearEquiv.toContinuousLinearMap

def spatialMultiplierFourierAeType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ}
    (hU : IsOpen U) (hφ : ContinuousOn φ U) (hχ : SmoothCompactAmplitude U χ)
    (t : ℝ) (g : L2 d),
    (l2Fourier d (spatialMultiplier hU hφ hχ t g) : Euclidean d → ℂ) =ᵐ[volume]
      fun ξ => graphSymbol U φ χ t ξ * l2Fourier d g ξ

def translatedGradientHasGradientWithinAtType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {ξ : Euclidean d},
    DifferentiableWithinAt ℝ φ U ξ → ∀ v,
      HasGradientWithinAt (translatedPhase φ v) (translatedGradient U φ v ξ) U ξ

def smoothCompactAmplitudeContDiffType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {a : Euclidean d → ℂ},
    IsOpen U → SmoothCompactAmplitude U a → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a

end

end Specs.AN06.Oscillation
