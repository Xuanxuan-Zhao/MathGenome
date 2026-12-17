import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ClippedScale
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OneSiteData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleEstimate
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleGauge

namespace ArithmeticShiftLaws.ScaleCriterionSpec

open Filter CoreSpec PhaseClassSpec ScaleDataSpec ScaleEstimateSpec ScaleGaugeSpec
  StableSpanSpec EulerMeansSpec
open scoped ComplexOrder ENNReal Topology BigOperators

universe u

/-- Finite Euler integrals for all forms at one accuracy, with a common window
and uniform bounds on the phase expansions. -/
structure EulerScaleData (A : Type u) [CommRing A] [Algebra ℂ A] (r m : ℕ) where
  terms : Fin m → ℕ
  delta : ℝ
  window : ℝ → ℝ
  start : ℕ
  coefficient : ℕ → ScaleForm A → Fin r → (j : Fin m) → Fin (terms j) → ℂ
  phase : ℕ → ScaleForm A → Fin r → (j : Fin m) → Fin (terms j) → Phase

namespace EulerScaleData

variable {A : Type u} [CommRing A] [Algebra ℂ A] {r m : ℕ}

def IsValid (d : EulerScaleData A r m) : Prop :=
  0 < d.delta ∧ d.delta < 1 / 4 ∧ IsWindow d.delta d.window ∧ 0 < d.start ∧
    ∀ N ≥ d.start, ∀ L : ScaleForm A,
      (∀ i j t, ‖d.coefficient N L i j t‖ ≤ (d.terms j : ℝ)) ∧
      (∀ i j t, IsMultiplicative (d.phase N L i j t))

/-- At the finitely many initial cutoffs use the zero estimate, so all forms
are admitted. The choice of initial cutoffs belongs to the Euler data. -/
noncomputable def estimate (data : ℕ → EulerScaleData A r m)
    (N k : ℕ) (L : ScaleForm A) : ℝ :=
  let d := data k
  if 0 < k ∧ d.start ≤ N then
    eulerScale N d.window d.terms (d.coefficient N L) (d.phase N L)
  else 0

end EulerScaleData

variable {A : Type u} [CommRing A] [Algebra ℂ A]
  {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}

/-- Small positive rescalings make the limsup of the clipped means small. -/
def SmallClippedScale (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ → ℕ) (L : ℕ → ScaleForm A) : Prop :=
  Tendsto (fun a : ℝ =>
    limsup (fun j => clippedScale B e G (N j) ((a : ℂ) • L j)) atTop)
    (𝓝[>] 0) (𝓝 0)

/-- Each gauge may have a kernel. Finiteness is equivalent to eventual
boundedness for every fixed accuracy. -/
def BoundedScaleGauges (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (estimate : ℕ → ℕ → ScaleForm A → ℝ) (N : ℕ → ℕ) (L : ℕ → ScaleForm A) : Prop :=
  ∀ k, 0 < k → limsup
    (fun j => ENNReal.ofReal (scaleGauge B e G estimate (N j) k (L j))) atTop < ⊤

/-- The scalar criterion and its coordinatewise finite-dimensional version.
The Euler data are selected from the fixed algebra and prime-power labels
before specifying a multiplicative realization or a row of forms. -/
def scaleCriterionStatement : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = primeAvoidingSpan V Q →
    ∀ (B : SupportedValueBasis V Q) {m : ℕ} (e : Fin m → W),
      (∑ j, e j) = 1 →
      (∀ j, ∃ (D : LocalFactorDecomposition W) (l : Fin D.count), e j = D.idempotent l) →
    ∀ (labels : ℕ → ℕ → W),
    ∃ data : ℕ → EulerScaleData A B.count m,
      (∀ k, 0 < k → (data k).IsValid) ∧
      ∀ (G : ℕ → W), IsMultiplicative G →
      (∀ n, 0 < n → (G n : A) = primeReducedMap V Q n) →
      (∀ p a, p.Prime → 0 < a → G (p ^ a) = labels p a) →
      (∀ k, 0 < k → ∀ N ≥ (data k).start,
        scaleEstimateAccurate B e G (EulerScaleData.estimate data) N k) ∧
      (∀ N k, scaleHull B e G (EulerScaleData.estimate data) N k =
        absConvexHull ℂ (scaleAccepted (EulerScaleData.estimate data) N k)) ∧
      scaleGauge_isSeminormStatement B e G (EulerScaleData.estimate data) ∧
      ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N),
        (∀ L : ℕ → ScaleForm A,
          (IsTight N hN (fun j => observe V (L j)) ↔ SmallClippedScale B e G N L) ∧
          (SmallClippedScale B e G N L ↔ BoundedScaleGauges B e G (EulerScaleData.estimate data) N L)) ∧
        (∀ (r : ℕ) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
          let coord (i : Fin r) (j : ℕ) := (LinearMap.proj i).comp (L j)
          (IsTight N hN (fun j => observe V (L j)) ↔
            ∀ i, SmallClippedScale B e G N (coord i)) ∧
          ((∀ i, SmallClippedScale B e G N (coord i)) ↔
            ∀ i, BoundedScaleGauges B e G (EulerScaleData.estimate data) N (coord i)))

/-- Arbitrary bounded continuous joint tests of a finite list of tight rows
are determined to arbitrary limiting accuracy by the one-site Euler means. -/
def jointOneSiteStatement : Prop := OneSiteDataSpec.oneSiteDataStatement.{u}

end ArithmeticShiftLaws.ScaleCriterionSpec
