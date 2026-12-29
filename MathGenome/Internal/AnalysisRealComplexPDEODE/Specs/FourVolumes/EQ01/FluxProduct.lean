import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

noncomputable section
open MeasureTheory P201
open scoped ENNReal
namespace FourVolumes.EQ01.FluxProduct.Spec

variable {n : ℕ} {Ω : Domain n}

abbrev flux (A : Space n → Matrix (Fin n) (Fin n) ℝ) (u : H ℝ Ω 1) (x : Space n) :
    Space n := WithLp.toLp 2 fun i => ∑ j, A x i j * hFirstDerivative u j x

def fluxL2 : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (A : Space n → Matrix (Fin n) (Fin n) ℝ) (u : H ℝ Ω 1),
    (∀ i j, MemLp (fun x => A x i j) ∞ (domainMeasure Ω)) →
    MemLp (flux A u) 2 (domainMeasure Ω)

def testing : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (F : Space n → Space n)
    (f : Hminus1 ℝ Ω), MemLp F 2 (domainMeasure Ω) →
    ((∀ (φ : Test ℝ Ω) (w : H10 ℝ Ω),
      hZeroUnderlying Ω w = P102.U4.testToDomainLp Ω 2 φ →
      (∫ x in Ω, inner ℝ (F x) (gradient φ x)) = f w) ↔
    ∀ v : H10 ℝ Ω, (∫ x in Ω, inner ℝ (F x) (hGradient v.val x)) = f v)

abbrev d1 (u : H ℝ Ω 2) (j : Fin n) :=
  P102.U4.sobolevDerivative (hToW ℝ Ω 2 u) ⟨{j}, by simp⟩
abbrev d2 (u : H ℝ Ω 2) (i j : Fin n) :=
  P102.U4.sobolevDerivative (hToW ℝ Ω 2 u) ⟨{i} + {j}, by simp⟩
abbrev da (a : W ℝ Ω 1 ∞) (i : Fin n) :=
  P102.U4.sobolevDerivative a ⟨{i}, by simp⟩

def product : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (A : Fin n → Fin n → W ℝ Ω 1 ∞) (u : H ℝ Ω 2)
    (r : Fin n), ∃ v : H ℝ Ω 1,
      (hUnderlying Ω 1 v : Space n → ℝ) =ᵐ[domainMeasure Ω]
        (fun x => ∑ j, P102.U4.sobolevUnderlying (A r j) x * d1 u j x) ∧
      ∀ i, (hFirstDerivative v i : Space n → ℝ) =ᵐ[domainMeasure Ω]
        (fun x => ∑ j, (da (A r j) i x * d1 u j x +
          P102.U4.sobolevUnderlying (A r j) x * d2 u i j x))

abbrev drift (B : Space n → Matrix (Fin n) (Fin n) ℝ) (u : H ℝ Ω 1) (x : Space n) :=
  ∑ i, ∑ j, fderiv ℝ (fun y => B y i j) x (coordinate n i) * hFirstDerivative u j x

def skew : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (B : Space n → Matrix (Fin n) (Fin n) ℝ) (u : H ℝ Ω 1),
    (∀ x ∈ Ω, ∀ i j, B x i j = -B x j i) →
    (∀ i j, ContDiffOn ℝ 1 (fun x => B x i j) Ω) →
    (∀ i j, MemLp (fun x => B x i j) ∞ (domainMeasure Ω)) →
    (∀ i j k, MemLp (fun x => fderiv ℝ (fun y => B y i j) x (coordinate n k))
      ∞ (domainMeasure Ω)) →
    MemLp (drift B u) 2 (domainMeasure Ω) ∧
      -P201Specs.negativeDivergenceDistribution Ω (flux B u) =
        regularDistribution Ω (drift B u)

end FourVolumes.EQ01.FluxProduct.Spec
