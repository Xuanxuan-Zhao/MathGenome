import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Coordinates
import Mathlib.Analysis.Distribution.TestFunction

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology
namespace FourVolumes.AN05

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

abbrev SmoothTest (Ω : Opens (Cn n)) (F : Type) [RCLike F] :=
  TestFunction Ω F ⊤

/-- By TestFunction.continuous_iff_continuous_comp, continuity is checked
on every fixed compact support with the sup seminorms of all derivatives. -/
abbrev ScalarDistribution (Ω : Opens (Cn n)) (F : Type) [RCLike F] :=
  SmoothTest Ω F →L[F] F

variable {Ω : Opens (Cn n)}

def regularDistribution (U : Opens (Cn n)) (f : Cn n → 𝕜)
    (_ : LocallyIntegrableOn f U (lebesgueVolume n)) : ScalarDistribution U 𝕜 :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul 𝕜 𝕜) (lebesgueVolume n) f

def distDeriv (v : Cn n) (T : ScalarDistribution Ω 𝕜) : ScalarDistribution Ω 𝕜 :=
  -(T.comp (TestFunction.lineDerivCLM 𝕜 v))

def distX (j : Fin n) (T : ScalarDistribution Ω 𝕜) : ScalarDistribution Ω 𝕜 :=
  distDeriv (Pi.single j 1) T

def distY (j : Fin n) (T : ScalarDistribution Ω 𝕜) : ScalarDistribution Ω 𝕜 :=
  distDeriv (Pi.single j Complex.I) T

def distZ (j : Fin n) (T : ScalarDistribution Ω ℂ) : ScalarDistribution Ω ℂ :=
  (2 : ℂ)⁻¹ • (distX j T - Complex.I • distY j T)

def distZBar (j : Fin n) (T : ScalarDistribution Ω ℂ) : ScalarDistribution Ω ℂ :=
  (2 : ℂ)⁻¹ • (distX j T + Complex.I • distY j T)

def convolutionDomain (U : Opens (Cn n)) (ρ : Cn n → 𝕜) : Set (Cn n) :=
  {z | (fun y => z - y) ⁻¹' tsupport ρ ⊆ U}

def reflectedTest (U : Opens (Cn n)) (ρ : SmoothTest (⊤ : Opens (Cn n)) 𝕜)
    (z : Cn n) (hz : z ∈ convolutionDomain U ρ) : SmoothTest U 𝕜 where
  toFun y := ρ (z - y)
  contDiff' := ρ.contDiff.comp (contDiff_const.sub contDiff_id)
  hasCompactSupport' := ρ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft z)
  tsupport_subset' := by
    change tsupport (ρ ∘ (Homeomorph.subLeft z)) ⊆ U
    rw [tsupport_comp_eq_preimage]
    exact hz

def distConvolution (T : ScalarDistribution Ω 𝕜)
    (ρ : SmoothTest (⊤ : Opens (Cn n)) 𝕜) (z : Cn n)
    (hz : z ∈ convolutionDomain Ω ρ) : 𝕜 :=
  T (reflectedTest Ω ρ z hz)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def localConvolution [NormedSpace 𝕜 E] (U : Opens (Cn n)) (f : Cn n → E)
    (ρ : Cn n → 𝕜) (_ : HasCompactSupport ρ) (z : Cn n)
    (_ : z ∈ convolutionDomain U ρ) : E :=
  ∫ y, ρ (z - y) • f y ∂lebesgueVolume n

def memLocalLp (U : Opens (Cn n)) (p : ℝ≥0∞) (f : Cn n → E) : Prop :=
  ∀ K : Set (Cn n), IsCompact K → K ⊆ U → MemLp f p ((lebesgueVolume n).restrict K)

/-- Eventual membership on each compact allows regularizations defined on
expanding interiors, extended arbitrarily outside their domains. -/
def tendstoLocalLp {ι : Type} (U : Opens (Cn n)) (p : ℝ≥0∞)
    (f : ι → Cn n → E) (l : Filter ι) (g : Cn n → E) : Prop :=
  memLocalLp U p g ∧ ∀ K : Set (Cn n), IsCompact K → K ⊆ U →
    (∀ᶠ i in l, MemLp (f i) p ((lebesgueVolume n).restrict K)) ∧
    Tendsto (fun i => eLpNorm (f i - g) p ((lebesgueVolume n).restrict K)) l (𝓝 0)

namespace Expected

def testSpaceType := {n : ℕ} → Opens (Cn n) → (F : Type) → [RCLike F] → Type

def regularDistributionType := {n : ℕ} → {F : Type} → [RCLike F] →
  (U : Opens (Cn n)) → (f : Cn n → F) → LocallyIntegrableOn f U (lebesgueVolume n) →
    ScalarDistribution U F

def distDerivType := {n : ℕ} → {F : Type} → [RCLike F] → {U : Opens (Cn n)} →
  Cn n → ScalarDistribution U F → ScalarDistribution U F

def distRealPartialType := {n : ℕ} → {F : Type} → [RCLike F] → {U : Opens (Cn n)} →
  Fin n → ScalarDistribution U F → ScalarDistribution U F

def distComplexPartialType := {n : ℕ} → {U : Opens (Cn n)} →
  Fin n → ScalarDistribution U ℂ → ScalarDistribution U ℂ

def convolutionDomainType := {n : ℕ} → {F : Type} → [RCLike F] →
  Opens (Cn n) → (Cn n → F) → Set (Cn n)

def reflectedTestType := {n : ℕ} → {F : Type} → [RCLike F] →
  (U : Opens (Cn n)) → (ρ : SmoothTest (⊤ : Opens (Cn n)) F) →
  (z : Cn n) → z ∈ convolutionDomain U ρ → SmoothTest U F

def distConvolutionType := {n : ℕ} → {F : Type} → [RCLike F] → {U : Opens (Cn n)} →
  ScalarDistribution U F → (ρ : SmoothTest (⊤ : Opens (Cn n)) F) →
  (z : Cn n) → z ∈ convolutionDomain U ρ → F

def localConvolutionType := {n : ℕ} → {F : Type} → [RCLike F] →
  {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → [NormedSpace F V] →
  (U : Opens (Cn n)) → (Cn n → V) → (ρ : Cn n → F) → HasCompactSupport ρ →
  (z : Cn n) → z ∈ convolutionDomain U ρ → V

def memLocalLpType := {n : ℕ} → {V : Type} → [NormedAddCommGroup V] →
  Opens (Cn n) → ℝ≥0∞ → (Cn n → V) → Prop

def tendstoLocalLpType := {n : ℕ} → {V : Type} → [NormedAddCommGroup V] →
  {ι : Type} → Opens (Cn n) → ℝ≥0∞ → (ι → Cn n → V) → Filter ι → (Cn n → V) → Prop

end Expected
end FourVolumes.AN05
