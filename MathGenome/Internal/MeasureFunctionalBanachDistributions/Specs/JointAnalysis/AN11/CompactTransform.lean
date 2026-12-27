import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CompactDual
import MathGenome.Internal.FourierSobolev.P102.U4.CompactSupportExtension
import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace JointAnalysis.AN11.Expected
open TopologicalSpace P102.U4

abbrev Ambient (d : ℕ) := (⊤ : Opens (Space d))
abbrev Frequency (d : ℕ) := EuclideanSpace ℂ (Fin d)

def planeWaveType := {d : ℕ} → Frequency d → SmoothFunctions ℂ (Ambient d)

def planeWaveValue : planeWaveType := fun {d} z =>
  ⟨fun x => Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * z j),
    by
      apply ContDiff.contDiffOn
      have hc : ContDiff ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      fun_prop,
    by simp [Ambient]⟩

def compactExtensionType := {d : ℕ} → (u : DistributionSpace ℂ (Ambient d)) →
  IsCompact (relativeSupport u) → (SmoothFunctions ℂ (Ambient d) →L[ℂ] ℂ)

def compactExtensionValue : compactExtensionType := fun {d} u h =>
  (compactSupportExtension d ℂ ⊤ u h).choose

def fourierLaplaceType := {d : ℕ} → (u : DistributionSpace ℂ (Ambient d)) →
  IsCompact (relativeSupport u) → Frequency d → ℂ

def fourierLaplaceValue : fourierLaplaceType := fun u h z =>
  compactExtensionValue u h (planeWaveValue z)

def compactFourierType := {d : ℕ} → (u : DistributionSpace ℂ (Ambient d)) →
  IsCompact (relativeSupport u) → Space d → ℂ

def compactFourierValue : compactFourierType := fun u h ξ =>
  fourierLaplaceValue u h (WithLp.toLp 2 (fun j => (ξ j : ℂ)))

def localizeType := {d : ℕ} → {Ω : Opens (Space d)} →
  DistributionSpace ℂ Ω → TestSpace ℂ Ω → DistributionSpace ℂ (Ambient d)

/-- Multiply ambient tests into the fixed stage supported on the cutoff. -/
def localizeValue : localizeType := fun {d} {_Ω} u a =>
  let b : WholeTests d ℂ := ⟨a, a.contDiff, a.hasCompactSupport, Set.subset_univ _⟩
  let K : Compacts (Space d) := ⟨tsupport b, b.hasCompactSupport⟩
  let cut : SmoothFunctions ℂ (Ambient d) →L[ℂ] FixedSupport d ℂ K :=
    ⟨smoothCutoffStage b, smoothCutoffStage_continuous b⟩
  (u.comp (stageInclusion ℂ (K := K) a.tsupport_subset)).comp
    (cut.comp ((schwartzToSmooth d ℂ).comp (testToSchwartzCLM d ℂ)))

def compactExtension_spec : Prop :=
  ∀ {d : ℕ} (u : DistributionSpace ℂ (Ambient d)) (h : IsCompact (relativeSupport u)),
    (∀ φ, compactExtensionValue u h (testToSmooth ℂ φ) = u φ) ∧
    (∀ L : SmoothFunctions ℂ (Ambient d) →L[ℂ] ℂ,
      (∀ φ, L (testToSmooth ℂ φ) = u φ) → L = compactExtensionValue u h) ∧
    ∀ χ, IsSupportCutoff u χ → ∀ f,
      compactExtensionValue u h f = u (smoothCutoffProduct χ f)

def localize_spec : Prop :=
  ∀ {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω) (a : TestSpace ℂ Ω),
    IsCompact (relativeSupport (localizeValue u a)) ∧
    ∀ φ : WholeTests d ℂ, localizeValue u a φ =
      u (coefficientTestProduct ⟨φ, φ.contDiff.contDiffOn⟩ a)

end JointAnalysis.AN11.Expected
