import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_02

open TopologicalSpace
open P102.U4 (FixedSupport stageInclusion coordinateSupSeminorm SmoothFunctions
  testToSmooth IsSupportCutoff smoothCutoffProduct coefficientTestProduct zeroExtension)
open JointAnalysis.AN11 (localize compactExtension)

namespace JointExpansions.AN19.Expected

def distributionOrder : Prop :=
  ∀ (n : ℕ) (Ω : Opens (E n)),
    (∀ u : TestSpace Ω →ₗ[ℂ] ℂ,
      Continuous u ↔
        ∀ (K : Compacts (E n)) (hK : (K : Set (E n)) ⊆ Ω),
          ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : FixedSupport n ℂ K,
            ‖u (stageInclusion ℂ hK φ)‖ ≤ C * coordinateSupSeminorm ℂ K m φ) ∧
    ∃ D : Submodule ℂ (DistributionSpace Ω),
      (∀ u, u ∈ D ↔ IsCompact (relativeSupport u)) ∧
      ∃ R : (SmoothFunctions ℂ Ω →L[ℂ] ℂ) ≃ₗ[ℂ] D,
        (∀ L φ, (R L).val φ = L (testToSmooth ℂ φ)) ∧
        ∀ u : D, (∃ χ, IsSupportCutoff u.val χ) ∧
          ∀ χ, IsSupportCutoff u.val χ →
            ∀ f, R.symm u f = u.val (smoothCutoffProduct χ f)

/-- The ambient extension of a localized distribution acts by the same
product formula on tests and arbitrary smooth functions. -/
def localizedZeroExtension : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω) (a : TestSpace Ω),
    ∃ h : IsCompact (relativeSupport (localize u a)),
      relativeSupport (localize u a) ⊆ relativeSupport u ∩ tsupport a ∧
      (∀ φ : TestSpace (n := n) ⊤, localize u a φ =
        u (coefficientTestProduct ⟨φ, φ.contDiff.contDiffOn⟩ a)) ∧
      (∀ φ : TestSpace Ω, localize u a (zeroExtension ℂ le_top φ) =
        u (smoothCutoffProduct a (testToSmooth ℂ φ))) ∧
      (∀ f : SmoothFunctions ℂ (⊤ : Opens (E n)),
        compactExtension (localize u a) h f =
          u (coefficientTestProduct ⟨f.val, f.property.1.mono (Set.subset_univ _)⟩ a)) ∧
      localizedFourier u a = compactFourier (localize u a) h

def changeLocalization : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω) (a b : TestSpace Ω),
    (∀ U : Opens (E n), relativeSupport u ⊆ U → Set.EqOn a b U →
      localize u a = localize u b) ∧
    (IsSupportCutoff u a → IsSupportCutoff u b →
      localize u a = localize u b ∧
      (∀ φ : TestSpace Ω, localize u a (zeroExtension ℂ le_top φ) = u φ) ∧
      ∀ f, u (smoothCutoffProduct a f) = u (smoothCutoffProduct b f))

end JointExpansions.AN19.Expected
