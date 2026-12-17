import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HProgression
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.UniformSpace.UniformConvergence

open MeasureTheory Set Filter
open scoped Topology

namespace ArithmeticShiftLaws.HLaplace.Spec

def ProgressionProfileType := ∀ {Q : ℕ}, ZMod Q → ℝ → ℝ

def LaplaceType := ∀ {Q : ℕ}, ZMod Q → ℂ → ℂ

def LaplaceExtensionType := ∀ {Q : ℕ} [NeZero Q], ZMod Q → ℂ → ℂ

noncomputable def normalizedPsi {Q : ℕ} (b : ZMod Q) (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-t) * HProgression.Spec.progressionPsi b (Real.exp t) else 0

noncomputable def centeredPsi {Q : ℕ} (b : ZMod Q) (t : ℝ) : ℝ :=
  normalizedPsi b t - if 0 ≤ t then HProgression.Spec.progressionConstant Q else 0

noncomputable def laplace {Q : ℕ} (b : ZMod Q) (z : ℂ) : ℂ :=
  ∫ t in Ici (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (centeredPsi b t : ℂ)

noncomputable def laplaceExtension {Q : ℕ} [NeZero Q] (b : ZMod Q) (z : ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b (1 + z) -
    (HProgression.Spec.progressionConstant Q : ℂ)) / (1 + z)

def NormalizedPsiBounds : Prop :=
  ∀ {Q : ℕ} (b : ZMod Q), Measurable (normalizedPsi b) ∧
    ∀ t, 0 ≤ normalizedPsi b t ∧ normalizedPsi b t ≤ Real.log 4 + 4

def LaplaceSeries : Prop :=
  ∀ {Q : ℕ} (b : ZMod Q) {z : ℂ}, 0 < z.re →
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (centeredPsi b t : ℂ))
      (Ici 0) ∧
    laplace b z =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt.residueClass b n : ℂ)) (1 + z) /
        (1 + z) - (HProgression.Spec.progressionConstant Q : ℂ) / z

noncomputable def LaplaceFormula : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (b : ZMod Q), IsUnit b → ∀ {z : ℂ}, 0 < z.re →
    laplace b z = -(HProgression.Spec.progressionConstant Q : ℂ) / (1 + z) *
      (∑ χ : DirichletCharacter ℂ Q, star (χ b) *
        (deriv (DirichletCharacter.LFunction χ) (1 + z) /
          DirichletCharacter.LFunction χ (1 + z))) -
      (HProgression.Spec.progressionConstant Q : ℂ) / z

def LaplaceBoundary : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (b : ZMod Q), IsUnit b →
    EqOn (laplace b) (laplaceExtension b) {z | 0 < z.re} ∧
    ContinuousOn (laplaceExtension b) {z | 0 ≤ z.re} ∧
    Continuous (fun u : ℝ ↦ laplaceExtension b ((u : ℂ) * Complex.I)) ∧
    ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn
        (fun (σ u : ℝ) ↦ laplace b ((σ : ℂ) + (u : ℂ) * Complex.I))
        (fun u : ℝ ↦ laplaceExtension b ((u : ℂ) * Complex.I)) (𝓝[>] 0) K

end ArithmeticShiftLaws.HLaplace.Spec
