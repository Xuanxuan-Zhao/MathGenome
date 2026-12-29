import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProperAction

noncomputable section
open TopologicalSpace
namespace JointExpansions.AN19.ProperCalculus
open ProperAction

/-- Composition is specified on the bilinear test pairing. -/
def ProductKernel {n : ℕ} {U : Opens (E n)} (K L M : Kernel U) : Prop :=
  ∃ P T, Acts (kernelAction L) P T ∧ ∀ u v, kernelAction M u v = kernelAction K (T u) v

namespace Expected

def structureAndAction : Prop :=
  (∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}, IsPsi m K →
    SmoothOffDiagonal K ∧ ∀ x ∈ U, ∃ V : Opens (E n), x ∈ V ∧ ∃ L : Kernel V,
      KernelRestriction K L ∧ ∃ p, IsAmplitude V m p ∧ IsAmplitudeKernel p L) ∧
  (∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}, IsProperPsi m K →
    ProperlySupported K) ∧
  ProperAction.Expected.cutoff ∧ ProperAction.Expected.quantize ∧
  ProperAction.Expected.unique ∧ ProperAction.Expected.localization ∧ ProperAction.Expected.actions

def smoothing : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {K : Kernel U},
    IsPsiMinusInfinity K ↔ IsSmoothingKernel K

def uniqueSymbol : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {K L : Kernel U} {m r : ℝ} {a b : Sym n},
    HasLeftSymbol m K a → HasLeftSymbol r L b →
    IsSmoothingKernel (K - L) → Smoothing U (a - b)

def ideal : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {K R : Kernel U} {m : ℝ},
    IsProperPsi m K → ProperlySupported R → IsPsiMinusInfinity R →
    ∃ A B : Kernel U, ProductKernel K R A ∧ ProductKernel R K B ∧
      ProperlySupported A ∧ IsPsiMinusInfinity A ∧
      ProperlySupported B ∧ IsPsiMinusInfinity B

end Expected
end JointExpansions.AN19.ProperCalculus
