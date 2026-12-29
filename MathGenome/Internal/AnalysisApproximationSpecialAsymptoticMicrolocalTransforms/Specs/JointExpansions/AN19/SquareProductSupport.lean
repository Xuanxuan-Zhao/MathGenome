import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_01

open TopologicalSpace
namespace JointExpansions.AN19.SquareProductSupport.Expected
open ProperCalculus

def compact_products : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {Qstar Q : Kernel U},
    IsProperPsi 1 Qstar → IsProperPsi 1 Q →
    ∀ C : Set (E n), C ⊆ U → IsCompact C →
    ∃ D : Set (E n), D ⊆ U ∧ IsCompact D ∧
      ∀ {m : ℝ} {K X Y : Kernel U}, IsProperPsi m K → kernelSupport K ⊆ C ×ˢ C →
        ProductKernel Qstar K X → ProductKernel K Q Y →
        kernelSupport X ⊆ D ×ˢ D ∧ kernelSupport Y ⊆ D ×ˢ D

end JointExpansions.AN19.SquareProductSupport.Expected
