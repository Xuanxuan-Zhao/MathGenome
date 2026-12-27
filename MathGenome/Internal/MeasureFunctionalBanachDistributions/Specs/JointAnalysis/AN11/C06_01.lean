import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.BanachScales
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.PolynomialQuotient

noncomputable section
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
namespace Specs.JointAnalysis.AN11.C06_01

abbrev InhomogeneousResolutionType := type_of% (@Specs.FourierAN06.Scales.InhomogeneousResolution)
abbrev InhomogeneousResolutionValue : InhomogeneousResolutionType := @Specs.FourierAN06.Scales.InhomogeneousResolution

abbrev HomogeneousResolutionType := type_of% (@Specs.FourierAN06.Scales.HomogeneousResolution)
abbrev HomogeneousResolutionValue : HomogeneousResolutionType := @Specs.FourierAN06.Scales.HomogeneousResolution

abbrev PolynomialQuotientType := type_of% (@Specs.FourierAN06.Scales.PolynomialQuotient)
abbrev PolynomialQuotientValue : PolynomialQuotientType := @Specs.FourierAN06.Scales.PolynomialQuotient

abbrev inhomogeneousBlockType := type_of% (@Specs.FourierAN06.Scales.inhomogeneousBlock)
abbrev inhomogeneousBlockValue : inhomogeneousBlockType := @Specs.FourierAN06.Scales.inhomogeneousBlock

abbrev inhomogeneousBlockFunType := type_of% (@Specs.FourierAN06.Scales.inhomogeneousBlockFun)
abbrev inhomogeneousBlockFunValue : inhomogeneousBlockFunType := @Specs.FourierAN06.Scales.inhomogeneousBlockFun

abbrev inhomogeneousBesovNormType := type_of% (@Specs.FourierAN06.Scales.inhomogeneousBesovNorm)
abbrev inhomogeneousBesovNormValue : inhomogeneousBesovNormType := @Specs.FourierAN06.Scales.inhomogeneousBesovNorm

abbrev inhomogeneousTriebelLizorkinNormType := type_of% (@Specs.FourierAN06.Scales.inhomogeneousTriebelLizorkinNorm)
abbrev inhomogeneousTriebelLizorkinNormValue : inhomogeneousTriebelLizorkinNormType := @Specs.FourierAN06.Scales.inhomogeneousTriebelLizorkinNorm

abbrev homogeneousBlockType := type_of% (@Specs.FourierAN06.Scales.homogeneousBlock)
abbrev homogeneousBlockValue : homogeneousBlockType := @Specs.FourierAN06.Scales.homogeneousBlock

abbrev homogeneousBlockFunType := type_of% (@Specs.FourierAN06.Scales.homogeneousBlockFun)
abbrev homogeneousBlockFunValue : homogeneousBlockFunType := @Specs.FourierAN06.Scales.homogeneousBlockFun

abbrev homogeneousBesovNormType := type_of% (@Specs.FourierAN06.Scales.homogeneousBesovNorm)
abbrev homogeneousBesovNormValue : homogeneousBesovNormType := @Specs.FourierAN06.Scales.homogeneousBesovNorm

abbrev homogeneousTriebelLizorkinNormType := type_of% (@Specs.FourierAN06.Scales.homogeneousTriebelLizorkinNorm)
abbrev homogeneousTriebelLizorkinNormValue : homogeneousTriebelLizorkinNormType := @Specs.FourierAN06.Scales.homogeneousTriebelLizorkinNorm

abbrev InhomogeneousBesovType := type_of% (@Specs.FourierAN06.Scales.InhomogeneousBesov)
abbrev InhomogeneousBesovValue : InhomogeneousBesovType := @Specs.FourierAN06.Scales.InhomogeneousBesov

abbrev InhomogeneousTriebelLizorkinType := type_of% (@Specs.FourierAN06.Scales.InhomogeneousTriebelLizorkin)
abbrev InhomogeneousTriebelLizorkinValue : InhomogeneousTriebelLizorkinType := @Specs.FourierAN06.Scales.InhomogeneousTriebelLizorkin

abbrev HomogeneousBesovType := type_of% (@Specs.FourierAN06.Scales.HomogeneousBesov)
abbrev HomogeneousBesovValue : HomogeneousBesovType := @Specs.FourierAN06.Scales.HomogeneousBesov

abbrev HomogeneousTriebelLizorkinType := type_of% (@Specs.FourierAN06.Scales.HomogeneousTriebelLizorkin)
abbrev HomogeneousTriebelLizorkinValue : HomogeneousTriebelLizorkinType := @Specs.FourierAN06.Scales.HomogeneousTriebelLizorkin

def inhomogeneousReconstructionType : Prop := Specs.FourierAN06.Scales.inhomogeneousReconstructionType

def homogeneousReconstructionType : Prop := Specs.FourierAN06.Scales.homogeneousReconstructionType

def sequenceNormTopType : Prop := Specs.FourierAN06.Scales.sequenceNormTopType

def polynomialQuotientIdentificationType.{u} : Prop := Specs.FourierAN06.Scales.polynomialQuotientIdentificationType.{u}

def blockFunTemperateType : Prop := Specs.FourierAN06.Scales.blockFunTemperateType

def regularFunctionBlockFunType : Prop := Specs.FourierAN06.Scales.regularFunctionBlockFunType

def annularBlockFunTemperateType : Prop := Specs.FourierAN06.Scales.annularBlockFunTemperateType

def regularFunctionAnnularBlockFunType : Prop := Specs.FourierAN06.Scales.regularFunctionAnnularBlockFunType

def resolutionsExistType : Prop :=
  ∀ d : ℕ, Nonempty (InhomogeneousResolution d) ∧ Nonempty (HomogeneousResolution d)

def dimensionZeroType : Prop :=
  Subsingleton (PolynomialQuotient 0) ∧
  ∀ (r : InhomogeneousResolution 0) (T : Schwartz.WeakDualValue 0),
    inhomogeneousBlock r 0 T = T ∧ ∀ k : ℕ, inhomogeneousBlock r (k+1) T = 0

def inhomogeneousBesovBanachType : Prop :=
  ∀ {d : ℕ} (a : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    IsDyadicBanach (inhomogeneousBesovNorm a s p q) ∧
    ∀ b : InhomogeneousResolution d,
      EquivalentDyadicNorms (inhomogeneousBesovNorm a s p q) (inhomogeneousBesovNorm b s p q)

def inhomogeneousTriebelLizorkinBanachType : Prop :=
  ∀ {d : ℕ} (a : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q →
    IsDyadicBanach (inhomogeneousTriebelLizorkinNorm a s p q) ∧
    ∀ b : InhomogeneousResolution d,
      EquivalentDyadicNorms (inhomogeneousTriebelLizorkinNorm a s p q) (inhomogeneousTriebelLizorkinNorm b s p q)

def homogeneousBesovBanachType : Prop :=
  ∀ {d : ℕ} (a : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    IsDyadicBanach (homogeneousBesovNorm a s p q) ∧
    ∀ b : HomogeneousResolution d,
      EquivalentDyadicNorms (homogeneousBesovNorm a s p q) (homogeneousBesovNorm b s p q)

def homogeneousTriebelLizorkinBanachType : Prop :=
  ∀ {d : ℕ} (a : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q →
    IsDyadicBanach (homogeneousTriebelLizorkinNorm a s p q) ∧
    ∀ b : HomogeneousResolution d,
      EquivalentDyadicNorms (homogeneousTriebelLizorkinNorm a s p q) (homogeneousTriebelLizorkinNorm b s p q)

end Specs.JointAnalysis.AN11.C06_01
