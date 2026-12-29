import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D01_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def ac_regularType : Prop :=
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b → acValue F a b →
    UniformContinuousOn F (Icc a b) ∧ BVValue F a b

def ac_iff_primitiveType : Prop :=
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b →
    (acValue F a b ↔ ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t)

def library_ac_iff_primitiveType : Prop :=
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b →
    (AbsolutelyContinuousOnInterval F a b ↔ ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t)

def hasDerivAt_of_representationType : Prop :=
  ∀ {F h : ℝ → ℝ} {a b : ℝ}, a < b → IntegrableOn h (Icc a b) →
    (∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) →
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt F (h x) x

def variation_of_representationType : Prop :=
  ∀ {F h : ℝ → ℝ} {a b : ℝ}, a < b → IntegrableOn h (Icc a b) →
    (∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) →
    ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      variationValue F u v = ENNReal.ofReal (∫ t in u..v, |h t|)

def ac_primitiveType : Prop :=
  ∀ {h : ℝ → ℝ} {a b : ℝ} (c : ℝ), a < b → IntegrableOn h (Icc a b) →
    acValue (fun x => c + ∫ t in a..x, h t) a b ∧
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt (fun y => c + ∫ t in a..y, h t) (h x) x

def ac_const_of_deriv_zeroType : Prop :=
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b → acValue F a b →
    (∀ᵐ x ∂volume.restrict (Icc a b), deriv F x = 0) →
    ∀ x ∈ Icc a b, F x = F a

end Specs.FourVolumes.AN01
