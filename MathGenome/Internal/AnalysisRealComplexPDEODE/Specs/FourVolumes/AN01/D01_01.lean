import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs

open Set Specs.SingleVariableAnalysis.Ch02.OneSided

namespace Specs.FourVolumes.AN01

def variation_additiveType : Prop :=
  ∀ (F : ℝ → ℝ) {u w v : ℝ}, u ≤ w → w ≤ v →
    variationValue F u v = variationValue F u w + variationValue F w v

def bv_subintervalType : Prop :=
  ∀ {a b u v : ℝ} {F : ℝ → ℝ}, BVValue F a b → a ≤ u → u ≤ v → v ≤ b → BVValue F u v

def variation_growthType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BVValue F a b →
    let V := fun x => (variationValue F a x).toReal
    MonotoneOn V (Icc a b) ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |F v - F u| ≤ V v - V u

def jordan_canonicalType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BVValue F a b →
    let V := fun x => (variationValue F a x).toReal
    let P := fun x => (V x + F x - F a) / 2
    let N := fun x => (V x - F x + F a) / 2
    MonotoneOn P (Icc a b) ∧ MonotoneOn N (Icc a b) ∧ P a = 0 ∧ N a = 0 ∧
      ∀ x ∈ Icc a b, F x = F a + P x - N x ∧
        P x ∈ Icc 0 (P b) ∧ N x ∈ Icc 0 (N b)

def jordan_iffType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b →
    (BVValue F a b ↔ ∃ U W : ℝ → ℝ, MonotoneOn U (Icc a b) ∧ MonotoneOn W (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = U x - W x)

def bv_regularityType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BVValue F a b →
    (∀ x ∈ Icc a b, |F x| ≤ |F a| + (variationValue F a b).toReal) ∧
    (∀ c ∈ Ioc a b, ∃ L : ℝ, leftRelativeLimitValue F (Icc a b) c L) ∧
    (∀ c ∈ Ico a b, ∃ L : ℝ, rightRelativeLimitValue F (Icc a b) c L) ∧
    Set.Countable {c ∈ Icc a b | ¬ ContinuousWithinAt F (Icc a b) c}

end Specs.FourVolumes.AN01
