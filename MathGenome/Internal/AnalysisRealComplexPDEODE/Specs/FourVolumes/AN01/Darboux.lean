import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Partitions

namespace Specs.FourVolumes.AN01.Darboux
open _root_.SingleVariableAnalysis.Riemann

abbrev boundedType := (ℝ → ℝ) → ℝ → ℝ → Prop
abbrev boundedValue : boundedType := BoundedOnInterval

abbrev sumType := (f : ℝ → ℝ) → {a b : ℝ} → Partition a b →
  BoundedOnInterval f a b → ℝ
noncomputable abbrev lowerSumValue : sumType := @lowerSum
noncomputable abbrev upperSumValue : sumType := @upperSum

abbrev boundType := (f : ℝ → ℝ) → {a b : ℝ} → a ≤ b →
  BoundedOnInterval f a b → ℝ
noncomputable abbrev lowerIntegralValue : boundType := @lowerIntegral
noncomputable abbrev upperIntegralValue : boundType := @upperIntegral

abbrev integrableType := (ℝ → ℝ) → ℝ → ℝ → Prop
abbrev realIntegrableValue : integrableType := RealIntegrable
abbrev integralType := (f : ℝ → ℝ) → {a b : ℝ} → RealIntegrable f a b → ℝ
noncomputable abbrev realIntegralValue : integralType := @realIntegral

abbrev orientedIntegrableValue : integrableType := OrientedRealIntegrable
abbrev orientedType := (f : ℝ → ℝ) → {a b : ℝ} → OrientedRealIntegrable f a b → ℝ
noncomputable abbrev orientedValue : orientedType := @orientedRealIntegral

abbrev limitType := (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop
abbrev limitValue : limitType := FineTaggedLimit

def commonValue : Prop := ∀ (f : ℝ → ℝ) {a b : ℝ} (h : RealIntegrable f a b)
    (hab : a ≤ b) (hf : BoundedOnInterval f a b),
  realIntegral f h = lowerIntegral f hab hf ∧ realIntegral f h = upperIntegral f hab hf

def singletonIntegrable : Prop := ∀ (f : ℝ → ℝ) (a : ℝ), RealIntegrable f a a
def singletonIntegral : Prop := ∀ (f : ℝ → ℝ) (a : ℝ) (h : RealIntegrable f a a),
  realIntegral f h = 0

def orientation : Prop := ∀ (f : ℝ → ℝ) {a b : ℝ} (h : RealIntegrable f a b),
  ∃ (hf : OrientedRealIntegrable f a b) (hr : OrientedRealIntegrable f b a),
    orientedRealIntegral f hf = realIntegral f h ∧
    orientedRealIntegral f hr = -realIntegral f h

def fineTaggedLimit_iff : Prop := ∀ (f : ℝ → ℝ) (a b I : ℝ),
  FineTaggedLimit f a b I ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (P : Partition a b) (t : Tagging P), mesh P < δ →
        |(∑ i : Fin P.n, f (t i) * cellLength P i) - I| < ε

end Specs.FourVolumes.AN01.Darboux
