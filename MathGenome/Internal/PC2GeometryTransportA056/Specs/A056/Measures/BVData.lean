import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Trace

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace A056
variable {n : ℕ}

/- Chapter 4 uses open Ω and open U ⊆ Ω. Functions are ambient representatives.
The following formulas are total, with openness and inclusion hypotheses to be
supplied in statements about open domains. -/

def L1Loc (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  ∀ K : Set (E n), IsCompact K → K ⊆ Ω → IntegrableOn u K (euclideanVolume n)

def TendstoL1Loc (Ω : Set (E n)) (v : ℕ → E n → ℝ) (u : E n → ℝ) : Prop :=
  (∀ j, L1Loc Ω (v j)) ∧ L1Loc Ω u ∧
    ∀ K : Set (E n), IsCompact K → K ⊆ Ω →
      Tendsto (fun j => ∫ x in K, ‖v j x - u x‖ ∂euclideanVolume n) atTop (𝓝 0)

def divergence (X : E n → E n) (x : E n) : ℝ :=
  LinearMap.trace ℝ (E n) (fderiv ℝ X x).toLinearMap

/-- Use the zero extensions of compactly supported fields on U. -/
def IsBVTest (U : Set (E n)) (X : E n → E n) : Prop :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ U

/-- The zero test gives zero, so clipping negative values preserves the supremum. -/
def bvVariation (u : E n → ℝ) (U : Set (E n)) : ℝ≥0∞ :=
  ⨆ X : E n → E n, ⨆ (_ : IsBVTest U X), ⨆ (_ : ∀ x, ‖X x‖ ≤ 1),
    ENNReal.ofReal (∫ x in U, u x * divergence X x ∂euclideanVolume n)

def IsBVLoc (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  L1Loc Ω u ∧ ∀ U : Set (E n), IsOpen U → IsCompact (closure U) →
    closure U ⊆ Ω → bvVariation u U < ∞

def distributionalGradient (Ω : Set (E n)) (u : E n → ℝ) (X : E n → E n) : ℝ :=
  -(∫ x in Ω, u x * divergence X x ∂euclideanVolume n)

/-- Pair with each finite restriction containing the test support. -/
def RepresentsGradient (Ω : Set (E n)) (u : E n → ℝ)
    (μ : LocalVectorMeasure Ω (E n)) : Prop :=
  L1Loc Ω u ∧ ∀ X, IsBVTest Ω X → ∀ W : RCOpen Ω,
    (Subtype.val ⁻¹' tsupport X : Set Ω) ⊆ W.val →
      (∫ᵛ x, X x.val ∂[innerSL ℝ; μ.val W]) = distributionalGradient Ω u X

def HasWeakGradient (Ω : Set (E n)) (u : E n → ℝ) (g : E n → E n) : Prop :=
  L1Loc Ω u ∧
  (∀ K : Set (E n), IsCompact K → K ⊆ Ω → IntegrableOn g K (euclideanVolume n)) ∧
  ∀ X, IsBVTest Ω X →
    (∫ x in Ω, ⟪X x, g x⟫ ∂euclideanVolume n) = distributionalGradient Ω u X

def MemW11 (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  IntegrableOn u Ω (euclideanVolume n) ∧
    ∃ g, IntegrableOn g Ω (euclideanVolume n) ∧ HasWeakGradient Ω u g

namespace BVDataSpec

def L1LocType := ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → Prop
def L1LocValue : L1LocType := @A056.L1Loc

def TendstoL1LocType := ∀ {n : ℕ}, Set (E n) → (ℕ → E n → ℝ) → (E n → ℝ) → Prop
def TendstoL1LocValue : TendstoL1LocType := @A056.TendstoL1Loc

def divergenceType := ∀ {n : ℕ}, (E n → E n) → E n → ℝ
def divergenceValue : divergenceType := @A056.divergence

def IsBVTestType := ∀ {n : ℕ}, Set (E n) → (E n → E n) → Prop
def IsBVTestValue : IsBVTestType := @A056.IsBVTest

def bvVariationType := ∀ {n : ℕ}, (E n → ℝ) → Set (E n) → ℝ≥0∞
def bvVariationValue : bvVariationType := @A056.bvVariation

def IsBVLocType := ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → Prop
def IsBVLocValue : IsBVLocType := @A056.IsBVLoc

def distributionalGradientType := ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → (E n → E n) → ℝ
def distributionalGradientValue : distributionalGradientType := @A056.distributionalGradient

def RepresentsGradientType := ∀ {n : ℕ}, (Ω : Set (E n)) → (E n → ℝ) → LocalVectorMeasure Ω (E n) → Prop
def RepresentsGradientValue : RepresentsGradientType := @A056.RepresentsGradient

def HasWeakGradientType := ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → (E n → E n) → Prop
def HasWeakGradientValue : HasWeakGradientType := @A056.HasWeakGradient

def MemW11Type := ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → Prop
def MemW11Value : MemW11Type := @A056.MemW11

end BVDataSpec
end A056
