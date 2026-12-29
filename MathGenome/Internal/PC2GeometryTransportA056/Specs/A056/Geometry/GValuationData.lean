import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMotions

noncomputable section
open scoped Pointwise
namespace A056.Geometry
variable {n : ℕ}

/- Functionals are represented by set functions. Only their restrictions to
compact convex sets are used, and arbitrary values elsewhere are immaterial. -/

def IsConvexValuation (φ : Set (E n) → ℝ) : Prop :=
  φ ∅ = 0 ∧
  ∀ K L : Set (E n), IsCompact K → Convex ℝ K → IsCompact L → Convex ℝ L →
    Convex ℝ (K ∪ L) → φ (K ∪ L) + φ (K ∩ L) = φ K + φ L

def IsHausdorffContinuous (φ : Set (E n) → ℝ) : Prop :=
  Continuous (fun K : ConvexBody (E n) => φ (K : Set (E n)))

def IsTranslationInvariant (φ : Set (E n) → ℝ) : Prop :=
  ∀ K : Set (E n), IsCompact K → Convex ℝ K →
    ∀ a : E n, φ ((fun x => a + x) '' K) = φ K

def IsProperRotationInvariant (φ : Set (E n) → ℝ) : Prop :=
  ∀ K : Set (E n), IsCompact K → Convex ℝ K →
    ∀ g : SO n, φ (g.val '' K) = φ K

def IsContinuousInvariantValuation (φ : Set (E n) → ℝ) : Prop :=
  IsConvexValuation φ ∧ IsHausdorffContinuous φ ∧
    IsTranslationInvariant φ ∧ IsProperRotationInvariant φ

def IsSimpleValuation (φ : Set (E n) → ℝ) : Prop :=
  IsConvexValuation φ ∧
    ∀ K : Set (E n), IsCompact K → Convex ℝ K → affineDim K < n → φ K = 0

def IsEvenValuation (φ : Set (E n) → ℝ) : Prop :=
  IsConvexValuation φ ∧
    ∀ K : Set (E n), IsCompact K → Convex ℝ K → φ (-K) = φ K

def IsZonotope (K : ConvexBody (E n)) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → E n),
    (K : Set (E n)) = ∑ i, segment ℝ (a i) (b i)

def IsZonoid (K : ConvexBody (E n)) : Prop :=
  K ∈ closure {Z : ConvexBody (E n) | IsZonotope Z}

namespace GValuationDataSpec

def IsConvexValuationType := ∀ {n : ℕ}, (Set (E n) → ℝ) → Prop
def IsConvexValuationValue (φ : Set (E n) → ℝ) : Prop :=
  φ ∅ = 0 ∧
  ∀ K L : Set (E n), IsCompact K → Convex ℝ K → IsCompact L → Convex ℝ L →
    Convex ℝ (K ∪ L) → φ (K ∪ L) + φ (K ∩ L) = φ K + φ L

def IsHausdorffContinuousType := ∀ {n : ℕ}, (Set (E n) → ℝ) → Prop
def IsHausdorffContinuousValue (φ : Set (E n) → ℝ) : Prop :=
  Continuous (fun K : ConvexBody (E n) => φ (K : Set (E n)))

def IsTranslationInvariantType := ∀ {n : ℕ}, (Set (E n) → ℝ) → Prop
def IsTranslationInvariantValue (φ : Set (E n) → ℝ) : Prop :=
  ∀ K : Set (E n), IsCompact K → Convex ℝ K →
    ∀ a : E n, φ ((fun x => a + x) '' K) = φ K

def IsProperRotationInvariantType := ∀ {n : ℕ}, (Set (E n) → ℝ) → Prop
def IsProperRotationInvariantValue (φ : Set (E n) → ℝ) : Prop :=
  ∀ K : Set (E n), IsCompact K → Convex ℝ K →
    ∀ g : SO n, φ (g.val '' K) = φ K

def IsContinuousInvariantValuationType := ∀ {n : ℕ}, (Set (E n) → ℝ) → Prop
def IsContinuousInvariantValuationValue (φ : Set (E n) → ℝ) : Prop :=
  IsConvexValuation φ ∧ IsHausdorffContinuous φ ∧
    IsTranslationInvariant φ ∧ IsProperRotationInvariant φ

def IsSimpleValuationType := ∀ {n : ℕ}, (Set (E n) → ℝ) → Prop
def IsSimpleValuationValue (φ : Set (E n) → ℝ) : Prop :=
  IsConvexValuation φ ∧
    ∀ K : Set (E n), IsCompact K → Convex ℝ K → affineDim K < n → φ K = 0

def IsEvenValuationType := ∀ {n : ℕ}, (Set (E n) → ℝ) → Prop
def IsEvenValuationValue (φ : Set (E n) → ℝ) : Prop :=
  IsConvexValuation φ ∧
    ∀ K : Set (E n), IsCompact K → Convex ℝ K → φ (-K) = φ K

def IsZonotopeType := ∀ {n : ℕ}, (ConvexBody (E n)) → Prop
def IsZonotopeValue (K : ConvexBody (E n)) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → E n),
    (K : Set (E n)) = ∑ i, segment ℝ (a i) (b i)

def IsZonoidType := ∀ {n : ℕ}, (ConvexBody (E n)) → Prop
def IsZonoidValue (K : ConvexBody (E n)) : Prop :=
  K ∈ closure {Z : ConvexBody (E n) | IsZonotope Z}

end GValuationDataSpec
end A056.Geometry
