import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothSupportSides
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PerimeterTransport
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VariationDerivative

open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace A056

/-- Smoothness of F on the patch means local smooth extendibility there.
Only the restriction to the support in W matters. The comparison set retains
the original representative outside U. The push includes the plane Jacobian. -/
def normalDeformationSpec : Prop :=
  ∀ {n m : ℕ} {U s W K : Set (E n)} {V : Varifold U m} {ν : U → E n},
    NullMeasurableSet s volume → V.IsUnitBoundary s → IsOutwardPolar s V.weight ν →
    IsOpen W → W ⊆ U → IsCompact K → K ⊆ W →
    (∀ x : U, x ∈ V.M → x.val ∈ W → IsSmoothSupportPoint m V.weight x) →
    ∀ F : E n → ℝ,
    (∀ x ∈ Subtype.val '' V.M ∩ W, x ∉ K → F x = 0) →
    (∀ x ∈ Subtype.val '' V.M ∩ W, ∃ (f : E n → ℝ) (O : Set (E n)), O ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ f O ∧
      ∀ᶠ y in 𝓝 x, y ∈ Subtype.val '' V.M → f y = F y) →
    ∃ (X : VariationTest U) (Φ : ℝ → C1Diffeomorphism U U),
      ContDiff ℝ ∞ X.val ∧ tsupport X.val ⊆ W ∧
      (∀ x ∈ Subtype.val '' V.M ∩ W, X.val x = F x • reducedNormal V.weight ν x) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (Φ t).val.1 = (fun x => x + t • X.val x) ∧
        ContDiff ℝ ∞ (Φ t).val.1 ∧ ContDiff ℝ ∞ (Φ t).val.2 ∧
        EqOn (Φ t).val.1 id (tsupport X.val)ᶜ ∧
        (∀ x ∈ Subtype.val '' V.M ∩ W,
          (Φ t).val.1 x = x + t • (F x • reducedNormal V.weight ν x)) ∧
        let q := ((Φ t).val.1 '' (s ∩ U)) ∪ (s \ U)
        NullMeasurableSet q volume ∧ IsBVLoc U (characteristic q) ∧
        CompactChange W s q ∧
        ∀ B : Set (E n), IsOpen B → B ⊆ U →
          perimeter s B = V.weight (Subtype.val ⁻¹' B) ∧
          perimeter q B = ((V.push (Φ t)).map Prod.fst) (Subtype.val ⁻¹' B)

end A056
