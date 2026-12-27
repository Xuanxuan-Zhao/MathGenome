import MathGenome.Internal.RealAnalysis.D11.Ch03.OuterVolume

open Set MeasureTheory
open _root_.D11.Ch03
open scoped ENNReal

namespace Specs.JointAnalysis.AN03.C01_06

def boxes : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (inferInstance : MeasurableSpace (Point d)) = borel (Point d) ∧
    ∀ μ : Measure (Point d), μ = volume ↔
      ∀ a b : Fin d → ℝ,
        μ (endpointBox a b (fun _ => true) (fun _ => false)) = boxContent a b

def covering : Prop :=
  ∀ (d : ℕ) [NeZero d] (E : Set (Point d)),
    OuterVolume.outerVolume d E =
      ⨅ (a : ℕ → Fin d → ℝ) (b : ℕ → Fin d → ℝ) (_ : E ⊆ ⋃ n, openBox (a n) (b n)),
        ∑' n, boxContent (a n) (b n)

def completion : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (OuterVolume.outerVolume d).caratheodory =
      eventuallyMeasurableSpace inferInstance (ae (volume : Measure (Point d))) ∧
    ∀ E : Set (Point d), (volume : Measure (Point d)).completion E =
      OuterVolume.outerVolume d E

def regularity : Prop :=
  ∀ (d : ℕ) [NeZero d] (E : Set (Point d)), NullMeasurableSet E volume →
    let m := (volume : Measure (Point d)).completion
    (m E = ⨅ (U : Set (Point d)) (_ : E ⊆ U) (_ : IsOpen U), m U) ∧
    (m E = ⨆ (K : Set (Point d)) (_ : K ⊆ E) (_ : IsCompact K), m K)

def realLine : Prop :=
  ∀ E : Set ℝ,
    (NullMeasurableSet ((fun x : Point 1 => x 0) ⁻¹' E) volume ↔ NullMeasurableSet E volume) ∧
    (volume : Measure (Point 1)).completion ((fun x : Point 1 => x 0) ⁻¹' E) =
      (volume : Measure ℝ).completion E

end Specs.JointAnalysis.AN03.C01_06
