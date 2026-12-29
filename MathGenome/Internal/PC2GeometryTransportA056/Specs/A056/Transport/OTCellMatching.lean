import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace A056.OT.Spec

def cellMatching : Prop :=
  ∀ {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ ν : ProbabilityMeasure X) (A : ι → Set X),
    (∀ i, MeasurableSet (A i)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    let u := (μ : Measure X)
    let v := (ν : Measure X)
    let m := fun i => min (u (A i)) (v (A i))
    let r := 1 - ∑ i, m i
    ∃ (π : ProbabilityMeasure (X × X)) (C : ι → Measure (X × X)) (R : Measure (X × X)),
      π ∈ couplings μ ν ∧
      (π : Measure (X × X)) = R + Measure.sum C ∧
      (∀ i, C i = m i • (((u (A i))⁻¹ • u.restrict (A i)).prod
        ((v (A i))⁻¹ • v.restrict (A i))) ∧
        C i univ = m i ∧ C i ((A i ×ˢ A i)ᶜ) = 0 ∧ (m i = 0 → C i = 0)) ∧
      R univ = r ∧ R.fst ≤ u ∧ R.snd ≤ v ∧
      R = r⁻¹ • (R.fst.prod R.snd) ∧ (r = 0 → R = 0)

end A056.OT.Spec
