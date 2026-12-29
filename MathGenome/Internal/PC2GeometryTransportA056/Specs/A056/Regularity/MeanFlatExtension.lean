import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatRelaxation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridData
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

def meanFlatExtension : Prop :=
  ∃ _ : Fact IntegerFlatMetric.Spec.laws,
  ∀ {N : ℕ} {m k : ℤ} {δ : ℝ}, 0 < δ →
  SeparableSpace (Chain N k) →
  letI := borel (Chain N k)
  let μ := gridLaw N δ
  ∀ (R : PolyhedralChain N m → E N → Chain N k) (L : ℝ≥0∞), L < ∞ →
    (∀ P, Measurable (R P)) →
    (∀ P Q, ∀ᵐ v ∂μ, R (P+Q) v = R P v + R Q v) →
    (∀ P, (∫⁻ v, norm (R P v) ∂μ) ≤ L * polyhedralFlat P) →
    ∃ F : Chain N m → E N → Chain N k,
      (∀ A, Measurable (F A)) ∧
      (∀ P, F (embed P) =ᵐ[μ] R P) ∧
      (∀ A B, ∀ᵐ v ∂μ, F (A+B) v = F A v + F B v) ∧
      (∀ A B, (∫⁻ v, edist (F A v) (F B v) ∂μ) ≤ L * edist A B) ∧
      (∀ A (P : ℕ → PolyhedralChain N m),
        Tendsto (fun i => embed (P i)) atTop (𝓝 A) →
        Tendsto (fun i => ∫⁻ v, edist (R (P i) v) (F A v) ∂μ) atTop (𝓝 0) ∧
        ((∑' i, edist (embed (P i)) (embed (P (i+1)))) < ∞ →
          ∀ᵐ v ∂μ, Tendsto (fun i => R (P i) v) atTop (𝓝 (F A v))) ∧
        (∀ g, (∀ᵐ v ∂μ, Tendsto (fun i => R (P i) v) atTop (𝓝 (g v))) →
          g =ᵐ[μ] F A)) ∧
      (∀ C : ℝ≥0∞, 0 < C → C < ∞ →
        (∀ P, (∫⁻ v, mass (R P v) ∂μ) ≤ C * polyhedralMass P) →
        ∀ A, (∫⁻ v, mass (F A v) ∂μ) ≤ C * mass A) ∧
      (∀ (K : Set (E N)) (S : Set (Chain N k)), IsClosed S →
        (∀ P : PolyhedralChain N m, P.val ∈ polyhedralIn K m → ∀ᵐ v ∂μ, R P v ∈ S) →
        ∀ A ∈ inSet K m, ∀ᵐ v ∂μ, F A v ∈ S)

end A056.Flat.Spec
