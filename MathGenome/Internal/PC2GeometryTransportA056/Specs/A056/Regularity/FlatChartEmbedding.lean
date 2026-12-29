import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DyadicChartApprox
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatRelaxation

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace A056.FlatChartEmbedding.Spec
open DyadicChartApprox Flat
attribute [local instance] Flat.group Flat.uniform Flat.topology Flat.compatible

def embedding : Prop :=
  ∃ _ : Fact IntegerFlatMetric.Spec.laws,
  ∀ {m N : ℕ}, 1 ≤ m → ∀ (a : E m) (d : ℝ), 0 < d →
  ∀ (K : Set (E N)), IsChainBox K → ∀ (L : ℝ≥0) (F : E m → E N),
  LipschitzOnWith L F (cube a d) → MapsTo F (cube a d) K →
  ∀ u : E m → ℤ, IntegrableOn (fun x => (u x : ℝ)) (cube a d) →
  ∃ (B : ℝ≥0) (G : ℕ → E m → E N) (P : ℕ → PolyhedralChain N m) (A : Chain N m),
    Interpolates a d K F B G ∧
    (∀ j, (P j).val ∈ polyhedralIn K m ∧
      IsPushLimit (stepCurrent a d j (averageInt a d u j)) (G j) (P j).val) ∧
    CauchySeq (fun j => embed (P j)) ∧ Tendsto (fun j => embed (P j)) atTop (𝓝 A) ∧
    A ∈ inSet K m ∧
    mass A ≤ (∫⁻ x in cube a d, ENNReal.ofReal |(u x : ℝ)| * columnJacobianAtENNReal F x) ∧
    ∀ α : AmbientTest N m,
      IntegrableOn (fun x => (u x : ℝ) * TangentialPush.pull α F x) (cube a d) ∧
      ∀ R : Chain N m → ℝ, Continuous R → (∀ Q, R (embed Q) = Q.val α) →
        R A = ∫ x in cube a d, (u x : ℝ) * TangentialPush.pull α F x

end A056.FlatChartEmbedding.Spec
