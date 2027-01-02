import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeGain

noncomputable section
open MeasureTheory P201Specs
open IndexGeometry.GEO12 IndexGeometry.GEO12.GaugeSpaces IndexGeometry.GEO12.Gauge
open IndexGeometry.GEO12.WeakGaugeGain
namespace Specs.IndexGeometry.GEO12.WeakGaugeProducts

def products : Prop :=
  ∀ {V : Domain 4} {r n : ℕ} (e : Coordinates r n) (A : I → Coeff V 2 r 1),
  let u := components e A
  let d := gradients e A
  let reg := fun f : X → ℝ => regularDistribution V f
  let D := fun i : I => fun T : Distribution ℝ V => distributionDerivative {i} T
  (∀ l, P201Specs.Elliptic.LocalW2p.LocallyMemLp V 4 (u l)) →
  (∀ i l, MemLp (d i l) 2 (domainMeasure V)) →
  (∀ i l, D i (reg (u l)) = reg (d i l)) →
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (Q : Distribution ℝ V →ₗ[ℝ] E),
  let K := fun T => ∀ g : SmoothCoefficient ℝ V, Q (distributionMultiply g T) = 0
  (∀ l, K (reg (u l))) →
  (∀ i l, K (reg (d i l))) →
  (∀ j l, K (reg (u j * u l))) →
  (∀ j i l, K (reg (u j * d i l))) →
  (∀ s j l, K (reg (u s * u j * u l))) →
  ∀ (G : StructureGroup r) (Z : Mat r), Z ∈ G.lie →
  let U := fun i => reg (fun x => G.inner (value (A i) x) Z)
  let F := fun i j => reg (fun x => G.inner (strength A i j x) Z)
  let R := fun i j s => reg (fun x => G.inner (strength A i j x)
    (value (A s) x * Z - Z * value (A s) x))
  (∀ i, K (U i)) ∧ (∀ i j, K (D j (U i))) ∧
  (∀ i j, K (F i j)) ∧ (∀ i j s, K (R i j s)) ∧
  (∀ i j s, K (D s (F i j) - (D s (D i (U j)) - D s (D j (U i)))))
end Specs.IndexGeometry.GEO12.WeakGaugeProducts
