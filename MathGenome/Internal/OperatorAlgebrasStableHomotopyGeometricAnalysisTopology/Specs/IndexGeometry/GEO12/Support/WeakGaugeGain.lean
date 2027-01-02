import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeSpaces
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SmallDirichlet

noncomputable section
open MeasureTheory P201Specs P201Specs.Elliptic.LocalW2p
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.WeakGaugeGain
open GaugeSpaces Gauge InteriorLp

def MetricOn (Ω : Domain 4) (m : MetricField) : Prop :=
  (∀ x ∈ Ω, (m x).PosDef) ∧
  ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) (Ω : Set X)

variable {Ω : Domain 4} {r n : ℕ}

/-- Scalar coordinates of the entire one-form, including real and imaginary parts. -/
abbrev Coordinates (r n : ℕ) := (I → Mat r) ≃ₗ[ℝ] (Fin n → ℝ)
def components (e : Coordinates r n) (a : I → Coeff Ω 2 r 1) : Data 4 n :=
  fun k x => e (fun i => value (a i) x) k
def gradients (e : Coordinates r n) (a : I → Coeff Ω 2 r 1) : I → Data 4 n :=
  fun j k x => e (fun i => partialAt (a i) j x) k

/-- A variable metric can also produce quadratic terms without derivatives. -/
structure Nonlinearity (Ω : Domain 4) (n : ℕ) where
  drift : Fin n → Fin n → I → Fin n → SmoothCoefficient ℝ Ω
  quad : Fin n → Fin n → Fin n → SmoothCoefficient ℝ Ω
  cubic : Fin n → Fin n → Fin n → Fin n → SmoothCoefficient ℝ Ω

def Nonlinearity.B (N : Nonlinearity Ω n) (u : Data 4 n) (k l : Fin n) (i : I) (x : X) :=
  ∑ j, (N.drift k l i j).val x * u j x
def Nonlinearity.C (N : Nonlinearity Ω n) (u : Data 4 n) (k l : Fin n) (x : X) :=
  ∑ j, ((N.quad k l j).val x + ∑ s, (N.cubic k l j s).val x * u s x) * u j x
def Nonlinearity.apply (N : Nonlinearity Ω n) (u : Data 4 n) (d : I → Data 4 n) : Data 4 n :=
  fun k x => ∑ l, ((∑ i, N.B u k l i x * d i l x) + N.C u k l x * u l x)

def Expanded (Ω : Domain 4) (m : MetricField) (u : Data 4 n) (d : I → Data 4 n) : Prop :=
  ∃ (L : System Ω n) (N : Nonlinearity Ω n),
    (∀ i j x, x ∈ Ω → (L.a i j).val x = (m x)⁻¹ i j) ∧
    (∀ k, LocallyMemLp Ω SmallDirichlet.low (N.apply u d k)) ∧
    ∀ k, L.apply (fun l => regularDistribution Ω (u l)) k =
      regularDistribution Ω (N.apply u d k)

def LocalW2 (Ω : Domain 4) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Data 4 n) : Prop :=
  ∀ x ∈ Ω, ∃ V : Domain 4, x ∈ V ∧ RelativelyCompactIn V Ω ∧
    ∃ w : Fin n → W ℝ V 2 p, ∀ k, RepresentsOn (u k) (w k)

end IndexGeometry.GEO12.WeakGaugeGain

namespace Specs.IndexGeometry.GEO12.WeakGaugeGain
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.WeakGaugeGain
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge

def gain : Prop :=
  ∀ {Ω : Domain 4} {r : ℕ} (G : StructureGroup r) (m : MetricField)
    (a : I → Coeff Ω 2 r 1), MetricOn Ω m → WeakCoulomb G m a → WeakYangMills G m a →
    ∃ (n : ℕ) (e : Coordinates r n),
      Expanded Ω m (components e a) (gradients e a) ∧
      LocalW2 Ω _root_.IndexGeometry.GEO12.SmallDirichlet.low (components e a) ∧
      LocalW2 Ω _root_.IndexGeometry.GEO12.SmallDirichlet.high (components e a)
end Specs.IndexGeometry.GEO12.WeakGaugeGain
