import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TorusFourier
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Filter Topology Set
namespace IndexGeometry.AN10.StarRegion
open Torus
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) := Metric.sphere (0 : E d) 1
abbrev area (d : ℕ) := (volume : Measure (E d)).toSphere
variable {d : ℕ}

def point (k : Freq d) : E d := WithLp.toLp 2 (fun i => (k i : ℝ))

def symbol (b : C(S d, ℝ)) (x : E d) : ℝ :=
  if h : x = 0 then 0 else
    b ((homeomorphUnitSphereProd (E d)) ⟨x,h⟩).1 / (2 * Real.pi * ‖x‖)^d

/-- Diagonal in the scalar Fourier basis, indexed with multiplicity. -/
def diagonal (b : C(S d, ℝ)) (k : Freq d) := symbol b (point k)
def region (b : C(S d, ℝ)) := {x : E d | 1 < symbol b x}
def above (b : C(S d, ℝ)) (s : ℝ) := {k : Freq d | s < diagonal b k}

namespace Specs
def boundary : Prop := ∀ {d : ℕ} [NeZero d] (b : C(S d, ℝ)), (∀ θ, 0 ≤ b θ) →
  volume (frontier (region b)) = 0
def polar : Prop := ∀ {d : ℕ} [NeZero d] (b : C(S d, ℝ)), (∀ θ, 0 ≤ b θ) →
  volume.real (region b) = (∫ θ, b θ ∂area d) / (d * (2 * Real.pi)^d)
def counting : Prop := ∀ {d : ℕ} [NeZero d] (b : C(S d, ℝ)), (∀ θ, 0 ≤ b θ) →
  (∀ s : ℝ, 0 < s → (above b s).Finite ∧
    above b s = {k | (s ^ (1 / (d : ℝ))) • point k ∈ region b}) ∧
  Tendsto (fun s : ℝ => s * ((above b s).ncard : ℝ)) (𝓝[>] 0)
    (𝓝 ((∫ θ, b θ ∂area d) / (d * (2 * Real.pi)^d)))
def dimensionOne : Prop := area 1 = Measure.count
end Specs
end IndexGeometry.AN10.StarRegion
