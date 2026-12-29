import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSineModel

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Specs.A056.Transport.Profile

-- Total extensions for the sine model K > 0, N > 1.
def FType := ℝ → ℝ → ℝ → ℝ
def F (K N x : ℝ) : ℝ := (SineModel.m K N).real (Icc 0 x)

def invFType := ℝ → ℝ → ℝ → ℝ
def invF (K N v : ℝ) : ℝ :=
  if v = 0 then 0 else if v = 1 then SineModel.length K N
  else sInf {x ∈ Icc 0 (SineModel.length K N) | v ≤ F K N x}

def JType := ℝ → ℝ → ℝ → ℝ
def J (K N v : ℝ) : ℝ := SineModel.w K N (invF K N v)

-- E is a subset of [0,L] in the applications.
def neighborhoodType := ℝ → ℝ → Set ℝ → ℝ → Set ℝ
def neighborhood (K N : ℝ) (E : Set ℝ) (ε : ℝ) : Set ℝ :=
  {x ∈ Icc 0 (SineModel.length K N) | ∃ y ∈ E, dist x y < ε}

def contentType := ℝ → ℝ → Set ℝ → ℝ≥0∞
def content (K N : ℝ) (E : Set ℝ) : ℝ≥0∞ :=
  liminf (fun ε : ℝ =>
    (SineModel.m K N (neighborhood K N E ε) - SineModel.m K N E) / ENNReal.ofReal ε)
    (𝓝[>] (0 : ℝ))

end Specs.A056.Transport.Profile
