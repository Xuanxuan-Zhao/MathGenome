import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTProfile
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSineModel

noncomputable section
open Set
namespace A056.Transport.Profile

def F := Specs.A056.Transport.Profile.F
def invF := Specs.A056.Transport.Profile.invF
def J := Specs.A056.Transport.Profile.J
def neighborhood := Specs.A056.Transport.Profile.neighborhood
def content := Specs.A056.Transport.Profile.content

@[simp] theorem invF_zero (K N : ℝ) : invF K N 0 = 0 := by
  simp [invF, Specs.A056.Transport.Profile.invF]

@[simp] theorem invF_one (K N : ℝ) : invF K N 1 = SineModel.length K N := by
  simp [invF, Specs.A056.Transport.Profile.invF, SineModel.length]

theorem J_endpoints (K N : ℝ) (hK : 0 < K) (hN : 1 < N) :
    J K N 0 = 0 ∧ J K N 1 = 0 := by
  change SineModel.w K N (invF K N 0) = 0 ∧ SineModel.w K N (invF K N 1) = 0
  rw [invF_zero, invF_one]
  exact (SineModel.model K N hK hN).2.2.2.2.2.2.2

@[simp] theorem neighborhood_empty (K N ε : ℝ) : neighborhood K N ∅ ε = ∅ := by
  ext x
  simp [neighborhood, Specs.A056.Transport.Profile.neighborhood]

@[simp] theorem content_empty (K N : ℝ) : content K N ∅ = 0 := by
  simp [content, Specs.A056.Transport.Profile.content,
    Specs.A056.Transport.Profile.neighborhood]

end A056.Transport.Profile
