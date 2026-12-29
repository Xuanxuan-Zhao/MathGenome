import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VarifoldData

noncomputable section
namespace A056
namespace FirstVariationData
open FirstVariationDataSpec
abbrev VariationTest : VariationTestType := @A056.VariationTest
abbrev tangentialDiv : tangentialDivType := @A056.tangentialDiv
abbrev firstVariation : firstVariationType := @A056.Varifold.firstVariation
abbrev Stationary : StationaryType := @A056.Varifold.Stationary
abbrev HasFirstVariation : HasFirstVariationType := @A056.Varifold.HasFirstVariation
abbrev LocallyBoundedFirstVariation : LocallyBoundedFirstVariationType := @A056.Varifold.LocallyBoundedFirstVariation
abbrev HasFirstVariationNorm : HasFirstVariationNormType := @A056.Varifold.HasFirstVariationNorm
abbrev HasNegativeFirstVariation : HasNegativeFirstVariationType := @A056.Varifold.HasNegativeFirstVariation
abbrev HasGeneralizedMeanCurvature : HasGeneralizedMeanCurvatureType := @A056.Varifold.HasGeneralizedMeanCurvature
end FirstVariationData

variable {N : ℕ} {U : Set (E N)}

@[simp] theorem tangentialDiv_zero_dim (S : G N 0) (X : E N → E N) (x : E N) :
    tangentialDiv S X x = 0 := by
  have h : S.val = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    have hy : S.val y ∈ planeSubspace S := ⟨y, rfl⟩
    rw [zero_plane_subspace] at hy
    exact hy
  unfold tangentialDiv
  rw [h]
  exact map_zero (LinearMap.trace ℝ (E N))

@[simp] theorem Varifold.firstVariation_zero_dim (V : Varifold U 0) (X : VariationTest U) :
    V.firstVariation X = 0 := by
  simp [Varifold.firstVariation]

end A056
