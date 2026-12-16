import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.LocalTransfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLocalTransfer

namespace ShiftLimits.Coding.LocalTransfer

open OrdinaryV89

theorem sum_absoluteDivisorTail : LocalTransferSpec.sumAbsoluteDivisorTailStatement := by
  intro g hg D hD y hy
  obtain ⟨heq, hle⟩ := OrdinaryV89.sum_absoluteDivisorTail g hg D hD y hy
  exact ⟨heq, heq.le.trans hle⟩

theorem limsup_logAverage_absoluteDivisorTail :
    LocalTransferSpec.limsupLogAverageAbsoluteDivisorTailStatement := by
  intro g hg D hD i R hR
  have hR₀ : R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hR)
  have h := OrdinaryV89.limsup_logAverage_absoluteDivisorTail g hg D hD i R hR
  simpa only [logAverage_mul _ _ hR₀] using h

theorem affine_log_regroup : LocalTransferSpec.affineLogRegroupStatement :=
  OrdinaryV89.affine_log_regroup

theorem harmonic_window : LocalTransferSpec.harmonicWindowStatement :=
  OrdinaryV89.harmonic_window

theorem affine_limconv : LocalTransferSpec.affineLimconvStatement :=
  AffineLimconv.affine_limconv

theorem affine_local_transfer : LocalTransferSpec.affineLocalTransferStatement :=
  AffineLocalTransfer.affine_local_transfer

end ShiftLimits.Coding.LocalTransfer
