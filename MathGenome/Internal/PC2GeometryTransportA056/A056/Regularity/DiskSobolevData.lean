import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData

noncomputable section
open MeasureTheory A056.Disk
namespace A056.DiskSobolevData

abbrev Disk : A056.DiskSobolevDataSpec.DiskType := @A056.Disk
abbrev domain : A056.DiskSobolevDataSpec.domainType := @A056.Disk.domain
abbrev measure : A056.DiskSobolevDataSpec.measureType := @A056.Disk.measure
abbrev inPlane : A056.DiskSobolevDataSpec.inPlaneType := @A056.Disk.inPlane
abbrev IsTest : A056.DiskSobolevDataSpec.IsTestType := @A056.Disk.IsTest
abbrev Jacobian : A056.DiskSobolevDataSpec.JacobianType := @A056.Disk.Jacobian
abbrev partialD : A056.DiskSobolevDataSpec.partialDType := @A056.Disk.partialD
abbrev jacobian : A056.DiskSobolevDataSpec.jacobianType := @A056.Disk.jacobian
abbrev Pair : A056.DiskSobolevDataSpec.PairType := @A056.Disk.Pair
abbrev W12 : A056.DiskSobolevDataSpec.W12Type := @A056.Disk.W12
abbrev normSq : A056.DiskSobolevDataSpec.normSqType := @A056.Disk.normSq
abbrev testPairs : A056.DiskSobolevDataSpec.testPairsType := @A056.Disk.testPairs
abbrev W012 : A056.DiskSobolevDataSpec.W012Type := @A056.Disk.W012
abbrev SolvesDiv : A056.DiskSobolevDataSpec.SolvesDivType := @A056.Disk.SolvesDiv
abbrev IsHarmonic : A056.DiskSobolevDataSpec.IsHarmonicType := @A056.Disk.IsHarmonic
abbrev HasHarmonicRep : A056.DiskSobolevDataSpec.HasHarmonicRepType := @A056.Disk.HasHarmonicRep
abbrev LocalHolder : A056.DiskSobolevDataSpec.LocalHolderType := @A056.Disk.LocalHolder

end A056.DiskSobolevData

namespace A056.Disk

/-- The ambient Hilbert norm induces exactly the integral Sobolev norm,
including on the closure used for zero boundary data. -/
theorem normSq_eq {m q : ℕ} (D : Disk m) (u : D.Pair q) :
    D.normSq u = ‖u‖ ^ 2 := by
  rw [normSq, WithLp.prod_norm_sq_eq_of_L2,
    ← real_inner_self_eq_norm_sq u.fst, ← real_inner_self_eq_norm_sq u.snd,
    L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) u.fst u.fst)
      (L2.integrable_inner (𝕜 := ℝ) u.snd u.snd)]
  simp only [real_inner_self_eq_norm_sq]

end A056.Disk
