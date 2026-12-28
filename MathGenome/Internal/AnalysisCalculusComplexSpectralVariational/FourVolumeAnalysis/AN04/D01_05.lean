import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeDivision
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeInner

namespace FourVolumeAnalysis.AN04.D01_05
open HardySpec BlaschkeZerosSpec
open ExpandedFA.PartIV.BlaschkeProducts (factor)
open MeasureTheory

theorem blaschkeDivision {p : ℝ} {f : Disk → ℂ} (hf : f ∈ Hp p) (hn : f ≠ 0) :
    Countable (Occurrence f) ∧
    Summable (fun j : {i : Occurrence f // point i ≠ 0} => 1 - ‖point j.val‖) ∧
    (∀ z ∈ disk, B f z = z ^ (analyticOrderAt (extend f) 0).toNat *
      ∏' j : {i : Occurrence f // point i ≠ 0}, factor (point j.val) z) ∧
    DifferentiableOn ℂ (B f) disk ∧
    (∀ z ∈ disk, analyticOrderAt (B f) z = analyticOrderAt (extend f) z) ∧
    (∀ z ∈ disk, ‖B f z‖ ≤ 1) ∧
    (∀ᵐ t ∂dm, ∃ w : ℂ, NTLimit (fun z : Disk => B f z) t w ∧ ‖w‖ = 1) ∧
    ∃ g : Disk → ℂ, g ∈ Hp p ∧ (∀ z, g z ≠ 0) ∧
      (∀ z ∈ disk, extend f z = B f z * extend g z) ∧
      (∀ z ∈ disk, B f z ≠ 0 → extend g z = extend f z / B f z) ∧
      hpNorm p g = hpNorm p f := by
  obtain ⟨hbound, b, _, _, hlim⟩ := BlaschkeInner.innerProductLimits hf hn
  refine ⟨BlaschkeProduct.countable hf hn, ?_, ?_, BlaschkeProduct.holomorphic hf hn,
    BlaschkeProduct.orders hf hn, hbound, ?_, BlaschkeDivision.division hf hn⟩
  · exact (BlaschkeZeros.blaschke hf hn).comp_injective
      (Subtype.val_injective (p := fun i : Occurrence f => point i ≠ 0))
  · exact BlaschkeProduct.enumeration hf hn (Equiv.refl _)
  · filter_upwards [hlim] with t ht
    exact ⟨_, ht.2.1, ht.2.2⟩

end FourVolumeAnalysis.AN04.D01_05
