import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeZeros

noncomputable section
namespace FourVolumeAnalysis.AN04.BlaschkeProductSpec
open HardySpec BlaschkeZerosSpec ExpandedFA.PartIV.BlaschkeProducts

def countable : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 → Countable (Occurrence f)

def convergence : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    HasProdLocallyUniformlyOn (fun i : Occurrence f => factor (point i)) (B f) disk

def holomorphic : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 → DifferentiableOn ℂ (B f) disk

def bound : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 → ∀ z ∈ disk, ‖B f z‖ ≤ 1

def orders : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 → ∀ z ∈ disk,
    analyticOrderAt (B f) z = analyticOrderAt (extend f) z

def enumeration : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    ∀ {ι : Type} (e : ι ≃ {i : Occurrence f // point i ≠ 0}), ∀ z ∈ disk,
      B f z = z ^ (analyticOrderAt (extend f) 0).toNat *
        ∏' j, factor (point (e j).val) z

end FourVolumeAnalysis.AN04.BlaschkeProductSpec
