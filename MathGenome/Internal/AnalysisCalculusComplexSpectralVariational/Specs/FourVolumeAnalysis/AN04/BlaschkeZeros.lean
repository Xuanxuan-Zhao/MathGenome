import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.BlaschkeProducts

noncomputable section
namespace FourVolumeAnalysis.AN04.BlaschkeZerosSpec
open HardySpec ExpandedFA.PartIV.BlaschkeProducts

abbrev OccurrenceType := (Disk → ℂ) → Type
def Occurrence : OccurrenceType := fun f =>
  Σ a : {z : ℂ // z ∈ disk ∧ extend f z = 0},
    Fin (analyticOrderAt (extend f) a.val).toNat

abbrev pointType := {f : Disk → ℂ} → Occurrence f → ℂ
def point : pointType := fun j => j.1.val

abbrev BType := (Disk → ℂ) → ℂ → ℂ
def B : BType := fun f => familyProduct (@point f)

def finiteOrder : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    ∀ z ∈ disk, analyticOrderAt (extend f) z ≠ ⊤

def logSummable : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    Summable (fun j : {i : Occurrence f // point i ≠ 0} => -Real.log ‖point j.val‖)

def blaschke : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    Summable (fun j : Occurrence f => 1 - ‖point j‖)

end FourVolumeAnalysis.AN04.BlaschkeZerosSpec
