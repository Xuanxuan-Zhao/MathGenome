import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Coordinates

noncomputable section
open MeasureTheory
namespace FourVolumes.AN05.Coordinates

abbrev Cn := @FourVolumes.AN05.Cn
abbrev euclideanLength := @FourVolumes.AN05.euclideanLength
abbrev euclideanDist := @FourVolumes.AN05.euclideanDist
abbrev euclideanBall := @FourVolumes.AN05.euclideanBall
abbrev euclideanClosedBall := @FourVolumes.AN05.euclideanClosedBall
abbrev realify := @FourVolumes.AN05.realify
abbrev lebesgueVolume := @FourVolumes.AN05.lebesgueVolume
abbrev IsDomain := @FourVolumes.AN05.IsDomain
abbrev partialX := @FourVolumes.AN05.partialX
abbrev partialY := @FourVolumes.AN05.partialY
abbrev partialZ := @FourVolumes.AN05.partialZ
abbrev partialZBar := @FourVolumes.AN05.partialZBar
abbrev leviForm := @FourVolumes.AN05.leviForm

theorem preservesVolume (n : ℕ) :
    MeasurePreserving (realify n) (lebesgueVolume n) volume :=
  volume_preserving_pi (α' := fun _ : Fin n => ℂ) (β' := fun _ => ℝ × ℝ)
    (f := fun _ => Complex.measurableEquivRealProd)
    (fun _ => Complex.volume_preserving_equiv_real_prod)

end FourVolumes.AN05.Coordinates
