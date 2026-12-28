import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_01

noncomputable section
namespace FourVolumeAnalysis.AN09
universe u v

abbrev graphValue := @Specs.FourVolumeAnalysis.AN09.graphValue
abbrev graphDomain := @Specs.FourVolumeAnalysis.AN09.graphDomain
abbrev graphLE := @Specs.FourVolumeAnalysis.AN09.graphLE
abbrev shiftRange := @Specs.FourVolumeAnalysis.AN09.shiftRange
abbrev Accretive := @Specs.FourVolumeAnalysis.AN09.Accretive
abbrev MAccretive := @Specs.FourVolumeAnalysis.AN09.MAccretive
abbrev MonotoneRelation := @Specs.FourVolumeAnalysis.AN09.MonotoneRelation
abbrev MaximalMonotone := @Specs.FourVolumeAnalysis.AN09.MaximalMonotone
abbrev NonlinearContraction := @Specs.FourVolumeAnalysis.AN09.NonlinearContraction
abbrev NormConverges := @Specs.FourVolumeAnalysis.AN09.NormConverges
abbrev realification := @Specs.FourVolumeAnalysis.AN09.realification

theorem exists_shift {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Set (X × X)} (hB : MAccretive B) (h : ℝ) (hh : 0 < h) (z : X) :
    ∃ x ∈ graphDomain B, ∃ a ∈ graphValue B x, z = x + h • a := by
  have hz : z ∈ shiftRange B h := by
    unfold shiftRange
    rw [hB.2 h hh]
    exact Set.mem_univ z
  obtain ⟨x, a, ha, eq⟩ := hz
  exact ⟨x, ⟨a, ha⟩, a, ha, eq⟩

theorem realification_inner {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x y : X) :
    letI := realification X
    inner ℝ x y = (inner ℂ y x).re := by
  exact inner_re_symm x y

end FourVolumeAnalysis.AN09
