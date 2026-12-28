import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ShiftSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.BoundedEssential

noncomputable section
namespace FourVolumeAnalysis.AN09
open BoundedEssential C02_02
open scoped ComplexConjugate

private abbrev shifted (z : ℂ) := forwardShift - z • (1 : ShiftSpace →L[ℂ] ShiftSpace)

private theorem shiftIndex (z : ℂ) (hc : IsClosed ((shifted z).range : Set ShiftSpace))
    (hf : FiniteDimensional ℂ (shifted z).rangeᗮ) :
    ∃ h : IsFredholm (shifted z), fredholmIndex (shifted z) h =
      -(Module.finrank ℂ (shifted z).rangeᗮ : ℤ) := by
  have hk : (shifted z).ker = ⊥ := LinearMap.ker_eq_bot.mpr (shiftSub_injective z)
  let : CompleteSpace (shifted z).range := hc.completeSpace_coe
  let e := (shifted z).range.quotientEquivOfIsCompl _ (shifted z).range.isCompl_orthogonal
  refine ⟨⟨hc, by rw [hk]; infer_instance, FiniteDimensional.of_injective e.toLinearMap e.injective⟩, ?_⟩
  change (Module.finrank ℂ (shifted z).ker : ℤ) -
    (Module.finrank ℂ (ShiftSpace ⧸ (shifted z).range) : ℤ) = _
  rw [hk, e.finrank_eq]
  simp

private theorem interiorIndex (z : ℂ) (hz : ‖z‖ < 1) :
    ∃ h : IsFredholm (shifted z), fredholmIndex (shifted z) h = -1 := by
  obtain ⟨hl, ⟨v, hv, _, he⟩, _⟩ := shiftInterior z hz
  have hn : v ≠ 0 := by
    intro h
    have h0 := hv 0
    rw [h, pow_zero] at h0
    exact zero_ne_one h0
  let : Nontrivial ShiftSpace := ⟨v, 0, hn⟩
  have hc := closedRangeOfLowerBound forwardShift z ⟨_, sub_pos.mpr hz, hl⟩
  have hp : (shifted z).rangeᗮ = Submodule.span ℂ {v} := by
    change (forwardShift - z • ContinuousLinearMap.id ℂ ShiftSpace).rangeᗮ = _
    rw [ContinuousLinearMap.orthogonal_range, map_sub, map_smulₛₗ,
      ContinuousLinearMap.adjoint_id, adjoint_forwardShift]
    exact he
  obtain ⟨h, hi⟩ := shiftIndex z hc (by rw [hp]; infer_instance)
  exact ⟨h, by rw [hi, hp, finrank_span_singleton hn]; simp⟩

private theorem exteriorIndex (z : ℂ) (hz : 1 < ‖z‖) :
    ∃ h : IsFredholm (shifted z), fredholmIndex (shifted z) h = 0 := by
  have hu : IsUnit (z • (1 : ShiftSpace →L[ℂ] ShiftSpace) - forwardShift) :=
    shiftExterior z hz
  have hi : IsUnit (shifted z) := by unfold shifted; rw [← neg_sub]; exact hu.neg
  have hr : (shifted z).range = ⊤ :=
    LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hi).2
  have hp : (shifted z).rangeᗮ = ⊥ := by rw [hr, Submodule.top_orthogonal_eq_bot]
  obtain ⟨h, he⟩ := shiftIndex z (by rw [hr]; simp) (by rw [hp]; infer_instance)
  exact ⟨h, by rw [he, hp]; simp⟩

private theorem circleNotFredholm (z : ℂ) (hz : ‖z‖ = 1) : ¬ IsFredholm (shifted z) := by
  obtain ⟨_, hd, hn⟩ := (shiftCircle z hz).2
  intro h
  apply hn
  intro y
  have hy : y ∈ closure ((shifted z).range : Set ShiftSpace) := hd y
  rw [h.1.closure_eq] at hy
  exact hy

theorem shiftFredholmSpectra :
    essentialSpectrum forwardShift = {z : ℂ | ‖z‖ = 1} ∧
    weylSpectrum forwardShift = {z : ℂ | ‖z‖ ≤ 1} := by
  constructor
  · ext z
    change (¬ IsFredholm (shifted z)) ↔ ‖z‖ = 1
    refine ⟨fun hn => ?_, circleNotFredholm z⟩
    rcases lt_trichotomy ‖z‖ 1 with hi | he | ho
    · exact (hn (interiorIndex z hi).choose).elim
    · exact he
    · exact (hn (exteriorIndex z ho).choose).elim
  · ext z
    change (¬ ∃ h : IsFredholm (shifted z), fredholmIndex (shifted z) h = 0) ↔ ‖z‖ ≤ 1
    refine ⟨fun hn => le_of_not_gt fun ho => hn (exteriorIndex z ho), ?_⟩
    rintro hz ⟨h, h0⟩
    rcases hz.eq_or_lt with he | hi
    · exact circleNotFredholm z he h
    · obtain ⟨_, hm⟩ := interiorIndex z hi
      exact (by decide : (-1 : ℤ) ≠ 0) (hm.symm.trans h0)

end FourVolumeAnalysis.AN09
