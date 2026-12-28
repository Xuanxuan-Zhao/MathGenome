import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Truncation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PDECoordinates
import MathGenome.Internal.LinearPDE.P201.Elliptic.Truncation

open TopologicalSpace MeasureTheory VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Truncation
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open P201.Truncation in
private theorem preservesZero {d : ℕ} (Ω : Opens (Domain d))
    (u : P201Specs.H ℝ Ω 1) (hu : u ∈ P201Specs.hZeroSubmodule ℝ Ω) :
    positivePart Ω u ∈ P201Specs.hZeroSubmodule ℝ Ω := by
  let S := Set.range (testToH Ω)
  have hm : Set.MapsTo (positivePart Ω) S (closure S) := by
    rintro _ ⟨φ, rfl⟩
    apply mem_closure_of_tendsto (smoothPositive_tendsto Ω (testToH Ω φ))
    exact Filter.Eventually.of_forall fun k =>
      ⟨nonnegativeTest Ω k φ, (smoothPositive_test Ω k φ).symm⟩
  have hc : Set.MapsTo (positivePart Ω) (closure S) (closure S) :=
    hm.closure_left (positivePart_continuous Ω) isClosed_closure
  unfold S at hc
  rw [← hZero_eq_closure_test] at hc
  exact hc hu

theorem positivePart : Spec.PositivePart := by
  intro d Ω v
  obtain ⟨e, _, _, hv, _, hg, _, _, _, hz⟩ := PDECoordinates.identification Ω
  let w := P201Specs.Truncation.positivePart Ω (e v.val)
  let z := e.symm w
  have he : e z = w := e.apply_symm_apply _
  have hz0 : z ∈ zeroSubmodule Ω 1 Exponent.two := by
    rw [hz, he]
    exact preservesZero Ω _ ((hz v.val).mp v.property)
  refine ⟨⟨z, hz0⟩, ?_⟩
  obtain ⟨ha, hb⟩ := P201.Truncation.positivePart_formula Ω (e v.val)
  have hval := hv z
  have hgrad := hg z
  rw [he] at hval hgrad
  filter_upwards [hval, hgrad, hv v.val, hg v.val, ha, hb] with x h1 h2 h3 h4 h5 h6
  refine ⟨h1.symm.trans (h5.trans (congrArg (fun t : ℝ => max t 0) h3)), ?_⟩
  change P201Specs.hGradient w x = _ at h6
  rw [h3] at h6
  apply PiLp.ext
  rintro ⟨i,j⟩
  rw [Subsingleton.elim i 0]
  split_ifs with hp
  · rw [ite_eq_left hp] at h6
    exact (h2 j).symm.trans ((congrArg (fun y : Domain d => y j) h6).trans (h4 j))
  · rw [ite_eq_right hp] at h6
    exact (h2 j).symm.trans (congrArg (fun y : Domain d => y j) h6)

end FourVolumeAnalysis.AN17.Truncation
