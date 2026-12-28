import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.InjectiveChart
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Diffeomorphism

open D04 Function
open scoped ContDiff Topology
namespace FourVolumeAnalysis.AN02

theorem injective_chart {n : ℕ} {U : Set (E n)} {φ : E n → E n}
    (hU : IsOpen U) (hi : Set.InjOn φ U) (hf : ContDiffOn ℝ 1 φ U)
    (hd : ∀ x ∈ U, (fderiv ℝ φ x).det ≠ 0) :
    IsOpen (φ '' U) ∧ ∃ p : OpenPartialHomeomorph (E n) (E n),
      IsC1Diffeomorphism U (φ '' U) p ∧ ⇑p = φ := by
  let ψ := invFunOn φ U
  have localData : ∀ y ∈ φ '' U, φ '' U ∈ 𝓝 y ∧ ContDiffAt ℝ 1 ψ y := by
    rintro _ ⟨x, hx, rfl⟩
    have hb : Bijective (fderiv ℝ φ x) := by
      have hu : IsUnit (fderiv ℝ φ x).toLinearMap.det := isUnit_iff_ne_zero.mpr (hd x hx)
      have he : ⇑(LinearMap.equivOfIsUnitDet hu) = ⇑(fderiv ℝ φ x) :=
        funext (LinearMap.equivOfIsUnitDet_apply hu)
      rw [← he]
      exact (LinearMap.equivOfIsUnitDet hu).bijective
    obtain ⟨e, _, _, hs, hy, _, hr, _, hg, _, _⟩ :=
      euclidean_inverse_function (r := 1) le_rfl (by simp) U φ x hU hx hf hb
    have hn := e.open_target.mem_nhds hy
    refine ⟨Filter.mem_of_superset hn (fun z hz =>
      ⟨e.symm z, hs (e.map_target hz), hr z hz⟩), ?_⟩
    apply (hg.contDiffAt hn).congr_of_eventuallyEq
    exact Filter.eventually_of_mem hn fun z hz => by
      calc
        ψ z = ψ (φ (e.symm z)) := congrArg ψ (hr z hz).symm
        _ = e.symm z := hi.leftInvOn_invFunOn (hs (e.map_target hz))
  have ho : IsOpen (φ '' U) := isOpen_iff_mem_nhds.mpr fun y hy => (localData y hy).1
  have hg : ContDiffOn ℝ 1 ψ (φ '' U) :=
    fun y hy => (localData y hy).2.contDiffWithinAt
  let p : OpenPartialHomeomorph (E n) (E n) :=
    { toFun := φ
      invFun := ψ
      source := U
      target := φ '' U
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := fun _ hy => invFunOn_mem hy
      left_inv' := hi.leftInvOn_invFunOn
      right_inv' := fun _ hy => invFunOn_eq hy
      open_source := hU
      open_target := ho
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hg.continuousOn }
  exact ⟨ho, p, ⟨rfl, rfl, hf, hg⟩, rfl⟩

end FourVolumeAnalysis.AN02
