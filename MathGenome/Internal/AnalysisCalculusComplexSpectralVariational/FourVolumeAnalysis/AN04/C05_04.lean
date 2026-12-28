import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C05_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SmoothInterior
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ReplaceKernel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.RungeCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_06

open Filter MeasureTheory
open scoped Topology
namespace FourVolumeAnalysis.AN04

namespace C05_04

theorem mergelyan : Specs.FourVolumeAnalysis.AN04.C05_04.mergelyan := by
  intro K hK hc f
  constructor
  · intro ha
    obtain ⟨r, _, hr, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose P hP using fun n => ha (r n) (hr n)
    have hU : TendstoUniformlyOn (fun n z => (P n).eval z) f atTop K := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
      intro z hz
      rw [dist_eq_norm]
      exact (hP n z hz).trans hn
    refine ⟨hU.continuousOn (Eventually.of_forall fun n =>
      (P n).differentiable.continuous.continuousOn).frequently, ?_⟩
    have hol := (C01_06.holomorphicLimit (interior K) (fun n z => (P n).eval z) f
      isOpen_interior (fun n => ⟨isOpen_interior, fun z _ => (P n).differentiable z⟩)
      (hU.mono interior_subset).tendstoLocallyUniformlyOn).1
    exact fun z hz => (hol.2 z hz).differentiableWithinAt
  · rintro ⟨hcont, hhol⟩ ε hε
    obtain ⟨F, hF, hs, he⟩ := compactExtension K hK (K.domRestrict f) hcont.domRestrict
    have heq : Set.EqOn F f K := fun z hz => he ⟨z, hz⟩
    have hFi := hhol.congr (heq.mono interior_subset)
    obtain ⟨ρ, hρ⟩ := mollifierExists
    obtain ⟨C, _, hreplace⟩ := replaceKernel
    let A := ∫ w, ‖dbar ρ w‖
    have small : Tendsto (fun t => planeModulus F t * (1 + C * A)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using (modulusLimit F hF hs).mul_const (1 + C * A)
    obtain ⟨δ, hd, herr⟩ := ((eventually_mem_nhdsWithin).and
      (small.eventually (gt_mem_nhds (half_pos hε)))).exists
    change 0 < δ at hd
    change planeModulus F δ * (1 + C * A) < ε / 2 at herr
    obtain ⟨hsm, hcs, hb⟩ := smoothBounds ρ hρ F hF hs δ hd
    obtain ⟨U, G, hU, hi, hg, bound⟩ := hreplace K hK hc δ hd _ hsm hcs
      (fun z hz => (smoothInterior K F hF hFi ρ hρ δ hd z hz).differentiableWithinAt)
    have hG := bound (planeModulus F δ * A / δ)
      ((norm_nonneg _).trans (hb 0).2) (fun w => (hb w).2)
    obtain ⟨P, hp, _⟩ := RungeCompact.polynomialApproximation K U G hK hU hi
      ⟨hU, fun z hz => hg.differentiableAt (hU.mem_nhds hz)⟩ hc _ (half_pos hε)
    refine ⟨P, fun z hz => ?_⟩
    rw [← heq hz, ← dist_eq_norm]
    let Φ := planeSmooth F ρ δ
    calc
      dist (F z) (P.eval z) ≤ dist (F z) (G z) + dist (G z) (P.eval z) := dist_triangle _ _ _
      _ ≤ (dist (F z) (Φ z) + dist (Φ z) (G z)) + dist (G z) (P.eval z) :=
        add_le_add (dist_triangle _ _ _) le_rfl
      _ < planeModulus F δ + C * δ * (planeModulus F δ * A / δ) + ε / 2 := by
        rw [dist_comm (F z), dist_comm (Φ z) (G z), dist_eq_norm, dist_eq_norm, dist_eq_norm]
        exact add_lt_add_of_le_of_lt (add_le_add (hb z).1 (hG z hz)) (hp z hz)
      _ = planeModulus F δ * (1 + C * A) + ε / 2 := by
        field_simp
      _ < ε := by linarith

end C05_04
end FourVolumeAnalysis.AN04
