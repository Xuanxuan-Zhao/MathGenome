import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C05_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CutRoot
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CutExpansion

open Metric Filter D12Complex Asymptotics
open Specs.FourVolumeAnalysis.AN04.CutExpansion

namespace FourVolumeAnalysis.AN04.C05_03

theorem boundedKernel : Specs.FourVolumeAnalysis.AN04.C05_03.boundedKernel := by
  obtain ⟨B, hB, root⟩ := CutRoot.cutRoot
  obtain ⟨K, hK, expand⟩ := CutExpansion.expansion B
  let U := B + 100 * B * B^2
  let V := K + 100 * B * K
  refine ⟨max U V, lt_of_lt_of_le (show 0 < U by unfold U; positivity) (le_max_left ..), ?_⟩
  intro δ a b E hd hk hc he ha hb hab
  obtain ⟨_, G, _, _, _, _, _, _, _, hg, hbound, ho⟩ :=
    root δ a b E hd hk hc he ha hb hab
  have hop := hk.isClosed.isOpen_compl
  have hol : HolomorphicOn Eᶜ G :=
    ⟨hop, fun z hz => hg.differentiableAt (hop.mem_nhds hz)⟩
  have asym : (fun z => G z - z⁻¹) =O[cocompact ℂ] (fun z : ℂ => (z⁻¹)^2) := by
    rw [← cobounded_eq_cocompact]
    simpa only [one_div, inv_pow] using ho
  have ex := (expand δ a E G hd hk he hol hbound asym).2
  let A := fun w => Taylor.coefficients (chart G w) 0 2
  have hsq : DifferentiableOn ℂ (fun z => G z ^ 2) Eᶜ := hg.pow 2
  refine ⟨G, fun z => G z ^ 2, A 0, hg, hsq, ?_⟩
  intro ζ hζ
  obtain ⟨_, _, _, _, hshift, hA, hfar⟩ := ex ζ hζ
  change A ζ = A 0 - ζ at hshift
  dsimp only
  rw [← hshift]
  refine ⟨hg.sub (hsq.const_mul _), ?_, ?_⟩
  · intro z hz
    calc
      _ ≤ ‖G z‖ + ‖A ζ * G z ^ 2‖ := norm_sub_le ..
      _ ≤ B / δ + (100 * B * δ) * (B / δ)^2 := by
        rw [norm_mul, norm_pow]
        exact add_le_add (hbound z hz)
          (mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) 2)
            (by positivity) (by positivity))
      _ = U / δ := by unfold U; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left U V) hd.le
  · intro z hz
    obtain ⟨h₁, h₂⟩ := hfar z hz
    let t := (z - ζ)⁻¹
    calc
      _ = ‖(G z - t - A ζ * t^2) - A ζ * (G z^2 - t^2)‖ := by
        rw [one_div]
        unfold t
        congr 1
        ring
      _ ≤ ‖G z - t - A ζ * t^2‖ + ‖A ζ * (G z^2 - t^2)‖ := norm_sub_le ..
      _ ≤ K * δ^2 / ‖z - ζ‖^3 + (100 * B * δ) * (K * δ / ‖z - ζ‖^3) := by
        rw [norm_mul]
        exact add_le_add h₁ (mul_le_mul hA h₂ (norm_nonneg _) (by positivity))
      _ = V * δ^2 / ‖z - ζ‖^3 := by unfold V; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right U V) (sq_nonneg _)) (by positivity)

end FourVolumeAnalysis.AN04.C05_03
