import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D03_02

namespace FourVolumeAnalysis.AN02
open Metric

theorem uniformImplicitSolution : Expected.uniformImplicitSolution := by
  intro P X Y _ _ _ _ _ _ _ W H B b r q ρ L hq hq' _hL hpair hcenter hparam
  have hp : 0 < 1 - q := sub_pos.mpr hq'
  have solve (p : W) : ∃ u ∈ ball b r, H p u = 0 ∧
      (∀ x ∈ closedBall b r, H p x = 0 → x = u) ∧
      ‖u - b‖ ≤ ‖B.symm (H p b)‖ / (1 - q) ∧
      ∀ x ∈ closedBall b r, ‖x - u‖ ≤ ‖B.symm (H p x)‖ / (1 - q) := by
    have hn : NormalizedOn B (H p) (closedBall b r) q := ⟨hq, hq', hpair p⟩
    have hs := (hcenter p).1.trans_lt (hcenter p).2
    have hr : 0 < r :=
      pos_of_mul_pos_right ((norm_nonneg _).trans_lt hs) hp.le
    have ht : normalizedDist B 0 (H p b) < (1 - q) * r := by
      simpa only [normalizedDist, zero_sub, map_neg, norm_neg] using hs
    obtain ⟨_, _, _, cover, G, hG⟩ := hn.inversionOnBall hr
    obtain ⟨u, hu, he⟩ := cover (a := 0) ht
    have hc := ball_subset_closedBall hu
    have hi := (hG (closedBall b r) (Or.inl rfl)).2.1
    have hg : G 0 = u := he ▸ hi.1 hc
    have res := (residualAndLinearization B (H p) b r q hr hn G hi 0 ⟨u, hc, he⟩).1
    simp only [hg, sub_zero] at res
    refine ⟨u, hu, he, ?_, ?_, res⟩
    · intro x hx hx0
      exact hn.injOn hx hc (hx0.trans he.symm)
    · rw [norm_sub_rev]
      exact res b (mem_closedBall_self hr.le)
  choose φ hopen hzero huniq hbound hres using solve
  refine ⟨φ, fun p => ⟨ball_subset_closedBall (hopen p), hzero p, huniq p,
    hopen p, hbound p, ?_, ?_⟩⟩
  · intro p'
    have hc := ball_subset_closedBall (hopen p')
    have ht := hparam p p' (φ p') hc
    rw [hzero p', sub_zero] at ht
    rw [norm_sub_rev (φ p), div_mul_eq_mul_div]
    exact (hres p _ hc).trans (div_le_div_of_nonneg_right ht hp.le)
  · intro K δ u hu he hd
    have ht := hd u hu
    rw [he, sub_zero] at ht
    exact (hres p u hu).trans (div_le_div_of_nonneg_right ht hp.le)

end FourVolumeAnalysis.AN02
