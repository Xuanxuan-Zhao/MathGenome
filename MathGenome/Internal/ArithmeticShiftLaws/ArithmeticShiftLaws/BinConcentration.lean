import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BinConcentration
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DetectSlope
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SlopeLinearity

open scoped BigOperators ENNReal InnerProductSpace

namespace ArithmeticShiftLaws.BinConcentration

open BalancedColour.Specs BinExperimentSpec BandDetectionSpec FrequencySetSpec
open ColourBlock.Specs (discrepancy)
open MeasureTheory

private theorem smallBall_eq {P Q : Finset ℕ} {d : ℕ} (w : ℝ → ℝ)
    (labels : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) :
    smallBall Q w (scaledContribution P labels u η) =
      ∑' q : ℕ × ℤ × ℕ,
        if |⟪u, primeContribution P labels q.1 - primeContribution P labels q.2.2⟫_ℝ| ≤ η then
          binJoint Q w q.1 q.2.1 q.2.2
        else 0 := by
  classical
  unfold smallBall
  congr 1
  funext q
  simp only [scaledContribution, ← sub_div, ← inner_sub_right,
    abs_div, abs_of_pos hη, div_le_iff₀ hη, one_mul]

private theorem colourDistance_eq {P : Finset ℕ} {k : ℕ} (colour : P → Fin k)
    (i : Fin k) (y : ℕ → ℝ) (t v : ℝ) :
    colourDistance colour i (fun p => y p.val) t v =
      Real.sqrt (DetectSlopeSpec.primeDistanceSq (colourPrimes colour i) y t v) := by
  classical
  rw [colourDistance, DetectSlopeSpec.primeDistanceSq, colourPrimes, Finset.sum_map]
  rfl

private theorem total_weight_le {P : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (colour : P → Fin k) (i : Fin k) (f : P → ℝ) {A B : ℝ}
    (hdisc : |discrepancy colour i f| ≤ A)
    (hcolour : (∑ p ∈ Finset.univ.filter (fun p => colour p = i), f p / (p.val : ℝ)) ≤ B) :
    (∑ p : P, f p / (p.val : ℝ)) ≤ (k : ℝ) * (B + A) := by
  classical
  have hsum :
      (∑ p : P, (f p / (p.val : ℝ)) * (if colour p = i then 1 else 0)) =
        ∑ p ∈ Finset.univ.filter (fun p => colour p = i), f p / (p.val : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : colour p = i <;> simp [hp]
  have hlow := (abs_le.mp hdisc).1
  rw [discrepancy, hsum] at hlow
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [mul_comm (k : ℝ)]
  apply (div_le_iff₀ hk').mp
  rw [div_eq_mul_inv, mul_comm _ ((k : ℝ)⁻¹)]
  rw [one_div] at hlow
  linarith only [hlow, hcolour]

theorem binConcentration : BinConcentrationSpec.binConcentrationStatement := by
  classical
  intro d k hd hk
  obtain ⟨A, K, hA, hK, hbalanced⟩ := BalancedColour.balancedColouring d k hd hk
  refine ⟨A, K, hA, hK, ?_⟩
  intro α R δ hα hα' hδ w hw
  obtain ⟨b, hb, hdetect⟩ := DetectSlope.detectSlope
  obtain ⟨T, L, _, _, N₁, hN₁, hdetect⟩ := hdetect w hw δ hδ k hk α R A hα hα' hA.le
  obtain ⟨B, hB, N₂, _, hlinear⟩ :=
    SlopeLinearity.slopeLinearity d k α R (b * δ) T (Real.sqrt L)
      hd hk hα hα' (mul_pos hb hδ) A K
  let C := max B ((k : ℝ) * (B + A))
  refine ⟨C, hB.trans_le (le_max_left ..), max N₁ N₂, hN₁.trans (le_max_left ..), ?_⟩
  intro N hN D hD hR labels P a
  refine ⟨hbalanced N α R hα hα' D hD hR a, ?_⟩
  intro colour hbal i u η hη F hsmall
  have hsmall' : ENNReal.ofReal δ ≤ smallBall (colourPrimes colour i) w
      (scaledContribution P labels u η) := by
    rw [smallBall_eq w labels u hη]
    exact hsmall
  obtain ⟨E, hE, hsub, hmass, hfreq⟩ :=
    hdetect N ((le_max_left ..).trans hN) D hD hR colour hbal.1 i d labels u η hη hsmall'
  let y (p : ℕ) := ⟪u, labels p⟫_ℝ / η
  have hdist (t : ℝ) (ht : t ∈ E) :
      ∃ v : ℝ, |v| ≤ T ∧ colourDistance colour i (fun p => y p.val) t v ≤ Real.sqrt L := by
    obtain ⟨_, v, hv, _, hdist, hlog⟩ := hfreq t ht
    refine ⟨v, hv, ?_⟩
    rw [colourDistance_eq]
    exact Real.sqrt_le_sqrt (hdist.trans hlog)
  obtain ⟨s, hs, hcolour⟩ := hlinear N ((le_max_right ..).trans hN) D hD hR
    a colour hbal i (fun p => y p.val) E hE hsub hmass hdist
  let v (j : Fin d) := u j / η
  have hclip (p : P) : clippedSquare a v s p = min 1 (|y p.val - s * Real.log p.val| ^ 2) := by
    unfold clippedSquare
    have hdot : (∑ j : Fin d, v j * a p j) = y p.val := by
      simp only [v, a, y, PiLp.inner_apply, Real.inner_apply, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_mul_eq_mul_div]
    rw [hdot]
  have htotal := total_weight_le hk colour i (clippedSquare a v s) (hbal.2.1 i v s)
    (by simpa only [hclip] using hcolour)
  refine ⟨η * s, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hη, mul_comm C η]
    exact mul_le_mul_of_nonneg_left (hs.trans (le_max_left ..)) hη.le
  · refine (le_of_eq ?_).trans (htotal.trans (le_max_right B _))
    rw [Finset.sum_subtype P (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro p _
    rw [hclip]
    have hres : y p.val - s * Real.log p.val =
        (⟪u, labels p.val⟫_ℝ - (η * s) * Real.log p.val) / η := by
      dsimp [y]
      field_simp
    rw [hres, abs_div, abs_of_pos hη, div_pow]

end ArithmeticShiftLaws.BinConcentration
