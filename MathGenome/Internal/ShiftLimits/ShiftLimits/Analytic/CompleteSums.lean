import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.CompleteSums
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CenteredTransfer
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Analytic.CompleteSums

open Filter Set LocalUniformity
open CompleteSumsSpec

open private LocalUniformity.Scalar.same_character
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar

private theorem nonzero_of_normalized {f : ArithmeticSequence} (h : f 1 = 1) :
    ¬ ModelSpec.ZeroOnPositive f := by
  intro hz
  exact one_ne_zero (h.symm.trans (hz 1 Nat.one_pos))

theorem farTwists : farTwistsStatement := by
  obtain ⟨γ, κ, hγ, hγupper, _, hκ, hfar⟩ := OrdinaryV89.FarTwists.farTwists
  refine ⟨γ, κ, hγ, hγupper, hκ, fun A C hA hC => ?_⟩
  obtain ⟨K, hK, hfar⟩ := hfar A C hA hC
  refine ⟨K, hK, hfar.mono ?_⟩
  intro X hX f a hf hm h1 ha ψ hψ v hv
  dsimp only
  intro hfar
  have htest := hX f a hf hm (nonzero_of_normalized h1) ha ψ hψ v hv
  rcases hfar with hchar | hfreq
  · exact htest (.inl fun h => hchar (LocalUniformity.Scalar.same_character h))
  · exact htest (.inr hfreq)

private theorem normalize_rough_bound {s Z K B E : ℝ}
    (hZ : 0 < Z) (hs₀ : 0 ≤ s) (hB : 0 < B) (hBK : B ≤ K)
    (hs : s ≤ B * (Z * E)) : s / Z ≤ K * E := by
  have hE : 0 ≤ E :=
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (hs₀.trans hs) hB) hZ
  apply (div_le_iff₀ hZ).mpr
  calc
    s ≤ B * (Z * E) := hs
    _ = (B * E) * Z := by ring
    _ ≤ (K * E) * Z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBK hE) hZ.le

theorem nearTwists : nearTwistsStatement := by
  obtain ⟨B, hB, hcenter⟩ := OrdinaryV89.NearTwists.near_at_center
  obtain ⟨K, hK, hnear⟩ := OrdinaryV89.NearTwists.near_twists
  refine ⟨max B K, hB.trans_le (le_max_left _ _), ?_⟩
  intro A _ hA _
  filter_upwards [hcenter A hA, hnear A hA, eventually_gt_atTop (0 : ℝ)]
    with X hcenter hnear hX
  intro f a hf hm h1 ha ψ _ v hv
  dsimp only
  intro heq hclose
  subst ψ
  have htau : |a.tau| ≤ X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) := calc
    |a.tau| = |v + -(v - a.tau)| := by congr 1; ring
    _ ≤ |v| + |v - a.tau| := by simpa only [abs_neg] using abs_add_le v (-(v - a.tau))
    _ ≤ _ := add_le_add hv hclose
  have hn := nonzero_of_normalized h1
  constructor
  · intro Z hZ
    have hpos : 0 < Z := (mul_pos hX (Real.exp_pos _)).trans_le hZ.1
    exact normalize_rough_bound hpos (norm_nonneg _) hB (le_max_left _ _)
      (hcenter f a hf hm hn ha htau Z hZ)
  · intro Z hZ
    have hpos : 0 < Z := (mul_pos hX (Real.exp_pos _)).trans_le hZ.1
    exact normalize_rough_bound hpos (norm_nonneg _) hK (le_max_right _ _)
      (hnear f a hf hm hn ha htau v hclose Z hZ)

theorem longSums : longSumsStatement := by
  obtain ⟨κ, hκ, hlong⟩ := OrdinaryV89.LongComplete.longSums
  refine ⟨κ, hκ, fun A C D hA hC hD => ?_⟩
  obtain ⟨K, hK, hlong⟩ := hlong A C D hA hC hD
  exact ⟨K, hK, hlong.mono fun _ hX f a hf hm h1 ha =>
    hX f a hf hm (nonzero_of_normalized h1) ha⟩

theorem remainderDilation : remainderDilationStatement :=
  OrdinaryV89.LongComplete.remainderDilation.mono fun _ hX f a hf hm h1 ha =>
    hX f a hf hm (nonzero_of_normalized h1) ha

theorem centeredTransfer.{u,v} : centeredTransferStatement.{u,v} := by
  intro N k dim M B F hF d hd ε hε
  by_contra h
  push Not at h
  have hcounter (j : ℕ) := h (j : ℝ)
  choose X H f a hX hH hshort hf hm h1 ha hbad using hcounter
  have hXt : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun j => hX j) tendsto_natCast_atTop_atTop
  have hHt : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun j => hH j) tendsto_natCast_atTop_atTop
  have ht := OrdinaryV89.CenteredTransfer.centeredTransfer B F hF X H f a
    ⟨hXt, hHt, Eventually.of_forall hshort⟩
    (Eventually.of_forall fun j => ⟨hf j, hm j, nonzero_of_normalized (h1 j), ha j⟩) d hd
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp ht ε hε)
  exact (not_lt_of_ge (hbad j)) (by simpa only [Real.dist_eq, sub_zero] using hj j le_rfl)

end ShiftLimits.Analytic.CompleteSums
