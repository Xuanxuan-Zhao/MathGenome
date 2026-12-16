import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Inverse.DyadicTwist
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalFour

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.DyadicTwist

private theorem integral_average_eq (s H X : ℕ) (b : OrdinaryV89.ArithmeticSequence)
    (hs : 2 ≤ s) (hH : 0 < H) (hX : 0 < X) (hb : OrdinaryV89.OneBounded b) :
    (∫ x in Set.Icc (X : ℝ) (2 * (X : ℝ)),
      LocalUniformity.CubeSpec.intervalGowers s ⟨x, H⟩ (OrdinaryV89.zeroExtend b)) / (X : ℝ) =
      OrdinaryV89.dyadicCubeAverage s H b X := by
  have hle : (X : ℝ) ≤ 2 * (X : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) X]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  rw [OrdinaryV89.CubeIntervals.integerIntegral s H b hs hH hb X hX]
  have hcast : 2 * (X : ℝ) = ((2 * X : ℕ) : ℝ) := by push_cast; rfl
  unfold OrdinaryV89.dyadicCubeAverage
  rw [hcast, Nat.floor_natCast, Nat.floor_natCast]

private theorem frequently_ge_of_not_tendsto_zero {a : ℕ → ℝ}
    (hnonneg : ∀ᶠ j in atTop, 0 ≤ a j) (h : ¬ Tendsto a atTop (𝓝 0)) :
    ∃ η : ℝ, 0 < η ∧ ∃ᶠ j in atTop, η ≤ a j := by
  by_contra hnone
  apply h
  refine tendsto_order.2 ⟨fun ε hε => hnonneg.mono fun j hj => hε.trans_le hj, ?_⟩
  intro η hη
  have hnot : ¬ (∃ᶠ j in atTop, η ≤ a j) :=
    fun hfreq => hnone ⟨η, hη, hfreq⟩
  simpa only [not_le] using not_frequently.mp hnot

theorem subsequence : DyadicTwistSpec.subsequence := by
  intro s hs v X H δ hδ hX hH hwindow hbias
  let b := v.toArithmeticSequence
  let x : ℕ → ℝ := fun j => X j
  let h : ℕ → ℝ := fun j => H j
  obtain ⟨hmul, hbound, _⟩ := Phase.arithmeticSequence_properties v
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have hh : Tendsto h atTop atTop := tendsto_natCast_atTop_atTop.comp hH
  have hpos : ∀ᶠ j in atTop, 0 < H j := (tendsto_atTop.1 hH 1).mono fun _ hj => hj
  have had : ∀ᶠ j in atTop, LocalUniformity.ShortAdmissible (x j) (h j) := by
    filter_upwards [hpos, hwindow] with j hp hw
    change 0 < (H j : ℝ) ∧ (H j : ℝ) ≤ (X j : ℝ)
    exact ⟨by exact_mod_cast hp, by exact_mod_cast hw⟩
  have hcop : LocalUniformity.CoprimeMultiplicative b :=
    fun m n hm hn _ => hmul.2 m n hm hn
  have hcrit := (OrdinaryV89.LocalFour.equivalentCriteria s hs (fun _ => b) x h
    (fun _ => hbound) (fun _ => Or.inl ⟨hmul.1, hcop⟩) hx hh had).1
  have hnil : ¬ LocalUniformity.EquivalentCriteriaSpec.NilsequenceVanishing.{0,0}
      s (fun _ => b) x h := by
    intro hn
    have hg := hcrit.mpr hn
    have hsmall := (tendsto_order.1 hg).2 δ hδ
    have hlarge : ∀ᶠ j in atTop,
        δ ≤ (∫ y in Set.Icc (x j) (2 * x j),
          LocalUniformity.CubeSpec.intervalGowers s ⟨y, h j⟩ (OrdinaryV89.zeroExtend b)) / x j := by
      filter_upwards [hpos, hwindow, hbias] with j hp hw hj
      change δ ≤ (∫ y in Set.Icc (X j : ℝ) (2 * (X j : ℝ)),
        LocalUniformity.CubeSpec.intervalGowers s ⟨y, H j⟩ (OrdinaryV89.zeroExtend b)) /
          (X j : ℝ)
      rw [integral_average_eq s (H j) (X j) b hs hp (hp.trans_le hw) hbound]
      exact hj
    exact (hsmall.and hlarge).exists.elim fun _ hj => hj.2.not_gt hj.1
  unfold LocalUniformity.EquivalentCriteriaSpec.NilsequenceVanishing at hnil
  push Not at hnil
  obtain ⟨k, hk, G, M, d, B, F, hF, hFnot⟩ := hnil
  let a : ℕ → ℝ := fun j => LocalUniformity.AtomSpec.localUniformity F b (x j) (h j) /
    (x j * h j)
  have hanonneg : ∀ᶠ j in atTop, 0 ≤ a j := by
    filter_upwards [had] with j hj
    apply div_nonneg _ (mul_nonneg (hj.1.le.trans hj.2) hj.1.le)
    exact integral_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
  obtain ⟨η, hη, hfreq⟩ := frequently_ge_of_not_tendsto_zero hanonneg hFnot
  obtain ⟨X₀, H₀, Q, D, C, c, _, _, hQ, hD, hC, _, htwist⟩ :=
    OrdinaryV89.LocalInverse.originalTwist B F hF η hη
  obtain ⟨ι, hι, hgood⟩ := extraction_of_frequently_atTop
    (hfreq.and_eventually (had.and (((tendsto_atTop.1 hx) X₀).and ((tendsto_atTop.1 hh) H₀))))
  refine ⟨ι, hι, Q, D, C, hQ, hD, hC, fun j => ?_⟩
  obtain ⟨hlarge, hj, hjX, hjH⟩ := hgood j
  have hprod : 0 < x (ι j) * h (ι j) := mul_pos (hj.1.trans_le hj.2) hj.1
  obtain ⟨χ, τ, hχ, hdist, hτ, _, _⟩ :=
    htwist (x (ι j)) (h (ι j)) b hjX hjH hj.2 hbound hcop
      (by simpa only [mul_assoc] using (le_div_iff₀ hprod).mp hlarge)
  have hratio : 1 ≤ x (ι j) / h (ι j) := (le_div_iff₀ hj.1).2 (by simpa using hj.2)
  exact ⟨χ, τ, hχ, hdist, hτ.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio (by omega)) hC.le)⟩

theorem at_cutoffs : DyadicTwistSpec.atCutoffs := by
  intro s hs v X H N δ K hδ hK hX hH hwindow hbias hcut
  obtain ⟨ι, hι, Q, D, C, hQ, hD, hC, htwists⟩ :=
    subsequence s hs v X H δ hδ hX hH hwindow hbias
  have hpos : ∀ᶠ j in atTop, 0 < H j := (tendsto_atTop.1 hH 1).mono fun _ hj => hj
  have htail := hι.tendsto_atTop.eventually (hpos.and hcut)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 htail
  refine ⟨fun j => ι (J + j), hι.comp (strictMono_nat_of_lt_succ fun _ => by omega),
    Q, D, C, 4 * D, C * K ^ s, hQ, hD, hC, by positivity, by positivity, ?_⟩
  intro j
  let i := ι (J + j)
  obtain ⟨hHpos, hNX, hscale⟩ := hJ (J + j) (by omega)
  obtain ⟨χ, τ, hχ, hdist, hτ⟩ := htwists (J + j)
  refine ⟨χ, τ, hχ, hdist, hτ, ?_, ?_⟩
  · exact (Phase.delta_le_pretentiousDistanceSq (N i) v χ τ (X i)
      (by exact_mod_cast hNX)).trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
  · have hHreal : (0 : ℝ) < H i := by exact_mod_cast hHpos
    have hratio : (X i : ℝ) / (H i : ℝ) ≤ K * (N i : ℝ) := by
      apply (div_le_iff₀ hHreal).2
      simpa only [mul_right_comm] using hscale
    calc
      |τ| ≤ C * ((X i : ℝ) / (H i : ℝ)) ^ s := hτ
      _ ≤ C * (K * (N i : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hC.le
      _ = C * K ^ s * (N i : ℝ) ^ s := by rw [mul_pow, mul_assoc]

end ShiftLimits.DyadicTwist
