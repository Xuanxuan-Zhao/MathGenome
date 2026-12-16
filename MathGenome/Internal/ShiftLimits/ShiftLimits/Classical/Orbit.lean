import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Orbit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PointPiece
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.MToU
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.MToT
import Batteries.Tactic.OpenPrivate

open Filter
open scoped Topology

namespace ShiftLimits.Classical.Orbit

open OrdinaryV89
open OrdinaryV89.ShiftClosure
open OrdinaryV89.ConcatEntropy (IsConcatenation shifts)

universe v

open private ulift_iterate ulift_zeroEntropy row word_correlation from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PointPiece

theorem pointwise_iff_piecewise : OrbitSpec.pointwiseIffPiecewise.{v} :=
  PointPiece.pointwise_iff_piecewise

private theorem piecewise_at_base_universe {b : ArithmeticSequence}
    (h : M.{v} b) : M.{0} b := by
  intro Y _ _ _ S hS hEntropy f a ha P hP
  have hdown : Isometry (ULift.down : ULift.{v} Y → Y) :=
    Isometry.of_dist_eq fun _ _ => rfl
  have hup : Isometry (ULift.up : Y → ULift.{v} Y) :=
    Isometry.of_dist_eq fun _ _ => rfl
  let fLift : C(ULift.{v} Y, ℂ) :=
    ⟨f ∘ ULift.down, f.continuous.comp hdown.continuous⟩
  have hLift : Continuous (ULift.map S : ULift.{v} Y → ULift.{v} Y) :=
    hup.continuous.comp (hS.comp hdown.continuous)
  refine (h (ULift.{v} Y) (ULift.map S) hLift (ulift_zeroEntropy hEntropy)
    fLift a ha P hP).congr fun N => ?_
  unfold piecewiseAverage
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  simp only [fLift, ContinuousMap.coe_mk, Function.comp_apply, ulift_iterate]
  exact Equiv.ulift.iSup_congr fun _ => rfl

theorem piecewise_implies_ordinary : OrbitSpec.piecewiseImpliesOrdinary.{v} := by
  intro b hb hM
  exact piecewiseOrthogonality_implies_ordinaryLocalUniformity b hb
    (piecewise_at_base_universe hM)

theorem ordinary_implies_logarithmic : OrbitSpec.ordinaryImpliesLogarithmic :=
  DyadicWindows.ordinaryImpliesLogarithmic

theorem piecewise_implies_twists : OrbitSpec.piecewiseImpliesTwists.{v} :=
  MToT.m_to_t

private def zeroFirst (w : Word) : Word :=
  fun j => if j = 0 then ⟨0, by simp [K]⟩ else w j

/-- Split off the first letter as a singleton zero block. -/
private theorem zeroFirst_isConcatenation {Y : Type v} {S : Y → Y}
    {a : ArithmeticSequence} {f : Y → ℂ} {w : Word}
    (hw : IsConcatenation S a f w) : IsConcatenation S a f (zeroFirst w) := by
  obtain ⟨cut, hzero, hmono, hblocks, hlength⟩ := hw
  have hfirst : 0 < cut 1 := hzero ▸ hmono Nat.zero_lt_one
  by_cases hsingle : cut 1 = 1
  · refine ⟨cut, hzero, hmono, fun i => ?_, fun L => ?_⟩
    · cases i with
      | zero =>
        left
        intro j hj
        have : j = 0 := by simpa [hzero, hsingle] using hj
        simp [zeroFirst, hzero, this]
      | succ i =>
        have hpos (j : ℕ) : cut (i + 1) + j ≠ 0 := by
          have := hmono.monotone (show 1 ≤ i + 1 by omega)
          omega
        simpa only [zeroFirst, ite_eq_right (hpos _)] using hblocks (i + 1)
    · filter_upwards [hlength L, eventually_ge_atTop 1] with i hi hpos
      have hpos' (j : ℕ) : cut i + j ≠ 0 := by
        have := hmono.monotone hpos
        omega
      simpa only [zeroFirst, ite_eq_right (hpos' _)] using hi
  · let cuts : ℕ → ℕ
      | 0 => 0
      | 1 => 1
      | i + 2 => cut (i + 1)
    have hcuts (i : ℕ) : cuts (i + 2) = cut (i + 1) := rfl
    have hinc : StrictMono cuts := strictMono_nat_of_lt_succ fun i => by
      rcases i with _ | _ | i
      · exact Nat.zero_lt_one
      · change 1 < cut 1
        omega
      · exact hmono (Nat.lt_succ_self (i + 1))
    refine ⟨cuts, rfl, hinc, fun i => ?_, fun L => ?_⟩
    · rcases i with _ | _ | i
      · left
        intro j hj
        have : j = 0 := by change j < 1 at hj; omega
        simp [cuts, zeroFirst, this]
      · have hblock := hblocks 0
        simp only [Nat.zero_add, hzero, Nat.sub_zero] at hblock
        rcases hblock with h | ⟨phase, offset, y, hphase, h⟩
        · left
          intro j hj
          change j < cut 1 - 1 at hj
          simpa [cuts, zeroFirst] using h (1 + j) (by omega)
        · right
          refine ⟨phase, offset + 1, S y, hphase, fun j hj => ?_⟩
          change j < cut 1 - 1 at hj
          simpa [cuts, zeroFirst, hzero, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm, Function.iterate_succ_apply] using h (1 + j) (by omega)
      · have hpos (j : ℕ) : cut (i + 1) + j ≠ 0 := by
          have := hmono.monotone (show 1 ≤ i + 1 by omega)
          omega
        simpa only [hcuts, show (i + 2 + 1) = (i + 1 + 2) by omega,
          zeroFirst, ite_eq_right (hpos _)] using hblocks (i + 1)
    · obtain ⟨k, hk⟩ := eventually_atTop.mp (hlength L)
      apply eventually_atTop.mpr
      refine ⟨k + 2, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have hpos (t : ℕ) : cut (j + 1) + t ≠ 0 := by
        have := hmono.monotone (show 1 ≤ j + 1 by omega)
        omega
      simpa only [hcuts, show (j + 2 + 1) = (j + 1 + 2) by omega,
        zeroFirst, ite_eq_right (hpos _)] using hk (j + 1) (by omega)

theorem concatenated_correlation : OrbitSpec.concatenatedCorrelation.{v} := by
  intro Y _ _ _ S hS b a hb ha f hf hf₁ P N hzero hmono
  obtain ⟨w, hw, hcorr⟩ := word_correlation hS b a hb ha hf hf₁ P hzero hmono
  refine ⟨zeroFirst w, by simp [zeroFirst], zeroFirst_isConcatenation hw, fun k => ?_⟩
  have heq :
      (∑ n ∈ LocalUniformity.initialSegment (N (k + 1)), (b n * (zeroFirst w n : ℂ)).re) =
      (∑ n ∈ LocalUniformity.initialSegment (N (k + 1)), (b n * (w n : ℂ)).re) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn₁ := (Finset.mem_Icc.mp hn).1
    simp [zeroFirst, show n ≠ 0 by omega]
  rw [heq]
  simpa only [row, mul_assoc, mul_left_comm] using hcorr k

theorem concatenation_zero_entropy : OrbitSpec.concatenationZeroEntropy.{v} :=
  ConcatEntropy.zeroEntropy

theorem concatenation_quantitative_covers : OrbitSpec.concatenationQuantitativeCovers.{v} := by
  intro Y _ _ _ S hS hEntropy a ha hp f hf hf₁ w hw r ε hr hε
  obtain ⟨D, hD, hbound⟩ :=
    ConcatEntropy.quantitativeCovers S hS hEntropy a ha hp f hf hf₁ w hw r (ε / 2)
      hr (by positivity)
  refine ⟨D, hD, fun K hK => ?_⟩
  obtain ⟨P, hP, hcover⟩ := hbound K hK
  obtain ⟨N, hN⟩ := exists_nat_gt (P / (ε / 2))
  filter_upwards [hcover, eventually_ge_atTop N] with n hn hnN
  obtain ⟨A, hA, hcard⟩ := hn
  refine ⟨A, hA.closure, hcard.trans ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hPexp : P ≤ Real.exp (ε / 2 * n) := by
    have hPn := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp (hN.trans_le hnR)
    linarith [Real.add_one_le_exp (ε / 2 * n)]
  calc
    _ ≤ Real.exp (ε / 2 * n) * (Real.exp (ε / 2 * n) * D ^ (3 * n / K + 1) *
        ∑ j ∈ Finset.range (3 * n / K + 1), (n.choose j : ℝ)) :=
      mul_le_mul_of_nonneg_right hPexp (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      have hexp : ε / 2 * (n : ℝ) + ε / 2 * n = ε * n := by ring
      rw [hexp]

theorem concatenation_subexponential_covers :
    OrbitSpec.concatenationSubexponentialCovers.{v} := by
  intro Y _ _ _ S hS hEntropy a ha hp f hf hf₁ w hw r hr ε hε
  filter_upwards [ConcatEntropy.prefixCovers S hS hEntropy a ha hp f hf hf₁ w hw r hr ε hε]
    with n hn
  obtain ⟨A, hA, hcard⟩ := hn
  exact ⟨A, hA.closure, hcard⟩

theorem dyadic_window_bound : OrbitSpec.dyadicWindowBound :=
  DyadicWindows.dyadicWindowBound

theorem logarithmic_window_liminf_bound : OrbitSpec.logarithmicWindowLiminfBound :=
  DyadicWindows.windowLiminfBound

theorem dyadic_limsup_tendsto : OrbitSpec.dyadicLimsupTendsto :=
  DyadicWindows.dyadicLimsupTendsto

end ShiftLimits.Classical.Orbit
