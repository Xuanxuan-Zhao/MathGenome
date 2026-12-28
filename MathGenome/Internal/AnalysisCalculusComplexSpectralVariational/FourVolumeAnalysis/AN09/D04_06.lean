import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.DiagonalCompact
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_05
namespace FourVolumeAnalysis.AN09
open Filter
open FourVolumeAnalysis.AN09.Specs (MemSchattenValue singularSeqValue)
local notation "SeqSpace" => lp (fun _ : ℕ => ℂ) 2

theorem powerDiagonalScale_conditional : Specs.powerDiagonalScale := by
  intro α hα
  let a (i : ℕ) := ((i+1 : ℕ) : ℝ) ^ (-α)
  have hp (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have hm : Antitone a := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (Nat.cast_le.mpr (Nat.add_le_add_right hij 1)) (neg_nonpos.mpr hα.le)
  have ht : Tendsto a atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨D, hd⟩ := diagonal_exists (fun i => (a i : ℂ)) ⟨a 0, fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hp i)]
    exact hm (Nat.zero_le i)⟩
  have hc := diagonal_compact (fun i => (a i : ℂ)) D hd
    (by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ht)
  have hs := diagonal_singularSeq a D hd hp hm ht
  have test (p : ℝ) (h : 1 ≤ p) : MemSchattenValue p D ↔ 1 < p * α := by
    have e : (fun n => singularSeqValue D n ^ p) =
        (fun n : ℕ => ((n+1 : ℕ) : ℝ) ^ (-(p * α))) := by
      funext n
      rw [hs]
      unfold a
      rw [← Real.rpow_mul (by positivity), neg_mul, mul_comm α]
    unfold MemSchattenValue
    rw [e, summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(p * α))) 1,
      Real.summable_nat_rpow, neg_lt_neg_iff]
    simp only [h, hc, true_and]
  refine ⟨D, hd, hc, congrFun hs, test, ?_, ?_⟩
  · intro he
    refine ⟨(test 2 (by norm_num)).mpr (by norm_num [he]), ?_⟩
    unfold Specs.schattenENormValue Specs.singularPowerSumValue
    rw [div_one, ENNReal.rpow_one]
    by_contra hfin
    have nn (n : ℕ) : 0 ≤ singularSeqValue D n ^ (1 : ℝ) := by
      rw [hs, Real.rpow_one]
      exact hp n
    have mem : MemSchattenValue 1 D := ⟨le_rfl, hc, by
      simpa only [ENNReal.toReal_ofReal (nn _)] using ENNReal.summable_toReal hfin⟩
    have := (test 1 le_rfl).mp mem
    norm_num [he] at this
  · intro he
    rw [test 2 (by norm_num)]
    norm_num [he]

theorem positiveDiagonalSquare_conditional
    (hilbert : Specs.schattenTwoHilbert.{0,0}) : Specs.positiveDiagonalSquare := by
  intro a D _ hd hD
  have sa : D.adjoint = D := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [hd, hd, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  obtain ⟨E, g, ip, c, j, _, ran, normj, pair⟩ := hilbert (H := SeqSpace) (K := SeqSpace)
  obtain ⟨x, hx⟩ := (ran D).mpr hD
  obtain ⟨mem, eq⟩ := pair x x
  rw [hx, sa] at mem eq
  refine ⟨?_, mem, ?_⟩
  · intro y i
    rw [ContinuousLinearMap.comp_apply, hd, hd, Complex.ofReal_pow, sq, mul_assoc]
  · rw [← eq, inner_self_eq_norm_sq_to_K, normj, hx, Complex.ofReal_pow]
    rfl

end FourVolumeAnalysis.AN09

theorem _root_.«FourVolumeAnalysis».«AN09».«positiveDiagonalSquare» : _root_.«FourVolumeAnalysis».«AN09».«Specs».«positiveDiagonalSquare» :=
  @_root_.«FourVolumeAnalysis».«AN09».«positiveDiagonalSquare_conditional» (@_root_.«FourVolumeAnalysis».«AN09».«schattenTwoHilbert».{0, 0})
theorem _root_.«FourVolumeAnalysis».«AN09».«powerDiagonalScale» : _root_.«FourVolumeAnalysis».«AN09».«Specs».«powerDiagonalScale» :=
  @_root_.«FourVolumeAnalysis».«AN09».«powerDiagonalScale_conditional»
