import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_DIFFERENTIATE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.SectorData
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Metric Set Filter
open scoped Topology
namespace JointExpansions.AN15
universe u

private lemma sectorDisks {θ t : ℝ} (ht : t < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {r b : ℝ} {z : ℂ}, z ∈ closedSector (Ioo 0 r) b t →
      0 < ‖z‖ → ‖z‖ < r / 2 → ∀ w ∈ closedBall z (c * ‖z‖),
        w ∈ openSector (Ioo 0 r) b θ ∧ 0 < ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z‖ := by
  obtain ⟨d, hd, harg⟩ := Metric.continuousAt_iff.mp
    (Complex.continuousAt_arg Complex.one_mem_slitPlane) (θ - t) (sub_pos.mpr ht)
  let c := min d 1 / 2
  have hc : 0 < c := by unfold c; positivity
  have hcd : c < d := by unfold c; linarith [min_le_left d (1 : ℝ)]
  have hc1 : c < 1 := by unfold c; linarith [min_le_right d (1 : ℝ)]
  refine ⟨c, hc, ?_⟩
  intro r b z hz hz0 hzr w hw
  have hwz := mem_closedBall_iff_norm.mp hw
  have hsmall : ‖w - z‖ < ‖z‖ := hwz.trans_lt (by simpa using mul_lt_mul_of_pos_right hc1 hz0)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro h
    simp [h] at hsmall)
  have hw2 : ‖w‖ ≤ 2 * ‖z‖ := by linarith [norm_sub_norm_le w z]
  have zn := norm_pos_iff.mp hz0
  have hdw : dist (w / z) 1 < d := by
    rw [dist_eq_norm, div_sub_one zn, norm_div, div_lt_iff₀ hz0]
    exact hwz.trans_lt (mul_lt_mul_of_pos_right hcd hz0)
  have ha : |(w / z).arg| < θ - t := by
    simpa [Real.dist_eq] using harg hdw
  obtain ⟨s, _, hs, α, hα, he⟩ := hz
  change |α - b| ≤ t at hα
  refine ⟨⟨‖w‖, ⟨hw0, by linarith⟩, hw0, α + (w / z).arg, ?_, ?_⟩, hw0, hw2⟩
  · change |α + (w / z).arg - b| < θ
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · have hsn : ‖z‖ = s := by
      rw [he, polarPoint, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc
      w = z * (w / z) := (mul_div_cancel₀ w zn).symm
      _ = polarPoint s α * polarPoint ‖w / z‖ (w / z).arg := by
        congr 1
        rw [polarPoint, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
      _ = polarPoint ‖w‖ (α + (w / z).arg) := by
        have heq : s * ‖w / z‖ = ‖w‖ := by
          rw [← hsn, norm_div, mul_div_cancel₀ _ hz0.ne']
        unfold polarPoint
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_mul_mul_comm,
          ← Complex.ofReal_mul, heq]

theorem derivativeEstimates :
  ∀ {P : Type u} (F : P → ℂ → ℂ) (a : ℕ → P → ℂ)
    (r b θ t : ℝ), 0 < r → 0 < θ → θ < Real.pi →
    (∀ p, DifferentiableOn ℂ (F p) (openSector (Ioo 0 r) b θ)) →
    (∀ j, uniformNorm (a j) < ⊤) →
    (∀ N : ℕ, SectorBigOAtZero (openSector (Ioo 0 r) b θ)
      (fun z p => F p z - ∑ j ∈ Finset.range N, a j p * z ^ j) (fun x => x ^ N)) →
    0 < t → t < θ → ∀ k N : ℕ,
    SectorBigOAtZero (closedSector (Ioo 0 r) b t)
      (fun z p => iteratedDeriv k (fun w => F p w - ∑ j ∈ Finset.range N, a j p * w ^ j) z)
      (fun x => x ^ ((N : ℤ) - k)) ∧
    (k ≤ N → SectorBigOAtZero (closedSector (Ioo 0 r) b t)
      (fun z p => iteratedDeriv k (F p) z -
        ∑ j ∈ Finset.range N, a j p * ((j.descFactorial k : ℂ) * z ^ (j - k)))
      (fun x => x ^ ((N : ℤ) - k))) := by
  intro P F a r b θ t hr _ _ hF _ hO _ ht k N
  obtain ⟨c, hc, hdisk⟩ := sectorDisks ht
  obtain ⟨_, C, δ, hC, hδ, hbound⟩ := hO N
  let R : P → ℂ → ℂ := fun p w => F p w - ∑ j ∈ Finset.range N, a j p * w ^ j
  let B := (k.factorial : ℝ) * C * 2 ^ N / c ^ k
  have hB : 0 < B := by
    have := Nat.factorial_pos k
    unfold B
    positivity
  have hpos : PositiveComparison (fun x => x ^ ((N : ℤ) - k)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact zpow_pos (show 0 < x from hx) _
  have hD (p : P) : DifferentiableOn ℂ (R p) (openSector (Ioo 0 r) b θ) := by
    apply (hF p).sub
    fun_prop
  have estimate (z : ℂ) (hz : z ∈ closedSector (Ioo 0 r) b t)
      (hz0 : 0 < ‖z‖) (hzδ : ‖z‖ < min (r / 2) (δ / 2)) (p : P) :
      ‖iteratedDeriv k (R p) z‖ ≤ B * ‖z‖ ^ ((N : ℤ) - k) := by
    have disk := hdisk hz hz0 (lt_min_iff.mp hzδ).1
    have hcircle : ∀ w ∈ sphere z (c * ‖z‖), ‖R p w‖ ≤ C * (2 * ‖z‖) ^ N := by
      intro w hw
      obtain ⟨hws, hw0, hw2⟩ := disk w (sphere_subset_closedBall hw)
      have hu := hbound w hws hw0 (by linarith [(lt_min_iff.mp hzδ).2])
      have hp : ENNReal.ofReal ‖R p w‖ ≤ ENNReal.ofReal (C * ‖w‖ ^ N) :=
        (le_iSup (fun q => ENNReal.ofReal ‖R q w‖) p).trans hu
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hp).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw2 N) hC.le)
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (mul_pos hc hz0) ((hD p).diffContOnCl_ball (fun w hw => (disk w hw).1)) hcircle).trans_eq ?_
    unfold B
    rw [zpow_sub₀ hz0.ne', zpow_natCast, zpow_natCast, mul_pow, mul_pow]
    field_simp
  constructor
  · refine ⟨hpos, B, _, hB, show 0 < min (r / 2) (δ / 2) by positivity, ?_⟩
    intro z hz hz0 hzδ
    exact iSup_le fun p => ENNReal.ofReal_le_ofReal (estimate z hz hz0 hzδ p)
  · intro _
    refine ⟨hpos, B, _, hB, show 0 < min (r / 2) (δ / 2) by positivity, ?_⟩
    intro z hz hz0 hzδ
    refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
    have hn : openSector (Ioo 0 r) b θ ∈ 𝓝 z :=
      mem_of_superset (closedBall_mem_nhds z (mul_pos hc hz0))
        fun w hw => (hdisk hz hz0 (lt_min_iff.mp hzδ).1 w hw).1
    have he := estimate z hz hz0 hzδ p
    unfold R at he
    rw [iteratedDeriv_fun_sub ((hF p).analyticAt hn |>.contDiffAt) (by fun_prop),
      iteratedDeriv_fun_sum (f := fun j w => a j p * w ^ j) (by intros; fun_prop)] at he
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow] at he
    exact he

end JointExpansions.AN15

