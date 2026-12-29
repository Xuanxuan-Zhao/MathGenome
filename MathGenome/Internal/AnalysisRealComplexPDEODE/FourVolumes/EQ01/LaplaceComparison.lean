import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.LaplaceComparison
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SemigroupFacts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpaceComparison
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open ExpandedFA ExpandedFA.Semigroups LaplaceResolventSpec MeasureTheory Set Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.LaplaceComparison
open SpaceComparison.Expected

private theorem diff_bound {𝕜 X Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A : X →L[𝕜] X) (H : Z →L[𝕜] Z) (P : X →L[𝕜] Z)
    {K C : ℝ} (ha : ‖A‖ ≤ K) (hh : ‖H‖ ≤ K) (hp : ‖P‖ ≤ C) :
    ‖H.comp P - P.comp A‖ ≤ 2 * K * C := by
  have hk := (norm_nonneg _).trans ha
  have hc := (norm_nonneg _).trans hp
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ K * C + C * K := add_le_add
      ((H.opNorm_comp_le P).trans (mul_le_mul hh hp (norm_nonneg _) hk))
      ((P.opNorm_comp_le A).trans (mul_le_mul hp ha (norm_nonneg _) hc))
    _ = _ := by ring

theorem comparison : Expected.comparison := by
  intro 𝕜 X _ _ _ _ Y _ _ _ T U P M ω lam C h hP
  let realX : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let realY (n : ℕ) : NormedSpace ℝ (Y n) := NormedSpace.restrictScalars ℝ 𝕜 (Y n)
  have ht := SemigroupFacts.laplace_resolvent T M ω lam h.2.1 h.1
  have hu := fun n => SemigroupFacts.laplace_resolvent (U n) M ω lam (h.2.2 n) h.1
  constructor
  · intro n
    unfold BValue RnValue RValue
    rw [RCLike.algebraMap_eq_ofReal]
    exact (diff_bound _ _ _ ht.2.2.2.2.1 (hu n).2.2.2.2.1 (hP n)).trans_eq (by ring)
  let f := fun (n : ℕ) (x : X) (t : ℝ) => kernel (lam : 𝕜) t • DValue T U P n t.toNNReal x
  have formula (n : ℕ) (x : X) : IntegrableOn (f n x) (Ioi 0) ∧
      BValue T U P lam n x = ∫ t in Ioi (0 : ℝ), f n x t := by
    have hi := ht.2.2.1 x
    have hj := (hu n).2.2.1 (P n x)
    have he : f n x = fun t => orbit (U n) (lam : 𝕜) (P n x) t -
        P n (orbit T (lam : 𝕜) x t) := by
      funext t
      simp only [f, DValue, sub_apply, ContinuousLinearMap.comp_apply,
        orbit, map_smul, smul_sub]
    rw [he]
    have hp := (P n).integrable_comp hi
    refine ⟨hj.sub hp, ?_⟩
    unfold BValue RnValue RValue
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, RCLike.algebraMap_eq_ofReal, integral_sub hj hp,
      (P n).integral_comp_comm hi, ht.2.2.2.1 x, (hu n).2.2.2.1 (P n x)]
  let g := fun (x : X) (t : ℝ) => (2 * M * C * ‖x‖) * Real.exp (-(lam - ω) * t)
  have hn : -(lam - ω) < 0 := neg_neg_of_pos (sub_pos.mpr h.1)
  have gi (x : X) (b : ℝ) : IntegrableOn (g x) (Ioi b) :=
    (integrableOn_exp_mul_Ioi hn b).const_mul _
  have dom (n : ℕ) (x : X) (t : ℝ) (ht' : 0 < t) : ‖f n x t‖ ≤ g x t := by
    have hd : ‖DValue T U P n t.toNNReal‖ ≤ 2 * (M * Real.exp (ω * t)) * C := by
      simpa only [Real.coe_toNNReal _ ht'.le] using
        diff_bound _ _ _ (h.2.1 t.toNNReal) (h.2.2 n t.toNNReal) (hP n)
    dsimp only [f, g]
    rw [norm_smul, LaplaceResolvent.norm_kernel, RCLike.ofReal_re]
    refine (mul_le_mul_of_nonneg_left (((DValue T U P n t.toNNReal).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (Real.exp_pos _).le).trans_eq ?_
    rw [show -(lam - ω) * t = -lam * t + ω * t by ring, Real.exp_add]
    ring
  constructor
  · intro n x
    refine ⟨(formula n x).1, (formula n x).2, ?_⟩
    intro b
    refine (norm_integral_le_of_norm_le (f := f n x) (gi x b) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      exact dom n x t (lt_of_le_of_lt b.prop ht')
    · dsimp only [g]
      rw [integral_const_mul, integral_exp_mul_Ioi hn, neg_div_neg_eq]
      ring
  intro ho x
  have hl : Tendsto (fun n => ∫ t in Ioi (0 : ℝ), ‖f n x t‖) atTop (𝓝 0) := by
    have lim : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        Tendsto (fun n => ‖f n x t‖) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hp : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht'
      have hh := (ho x t.toNNReal hp).tendsto_at (x := t.toNNReal) ⟨hp.le, le_rfl⟩
      simpa only [f, norm_smul, mul_zero] using hh.const_mul ‖kernel (lam : 𝕜) t‖
    have hh := tendsto_integral_of_dominated_convergence
      (F := fun n t => ‖f n x t‖) (f := fun _ => (0 : ℝ)) (g x)
      (fun n => (formula n x).1.norm.aestronglyMeasurable) (gi x 0)
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
        rw [norm_norm]
        exact dom n x t ht') lim
    simpa only [integral_zero] using hh
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hl
  rw [(formula n x).2]
  exact norm_integral_le_integral_norm _

end FourVolumes.EQ01.LaplaceComparison
