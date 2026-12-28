import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.VolterraSolve
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.SineOperator
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.PrimitiveOperator
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D03_04
import Mathlib.Tactic.Abel

namespace FourVolumeAnalysis.AN02
open Metric

theorem volterraSolve : Specs.FourVolumeAnalysis.AN02.volterraSolve := by
  intro V hV a ha
  let T (x : VolterraSpace) := a • V (sineOp x)
  have hzero : T 0 = 0 := by
    have hs : sineOp 0 = 0 := by ext t; simp [sineOp]
    simp [T, hs]
  have hT (x z : VolterraSpace) : ‖T x - T z‖ ≤ |a| * ‖x - z‖ := by
    have hs := sineOp_lipschitz.dist_le_mul x z
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hs
    unfold T
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
    simpa only [one_mul] using V.le_of_opNorm_le_of_le hV hs
  -- The extra radius R allows comparison with arbitrary candidate solutions.
  have solve (g g' : VolterraSpace) (R : ℝ) :
      ∃ φ : ↥({g, g'} : Set VolterraSpace) → VolterraSpace, ∀ p,
        φ p = p.val + T (φ p) ∧
        (∀ x, ‖x‖ ≤ R → x = p.val + T x → x = φ p) ∧
        ∀ p', ‖φ p - φ p'‖ ≤ ‖p.val - p'.val‖ / (1 - |a|) := by
    let W : Set VolterraSpace := {g, g'}
    let H (p : W) (x : VolterraSpace) := x - p.val - T x
    let ρ := max ‖g‖ ‖g'‖
    let r := max R (ρ / (1 - |a|)) + 1
    have hr : ρ < (1 - |a|) * r := by
      rw [mul_comm, ← div_lt_iff₀ (sub_pos.mpr ha)]
      exact (le_max_right _ _).trans_lt (lt_add_one _)
    have hR : R ≤ r := (le_max_left _ _).trans (lt_add_one _).le
    have eqn (p : W) (x : VolterraSpace) : H p x = 0 ↔ x = p.val + T x := by
      unfold H
      rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm (T x)]
    have h := uniformImplicitSolution W H (ContinuousLinearEquiv.refl ℝ VolterraSpace)
      0 r |a| ρ 1 (abs_nonneg a) ha zero_le_one
    have pair (p : W) (x z : VolterraSpace) :
        ‖H p x - H p z - (x - z)‖ ≤ |a| * ‖x - z‖ := by
      rw [show H p x - H p z - (x - z) = -(T x - T z) by unfold H; abel, norm_neg]
      exact hT x z
    have center (p : W) : ‖H p 0‖ ≤ ρ := by
      simp only [H, hzero, sub_zero, zero_sub, norm_neg]
      rcases (show p.val = g ∨ p.val = g' by simpa only [W, Set.mem_insert_iff, Set.mem_singleton_iff] using p.property) with hp | hp
      · rw [hp]; exact le_max_left _ _
      · rw [hp]; exact le_max_right _ _
    have param (p p' : W) (x : VolterraSpace) :
        ‖H p x - H p' x‖ ≤ 1 * ‖p.val - p'.val‖ := by
      rw [show H p x - H p' x = -(p.val - p'.val) by unfold H; abel, norm_neg, one_mul]
    obtain ⟨φ, hφ⟩ := h (fun p x _ z _ => pair p x z) (fun p => ⟨center p, hr⟩)
      (fun p p' x _ => param p p' x)
    refine ⟨φ, fun p => ?_⟩
    obtain ⟨_, he, hu, _, _, hl, _⟩ := hφ p
    refine ⟨(eqn p _).mp he, fun x hx ex => hu x ?_ ((eqn p x).mpr ex), fun p' => ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact hx.trans hR
    · simpa only [div_mul_eq_mul_div, one_mul] using hl p'
  have stability (g g' u v : VolterraSpace) (hu : u = g + T u) (hv : v = g' + T v) :
      ‖u - v‖ ≤ ‖g - g'‖ / (1 - |a|) := by
    obtain ⟨φ, hφ⟩ := solve g g' (max ‖u‖ ‖v‖)
    let p : ↥({g, g'} : Set VolterraSpace) := ⟨g, by simp⟩
    let p' : ↥({g, g'} : Set VolterraSpace) := ⟨g', by simp⟩
    rw [(hφ p).2.1 u (le_max_left _ _) hu, (hφ p').2.1 v (le_max_right _ _) hv]
    exact (hφ p).2.2 p'
  refine ⟨fun g => ?_, stability⟩
  obtain ⟨φ, hφ⟩ := solve g g 0
  let p : ↥({g, g} : Set VolterraSpace) := ⟨g, by simp⟩
  refine ⟨φ p, (hφ p).1, fun v hv => ?_⟩
  have h := stability g g v (φ p) hv (hφ p).1
  exact sub_eq_zero.mp (by simpa using h)

theorem existsVolterraSolver : Specs.FourVolumeAnalysis.AN02.existsVolterraSolver := by
  obtain ⟨V, hV, _, hnorm⟩ := existsPrimitiveOperator
  exact ⟨V, hV, hnorm, volterraSolve V hnorm⟩

end FourVolumeAnalysis.AN02
